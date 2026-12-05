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

public import Papers.arxiv_2404_04065.TrapezoidalDAG
import PaperLib.Geometry.Euclidean.DelaunayEdges
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Linear-Space Logarithmic-Query Voronoi & Farthest-Point Voronoi Point Location

Constructs deterministic `O(|S|)`-space, `O(log |S|)` worst-case query time planar point-location
search DAGs (`SearchDAG Point2`) for both the nearest-neighbor Voronoi diagram `VD(S)` and the
farthest-neighbor Voronoi diagram `FVD(S)` of any finite nonempty planar point set
`S : Finset Point2`, with zero general-position assumptions and strictly under standard Lean axioms.

## Main results

* `exists_voronoiPointLocation`: `O(|S|)` nodes, `O(log |S|)` comparisons, exact nearest neighbor.
* `exists_farthestVoronoiPointLocation`: `O(|S|)` nodes, `O(log |S|)` comparisons, exact farthest
  neighbor.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Planar Coordinates, Orthogonal Rotation, and Squared Distance -/

private def dist2 (x y : ℝ × ℝ) : ℝ := (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

private def rotPt (c s : ℝ) (p : Point2) : ℝ × ℝ :=
  (c * p 0 - s * p 1, s * p 0 + c * p 1)

private def unrotPt (c s : ℝ) (x : ℝ × ℝ) : Point2 :=
  WithLp.toLp 2 ![c * x.1 + s * x.2, -s * x.1 + c * x.2]

private lemma point2_dist_sq (p q : Point2) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]; ring

private lemma unrotPt_rotPt {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (p : Point2) :
    unrotPt c s (rotPt c s p) = p := by
  ext i; fin_cases i
  · change c * (c * p 0 - s * p 1) + s * (s * p 0 + c * p 1) = p 0
    linear_combination p 0 * h
  · change -s * (c * p 0 - s * p 1) + c * (s * p 0 + c * p 1) = p 1
    linear_combination p 1 * h

private lemma rotPt_unrotPt {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (x : ℝ × ℝ) :
    rotPt c s (unrotPt c s x) = x := by
  ext
  · change c * (c * x.1 + s * x.2) - s * (-s * x.1 + c * x.2) = x.1
    linear_combination x.1 * h
  · change s * (c * x.1 + s * x.2) + c * (-s * x.1 + c * x.2) = x.2
    linear_combination x.2 * h

private lemma dist_sq_rotPt {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (p q : Point2) :
    dist2 (rotPt c s p) (rotPt c s q) = dist p q ^ 2 := by
  rw [point2_dist_sq]; dsimp only [dist2, rotPt]
  have h1 : (c * p 0 - s * p 1 - (c * q 0 - s * q 1)) ^ 2 +
      (s * p 0 + c * p 1 - (s * q 0 + c * q 1)) ^ 2 =
      (c ^ 2 + s ^ 2) * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) := by ring
  rw [h1, h, one_mul]

private lemma dist_sq_unrotPt {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (x y : ℝ × ℝ) :
    dist (unrotPt c s x) (unrotPt c s y) ^ 2 = dist2 x y := by
  rw [← dist_sq_rotPt h, rotPt_unrotPt h, rotPt_unrotPt h]

private lemma rotPt_injective {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    Function.Injective (rotPt c s) := fun p q heq ↦ by
  have := congrArg (unrotPt c s) heq; rwa [unrotPt_rotPt h, unrotPt_rotPt h] at this

/-- Every finite set of planar points admits an orthogonal rotation `(c, s)` under which all
distinct pairs have both distinct rotated `x`-coordinates and distinct rotated `y`-coordinates. -/
private lemma exists_unit_rot_distinct_xy (S : Finset Point2) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (rotPt c s p).1 ≠ (rotPt c s q).1 ∧ (rotPt c s p).2 ≠ (rotPt c s q).2 := by
  classical
  -- Rational circle parameterization `t ↦ ((1 - t^2)/(1 + t^2), 2t/(1 + t^2))`:
  -- each bad equation is a nonzero quadratic in `t`, hence has at most 2 real roots.
  have hquad_fin : ∀ (a b d : ℝ), (a ≠ 0 ∨ b ≠ 0 ∨ d ≠ 0) →
      ({ t : ℝ | a * t ^ 2 + b * t + d = 0 }).Finite := by
    intro a b d hnz
    by_cases ha : a = 0
    · subst ha
      by_cases hb : b = 0
      · subst hb
        have hd : d ≠ 0 := hnz.resolve_left (not_not.mpr rfl) |>.resolve_left (not_not.mpr rfl)
        exact Set.finite_empty.subset fun t ht ↦ by
          change 0 * t ^ 2 + 0 * t + d = 0 at ht
          exact absurd (by linarith) hd
      · exact (Set.finite_singleton (-d / b)).subset fun t ht ↦ by
          change 0 * t ^ 2 + b * t + d = 0 at ht
          simp only [Set.mem_singleton_iff]
          field_simp [hb]; linarith
    · by_cases hne : ({ t : ℝ | a * t ^ 2 + b * t + d = 0 }).Nonempty
      · obtain ⟨r₁, hr₁⟩ := hne
        change a * r₁ ^ 2 + b * r₁ + d = 0 at hr₁
        exact ((Set.finite_singleton (-b / a - r₁)).insert r₁).subset fun t ht ↦ by
          change a * t ^ 2 + b * t + d = 0 at ht
          have hfac : a * (t - r₁) * (t + r₁ + b / a) = 0 := by
            have : a * (t - r₁) * (t + r₁ + b / a) =
                (a * t ^ 2 + b * t + d) - (a * r₁ ^ 2 + b * r₁ + d) := by
              field_simp [ha]; ring
            linarith
          rcases mul_eq_zero.mp hfac with h1 | h2
          · rcases mul_eq_zero.mp h1 with h1' | h1'
            · exact absurd h1' ha
            · exact Set.mem_insert_iff.mpr (Or.inl (sub_eq_zero.mp h1'))
          · exact Set.mem_insert_iff.mpr
              (Or.inr (Set.mem_singleton_iff.mpr (by rw [neg_div]; linarith)))
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact Set.finite_empty
  let badPair (p q : Point2) : Set ℝ :=
    { t : ℝ | (-(p 0 - q 0)) * t ^ 2 + (-2 * (p 1 - q 1)) * t + (p 0 - q 0) = 0 } ∪
    { t : ℝ | (-(p 1 - q 1)) * t ^ 2 + (2 * (p 0 - q 0)) * t + (p 1 - q 1) = 0 }
  let pairSet : Finset (Point2 × Point2) := (S ×ˢ S).filter (fun pq ↦ pq.1 ≠ pq.2)
  let badAll : Set ℝ := ⋃ pq ∈ pairSet, badPair pq.1 pq.2
  have hbad_fin : badAll.Finite := by
    refine Set.Finite.biUnion pairSet.finite_toSet fun pq hpq ↦ ?_
    have hne : pq.1 ≠ pq.2 := (Finset.mem_filter.mp hpq).2
    have hcoord : pq.1 0 - pq.2 0 ≠ 0 ∨ pq.1 1 - pq.2 1 ≠ 0 := by
      by_contra hall; push Not at hall
      refine hne (by
        ext i; fin_cases i <;> [exact sub_eq_zero.mp hall.1; exact sub_eq_zero.mp hall.2])
    refine (hquad_fin _ _ _ ?_).union (hquad_fin _ _ _ ?_)
    · rcases hcoord with h | h
      · exact Or.inl (neg_ne_zero.mpr h)
      · exact Or.inr (Or.inl (mul_ne_zero (by norm_num) h))
    · rcases hcoord with h | h
      · exact Or.inr (Or.inl (mul_ne_zero (by norm_num) h))
      · exact Or.inl (neg_ne_zero.mpr h)
  obtain ⟨t, -, ht_not⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  let den : ℝ := 1 + t ^ 2
  have hden : 0 < den := by positivity
  let c : ℝ := (1 - t ^ 2) / den
  let s : ℝ := 2 * t / den
  refine ⟨c, s, ?_, fun p hp q hq hne ↦ ?_⟩
  · dsimp only [c, s, den]; field_simp [hden.ne']; ring
  · have ht_not_pq : t ∉ badPair p q := fun h ↦ ht_not (Set.mem_biUnion (x := (p, q))
      (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩)) h)
    constructor
    · intro heq
      apply ht_not_pq; left; change _ = 0
      have h1 : (1 - t ^ 2) * (p 0 - q 0) - 2 * t * (p 1 - q 1) = 0 := by
        have : c * (p 0 - q 0) - s * (p 1 - q 1) = 0 := by dsimp only [rotPt] at heq; linarith
        dsimp only [c, s] at this
        have hmul : den * ((1 - t ^ 2) / den * (p 0 - q 0) - 2 * t / den * (p 1 - q 1)) = 0 := by
          rw [this, mul_zero]
        have hsimp : den * ((1 - t ^ 2) / den * (p 0 - q 0) - 2 * t / den * (p 1 - q 1)) =
            (1 - t ^ 2) * (p 0 - q 0) - 2 * t * (p 1 - q 1) := by field_simp [hden.ne']
        linarith
      linarith
    · intro heq
      apply ht_not_pq; right; change _ = 0
      have h1 : 2 * t * (p 0 - q 0) + (1 - t ^ 2) * (p 1 - q 1) = 0 := by
        have : s * (p 0 - q 0) + c * (p 1 - q 1) = 0 := by dsimp only [rotPt] at heq; linarith
        dsimp only [c, s] at this
        have hmul : den * (2 * t / den * (p 0 - q 0) + (1 - t ^ 2) / den * (p 1 - q 1)) = 0 := by
          rw [this, mul_zero]
        have hsimp : den * (2 * t / den * (p 0 - q 0) + (1 - t ^ 2) / den * (p 1 - q 1)) =
            2 * t * (p 0 - q 0) + (1 - t ^ 2) * (p 1 - q 1) := by field_simp [hden.ne']
        linarith
      linarith

/-! ### Section 2: Signed Voronoi Bisector Segments, Non-Crossing, and Cell Constancy -/

/-- Slope of the perpendicular bisector of `u, v ∈ ℝ²` (`u.2 ≠ v.2`). -/
private noncomputable def bisSlope (u v : ℝ × ℝ) : ℝ := (u.1 - v.1) / (v.2 - u.2)

/-- Intercept of the perpendicular bisector of `u, v ∈ ℝ²` (`u.2 ≠ v.2`). -/
private noncomputable def bisIntercept (u v : ℝ × ℝ) : ℝ :=
  (v.1 ^ 2 + v.2 ^ 2 - u.1 ^ 2 - u.2 ^ 2) / (2 * (v.2 - u.2))

private lemma bisSlope_symm {u v : ℝ × ℝ} (hne : u.2 ≠ v.2) : bisSlope u v = bisSlope v u := by
  dsimp only [bisSlope]; have h1 : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2 : u.2 - v.2 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h1, h2]; ring

private lemma bisIntercept_symm {u v : ℝ × ℝ} (hne : u.2 ≠ v.2) :
    bisIntercept u v = bisIntercept v u := by
  dsimp only [bisIntercept]; have h1 : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  have h2 : u.2 - v.2 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h1, h2]; ring

private lemma dist2_eq_iff_bisector {u v : ℝ × ℝ} (hne : u.2 ≠ v.2) (x y : ℝ) :
    dist2 (x, y) u = dist2 (x, y) v ↔ y = bisSlope u v * x + bisIntercept u v := by
  have hsub : v.2 - u.2 ≠ 0 := sub_ne_zero.mpr hne.symm
  dsimp only [dist2, bisSlope, bisIntercept]
  constructor
  · intro h
    have hlin : 2 * (v.2 - u.2) * y =
        2 * (u.1 - v.1) * x + (v.1 ^ 2 + v.2 ^ 2 - u.1 ^ 2 - u.2 ^ 2) := by linarith
    field_simp [hsub]; linarith
  · intro hy
    have hmul : 2 * (v.2 - u.2) * y =
        2 * (u.1 - v.1) * x + (v.1 ^ 2 + v.2 ^ 2 - u.1 ^ 2 - u.2 ^ 2) := by
      rw [hy]; field_simp [hsub]
    linarith

/-- Open 1D domain of the signed Voronoi edge between `u` and `v` (`sgn = 1` for nearest-neighbor,
`sgn = -1` for farthest-neighbor). -/
private def signedEdgeDom (sgn : ℝ) (S' : Finset (ℝ × ℝ)) (u v : ℝ × ℝ) : Set ℝ :=
  { x : ℝ | ∀ z ∈ S', z ≠ u → z ≠ v →
      sgn * dist2 (x, bisSlope u v * x + bisIntercept u v) u <
      sgn * dist2 (x, bisSlope u v * x + bisIntercept u v) z }

private lemma signedEdgeDom_symm {sgn : ℝ} {S' : Finset (ℝ × ℝ)} {u v : ℝ × ℝ} (hne : u.2 ≠ v.2) :
    signedEdgeDom sgn S' u v = signedEdgeDom sgn S' v u := by
  ext x
  simp only [signedEdgeDom, Set.mem_ofPred_eq, bisSlope_symm hne, bisIntercept_symm hne]
  have heq : dist2 (x, bisSlope v u * x + bisIntercept v u) u =
      dist2 (x, bisSlope v u * x + bisIntercept v u) v :=
    (dist2_eq_iff_bisector hne x _).mpr (by rw [bisSlope_symm hne, bisIntercept_symm hne])
  constructor <;> (intro h z hz h1 h2; simpa [heq] using h z hz h2 h1)

/-- Along the bisector `y = a*x + b`, `sgn * (dist2 (x, y) z - dist2 (x, y) u)` is affine in `x`,
so any nonempty `signedEdgeDom` is an open interval `(lo, hi)` defining a valid `PlanarSeg`. -/
private lemma exists_seg_of_signedEdgeDom {sgn : ℝ} {S' : Finset (ℝ × ℝ)} {u v : ℝ × ℝ}
    (hne : u.2 ≠ v.2) (hdom : (signedEdgeDom sgn S' u v).Nonempty) :
    ∃ seg : PlanarSeg,
      seg.a = bisSlope u v ∧ seg.b = bisIntercept u v ∧
      (∀ x : ℝ, seg.inOpenDom x ↔ x ∈ signedEdgeDom sgn S' u v) ∧
      (∀ x : ℝ, seg.inDom x → ∀ z ∈ S',
        sgn * dist2 (x, seg.eval x) u ≤ sgn * dist2 (x, seg.eval x) z) := by
  classical
  let a := bisSlope u v
  let b := bisIntercept u v
  let coeff (z : ℝ × ℝ) : ℝ := sgn * (2 * (u.1 - z.1) + 2 * (u.2 - z.2) * a)
  let const (z : ℝ × ℝ) : ℝ :=
    sgn * (2 * (u.2 - z.2) * b + (z.1 ^ 2 + z.2 ^ 2 - u.1 ^ 2 - u.2 ^ 2))
  have hlin : ∀ (z : ℝ × ℝ) (x : ℝ),
      sgn * dist2 (x, a * x + b) z - sgn * dist2 (x, a * x + b) u = coeff z * x + const z := by
    intro z x; dsimp only [dist2, coeff, const]; ring
  let others : Finset (ℝ × ℝ) := (S'.erase u).erase v
  let loSet : Finset ℝ := (others.filter (fun z ↦ 0 < coeff z)).image (fun z ↦ -const z / coeff z)
  let hiSet : Finset ℝ := (others.filter (fun z ↦ coeff z < 0)).image (fun z ↦ -const z / coeff z)
  let lo : Option ℝ := if h : loSet.Nonempty then some (loSet.max' h) else none
  let hi : Option ℝ := if h : hiSet.Nonempty then some (hiSet.min' h) else none
  obtain ⟨x₀, hx₀⟩ := hdom
  have hlt_x0 : ∀ z ∈ others, 0 < coeff z * x₀ + const z := fun z hz ↦ by
    have hzS : z ∈ S' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz)).1
    have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
    have := hx₀ z hzS hzu hzv
    linarith [hlin z x₀]
  have hlo_lt_x0 : ∀ l, lo = some l → l < x₀ := by
    intro l hl; dsimp only [lo] at hl; split_ifs at hl with h
    injection hl with hl'; subst hl'
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (Finset.max'_mem loSet h)
    obtain ⟨hzO, hcpos⟩ := Finset.mem_filter.mp hz
    have h1 := hlt_x0 z hzO
    rw [← hzeq, div_lt_iff₀ hcpos]; linarith
  have hx0_lt_hi : ∀ r, hi = some r → x₀ < r := by
    intro r hr; dsimp only [hi] at hr; split_ifs at hr with h
    injection hr with hr'; subst hr'
    obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (Finset.min'_mem hiSet h)
    obtain ⟨hzO, hcneg⟩ := Finset.mem_filter.mp hz
    have h1 := hlt_x0 z hzO
    rw [← hzeq, lt_div_iff_of_neg hcneg]; linarith
  let seg : PlanarSeg := ⟨a, b, lo, hi, fun l r hl hr ↦ lt_trans (hlo_lt_x0 l hl) (hx0_lt_hi r hr)⟩
  have hopen_iff : ∀ x : ℝ, seg.inOpenDom x ↔ x ∈ signedEdgeDom sgn S' u v := by
    intro x
    constructor
    · rintro ⟨hlo_x, hhi_x⟩ z hzS hzu hzv
      have hzO : z ∈ others := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzS⟩⟩
      have hpos : 0 < coeff z * x + const z := by
        rcases lt_trichotomy (coeff z) 0 with hcneg | hczero | hcpos
        · have hmem : -const z / coeff z ∈ hiSet :=
            Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzO, hcneg⟩, rfl⟩
          have hne_hi : hiSet.Nonempty := ⟨_, hmem⟩
          have hr : x < hiSet.min' hne_hi := hhi_x _ (by simp [seg, hi, hne_hi])
          have hle : hiSet.min' hne_hi ≤ -const z / coeff z := Finset.min'_le hiSet _ hmem
          have hlt : x < -const z / coeff z := lt_of_lt_of_le hr hle
          have := (lt_div_iff_of_neg hcneg).mp hlt; linarith
        · have := hlt_x0 z hzO; rw [hczero, zero_mul, zero_add] at this ⊢; exact this
        · have hmem : -const z / coeff z ∈ loSet :=
            Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzO, hcpos⟩, rfl⟩
          have hne_lo : loSet.Nonempty := ⟨_, hmem⟩
          have hl : loSet.max' hne_lo < x := hlo_x _ (by simp [seg, lo, hne_lo])
          have hle : -const z / coeff z ≤ loSet.max' hne_lo := Finset.le_max' loSet _ hmem
          have hlt : -const z / coeff z < x := lt_of_le_of_lt hle hl
          have := (div_lt_iff₀ hcpos).mp hlt; linarith
      linarith [hlin z x]
    · intro hx
      constructor
      · intro l hl; dsimp only [seg, lo] at hl; split_ifs at hl with h
        injection hl with hl'; subst hl'
        obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (Finset.max'_mem loSet h)
        obtain ⟨hzO, hcpos⟩ := Finset.mem_filter.mp hz
        have hzS : z ∈ S' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzO)
        have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzO)).1
        have hzv : z ≠ v := (Finset.mem_erase.mp hzO).1
        have := hx z hzS hzu hzv
        rw [← hzeq, div_lt_iff₀ hcpos]; linarith [hlin z x]
      · intro r hr; dsimp only [seg, hi] at hr; split_ifs at hr with h
        injection hr with hr'; subst hr'
        obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp (Finset.min'_mem hiSet h)
        obtain ⟨hzO, hcneg⟩ := Finset.mem_filter.mp hz
        have hzS : z ∈ S' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hzO)
        have hzu : z ≠ u := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzO)).1
        have hzv : z ≠ v := (Finset.mem_erase.mp hzO).1
        have := hx z hzS hzu hzv
        rw [← hzeq, lt_div_iff_of_neg hcneg]; linarith [hlin z x]
  refine ⟨seg, rfl, rfl, hopen_iff, fun x hxdom z hzS ↦ ?_⟩
  by_cases hzu : z = u
  · subst hzu; exact le_rfl
  by_cases hzv : z = v
  · subst z
    have heq : dist2 (x, seg.eval x) u = dist2 (x, seg.eval x) v :=
      (dist2_eq_iff_bisector hne x _).mpr rfl
    rw [heq]
  have hzO : z ∈ others := Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, hzS⟩⟩
  have hnonneg : 0 ≤ coeff z * x + const z := by
    rcases lt_trichotomy (coeff z) 0 with hcneg | hczero | hcpos
    · have hmem : -const z / coeff z ∈ hiSet :=
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzO, hcneg⟩, rfl⟩
      have hne_hi : hiSet.Nonempty := ⟨_, hmem⟩
      have hr : x ≤ hiSet.min' hne_hi := hxdom.2 _ (by simp [seg, hi, hne_hi])
      have hle : x ≤ -const z / coeff z := hr.trans (Finset.min'_le hiSet _ hmem)
      have := (le_div_iff_of_neg hcneg).mp hle; linarith
    · have := hlt_x0 z hzO; rw [hczero, zero_mul, zero_add] at this ⊢; exact this.le
    · have hmem : -const z / coeff z ∈ loSet :=
        Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨hzO, hcpos⟩, rfl⟩
      have hne_lo : loSet.Nonempty := ⟨_, hmem⟩
      have hl : loSet.max' hne_lo ≤ x := hxdom.1 _ (by simp [seg, lo, hne_lo])
      have hle : -const z / coeff z ≤ x := (Finset.le_max' loSet _ hmem).trans hl
      have := (div_le_iff₀ hcpos).mp hle; linarith
  have := hlin z x
  change sgn * dist2 (x, a * x + b) u ≤ sgn * dist2 (x, a * x + b) z
  linarith

/-- Active unordered pairs `e = s(u, v)` having a nonempty open signed Voronoi edge. -/
private noncomputable def activeSignedEdges (sgn : ℝ) (S' : Finset (ℝ × ℝ)) :
    Finset (Sym2 (ℝ × ℝ)) := by
  classical
  exact ((S' ×ˢ S').image fun pq ↦ s(pq.1, pq.2)).filter
    (Sym2.lift ⟨fun u v ↦ u ∈ S' ∧ v ∈ S' ∧ u.2 ≠ v.2 ∧ (signedEdgeDom sgn S' u v).Nonempty,
      fun u v ↦ propext ⟨fun ⟨hu, hv, hne, hdom⟩ ↦
          ⟨hv, hu, hne.symm, signedEdgeDom_symm hne ▸ hdom⟩,
        fun ⟨hv, hu, hne, hdom⟩ ↦
          ⟨hu, hv, hne.symm, signedEdgeDom_symm hne ▸ hdom⟩⟩⟩)

private lemma mem_activeSignedEdges {sgn : ℝ} {S' : Finset (ℝ × ℝ)} {u v : ℝ × ℝ} :
    s(u, v) ∈ activeSignedEdges sgn S' ↔
      u ∈ S' ∧ v ∈ S' ∧ u.2 ≠ v.2 ∧ (signedEdgeDom sgn S' u v).Nonempty := by
  classical
  simp only [activeSignedEdges, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    Sym2.lift_mk, and_iff_right_iff_imp]
  rintro ⟨hu, hv, _, _⟩
  exact ⟨(u, v), ⟨hu, hv⟩, rfl⟩

/-- At most `|S'|^3` points in `ℝ²` can be equidistant from three pairwise distinct sites of
`S'`. -/
private lemma finite_triple_equidistant (S' : Finset (ℝ × ℝ)) :
    ({ w : ℝ × ℝ | ∃ u ∈ S', ∃ v ∈ S', ∃ z ∈ S',
        u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ dist2 w u = dist2 w v ∧ dist2 w u = dist2 w z }).Finite := by
  classical
  have huniq : ∀ u v z : ℝ × ℝ, u ≠ v → u ≠ z → v ≠ z →
      ({ w : ℝ × ℝ | dist2 w u = dist2 w v ∧ dist2 w u = dist2 w z }).Subsingleton := by
    intro u v z huv huz hvz w₁ hw₁ w₂ hw₂
    rcases hw₁ with ⟨hw₁1, hw₁2⟩
    rcases hw₂ with ⟨hw₂1, hw₂2⟩
    have h1 : (v.1 - u.1) * (w₁.1 - w₂.1) + (v.2 - u.2) * (w₁.2 - w₂.2) = 0 := by
      dsimp only [dist2] at hw₁1 hw₂1; linarith
    have h2 : (z.1 - u.1) * (w₁.1 - w₂.1) + (z.2 - u.2) * (w₁.2 - w₂.2) = 0 := by
      dsimp only [dist2] at hw₁2 hw₂2; linarith
    let D : ℝ := (v.1 - u.1) * (z.2 - u.2) - (v.2 - u.2) * (z.1 - u.1)
    by_cases hD : D = 0
    · exfalso
      have hvnz : v.1 - u.1 ≠ 0 ∨ v.2 - u.2 ≠ 0 := by
        by_contra h; push Not at h; exact huv (Prod.ext (by linarith) (by linarith))
      have hcol : ∃ t : ℝ, z.1 - u.1 = t * (v.1 - u.1) ∧ z.2 - u.2 = t * (v.2 - u.2) := by
        rcases hvnz with hv1 | hv2
        · refine ⟨(z.1 - u.1) / (v.1 - u.1), by field_simp [hv1], ?_⟩
          field_simp [hv1]; dsimp only [D] at hD; linarith
        · refine ⟨(z.2 - u.2) / (v.2 - u.2), ?_, by field_simp [hv2]⟩
          field_simp [hv2]; dsimp only [D] at hD; linarith
      obtain ⟨t, ht1, ht2⟩ := hcol
      have ht0 : t ≠ 0 := fun h ↦ by
        subst h; exact huz (Prod.ext (by linarith) (by linarith))
      have ht1' : t ≠ 1 := fun h ↦ by
        subst h; exact hvz (Prod.ext (by linarith) (by linarith))
      have hnorm : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 > 0 := by
        rcases hvnz with h | h <;> positivity
      have hid : (z.1 - u.1) ^ 2 + (z.2 - u.2) ^ 2 =
          t ^ 2 * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) := by rw [ht1, ht2]; ring
      have hdot : (w₁.1 - u.1) * (v.1 - u.1) + (w₁.2 - u.2) * (v.2 - u.2) =
          ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) / 2 := by
        dsimp only [dist2] at hw₁1; linarith
      have hdot2 : (w₁.1 - u.1) * (z.1 - u.1) + (w₁.2 - u.2) * (z.2 - u.2) =
          ((z.1 - u.1) ^ 2 + (z.2 - u.2) ^ 2) / 2 := by
        dsimp only [dist2] at hw₁2; linarith
      have hlin2 : (w₁.1 - u.1) * (z.1 - u.1) + (w₁.2 - u.2) * (z.2 - u.2) =
          t * ((w₁.1 - u.1) * (v.1 - u.1) + (w₁.2 - u.2) * (v.2 - u.2)) := by
        rw [ht1, ht2]; ring
      have hquad : t * (t - 1) * ((v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hquad with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact ht0 h'
        · exact ht1' (sub_eq_zero.mp h')
      · linarith
    · have hx : D * (w₁.1 - w₂.1) = 0 := by
        dsimp only [D]; linear_combination (z.2 - u.2) * h1 - (v.2 - u.2) * h2
      have hy : D * (w₁.2 - w₂.2) = 0 := by
        dsimp only [D]; linear_combination -(z.1 - u.1) * h1 + (v.1 - u.1) * h2
      have hx0 : w₁.1 = w₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hD)
      have hy0 : w₁.2 = w₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hD)
      exact Prod.ext hx0 hy0
  let triples := (S' ×ˢ S' ×ˢ S').filter fun t ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  refine (triples.finite_toSet.biUnion fun t ht ↦
    (huniq t.1 t.2.1 t.2.2 (Finset.mem_filter.mp ht).2.1 (Finset.mem_filter.mp ht).2.2.1
      (Finset.mem_filter.mp ht).2.2.2).finite).subset ?_
  rintro w ⟨u, hu, v, hv, z, hz, huv, huz, hvz, h1, h2⟩
  exact Set.mem_biUnion (x := (u, v, z)) (Finset.mem_coe.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hz⟩⟩, huv, huz, hvz⟩)) ⟨h1, h2⟩

/-- Unified signed Voronoi point-location builder: given `sgn ∈ {1, -1}` and an upper bound `B`
on `(activeSignedEdges sgn S').card`, constructs a `SearchDAG Point2` of size `≤ 152 * B + 2`
and worst-case query depth `≤ 21 * (Nat.log 2 (B + 4) + 1) +
  12` returning an optimal site in `S`. -/
private theorem exists_signedVoronoiPointLocation (sgn : ℝ) (hsgn : sgn ≠ 0)
    (S : Finset Point2) (hSne : S.Nonempty) (B : ℕ)
    (hB : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (rotPt c s p).1 ≠ (rotPt c s q).1 ∧ (rotPt c s p).2 ≠ (rotPt c s q).2) →
      (activeSignedEdges sgn (S.image (rotPt c s))).card ≤ B) :
    ∃ D : SearchDAG Point2,
      D.numNodes ≤ 152 * B + 2 ∧
      (∀ q : Point2, D.steps q ≤ 21 * (Nat.log 2 (B + 4) + 1) + 12) ∧
      (∀ q : Point2, D.eval q ∈ S ∧
        ∀ p ∈ S, sgn * dist q (D.eval q) ^ 2 ≤ sgn * dist q p ^ 2) := by
  classical
  obtain ⟨c, s, hunit, hdist_xy⟩ := exists_unit_rot_distinct_xy S
  let S' : Finset (ℝ × ℝ) := S.image (rotPt c s)
  have hS'ne : S'.Nonempty := hSne.image _
  have hS'_xy : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → u.1 ≠ v.1 ∧ u.2 ≠ v.2 := by
    intro u hu v hv hne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    exact hdist_xy p hp q hq fun hpq ↦ hne (congrArg _ hpq)
  let E := activeSignedEdges sgn S'
  let M := E.card
  have hMB : M ≤ B := hB c s hunit hdist_xy
  let eList := E.toList
  have heLen : eList.length = M := Finset.length_toList E
  have heNodup : eList.Nodup := Finset.nodup_toList E
  -- Extract ordered pair `(u_i, v_i)` and segment `segs i` for each `i : Fin M`.
  have hpair_ex : ∀ i : Fin M, ∃ u v : ℝ × ℝ,
      eList[i.val]'(by omega) = s(u, v) ∧
      u ∈ S' ∧ v ∈ S' ∧ u.2 ≠ v.2 ∧ (signedEdgeDom sgn S' u v).Nonempty := by
    intro i
    have hmem : eList[i.val]'(by omega) ∈ E := Finset.mem_toList.mp (List.getElem_mem _)
    generalize he : eList[i.val]'(by omega) = e at hmem ⊢
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨hu, hv, hne, hdom⟩ := mem_activeSignedEdges.mp hmem
      exact ⟨u, v, rfl, hu, hv, hne, hdom⟩
  let uOf (i : Fin M) : ℝ × ℝ := Classical.choose (hpair_ex i)
  let vOf (i : Fin M) : ℝ × ℝ := Classical.choose (Classical.choose_spec (hpair_ex i))
  have huv_spec (i : Fin M) :
      eList[i.val]'(by omega) = s(uOf i, vOf i) ∧
      uOf i ∈ S' ∧ vOf i ∈ S' ∧ (uOf i).2 ≠ (vOf i).2 ∧
      (signedEdgeDom sgn S' (uOf i) (vOf i)).Nonempty :=
    Classical.choose_spec (Classical.choose_spec (hpair_ex i))
  let segs (i : Fin M) : PlanarSeg :=
    Classical.choose (exists_seg_of_signedEdgeDom (huv_spec i).2.2.2.1 (huv_spec i).2.2.2.2)
  have hseg_spec (i : Fin M) :=
    Classical.choose_spec (exists_seg_of_signedEdgeDom (huv_spec i).2.2.2.1 (huv_spec i).2.2.2.2)
  -- NonCrossing of `segs`: distinct active edges cannot meet at an interior point of either!
  have hnc : NonCrossing segs := by
    have hhalf : ∀ (i j : Fin M), i ≠ j → ∀ x : ℝ,
        (segs i).inDom x → (segs j).inDom x → (segs i).eval x = (segs j).eval x →
        (segs i).lo = some x ∨ (segs i).hi = some x := by
      intro i j hij x hdi hdj heq
      by_contra hnot; push Not at hnot
      have hi_open : (segs i).inOpenDom x :=
        ⟨fun l hl ↦ lt_of_le_of_ne (hdi.1 l hl) (fun h ↦ hnot.1 (h ▸ hl)),
         fun r hr ↦ lt_of_le_of_ne (hdi.2 r hr) (fun h ↦ hnot.2 (h ▸ hr))⟩
      have hx_dom : x ∈ signedEdgeDom sgn S' (uOf i) (vOf i) := (hseg_spec i).2.2.1 x |>.mp hi_open
      have hj_opt := (hseg_spec j).2.2.2 x hdj
      have hbi : (segs i).eval x = bisSlope (uOf i) (vOf i) * x + bisIntercept (uOf i) (vOf i) := by
        rw [PlanarSeg.eval_eq, (hseg_spec i).1, (hseg_spec i).2.1]
      have hbj : (segs j).eval x = bisSlope (uOf j) (vOf j) * x + bisIntercept (uOf j) (vOf j) := by
        rw [PlanarSeg.eval_eq, (hseg_spec j).1, (hseg_spec j).2.1]
      have huj_eq : dist2 (x, (segs j).eval x) (uOf j) = dist2 (x, (segs j).eval x) (vOf j) :=
        (dist2_eq_iff_bisector (huv_spec j).2.2.2.1 x _).mpr hbj
      have huj_in : uOf j = uOf i ∨ uOf j = vOf i := by
        by_contra h; push Not at h
        have hlt := hx_dom (uOf j) (huv_spec j).2.1 h.1 h.2
        have hle := hj_opt (uOf i) (huv_spec i).2.1
        rw [← hbi, heq] at hlt; linarith
      have hvj_in : vOf j = uOf i ∨ vOf j = vOf i := by
        by_contra h; push Not at h
        have hlt := hx_dom (vOf j) (huv_spec j).2.2.1 h.1 h.2
        have hle := hj_opt (uOf i) (huv_spec i).2.1
        rw [← hbi, heq, ← huj_eq] at hlt; linarith
      have hne_uv : uOf j ≠ vOf j := fun h ↦ (huv_spec j).2.2.2.1 (congrArg Prod.snd h)
      have hsym : s(uOf j, vOf j) = s(uOf i, vOf i) := by
        rcases huj_in with h1 | h1 <;> rcases hvj_in with h2 | h2
        · exact absurd (h1.trans h2.symm) hne_uv
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
        · exact absurd (h1.trans h2.symm) hne_uv
      have heq_list : eList[j.val]'(by omega) = eList[i.val]'(by omega) := by
        rw [(huv_spec j).1, (huv_spec i).1, hsym]
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff heNodup).mp heq_list).symm)
    intro i j hij x hdi hdj heq
    exact ⟨hhalf i j hij x hdi hdj heq, hhalf j i hij.symm x hdj hdi heq.symm⟩
  -- Every open trapezoid `K ∈ trapKeys segs univ` has a SINGLE optimal site `u₀ ∈ S'` on all of
  -- `trapClosure K`!
  have hcell_const : ∀ K ∈ trapKeys segs Finset.univ,
      ∃ u₀ ∈ S', ∀ w ∈ trapClosure segs K, ∀ z ∈ S', sgn * dist2 w u₀ ≤ sgn * dist2 w z := by
    intro K hK
    obtain ⟨p₀, hp₀_gen, rfl⟩ := mem_trapKeys_iff.mp hK
    let R := trapRegion segs (trapKey segs Finset.univ p₀)
    have hRopen : IsOpen R := isOpen_trapRegion segs _
    have hRconv : Convex ℝ R := convex_trapRegion segs _
    have hRdisj : ∀ i : Fin M, ∀ w ∈ R, w ∉ (segs i).pointSet := fun i w hw ↦
      disjoint_trapRegion_pointSet hnc hp₀_gen hw (Finset.mem_univ i)
    -- Every nonempty open subset of `R` contains a point with a UNIQUE optimal site in `S'`.
    have hex_uniq : ∀ {U : Set (ℝ × ℝ)}, IsOpen U → U.Nonempty →
        ∃ w ∈ U, ∃ u ∈ S', ∀ z ∈ S', z ≠ u → sgn * dist2 w u < sgn * dist2 w z := by
      intro U hUo hUne
      obtain ⟨w₀, hw₀⟩ := hUne
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo w₀ hw₀
      let badY (x : ℝ) : Finset ℝ :=
        ((S' ×ˢ S').filter (fun pq ↦ pq.1 ≠ pq.2)).image fun pq ↦
          bisSlope pq.1 pq.2 * x + bisIntercept pq.1 pq.2
      obtain ⟨y, hy_mem, hy_not⟩ :=
        ((Set.Ioo_infinite (show w₀.2 - ε / 2 < w₀.2 + ε / 2 by linarith)).sdiff
          (badY w₀.1).finite_toSet).nonempty
      have hwU : (w₀.1, y) ∈ U := hball (by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq]; simp [hε],
          by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩⟩)
      obtain ⟨u, huS', hu_min⟩ := Finset.exists_min_image S' (fun z ↦ sgn * dist2 (w₀.1, y) z) hS'ne
      refine ⟨(w₀.1, y), hwU, u, huS', fun z hzS' hzu ↦ lt_of_le_of_ne (hu_min z hzS') fun heq ↦ ?_⟩
      have hd_eq : dist2 (w₀.1, y) u = dist2 (w₀.1, y) z := mul_left_cancel₀ hsgn heq
      have hne2 : u.2 ≠ z.2 := (hS'_xy u huS' z hzS' hzu.symm).2
      have hy_bis := (dist2_eq_iff_bisector hne2 w₀.1 y).mp hd_eq
      exact hy_not (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(u, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS', hzS'⟩, hzu.symm⟩,
          hy_bis.symm⟩))
    obtain ⟨w₀, hw₀R, u₀, hu₀S', hu₀_str⟩ := hex_uniq hRopen ⟨p₀, mem_trapRegion_self⟩
    -- Prove that EVERY point with a unique optimal site in `R` has the SAME optimal site `u₀`!
    have hall_uniq : ∀ w ∈ R, ∀ v₀ ∈ S',
        (∀ z ∈ S', z ≠ v₀ → sgn * dist2 w v₀ < sgn * dist2 w z) → v₀ = u₀ := by
      intro w₁ hw₁R v₀ hv₀S' hv₀_str
      by_contra hne_uv
      have hne_w : w₁ ≠ w₀ := fun h ↦ by
        subst h; linarith [hu₀_str v₀ hv₀S' hne_uv, hv₀_str u₀ hu₀S' (Ne.symm hne_uv)]
      -- Open balls around `w₀` and `w₁` inside `R` where `u₀` and `v₀` stay strictly optimal.
      have hopen_opt : ∀ (c₀ : ℝ × ℝ) (u : ℝ × ℝ), c₀ ∈ R → u ∈ S' →
          (∀ z ∈ S', z ≠ u → sgn * dist2 c₀ u < sgn * dist2 c₀ z) →
          ∃ δ > 0, ∀ x, dist x c₀ < δ → x ∈ R ∧
            ∀ z ∈ S', z ≠ u → sgn * dist2 x u < sgn * dist2 x z := by
        intro c₀ u hc₀ hu hstr
        have hcont : ∀ z : ℝ × ℝ, Continuous fun x : ℝ × ℝ ↦ sgn * dist2 x z := fun z ↦ by
          dsimp only [dist2]; fun_prop
        let O : Set (ℝ × ℝ) := R ∩ ⋂ z ∈ S'.erase u, { x | sgn * dist2 x u < sgn * dist2 x z }
        have hOo : IsOpen O := hRopen.inter (isOpen_biInter_finset fun z _ ↦
          isOpen_lt (hcont u) (hcont z))
        have hc₀O : c₀ ∈ O := ⟨hc₀, Set.mem_iInter₂.mpr fun z hz ↦
          hstr z (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1⟩
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hOo c₀ hc₀O
        refine ⟨δ, hδ, fun x hx ↦ ?_⟩
        have hxO := hb hx
        exact ⟨hxO.1, fun z hz hzu ↦ Set.mem_iInter₂.mp hxO.2 z (Finset.mem_erase.mpr ⟨hzu, hz⟩)⟩
      obtain ⟨δ₀, hδ₀, hB₀⟩ := hopen_opt w₀ u₀ hw₀R hu₀S' hu₀_str
      obtain ⟨δ₁, hδ₁, hB₁⟩ := hopen_opt w₁ v₀ hw₁R hv₀S' hv₀_str
      let δ := min δ₀ δ₁
      have hδ : 0 < δ := lt_min hδ₀ hδ₁
      -- Nonzero normal vector `n = (-(w₁.2 - w₀.2), w₁.1 - w₀.1)` perpendicular to `w₁ - w₀`.
      let d : ℝ × ℝ := (w₁.1 - w₀.1, w₁.2 - w₀.2)
      let n : ℝ × ℝ := (-d.2, d.1)
      have hd_nz : d.1 ^ 2 + d.2 ^ 2 > 0 := by
        have : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
          by_contra h; push Not at h; exact hne_w (Prod.ext (by dsimp [d] at h; linarith)
            (by dsimp [d] at h; linarith))
        rcases this with h | h <;> positivity
      let L : ℝ := max (|n.1|) (|n.2|) + 1
      have hL : 0 < L := by positivity
      -- For `a ∈ (-δ/L, δ/L)`, the parallel segment `γ_a(t) = (1-t)(w₀+a·n) + t(w₁+a·n)` lies in
      -- `R`.
      let γ (a t : ℝ) : ℝ × ℝ := (w₀.1 + a * n.1 + t * d.1, w₀.2 + a * n.2 + t * d.2)
      -- Different `a` give disjoint lines (since `⟨γ a t - w₀, n⟩ = a * (d.1^2 + d.2^2)`!).
      have hproj : ∀ a t : ℝ, (γ a t).1 * n.1 + (γ a t).2 * n.2 =
          (w₀.1 * n.1 + w₀.2 * n.2) + a * (d.1 ^ 2 + d.2 ^ 2) := fun a t ↦ by
        dsimp only [γ, n]; ring
      let badA : Set ℝ := (fun w : ℝ × ℝ ↦
        ((w.1 * n.1 + w.2 * n.2) - (w₀.1 * n.1 + w₀.2 * n.2)) / (d.1 ^ 2 + d.2 ^ 2)) ''
        { w : ℝ × ℝ | ∃ u ∈ S', ∃ v ∈ S', ∃ z ∈ S',
          u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ dist2 w u = dist2 w v ∧ dist2 w u = dist2 w z }
      have hbadA_fin : badA.Finite := (finite_triple_equidistant S').image _
      obtain ⟨a, ha_mem, ha_not⟩ :=
        ((Set.Ioo_infinite (show -(δ / L) < δ / L by have := div_pos hδ hL; linarith)).sdiff
          hbadA_fin).nonempty
      have ha_abs : |a| < δ / L := abs_lt.mpr ha_mem
      have hdist_shift : ∀ c₀ : ℝ × ℝ, dist (c₀.1 + a * n.1, c₀.2 + a * n.2) c₀ < δ := fun c₀ ↦ by
        rw [Prod.dist_eq, max_lt_iff]
        have h1 : |a| * L < δ := (lt_div_iff₀ hL).mp ha_abs
        constructor
        · rw [Real.dist_eq, show c₀.1 + a * n.1 - c₀.1 = a * n.1 by ring, abs_mul]
          have : |n.1| ≤ L := le_trans (le_max_left _ _) (by linarith)
          nlinarith [abs_nonneg a]
        · rw [Real.dist_eq, show c₀.2 + a * n.2 - c₀.2 = a * n.2 by ring, abs_mul]
          have : |n.2| ≤ L := le_trans (le_max_right _ _) (by linarith)
          nlinarith [abs_nonneg a]
      have hγ0 := hB₀ (γ a 0) (lt_of_lt_of_le (by
        have heq : γ a 0 = (w₀.1 + a * n.1, w₀.2 + a * n.2) := by ext <;> simp [γ]
        rw [heq]; exact hdist_shift w₀) (min_le_left _ _))
      have hγ1 := hB₁ (γ a 1) (lt_of_lt_of_le (by
        have heq : γ a 1 = (w₁.1 + a * n.1, w₁.2 + a * n.2) := by ext <;> dsimp [γ, d] <;> ring
        rw [heq]; exact hdist_shift w₁) (min_le_right _ _))
      -- Every `γ a t` for `t ∈ [0, 1]` lies in `R` by convexity!
      have hγ_in : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ a t ∈ R := fun t ht ↦ by
        have hcomb : γ a t = (1 - t) • γ a 0 + t • γ a 1 := by
          ext <;> simp [γ, d] <;> ring
        rw [hcomb]
        exact hRconv hγ0.1 hγ1.1 (by linarith [ht.2]) ht.1 (by ring)
      -- Let `t* = sSup { t ∈ [0, 1] | ∀ z ∈ S', sgn * dist2 (γ a t) u₀ ≤ sgn * dist2 (γ a t) z }`.
      let Tset : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 |
        ∀ z ∈ S', sgn * dist2 (γ a t) u₀ ≤ sgn * dist2 (γ a t) z }
      have h0T : (0 : ℝ) ∈ Tset := ⟨⟨le_rfl, zero_le_one⟩, fun z hz ↦ by
        by_cases hzu : z = u₀; · subst hzu; exact le_rfl
        · exact (hγ0.2 z hz hzu).le⟩
      have hTclosed : IsClosed Tset := by
        have hcont : ∀ z : ℝ × ℝ, Continuous fun t : ℝ ↦ sgn * dist2 (γ a t) z := fun z ↦ by
          dsimp only [dist2, γ]; fun_prop
        have heq : Tset = Set.Icc (0 : ℝ) 1 ∩ ⋂ z ∈ S',
            { t : ℝ | sgn * dist2 (γ a t) u₀ ≤ sgn * dist2 (γ a t) z } := by
          ext t; simp [Tset]
        rw [heq]
        exact isClosed_Icc.inter (isClosed_biInter fun z _ ↦ isClosed_le (hcont u₀) (hcont z))
      let ts : ℝ := sSup Tset
      have hbdd : BddAbove Tset := ⟨1, fun _ ht ↦ ht.1.2⟩
      have hts_mem : ts ∈ Tset := hTclosed.csSup_mem ⟨0, h0T⟩ hbdd
      have hts_lt1 : ts < 1 := lt_of_le_of_ne hts_mem.1.2 fun heq ↦ by
        have := hts_mem.2 v₀ hv₀S'; rw [heq] at this
        linarith [hγ1.2 u₀ hu₀S' (Ne.symm hne_uv)]
      -- At `w* = γ a ts`, some other site `u₁ ≠ u₀` MUST tie with `u₀` (else `u₀` stays strictly
      -- optimal past `ts`)!
      have htie : ∃ u₁ ∈ S', u₁ ≠ u₀ ∧ sgn * dist2 (γ a ts) u₁ = sgn * dist2 (γ a ts) u₀ := by
        by_contra hno; push Not at hno
        have hstr : ∀ z ∈ S', z ≠ u₀ → sgn * dist2 (γ a ts) u₀ < sgn * dist2 (γ a ts) z :=
          fun z hz hzu ↦ lt_of_le_of_ne (hts_mem.2 z hz) (hno z hz hzu).symm
        obtain ⟨δs, hδs, hBs⟩ := hopen_opt (γ a ts) u₀ (hγ_in ts hts_mem.1) hu₀S' hstr
        let step := min ((1 - ts) / 2) (δs / (2 * (|d.1| + |d.2| + 1)))
        have hstep : 0 < step := lt_min (by linarith) (div_pos hδs (by positivity))
        have hdist_s : dist (γ a (ts + step)) (γ a ts) < δs := by
          rw [Prod.dist_eq, max_lt_iff]
          have h1 : step ≤ δs / (2 * (|d.1| + |d.2| + 1)) := min_le_right _ _
          have h2 : step * (|d.1| + |d.2| + 1) ≤ δs / 2 := by
            have hpos : (0 : ℝ) < |d.1| + |d.2| + 1 := by positivity
            have := (le_div_iff₀ (show (0 : ℝ) < 2 * (|d.1| + |d.2| + 1) by positivity)).mp h1
            linarith
          constructor
          · rw [Real.dist_eq, show (γ a (ts + step)).1 - (γ a ts).1 = step * d.1 by dsimp [γ]; ring,
              abs_mul, abs_of_pos hstep]; nlinarith [abs_nonneg d.2]
          · rw [Real.dist_eq, show (γ a (ts + step)).2 - (γ a ts).2 = step * d.2 by dsimp [γ]; ring,
              abs_mul, abs_of_pos hstep]; nlinarith [abs_nonneg d.1]
        have hmem_s : ts + step ∈ Tset :=
          ⟨⟨by linarith [hts_mem.1.1], by linarith [min_le_left ((1 - ts) / 2) (δs / (2 * (|d.1| +
            |d.2| + 1)))]⟩,
           fun z hz ↦ by
            by_cases hzu : z = u₀; · subst hzu; exact le_rfl
            · exact ((hBs _ hdist_s).2 z hz hzu).le⟩
        linarith [le_csSup hbdd hmem_s]
      obtain ⟨u₁, hu₁S', hu₁_ne, hu₁_eq⟩ := htie
      -- Since `a ∉ badA`, `γ a ts` is NOT equidistant to any 3rd site `z ∉ {u₀, u₁}`!
      have hdom_ts : (γ a ts).1 ∈ signedEdgeDom sgn S' u₀ u₁ := by
        have hne2 : u₀.2 ≠ u₁.2 := (hS'_xy u₀ hu₀S' u₁ hu₁S' hu₁_ne.symm).2
        have hdeq : dist2 (γ a ts) u₀ = dist2 (γ a ts) u₁ := mul_left_cancel₀ hsgn hu₁_eq.symm
        have hy_eq : (γ a ts).2 = bisSlope u₀ u₁ * (γ a ts).1 + bisIntercept u₀ u₁ :=
          (dist2_eq_iff_bisector hne2 _ _).mp hdeq
        intro z hzS' hzu0 hzu1
        have hle := hts_mem.2 z hzS'
        rw [← hy_eq]
        refine lt_of_le_of_ne hle fun heq ↦ ha_not ?_
        refine ⟨γ a ts, ⟨u₀, hu₀S', u₁, hu₁S', z, hzS', hu₁_ne.symm, hzu0.symm, hzu1.symm,
          hdeq, mul_left_cancel₀ hsgn heq⟩, ?_⟩
        dsimp only
        rw [hproj a ts]; field_simp [hd_nz.ne']; ring
      -- Thus `γ a ts` lies on an active edge `segs i`, contradicting `hRdisj`!
      have hne2 : u₀.2 ≠ u₁.2 := (hS'_xy u₀ hu₀S' u₁ hu₁S' hu₁_ne.symm).2
      have he_mem : s(u₀, u₁) ∈ E := mem_activeSignedEdges.mpr ⟨hu₀S', hu₁S', hne2, ⟨_, hdom_ts⟩⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr he_mem)
      let i : Fin M := ⟨idx, heLen ▸ hidx⟩
      have hsym_i : s(uOf i, vOf i) = s(u₀, u₁) := (huv_spec i).1.symm.trans hget
      have hdom_i : (γ a ts).1 ∈ signedEdgeDom sgn S' (uOf i) (vOf i) := by
        rcases Sym2.eq_iff.mp hsym_i with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rwa [h1, h2]
        · rw [h1, h2, signedEdgeDom_symm hne2.symm]; exact hdom_ts
      have hbi : (segs i).eval (γ a ts).1 = (γ a ts).2 := by
        have hdeq : dist2 (γ a ts) u₀ = dist2 (γ a ts) u₁ := mul_left_cancel₀ hsgn hu₁_eq.symm
        have hy0 := (dist2_eq_iff_bisector hne2 _ _).mp hdeq
        rw [PlanarSeg.eval_eq, (hseg_spec i).1, (hseg_spec i).2.1]
        rcases Sym2.eq_iff.mp hsym_i with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, ← hy0]
        · rw [h1, h2, bisSlope_symm hne2.symm, bisIntercept_symm hne2.symm, ← hy0]
      have hi_open : (segs i).inOpenDom (γ a ts).1 := ((hseg_spec i).2.2.1 _).mpr hdom_i
      have hi_dom : (segs i).inDom (γ a ts).1 :=
        ⟨fun l hl ↦ (hi_open.1 l hl).le, fun r hr ↦ (hi_open.2 r hr).le⟩
      exact hRdisj i (γ a ts) (hγ_in ts hts_mem.1) ⟨hi_dom, hbi.symm⟩
    -- By continuity & density of unique-optimal points in `R`, `u₀` is optimal on all of
    -- `trapClosure K`!
    refine ⟨u₀, hu₀S', fun w hw z hzS' ↦ ?_⟩
    -- Show `w ∈ closure R`, then approximate `w` by unique-optimal points in `R`!
    have hw_cl : w ∈ closure R := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      -- Pull `w ∈ trapClosure K` slightly toward `p₀ ∈ R` along `(1 - t) w + t p₀`!
      let t := min (1 / 2 : ℝ) (ε / (2 * (dist p₀ w + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      let x : ℝ × ℝ := ((1 - t) * w.1 + t * p₀.1, (1 - t) * w.2 + t * p₀.2)
      have hxR : x ∈ R := by
        have hpR : p₀ ∈ R := mem_trapRegion_self
        refine ⟨fun l hl ↦ by have := hw.1 l hl; have := hpR.1 l hl; dsimp [x]; nlinarith,
          fun r hr ↦ by have := hw.2.1 r hr; have := hpR.2.1 r hr; dsimp [x]; nlinarith,
          fun b hb ↦ by
            have h1 := hw.2.2.1 b hb; have h2 := hpR.2.2.1 b hb
            simp only [PlanarSeg.eval_eq, x] at h1 h2 ⊢; nlinarith,
          fun t' ht' ↦ by
            have h1 := hw.2.2.2 t' ht'; have h2 := hpR.2.2.2 t' ht'
            simp only [PlanarSeg.eval_eq, x] at h1 h2 ⊢; nlinarith⟩
      refine ⟨x, hxR, ?_⟩
      have hd_le : dist w x ≤ t * dist p₀ w := by
        rw [Prod.dist_eq, Prod.dist_eq, max_le_iff]
        constructor
        · rw [Real.dist_eq, show w.1 - x.1 = t * (w.1 - p₀.1) by dsimp [x]; ring, abs_mul,
            abs_of_pos ht0]
          exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_max_left _ _) ht0.le
        · rw [Real.dist_eq, show w.2 - x.2 = t * (w.2 - p₀.2) by dsimp [x]; ring, abs_mul,
            abs_of_pos ht0]
          exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_max_right _ _) ht0.le
      have ht_le : t ≤ ε / (2 * (dist p₀ w + 1)) := min_le_right _ _
      have hmul : t * (dist p₀ w + 1) ≤ ε / 2 := by
        have := (le_div_iff₀ (show (0 : ℝ) < 2 * (dist p₀ w + 1) by positivity)).mp ht_le
        linarith
      nlinarith [dist_nonneg (x := p₀) (y := w)]
    -- Now every `x ∈ R` has `sgn * dist2 x u₀ ≤ sgn * dist2 x z` (by density of unique-optimal
    -- points in `R`)!
    have hopt_R : ∀ x ∈ R, sgn * dist2 x u₀ ≤ sgn * dist2 x z := by
      intro x hxR
      have hcont : Continuous fun y : ℝ × ℝ ↦ sgn * dist2 y z - sgn * dist2 y u₀ := by
        dsimp only [dist2]; fun_prop
      by_contra hlt; push Not at hlt
      have hopen : IsOpen (R ∩ { y | sgn * dist2 y z - sgn * dist2 y u₀ < 0 }) :=
        hRopen.inter (isOpen_lt hcont continuous_const)
      obtain ⟨y, ⟨hyR, hylt⟩, v, hvS', hv_str⟩ :=
        hex_uniq hopen ⟨x, hxR, by change sgn * dist2 x z - sgn * dist2 x u₀ < 0; linarith⟩
      have hveq : v = u₀ := hall_uniq y hyR v hvS' hv_str
      subst v
      by_cases hzu : z = u₀
      · subst z; change sgn * dist2 y u₀ - sgn * dist2 y u₀ < 0 at hylt; linarith
      · have := hv_str z hzS' hzu; change sgn * dist2 y z - sgn * dist2 y u₀ < 0 at hylt; linarith
    have hcl_set : IsClosed { y : ℝ × ℝ | sgn * dist2 y u₀ ≤ sgn * dist2 y z } :=
      isClosed_le (by dsimp only [dist2]; fun_prop) (by dsimp only [dist2]; fun_prop)
    exact closure_minimal (s := R) (t := { y | sgn * dist2 y u₀ ≤ sgn * dist2 y z })
      hopt_R hcl_set hw_cl
  -- Build the `SearchDAG Point2` by labeling each `K ∈ trapKeys segs univ` with its unrotated
  -- optimal site!
  let p_def : Point2 := hSne.choose
  let label (K : TrapKey M) : Point2 :=
    if hK : K ∈ trapKeys segs Finset.univ then unrotPt c s (Classical.choose (hcell_const K hK))
    else p_def
  obtain ⟨D, hcos, hsin, hnum, hsteps, heval⟩ :=
    exists_planarPointLocation segs hnc c s hunit label
  refine ⟨D, hnum.trans (by omega), fun q ↦ (hsteps q).trans ?_, fun q ↦ ?_⟩
  · have hlog_mono : Nat.log 2 (M + 4) ≤ Nat.log 2 (B + 4) := Nat.log_mono_right (by omega)
    omega
  · obtain ⟨K, hK, hq_cl, hev⟩ := heval q
    have hspec := Classical.choose_spec (hcell_const K hK)
    set u₀ := Classical.choose (hcell_const K hK)
    have hlab : D.eval q = unrotPt c s u₀ := by
      rw [hev]; dsimp only [label]; simp only [hK, ↓reduceDIte]; rfl
    rw [hlab]
    obtain ⟨p₀, hp₀S, hp₀_eq⟩ := Finset.mem_image.mp hspec.1
    have hunrot_eq : unrotPt c s u₀ = p₀ := by rw [← hp₀_eq, unrotPt_rotPt hunit]
    refine ⟨hunrot_eq ▸ hp₀S, fun p hpS ↦ ?_⟩
    have hrot_eq : (D.rotX q, D.rotY q) = rotPt c s q := by
      ext <;> simp [SearchDAG.rotX_eq, SearchDAG.rotY_eq, rotPt, hcos, hsin]
    have hopt := hspec.2 (rotPt c s q) (hrot_eq ▸ hq_cl) (rotPt c s p)
      (Finset.mem_image_of_mem _ hpS)
    rw [← dist_sq_rotPt hunit q p, ← dist_sq_rotPt hunit q (unrotPt c s u₀),
      rotPt_unrotPt hunit]
    exact hopt

/-! ### Section 3: Nearest-Neighbor Voronoi Point Location (`VD(S)`) -/

/-- **Nearest-Neighbor Voronoi Point Location**: For every finite nonempty planar point set `S`,
there exists a deterministic `SearchDAG` with `≤ 456 * |S| + 2` nodes and worst-case query time
`≤ 21 * (Nat.log 2 (3 * |S| + 4) + 1) + 12` returning an exact nearest neighbor of `q` in `S`. -/
theorem exists_voronoiPointLocation (S : Finset Point2) (hSne : S.Nonempty) :
    ∃ D : SearchDAG Point2,
      D.numNodes ≤ 456 * S.card + 2 ∧
      (∀ q : Point2, D.steps q ≤ 21 * (Nat.log 2 (3 * S.card + 4) + 1) + 12) ∧
      (∀ q : Point2, D.eval q ∈ S ∧ ∀ p ∈ S, dist q (D.eval q) ≤ dist q p) := by
  classical
  have hB : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (rotPt c s p).1 ≠ (rotPt c s q).1 ∧ (rotPt c s p).2 ≠ (rotPt c s q).2) →
      (activeSignedEdges 1 (S.image (rotPt c s))).card ≤ 3 * S.card := by
    intro c s hunit _
    let f : Sym2 (ℝ × ℝ) → Sym2 Point2 := Sym2.map (unrotPt c s)
    have hinj : Set.InjOn f (activeSignedEdges 1 (S.image (rotPt c s))) := by
      intro e₁ _ e₂ _ heq
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have heq' : s(unrotPt c s u₁, unrotPt c s v₁) = s(unrotPt c s u₂, unrotPt c s v₂) := heq
          rcases Sym2.eq_iff.mp heq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hu := congrArg (rotPt c s) h1; have hv := congrArg (rotPt c s) h2
            rw [rotPt_unrotPt hunit, rotPt_unrotPt hunit] at hu hv; rw [hu, hv]
          · have hu := congrArg (rotPt c s) h1; have hv := congrArg (rotPt c s) h2
            rw [rotPt_unrotPt hunit, rotPt_unrotPt hunit] at hu hv; rw [hu, hv, Sym2.eq_swap]
    have hmaps : Set.MapsTo f (activeSignedEdges 1 (S.image (rotPt c s))) (delaunayEdges S) := by
      intro e he
      revert he; refine Sym2.ind (fun u v ↦ fun he ↦ ?_) e
      obtain ⟨hu, hv, hne2, ⟨x, hx⟩⟩ := mem_activeSignedEdges.mp (Finset.mem_coe.mp he)
      obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hv
      have hpq : p ≠ q := fun h ↦ hne2 (congrArg (fun z ↦ (rotPt c s z).2) h)
      have hf_eq : f s(rotPt c s p, rotPt c s q) = s(p, q) := by
        change s(unrotPt c s (rotPt c s p), unrotPt c s (rotPt c s q)) = s(p, q)
        rw [unrotPt_rotPt hunit, unrotPt_rotPt hunit]
      rw [Finset.mem_coe, hf_eq, mk_mem_delaunayEdges_iff, isDelaunayEdge_iff]
      let w : ℝ × ℝ := (x, bisSlope (rotPt c s p) (rotPt c s q) * x +
        bisIntercept (rotPt c s p) (rotPt c s q))
      let ctr : Point2 := unrotPt c s w
      have hdw_eq : dist2 w (rotPt c s p) = dist2 w (rotPt c s q) :=
        (dist2_eq_iff_bisector hne2 x _).mpr rfl
      have hdp : dist ctr p ^ 2 = dist2 w (rotPt c s p) := by
        rw [← dist_sq_rotPt hunit, rotPt_unrotPt hunit]
      have hdq : dist ctr q ^ 2 = dist2 w (rotPt c s q) := by
        rw [← dist_sq_rotPt hunit, rotPt_unrotPt hunit]
      have hdp_eq_dq : dist ctr p = dist ctr q :=
        (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
      have hRpos : 0 < dist ctr p := by
        by_contra h0; push Not at h0
        have h1 : dist ctr p = 0 := le_antisymm h0 dist_nonneg
        have h2 : dist ctr q = 0 := hdp_eq_dq.symm.trans h1
        exact hpq ((dist_eq_zero.mp h1).symm.trans (dist_eq_zero.mp h2))
      refine ⟨hpS, hqS, hpq, ctr, dist ctr p, hRpos, rfl, hdp_eq_dq.symm, fun z hzS hzp hzq ↦ ?_⟩
      have hz_lt := hx (rotPt c s z) (Finset.mem_image_of_mem _ hzS)
        (fun h ↦ hzp (rotPt_injective hunit h)) (fun h ↦ hzq (rotPt_injective hunit h))
      have hdz : dist ctr z ^ 2 = dist2 w (rotPt c s z) := by
        rw [← dist_sq_rotPt hunit, rotPt_unrotPt hunit]
      have hsq : dist ctr p ^ 2 < dist ctr z ^ 2 := by linarith
      nlinarith [dist_nonneg (x := ctr) (y := p), dist_nonneg (x := ctr) (y := z)]
    exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (card_delaunayEdges_le_three_mul S)
  obtain ⟨D, hnum, hsteps, heval⟩ := exists_signedVoronoiPointLocation 1 one_ne_zero S hSne
    (3 * S.card) hB
  refine ⟨D, hnum.trans (by omega), hsteps, fun q ↦ ⟨(heval q).1, fun p hp ↦ ?_⟩⟩
  have hsq : dist q (D.eval q) ^ 2 ≤ dist q p ^ 2 := by simpa using (heval q).2 p hp
  nlinarith [dist_nonneg (x := q) (y := D.eval q), dist_nonneg (x := q) (y := p)]

/-! ### Section 4: Farthest-Neighbor Voronoi Point Location (`FVD(S)`) -/

/-- Any simple graph on `Fin k` with no crossing pair of chords `a < b < c < d` has at most
`2 * k` edges (sharp bound `2 * k - 3` for `k ≥ 2`). -/
private lemma card_nonCrossing_chord_graph_le :
    ∀ (k : ℕ) (E : Finset (Fin k × Fin k)),
      (∀ e ∈ E, e.1.val < e.2.val) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val)) →
      E.card ≤ 2 * k := by
  -- Prove the sharper `k ≥ 2 → E.card ≤ 2 * k - 3` by strong induction on `k`!
  have hsharp : ∀ (k : ℕ), 2 ≤ k → ∀ (E : Finset (Fin k × Fin k)),
      (∀ e ∈ E, e.1.val < e.2.val) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E, ¬ (e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val)) →
      E.card ≤ 2 * k - 3 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk2 E hlt hnc
      classical
      by_cases hchord : ∃ e ∈ E, e.1.val + 1 < e.2.val ∧ ¬ (e.1.val = 0 ∧ e.2.val = k - 1)
      · obtain ⟨⟨a, c⟩, hac_mem, hac_gap, hac_not_outer⟩ := hchord
        have ha_lt_c : a.val < c.val := hlt _ hac_mem
        have hc_lt_k : c.val < k := c.isLt
        -- Split `Fin k` along chord `(a, c)` into `V₁ = [a, c]` (`k₁ = c - a + 1`) and
        -- `V₂ = [0, a] ∪ [c, k-1]` (`k₂ = k - (c - a) + 1`), both strictly `< k` and `≥ 3`!
        let k₁ : ℕ := c.val - a.val + 1
        let k₂ : ℕ := k - (c.val - a.val) + 1
        have hgap : a.val + 1 < c.val := hac_gap
        have hk1_lt : k₁ < k := by
          dsimp only [k₁]
          by_cases ha0 : a.val = 0
          · have hcne : c.val ≠ k - 1 := fun hc ↦ hac_not_outer ⟨ha0, hc⟩
            omega
          · omega
        have hk2_lt : k₂ < k := by dsimp only [k₂]; omega
        have hk1_ge : 2 ≤ k₁ := by dsimp only [k₁]; omega
        have hk2_ge : 2 ≤ k₂ := by dsimp only [k₂]; omega
        let E1 : Finset (Fin k × Fin k) := E.filter fun e ↦ a.val ≤ e.1.val ∧ e.2.val ≤ c.val
        let E2 : Finset (Fin k × Fin k) :=
          E.filter fun e ↦ (e.2.val ≤ a.val) ∨ (c.val ≤ e.1.val) ∨ (e.1.val ≤ a.val ∧
            c.val ≤ e.2.val)
        -- Every edge of `E` lies in `E1 ∪ E2`, and `(a, c) ∈ E1 ∩ E2`.
        have hsub : E ⊆ E1 ∪ E2 := by
          intro e he
          have he_lt : e.1.val < e.2.val := hlt e he
          by_cases h1 : a.val ≤ e.1.val ∧ e.2.val ≤ c.val
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, h1⟩)
          · apply Finset.mem_union_right; refine Finset.mem_filter.mpr ⟨he, ?_⟩
            by_cases hle_a : e.2.val ≤ a.val
            · exact Or.inl hle_a
            by_cases hge_c : c.val ≤ e.1.val
            · exact Or.inr (Or.inl hge_c)
            right; right
            constructor
            · by_contra hgt_a; push Not at hgt_a
              have hgt_c : c.val < e.2.val := by omega
              have h1c : e.1.val < c.val := by omega
              exact hnc (a, c) hac_mem e he ⟨hgt_a, h1c, hgt_c⟩
            · by_contra hlt_c; push Not at hlt_c
              have hlt_a : e.1.val < a.val := by omega
              have ha2 : a.val < e.2.val := by omega
              exact hnc e he (a, c) hac_mem ⟨hlt_a, ha2, hlt_c⟩
        have hac_inter : (a, c) ∈ E1 ∩ E2 := Finset.mem_inter.mpr
          ⟨Finset.mem_filter.mpr ⟨hac_mem, le_rfl, le_rfl⟩,
           Finset.mem_filter.mpr ⟨hac_mem, Or.inr (Or.inr ⟨le_rfl, le_rfl⟩)⟩⟩
        -- Map `E1` injectively into `Fin k₁ × Fin k₁` via `x ↦ x - a`.
        let f1 (e : Fin k × Fin k) : Fin k₁ × Fin k₁ :=
          if h : a.val ≤ e.1.val ∧ e.1.val < e.2.val ∧ e.2.val ≤ c.val then
            (⟨e.1.val - a.val, by dsimp only [k₁]; omega⟩,
             ⟨e.2.val - a.val, by dsimp only [k₁]; omega⟩)
          else (⟨0, by omega⟩, ⟨0, by omega⟩)
        have hE1_card : E1.card ≤ 2 * k₁ - 3 := by
          have hinj1 : Set.InjOn f1 E1 := by
            intro e₁ he₁ e₂ he₂ heq
            obtain ⟨he1E, h1a, h1b⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
            obtain ⟨he2E, h2a, h2b⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
            have hc1 : a.val ≤ e₁.1.val ∧ e₁.1.val < e₁.2.val ∧ e₁.2.val ≤ c.val :=
              ⟨h1a, hlt e₁ he1E, h1b⟩
            have hc2 : a.val ≤ e₂.1.val ∧ e₂.1.val < e₂.2.val ∧ e₂.2.val ≤ c.val :=
              ⟨h2a, hlt e₂ he2E, h2b⟩
            simp only [f1, hc1, hc2, and_self, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
          have hcard1 : E1.card = (E1.image f1).card := (Finset.card_image_of_injOn hinj1).symm
          rw [hcard1]
          refine ih k₁ hk1_lt hk1_ge (E1.image f1) ?_ ?_
          · intro p hp
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨heE, h1a, h1b⟩ := Finset.mem_filter.mp he
            have hc1 : a.val ≤ e.1.val ∧ e.1.val < e.2.val ∧ e.2.val ≤ c.val :=
              ⟨h1a, hlt e heE, h1b⟩
            simp only [f1, hc1, and_self, ↓reduceDIte]; omega
          · intro p₁ hp₁ p₂ hp₂ hcr
            obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hp₁
            obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hp₂
            obtain ⟨he1E, h1a, h1b⟩ := Finset.mem_filter.mp he₁
            obtain ⟨he2E, h2a, h2b⟩ := Finset.mem_filter.mp he₂
            have hc1 : a.val ≤ e₁.1.val ∧ e₁.1.val < e₁.2.val ∧ e₁.2.val ≤ c.val :=
              ⟨h1a, hlt e₁ he1E, h1b⟩
            have hc2 : a.val ≤ e₂.1.val ∧ e₂.1.val < e₂.2.val ∧ e₂.2.val ≤ c.val :=
              ⟨h2a, hlt e₂ he2E, h2b⟩
            simp only [f1, hc1, hc2, and_self, ↓reduceDIte] at hcr
            exact hnc e₁ he1E e₂ he2E ⟨by omega, by omega, by omega⟩
        -- Map `E2` injectively into `Fin k₂ × Fin k₂` via `v ↦ if v ≤ a then v else v - (c - a) +
        -- 1`.
        let mapV2 (v : ℕ) : ℕ := if v ≤ a.val then v else v - (c.val - a.val) + 1
        let f2 (e : Fin k × Fin k) : Fin k₂ × Fin k₂ :=
          if h : (e.2.val ≤ a.val) ∨ (c.val ≤ e.1.val) ∨ (e.1.val ≤ a.val ∧ c.val ≤ e.2.val) then
            (⟨mapV2 e.1.val, by dsimp only [mapV2, k₂]; have := e.1.isLt; split_ifs <;> omega⟩,
             ⟨mapV2 e.2.val, by dsimp only [mapV2, k₂]; have := e.2.isLt; split_ifs <;> omega⟩)
          else (⟨0, by omega⟩, ⟨0, by omega⟩)
        have hE2_card : E2.card ≤ 2 * k₂ - 3 := by
          have hinj2 : Set.InjOn f2 E2 := by
            intro e₁ he₁ e₂ he₂ heq
            obtain ⟨he1E, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
            obtain ⟨he2E, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
            have hlt1 := hlt e₁ he1E; have hlt2 := hlt e₂ he2E
            simp only [f2, h1, h2, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
            have h1_eq : e₁.1.val = e₂.1.val := by
              dsimp only [mapV2] at heq; rcases h1 with h1 | h1 | ⟨h1a, _⟩ <;>
                rcases h2 with h2 | h2 | ⟨h2a, _⟩ <;> split_ifs at heq <;> omega
            have h2_eq : e₁.2.val = e₂.2.val := by
              dsimp only [mapV2] at heq; rcases h1 with h1 | h1 | ⟨_, h1b⟩ <;>
                rcases h2 with h2 | h2 | ⟨_, h2b⟩ <;> split_ifs at heq <;> omega
            exact Prod.ext (Fin.ext h1_eq) (Fin.ext h2_eq)
          have hcard2 : E2.card = (E2.image f2).card := (Finset.card_image_of_injOn hinj2).symm
          rw [hcard2]
          refine ih k₂ hk2_lt hk2_ge (E2.image f2) ?_ ?_
          · intro p hp
            obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
            obtain ⟨heE, h2⟩ := Finset.mem_filter.mp he
            have := hlt e heE
            simp only [f2, h2, ↓reduceDIte, mapV2]
            rcases h2 with h | h | ⟨h1, h2⟩ <;> split_ifs <;> omega
          · intro p₁ hp₁ p₂ hp₂ hcr
            obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hp₁
            obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_image.mp hp₂
            obtain ⟨he1E, h1⟩ := Finset.mem_filter.mp he₁
            obtain ⟨he2E, h2⟩ := Finset.mem_filter.mp he₂
            have hlt1 := hlt e₁ he1E; have hlt2 := hlt e₂ he2E
            simp only [f2, h1, h2, ↓reduceDIte, mapV2] at hcr
            have hcr' : e₁.1.val < e₂.1.val ∧ e₂.1.val < e₁.2.val ∧ e₁.2.val < e₂.2.val := by
              rcases h1 with h1 | h1 | ⟨h1a, h1b⟩ <;> rcases h2 with h2 | h2 | ⟨h2a, h2b⟩ <;>
                split_ifs at hcr <;> omega
            exact hnc e₁ he1E e₂ he2E hcr'
        have hunion := Finset.card_union_add_card_inter E1 E2
        have hle_u : E.card ≤ (E1 ∪ E2).card := Finset.card_le_card hsub
        have hinter_pos : 1 ≤ (E1 ∩ E2).card := Finset.card_pos.mpr ⟨(a, c), hac_inter⟩
        omega
      · -- No internal chord: every edge has `e.2 = e.1 + 1` or `(e.1, e.2) = (0, k - 1)`.
        push Not at hchord
        have hsub : E ⊆ insert (⟨0, by omega⟩, ⟨k - 1, by omega⟩)
            (Finset.univ.image fun i : Fin (k - 1) ↦ (⟨i.val, by omega⟩, ⟨i.val +
              1, by omega⟩)) := by
          intro e he
          have he_lt := hlt e he
          by_cases h1 : e.1.val + 1 < e.2.val
          · have houter := hchord e he h1
            exact Finset.mem_insert.mpr (Or.inl (Prod.ext (Fin.ext houter.1) (Fin.ext houter.2)))
          · apply Finset.mem_insert_of_mem
            exact Finset.mem_image.mpr ⟨⟨e.1.val, by omega⟩, Finset.mem_univ _,
              Prod.ext (Fin.ext rfl) (Fin.ext (by change e.1.val + 1 = e.2.val; omega))⟩
        have hcard_rhs : (insert ((⟨0, by omega⟩ : Fin k), (⟨k - 1, by omega⟩ : Fin k))
            (Finset.univ.image fun i : Fin (k - 1) ↦
              ((⟨i.val, by omega⟩ : Fin k), (⟨i.val + 1, by omega⟩ : Fin k)))).card ≤ k := by
          calc _ ≤ (Finset.univ.image fun i : Fin (k - 1) ↦
                ((⟨i.val, by omega⟩ : Fin k), (⟨i.val + 1, by omega⟩ : Fin k))).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ (Finset.univ : Finset (Fin (k - 1))).card + 1 :=
              Nat.add_le_add_right Finset.card_image_le 1
            _ = k := by simp; omega
        by_cases hk2_eq : k = 2
        · subst hk2_eq
          have hsub1 : E ⊆ {(⟨0, by omega⟩, ⟨1, by omega⟩)} := fun e he ↦ by
            have := hlt e he; have := e.1.isLt; have := e.2.isLt
            simp only [Finset.mem_singleton]
            exact Prod.ext (Fin.ext (by change e.1.val = 0; omega))
              (Fin.ext (by change e.2.val = 1; omega))
          exact (Finset.card_le_card hsub1).trans (by simp)
        · exact (Finset.card_le_card hsub).trans (by omega)
  intro k E hlt hnc
  by_cases hk2 : 2 ≤ k
  · exact (hsharp k hk2 E hlt hnc).trans (by omega)
  · have hemp : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have := hlt e he; have := e.2.isLt; omega
    simp [hemp]

private def orient2 (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private lemma convex_quad_diagonals_cross {a b c d : ℝ × ℝ}
    (ho_abc : 0 < orient2 a b c) (ho_acd : 0 < orient2 a c d)
    (ho_abd : 0 < orient2 a b d) (ho_bcd : 0 < orient2 b c d) :
    ∃ t s : ℝ, 0 < t ∧ t < 1 ∧ 0 < s ∧ s < 1 ∧
      (1 - t) * a.1 + t * c.1 = (1 - s) * b.1 + s * d.1 ∧
      (1 - t) * a.2 + t * c.2 = (1 - s) * b.2 + s * d.2 := by
  let den : ℝ := orient2 a b c + orient2 a c d
  have hden : 0 < den := add_pos ho_abc ho_acd
  have hden2 : orient2 a b d + orient2 b c d = den := by dsimp only [den, orient2]; ring
  let t : ℝ := orient2 a b d / den
  let s : ℝ := orient2 a b c / den
  refine ⟨t, s, div_pos ho_abd hden, (div_lt_one hden).mpr (by linarith),
    div_pos ho_abc hden, (div_lt_one hden).mpr (by linarith), ?_, ?_⟩
  · dsimp only [t, s]; field_simp [hden.ne']; dsimp only [den, orient2]; ring
  · dsimp only [t, s]; field_simp [hden.ne']; dsimp only [den, orient2]; ring

/-- If `q` lies in the convex hull of `{u₀, p, r}` with `p ≠ r` and all of `{u₀, p, r}` lie inside
the closed disk `B(ctr, √rad)` while `q` lies on its boundary, contradiction by strict convexity. -/
private lemma orient2_pos_of_enclosing {u₀ p q r ctr : ℝ × ℝ} {rad : ℝ}
    (h1 : 0 < orient2 u₀ p q) (h2 : 0 < orient2 u₀ q r) (h3 : 0 < orient2 u₀ p r)
    (hpr : p.1 ≠ r.1) (hrq : dist2 ctr q = rad)
    (hdu0 : dist2 ctr u₀ ≤ rad) (hdp : dist2 ctr p ≤ rad) (hdr : dist2 ctr r ≤ rad) :
    0 < orient2 p q r := by
  by_contra hle; push Not at hle
  have hid : orient2 u₀ p q + orient2 u₀ q r - orient2 u₀ p r = orient2 p q r := by
    dsimp only [orient2]; ring
  let α : ℝ := orient2 u₀ q r / orient2 u₀ p r
  let β : ℝ := orient2 u₀ p q / orient2 u₀ p r
  have hα : 0 < α := div_pos h2 h3
  have hβ : 0 < β := div_pos h1 h3
  have hsum : α + β ≤ 1 := by
    dsimp only [α, β]; rw [← add_div, div_le_one h3]; linarith
  have hq1 : q.1 = (1 - α - β) * u₀.1 + α * p.1 + β * r.1 := by
    dsimp only [α, β]; field_simp [h3.ne']; dsimp only [orient2]; ring
  have hq2 : q.2 = (1 - α - β) * u₀.2 + α * p.2 + β * r.2 := by
    dsimp only [α, β]; field_simp [h3.ne']; dsimp only [orient2]; ring
  have hconv3 : dist2 ctr q +
      α * β * dist2 p r + (1 - α - β) * α * dist2 u₀ p +
      (1 - α - β) * β * dist2 u₀ r =
      (1 - α - β) * dist2 ctr u₀ + α * dist2 ctr p + β * dist2 ctr r := by
    dsimp only [dist2]; rw [hq1, hq2]; ring
  have hdpr : 0 < dist2 p r := by dsimp only [dist2]; positivity
  have hdu0p : 0 ≤ dist2 u₀ p := by dsimp only [dist2]; positivity
  have hdu0r : 0 ≤ dist2 u₀ r := by dsimp only [dist2]; positivity
  rw [hrq] at hconv3
  nlinarith [mul_pos (mul_pos hα hβ) hdpr,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hsum) hα.le) hdu0p,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hsum) hβ.le) hdu0r]

/-- Bound `(activeSignedEdges (-1) S').card ≤ 2 * S'.card` via non-crossing chords on the hull. -/
private lemma fvd_activeSignedEdges_le (S' : Finset (ℝ × ℝ))
    (hS'_xy : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → u.1 ≠ v.1 ∧ u.2 ≠ v.2) :
    (activeSignedEdges (-1) S').card ≤ 2 * S'.card := by
  classical
  let E := activeSignedEdges (-1) S'
  have hcirc : ∀ u v : ℝ × ℝ, s(u, v) ∈ E →
      ∃ ctr : ℝ × ℝ, ∃ r : ℝ, dist2 ctr u = r ∧ dist2 ctr v = r ∧
        ∀ z ∈ S', z ≠ u → z ≠ v → dist2 ctr z < r := by
    intro u v huv
    obtain ⟨_, _, hne2, ⟨x, hx⟩⟩ := mem_activeSignedEdges.mp huv
    let ctr : ℝ × ℝ := (x, bisSlope u v * x + bisIntercept u v)
    have heq : dist2 ctr u = dist2 ctr v := (dist2_eq_iff_bisector hne2 x _).mpr rfl
    refine ⟨ctr, dist2 ctr u, rfl, heq.symm, fun z hz hzu hzv ↦ ?_⟩
    have := hx z hz hzu hzv; linarith
  let H : Finset (ℝ × ℝ) := S'.filter fun u ↦ ∃ v ∈ S', s(u, v) ∈ E
  have hH_sub : H ⊆ S' := Finset.filter_subset _ _
  have hH_card_le : H.card ≤ S'.card := Finset.card_le_card hH_sub
  by_cases hHne : H.Nonempty
  · have hstrict_ext : ∀ u ∈ H, ∀ a ∈ S', ∀ b ∈ S', a ≠ u → b ≠ u →
        ∀ t : ℝ, 0 ≤ t → t ≤ 1 → u ≠ ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) := by
      intro u hu a ha b hb hau hbu t ht0 ht1 heq
      obtain ⟨_, v, hvS', huvE⟩ := Finset.mem_filter.mp hu
      obtain ⟨ctr, r, hru, hrv, hstr⟩ := hcirc u v huvE
      have ha_le : dist2 ctr a ≤ r := by
        by_cases hav : a = v; · rw [hav, hrv]
        · exact (hstr a ha hau hav).le
      have hb_le : dist2 ctr b ≤ r := by
        by_cases hbv : b = v; · rw [hbv, hrv]
        · exact (hstr b hb hbu hbv).le
      have hstrict_conv : dist2 ctr ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) +
          t * (1 - t) * dist2 a b = (1 - t) * dist2 ctr a + t * dist2 ctr b := by
        dsimp only [dist2]; ring
      rw [← heq, hru] at hstrict_conv
      by_cases hab : a = b
      · subst hab; exact hau (by rw [heq]; ext <;> ring)
      · have hdab : 0 < dist2 a b := by
          have : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
            by_contra h; push Not at h; exact hab (Prod.ext h.1 h.2)
          dsimp only [dist2]; rcases this with h | h <;> positivity
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦
          hau (by rw [heq, ← h]; ext <;> ring)
        have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 fun h ↦
          hbu (by rw [heq, h]; ext <;> ring)
        nlinarith [mul_pos ht_pos (sub_pos.mpr ht_lt1)]
    obtain ⟨u₀, hu₀H, hu₀_min⟩ := Finset.exists_min_image H Prod.fst hHne
    have hu₀_lt : ∀ u ∈ H, u ≠ u₀ → u₀.1 < u.1 := fun u hu hne ↦
      lt_of_le_of_ne (hu₀_min u hu) (hS'_xy u₀ (hH_sub hu₀H) u (hH_sub hu) hne.symm).1
    let slope (u : ℝ × ℝ) : ℝ := (u.2 - u₀.2) / (u.1 - u₀.1)
    have hslope_inj : ∀ u ∈ H, u ≠ u₀ → ∀ v ∈ H, v ≠ u₀ → slope u = slope v → u = v := by
      intro u hu hu0 v hv hv0 hseq
      by_contra huv
      have hux : 0 < u.1 - u₀.1 := sub_pos.mpr (hu₀_lt u hu hu0)
      have hvx : 0 < v.1 - u₀.1 := sub_pos.mpr (hu₀_lt v hv hv0)
      rcases lt_or_gt_of_ne (hS'_xy u (hH_sub hu) v (hH_sub hv) huv).1 with hlt | hgt
      · let t : ℝ := (u.1 - u₀.1) / (v.1 - u₀.1)
        have ht0 : 0 ≤ t := (div_pos hux hvx).le
        have ht1 : t ≤ 1 := (div_le_one hvx).mpr (by linarith)
        refine hstrict_ext u hu u₀ (hH_sub hu₀H) v (hH_sub hv) hu0.symm (Ne.symm huv) t ht0 ht1 ?_
        ext
        · dsimp only [t]; field_simp [hvx.ne']; ring
        · have hcross : (u.2 - u₀.2) * (v.1 - u₀.1) = (v.2 - u₀.2) * (u.1 - u₀.1) := by
            dsimp only [slope] at hseq; field_simp [hux.ne', hvx.ne'] at hseq; linarith
          dsimp only [t]; field_simp [hvx.ne']; linarith
      · let t : ℝ := (v.1 - u₀.1) / (u.1 - u₀.1)
        have ht0 : 0 ≤ t := (div_pos hvx hux).le
        have ht1 : t ≤ 1 := (div_le_one hux).mpr (by linarith)
        refine hstrict_ext v hv u₀ (hH_sub hu₀H) u (hH_sub hu) hv0.symm huv t ht0 ht1 ?_
        ext
        · dsimp only [t]; field_simp [hux.ne']; ring
        · have hcross : (u.2 - u₀.2) * (v.1 - u₀.1) = (v.2 - u₀.2) * (u.1 - u₀.1) := by
            dsimp only [slope] at hseq; field_simp [hux.ne', hvx.ne'] at hseq; linarith
          dsimp only [t]; field_simp [hux.ne']; linarith
    let key (u : ℝ × ℝ) : ℝ :=
      if u = u₀ then
        if h : (H.erase u₀).Nonempty then ((H.erase u₀).image slope).min' (h.image _) - 1 else 0
      else slope u
    have hkey_inj : Set.InjOn key H := by
      intro u hu v hv heq
      have huH := Finset.mem_coe.mp hu; have hvH := Finset.mem_coe.mp hv
      by_cases hu0 : u = u₀ <;> by_cases hv0 : v = u₀
      · exact hu0.trans hv0.symm
      · exfalso; simp only [key, hu0, hv0, ↓reduceIte] at heq
        have hne : (H.erase u₀).Nonempty := ⟨v, Finset.mem_erase.mpr ⟨hv0, hvH⟩⟩
        simp only [hne, ↓reduceDIte] at heq
        have := Finset.min'_le ((H.erase u₀).image slope) (slope v)
          (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv0, hvH⟩, rfl⟩)
        linarith
      · exfalso; simp only [key, hu0, hv0, ↓reduceIte] at heq
        have hne : (H.erase u₀).Nonempty := ⟨u, Finset.mem_erase.mpr ⟨hu0, huH⟩⟩
        simp only [hne, ↓reduceDIte] at heq
        have := Finset.min'_le ((H.erase u₀).image slope) (slope u)
          (Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨hu0, huH⟩, rfl⟩)
        linarith
      · simp only [key, hu0, hv0, ↓reduceIte] at heq
        exact hslope_inj u huH hu0 v hvH hv0 heq
    let rank (u : ℝ × ℝ) : ℕ := (H.filter (fun v ↦ key v < key u)).card
    have hrank_lt : ∀ u ∈ H, rank u < H.card := fun u hu ↦
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun heq ↦ by
          have := Finset.mem_filter.mp (heq ▸ hu); exact lt_irrefl _ this.2⟩)
    have hrank_lt_iff : ∀ u ∈ H, ∀ v ∈ H, rank u < rank v ↔ key u < key v := by
      have hdir : ∀ u ∈ H, ∀ v ∈ H, key u < key v → rank u < rank v := fun u hu v hv hlt ↦
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun w hw ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1,
              lt_trans (Finset.mem_filter.mp hw).2 hlt⟩,
           fun heq ↦ by
            have hu_in : u ∈ H.filter (fun w ↦ key w < key v) := Finset.mem_filter.mpr ⟨hu, hlt⟩
            rw [← heq] at hu_in; exact lt_irrefl _ (Finset.mem_filter.mp hu_in).2⟩)
      intro u hu v hv
      constructor
      · intro hrlt
        rcases lt_trichotomy (key u) (key v) with h | h | h
        · exact h
        · exfalso; rw [hkey_inj hu hv h] at hrlt; exact lt_irrefl _ hrlt
        · exfalso; linarith [hdir v hv u hu h]
      · exact hdir u hu v hv
    have horient_pos : ∀ p ∈ H, ∀ q ∈ H, ∀ r ∈ H,
        key p < key q → key q < key r → 0 < orient2 p q r := by
      intro p hp q hq r hr hpq hqr
      have hne_pq : p ≠ q := fun h ↦ by subst h; exact lt_irrefl _ hpq
      have hne_pr : p ≠ r := fun h ↦ by subst h; linarith
      have hu0_case : ∀ x ∈ H, ∀ y ∈ H, x ≠ u₀ → y ≠ u₀ → slope x < slope y →
          0 < orient2 u₀ x y := by
        intro x hx y hy hx0 hy0 hxy
        have h1 : 0 < x.1 - u₀.1 := sub_pos.mpr (hu₀_lt x hx hx0)
        have h2 : 0 < y.1 - u₀.1 := sub_pos.mpr (hu₀_lt y hy hy0)
        have hid : orient2 u₀ x y = (x.1 - u₀.1) * (y.1 - u₀.1) * (slope y - slope x) := by
          dsimp only [orient2, slope]; field_simp [h1.ne', h2.ne']
        rw [hid]; exact mul_pos (mul_pos h1 h2) (sub_pos.mpr hxy)
      have hq0 : q ≠ u₀ := fun h ↦ by
        subst q
        have hne : (H.erase u₀).Nonempty := ⟨p, Finset.mem_erase.mpr ⟨hne_pq, hp⟩⟩
        simp only [key, hne_pq, ↓reduceIte, hne, ↓reduceDIte] at hpq
        have := Finset.min'_le ((H.erase u₀).image slope) (slope p)
          (Finset.mem_image.mpr ⟨p, Finset.mem_erase.mpr ⟨hne_pq, hp⟩, rfl⟩)
        linarith
      have hr0 : r ≠ u₀ := fun h ↦ by
        subst r
        have hne : (H.erase u₀).Nonempty := ⟨q, Finset.mem_erase.mpr ⟨hq0, hq⟩⟩
        simp only [key, hq0, ↓reduceIte, hne, ↓reduceDIte] at hqr
        have := Finset.min'_le ((H.erase u₀).image slope) (slope q)
          (Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hq0, hq⟩, rfl⟩)
        linarith
      by_cases hp0 : p = u₀
      · subst hp0
        simp only [key, hq0, hr0, ↓reduceIte] at hqr
        exact hu0_case q hq r hr hq0 hr0 hqr
      · simp only [key, hp0, hq0, hr0, ↓reduceIte] at hpq hqr
        obtain ⟨_, v, hvS', hqvE⟩ := Finset.mem_filter.mp hq
        obtain ⟨ctr, rad, hrq, hrv, hstr⟩ := hcirc q v hqvE
        have hle_pt : ∀ w ∈ S', dist2 ctr w ≤ rad := fun w hw ↦ by
          by_cases hwq : w = q; · rw [hwq, hrq]
          by_cases hwv : w = v; · rw [hwv, hrv]
          exact (hstr w hw hwq hwv).le
        exact orient2_pos_of_enclosing
          (hu0_case p hp q hq hp0 hq0 hpq)
          (hu0_case q hq r hr hq0 hr0 hqr)
          (hu0_case p hp r hr hp0 hr0 (lt_trans hpq hqr))
          (hS'_xy p (hH_sub hp) r (hH_sub hr) hne_pr).1
          hrq (hle_pt u₀ (hH_sub hu₀H)) (hle_pt p (hH_sub hp)) (hle_pt r (hH_sub hr))
    let F : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (H ×ˢ H).filter (fun pq ↦ rank pq.1 < rank pq.2 ∧ s(pq.1, pq.2) ∈ E)
    let toRk : { pq // pq ∈ F } → Fin H.card × Fin H.card := fun x ↦
      have hmem := Finset.mem_product.mp (Finset.mem_filter.mp x.2).1
      (⟨rank x.1.1, hrank_lt x.1.1 hmem.1⟩, ⟨rank x.1.2, hrank_lt x.1.2 hmem.2⟩)
    let E_rk : Finset (Fin H.card × Fin H.card) := F.attach.image toRk
    have hErk_le : E_rk.card ≤ 2 * H.card := by
      refine card_nonCrossing_chord_graph_le H.card E_rk ?_ ?_
      · intro e he
        obtain ⟨⟨⟨u, v⟩, huv⟩, _, rfl⟩ := Finset.mem_image.mp he
        exact (Finset.mem_filter.mp huv).2.1
      · intro e₁ he₁ e₂ he₂ hcr
        obtain ⟨⟨⟨a, c⟩, hac⟩, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨⟨⟨b, d⟩, hbd⟩, _, rfl⟩ := Finset.mem_image.mp he₂
        obtain ⟨hprod1, _, hacE⟩ := Finset.mem_filter.mp hac
        obtain ⟨hprod2, _, hbdE⟩ := Finset.mem_filter.mp hbd
        obtain ⟨ha, hc⟩ := Finset.mem_product.mp hprod1
        obtain ⟨hb, hd⟩ := Finset.mem_product.mp hprod2
        have hab : key a < key b := (hrank_lt_iff a ha b hb).mp hcr.1
        have hbc : key b < key c := (hrank_lt_iff b hb c hc).mp hcr.2.1
        have hcd : key c < key d := (hrank_lt_iff c hc d hd).mp hcr.2.2
        obtain ⟨t, s, ht0, ht1, hs0, hs1, hx_eq, hy_eq⟩ := convex_quad_diagonals_cross
          (horient_pos a ha b hb c hc hab hbc)
          (horient_pos a ha c hc d hd (lt_trans hab hbc) hcd)
          (horient_pos a ha b hb d hd hab (lt_trans hbc hcd))
          (horient_pos b hb c hc d hd hbc hcd)
        obtain ⟨ctr₁, r₁, hr1a, hr1c, hstr1⟩ := hcirc a c hacE
        obtain ⟨ctr₂, r₂, hr2b, hr2d, hstr2⟩ := hcirc b d hbdE
        have hne_ab : a ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hab
        have hne_ad : a ≠ d := fun h ↦ by subst h; linarith
        have hne_cb : c ≠ b := fun h ↦ by subst h; exact lt_irrefl _ hbc
        have hne_cd : c ≠ d := fun h ↦ by subst h; exact lt_irrefl _ hcd
        let f (p : ℝ × ℝ) : ℝ := (dist2 ctr₁ p - r₁) - (dist2 ctr₂ p - r₂)
        have hfa : 0 < f a := by dsimp only [f]; linarith [hstr2 a (hH_sub ha) hne_ab hne_ad]
        have hfc : 0 < f c := by dsimp only [f]; linarith [hstr2 c (hH_sub hc) hne_cb hne_cd]
        have hfb : f b < 0 := by
          dsimp only [f]; linarith [hstr1 b (hH_sub hb) hne_ab.symm hne_cb.symm]
        have hfd : f d < 0 := by
          dsimp only [f]; linarith [hstr1 d (hH_sub hd) hne_ad.symm hne_cd.symm]
        have haff : ∀ (p q : ℝ × ℝ) (u : ℝ),
            f ((1 - u) * p.1 + u * q.1, (1 - u) * p.2 + u * q.2) = (1 - u) * f p + u * f q := by
          intro p q u; dsimp only [f, dist2]; ring
        have h1 : 0 < f ((1 - t) * a.1 + t * c.1, (1 - t) * a.2 + t * c.2) := by
          rw [haff]; nlinarith
        have h2 : f ((1 - s) * b.1 + s * d.1, (1 - s) * b.2 + s * d.2) < 0 := by
          rw [haff]; nlinarith
        rw [hx_eq, hy_eq] at h1; linarith
    have hE_le_Erk : E.card ≤ E_rk.card := by
      let g (e : Fin H.card × Fin H.card) : Sym2 (ℝ × ℝ) :=
        if h : ∃ u ∈ H, ∃ v ∈ H, rank u = e.1.val ∧ rank v = e.2.val then
          s(Classical.choose h, Classical.choose (Classical.choose_spec h).2)
        else s((0, 0), (0, 0))
      have hsurj : E ⊆ E_rk.image g := by
        intro e he
        revert he; refine Sym2.ind (fun u v ↦ fun he ↦ ?_) e
        obtain ⟨huS', hvS', hne2, _⟩ := mem_activeSignedEdges.mp he
        have huH : u ∈ H := Finset.mem_filter.mpr ⟨huS', v, hvS', he⟩
        have hvH : v ∈ H := Finset.mem_filter.mpr ⟨hvS', u, huS', Sym2.eq_swap ▸ he⟩
        have huv : u ≠ v := fun h ↦ hne2 (congrArg Prod.snd h)
        have hrk_ne : rank u ≠ rank v := fun h ↦ by
          have hk_eq : key u = key v := by
            rcases lt_trichotomy (key u) (key v) with hlt | heq | hgt
            · exfalso; exact ((hrank_lt_iff u huH v hvH).mpr hlt).ne h
            · exact heq
            · exfalso; exact ((hrank_lt_iff v hvH u huH).mpr hgt).ne h.symm
          exact huv (hkey_inj huH hvH hk_eq)
        have hmk : ∀ {a b : ℝ × ℝ}, a ∈ H → b ∈ H → rank a < rank b → s(a, b) ∈ E →
            s(a, b) ∈ E_rk.image g := by
          intro a b ha hb hrab habE
          have hflt : (a, b) ∈ F :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hrab, habE⟩
          let p : Fin H.card × Fin H.card := toRk ⟨(a, b), hflt⟩
          have hp_mem : p ∈ E_rk :=
            Finset.mem_image.mpr ⟨⟨(a, b), hflt⟩, Finset.mem_attach _ _, rfl⟩
          refine Finset.mem_image.mpr ⟨p, hp_mem, ?_⟩
          have hex : ∃ u' ∈ H, ∃ v' ∈ H, rank u' = p.1.val ∧ rank v' = p.2.val :=
            ⟨a, ha, b, hb, rfl, rfl⟩
          simp only [g, hex, ↓reduceDIte]
          obtain ⟨hu'H, hv'spec⟩ := Classical.choose_spec hex
          obtain ⟨hv'H, hru', hrv'⟩ := Classical.choose_spec hv'spec
          have huniq_rk : ∀ x ∈ H, ∀ y ∈ H, rank x = rank y → x = y := fun x hx y hy hr ↦ by
            apply hkey_inj hx hy
            rcases lt_trichotomy (key x) (key y) with hlt | heq | hgt
            · exact absurd hr ((hrank_lt_iff x hx y hy).mpr hlt).ne
            · exact heq
            · exact absurd hr.symm ((hrank_lt_iff y hy x hx).mpr hgt).ne
          have h1 := huniq_rk _ hu'H a ha hru'
          have h2 := huniq_rk _ hv'H b hb hrv'
          exact congrArg₂ (fun x y ↦ s(x, y)) h1 h2
        rcases lt_or_gt_of_ne hrk_ne with hlt | hgt
        · exact hmk huH hvH hlt he
        · rw [Sym2.eq_swap]; exact hmk hvH huH hgt (Sym2.eq_swap ▸ he)
      exact (Finset.card_le_card hsurj).trans Finset.card_image_le
    exact hE_le_Erk.trans (hErk_le.trans (by omega))
  · have hE_emp : E = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨hu, hv, _, _⟩ := mem_activeSignedEdges.mp he
        exact hHne ⟨u, Finset.mem_filter.mpr ⟨hu, v, hv, he⟩⟩
    change E.card ≤ 2 * S'.card
    simp [hE_emp]

/-- **Farthest-Neighbor Voronoi Point Location**: For every finite nonempty planar point set `S`,
there exists a deterministic `SearchDAG` with `≤ 304 * |S| + 2` nodes and worst-case query time
`≤ 21 * (Nat.log 2 (2 * |S| + 4) + 1) + 12` returning an exact farthest neighbor of `q` in `S`. -/
theorem exists_farthestVoronoiPointLocation (S : Finset Point2) (hSne : S.Nonempty) :
    ∃ D : SearchDAG Point2,
      D.numNodes ≤ 304 * S.card + 2 ∧
      (∀ q : Point2, D.steps q ≤ 21 * (Nat.log 2 (2 * S.card + 4) + 1) + 12) ∧
      (∀ q : Point2, D.eval q ∈ S ∧ ∀ p ∈ S, dist q p ≤ dist q (D.eval q)) := by
  classical
  have hB : ∀ c s : ℝ, c ^ 2 + s ^ 2 = 1 →
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (rotPt c s p).1 ≠ (rotPt c s q).1 ∧ (rotPt c s p).2 ≠ (rotPt c s q).2) →
      (activeSignedEdges (-1) (S.image (rotPt c s))).card ≤ 2 * S.card := by
    intro c s hunit hdist_xy
    have hcard : (S.image (rotPt c s)).card = S.card :=
      Finset.card_image_of_injective S (rotPt_injective hunit)
    rw [← hcard]
    refine fvd_activeSignedEdges_le (S.image (rotPt c s)) fun u hu v hv hne ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
    exact hdist_xy p hp q hq fun h ↦ hne (congrArg _ h)
  obtain ⟨D, hnum, hsteps, heval⟩ := exists_signedVoronoiPointLocation (-1) (by norm_num) S hSne
    (2 * S.card) hB
  refine ⟨D, hnum.trans (by omega), hsteps, fun q ↦ ⟨(heval q).1, fun p hp ↦ ?_⟩⟩
  have hsq : dist q p ^ 2 ≤ dist q (D.eval q) ^ 2 := by
    have := (heval q).2 p hp; linarith
  nlinarith [dist_nonneg (x := q) (y := D.eval q), dist_nonneg (x := q) (y := p)]

end Papers.arxiv_2404_04065
