module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami (Angshuman R.
   Goswami), István Szalkai, "Convex Sequence and Convex Polygon", arXiv:2404.12095 (v1),
   https://arxiv.org/abs/2404.12095v1. Original paper copyright (c) 2024 the authors, licensed under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Topology.PL.Interval
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fractional Mediant Inequalities, Planar Epigraphs, and Piecewise-Linear Slopes

Foundational inequalities and piecewise-linear convexity theory for `arXiv:2404.12095v1`
(*Convex Sequence and Convex Polygon* by Angshuman R. Goswami and István Szalkai, Section 1,
lines 150–256).

We formalize the finite fractional mediant inequality over linearly ordered fields together with
its two-term specialization and real arithmetic and harmonic mean corollaries, the planar epigraph
and hypograph characterizations of convex and concave real functions on
`EuclideanSpace ℝ (Fin 2)`, and the barycentric formula, cell-slope constancy, secant-slope
sandwich, slope-monotonicity convexity and concavity criteria, supporting nodal lines, and upper
endpoint chord inequality for the polygonal nodal interpolant `TauCeti.polygonalInterp`.

## Main declarations

- **Fractional mediant and mean inequalities**:
  - `Papers.arxiv_2404_12095.sum_pos_of_pos`,
    `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum`,
    `Papers.arxiv_2404_12095.sum_div_sum_le_sup'_div`,
    `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum_and_le_sup'_div`
  - `Papers.arxiv_2404_12095.div_le_add_div_add`,
    `Papers.arxiv_2404_12095.add_div_add_le_div`
  - `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum_fin`,
    `Papers.arxiv_2404_12095.sum_div_sum_le_sup'_div_fin`,
    `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum_and_le_sup'_div_fin`
  - `Papers.arxiv_2404_12095.inf'_le_arithmeticMean_and_le_sup'`,
    `Papers.arxiv_2404_12095.sum_one_div_pos`,
    `Papers.arxiv_2404_12095.inf'_le_harmonicMean_and_le_sup'`
- **Planar epigraph, hypograph, and secant-slope characterizations**:
  - `Papers.arxiv_2404_12095.convexOn_iff_secant_slope_mono`,
    `Papers.arxiv_2404_12095.concaveOn_iff_secant_slope_anti`
  - `Papers.arxiv_2404_12095.planarEpigraph`,
    `Papers.arxiv_2404_12095.planarEpigraph_def`,
    `Papers.arxiv_2404_12095.mem_planarEpigraph_iff`,
    `Papers.arxiv_2404_12095.convexOn_iff_convex_planarEpigraph`
  - `Papers.arxiv_2404_12095.planarHypograph`,
    `Papers.arxiv_2404_12095.planarHypograph_def`,
    `Papers.arxiv_2404_12095.mem_planarHypograph_iff`,
    `Papers.arxiv_2404_12095.concaveOn_iff_convex_planarHypograph`
- **Polygonal nodal interpolant slopes and convexity**:
  - `Papers.arxiv_2404_12095.nodalSlope`,
    `Papers.arxiv_2404_12095.nodalSlope_def`,
    `Papers.arxiv_2404_12095.nodalSlope_neg`
  - `Papers.arxiv_2404_12095.polygonalInterp_barycentric`,
    `Papers.arxiv_2404_12095.polygonalInterp_secant_eq_nodalSlope`,
    `Papers.arxiv_2404_12095.nodalSlope_le_secant_and_secant_le_nodalSlope`
  - `Papers.arxiv_2404_12095.convexOn_polygonalInterp_Icc_iff`,
    `Papers.arxiv_2404_12095.concaveOn_polygonalInterp_Icc_iff`
  - `Papers.arxiv_2404_12095.nodal_line_le_polygonalInterp`,
    `Papers.arxiv_2404_12095.polygonalInterp_le_chord`

## Source correspondence

- ,  (`main.tex`, lines 152–173):
  `Papers.arxiv_2404_12095.sum_pos_of_pos`,
  `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum`,
  `Papers.arxiv_2404_12095.sum_div_sum_le_sup'_div`,
  `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum_and_le_sup'_div`,
  `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum_fin`,
  `Papers.arxiv_2404_12095.sum_div_sum_le_sup'_div_fin`,
  `Papers.arxiv_2404_12095.inf'_div_le_sum_div_sum_and_le_sup'_div_fin`.
-  (`main.tex`, lines 157–164):
  `Papers.arxiv_2404_12095.div_le_add_div_add`,
  `Papers.arxiv_2404_12095.add_div_add_le_div`.
- Arithmetic and harmonic mean corollaries (`main.tex`, lines 174–182):
  `Papers.arxiv_2404_12095.inf'_le_arithmeticMean_and_le_sup'`,
  `Papers.arxiv_2404_12095.sum_one_div_pos`,
  `Papers.arxiv_2404_12095.inf'_le_harmonicMean_and_le_sup'`.
-  and epigraph/hypograph recalls (`main.tex`, lines 184–194):
  `Papers.arxiv_2404_12095.convexOn_iff_secant_slope_mono`,
  `Papers.arxiv_2404_12095.concaveOn_iff_secant_slope_anti`,
  `Papers.arxiv_2404_12095.planarEpigraph`,
  `Papers.arxiv_2404_12095.convexOn_iff_convex_planarEpigraph`,
  `Papers.arxiv_2404_12095.planarHypograph`,
  `Papers.arxiv_2404_12095.concaveOn_iff_convex_planarHypograph`.
-  (`main.tex`, lines 207–209):
  `Papers.arxiv_2404_12095.nodalSlope`,
  `Papers.arxiv_2404_12095.polygonalInterp_barycentric`,
  `Papers.arxiv_2404_12095.polygonalInterp_secant_eq_nodalSlope`.
- ,  (`main.tex`, lines 210–241):
  `Papers.arxiv_2404_12095.nodalSlope_le_secant_and_secant_le_nodalSlope`.
- Polygonal interpolant convexity, supporting lines, and upper chord (`main.tex`, lines 242–255):
  `Papers.arxiv_2404_12095.convexOn_polygonalInterp_Icc_iff`,
  `Papers.arxiv_2404_12095.concaveOn_polygonalInterp_Icc_iff`,
  `Papers.arxiv_2404_12095.nodal_line_le_polygonalInterp`,
  `Papers.arxiv_2404_12095.polygonalInterp_le_chord`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12095

section OrderedField

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The sum of strictly positive terms indexed by a nonempty finite set `s` in a linearly ordered
field is strictly positive. -/
theorem sum_pos_of_pos {s : Finset ι} (hs : s.Nonempty) {b : ι → K}
    (hb : ∀ i ∈ s, 0 < b i) :
    0 < ∑ i ∈ s, b i :=
  Finset.sum_pos hb hs

/-- Fractional mediant lower bound over a nonempty finite set: when every denominator `b i` is
strictly positive on `s`, the ratio of finite sums `(∑ i ∈ s, a i) / (∑ i ∈ s, b i)` is bounded
below by the minimum of the individual ratios `a i / b i` on `s`. -/
theorem inf'_div_le_sum_div_sum {s : Finset ι} (hs : s.Nonempty) (a : ι → K) {b : ι → K}
    (hb : ∀ i ∈ s, 0 < b i) :
    s.inf' hs (fun i ↦ a i / b i) ≤ (∑ i ∈ s, a i) / (∑ i ∈ s, b i) := by
  have hb_sum : 0 < ∑ i ∈ s, b i := sum_pos_of_pos hs hb
  rw [le_div_iff₀ hb_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact (le_div_iff₀ (hb i hi)).mp (Finset.inf'_le (fun j ↦ a j / b j) hi)

/-- Fractional mediant upper bound over a nonempty finite set: when every denominator `b i` is
strictly positive on `s`, the ratio of finite sums `(∑ i ∈ s, a i) / (∑ i ∈ s, b i)` is bounded
above by the maximum of the individual ratios `a i / b i` on `s`. -/
theorem sum_div_sum_le_sup'_div {s : Finset ι} (hs : s.Nonempty) (a : ι → K) {b : ι → K}
    (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ s.sup' hs (fun i ↦ a i / b i) := by
  have hb_sum : 0 < ∑ i ∈ s, b i := sum_pos_of_pos hs hb
  rw [div_le_iff₀ hb_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  exact (div_le_iff₀ (hb i hi)).mp (Finset.le_sup' (fun j ↦ a j / b j) hi)

/-- Two-sided fractional mediant inequality over a nonempty finite set `s` with strictly positive
denominators `b i`. -/
theorem inf'_div_le_sum_div_sum_and_le_sup'_div {s : Finset ι} (hs : s.Nonempty) (a : ι → K)
    {b : ι → K} (hb : ∀ i ∈ s, 0 < b i) :
    s.inf' hs (fun i ↦ a i / b i) ≤ (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ∧
      (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ s.sup' hs (fun i ↦ a i / b i) :=
  ⟨inf'_div_le_sum_div_sum hs a hb, sum_div_sum_le_sup'_div hs a hb⟩

end OrderedField

/-! ### 1. Two-term mediant bounds and `Fin n` mean inequalities -/

section MediantOrderedField

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Two-term mediant lower bound: for `0 < b₁`, `0 < b₂`, and `a₁ / b₁ ≤ a₂ / b₂`, the mediant
`(a₁ + a₂) / (b₁ + b₂)` is at least `a₁ / b₁`. -/
theorem div_le_add_div_add {a₁ a₂ b₁ b₂ : K} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h : a₁ / b₁ ≤ a₂ / b₂) :
    a₁ / b₁ ≤ (a₁ + a₂) / (b₁ + b₂) := by
  have hb : 0 < b₁ + b₂ := add_pos hb₁ hb₂
  have hmul : a₁ * b₂ ≤ a₂ * b₁ := (div_le_div_iff₀ hb₁ hb₂).mp h
  rw [div_le_div_iff₀ hb₁ hb]
  linarith

/-- Two-term mediant upper bound: for `0 < b₁`, `0 < b₂`, and `a₁ / b₁ ≤ a₂ / b₂`, the mediant
`(a₁ + a₂) / (b₁ + b₂)` is at most `a₂ / b₂`. -/
theorem add_div_add_le_div {a₁ a₂ b₁ b₂ : K} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h : a₁ / b₁ ≤ a₂ / b₂) :
    (a₁ + a₂) / (b₁ + b₂) ≤ a₂ / b₂ := by
  have hb : 0 < b₁ + b₂ := add_pos hb₁ hb₂
  have hmul : a₁ * b₂ ≤ a₂ * b₁ := (div_le_div_iff₀ hb₁ hb₂).mp h
  rw [div_le_div_iff₀ hb hb₂]
  linarith

end MediantOrderedField

section FinMediantAndMeans

/-- Finite real mediant lower bound on `Fin n` (`[NeZero n]`): for arbitrary numerators
`a : Fin n → ℝ` and strictly positive denominators `b : Fin n → ℝ`, the minimum ratio `a i / b i`
does not exceed `(∑ i, a i) / (∑ i, b i)`. -/
theorem inf'_div_le_sum_div_sum_fin {n : ℕ} [NeZero n] (a : Fin n → ℝ) {b : Fin n → ℝ}
    (hb : ∀ i : Fin n, 0 < b i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ a i / b i) ≤
      (∑ i : Fin n, a i) / (∑ i : Fin n, b i) :=
  inf'_div_le_sum_div_sum Finset.univ_nonempty a fun i _ ↦ hb i

/-- Finite real mediant upper bound on `Fin n` (`[NeZero n]`): for arbitrary numerators
`a : Fin n → ℝ` and strictly positive denominators `b : Fin n → ℝ`, `(∑ i, a i) / (∑ i, b i)` does
not exceed the maximum ratio `a i / b i`. -/
theorem sum_div_sum_le_sup'_div_fin {n : ℕ} [NeZero n] (a : Fin n → ℝ) {b : Fin n → ℝ}
    (hb : ∀ i : Fin n, 0 < b i) :
    (∑ i : Fin n, a i) / (∑ i : Fin n, b i) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i / b i) :=
  sum_div_sum_le_sup'_div Finset.univ_nonempty a fun i _ ↦ hb i

/-- Two-sided real mediant inequality on `Fin n` (`[NeZero n]`) with strictly positive denominators
`b : Fin n → ℝ`. -/
theorem inf'_div_le_sum_div_sum_and_le_sup'_div_fin {n : ℕ} [NeZero n] (a : Fin n → ℝ)
    {b : Fin n → ℝ} (hb : ∀ i : Fin n, 0 < b i) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ a i / b i) ≤
        (∑ i : Fin n, a i) / (∑ i : Fin n, b i) ∧
      (∑ i : Fin n, a i) / (∑ i : Fin n, b i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i / b i) :=
  ⟨inf'_div_le_sum_div_sum_fin a hb, sum_div_sum_le_sup'_div_fin a hb⟩

/-- The arithmetic mean `(∑ i : Fin n, a i) / n` of a nonempty tuple `a : Fin n → ℝ` lies between
its minimum and maximum entries. -/
theorem inf'_le_arithmeticMean_and_le_sup' {n : ℕ} [NeZero n] (a : Fin n → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty a ≤ (∑ i : Fin n, a i) / (n : ℝ) ∧
      (∑ i : Fin n, a i) / (n : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty a := by
  simpa using inf'_div_le_sum_div_sum_and_le_sup'_div_fin a (b := fun _ ↦ (1 : ℝ))
    (fun _ ↦ one_pos)

/-- For a nonempty tuple `x : Fin n → ℝ` of strictly positive real numbers, the sum of reciprocals
`∑ i : Fin n, 1 / x i` is strictly positive. -/
theorem sum_one_div_pos {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i : Fin n, 0 < x i) :
    0 < ∑ i : Fin n, 1 / x i :=
  sum_pos_of_pos Finset.univ_nonempty fun i _ ↦ one_div_pos.mpr (hx i)

/-- The harmonic mean `n / (∑ i : Fin n, 1 / x i)` of a nonempty tuple `x : Fin n → ℝ` of strictly
positive real numbers lies between its minimum and maximum entries. -/
theorem inf'_le_harmonicMean_and_le_sup' {n : ℕ} [NeZero n] {x : Fin n → ℝ}
    (hx : ∀ i : Fin n, 0 < x i) :
    Finset.univ.inf' Finset.univ_nonempty x ≤ (n : ℝ) / (∑ i : Fin n, 1 / x i) ∧
      (n : ℝ) / (∑ i : Fin n, 1 / x i) ≤ Finset.univ.sup' Finset.univ_nonempty x := by
  have hb : ∀ i : Fin n, 0 < 1 / x i := fun i ↦ one_div_pos.mpr (hx i)
  simpa [one_div_one_div] using
    inf'_div_le_sum_div_sum_and_le_sup'_div_fin (fun _ : Fin n ↦ (1 : ℝ)) hb

end FinMediantAndMeans

/-! ### 2. Planar epigraph and hypograph characterizations on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarEpigraphAndHypograph

/-- Adjacent secant-slope monotonicity characterization of convexity on a convex real domain `I`:
`f : ℝ → ℝ` is convex on `I` if and only if `(f x - f x') / (x - x') ≤ (f x'' - f x) / (x'' - x)`
for all `x', x'' ∈ I` and `x' < x < x''`. -/
theorem convexOn_iff_secant_slope_mono {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    ConvexOn ℝ I f ↔
      ∀ ⦃x' x x'' : ℝ⦄, x' ∈ I → x'' ∈ I → x' < x → x < x'' →
        (f x - f x') / (x - x') ≤ (f x'' - f x) / (x'' - x) := by
  rw [convexOn_iff_slope_mono_adjacent, and_iff_right hI]

/-- Adjacent secant-slope antitonicity characterization of concavity on a convex real domain `I`:
`f : ℝ → ℝ` is concave on `I` if and only if `(f x'' - f x) / (x'' - x) ≤ (f x - f x') / (x - x')`
for all `x', x'' ∈ I` and `x' < x < x''`. -/
theorem concaveOn_iff_secant_slope_anti {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    ConcaveOn ℝ I f ↔
      ∀ ⦃x' x x'' : ℝ⦄, x' ∈ I → x'' ∈ I → x' < x → x < x'' →
        (f x'' - f x) / (x'' - x) ≤ (f x - f x') / (x - x') := by
  rw [concaveOn_iff_slope_anti_adjacent, and_iff_right hI]

/-- Epigraph `{p | p 0 ∈ I ∧ f (p 0) ≤ p 1}` of `f : ℝ → ℝ` over a domain `I ⊆ ℝ`, realized in the
Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def planarEpigraph (I : Set ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ I ∧ f (p 0) ≤ p 1}

/-- Definitional expansion of `EuclideanGeometry.planarEpigraph`. -/
theorem planarEpigraph_def (I : Set ℝ) (f : ℝ → ℝ) :
    planarEpigraph I f = {p | p 0 ∈ I ∧ f (p 0) ≤ p 1} := by
  rfl

/-- Membership characterization for `EuclideanGeometry.planarEpigraph`. -/
@[simp, grind =]
theorem mem_planarEpigraph_iff {I : Set ℝ} {f : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarEpigraph I f ↔ p 0 ∈ I ∧ f (p 0) ≤ p 1 := by
  rfl

private noncomputable def planarCoordLinearMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prod (EuclideanSpace.projₗ 0) (EuclideanSpace.projₗ 1)

/-- On a convex domain `I ⊆ ℝ`, `f : ℝ → ℝ` is convex on `I` if and only if its planar epigraph
`planarEpigraph I f` is a convex subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_iff_convex_planarEpigraph {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    ConvexOn ℝ I f ↔ Convex ℝ (planarEpigraph I f) := by
  constructor
  · intro hf
    have hepi : Convex ℝ {q : ℝ × ℝ | q.1 ∈ I ∧ f q.1 ≤ q.2} :=
      convexOn_iff_convex_epigraph.mp hf
    have hpre : planarEpigraph I f = planarCoordLinearMap ⁻¹' {q : ℝ × ℝ | q.1 ∈ I ∧ f q.1 ≤ q.2} :=
      rfl
    rw [hpre]
    exact hepi.linear_preimage planarCoordLinearMap
  · intro hconv
    refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
    let px : EuclideanSpace ℝ (Fin 2) := !₂[x, f x]
    let py : EuclideanSpace ℝ (Fin 2) := !₂[y, f y]
    have hpx : px ∈ planarEpigraph I f := ⟨hx, le_rfl⟩
    have hpy : py ∈ planarEpigraph I f := ⟨hy, le_rfl⟩
    have hmem := hconv hpx hpy ha hb hab
    simpa [px, py, PiLp.add_apply, PiLp.smul_apply] using hmem.2

/-- Hypograph `{p | p 0 ∈ I ∧ p 1 ≤ f (p 0)}` of `f : ℝ → ℝ` over a domain `I ⊆ ℝ`, realized in
the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def planarHypograph (I : Set ℝ) (f : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ I ∧ p 1 ≤ f (p 0)}

/-- Definitional expansion of `EuclideanGeometry.planarHypograph`. -/
theorem planarHypograph_def (I : Set ℝ) (f : ℝ → ℝ) :
    planarHypograph I f = {p | p 0 ∈ I ∧ p 1 ≤ f (p 0)} := by
  rfl

/-- Membership characterization for `EuclideanGeometry.planarHypograph`. -/
@[simp, grind =]
theorem mem_planarHypograph_iff {I : Set ℝ} {f : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarHypograph I f ↔ p 0 ∈ I ∧ p 1 ≤ f (p 0) := by
  rfl

/-- On a convex domain `I ⊆ ℝ`, `f : ℝ → ℝ` is concave on `I` if and only if its planar hypograph
`planarHypograph I f` is a convex subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem concaveOn_iff_convex_planarHypograph {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    ConcaveOn ℝ I f ↔ Convex ℝ (planarHypograph I f) := by
  constructor
  · intro hf
    have hhypo : Convex ℝ {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ≤ f q.1} :=
      concaveOn_iff_convex_hypograph.mp hf
    have hpre :
        planarHypograph I f = planarCoordLinearMap ⁻¹' {q : ℝ × ℝ | q.1 ∈ I ∧ q.2 ≤ f q.1} :=
      rfl
    rw [hpre]
    exact hhypo.linear_preimage planarCoordLinearMap
  · intro hconv
    refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
    let px : EuclideanSpace ℝ (Fin 2) := !₂[x, f x]
    let py : EuclideanSpace ℝ (Fin 2) := !₂[y, f y]
    have hpx : px ∈ planarHypograph I f := ⟨hx, le_rfl⟩
    have hpy : py ∈ planarHypograph I f := ⟨hy, le_rfl⟩
    have hmem := hconv hpx hpy ha hb hab
    simpa [px, py, PiLp.add_apply, PiLp.smul_apply] using hmem.2

end PlanarEpigraphAndHypograph

/-! ### 3. Piecewise-linear nodal interpolant, secant-slope sandwich, and convexity -/

section PolygonalSlopes

/-- Slope `(y k.succ - y k.castSucc) / (x k.succ - x k.castSucc)` of the `k`-th affine segment
joining consecutive nodes `(x k.castSucc, y k.castSucc)` and `(x k.succ, y k.succ)`. -/
noncomputable def nodalSlope {N : ℕ} (x y : Fin (N + 2) → ℝ) (k : Fin (N + 1)) : ℝ :=
  (y k.succ - y k.castSucc) / (x k.succ - x k.castSucc)

/-- Definitional expansion of `EuclideanGeometry.nodalSlope`. -/
theorem nodalSlope_def {N : ℕ} (x y : Fin (N + 2) → ℝ) (k : Fin (N + 1)) :
    nodalSlope x y k = (y k.succ - y k.castSucc) / (x k.succ - x k.castSucc) := by
  rfl

/-- Negating the vertical coordinates negates every nodal slope. -/
@[simp, grind =]
theorem nodalSlope_neg {N : ℕ} (x y : Fin (N + 2) → ℝ) (k : Fin (N + 1)) :
    nodalSlope x (-y) k = -nodalSlope x y k := by
  simp only [nodalSlope_def, Pi.neg_apply]
  ring

private lemma polygonalInterp_eq_nodal_line_of_mem_Icc {N : ℕ} {x : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (y : Fin (N + 2) → ℝ) (k : Fin (N + 1)) {z : ℝ}
    (hz : z ∈ Set.Icc (x k.castSucc) (x k.succ)) :
    TauCeti.polygonalInterp x y z = y k.castSucc + nodalSlope x y k * (z - x k.castSucc) := by
  rw [TauCeti.polygonalInterp_eq_secantAffineMap hx y k hz, TauCeti.secantAffineMap_apply,
    nodalSlope_def, smul_eq_mul]
  ring

private lemma polygonalInterp_neg_apply {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 2) → ℝ) (z : ℝ) :
    TauCeti.polygonalInterp x (-y) z = -TauCeti.polygonalInterp x y z := by
  rcases le_or_gt z (x 0) with hz0 | hz0
  · rw [TauCeti.polygonalInterp_of_le_first (-y) hz0,
      TauCeti.polygonalInterp_of_le_first y hz0, Pi.neg_apply]
  · rcases le_or_gt z (x (Fin.last (N + 1))) with hzl | hzl
    · have hsub : Order.IsStrictIntervalSubdivision x (x 0) (x (Fin.last (N + 1))) :=
        Order.isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, rfl⟩
      have hzIcc : z ∈ Set.Icc (x 0) (x (Fin.last (N + 1))) := ⟨hz0.le, hzl⟩
      rw [← hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N),
        Set.mem_iUnion] at hzIcc
      obtain ⟨k, hk⟩ := hzIcc
      rw [polygonalInterp_eq_nodal_line_of_mem_Icc hx (-y) k hk,
        polygonalInterp_eq_nodal_line_of_mem_Icc hx y k hk, nodalSlope_neg, Pi.neg_apply]
      ring
    · rw [TauCeti.polygonalInterp_of_last_le hx (-y) hzl.le,
        TauCeti.polygonalInterp_of_last_le hx y hzl.le, Pi.neg_apply]

/-- Barycentric evaluation of `TauCeti.polygonalInterp` on the `k`-th subinterval: for strictly
monotone nodes `x` and `t ∈ [0, 1]`, evaluating at `t * x k.castSucc + (1 - t) * x k.succ` gives
`t * y k.castSucc + (1 - t) * y k.succ`. -/
theorem polygonalInterp_barycentric {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 2) → ℝ) (k : Fin (N + 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.polygonalInterp x y (t * x k.castSucc + (1 - t) * x k.succ) =
      t * y k.castSucc + (1 - t) * y k.succ := by
  have hu : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩
  have hline := TauCeti.polygonalInterp_lineMap hx y k hu
  have hx_eq :
      AffineMap.lineMap (x k.castSucc) (x k.succ) (1 - t) =
        t * x k.castSucc + (1 - t) * x k.succ := by
    rw [AffineMap.lineMap_apply_ring']
    ring
  have hy_eq :
      AffineMap.lineMap (y k.castSucc) (y k.succ) (1 - t) =
        t * y k.castSucc + (1 - t) * y k.succ := by
    rw [AffineMap.lineMap_apply_ring']
    ring
  rwa [hx_eq, hy_eq] at hline

/-- On a single closed cell `[x k.castSucc, x k.succ]` of a strictly monotone node sequence `x`,
every secant slope of `TauCeti.polygonalInterp x y` between distinct points `x'` and `x''` equals
`nodalSlope x y k`. -/
theorem polygonalInterp_secant_eq_nodalSlope {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 2) → ℝ) (k : Fin (N + 1)) {x' x'' : ℝ}
    (hx' : x' ∈ Set.Icc (x k.castSucc) (x k.succ))
    (hx'' : x'' ∈ Set.Icc (x k.castSucc) (x k.succ)) (hne : x' ≠ x'') :
    (TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y x') / (x'' - x') =
      nodalSlope x y k := by
  have hsub : x'' - x' ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [polygonalInterp_eq_nodal_line_of_mem_Icc hx y k hx',
    polygonalInterp_eq_nodal_line_of_mem_Icc hx y k hx'']
  have hdiff :
      y k.castSucc + nodalSlope x y k * (x'' - x k.castSucc) -
        (y k.castSucc + nodalSlope x y k * (x' - x k.castSucc)) =
        nodalSlope x y k * (x'' - x') := by
    ring
  rw [hdiff, mul_div_cancel_right₀ _ hsub]

private lemma cell_index_le_of_lt {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    {j k : Fin (N + 1)} {x' x'' : ℝ} (hx' : x' ∈ Set.Icc (x j.castSucc) (x j.succ))
    (hx'' : x'' ∈ Set.Icc (x k.castSucc) (x k.succ)) (hlt : x' < x'') :
    j ≤ k := by
  by_contra hnot
  have hkj : k < j := lt_of_not_ge hnot
  have hksucc_le : k.succ ≤ j.castSucc := by
    rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
    rw [Fin.lt_def] at hkj
    omega
  have hx_le : x'' ≤ x' := (hx''.2.trans (hx.monotone hksucc_le)).trans hx'.1
  exact lt_irrefl x' (hlt.trans_le hx_le)

private lemma secant_sandwich_aux {N : ℕ} {x y : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (hmono : Monotone (nodalSlope x y)) :
    ∀ (d : ℕ) {j k : Fin (N + 1)}, j ≤ k → k.val - j.val = d → ∀ {x' x'' : ℝ},
      x' ∈ Set.Icc (x j.castSucc) (x j.succ) →
      x'' ∈ Set.Icc (x k.castSucc) (x k.succ) → x' < x'' →
      nodalSlope x y j ≤
          (TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y x') / (x'' - x') ∧
        (TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y x') / (x'' - x') ≤
          nodalSlope x y k
  | 0, j, k, hjk, hd, x', x'', hx', hx'', hlt => by
    have hjeqk : j = k := by
      apply Fin.ext
      have hle : j.val ≤ k.val := Fin.le_iff_val_le_val.mp hjk
      omega
    subst hjeqk
    rw [polygonalInterp_secant_eq_nodalSlope hx y j hx' hx'' hlt.ne]
    exact ⟨le_rfl, le_rfl⟩
  | d + 1, j, k, hjk, hd, x', x'', hx', hx'', hlt => by
    have hjlt : j.val < k.val := by omega
    let k' : Fin (N + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hjk' : j ≤ k' := by
      rw [Fin.le_iff_val_le_val]
      dsimp [k']
      omega
    have hk'k : k' ≤ k := by
      rw [Fin.le_iff_val_le_val]
      dsimp [k']
      omega
    have hhd' : k'.val - j.val = d := by
      dsimp [k']
      omega
    have hk'_succ : k'.succ = k.castSucc := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_castSucc, k']
      omega
    have hm_mem_k' : x k.castSucc ∈ Set.Icc (x k'.castSucc) (x k'.succ) := by
      rw [← hk'_succ]
      exact ⟨(hx k'.castSucc_lt_succ).le, le_rfl⟩
    have hm_mem_k : x k.castSucc ∈ Set.Icc (x k.castSucc) (x k.succ) :=
      ⟨le_rfl, (hx k.castSucc_lt_succ).le⟩
    rcases eq_or_lt_of_le hx''.1 with hxeq'' | hxgt''
    · rw [← hxeq'']
      have hprev := secant_sandwich_aux hx hmono d hjk' hhd' hx' hm_mem_k'
        (hxeq'' ▸ hlt)
      exact ⟨hprev.1, hprev.2.trans (hmono hk'k)⟩
    · have hjsucc_le : j.succ ≤ k.castSucc := by
        rw [← hk'_succ]
        exact Fin.succ_le_succ_iff.mpr hjk'
      have hx'_le_m : x' ≤ x k.castSucc := hx'.2.trans (hx.monotone hjsucc_le)
      rcases eq_or_lt_of_le hx'_le_m with rfl | hxlt'
      · rw [polygonalInterp_secant_eq_nodalSlope hx y k hm_mem_k hx'' hlt.ne]
        exact ⟨hmono hjk, le_rfl⟩
      · have hleft := secant_sandwich_aux hx hmono d hjk' hhd' hx' hm_mem_k' hxlt'
        have hright :
            (TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y (x k.castSucc)) /
              (x'' - x k.castSucc) = nodalSlope x y k :=
          polygonalInterp_secant_eq_nodalSlope hx y k hm_mem_k hx'' hxgt''.ne
        have hb₁ : 0 < x k.castSucc - x' := sub_pos.mpr hxlt'
        have hb₂ : 0 < x'' - x k.castSucc := sub_pos.mpr hxgt''
        have hslope_le :
            (TauCeti.polygonalInterp x y (x k.castSucc) - TauCeti.polygonalInterp x y x') /
              (x k.castSucc - x') ≤
            (TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y (x k.castSucc)) /
              (x'' - x k.castSucc) := by
          rw [hright]
          exact hleft.2.trans (hmono hk'k)
        have hnum :
            TauCeti.polygonalInterp x y (x k.castSucc) - TauCeti.polygonalInterp x y x' +
              (TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y (x k.castSucc)) =
              TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y x' := by
          ring
        have hden : x k.castSucc - x' + (x'' - x k.castSucc) = x'' - x' := by ring
        refine ⟨hleft.1.trans ?_, ?_⟩
        · simpa only [hnum, hden] using div_le_add_div_add hb₁ hb₂ hslope_le
        · have hup := add_div_add_le_div hb₁ hb₂ hslope_le
          rwa [hnum, hden, hright] at hup

/-- Secant-slope sandwich for a polygonal interpolant with monotone nodal slopes: whenever `j ≤ k`,
`x' ∈ [x j.castSucc, x j.succ]`, `x'' ∈ [x k.castSucc, x k.succ]`, and `x' < x''`, the secant slope
between `x'` and `x''` lies between `nodalSlope x y j` and `nodalSlope x y k`. -/
theorem nodalSlope_le_secant_and_secant_le_nodalSlope {N : ℕ} {x y : Fin (N + 2) → ℝ}
    (hx : StrictMono x) (hmono : Monotone (nodalSlope x y)) {j k : Fin (N + 1)} (hjk : j ≤ k)
    {x' x'' : ℝ} (hx' : x' ∈ Set.Icc (x j.castSucc) (x j.succ))
    (hx'' : x'' ∈ Set.Icc (x k.castSucc) (x k.succ)) (hlt : x' < x'') :
    nodalSlope x y j ≤
        (TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y x') / (x'' - x') ∧
      (TauCeti.polygonalInterp x y x'' - TauCeti.polygonalInterp x y x') / (x'' - x') ≤
        nodalSlope x y k :=
  secant_sandwich_aux hx hmono (k.val - j.val) hjk rfl hx' hx'' hlt

/-- For strictly monotone nodes `x : Fin (N + 2) → ℝ`, the polygonal interpolant
`TauCeti.polygonalInterp x y` is convex on `[x 0, x (Fin.last (N + 1))]` if and only if its
consecutive nodal slopes `nodalSlope x y` are monotone. -/
theorem convexOn_polygonalInterp_Icc_iff {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 2) → ℝ) :
    ConvexOn ℝ (Set.Icc (x 0) (x (Fin.last (N + 1)))) (TauCeti.polygonalInterp x y) ↔
      Monotone (nodalSlope x y) := by
  have hsub : Order.IsStrictIntervalSubdivision x (x 0) (x (Fin.last (N + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, rfl⟩
  constructor
  · intro hf j k hjk
    rcases eq_or_lt_of_le hjk with rfl | hjlt
    · exact le_rfl
    · have hjsucc_le : j.succ ≤ k.castSucc := by
        rw [Fin.le_iff_val_le_val, Fin.val_succ, Fin.val_castSucc]
        rw [Fin.lt_def] at hjlt
        omega
      have hj0 : x j.castSucc ∈ Set.Icc (x 0) (x (Fin.last (N + 1))) :=
        hsub.isIntervalSubdivision.mem_Icc j.castSucc
      have hk1 : x k.succ ∈ Set.Icc (x 0) (x (Fin.last (N + 1))) :=
        hsub.isIntervalSubdivision.mem_Icc k.succ
      have hlt_j : x j.castSucc < x j.succ := hx j.castSucc_lt_succ
      have hlt_k : x k.castSucc < x k.succ := hx k.castSucc_lt_succ
      rcases eq_or_lt_of_le hjsucc_le with hjeq | hj_lt_k
      · have step := hf.slope_mono_adjacent hj0 hk1 hlt_j (hjeq ▸ hlt_k)
        simpa only [hjeq, TauCeti.polygonalInterp_node hx y, nodalSlope_def] using step
      · have hlt_mid : x j.succ < x k.castSucc := hx hj_lt_k
        have hk0 : x k.castSucc ∈ Set.Icc (x 0) (x (Fin.last (N + 1))) :=
          hsub.isIntervalSubdivision.mem_Icc k.castSucc
        have hj1 : x j.succ ∈ Set.Icc (x 0) (x (Fin.last (N + 1))) :=
          hsub.isIntervalSubdivision.mem_Icc j.succ
        have step1 := hf.slope_mono_adjacent hj0 hk0 hlt_j hlt_mid
        have step2 := hf.slope_mono_adjacent hj1 hk1 hlt_mid hlt_k
        have htrans := step1.trans step2
        simpa only [TauCeti.polygonalInterp_node hx y, nodalSlope_def] using htrans
  · intro hmono
    refine convexOn_of_slope_mono_adjacent (convex_Icc _ _) ?_
    intro x' z x'' hx'_ab hx''_ab hxz hzx''
    have hz_ab : z ∈ Set.Icc (x 0) (x (Fin.last (N + 1))) :=
      ⟨hx'_ab.1.trans hxz.le, hzx''.le.trans hx''_ab.2⟩
    have hcov := hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov.symm ▸ hx'_ab)
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ hz_ab)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov.symm ▸ hx''_ab)
    have hji : j ≤ i := cell_index_le_of_lt hx hj hi hxz
    have hik : i ≤ k := cell_index_le_of_lt hx hi hk hzx''
    exact (nodalSlope_le_secant_and_secant_le_nodalSlope hx hmono hji hj hi hxz).2.trans
      (nodalSlope_le_secant_and_secant_le_nodalSlope hx hmono hik hi hk hzx'').1

/-- For strictly monotone nodes `x : Fin (N + 2) → ℝ`, the polygonal interpolant
`TauCeti.polygonalInterp x y` is concave on `[x 0, x (Fin.last (N + 1))]` if and only if its
consecutive nodal slopes `nodalSlope x y` are antitone. -/
theorem concaveOn_polygonalInterp_Icc_iff {N : ℕ} {x : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (y : Fin (N + 2) → ℝ) :
    ConcaveOn ℝ (Set.Icc (x 0) (x (Fin.last (N + 1)))) (TauCeti.polygonalInterp x y) ↔
      Antitone (nodalSlope x y) := by
  have hneg_fn : -TauCeti.polygonalInterp x y = TauCeti.polygonalInterp x (-y) := by
    ext z
    exact (polygonalInterp_neg_apply hx y z).symm
  rw [← neg_convexOn_iff, hneg_fn, convexOn_polygonalInterp_Icc_iff hx (-y)]
  refine ⟨fun h j k hjk ↦ ?_, fun h j k hjk ↦ ?_⟩
  · have hstep := h hjk
    simp only [nodalSlope_neg, neg_le_neg_iff] at hstep
    exact hstep
  · simp only [nodalSlope_neg, neg_le_neg_iff]
    exact h hjk

/-- Supporting-line inequality for a polygonal interpolant with monotone nodal slopes: on
`[x 0, x (Fin.last (N + 1))]`, every affine line extending the `k`-th segment of
`TauCeti.polygonalInterp x y` lies globally on or below `TauCeti.polygonalInterp x y`. -/
theorem nodal_line_le_polygonalInterp {N : ℕ} {x y : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (hmono : Monotone (nodalSlope x y)) (k : Fin (N + 1)) {z : ℝ}
    (hz : z ∈ Set.Icc (x 0) (x (Fin.last (N + 1)))) :
    y k.castSucc + nodalSlope x y k * (z - x k.castSucc) ≤ TauCeti.polygonalInterp x y z := by
  have hsub : Order.IsStrictIntervalSubdivision x (x 0) (x (Fin.last (N + 1))) :=
    Order.isStrictIntervalSubdivision_iff.mpr ⟨hx, rfl, rfl⟩
  have hcov := hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hcov.symm ▸ hz)
  have hk_mem : x k.castSucc ∈ Set.Icc (x k.castSucc) (x k.succ) :=
    ⟨le_rfl, (hx k.castSucc_lt_succ).le⟩
  rcases lt_trichotomy z (x k.castSucc) with hlt | rfl | hgt
  · have hkpos : 0 < k.val := by
      by_contra hk0
      have hkeq : k.castSucc = 0 :=
        Fin.ext (by simp only [Fin.val_castSucc, Fin.val_zero]; omega)
      exact lt_irrefl z (hlt.trans_le (hkeq ▸ hz.1))
    let k' : Fin (N + 1) := ⟨k.val - 1, by have := k.isLt; omega⟩
    have hk'k : k' ≤ k := by
      rw [Fin.le_iff_val_le_val]
      dsimp [k']
      omega
    have hk'_succ : k'.succ = k.castSucc := by
      apply Fin.ext
      simp only [Fin.val_succ, Fin.val_castSucc, k']
      omega
    have hk'_mem : x k.castSucc ∈ Set.Icc (x k'.castSucc) (x k'.succ) := by
      rw [← hk'_succ]
      exact ⟨(hx k'.castSucc_lt_succ).le, le_rfl⟩
    have hjk' : j ≤ k' := cell_index_le_of_lt hx hj hk'_mem hlt
    have hsec :=
      (nodalSlope_le_secant_and_secant_le_nodalSlope hx hmono hjk' hj hk'_mem hlt).2.trans
        (hmono hk'k)
    rw [TauCeti.polygonalInterp_node hx y k.castSucc, div_le_iff₀ (sub_pos.mpr hlt)] at hsec
    linarith
  · rw [TauCeti.polygonalInterp_node hx y k.castSucc]
    ring_nf
    exact le_rfl
  · have hkj : k ≤ j := cell_index_le_of_lt hx hk_mem hj hgt
    have hsec :=
      (nodalSlope_le_secant_and_secant_le_nodalSlope hx hmono hkj hk_mem hj hgt).1
    rw [TauCeti.polygonalInterp_node hx y k.castSucc, le_div_iff₀ (sub_pos.mpr hgt)] at hsec
    linarith

/-- Upper-chord inequality for a polygonal interpolant with monotone nodal slopes: for every
`z ∈ [x 0, x (Fin.last (N + 1))]`, `TauCeti.polygonalInterp x y z` lies on or below the affine
chord joining the extreme nodes `(x 0, y 0)` and `(x (Fin.last (N + 1)), y (Fin.last (N + 1)))`. -/
theorem polygonalInterp_le_chord {N : ℕ} {x y : Fin (N + 2) → ℝ} (hx : StrictMono x)
    (hmono : Monotone (nodalSlope x y)) {z : ℝ}
    (hz : z ∈ Set.Icc (x 0) (x (Fin.last (N + 1)))) :
    TauCeti.polygonalInterp x y z ≤
      y 0 + ((z - x 0) / (x (Fin.last (N + 1)) - x 0)) * (y (Fin.last (N + 1)) - y 0) := by
  have hf : ConvexOn ℝ (Set.Icc (x 0) (x (Fin.last (N + 1)))) (TauCeti.polygonalInterp x y) :=
    (convexOn_polygonalInterp_Icc_iff hx y).mpr hmono
  have h0_lt_last : (0 : Fin (N + 2)) < Fin.last (N + 1) := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
    exact Nat.succ_pos N
  have hab : x 0 < x (Fin.last (N + 1)) := hx h0_lt_last
  have hden_pos : 0 < x (Fin.last (N + 1)) - x 0 := sub_pos.mpr hab
  let s : ℝ := (x (Fin.last (N + 1)) - z) / (x (Fin.last (N + 1)) - x 0)
  let t : ℝ := (z - x 0) / (x (Fin.last (N + 1)) - x 0)
  have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hz.2) hden_pos.le
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz.1) hden_pos.le
  have hst : s + t = 1 := by
    dsimp [s, t]
    field_simp [hden_pos.ne']
    ring
  have hcombo : s • x 0 + t • x (Fin.last (N + 1)) = z := by
    simp only [smul_eq_mul, s, t]
    field_simp [hden_pos.ne']
    ring
  have hconv := hf.2 (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hs ht hst
  rw [hcombo, TauCeti.polygonalInterp_node hx y 0,
    TauCeti.polygonalInterp_node hx y (Fin.last (N + 1)), smul_eq_mul, smul_eq_mul] at hconv
  have hrhs :
      s * y 0 + t * y (Fin.last (N + 1)) =
        y 0 + t * (y (Fin.last (N + 1)) - y 0) := by
    have hs_eq : s = 1 - t := eq_sub_of_add_eq hst
    rw [hs_eq]
    ring
  rwa [hrhs] at hconv

end PolygonalSlopes

end Papers.arxiv_2404_12095
