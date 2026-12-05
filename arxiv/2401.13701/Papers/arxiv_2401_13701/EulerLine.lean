module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Todd, Danny Aley, "Using GXWeb for
   Theorem Proving and Mathematical Modelling", arXiv:2401.13701 (v1),
   https://arxiv.org/abs/2401.13701v1, DOI: https://doi.org/10.4204/EPTCS.398.7. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.Geometry.Euclidean.Triangle
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Euler Line and Symbolic Center Distances (`arXiv:2401.13701v1`, Section 3.1)

Formalization of Section 3.1 ("Euler Line") and Figure 1 (`fig1.png`) of Philip Todd and Danny
Aley, *Using GXWeb for Theorem Proving and Mathematical Modelling*, `arXiv:2401.13701v1`
(EPTCS 398, 2024, pp. 38–42).

## Main declarations

- `Papers.arxiv_2401_13701.EulerLine.centroid`: The centroid `J` of a triangle, constructed as
  the intersection of its medians.
- `Papers.arxiv_2401_13701.EulerLine.eulerLine`: The Euler line `line[ℝ, D, G]` joining the
  circumcenter `D = t.circumcenter` and orthocenter `G = t.orthocenter`.
- `Papers.arxiv_2401_13701.EulerLine.orthocenter_eq_of_mem_two_altitudes`: Characterization of
  the orthocenter as the intersection of two altitudes.
- `Papers.arxiv_2401_13701.EulerLine.centroid_eq_of_mem_two_medians`: Characterization of the
  centroid as the intersection of two medians (`AI` and `BH` in Figure 1).
- `Papers.arxiv_2401_13701.EulerLine.infDist_centroid_eulerLine_eq_zero`: Symbolic zero-distance
  collinearity test `distance(J, DG) = 0` from Figure 1.
- `Papers.arxiv_2401_13701.EulerLine.dist_centroid_orthocenter_div_dist_circumcenter_orthocenter`:
  Constant Euler-line ratio `distance(J, G) / distance(D, G) = 2 / 3` for non-equilateral
  triangles.
- `Papers.arxiv_2401_13701.EulerLine.eulerSextic`, `heronDenom`,
  `dist_circumcenter_orthocenter_eq_symbolic`, `dist_centroid_orthocenter_eq_symbolic`: Exact
  symbolic distance formulas `distance(D, G)` and `distance(J, G)` in terms of side lengths
  `a, b, c` from Figure 1.
- `Papers.arxiv_2401_13701.EulerLine.true_incenter_not_on_eulerLine_345`: Counterexample showing
  that the true incenter `t.incenter` does not lie on the Euler line for the `(3, 4, 5)` right
  triangle.

## Source correspondence

- `paperfinal.tex:43-48` (`\label{fig1}`, `fig1.png`): Diagram constructing circumcenter `D`,
  centroid `J` (intersection of medians `AI` and `BH`), and orthocenter `G` (intersection of
  altitudes `AF` and `BE`), with symbolic formulas for `distance(J, G) / distance(D, G)`,
  `distance(D, G)`, `distance(J, G)`, and `distance(J, DG) = 0`.
- `paperfinal.tex:67-70` (Subsection "Euler Line"): Collinearity via `distance(J, DG) = 0` and
  invariance of the ratio `|JG| / |DG| = 2 / 3`.

## Formalization Notes

In `paperfinal.tex:46,55,68`, the prose refers to point `J` as the "incenter" while explicitly
constructing `J` as "the intersection between two medians" (`paperfinal.tex:68`; medians `AI` and
`BH` in `fig1.png`), which is the centroid. All symbolic formulas in Figure 1 hold for the
centroid `J`, whereas the true incenter `t.incenter` fails collinearity on scalene triangles
(`true_incenter_not_on_eulerLine_345`). In addition, `distance(J, G) / distance(D, G) = 2 / 3`
requires `D ≠ G` (non-equilateral triangles).
-/

public section

namespace Papers.arxiv_2401_13701.EulerLine

open Affine AffineSubspace EuclideanGeometry

section GeneralTriangle

variable {V : Type*} {P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Side length `a = dist (t.points 1) (t.points 2)` opposite vertex `0`. -/
@[expose] def sideA (t : Triangle ℝ P) : ℝ := dist (t.points 1) (t.points 2)

/-- Side length `b = dist (t.points 2) (t.points 0)` opposite vertex `1`. -/
@[expose] def sideB (t : Triangle ℝ P) : ℝ := dist (t.points 2) (t.points 0)

/-- Side length `c = dist (t.points 0) (t.points 1)` opposite vertex `2`. -/
@[expose] def sideC (t : Triangle ℝ P) : ℝ := dist (t.points 0) (t.points 1)

/-- The centroid `J` of triangle `t`, constructed as the intersection of its medians. -/
@[expose] noncomputable def centroid (t : Triangle ℝ P) : P :=
  (Finset.univ : Finset (Fin 3)).centroid ℝ t.points

/-- The Euler line `DG` passing through circumcenter `D = t.circumcenter` and orthocenter
`G = t.orthocenter`. -/
@[expose] noncomputable def eulerLine (t : Triangle ℝ P) : AffineSubspace ℝ P :=
  line[ℝ, t.circumcenter, t.orthocenter]

/-- The symmetric sextic polynomial in side lengths `(a, b, c)` appearing under the numerator
radical of `distance(D, G)` and `distance(J, G)` in Figure 1 (`fig1.png`). -/
@[expose] def eulerSextic (a b c : ℝ) : ℝ :=
  a ^ 6 - a ^ 4 * b ^ 2 - a ^ 2 * b ^ 4 + b ^ 6 + c ^ 6 +
    c ^ 4 * (-a ^ 2 - b ^ 2) + c ^ 2 * (-a ^ 4 + 3 * a ^ 2 * b ^ 2 - b ^ 4)

/-- The Heron radical denominator `√(a + b + c) · √((a + b - c)(a - b + c)(-a + b + c))`
appearing in Figure 1 (`fig1.png`). -/
@[expose] noncomputable def heronDenom (a b c : ℝ) : ℝ :=
  Real.sqrt (a + b + c) * Real.sqrt ((a + b - c) * (a - b + c) * (-a + b + c))

lemma sideA_def (t : Triangle ℝ P) : sideA t = dist (t.points 1) (t.points 2) := rfl

lemma sideB_def (t : Triangle ℝ P) : sideB t = dist (t.points 2) (t.points 0) := rfl

lemma sideC_def (t : Triangle ℝ P) : sideC t = dist (t.points 0) (t.points 1) := rfl

lemma centroid_def (t : Triangle ℝ P) :
    centroid t = (Finset.univ : Finset (Fin 3)).centroid ℝ t.points := rfl

lemma eulerLine_def (t : Triangle ℝ P) :
    eulerLine t = line[ℝ, t.circumcenter, t.orthocenter] := rfl

lemma eulerSextic_def (a b c : ℝ) :
    eulerSextic a b c = a ^ 6 - a ^ 4 * b ^ 2 - a ^ 2 * b ^ 4 + b ^ 6 + c ^ 6 +
      c ^ 4 * (-a ^ 2 - b ^ 2) + c ^ 2 * (-a ^ 4 + 3 * a ^ 2 * b ^ 2 - b ^ 4) := rfl

lemma heronDenom_def (a b c : ℝ) :
    heronDenom a b c =
      Real.sqrt (a + b + c) * Real.sqrt ((a + b - c) * (a - b + c) * (-a + b + c)) := rfl

/-- The orthocenter `G` is uniquely determined as the intersection of any two distinct
altitudes (`paperfinal.tex:68`). -/
theorem orthocenter_eq_of_mem_two_altitudes (t : Triangle ℝ P) {i₁ i₂ : Fin 3} (h₁₂ : i₁ ≠ i₂)
    {p : P} (hp₁ : p ∈ t.altitude i₁) (hp₂ : p ∈ t.altitude i₂) :
    p = t.orthocenter :=
  t.eq_orthocenter_of_forall_mem_altitude h₁₂ hp₁ hp₂

private lemma mem_line_iff {p₁ p₂ p : P} :
    p ∈ line[ℝ, p₁, p₂] ↔ ∃ r : ℝ, r • (p₂ -ᵥ p₁) +ᵥ p₁ = p := by
  constructor
  · intro hp
    have hpair : ({p₁, p₂} : Set P) = Set.range ![p₁, p₂] := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp
    rw [hpair] at hp
    obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hp
    have hwsum : w 0 + w 1 = 1 := by simpa [Fin.sum_univ_two] using hw1
    refine ⟨w 1, ?_⟩
    rw [Finset.affineCombination_apply, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    generalize ho : (Classical.choice _ : P) = o
    have hp2 : p₂ -ᵥ o = (p₂ -ᵥ p₁) + (p₁ -ᵥ o) := (vsub_add_vsub_cancel _ _ _).symm
    have hw0 : w 0 = 1 - w 1 := by linarith
    have hlin : w 0 • (p₁ -ᵥ o) + w 1 • (p₂ -ᵥ o) = w 1 • (p₂ -ᵥ p₁) + (p₁ -ᵥ o) := by
      rw [hp2, hw0]
      module
    rw [hlin, ← vadd_vadd, vsub_vadd]
  · rintro ⟨r, rfl⟩
    simpa [AffineMap.lineMap_apply] using AffineMap.lineMap_mem_affineSpan_pair r p₁ p₂

/-- The centroid `J` lies on the median joining vertex `i₁` to the midpoint of the opposite
side `{i₂, i₃}`. -/
theorem centroid_mem_median (t : Triangle ℝ P) {i₁ i₂ i₃ : Fin 3}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    centroid t ∈ line[ℝ, t.points i₁, midpoint ℝ (t.points i₂) (t.points i₃)] := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i₁, i₂, i₃} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    fin_cases x <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> simp_all
  have hcard : ({i₁, i₂, i₃} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h₂₃]
    simp [h₁₂, h₁₃]
  have hcent : centroid t =
      ((1 / 3 : ℝ) • (t.points i₂ -ᵥ t.points i₁) +
        (1 / 3 : ℝ) • (t.points i₃ -ᵥ t.points i₁)) +ᵥ t.points i₁ := by
    rw [centroid_def, Finset.centroid_def, huniv, Finset.affineCombination_apply]
    generalize ho : (Classical.choice _ : P) = o
    simp only [Finset.weightedVSubOfPoint_apply, Finset.centroidWeights_apply, hcard,
      Finset.sum_insert (by simp [h₁₂, h₁₃] : i₁ ∉ ({i₂, i₃} : Finset _)),
      Finset.sum_pair h₂₃, Nat.cast_ofNat]
    have hp2 : t.points i₂ -ᵥ o = (t.points i₂ -ᵥ t.points i₁) + (t.points i₁ -ᵥ o) :=
      (vsub_add_vsub_cancel _ _ _).symm
    have hp3 : t.points i₃ -ᵥ o = (t.points i₃ -ᵥ t.points i₁) + (t.points i₁ -ᵥ o) :=
      (vsub_add_vsub_cancel _ _ _).symm
    have hv : (3 : ℝ)⁻¹ • (t.points i₁ -ᵥ o) +
        ((3 : ℝ)⁻¹ • (t.points i₂ -ᵥ o) + (3 : ℝ)⁻¹ • (t.points i₃ -ᵥ o)) =
        ((1 / 3 : ℝ) • (t.points i₂ -ᵥ t.points i₁) +
          (1 / 3 : ℝ) • (t.points i₃ -ᵥ t.points i₁)) + (t.points i₁ -ᵥ o) := by
      rw [hp2, hp3]
      module
    rw [hv, ← vadd_vadd, vsub_vadd]
  have hmid : (2 / 3 : ℝ) • (midpoint ℝ (t.points i₂) (t.points i₃) -ᵥ t.points i₁) +ᵥ
      t.points i₁ = centroid t := by
    rw [midpoint, AffineMap.lineMap_apply, vadd_vsub_assoc, hcent]
    congr 1
    have h32 : t.points i₃ -ᵥ t.points i₂ =
        (t.points i₃ -ᵥ t.points i₁) - (t.points i₂ -ᵥ t.points i₁) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [h32]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    module
  rw [← hmid]
  simpa [AffineMap.lineMap_apply] using AffineMap.lineMap_mem_affineSpan_pair (2 / 3 : ℝ)
    (t.points i₁) (midpoint ℝ (t.points i₂) (t.points i₃))

/-- Two distinct medians of triangle `t` intersect uniquely at the centroid `J`
(`paperfinal.tex:68`, medians `AI` and `BH` in Figure 1). -/
theorem centroid_eq_of_mem_two_medians (t : Triangle ℝ P) {p : P}
    (hp0 : p ∈ line[ℝ, t.points 0, midpoint ℝ (t.points 1) (t.points 2)])
    (hp1 : p ∈ line[ℝ, t.points 1, midpoint ℝ (t.points 2) (t.points 0)]) :
    p = centroid t := by
  rw [mem_line_iff] at hp0 hp1
  obtain ⟨r₀, hr₀⟩ := hp0
  obtain ⟨r₁, hr₁⟩ := hp1
  have hdiff : (r₀ • (midpoint ℝ (t.points 1) (t.points 2) -ᵥ t.points 0) +ᵥ t.points 0) -ᵥ
      (r₁ • (midpoint ℝ (t.points 2) (t.points 0) -ᵥ t.points 1) +ᵥ t.points 1) = (0 : V) := by
    rw [hr₀, hr₁, vsub_self]
  have hli : LinearIndependent ℝ ![t.points 1 -ᵥ t.points 0, t.points 2 -ᵥ t.points 0] := by
    have hli' := affineIndependent_iff_linearIndependent_vsub ℝ t.points (0 : Fin 3) |>.mp
      t.independent
    rw [Fintype.linearIndependent_iff] at hli' ⊢
    intro g hg
    have hg' : ∑ i : {x : Fin 3 // x ≠ 0},
        (if i.1 = 1 then g 0 else g 1) • (t.points i.1 -ᵥ t.points 0) = 0 := by
      have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by
        ext ⟨x, hx⟩
        fin_cases x <;> simp at hx ⊢
      rw [huniv, Finset.sum_pair (by decide)]
      simpa [Fin.sum_univ_two] using hg
    have hzero := hli' _ hg'
    intro i
    fin_cases i
    · simpa using hzero ⟨1, by decide⟩
    · simpa using hzero ⟨2, by decide⟩
  have hcomb : (r₀ / 2 + r₁ - 1) • (t.points 1 -ᵥ t.points 0) +
      (r₀ / 2 - r₁ / 2) • (t.points 2 -ᵥ t.points 0) = 0 := by
    have heq : (r₀ • (midpoint ℝ (t.points 1) (t.points 2) -ᵥ t.points 0) +ᵥ t.points 0) -ᵥ
        (r₁ • (midpoint ℝ (t.points 2) (t.points 0) -ᵥ t.points 1) +ᵥ t.points 1) =
        (r₀ / 2 + r₁ - 1) • (t.points 1 -ᵥ t.points 0) +
        (r₀ / 2 - r₁ / 2) • (t.points 2 -ᵥ t.points 0) := by
      simp only [midpoint, AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_vadd_eq_vsub_sub]
      have h21 : t.points 2 -ᵥ t.points 1 =
          (t.points 2 -ᵥ t.points 0) - (t.points 1 -ᵥ t.points 0) :=
        (vsub_sub_vsub_cancel_right _ _ _).symm
      have h01 : t.points 0 -ᵥ t.points 1 = -(t.points 1 -ᵥ t.points 0) :=
        (neg_vsub_eq_vsub_rev _ _).symm
      have h02 : t.points 0 -ᵥ t.points 2 = -(t.points 2 -ᵥ t.points 0) :=
        (neg_vsub_eq_vsub_rev _ _).symm
      rw [h21, h01, h02]
      simp only [invOf_eq_inv, smul_add, smul_sub, smul_smul, div_eq_mul_inv]
      module
    rwa [← heq]
  rw [Fintype.linearIndependent_iff] at hli
  have hcoeffs := hli ![r₀ / 2 + r₁ - 1, r₀ / 2 - r₁ / 2] (by
    simpa [Fin.sum_univ_two] using hcomb)
  have hc0 : r₀ / 2 + r₁ - 1 = 0 := by simpa using hcoeffs 0
  have hc1 : r₀ / 2 - r₁ / 2 = 0 := by simpa using hcoeffs 1
  have hr₀_val : r₀ = 2 / 3 := by linarith
  have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [← hr₀, hr₀_val, midpoint, AffineMap.lineMap_apply, vadd_vsub_assoc,
    centroid_def, Finset.centroid_def, huniv3, Finset.affineCombination_apply]
  generalize ho : (Classical.choice _ : P) = o
  simp only [Finset.weightedVSubOfPoint_apply, Finset.centroidWeights_apply,
    Finset.card_insert_of_notMem (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset _)),
    Finset.card_pair (by decide : (1 : Fin 3) ≠ 2), Nat.reduceAdd, Nat.cast_ofNat,
    Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset _)),
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  have hp1 : t.points 1 -ᵥ o = (t.points 1 -ᵥ t.points 0) + (t.points 0 -ᵥ o) :=
    (vsub_add_vsub_cancel _ _ _).symm
  have hp2 : t.points 2 -ᵥ o = (t.points 2 -ᵥ t.points 0) + (t.points 0 -ᵥ o) :=
    (vsub_add_vsub_cancel _ _ _).symm
  have hv : (3 : ℝ)⁻¹ • (t.points 0 -ᵥ o) +
      ((3 : ℝ)⁻¹ • (t.points 1 -ᵥ o) + (3 : ℝ)⁻¹ • (t.points 2 -ᵥ o)) =
      (2 / 3 : ℝ) • ((⅟2 : ℝ) • (t.points 2 -ᵥ t.points 1) + (t.points 1 -ᵥ t.points 0)) +
        (t.points 0 -ᵥ o) := by
    have h21 : t.points 2 -ᵥ t.points 1 =
        (t.points 2 -ᵥ t.points 0) - (t.points 1 -ᵥ t.points 0) :=
      (vsub_sub_vsub_cancel_right _ _ _).symm
    rw [hp1, hp2, h21]
    simp only [smul_add, smul_sub, smul_smul]
    norm_num
    module
  rw [hv, ← vadd_vadd, vsub_vadd]

/-- Fundamental Euler-line vector identity: `G -ᵥ D = 3 • (J -ᵥ D)`. -/
theorem orthocenter_vsub_circumcenter_eq_three_smul (t : Triangle ℝ P) :
    t.orthocenter -ᵥ t.circumcenter = (3 : ℝ) • (centroid t -ᵥ t.circumcenter) := by
  rw [t.orthocenter_eq_smul_vsub_vadd_circumcenter, centroid_def, vadd_vsub]

/-- Euler-line ratio vector identity: `G -ᵥ J = 2 • (J -ᵥ D)`. -/
theorem orthocenter_vsub_centroid_eq_two_smul (t : Triangle ℝ P) :
    t.orthocenter -ᵥ centroid t = (2 : ℝ) • (centroid t -ᵥ t.circumcenter) := by
  have h := orthocenter_vsub_circumcenter_eq_three_smul t
  have hsplit : t.orthocenter -ᵥ centroid t =
      (t.orthocenter -ᵥ t.circumcenter) - (centroid t -ᵥ t.circumcenter) :=
    (vsub_sub_vsub_cancel_right _ _ _).symm
  rw [hsplit, h]
  module

/-- The centroid `J` lies on the Euler line `line[ℝ, D, G]`. -/
theorem centroid_mem_eulerLine (t : Triangle ℝ P) :
    centroid t ∈ eulerLine t := by
  rw [eulerLine_def, mem_line_iff]
  refine ⟨(1 / 3 : ℝ), ?_⟩
  have h := orthocenter_vsub_circumcenter_eq_three_smul t
  calc
    (1 / 3 : ℝ) • (t.orthocenter -ᵥ t.circumcenter) +ᵥ t.circumcenter
      = (1 / 3 : ℝ) • ((3 : ℝ) • (centroid t -ᵥ t.circumcenter)) +ᵥ t.circumcenter := by rw [h]
    _ = (centroid t -ᵥ t.circumcenter) +ᵥ t.circumcenter := by
        congr 1
        module
    _ = centroid t := vsub_vadd _ _

/-- Circumcenter `D`, centroid `J`, and orthocenter `G` are collinear (`paperfinal.tex:68`). -/
theorem collinear_circumcenter_centroid_orthocenter (t : Triangle ℝ P) :
    Collinear ℝ ({t.circumcenter, centroid t, t.orthocenter} : Set P) := by
  rw [collinear_iff_of_mem (Set.mem_insert t.circumcenter _)]
  refine ⟨t.orthocenter -ᵥ t.circumcenter, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · refine ⟨1 / 3, ?_⟩
    have h := orthocenter_vsub_circumcenter_eq_three_smul t
    calc
      centroid t = (centroid t -ᵥ t.circumcenter) +ᵥ t.circumcenter := (vsub_vadd _ _).symm
      _ = ((1 / 3 : ℝ) • ((3 : ℝ) • (centroid t -ᵥ t.circumcenter))) +ᵥ t.circumcenter := by
          congr 1; module
      _ = (1 / 3 : ℝ) • (t.orthocenter -ᵥ t.circumcenter) +ᵥ t.circumcenter := by rw [h]
  · exact ⟨1, by simp⟩

/-- Symbolic collinearity test from Figure 1 (`fig1.png`, `paperfinal.tex:68`):
the distance from `J` to the Euler line `DG` equals `0`. -/
theorem infDist_centroid_eulerLine_eq_zero (t : Triangle ℝ P) :
    Metric.infDist (centroid t) (eulerLine t : Set P) = 0 :=
  Metric.infDist_zero_of_mem (centroid_mem_eulerLine t)

/-- Distance relation along the Euler line: `dist J G = (2 / 3) * dist D G`. -/
theorem dist_centroid_orthocenter_eq_two_thirds_dist_circumcenter_orthocenter (t : Triangle ℝ P) :
    dist (centroid t) t.orthocenter = (2 / 3 : ℝ) * dist t.circumcenter t.orthocenter := by
  rw [dist_comm (centroid t) t.orthocenter, dist_comm t.circumcenter t.orthocenter,
    dist_eq_norm_vsub V t.orthocenter (centroid t),
    dist_eq_norm_vsub V t.orthocenter t.circumcenter,
    orthocenter_vsub_centroid_eq_two_smul, orthocenter_vsub_circumcenter_eq_three_smul,
    norm_smul, norm_smul, Real.norm_ofNat, Real.norm_ofNat]
  ring

/-- Constant Euler-line distance ratio (`fig1.png`, `paperfinal.tex:70`):
for any non-equilateral triangle (`D ≠ G`), `distance(J, G) / distance(D, G) = 2 / 3`. -/
theorem dist_centroid_orthocenter_div_dist_circumcenter_orthocenter (t : Triangle ℝ P)
    (hne : t.circumcenter ≠ t.orthocenter) :
    dist (centroid t) t.orthocenter / dist t.circumcenter t.orthocenter = 2 / 3 := by
  rw [dist_centroid_orthocenter_eq_two_thirds_dist_circumcenter_orthocenter]
  have hpos : dist t.circumcenter t.orthocenter ≠ 0 := dist_ne_zero.mpr hne
  field_simp

/-- Sylvester's formula for the squared distance between the circumcenter `D` and orthocenter `G`:
`dist D G ^ 2 = 9 * R ^ 2 - (a ^ 2 + b ^ 2 + c ^ 2)`. -/
theorem dist_circumcenter_orthocenter_sq_eq (t : Triangle ℝ P) :
    dist t.circumcenter t.orthocenter ^ 2 =
      9 * t.circumradius ^ 2 - (sideA t ^ 2 + sideB t ^ 2 + sideC t ^ 2) := by
  have hsum : t.orthocenter -ᵥ t.circumcenter = ∑ i : Fin 3, (t.points i -ᵥ t.circumcenter) := by
    rw [orthocenter_vsub_circumcenter_eq_three_smul, centroid_def, Finset.centroid_def,
      ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ (by simp)]
    simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
      Finset.smul_sum, smul_smul]
    norm_num
  rw [dist_comm, dist_eq_norm_vsub V t.orthocenter t.circumcenter, hsum,
    ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, t.inner_vsub_circumcenter_vsub_circumcenter, Fin.sum_univ_three,
    dist_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2) (t.points 1),
    sideA_def, sideB_def, sideC_def]
  rw [dist_comm (t.points 0) (t.points 2)]
  ring

private lemma heron_poly_pos (t : Triangle ℝ P) :
    0 < (sideA t + sideB t + sideC t) *
      ((sideA t + sideB t - sideC t) * (sideA t - sideB t + sideC t) *
        (-sideA t + sideB t + sideC t)) := by
  have ha : 0 < sideA t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hb : 0 < sideB t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hc : 0 < sideC t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hnc : ¬Collinear ℝ ({t.points 0, t.points 1, t.points 2} : Set P) := by
    have hr : ({t.points 0, t.points 1, t.points 2} : Set P) = Set.range t.points := by
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    rw [hr]; exact affineIndependent_iff_not_collinear.mp t.independent
  have h1 : sideA t < sideB t + sideC t := by
    have hsin := sin_pos_of_not_collinear (by
      have hs : ({t.points 1, t.points 0, t.points 2} : Set P) =
          {t.points 0, t.points 1, t.points 2} := by grind
      rwa [hs])
    have hcos : -1 < Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) := by
      refine lt_of_le_of_ne (Real.neg_one_le_cos _) fun h1 ↦ ?_
      have hsc := Real.sin_sq_add_cos_sq (∠ (t.points 1) (t.points 0) (t.points 2))
      rw [← h1] at hsc
      nlinarith [sq_nonneg (Real.sin (∠ (t.points 1) (t.points 0) (t.points 2)))]
    have hlaw := law_cos (t.points 1) (t.points 0) (t.points 2)
    have hlaw' : sideA t ^ 2 = sideB t ^ 2 + sideC t ^ 2 -
        2 * sideB t * sideC t * Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) := by
      rw [sideA_def, sideB_def, sideC_def, dist_comm (t.points 0) (t.points 1), sq, sq, sq]
      linear_combination hlaw
    have hbc : 0 < 2 * sideB t * sideC t := by positivity
    have hprod : -(2 * sideB t * sideC t) <
        2 * sideB t * sideC t * Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) := by nlinarith
    have hsq : sideA t ^ 2 < (sideB t + sideC t) ^ 2 := by
      calc
        sideA t ^ 2 = sideB t ^ 2 + sideC t ^ 2 -
            2 * sideB t * sideC t * Real.cos (∠ (t.points 1) (t.points 0) (t.points 2)) := hlaw'
        _ < sideB t ^ 2 + sideC t ^ 2 + 2 * sideB t * sideC t := by linarith
        _ = (sideB t + sideC t) ^ 2 := by ring
    nlinarith
  have h2 : sideB t < sideA t + sideC t := by
    have hsin := sin_pos_of_not_collinear (by
      have hs : ({t.points 2, t.points 1, t.points 0} : Set P) =
          {t.points 0, t.points 1, t.points 2} := by grind
      rwa [hs])
    have hcos : -1 < Real.cos (∠ (t.points 2) (t.points 1) (t.points 0)) := by
      refine lt_of_le_of_ne (Real.neg_one_le_cos _) fun h1 ↦ ?_
      have hsc := Real.sin_sq_add_cos_sq (∠ (t.points 2) (t.points 1) (t.points 0))
      rw [← h1] at hsc
      nlinarith [sq_nonneg (Real.sin (∠ (t.points 2) (t.points 1) (t.points 0)))]
    have hlaw := law_cos (t.points 2) (t.points 1) (t.points 0)
    have hlaw' : sideB t ^ 2 = sideA t ^ 2 + sideC t ^ 2 -
        2 * sideA t * sideC t * Real.cos (∠ (t.points 2) (t.points 1) (t.points 0)) := by
      rw [sideA_def, sideB_def, sideC_def, dist_comm (t.points 1) (t.points 2), sq, sq, sq]
      linear_combination hlaw
    have hac : 0 < 2 * sideA t * sideC t := by positivity
    have hprod : -(2 * sideA t * sideC t) <
        2 * sideA t * sideC t * Real.cos (∠ (t.points 2) (t.points 1) (t.points 0)) := by nlinarith
    have hsq : sideB t ^ 2 < (sideA t + sideC t) ^ 2 := by
      calc
        sideB t ^ 2 = sideA t ^ 2 + sideC t ^ 2 -
            2 * sideA t * sideC t * Real.cos (∠ (t.points 2) (t.points 1) (t.points 0)) := hlaw'
        _ < sideA t ^ 2 + sideC t ^ 2 + 2 * sideA t * sideC t := by linarith
        _ = (sideA t + sideC t) ^ 2 := by ring
    nlinarith
  have h3 : sideC t < sideA t + sideB t := by
    have hsin := sin_pos_of_not_collinear (by
      have hs : ({t.points 0, t.points 2, t.points 1} : Set P) =
          {t.points 0, t.points 1, t.points 2} := by grind
      rwa [hs])
    have hcos : -1 < Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) := by
      refine lt_of_le_of_ne (Real.neg_one_le_cos _) fun h1 ↦ ?_
      have hsc := Real.sin_sq_add_cos_sq (∠ (t.points 0) (t.points 2) (t.points 1))
      rw [← h1] at hsc
      nlinarith [sq_nonneg (Real.sin (∠ (t.points 0) (t.points 2) (t.points 1)))]
    have hlaw := law_cos (t.points 0) (t.points 2) (t.points 1)
    have hlaw' : sideC t ^ 2 = sideA t ^ 2 + sideB t ^ 2 -
        2 * sideA t * sideB t * Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) := by
      rw [sideA_def, sideB_def, sideC_def, dist_comm (t.points 2) (t.points 0), sq, sq, sq]
      linear_combination hlaw
    have hab : 0 < 2 * sideA t * sideB t := by positivity
    have hprod : -(2 * sideA t * sideB t) <
        2 * sideA t * sideB t * Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) := by nlinarith
    have hsq : sideC t ^ 2 < (sideA t + sideB t) ^ 2 := by
      calc
        sideC t ^ 2 = sideA t ^ 2 + sideB t ^ 2 -
            2 * sideA t * sideB t * Real.cos (∠ (t.points 0) (t.points 2) (t.points 1)) := hlaw'
        _ < sideA t ^ 2 + sideB t ^ 2 + 2 * sideA t * sideB t := by linarith
        _ = (sideA t + sideB t) ^ 2 := by ring
    nlinarith
  have hp0 : 0 < sideA t + sideB t + sideC t := by linarith
  have hp1 : 0 < sideA t + sideB t - sideC t := by linarith
  have hp2 : 0 < sideA t - sideB t + sideC t := by linarith
  have hp3 : 0 < -sideA t + sideB t + sideC t := by linarith
  positivity

/-- Positivity of the Heron radical denominator `heronDenom a b c` for every triangle `t`. -/
theorem heronDenom_pos (t : Triangle ℝ P) :
    0 < heronDenom (sideA t) (sideB t) (sideC t) := by
  rw [heronDenom_def]
  have ha : 0 < sideA t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hb : 0 < sideB t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hc : 0 < sideC t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hp := heron_poly_pos t
  have hsum : 0 < sideA t + sideB t + sideC t := by linarith
  have hprod : 0 < (sideA t + sideB t - sideC t) * (sideA t - sideB t + sideC t) *
      (-sideA t + sideB t + sideC t) := by nlinarith
  exact mul_pos (Real.sqrt_pos.mpr hsum) (Real.sqrt_pos.mpr hprod)

private lemma heronDenom_sq_eq (t : Triangle ℝ P) :
    heronDenom (sideA t) (sideB t) (sideC t) ^ 2 =
      (sideA t + sideB t + sideC t) *
        ((sideA t + sideB t - sideC t) * (sideA t - sideB t + sideC t) *
          (-sideA t + sideB t + sideC t)) := by
  rw [heronDenom_def, mul_pow]
  have ha : 0 < sideA t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hb : 0 < sideB t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hc : 0 < sideC t := dist_pos.mpr (t.independent.injective.ne (by decide))
  have hp := heron_poly_pos t
  have hsum : 0 ≤ sideA t + sideB t + sideC t := by linarith
  have hprod : 0 ≤ (sideA t + sideB t - sideC t) * (sideA t - sideB t + sideC t) *
      (-sideA t + sideB t + sideC t) := by nlinarith
  rw [Real.sq_sqrt hsum, Real.sq_sqrt hprod]

private lemma circumradius_sq_mul_heron_eq (t : Triangle ℝ P) :
    t.circumradius ^ 2 *
      ((sideA t + sideB t + sideC t) *
        ((sideA t + sideB t - sideC t) * (sideA t - sideB t + sideC t) *
          (-sideA t + sideB t + sideC t))) =
      sideA t ^ 2 * sideB t ^ 2 * sideC t ^ 2 := by
  obtain ⟨w, hw1, hwc⟩ :=
    eq_affineCombination_of_mem_affineSpan_of_fintype t.circumcenter_mem_affineSpan
  have hsumw : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three] using hw1
  have hvsum : w 0 • (t.points 0 -ᵥ t.circumcenter) + w 1 • (t.points 1 -ᵥ t.circumcenter) +
      w 2 • (t.points 2 -ᵥ t.circumcenter) = (0 : V) := by
    have hcomb := congrArg (· -ᵥ t.circumcenter) hwc
    rw [vsub_self, ← Finset.sum_smul_vsub_const_eq_affineCombination_vsub _ _ _ _ hw1,
      Fin.sum_univ_three] at hcomb
    exact hcomb.symm
  have hdot0 : inner ℝ (w 0 • (t.points 0 -ᵥ t.circumcenter) +
      w 1 • (t.points 1 -ᵥ t.circumcenter) +
      w 2 • (t.points 2 -ᵥ t.circumcenter)) (t.points 0 -ᵥ t.circumcenter) = 0 := by
    rw [hvsum, inner_zero_left]
  have hdot1 : inner ℝ (w 0 • (t.points 0 -ᵥ t.circumcenter) +
      w 1 • (t.points 1 -ᵥ t.circumcenter) +
      w 2 • (t.points 2 -ᵥ t.circumcenter)) (t.points 1 -ᵥ t.circumcenter) = 0 := by
    rw [hvsum, inner_zero_left]
  have hdot2 : inner ℝ (w 0 • (t.points 0 -ᵥ t.circumcenter) +
      w 1 • (t.points 1 -ᵥ t.circumcenter) +
      w 2 • (t.points 2 -ᵥ t.circumcenter)) (t.points 2 -ᵥ t.circumcenter) = 0 := by
    rw [hvsum, inner_zero_left]
  simp only [inner_add_left, real_inner_smul_left, t.inner_vsub_circumcenter_vsub_circumcenter,
    dist_self, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    dist_comm (t.points 1) (t.points 0), dist_comm (t.points 0) (t.points 2),
    dist_comm (t.points 2) (t.points 1), ← sideA_def, ← sideB_def, ← sideC_def]
    at hdot0 hdot1 hdot2
  set a := sideA t
  set b := sideB t
  set c := sideC t
  set R := t.circumradius
  have eq0 : c ^ 2 * w 1 + b ^ 2 * w 2 = 2 * R ^ 2 := by
    linear_combination -2 * hdot0 + 2 * R ^ 2 * hsumw
  have eq1 : c ^ 2 * w 0 + a ^ 2 * w 2 = 2 * R ^ 2 := by
    linear_combination -2 * hdot1 + 2 * R ^ 2 * hsumw
  have eq2 : b ^ 2 * w 0 + a ^ 2 * w 1 = 2 * R ^ 2 := by
    linear_combination -2 * hdot2 + 2 * R ^ 2 * hsumw
  linear_combination
    (-1 / 2 : ℝ) * (a ^ 2 * (b ^ 2 + c ^ 2 - a ^ 2) * eq0 +
      b ^ 2 * (c ^ 2 + a ^ 2 - b ^ 2) * eq1 +
      c ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2) * eq2 -
      2 * a ^ 2 * b ^ 2 * c ^ 2 * hsumw)

/-- Polynomial identity relating `dist D G ^ 2` and `eulerSextic a b c`. -/
theorem dist_circumcenter_orthocenter_sq_mul_heron_eq_eulerSextic (t : Triangle ℝ P) :
    dist t.circumcenter t.orthocenter ^ 2 * heronDenom (sideA t) (sideB t) (sideC t) ^ 2 =
      eulerSextic (sideA t) (sideB t) (sideC t) := by
  rw [dist_circumcenter_orthocenter_sq_eq, heronDenom_sq_eq]
  have hR := circumradius_sq_mul_heron_eq t
  rw [eulerSextic_def]
  linear_combination 9 * hR

/-- Non-negativity of `eulerSextic a b c` for every triangle `t`. -/
theorem eulerSextic_nonneg (t : Triangle ℝ P) :
    0 ≤ eulerSextic (sideA t) (sideB t) (sideC t) := by
  rw [← dist_circumcenter_orthocenter_sq_mul_heron_eq_eulerSextic]
  positivity

/-- Exact symbolic GXWeb formula for `distance(D, G)` in Figure 1 (`fig1.png`):
`distance(D, G) = √(eulerSextic a b c) / heronDenom a b c`. -/
theorem dist_circumcenter_orthocenter_eq_symbolic (t : Triangle ℝ P) :
    dist t.circumcenter t.orthocenter =
      Real.sqrt (eulerSextic (sideA t) (sideB t) (sideC t)) /
        heronDenom (sideA t) (sideB t) (sideC t) := by
  have hd_nonneg : 0 ≤ dist t.circumcenter t.orthocenter := dist_nonneg
  have hh_pos : 0 < heronDenom (sideA t) (sideB t) (sideC t) := heronDenom_pos t
  have hs_nonneg : 0 ≤ eulerSextic (sideA t) (sideB t) (sideC t) := eulerSextic_nonneg t
  have hsq : (dist t.circumcenter t.orthocenter * heronDenom (sideA t) (sideB t) (sideC t)) ^ 2 =
      Real.sqrt (eulerSextic (sideA t) (sideB t) (sideC t)) ^ 2 := by
    rw [mul_pow, dist_circumcenter_orthocenter_sq_mul_heron_eq_eulerSextic,
      Real.sq_sqrt hs_nonneg]
  have hposL : 0 ≤ dist t.circumcenter t.orthocenter * heronDenom (sideA t) (sideB t) (sideC t) :=
    mul_nonneg hd_nonneg hh_pos.le
  have hposR : 0 ≤ Real.sqrt (eulerSextic (sideA t) (sideB t) (sideC t)) :=
    Real.sqrt_nonneg _
  have hprod : dist t.circumcenter t.orthocenter * heronDenom (sideA t) (sideB t) (sideC t) =
      Real.sqrt (eulerSextic (sideA t) (sideB t) (sideC t)) := by
    nlinarith
  exact (eq_div_iff hh_pos.ne').mpr hprod

/-- Exact symbolic GXWeb formula for `distance(J, G)` in Figure 1 (`fig1.png`):
`distance(J, G) = 2 · √(eulerSextic a b c) / (3 · heronDenom a b c)`. -/
theorem dist_centroid_orthocenter_eq_symbolic (t : Triangle ℝ P) :
    dist (centroid t) t.orthocenter =
      2 * Real.sqrt (eulerSextic (sideA t) (sideB t) (sideC t)) /
        (3 * heronDenom (sideA t) (sideB t) (sideC t)) := by
  rw [dist_centroid_orthocenter_eq_two_thirds_dist_circumcenter_orthocenter,
    dist_circumcenter_orthocenter_eq_symbolic]
  ring

end GeneralTriangle

section ConcreteWitnessAndErratum

/-- Planar Euclidean space `ℝ²` used for concrete triangle witnesses. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def pts345 : Fin 3 → Plane
  | 0 => !₂[0, 0]
  | 1 => !₂[0, 3]
  | 2 => !₂[4, 0]

private lemma affineIndependent_pts345 : AffineIndependent ℝ pts345 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ pts345 (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext ⟨x, hx⟩
    fin_cases x <;> simp at hx ⊢
  rw [huniv, Finset.sum_pair (by decide)] at hg
  have hcoord0 := congrArg (fun v : Plane ↦ v 0) hg
  have hcoord1 := congrArg (fun v : Plane ↦ v 1) hg
  simp [pts345] at hcoord0 hcoord1
  intro ⟨x, hx⟩
  fin_cases x
  · exact absurd rfl hx
  · simpa using hcoord1
  · simpa using hcoord0

/-- Non-equilateral `(3, 4, 5)` right triangle `A = (0, 0)`, `B = (0, 3)`, `C = (4, 0)`. -/
noncomputable def triangle345 : Triangle ℝ Plane where
  points := pts345
  independent := affineIndependent_pts345

private lemma triangle345_circumcenter_eq :
    triangle345.circumcenter = !₂[2, 3 / 2] := by
  refine (triangle345.eq_circumcenter_of_dist_eq (r := 5 / 2) ?_ ?_).symm
  · have h0 : triangle345.points 0 ∈ affineSpan ℝ (Set.range triangle345.points) :=
      mem_affineSpan ℝ (Set.mem_range_self (0 : Fin 3))
    have h1 : triangle345.points 1 ∈ affineSpan ℝ (Set.range triangle345.points) :=
      mem_affineSpan ℝ (Set.mem_range_self (1 : Fin 3))
    have h2 : triangle345.points 2 ∈ affineSpan ℝ (Set.range triangle345.points) :=
      mem_affineSpan ℝ (Set.mem_range_self (2 : Fin 3))
    have hmid : (1 / 2 : ℝ) • (triangle345.points 1 -ᵥ triangle345.points 0) +ᵥ
        ((1 / 2 : ℝ) • (triangle345.points 2 -ᵥ triangle345.points 0) +ᵥ
          triangle345.points 0) = (!₂[2, 3 / 2] : Plane) := by
      ext i; fin_cases i <;> simp [triangle345, pts345] <;> norm_num
    rw [← hmid]
    exact AffineSubspace.smul_vsub_vadd_mem _ _ h1 h0
      (AffineSubspace.smul_vsub_vadd_mem _ _ h2 h0 h0)
  · intro i
    fin_cases i
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.dist_eq]
      have hsq : |((0 : ℝ) - 2)| ^ 2 + |(0 : ℝ) - 3 / 2| ^ 2 = (5 / 2) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.dist_eq]
      have hsq : |((0 : ℝ) - 2)| ^ 2 + |(3 : ℝ) - 3 / 2| ^ 2 = (5 / 2) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.dist_eq]
      have hsq : |((4 : ℝ) - 2)| ^ 2 + |(0 : ℝ) - 3 / 2| ^ 2 = (5 / 2) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]

private lemma triangle345_centroid_eq :
    centroid triangle345 = !₂[4 / 3, 1] := by
  have huniv3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [centroid_def, Finset.centroid_def, huniv3, Finset.affineCombination_apply]
  ext i
  fin_cases i <;>
  · simp [Finset.centroidWeights_apply, triangle345, pts345]
    ring

private lemma triangle345_orthocenter_eq :
    triangle345.orthocenter = !₂[0, 0] := by
  rw [triangle345.orthocenter_eq_smul_vsub_vadd_circumcenter, ← centroid_def,
    triangle345_centroid_eq, triangle345_circumcenter_eq]
  ext i
  fin_cases i <;> simp <;> norm_num

/-- Joint satisfiability and exact numerical verification of Figure 1 on `triangle345`:
`D ≠ G`, `distance(J, DG) = 0`, and `distance(J, G) / distance(D, G) = 2 / 3`. -/
theorem triangle345_eulerLine_values :
    triangle345.circumcenter ≠ triangle345.orthocenter ∧
      Metric.infDist (centroid triangle345) (eulerLine triangle345 : Set Plane) = 0 ∧
      dist (centroid triangle345) triangle345.orthocenter /
        dist triangle345.circumcenter triangle345.orthocenter = 2 / 3 := by
  have hne : triangle345.circumcenter ≠ triangle345.orthocenter := by
    rw [triangle345_circumcenter_eq, triangle345_orthocenter_eq]
    intro h
    have h0 := congrArg (fun v : Plane ↦ v 0) h
    simp at h0
  exact ⟨hne, infDist_centroid_eulerLine_eq_zero triangle345,
    dist_centroid_orthocenter_div_dist_circumcenter_orthocenter triangle345 hne⟩

/-- Erratum counterexample (`paperfinal.tex:46,55,68`): on `triangle345`, the true incenter
`triangle345.incenter = (1, 1)` is NOT collinear with the circumcenter `D` and orthocenter `G`,
confirming that point `J` in Figure 1 is the centroid rather than the incenter. -/
theorem true_incenter_not_on_eulerLine_345 :
    triangle345.incenter ∉ eulerLine triangle345 ∧
      ¬Collinear ℝ ({triangle345.circumcenter, triangle345.incenter,
        triangle345.orthocenter} : Set Plane) := by
  have hang102 : ∠ (triangle345.points 1) (triangle345.points 0) (triangle345.points 2) =
      Real.pi / 2 := by
    rw [EuclideanGeometry.angle, InnerProductGeometry.angle, Real.arccos_eq_pi_div_two,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, triangle345, pts345]
  have hang201 : ∠ (triangle345.points 2) (triangle345.points 0) (triangle345.points 1) =
      Real.pi / 2 := by
    rw [angle_comm]
    exact hang102
  have ha : sideA triangle345 = 5 := by
    rw [sideA_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq]
    have h25 : |((0 : ℝ) - 4)| ^ 2 + |(3 : ℝ) - 0| ^ 2 = 5 ^ 2 := by norm_num
    rw [h25, Real.sqrt_sq (by norm_num)]
  have hsb : sideB triangle345 = 4 := by
    rw [sideB_def, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq]
    have h16 : |((4 : ℝ) - 0)| ^ 2 + |(0 : ℝ) - 0| ^ 2 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  have h1 : triangle345.height 1 = 3 := by
    rw [triangle345.height_eq_sin_mul_dist (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2),
      hang102, Real.sin_pi_div_two, one_mul, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq]
    have h9 : |((0 : ℝ) - 0)| ^ 2 + |(3 : ℝ) - 0| ^ 2 = 3 ^ 2 := by norm_num
    rw [h9, Real.sqrt_sq (by norm_num)]
  have h2 : triangle345.height 2 = 4 := by
    rw [triangle345.height_eq_sin_mul_dist (by decide : (2 : Fin 3) ≠ 0)
      (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1),
      hang201, Real.sin_pi_div_two, one_mul, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [triangle345, pts345, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.dist_eq]
    have h16 : |((4 : ℝ) - 0)| ^ 2 + |(0 : ℝ) - 0| ^ 2 = 4 ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by norm_num)]
  have h0 : triangle345.height 0 = 12 / 5 := by
    have hh01 := triangle345.height_eq_sin_mul_dist (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    have hh10 := triangle345.height_eq_sin_mul_dist (by decide : (1 : Fin 3) ≠ 0)
      (by decide : (1 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 2)
    have hsin0 := sin_angle_mul_dist_eq_sin_angle_mul_dist
      (triangle345.points 0) (triangle345.points 1) (triangle345.points 2)
    have hprod : sideA triangle345 * triangle345.height 0 =
        sideB triangle345 * triangle345.height 1 := by
      rw [sideA_def, sideB_def, hh01, hh10]
      rw [angle_comm (triangle345.points 2) (triangle345.points 0) (triangle345.points 1)] at hsin0
      calc
        dist (triangle345.points 1) (triangle345.points 2) *
            (Real.sin (∠ (triangle345.points 0) (triangle345.points 1) (triangle345.points 2)) *
              dist (triangle345.points 0) (triangle345.points 1))
          = (Real.sin (∠ (triangle345.points 0) (triangle345.points 1) (triangle345.points 2)) *
              dist (triangle345.points 1) (triangle345.points 2)) *
              dist (triangle345.points 0) (triangle345.points 1) := by ring
        _ = (Real.sin (∠ (triangle345.points 1) (triangle345.points 0) (triangle345.points 2)) *
              dist (triangle345.points 2) (triangle345.points 0)) *
              dist (triangle345.points 0) (triangle345.points 1) := by rw [hsin0]
        _ = dist (triangle345.points 2) (triangle345.points 0) *
              (Real.sin (∠ (triangle345.points 1) (triangle345.points 0) (triangle345.points 2)) *
              dist (triangle345.points 1) (triangle345.points 0)) := by
            rw [dist_comm (triangle345.points 0) (triangle345.points 1)]
            ring
    rw [ha, hsb, h1] at hprod
    linarith
  have hinc : triangle345.incenter = !₂[1, 1] := by
    have hsum_inv : ∑ x : Fin 3, (triangle345.height x)⁻¹ = (12 / 5)⁻¹ + 3⁻¹ + 4⁻¹ := by
      rw [Fin.sum_univ_three, h0, h1, h2]
    rw [triangle345.incenter_eq_affineCombination, Finset.affineCombination_apply,
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simp only [Simplex.excenterWeights, Pi.smul_apply, smul_eq_mul,
      Simplex.excenterWeightsUnnorm_empty_apply, hsum_inv]
    rw [h0, h1, h2]
    ext i
    fin_cases i <;>
    · simp [triangle345, pts345]
      ring
  have hnotmem : triangle345.incenter ∉ eulerLine triangle345 := by
    rw [eulerLine_def, mem_line_iff, hinc, triangle345_circumcenter_eq,
      triangle345_orthocenter_eq]
    rintro ⟨r, hr⟩
    have hc0 := congrArg (fun v : Plane ↦ v 0) hr
    have hc1 := congrArg (fun v : Plane ↦ v 1) hr
    simp at hc0 hc1
    linarith
  refine ⟨hnotmem, fun hcol ↦ hnotmem ?_⟩
  rw [collinear_iff_of_mem (Set.mem_insert _ _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rG, hrG⟩ := hv triangle345.orthocenter (by simp)
  obtain ⟨rI, hrI⟩ := hv triangle345.incenter (by simp)
  have hne : triangle345.circumcenter ≠ triangle345.orthocenter :=
    triangle345_eulerLine_values.1
  have hrG_ne : rG ≠ 0 := by
    rintro rfl
    simp at hrG
    exact hne hrG.symm
  have hv_eq : rG⁻¹ • (triangle345.orthocenter -ᵥ triangle345.circumcenter) = v := by
    rw [hrG, vadd_vsub, inv_smul_smul₀ hrG_ne]
  have hline : AffineMap.lineMap triangle345.circumcenter triangle345.orthocenter (rI * rG⁻¹) =
      triangle345.incenter := by
    rw [AffineMap.lineMap_apply, mul_smul, hv_eq, ← hrI]
  rw [← hline, eulerLine_def]
  simpa [AffineMap.lineMap_apply] using AffineMap.lineMap_mem_affineSpan_pair (rI * rG⁻¹)
    triangle345.circumcenter triangle345.orthocenter

end ConcreteWitnessAndErratum

end Papers.arxiv_2401_13701.EulerLine

end
