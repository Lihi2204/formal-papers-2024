module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Strniša, Mitja Jančič, Gregor Kosec,
   "Numerical analysis of small-strain elasto-plastic deformation using local Radial Basis
   Function approximation with Picard iteration", arXiv:2405.04970 (v1),
   https://arxiv.org/abs/2405.04970v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.RbfFd
public import PaperLib.NumericalAnalysis.Approximation.Shepard.MeshPacking
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# PHS RBF-FD Operators and Advancing-Front Node Quality

This module formalizes the mesh-free node-quality and local PHS RBF-FD stencil operator
foundations from Section 3 of Strniša, Jančič, and Kosec (`arXiv:2405.04970v1`), building
directly on the polyharmonic spline RBF-FD, mesh packing, and Euclidean spatial calculus
foundations:

1. **Scattered node quality and advancing-front annulus candidates**: connection of minimum
   internodal spacing to `Metric.separationRadius` and `Metric.fillDistance` (via
   `Metric.separationRadius_le_fillDistance`), the uniform `m`-point annulus candidate generator
   `annulusCandidate` (used with $m = 12$), exact radial distance and chordal separation bounds,
   and preservation of the minimum spacing invariant under sequential filtering and insertion.
2. **Cubic PHS RBF-FD first and second partial derivative stencil weights**: parameter
   compatibility for $k = 3, m = 3, n = 20$ in $\mathbb{R}^2$ ($\dim \Pi_3(\mathbb{R}^2) = 10$),
   stencil weights `phsPartialWeights` and `phsSecondPartialWeights` with planar specializations
   $\mathbf{w}^{\partial x}, \mathbf{w}^{\partial y}, \mathbf{w}^{\partial^2 x},
   \mathbf{w}^{\partial^2 y}, \mathbf{w}^{\partial x \partial y}$, saddle-point equation,
   cardinal-basis derivative identities, Schwarz symmetry, Laplacian-trace consistency, exactness on
   the cubic PHS interpolant, and exact polynomial reproduction.

## Main declarations

* `Papers.arxiv_2405_04970.IsPairwiseSeparated`,
  `Papers.arxiv_2405_04970.le_two_mul_separationRadius_of_isPairwiseSeparated`,
  `Papers.arxiv_2405_04970.annulusCandidate`,
  `Papers.arxiv_2405_04970.dist_annulusCandidate_center`,
  `Papers.arxiv_2405_04970.dist_annulusCandidate_ge`,
  `Papers.arxiv_2405_04970.dist_annulusCandidate_twelve_ge`,
  `Papers.arxiv_2405_04970.filterAndInsertCandidates`,
  `Papers.arxiv_2405_04970.isPairwiseSeparated_filterAndInsertCandidates`.
* `Papers.arxiv_2405_04970.finrank_cubicPoly2D`,
  `Papers.arxiv_2405_04970.cubicPoly2D_dim_le_paperStencil`,
  `Papers.arxiv_2405_04970.phsPartialWeights`,
  `Papers.arxiv_2405_04970.phsSecondPartialWeights`,
  `Papers.arxiv_2405_04970.phsDxWeights`, `Papers.arxiv_2405_04970.phsDyWeights`,
  `Papers.arxiv_2405_04970.phsDxxWeights`, `Papers.arxiv_2405_04970.phsDyyWeights`,
  `Papers.arxiv_2405_04970.phsDxyWeights`,
  `Papers.arxiv_2405_04970.phsPartialWeights_eq_partialDeriv_phsCardinalBasis`,
  `Papers.arxiv_2405_04970.phsSecondPartialWeights_eq_partialDeriv_phsCardinalBasis`,
  `Papers.arxiv_2405_04970.phsSecondPartialWeights_comm`,
  `Papers.arxiv_2405_04970.sum_phsSecondPartialWeights_diag_eq_phsLaplacianWeights`,
  `sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace`,
  `sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace`.

## Source correspondence

`paper_plasticity_2d.tex` (Section 3, `arXiv:2405.04970v1`):
* Section 3.1: `IsPairwiseSeparated`,
  `annulusCandidate`, `dist_annulusCandidate_center`, `dist_annulusCandidate_twelve_ge`,
  `filterAndInsertCandidates`, `isPairwiseSeparated_filterAndInsertCandidates`.
* Section 3.2 & 3.4: `finrank_cubicPoly2D`, `cubicPoly2D_dim_le_paperStencil`,
  `phsPartialWeights`, `phsSecondPartialWeights`, `phsDxWeights`, `phsDyWeights`,
  `phsDxxWeights`, `phsDyyWeights`, `phsDxyWeights`,
  `phsSaddleMatrix_mulVec_phsPartialWeights`, `phsSaddleMatrix_mulVec_phsSecondPartialWeights`,
  `phsPartialWeights_eq_partialDeriv_phsCardinalBasis`,
  `phsSecondPartialWeights_eq_partialDeriv_phsCardinalBasis`,
  `sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace`,
  `sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace TauCeti.PDE
export PaperLib.Analysis.PDE (
  laplacian_eq_sum_partialDeriv_of_contDiffAt
  partialDeriv
  partialDeriv_add
  partialDeriv_clm
  partialDeriv_comm
  partialDeriv_congr_nhds
  partialDeriv_const
  partialDeriv_const_smul
  partialDeriv_sum
  spatialDiv
  spatialDiv_apply
)
end TauCeti.PDE

namespace Papers.arxiv_2405_04970

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace

/-! ### 1. Scattered Node Quality and Advancing-Front Annulus Candidates -/

section NodeGeneration

/-- A node set `X` has minimum internodal spacing at least `h_min` if every pair of distinct
nodes in `X` has distance at least `h_min`. -/
def IsPairwiseSeparated (X : Set (EuclideanSpace ℝ (Fin 2))) (h_min : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → h_min ≤ dist x y

/-- Definitional characterization of `IsPairwiseSeparated`. -/
theorem isPairwiseSeparated_def (X : Set (EuclideanSpace ℝ (Fin 2))) (h_min : ℝ) :
    IsPairwiseSeparated X h_min = ∀ x ∈ X, ∀ y ∈ X, x ≠ y → h_min ≤ dist x y := rfl

/-- Characterization of `IsPairwiseSeparated`. -/
@[simp, grind =]
theorem isPairwiseSeparated_iff {X : Set (EuclideanSpace ℝ (Fin 2))} {h_min : ℝ} :
    IsPairwiseSeparated X h_min ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → h_min ≤ dist x y := Iff.rfl

/-- Any nontrivial node set with minimum pairwise spacing `h_min` has separation radius at
least `h_min / 2`. -/
theorem le_two_mul_separationRadius_of_isPairwiseSeparated
    {X : Set (EuclideanSpace ℝ (Fin 2))} {h_min : ℝ}
    (hX : IsPairwiseSeparated X h_min) (hX_nt : X.Nontrivial) :
    h_min ≤ 2 * Metric.separationRadius X := by
  obtain ⟨xa, hxa, xb, hxb, hne⟩ := hX_nt
  have hSne : ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}).Nonempty :=
    ⟨dist xa xb, (⟨xa, hxa⟩, ⟨xb, hxb⟩), fun h ↦ hne (congrArg Subtype.val h), rfl⟩
  rw [Metric.separationRadius_def]
  have hmul : 2 * ((1 / 2 : ℝ) *
      sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2})) =
      sInf ((fun p : X × X ↦ dist p.1.1 p.2.1) '' {p : X × X | p.1 ≠ p.2}) := by ring
  rw [hmul]
  refine le_csInf hSne ?_
  rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hxy, rfl⟩
  exact hX x hx y hy (fun h ↦ hxy (Subtype.ext h))

/-- Combined spacing and packing bound: on a preconnected bounded domain `Ω`, any nontrivial node
set `X ⊆ closure Ω` with minimum internodal spacing `h_min` satisfies
`h_min / 2 ≤ Metric.separationRadius X ≤ Metric.fillDistance X Ω`. -/
theorem half_spacing_le_separationRadius_le_fillDistance
    {X Ω : Set (EuclideanSpace ℝ (Fin 2))} {h_min : ℝ}
    (hΩ : IsPreconnected Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hX_sub : X ⊆ closure Ω)
    (hX_nt : X.Nontrivial) (hX_sep : IsPairwiseSeparated X h_min) :
    h_min / 2 ≤ Metric.separationRadius X ∧
      Metric.separationRadius X ≤ Metric.fillDistance X Ω := by
  have h1 : h_min / 2 ≤ Metric.separationRadius X := by
    linarith [le_two_mul_separationRadius_of_isPairwiseSeparated hX_sep hX_nt]
  exact ⟨h1, Metric.separationRadius_le_fillDistance hΩ hΩ_bdd hX_sub hX_nt⟩

/-- Uniform advancing-front annulus candidate generator placing `m` candidates around `x_c` at
radius `r` with initial rotation angle `θ₀`:
`x_c + r * (cos (θ₀ + 2π j / m), sin (θ₀ + 2π j / m))`. -/
noncomputable def annulusCandidate (x_c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) (m : ℕ)
    (j : Fin m) : EuclideanSpace ℝ (Fin 2) :=
  x_c + !₂[r * Real.cos (θ₀ + 2 * Real.pi * (j : ℝ) / m),
            r * Real.sin (θ₀ + 2 * Real.pi * (j : ℝ) / m)]

/-- Definitional formula for `annulusCandidate`. -/
theorem annulusCandidate_def (x_c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) (m : ℕ) (j : Fin m) :
    annulusCandidate x_c r θ₀ m j =
      x_c + !₂[r * Real.cos (θ₀ + 2 * Real.pi * (j : ℝ) / m),
                r * Real.sin (θ₀ + 2 * Real.pi * (j : ℝ) / m)] := rfl

/-- First coordinate of `annulusCandidate`. -/
@[simp, grind =]
theorem annulusCandidate_apply_zero (x_c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) (m : ℕ)
    (j : Fin m) :
    annulusCandidate x_c r θ₀ m j 0 =
      x_c 0 + r * Real.cos (θ₀ + 2 * Real.pi * (j : ℝ) / m) := rfl

/-- Second coordinate of `annulusCandidate`. -/
@[simp, grind =]
theorem annulusCandidate_apply_one (x_c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) (m : ℕ)
    (j : Fin m) :
    annulusCandidate x_c r θ₀ m j 1 =
      x_c 1 + r * Real.sin (θ₀ + 2 * Real.pi * (j : ℝ) / m) := rfl

/-- Every annulus candidate lies at exact Euclidean distance `r` from the center `x_c` when
`0 ≤ r`. -/
theorem dist_annulusCandidate_center (x_c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) (m : ℕ) (j : Fin m) :
    dist (annulusCandidate x_c r θ₀ m j) x_c = r := by
  let α : ℝ := θ₀ + 2 * Real.pi * (j : ℝ) / m
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [annulusCandidate_apply_zero, annulusCandidate_apply_one, Real.dist_eq,
    add_sub_cancel_left]
  have hsq : |r * Real.cos α| ^ 2 + |r * Real.sin α| ^ 2 = r ^ 2 := by
    rw [sq_abs, sq_abs]
    calc (r * Real.cos α) ^ 2 + (r * Real.sin α) ^ 2
        = r ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hr]

/-- Exact chordal distance formula between two annulus candidates on the same circle of
radius `r ≥ 0`. -/
theorem dist_annulusCandidate_eq (x_c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) (m : ℕ) (j₁ j₂ : Fin m) :
    dist (annulusCandidate x_c r θ₀ m j₁) (annulusCandidate x_c r θ₀ m j₂) =
      2 * r * |Real.sin (Real.pi * ((j₂ : ℝ) - j₁) / m)| := by
  let α₁ : ℝ := θ₀ + 2 * Real.pi * (j₁ : ℝ) / m
  let α₂ : ℝ := θ₀ + 2 * Real.pi * (j₂ : ℝ) / m
  let δ : ℝ := Real.pi * ((j₂ : ℝ) - j₁) / m
  have hdiff : (α₁ - α₂) / 2 = -δ := by dsimp [α₁, α₂, δ]; ring
  have hcos : Real.cos α₁ - Real.cos α₂ =
      -2 * Real.sin ((α₁ + α₂) / 2) * Real.sin ((α₁ - α₂) / 2) := by
    simpa [mul_assoc] using Real.cos_sub_cos α₁ α₂
  have hsin : Real.sin α₁ - Real.sin α₂ =
      2 * Real.sin ((α₁ - α₂) / 2) * Real.cos ((α₁ + α₂) / 2) := by
    simpa [mul_assoc] using Real.sin_sub_sin α₁ α₂
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [annulusCandidate_apply_zero, annulusCandidate_apply_one, Real.dist_eq]
  have h0 : x_c 0 + r * Real.cos α₁ - (x_c 0 + r * Real.cos α₂) =
      r * (Real.cos α₁ - Real.cos α₂) := by ring
  have h1 : x_c 1 + r * Real.sin α₁ - (x_c 1 + r * Real.sin α₂) =
      r * (Real.sin α₁ - Real.sin α₂) := by ring
  change Real.sqrt (|x_c 0 + r * Real.cos α₁ - (x_c 0 + r * Real.cos α₂)| ^ 2 +
    |x_c 1 + r * Real.sin α₁ - (x_c 1 + r * Real.sin α₂)| ^ 2) = _
  rw [h0, h1, sq_abs, sq_abs, hcos, hsin, hdiff, Real.sin_neg]
  have hsum_sq : (r * (-2 * Real.sin ((α₁ + α₂) / 2) * -Real.sin δ)) ^ 2 +
      (r * (2 * -Real.sin δ * Real.cos ((α₁ + α₂) / 2))) ^ 2 =
      (2 * r * Real.sin δ) ^ 2 := by
    calc (r * (-2 * Real.sin ((α₁ + α₂) / 2) * -Real.sin δ)) ^ 2 +
          (r * (2 * -Real.sin δ * Real.cos ((α₁ + α₂) / 2))) ^ 2
        = (2 * r * Real.sin δ) ^ 2 *
            (Real.sin ((α₁ + α₂) / 2) ^ 2 + Real.cos ((α₁ + α₂) / 2) ^ 2) := by ring
      _ = (2 * r * Real.sin δ) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [hsum_sq, Real.sqrt_sq_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
    abs_of_nonneg hr]

private lemma sin_pi_div_le_abs_sin_mul {m k : ℕ} (hm : 2 ≤ m) (hk1 : 1 ≤ k) (hk2 : k ≤ m - 1) :
    Real.sin (Real.pi / m) ≤ |Real.sin (Real.pi * (k : ℝ) / m)| := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1 : Real.pi / m ≤ Real.pi * (k : ℝ) / m := by
    have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    calc Real.pi / m = Real.pi * 1 / m := by ring
      _ ≤ Real.pi * (k : ℝ) / m := by gcongr
  have h2 : Real.pi * (k : ℝ) / m ≤ Real.pi - Real.pi / m := by
    have hk_real : (k : ℝ) ≤ (m : ℝ) - 1 := by
      have : k + 1 ≤ m := by omega
      have hcast : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast this
      push_cast at hcast; linarith
    calc Real.pi * (k : ℝ) / m
        ≤ Real.pi * ((m : ℝ) - 1) / m := by gcongr
      _ = Real.pi - Real.pi / m := by field_simp [hm_pos.ne']
  have hnonneg : 0 ≤ Real.sin (Real.pi * (k : ℝ) / m) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [div_pos Real.pi_pos hm_pos])
  rw [abs_of_nonneg hnonneg]
  rcases le_or_gt (Real.pi * (k : ℝ) / m) (Real.pi / 2) with hle | hgt
  · exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [div_pos Real.pi_pos hm_pos, Real.pi_pos],
        by linarith [div_pos Real.pi_pos hm_pos]⟩
      ⟨by linarith [div_pos Real.pi_pos hm_pos, Real.pi_pos], hle⟩ h1
  · have hm_pi : -(Real.pi / 2) ≤ Real.pi / m :=
      by linarith [div_pos Real.pi_pos hm_pos, Real.pi_pos]
    have hcomp : Real.pi / m ≤ Real.pi - Real.pi * (k : ℝ) / m := by linarith
    have hcomp_half : Real.pi - Real.pi * (k : ℝ) / m ≤ Real.pi / 2 := by linarith
    rw [← Real.sin_pi_sub (Real.pi * (k : ℝ) / m)]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨hm_pi, by linarith⟩ ⟨by linarith [div_pos Real.pi_pos hm_pos], hcomp_half⟩ hcomp

/-- Chordal separation lower bound between distinct annulus candidates: for `0 ≤ r`, `2 ≤ m`,
and `j₁ ≠ j₂`, `2 * r * sin(π / m) ≤ dist (annulusCandidate x_c r θ₀ m j₁) ...`, which is
strictly positive whenever `0 < r`. -/
theorem dist_annulusCandidate_ge (x_c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (θ₀ : ℝ) {m : ℕ} (hm : 2 ≤ m) {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) :
    2 * r * Real.sin (Real.pi / m) ≤
      dist (annulusCandidate x_c r θ₀ m j₁) (annulusCandidate x_c r θ₀ m j₂) := by
  rw [dist_annulusCandidate_eq x_c hr θ₀ m j₁ j₂]
  have hsin : Real.sin (Real.pi / m) ≤ |Real.sin (Real.pi * ((j₂ : ℝ) - j₁) / m)| := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · let k := j₂.1 - j₁.1
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ m - 1 := by omega
      have hsub : (j₂ : ℝ) - j₁ = (k : ℝ) := by
        have hle : j₁.1 ≤ j₂.1 := hlt.le
        simp only [k, Nat.cast_sub hle]
      rw [hsub]
      exact sin_pi_div_le_abs_sin_mul hm hk1 hk2
    · let k := j₁.1 - j₂.1
      have hk1 : 1 ≤ k := by omega
      have hk2 : k ≤ m - 1 := by omega
      have hsub : (j₂ : ℝ) - j₁ = -(k : ℝ) := by
        have hle : j₂.1 ≤ j₁.1 := hgt.le
        simp only [k, Nat.cast_sub hle]; ring
      rw [hsub, show Real.pi * -(k : ℝ) / m = -(Real.pi * (k : ℝ) / m) by ring, Real.sin_neg,
        abs_neg]
      exact sin_pi_div_le_abs_sin_mul hm hk1 hk2
  exact mul_le_mul_of_nonneg_left hsin (by positivity)

/-- Positivity of the chordal separation lower bound `2 * r * sin(π / m)` for `0 < r` and
`2 ≤ m`. -/
theorem two_mul_sin_pi_div_pos {r : ℝ} (hr : 0 < r) {m : ℕ} (hm : 2 ≤ m) :
    0 < 2 * r * Real.sin (Real.pi / m) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1 : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos
  have h2 : Real.pi / m < Real.pi :=
    div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  exact mul_pos (by positivity) (Real.sin_pos_of_pos_of_lt_pi h1 h2)

/-- Specialization to the 12-candidate annulus used by the advancing-front node generator:
any two distinct candidates are separated by at least `2 * r * sin(π / 12) > 0` for `0 < r`. -/
theorem dist_annulusCandidate_twelve_ge (x_c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (θ₀ : ℝ) {j₁ j₂ : Fin 12} (hne : j₁ ≠ j₂) :
    0 < 2 * r * Real.sin (Real.pi / 12) ∧
      2 * r * Real.sin (Real.pi / 12) ≤
        dist (annulusCandidate x_c r θ₀ 12 j₁) (annulusCandidate x_c r θ₀ 12 j₂) := by
  refine ⟨two_mul_sin_pi_div_pos hr (by norm_num), ?_⟩
  simpa using dist_annulusCandidate_ge x_c hr.le θ₀ (by norm_num) hne

/-- Single advancing-front candidate acceptance predicate: `y` lies in `Ω` and is at distance at
least `h_min` from all existing nodes in `X`. -/
def IsAdmissibleCandidate (X Ω : Set (EuclideanSpace ℝ (Fin 2))) (h_min : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  y ∈ Ω ∧ ∀ x ∈ X, h_min ≤ dist y x

/-- Sequential candidate filtering and insertion step: processes a list of candidate points,
retaining and inserting each candidate lying in `Ω` at distance at least `h_min` from all
previously retained nodes. -/
noncomputable def filterAndInsertCandidates (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (h_min : ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
    (cands : List (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact cands.foldl
    (fun acc y ↦ if y ∈ Ω ∧ ∀ x ∈ acc, h_min ≤ dist y x then insert y acc else acc) X

/-- Empty candidate list leaves `X` unchanged under `filterAndInsertCandidates`. -/
@[simp, grind =]
theorem filterAndInsertCandidates_nil (Ω : Set (EuclideanSpace ℝ (Fin 2))) (h_min : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 2))) :
    filterAndInsertCandidates Ω h_min X [] = X := rfl

/-- Acceptance step of `filterAndInsertCandidates` when `y ∈ Ω` and `y` is separated by at
least `h_min` from all nodes in `X`. -/
theorem filterAndInsertCandidates_cons_of_pos (Ω : Set (EuclideanSpace ℝ (Fin 2))) (h_min : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 2))) (y : EuclideanSpace ℝ (Fin 2))
    (ys : List (EuclideanSpace ℝ (Fin 2)))
    (hy : y ∈ Ω ∧ ∀ x ∈ X, h_min ≤ dist y x) :
    filterAndInsertCandidates Ω h_min X (y :: ys) =
      filterAndInsertCandidates Ω h_min (insert y X) ys := by
  classical
  unfold filterAndInsertCandidates
  rw [List.foldl_cons]
  split_ifs
  rfl

/-- Rejection step of `filterAndInsertCandidates` when `y` lies outside `Ω` or closer than
`h_min` to some node in `X`. -/
theorem filterAndInsertCandidates_cons_of_neg (Ω : Set (EuclideanSpace ℝ (Fin 2))) (h_min : ℝ)
    (X : Set (EuclideanSpace ℝ (Fin 2))) (y : EuclideanSpace ℝ (Fin 2))
    (ys : List (EuclideanSpace ℝ (Fin 2)))
    (hy : ¬ (y ∈ Ω ∧ ∀ x ∈ X, h_min ≤ dist y x)) :
    filterAndInsertCandidates Ω h_min X (y :: ys) =
      filterAndInsertCandidates Ω h_min X ys := by
  classical
  unfold filterAndInsertCandidates
  rw [List.foldl_cons]
  split_ifs
  rfl

/-- Every existing node in `X` remains in `filterAndInsertCandidates Ω h_min X cands`. -/
theorem subset_filterAndInsertCandidates (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (h_min : ℝ) (X : Set (EuclideanSpace ℝ (Fin 2)))
    (cands : List (EuclideanSpace ℝ (Fin 2))) :
    X ⊆ filterAndInsertCandidates Ω h_min X cands := by
  induction cands generalizing X with
  | nil => exact Subset.rfl
  | cons y ys ih =>
    by_cases hy : y ∈ Ω ∧ ∀ x ∈ X, h_min ≤ dist y x
    · rw [filterAndInsertCandidates_cons_of_pos Ω h_min X y ys hy]
      exact (Set.subset_insert y X).trans (ih (insert y X))
    · rw [filterAndInsertCandidates_cons_of_neg Ω h_min X y ys hy]
      exact ih X

/-- Finiteness preservation under `filterAndInsertCandidates`. -/
theorem finite_filterAndInsertCandidates (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (h_min : ℝ) {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : X.Finite)
    (cands : List (EuclideanSpace ℝ (Fin 2))) :
    (filterAndInsertCandidates Ω h_min X cands).Finite := by
  induction cands generalizing X with
  | nil => exact hX
  | cons y ys ih =>
    by_cases hy : y ∈ Ω ∧ ∀ x ∈ X, h_min ≤ dist y x
    · rw [filterAndInsertCandidates_cons_of_pos Ω h_min X y ys hy]
      exact ih (hX.insert y)
    · rw [filterAndInsertCandidates_cons_of_neg Ω h_min X y ys hy]
      exact ih hX

/-- Every node added during `filterAndInsertCandidates` belongs to `Ω`. -/
theorem mem_or_mem_domain_of_mem_filterAndInsertCandidates
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {h_min : ℝ} {X : Set (EuclideanSpace ℝ (Fin 2))}
    {cands : List (EuclideanSpace ℝ (Fin 2))} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ filterAndInsertCandidates Ω h_min X cands) :
    z ∈ X ∨ z ∈ Ω := by
  induction cands generalizing X with
  | nil => exact Or.inl hz
  | cons y ys ih =>
    by_cases hy : y ∈ Ω ∧ ∀ x ∈ X, h_min ≤ dist y x
    · rw [filterAndInsertCandidates_cons_of_pos Ω h_min X y ys hy] at hz
      rcases ih hz with hz' | hzΩ
      · rcases Set.mem_insert_iff.mp hz' with rfl | hzX
        · exact Or.inr hy.1
        · exact Or.inl hzX
      · exact Or.inr hzΩ
    · rw [filterAndInsertCandidates_cons_of_neg Ω h_min X y ys hy] at hz
      exact ih hz

/-- **Minimum internodal spacing invariant**: if existing nodes in `X` have pairwise distance at
least `h_min`, then after sequentially filtering and inserting any candidate list `cands`, the
updated node set still has pairwise distance at least `h_min`. -/
theorem isPairwiseSeparated_filterAndInsertCandidates
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) {h_min : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : IsPairwiseSeparated X h_min)
    (cands : List (EuclideanSpace ℝ (Fin 2))) :
    IsPairwiseSeparated (filterAndInsertCandidates Ω h_min X cands) h_min := by
  induction cands generalizing X with
  | nil => exact hX
  | cons y ys ih =>
    by_cases hy : y ∈ Ω ∧ ∀ x ∈ X, h_min ≤ dist y x
    · rw [filterAndInsertCandidates_cons_of_pos Ω h_min X y ys hy]
      refine ih ?_
      intro a ha b hb hab
      rcases Set.mem_insert_iff.mp ha with rfl | haX <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hbX
      · exact (hab rfl).elim
      · exact hy.2 b hbX
      · rw [dist_comm]; exact hy.2 a haX
      · exact hX a haX b hbX hab
    · rw [filterAndInsertCandidates_cons_of_neg Ω h_min X y ys hy]
      exact ih hX

/-- Annulus advancing-front specialization: filtering and inserting the 12 annulus candidates
around `x_c` preserves minimum internodal spacing `h_min`. -/
theorem isPairwiseSeparated_filterAndInsert_annulusTwelve
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) {h_min : ℝ}
    {X : Set (EuclideanSpace ℝ (Fin 2))} (hX : IsPairwiseSeparated X h_min)
    (x_c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ) :
    IsPairwiseSeparated
      (filterAndInsertCandidates Ω h_min X (List.ofFn (annulusCandidate x_c r θ₀ 12))) h_min :=
  isPairwiseSeparated_filterAndInsertCandidates Ω hX _

end NodeGeneration

/-! ### 2. PHS RBF-FD First and Second Partial Derivative Stencil Weights -/

section DerivativeWeights

/-- The dimension of planar cubic polynomials $\Pi_3(\mathbb{R}^2)$ is $10$. -/
theorem finrank_cubicPoly2D :
    Module.finrank ℝ (RadialBasis.euclideanPolySubspace 2 3) = 10 := by
  rw [RadialBasis.finrank_euclideanPolySubspace]
  decide

/-- Compatibility of the paper's parameters ($d = 2, k = 3, m = 3, n = 20$):
$\dim \Pi_3(\mathbb{R}^2) = \binom{2+3}{3} = 10 \le 20$ and $\lfloor 3/2 \rfloor \le 3$. -/
theorem cubicPoly2D_dim_le_paperStencil : (2 + 3).choose 3 ≤ 20 ∧ 3 / 2 ≤ 3 := by
  decide

/-- Sharp invertibility characterization of the cubic PHS saddle-point matrix with cubic
polynomial augmentation in $\mathbb{R}^2$ (`k = 3, m = 3`). -/
theorem isUnit_phsSaddleMatrix_two_three_three_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) :
    IsUnit (RadialBasis.phsSaddleMatrix 2 3 3 x) ↔ RadialBasis.IsPolyUnisolventOn 2 3 x :=
  RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by norm_num) (by norm_num) hx

/-- The PHS RBF-FD weights $w^{\partial_a} \in \mathbb{R}^\iota$ approximating the first coordinate
partial derivative $\partial_a g(x_c)$ on stencil `x`. -/
noncomputable def phsPartialWeights (d ℓ deg : ℕ) (a : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) : ι → ℝ :=
  RadialBasis.rbfFunctionalWeights d ℓ deg x
    (fun j ↦ TauCeti.PDE.partialDeriv a (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j)) x_c)
    (fun α ↦ TauCeti.PDE.partialDeriv a (RadialBasis.euclideanMonomial d α.1) x_c)

/-- Definitional formula for `phsPartialWeights`. -/
theorem phsPartialWeights_def (d ℓ deg : ℕ) (a : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    phsPartialWeights d ℓ deg a x x_c =
      RadialBasis.rbfFunctionalWeights d ℓ deg x
        (fun j ↦
          TauCeti.PDE.partialDeriv a (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j)) x_c)
        (fun α ↦ TauCeti.PDE.partialDeriv a (RadialBasis.euclideanMonomial d α.1) x_c) := rfl

/-- Polynomial Lagrange multipliers accompanying `phsPartialWeights`. -/
noncomputable def phsPartialPolyMultipliers (d ℓ deg : ℕ) (a : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) : MvPolynomial.PrincipalLattice d deg → ℝ :=
  RadialBasis.rbfFunctionalPolyMultipliers d ℓ deg x
    (fun j ↦ TauCeti.PDE.partialDeriv a (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j)) x_c)
    (fun α ↦ TauCeti.PDE.partialDeriv a (RadialBasis.euclideanMonomial d α.1) x_c)

/-- Definitional formula for `phsPartialPolyMultipliers`. -/
theorem phsPartialPolyMultipliers_def (d ℓ deg : ℕ) (a : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    phsPartialPolyMultipliers d ℓ deg a x x_c =
      RadialBasis.rbfFunctionalPolyMultipliers d ℓ deg x
        (fun j ↦
          TauCeti.PDE.partialDeriv a (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j)) x_c)
        (fun α ↦ TauCeti.PDE.partialDeriv a (RadialBasis.euclideanMonomial d α.1) x_c) := rfl

/-- The PHS RBF-FD weights $w^{\partial_a \partial_b} \in \mathbb{R}^\iota$ approximating the
second coordinate partial derivative $\partial_a(\partial_b g)(x_c)$ on stencil `x`. -/
noncomputable def phsSecondPartialWeights (d ℓ deg : ℕ) (a b : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) : ι → ℝ :=
  RadialBasis.rbfFunctionalWeights d ℓ deg x
    (fun j ↦ TauCeti.PDE.partialDeriv a
      (TauCeti.PDE.partialDeriv b (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j))) x_c)
    (fun α ↦ TauCeti.PDE.partialDeriv a
      (TauCeti.PDE.partialDeriv b (RadialBasis.euclideanMonomial d α.1)) x_c)

/-- Definitional formula for `phsSecondPartialWeights`. -/
theorem phsSecondPartialWeights_def (d ℓ deg : ℕ) (a b : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    phsSecondPartialWeights d ℓ deg a b x x_c =
      RadialBasis.rbfFunctionalWeights d ℓ deg x
        (fun j ↦ TauCeti.PDE.partialDeriv a
          (TauCeti.PDE.partialDeriv b (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j))) x_c)
        (fun α ↦ TauCeti.PDE.partialDeriv a
          (TauCeti.PDE.partialDeriv b (RadialBasis.euclideanMonomial d α.1)) x_c) := rfl

/-- Polynomial Lagrange multipliers accompanying `phsSecondPartialWeights`. -/
noncomputable def phsSecondPartialPolyMultipliers (d ℓ deg : ℕ) (a b : Fin d) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) : MvPolynomial.PrincipalLattice d deg → ℝ :=
  RadialBasis.rbfFunctionalPolyMultipliers d ℓ deg x
    (fun j ↦ TauCeti.PDE.partialDeriv a
      (TauCeti.PDE.partialDeriv b (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j))) x_c)
    (fun α ↦ TauCeti.PDE.partialDeriv a
      (TauCeti.PDE.partialDeriv b (RadialBasis.euclideanMonomial d α.1)) x_c)

/-- Definitional formula for `phsSecondPartialPolyMultipliers`. -/
theorem phsSecondPartialPolyMultipliers_def (d ℓ deg : ℕ) (a b : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    phsSecondPartialPolyMultipliers d ℓ deg a b x x_c =
      RadialBasis.rbfFunctionalPolyMultipliers d ℓ deg x
        (fun j ↦ TauCeti.PDE.partialDeriv a
          (TauCeti.PDE.partialDeriv b (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j))) x_c)
        (fun α ↦ TauCeti.PDE.partialDeriv a
          (TauCeti.PDE.partialDeriv b (RadialBasis.euclideanMonomial d α.1)) x_c) := rfl

/-- Planar $\partial_x$ PHS RBF-FD stencil weights $\mathbf{w}^{\partial x}$. -/
noncomputable def phsDxWeights (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) : ι → ℝ :=
  phsPartialWeights 2 ℓ deg 0 x x_c

/-- Definitional formula for `phsDxWeights`. -/
theorem phsDxWeights_def (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) :
    phsDxWeights ℓ deg x x_c = phsPartialWeights 2 ℓ deg 0 x x_c := rfl

/-- Planar $\partial_y$ PHS RBF-FD stencil weights $\mathbf{w}^{\partial y}$. -/
noncomputable def phsDyWeights (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) : ι → ℝ :=
  phsPartialWeights 2 ℓ deg 1 x x_c

/-- Definitional formula for `phsDyWeights`. -/
theorem phsDyWeights_def (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) :
    phsDyWeights ℓ deg x x_c = phsPartialWeights 2 ℓ deg 1 x x_c := rfl

/-- Planar $\partial_{xx}$ PHS RBF-FD stencil weights $\mathbf{w}^{\partial^2 x}$. -/
noncomputable def phsDxxWeights (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) : ι → ℝ :=
  phsSecondPartialWeights 2 ℓ deg 0 0 x x_c

/-- Definitional formula for `phsDxxWeights`. -/
theorem phsDxxWeights_def (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) :
    phsDxxWeights ℓ deg x x_c = phsSecondPartialWeights 2 ℓ deg 0 0 x x_c := rfl

/-- Planar $\partial_{yy}$ PHS RBF-FD stencil weights $\mathbf{w}^{\partial^2 y}$. -/
noncomputable def phsDyyWeights (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) : ι → ℝ :=
  phsSecondPartialWeights 2 ℓ deg 1 1 x x_c

/-- Definitional formula for `phsDyyWeights`. -/
theorem phsDyyWeights_def (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) :
    phsDyyWeights ℓ deg x x_c = phsSecondPartialWeights 2 ℓ deg 1 1 x x_c := rfl

/-- Planar mixed $\partial_x \partial_y$ PHS RBF-FD stencil weights
$\mathbf{w}^{\partial x \partial y}$. -/
noncomputable def phsDxyWeights (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) : ι → ℝ :=
  phsSecondPartialWeights 2 ℓ deg 0 1 x x_c

/-- Definitional formula for `phsDxyWeights`. -/
theorem phsDxyWeights_def (ℓ deg : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → EuclideanSpace ℝ (Fin 2)) (x_c : EuclideanSpace ℝ (Fin 2)) :
    phsDxyWeights ℓ deg x x_c = phsSecondPartialWeights 2 ℓ deg 0 1 x x_c := rfl

/-- Augmented saddle-point linear system for `phsPartialWeights`. -/
theorem phsSaddleMatrix_mulVec_phsPartialWeights {d ℓ deg : ℕ} (a : Fin d) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    RadialBasis.phsSaddleMatrix d ℓ deg x *ᵥ
        Sum.elim (phsPartialWeights d ℓ deg a x x_c)
          (phsPartialPolyMultipliers d ℓ deg a x x_c) =
      Sum.elim
        (fun j ↦ TauCeti.PDE.partialDeriv a (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j)) x_c)
        (fun α ↦ TauCeti.PDE.partialDeriv a (RadialBasis.euclideanMonomial d α.1) x_c) :=
  RadialBasis.phsSaddleMatrix_mulVec_rbfFunctionalWeights hunit _ _

/-- Augmented saddle-point linear system for `phsSecondPartialWeights`. -/
theorem phsSaddleMatrix_mulVec_phsSecondPartialWeights {d ℓ deg : ℕ} (a b : Fin d) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d ℓ deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    RadialBasis.phsSaddleMatrix d ℓ deg x *ᵥ
        Sum.elim (phsSecondPartialWeights d ℓ deg a b x x_c)
          (phsSecondPartialPolyMultipliers d ℓ deg a b x x_c) =
      Sum.elim
        (fun j ↦ TauCeti.PDE.partialDeriv a
          (TauCeti.PDE.partialDeriv b (fun z ↦ RadialBasis.polyharmonicKernel ℓ z (x j))) x_c)
        (fun α ↦ TauCeti.PDE.partialDeriv a
          (TauCeti.PDE.partialDeriv b (RadialBasis.euclideanMonomial d α.1)) x_c) :=
  RadialBasis.phsSaddleMatrix_mulVec_rbfFunctionalWeights hunit _ _

private lemma partialDeriv_finset_sum_mul {d : ℕ} {κ : Type*} (s : Finset κ)
    (a : Fin d) (c : κ → ℝ) (g : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (hg : ∀ k ∈ s, DifferentiableAt ℝ (g k) x_c) :
    TauCeti.PDE.partialDeriv a (fun z ↦ ∑ k ∈ s, c k * g k z) x_c =
      ∑ k ∈ s, c k * TauCeti.PDE.partialDeriv a (g k) x_c := by
  have hterm : ∀ k ∈ s, DifferentiableAt ℝ (fun z ↦ c k * g k z) x_c := fun k hk ↦
    (differentiableAt_const (c k)).mul (hg k hk)
  rw [TauCeti.PDE.partialDeriv_sum s a hterm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simpa only [smul_eq_mul] using TauCeti.PDE.partialDeriv_const_smul a (c k) (hg k hk)

private lemma eventually_all_finset {α E : Type*} [TopologicalSpace E] (s : Finset α)
    {x : E} {P : α → E → Prop} (h : ∀ k ∈ s, ∀ᶠ y in 𝓝 x, P k y) :
    ∀ᶠ y in 𝓝 x, ∀ k ∈ s, P k y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : ∀ᶠ y in 𝓝 x, P a y := h a (Finset.mem_insert_self a s)
    have hs' : ∀ᶠ y in 𝓝 x, ∀ k ∈ s, P k y :=
      ih fun k hk ↦ h k (Finset.mem_insert_of_mem hk)
    filter_upwards [ha', hs'] with y hya hys k hk
    rcases Finset.mem_insert.mp hk with rfl | hks
    · exact hya
    · exact hys k hks

private lemma secondPartialDeriv_finset_sum_mul {d : ℕ} {κ : Type*} (s : Finset κ)
    (a b : Fin d) (c : κ → ℝ) (g : κ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x_c : EuclideanSpace ℝ (Fin d)) (hg : ∀ k ∈ s, ContDiffAt ℝ 2 (g k) x_c) :
    TauCeti.PDE.partialDeriv a
        (TauCeti.PDE.partialDeriv b (fun z ↦ ∑ k ∈ s, c k * g k z)) x_c =
      ∑ k ∈ s, c k * TauCeti.PDE.partialDeriv a (TauCeti.PDE.partialDeriv b (g k)) x_c := by
  have hev : ∀ᶠ y in 𝓝 x_c, ∀ k ∈ s, ContDiffAt ℝ 2 (g k) y :=
    eventually_all_finset s fun k hk ↦ (hg k hk).eventually (by simp)
  have hinner : TauCeti.PDE.partialDeriv b (fun z ↦ ∑ k ∈ s, c k * g k z) =ᶠ[𝓝 x_c]
      fun y ↦ ∑ k ∈ s, c k * TauCeti.PDE.partialDeriv b (g k) y := by
    filter_upwards [hev] with y hy
    exact partialDeriv_finset_sum_mul s b c g y fun k hk ↦
      (hy k hk).differentiableAt (by norm_num)
  rw [TauCeti.PDE.partialDeriv_congr_nhds a hinner]
  exact partialDeriv_finset_sum_mul s a c (fun k ↦ TauCeti.PDE.partialDeriv b (g k)) x_c
    fun k hk ↦ (PaperLib.Analysis.PDE.ContDiffAt.partialDeriv (hg k hk) (m := 1)
      (by norm_num) b).differentiableAt (by norm_num)

private lemma rbfWeights_eq_sum_cardinalCoeffs {d deg : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)} (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (mΦ : ι → ℝ) (mP : MvPolynomial.PrincipalLattice d deg → ℝ) (i : ι) :
    RadialBasis.rbfFunctionalWeights d 3 deg x mΦ mP i =
      ∑ j, RadialBasis.phsCardinalCoeffs d 3 deg x i (Sum.inl j) * mΦ j +
        ∑ α, RadialBasis.phsCardinalCoeffs d 3 deg x i (Sum.inr α) * mP α := by
  let M := RadialBasis.phsSaddleMatrix d 3 deg x
  let u : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := M⁻¹ *ᵥ Sum.elim mΦ mP
  let v : ι ⊕ MvPolynomial.PrincipalLattice d deg → ℝ := RadialBasis.phsCardinalCoeffs d 3 deg x i
  have hMu : M *ᵥ u = Sum.elim mΦ mP := by
    dsimp [u]
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hMv : M *ᵥ v = Sum.elim (Pi.single i 1) 0 :=
    RadialBasis.phsSaddleMatrix_mulVec_phsCardinalCoeffs hunit i
  have hdual : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    calc u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [RadialBasis.isSymm_phsSaddleMatrix d 3 deg x]
      _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  rw [hMv, hMu] at hdual
  simpa [RadialBasis.rbfFunctionalWeights_def, dotProduct, Fintype.sum_sum_type, Pi.single_apply,
    u, v] using hdual

/-- **Cardinal-basis first-derivative identity for radial cubics**: when
`phsSaddleMatrix d 3 deg x` is invertible, each RBF-FD first-derivative weight equals
`∂_a ψ_i(x_c)`. -/
theorem phsPartialWeights_eq_partialDeriv_phsCardinalBasis {d deg : ℕ} (a : Fin d) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsPartialWeights d 3 deg a x x_c i =
      TauCeti.PDE.partialDeriv a (RadialBasis.phsCardinalBasis d 3 deg x i) x_c := by
  rw [phsPartialWeights_def, rbfWeights_eq_sum_cardinalCoeffs hunit]
  let v := RadialBasis.phsCardinalCoeffs d 3 deg x i
  have hsplit : RadialBasis.phsCardinalBasis d 3 deg x i =
      fun z ↦ ∑ k ∈ (Finset.univ : Finset (ι ⊕ MvPolynomial.PrincipalLattice d deg)),
        v k * Sum.elim (fun j w ↦ RadialBasis.polyharmonicKernel 3 w (x j))
          (fun α w ↦ RadialBasis.euclideanMonomial d α.1 w) k z := by
    ext z; simp [RadialBasis.phsCardinalBasis_def, v, Fintype.sum_sum_type]
  rw [hsplit, partialDeriv_finset_sum_mul]
  · simp [Fintype.sum_sum_type, v]
  · intro k _
    cases k with
    | inl j =>
      exact (RadialBasis.contDiff_polyharmonicKernel_three (x j)).differentiable
        (by norm_num) x_c
    | inr α =>
      exact (RadialBasis.contDiff_euclideanMonomial d α.1 2).differentiable
        (by norm_num) x_c

/-- **Cardinal-basis second-derivative identity for radial cubics**: when
`phsSaddleMatrix d 3 deg x` is invertible, each RBF-FD second-derivative weight equals
`∂_a (∂_b ψ_i)(x_c)`. -/
theorem phsSecondPartialWeights_eq_partialDeriv_phsCardinalBasis {d deg : ℕ} (a b : Fin d)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) (i : ι) :
    phsSecondPartialWeights d 3 deg a b x x_c i =
      TauCeti.PDE.partialDeriv a
        (TauCeti.PDE.partialDeriv b (RadialBasis.phsCardinalBasis d 3 deg x i)) x_c := by
  rw [phsSecondPartialWeights_def, rbfWeights_eq_sum_cardinalCoeffs hunit]
  let v := RadialBasis.phsCardinalCoeffs d 3 deg x i
  have hsplit : RadialBasis.phsCardinalBasis d 3 deg x i =
      fun z ↦ ∑ k ∈ (Finset.univ : Finset (ι ⊕ MvPolynomial.PrincipalLattice d deg)),
        v k * Sum.elim (fun j w ↦ RadialBasis.polyharmonicKernel 3 w (x j))
          (fun α w ↦ RadialBasis.euclideanMonomial d α.1 w) k z := by
    ext z; simp [RadialBasis.phsCardinalBasis_def, v, Fintype.sum_sum_type]
  rw [hsplit, secondPartialDeriv_finset_sum_mul]
  · simp [Fintype.sum_sum_type, v]
  · intro k _
    cases k with
    | inl j => exact (RadialBasis.contDiff_polyharmonicKernel_three (x j)).contDiffAt
    | inr α => exact (RadialBasis.contDiff_euclideanMonomial d α.1 2).contDiffAt

/-- **Schwarz symmetry of cubic PHS second-derivative weights**:
`phsSecondPartialWeights d 3 deg a b x x_c = phsSecondPartialWeights d 3 deg b a x x_c`. -/
theorem phsSecondPartialWeights_comm {d deg : ℕ} (a b : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d)) (x_c : EuclideanSpace ℝ (Fin d)) :
    phsSecondPartialWeights d 3 deg a b x x_c = phsSecondPartialWeights d 3 deg b a x x_c := by
  ext i
  simp only [phsSecondPartialWeights_def]
  congr 2
  · funext j
    exact TauCeti.PDE.partialDeriv_comm
      (RadialBasis.contDiff_polyharmonicKernel_three (x j)).contDiffAt a b
  · funext α
    exact TauCeti.PDE.partialDeriv_comm
      (RadialBasis.contDiff_euclideanMonomial d α.1 2).contDiffAt a b

/-- **Diagonal trace identity**: the sum of the diagonal cubic PHS second-derivative weights
equals `RadialBasis.phsLaplacianWeights d 3 deg x x_c i`. -/
theorem sum_phsSecondPartialWeights_diag_eq_phsLaplacianWeights {d deg : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (x : ι → EuclideanSpace ℝ (Fin d))
    (x_c : EuclideanSpace ℝ (Fin d)) (i : ι) :
    ∑ a : Fin d, phsSecondPartialWeights d 3 deg a a x x_c i =
      RadialBasis.phsLaplacianWeights d 3 deg x x_c i := by
  simp only [phsSecondPartialWeights_def, RadialBasis.phsLaplacianWeights_def,
    RadialBasis.rbfFunctionalWeights_def, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  cases k with
  | inl j =>
    simpa using (TauCeti.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
      (RadialBasis.contDiff_polyharmonicKernel_three (x j)).contDiffAt).symm
  | inr α =>
    simpa using (TauCeti.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
      (RadialBasis.contDiff_euclideanMonomial d α.1 2).contDiffAt).symm

/-- **Exact first partial derivative of the cubic PHS interpolant**: when
`phsSaddleMatrix d 3 deg x` is invertible, `∑ i, w_i^{\partial_a} g(x_i) = ∂_a \hat{g}(x_c)`. -/
theorem sum_phsPartialWeights_mul_eq_partialDeriv_polyharmonicInterpolant {d deg : ℕ}
    (a : Fin d) {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i, phsPartialWeights d 3 deg a x x_c i * g (x i) =
      TauCeti.PDE.partialDeriv a (RadialBasis.polyharmonicInterpolant d 3 deg x g) x_c := by
  have hfun : RadialBasis.polyharmonicInterpolant d 3 deg x g =
      fun z ↦ ∑ i ∈ Finset.univ, g (x i) * RadialBasis.phsCardinalBasis d 3 deg x i z :=
    funext (RadialBasis.polyharmonicInterpolant_eq_sum_cardinalBasis d 3 deg x g)
  rw [hfun, partialDeriv_finset_sum_mul _ a _ _ x_c fun i _ ↦
    (RadialBasis.contDiff_phsCardinalBasis_three x i).differentiable (by norm_num) x_c]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [phsPartialWeights_eq_partialDeriv_phsCardinalBasis a hunit x_c i, mul_comm]

/-- **Exact second partial derivative of the cubic PHS interpolant**: when
`phsSaddleMatrix d 3 deg x` is invertible,
`∑ i, w_i^{\partial_a \partial_b} g(x_i) = ∂_a(∂_b \hat{g})(x_c)`. -/
theorem sum_phsSecondPartialWeights_mul_eq_partialDeriv_polyharmonicInterpolant {d deg : ℕ}
    (a b : Fin d) {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∑ i, phsSecondPartialWeights d 3 deg a b x x_c i * g (x i) =
      TauCeti.PDE.partialDeriv a
        (TauCeti.PDE.partialDeriv b (RadialBasis.polyharmonicInterpolant d 3 deg x g)) x_c := by
  have hfun : RadialBasis.polyharmonicInterpolant d 3 deg x g =
      fun z ↦ ∑ i ∈ Finset.univ, g (x i) * RadialBasis.phsCardinalBasis d 3 deg x i z :=
    funext (RadialBasis.polyharmonicInterpolant_eq_sum_cardinalBasis d 3 deg x g)
  rw [hfun, secondPartialDeriv_finset_sum_mul _ a b _ _ x_c fun i _ ↦
    (RadialBasis.contDiff_phsCardinalBasis_three x i).contDiffAt]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [phsSecondPartialWeights_eq_partialDeriv_phsCardinalBasis a b hunit x_c i, mul_comm]

/-- **Polynomial exactness of cubic PHS first-derivative weights**: when
`phsSaddleMatrix d 3 deg x` is invertible, `∑ i, w_i^{\partial_a} p(x_i) = ∂_a p(x_c)` for
every `p ∈ RadialBasis.euclideanPolySubspace d deg`. -/
theorem sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace {d deg : ℕ}
    (a : Fin d) {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace d deg) :
    ∑ i, phsPartialWeights d 3 deg a x x_c i * p (x i) =
      TauCeti.PDE.partialDeriv a p x_c := by
  rw [sum_phsPartialWeights_mul_eq_partialDeriv_polyharmonicInterpolant a hunit x_c p,
    funext (RadialBasis.polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit hp)]

/-- **Polynomial exactness of cubic PHS second-derivative weights**: when
`phsSaddleMatrix d 3 deg x` is invertible,
`∑ i, w_i^{\partial_a \partial_b} p(x_i) = ∂_a(∂_b p)(x_c)` for every
`p ∈ RadialBasis.euclideanPolySubspace d deg`. -/
theorem sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace
    {d deg : ℕ} (a b : Fin d) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace d deg) :
    ∑ i, phsSecondPartialWeights d 3 deg a b x x_c i * p (x i) =
      TauCeti.PDE.partialDeriv a (TauCeti.PDE.partialDeriv b p) x_c := by
  rw [sum_phsSecondPartialWeights_mul_eq_partialDeriv_polyharmonicInterpolant a b hunit x_c p,
    funext (RadialBasis.polyharmonicInterpolant_eq_of_mem_euclideanPolySubspace hunit hp)]

/-- **Zero-sum property of cubic PHS first-derivative weights**: `∑ i, w_i^{\partial_a} = 0`. -/
theorem sum_phsPartialWeights_eq_zero {d deg : ℕ} (a : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phsPartialWeights d 3 deg a x x_c i = 0 := by
  have h := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace a hunit x_c
    (RadialBasis.const_mem_euclideanPolySubspace d deg 1)
  simpa using h

/-- **Zero-sum property of cubic PHS second-derivative weights**:
`∑ i, w_i^{\partial_a \partial_b} = 0`. -/
theorem sum_phsSecondPartialWeights_eq_zero {d deg : ℕ} (a b : Fin d) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phsSecondPartialWeights d 3 deg a b x x_c i = 0 := by
  have h := sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace a b hunit
    x_c (RadialBasis.const_mem_euclideanPolySubspace d deg 1)
  have hconst : TauCeti.PDE.partialDeriv b (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) = 0 :=
    funext fun z ↦ TauCeti.PDE.partialDeriv_const b 1 z
  rw [hconst] at h
  simpa using h

/-- **Linear-coordinate exactness of cubic PHS first-derivative weights**: for `1 ≤ deg`,
`∑ i, w_i^{\partial_a} (x_i)_k = δ_{a k}`. -/
theorem sum_phsPartialWeights_mul_coord {d deg : ℕ} (hdeg : 1 ≤ deg) (a k : Fin d) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phsPartialWeights d 3 deg a x x_c i * (x i k) = if a = k then 1 else 0 := by
  classical
  have hmem :
      (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) ∈ RadialBasis.euclideanPolySubspace d deg := by
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) =
        RadialBasis.euclideanMonomial d (Pi.single k 1) from
      funext fun z ↦ (RadialBasis.euclideanMonomial_single_one d k z).symm]
    refine RadialBasis.monotone_euclideanPolySubspace d hdeg ?_
    exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp [Pi.single_apply])
  have h := sum_phsPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace a hunit x_c hmem
  rw [h]
  change TauCeti.PDE.partialDeriv a (fun z : EuclideanSpace ℝ (Fin d) ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k) z) x_c = _
  rw [TauCeti.PDE.partialDeriv_clm]
  simp [eq_comm]

/-- **Linear-coordinate vanishing of cubic PHS second-derivative weights**: for `1 ≤ deg`,
`∑ i, w_i^{\partial_a \partial_b} (x_i)_k = 0`. -/
theorem sum_phsSecondPartialWeights_mul_coord {d deg : ℕ} (hdeg : 1 ≤ deg) (a b k : Fin d)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {x : ι → EuclideanSpace ℝ (Fin d)}
    (hunit : IsUnit (RadialBasis.phsSaddleMatrix d 3 deg x))
    (x_c : EuclideanSpace ℝ (Fin d)) :
    ∑ i, phsSecondPartialWeights d 3 deg a b x x_c i * (x i k) = 0 := by
  classical
  have hmem :
      (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) ∈ RadialBasis.euclideanPolySubspace d deg := by
    rw [show (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) =
        RadialBasis.euclideanMonomial d (Pi.single k 1) from
      funext fun z ↦ (RadialBasis.euclideanMonomial_single_one d k z).symm]
    refine RadialBasis.monotone_euclideanPolySubspace d hdeg ?_
    exact RadialBasis.euclideanMonomial_mem_euclideanPolySubspace (by simp [Pi.single_apply])
  have h := sum_phsSecondPartialWeights_mul_eq_partialDeriv_of_mem_euclideanPolySubspace a b hunit
    x_c hmem
  have hconst : TauCeti.PDE.partialDeriv b (fun z : EuclideanSpace ℝ (Fin d) ↦ z k) =
      fun _ ↦ (EuclideanSpace.single b (1 : ℝ)) k := by
    funext z
    change TauCeti.PDE.partialDeriv b (fun w : EuclideanSpace ℝ (Fin d) ↦
      (EuclideanSpace.proj (𝕜 := ℝ) k) w) z = _
    rw [TauCeti.PDE.partialDeriv_clm]
    rfl
  rw [h, hconst, TauCeti.PDE.partialDeriv_const]

end DerivativeWeights

end Papers.arxiv_2405_04970
