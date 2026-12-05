module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Pasupathi, "Box dimension of fractal
   functions on attractors", arXiv:2410.03144 (v1), https://arxiv.org/abs/2410.03144. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2410_03144.FractalInterpolation
public import Papers.arxiv_2410_03144.OscillationSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Minimum Contraction Ratio, Directional Scale Weights, and Height Bounds

This module formalizes the minimum contraction ratio $\Lambda_0$, signed and directional vertical
scale weights $s_{i, \alpha, r}$ and sums $\gamma_{\alpha, r}$, Lemma 4.1 (`\label{1701l1}`),
and Lemma 4.2 (`\label{1701l12}`) of R. Pasupathi, *"Box dimension of fractal functions on
attractors"* (`arXiv:2410.03144v1`), in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2410.03144».ifsMinRatio`, `Papers.«arxiv-2410.03144».ifsLambdaZero`,
  `Papers.«arxiv-2410.03144».IsConstMap`, `Papers.«arxiv-2410.03144».IsAffineOnK`,
  `Papers.«arxiv-2410.03144».IsConcaveOnK`, `Papers.«arxiv-2410.03144».IsConvexOnK`,
  `Papers.«arxiv-2410.03144».IsCoordAffineOnK`, `Papers.«arxiv-2410.03144».IsCoordConcaveOnK`,
  `Papers.«arxiv-2410.03144».IsCoordConvexOnK`, `Papers.«arxiv-2410.03144».scaleWeightAffine`,
  `Papers.«arxiv-2410.03144».scaleWeightConcave`, `Papers.«arxiv-2410.03144».scaleWeightConvex`,
  `Papers.«arxiv-2410.03144».scaleWeightSumAffine`,
  `Papers.«arxiv-2410.03144».scaleWeightSumConcave`,
  `Papers.«arxiv-2410.03144».scaleWeightSumConvex`: minimum contraction ratio $\Lambda_0$ and
  signed/directional scale weights $s_{i, \alpha, r}$ and sums $\gamma_{\alpha, r}$ for both
  global ($r = 0$) and coordinate-wise ($r \in \{1, \dots, m\}$) regimes.
- `Papers.«arxiv-2410.03144».collinearity_defect_wordMap_affine0`,
  `Papers.«arxiv-2410.03144».oscOnPiece_fif_ge_of_noncollinear_affine0`,
  `Papers.«arxiv-2410.03144».collinearity_defect_wordMap_concave0`,
  `Papers.«arxiv-2410.03144».oscOnPiece_fif_ge_of_noncollinear_concave0`,
  `Papers.«arxiv-2410.03144».collinearity_defect_wordMap_convex0`,
  `Papers.«arxiv-2410.03144».oscOnPiece_fif_ge_of_noncollinear_convex0`: collinearity defect
  recurrences and cell oscillation lower bounds for Euclidean similarity IFSs.
- `Papers.«arxiv-2410.03144».collinearity_defect_wordMap_affineCoord`,
  `Papers.«arxiv-2410.03144».oscOnPiece_fif_ge_of_noncollinear_affineCoord`,
  `Papers.«arxiv-2410.03144».collinearity_defect_wordMap_concaveCoord`,
  `Papers.«arxiv-2410.03144».oscOnPiece_fif_ge_of_noncollinear_concaveCoord`,
  `Papers.«arxiv-2410.03144».collinearity_defect_wordMap_convexCoord`,
  `Papers.«arxiv-2410.03144».oscOnPiece_fif_ge_of_noncollinear_convexCoord`: collinearity defect
  recurrences and cell oscillation lower bounds for coordinate-wise affine IFS maps.

## Source correspondence

- `arXiv:2410.03144v1`, Section 4, definitions of $\Lambda_0$, $s_{i, 1, r}$, $s_{i, 2, r}$,
  $s_{i, 3, r}$, $\gamma_{1, r}$, $\gamma_{2, r}$, $\gamma_{3, r}$ (`boxdimfifa.tex`,
  lines 385–413): `ifsMinRatio`, `ifsLambdaZero`, `scaleWeightAffine0`, `scaleWeightConcave0`,
  `scaleWeightConvex0`, `scaleWeightSumAffine0`, `scaleWeightSumConcave0`, `scaleWeightSumConvex0`,
  `scaleWeightAffineCoord`, `scaleWeightConcaveCoord`, `scaleWeightConvexCoord`,
  `scaleWeightSumAffineCoord`, `scaleWeightSumConcaveCoord`, `scaleWeightSumConvexCoord`,
  `scaleWeightAffine`, `scaleWeightConcave`, `scaleWeightConvex`, `scaleWeightSumAffine`,
  `scaleWeightSumConcave`, `scaleWeightSumConvex`.
- `arXiv:2410.03144v1`, Section 4, Lemma 4.1 (`\label{1701l1}`, `boxdimfifa.tex`, lines 414–448):
  `collinearity_defect_wordMap_affine0`, `oscOnPiece_fif_ge_of_noncollinear_affine0`,
  `collinearity_defect_wordMap_concave0`, `oscOnPiece_fif_ge_of_noncollinear_concave0`,
  `collinearity_defect_wordMap_convex0`, `oscOnPiece_fif_ge_of_noncollinear_convex0`.
- `arXiv:2410.03144v1`, Section 4, Lemma 4.2 (`\label{1701l12}`, `boxdimfifa.tex`, lines 449–459):
  `collinearity_defect_wordMap_affineCoord`, `oscOnPiece_fif_ge_of_noncollinear_affineCoord`,
  `collinearity_defect_wordMap_concaveCoord`, `oscOnPiece_fif_ge_of_noncollinear_concaveCoord`,
  `collinearity_defect_wordMap_convexCoord`, `oscOnPiece_fif_ge_of_noncollinear_convexCoord`,
  `oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_affineCoord`,
  `oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_concaveCoord`,
  `oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_convexCoord`.

-/

@[expose] public section

namespace Papers.arxiv_2410_03144

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 4.2: Minimum Ratio $\Lambda_0$ and Signed/Directional Scale Weights -/

section MinimumRatioAndScaleWeights

section MinimumRatio

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Minimum contraction ratio $\min_{i \in \iota} r_i$ over a finite nonempty index set $\iota$. -/
noncomputable def ifsMinRatio (r : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty r

lemma ifsMinRatio_def (r : ι → ℝ) : ifsMinRatio r = Finset.univ.inf' Finset.univ_nonempty r := rfl
lemma ifsMinRatio_le (r : ι → ℝ) (i : ι) : ifsMinRatio r ≤ r i :=
  Finset.inf'_le r (Finset.mem_univ i)
/-- Strict positivity $0 < \mathrm{ifsMinRatio}\,r$ when every branch ratio satisfies $0 < r_i$. -/
theorem ifsMinRatio_pos {r : ι → ℝ} (hr : ∀ i : ι, 0 < r i) : 0 < ifsMinRatio r :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr i

/-- Strict bound $\mathrm{ifsMinRatio}\,r < 1$ when every branch ratio satisfies $r_i < 1$. -/
theorem ifsMinRatio_lt_one {r : ι → ℝ} (hr1 : ∀ i : ι, r i < 1) : ifsMinRatio r < 1 :=
  let ⟨i₀⟩ := ‹Nonempty ι›; lt_of_le_of_lt (ifsMinRatio_le r i₀) (hr1 i₀)

/-- Comparison $\mathrm{ifsMinRatio}\,r \le \mathrm{ifsMaxRatio}\,r$ over finite nonempty
$\iota$. -/
theorem ifsMinRatio_le_ifsMaxRatio (r : ι → ℝ) : ifsMinRatio r ≤ ifsMaxRatio r :=
  let ⟨i₀⟩ := ‹Nonempty ι›; (ifsMinRatio_le r i₀).trans (le_ifsMaxRatio r i₀)

/-- Reciprocal minimum contraction ratio $\Lambda_0 = (\min_{i \in \iota} r_i)^{-1}$. -/
noncomputable def ifsLambdaZero (r : ι → ℝ) : ℝ := (ifsMinRatio r)⁻¹

lemma ifsLambdaZero_def (r : ι → ℝ) : ifsLambdaZero r = (ifsMinRatio r)⁻¹ := rfl
@[simp] lemma inv_ifsLambdaZero (r : ι → ℝ) : (ifsLambdaZero r)⁻¹ = ifsMinRatio r :=
  inv_inv (ifsMinRatio r)

/-- Lower bound $\Lambda_0^{-1} \le r_i$ for every branch $i \in \iota$. -/
theorem inv_ifsLambdaZero_le (r : ι → ℝ) (i : ι) : (ifsLambdaZero r)⁻¹ ≤ r i := by
  rw [inv_ifsLambdaZero]; exact ifsMinRatio_le r i

/-- Strict positivity $0 < \Lambda_0$ when every branch ratio satisfies $0 < r_i$. -/
theorem ifsLambdaZero_pos {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) : 0 < ifsLambdaZero r :=
  inv_pos.mpr (ifsMinRatio_pos hr0)

/-- Strict inequality $1 < \Lambda_0$ when $0 < r_i < 1$ for all $i \in \iota$. -/
theorem one_lt_ifsLambdaZero {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) (hr1 : ∀ i : ι, r i < 1) :
    1 < ifsLambdaZero r :=
  one_lt_inv_iff₀.mpr ⟨ifsMinRatio_pos hr0, ifsMinRatio_lt_one hr1⟩

/-- Comparison $\Lambda \le \Lambda_0$ between reciprocal maximum and minimum ratios. -/
theorem ifsLambda_le_ifsLambdaZero {r : ι → ℝ} (hr0 : ∀ i : ι, 0 < r i) :
    ifsLambda r ≤ ifsLambdaZero r :=
  inv_anti₀ (ifsMinRatio_pos hr0) (ifsMinRatio_le_ifsMaxRatio r)

end MinimumRatio

section FunctionShapePredicates

/-- Predicate stating that $f : \alpha \to \beta$ is constant on its domain. -/
def IsConstMap {α β : Type*} (f : α → β) : Prop := ∃ c : β, ∀ x : α, f x = c

lemma isConstMap_def {α β : Type*} (f : α → β) : IsConstMap f = (∃ c : β, ∀ x : α, f x = c) := rfl
@[simp, grind =] lemma isConstMap_iff {α β : Type*} {f : α → β} :
    IsConstMap f ↔ ∃ c : β, ∀ x : α, f x = c := Iff.rfl
lemma IsConstMap.of_const {α β : Type*} (c : β) : IsConstMap (fun _ : α ↦ c) := ⟨c, fun _ ↦ rfl⟩

/-- Canonical constant value of $f : \alpha \to \mathbb{R}$ when constant on a nonempty domain,
and `0` otherwise. -/
noncomputable def constMapVal {α : Type*} (f : α → ℝ) : ℝ := by
  classical
  exact if h : Nonempty α ∧ ∃ c : ℝ, ∀ x : α, f x = c then Classical.choose h.2 else 0

lemma constMapVal_eq_of_forall {α : Type*} (hα : Nonempty α) {f : α → ℝ} {c : ℝ}
    (hf : ∀ x : α, f x = c) : constMapVal f = c := by
  classical
  have hex : ∃ c : ℝ, ∀ x : α, f x = c := ⟨c, hf⟩
  simp only [constMapVal, hα, hex, and_self, ↓reduceDIte]
  let ⟨x₀⟩ := hα; exact (Classical.choose_spec hex x₀).symm.trans (hf x₀)

lemma constMapVal_nonneg_of_forall {α : Type*} {f : α → ℝ} (hf_nonneg : ∀ x : α, 0 ≤ f x) :
    0 ≤ constMapVal f := by
  classical
  unfold constMapVal; split_ifs with h
  · let ⟨x₀⟩ := h.1; exact Classical.choose_spec h.2 x₀ ▸ hf_nonneg x₀
  · exact le_rfl

/-- Affine property of $g : K \to \mathbb{R}$ along convex segments inside $K$. -/
def IsAffineOnK {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (g : K → ℝ) : Prop :=
  ∀ (x y : K) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
    g ⟨(1 - t) • x.1 + t • y.1, hz⟩ = (1 - t) * g x + t * g y

@[simp, grind =] lemma isAffineOnK_iff {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {g : K → ℝ} :
    IsAffineOnK K g ↔
      ∀ (x y : K) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
        g ⟨(1 - t) • x.1 + t • y.1, hz⟩ = (1 - t) * g x + t * g y := Iff.rfl

/-- Restriction of any real-valued affine map on $\mathbb{R}^m$ to $K$ satisfies
`IsAffineOnK K`. -/
theorem isAffineOnK_domRestrict {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (A : EuclideanSpace ℝ (Fin m) →ᵃ[ℝ] ℝ) : IsAffineOnK K (K.domRestrict A) :=
  fun x y t _ _ _ ↦ by
    simpa [AffineMap.lineMap_apply_module] using AffineMap.apply_lineMap A x.1 y.1 t

/-- Concavity of $g : K \to \mathbb{R}$ along convex segments inside $K$. -/
def IsConcaveOnK {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (g : K → ℝ) : Prop :=
  ∀ (x y : K) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
    (1 - t) * g x + t * g y ≤ g ⟨(1 - t) • x.1 + t • y.1, hz⟩

@[simp, grind =] lemma isConcaveOnK_iff {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {g : K → ℝ} :
    IsConcaveOnK K g ↔
      ∀ (x y : K) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
        (1 - t) * g x + t * g y ≤ g ⟨(1 - t) • x.1 + t • y.1, hz⟩ := Iff.rfl

lemma IsAffineOnK.isConcaveOnK {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {g : K → ℝ}
    (hg : IsAffineOnK K g) : IsConcaveOnK K g := fun x y t ht0 ht1 hz ↦ (hg x y t ht0 ht1 hz).ge

/-- Convexity of $g : K \to \mathbb{R}$ along convex segments inside $K$. -/
def IsConvexOnK {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (g : K → ℝ) : Prop :=
  ∀ (x y : K) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
    g ⟨(1 - t) • x.1 + t • y.1, hz⟩ ≤ (1 - t) * g x + t * g y

@[simp, grind =] lemma isConvexOnK_iff {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {g : K → ℝ} :
    IsConvexOnK K g ↔
      ∀ (x y : K) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
        g ⟨(1 - t) • x.1 + t • y.1, hz⟩ ≤ (1 - t) * g x + t * g y := Iff.rfl

lemma IsAffineOnK.isConvexOnK {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {g : K → ℝ}
    (hg : IsAffineOnK K g) : IsConvexOnK K g := fun x y t ht0 ht1 hz ↦ (hg x y t ht0 ht1 hz).le

/-- Coordinate-wise affine property of $g : K \to \mathbb{R}$ along coordinate $u$
(with all other coordinates $v \ne u$ held fixed). -/
def IsCoordAffineOnK {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (u : Fin m)
    (g : K → ℝ) : Prop :=
  ∀ (x y : K) (t : ℝ), (∀ v : Fin m, v ≠ u → x.1 v = y.1 v) →
    0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
    g ⟨(1 - t) • x.1 + t • y.1, hz⟩ = (1 - t) * g x + t * g y

@[simp, grind =]
lemma isCoordAffineOnK_iff {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {u : Fin m} {g : K → ℝ} :
    IsCoordAffineOnK K u g ↔
      ∀ (x y : K) (t : ℝ), (∀ v : Fin m, v ≠ u → x.1 v = y.1 v) →
        0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
        g ⟨(1 - t) • x.1 + t • y.1, hz⟩ = (1 - t) * g x + t * g y := Iff.rfl

lemma IsAffineOnK.isCoordAffineOnK {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {g : K → ℝ}
    (hg : IsAffineOnK K g) (u : Fin m) : IsCoordAffineOnK K u g :=
  fun x y t _ ht0 ht1 hz ↦ hg x y t ht0 ht1 hz

/-- Every multilinear polynomial `multilinearFun e` is affine with respect to every coordinate
$u \in \mathrm{Fin}\,m$ on any domain $K \subseteq \mathbb{R}^m$. -/
theorem isCoordAffineOnK_multilinearFun {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m)))
    (e : Finset (Fin m) → ℝ) (u : Fin m) :
    IsCoordAffineOnK K u (K.domRestrict (multilinearFun e)) := by
  intro x y t hxy _ _ _
  have hy_upd : y.1 = updateCoord x.1 u (y.1 u) := by
    ext v; by_cases hvu : v = u
    · subst hvu; simp
    · simp [hvu, hxy v hvu]
  have hz_upd : (1 - t) • x.1 + t • y.1 =
      updateCoord x.1 u ((1 - t) * x.1 u + t * y.1 u) := by
    ext v; by_cases hvu : v = u
    · subst hvu; simp
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, updateCoord_of_ne x.1 hvu,
        hxy v hvu]; ring
  simp only [Set.domRestrict_apply]
  rw [hz_upd, multilinearFun_comb_updateCoord, updateCoord_self, ← hy_upd]

/-- Coordinate-wise concavity of $g : K \to \mathbb{R}$ along coordinate $u \in \mathrm{Fin}\,m$. -/
def IsCoordConcaveOnK {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (u : Fin m)
    (g : K → ℝ) : Prop :=
  ∀ (x y : K) (t : ℝ), (∀ v : Fin m, v ≠ u → x.1 v = y.1 v) →
    0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
    (1 - t) * g x + t * g y ≤ g ⟨(1 - t) • x.1 + t • y.1, hz⟩

@[simp, grind =]
lemma isCoordConcaveOnK_iff {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {u : Fin m} {g : K → ℝ} :
    IsCoordConcaveOnK K u g ↔
      ∀ (x y : K) (t : ℝ), (∀ v : Fin m, v ≠ u → x.1 v = y.1 v) →
        0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
        (1 - t) * g x + t * g y ≤ g ⟨(1 - t) • x.1 + t • y.1, hz⟩ := Iff.rfl

lemma IsConcaveOnK.isCoordConcaveOnK {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {g : K → ℝ}
    (hg : IsConcaveOnK K g) (u : Fin m) : IsCoordConcaveOnK K u g :=
  fun x y t _ ht0 ht1 hz ↦ hg x y t ht0 ht1 hz
lemma IsCoordAffineOnK.isCoordConcaveOnK {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {u : Fin m}
    {g : K → ℝ} (hg : IsCoordAffineOnK K u g) : IsCoordConcaveOnK K u g :=
  fun x y t hxy ht0 ht1 hz ↦ (hg x y t hxy ht0 ht1 hz).ge

/-- Coordinate-wise convexity of $g : K \to \mathbb{R}$ along coordinate $u \in \mathrm{Fin}\,m$. -/
def IsCoordConvexOnK {m : ℕ} (K : Set (EuclideanSpace ℝ (Fin m))) (u : Fin m)
    (g : K → ℝ) : Prop :=
  ∀ (x y : K) (t : ℝ), (∀ v : Fin m, v ≠ u → x.1 v = y.1 v) →
    0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
    g ⟨(1 - t) • x.1 + t • y.1, hz⟩ ≤ (1 - t) * g x + t * g y

@[simp, grind =]
lemma isCoordConvexOnK_iff {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {u : Fin m} {g : K → ℝ} :
    IsCoordConvexOnK K u g ↔
      ∀ (x y : K) (t : ℝ), (∀ v : Fin m, v ≠ u → x.1 v = y.1 v) →
        0 ≤ t → t ≤ 1 → ∀ (hz : (1 - t) • x.1 + t • y.1 ∈ K),
        g ⟨(1 - t) • x.1 + t • y.1, hz⟩ ≤ (1 - t) * g x + t * g y := Iff.rfl

lemma IsConvexOnK.isCoordConvexOnK {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {g : K → ℝ}
    (hg : IsConvexOnK K g) (u : Fin m) : IsCoordConvexOnK K u g :=
  fun x y t _ ht0 ht1 hz ↦ hg x y t ht0 ht1 hz
lemma IsCoordAffineOnK.isCoordConvexOnK {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))} {u : Fin m}
    {g : K → ℝ} (hg : IsCoordAffineOnK K u g) : IsCoordConvexOnK K u g :=
  fun x y t hxy ht0 ht1 hz ↦ (hg x y t hxy ht0 ht1 hz).le

end FunctionShapePredicates

section ScaleWeights

variable {m : ℕ} {ι : Type*} {K : Set (EuclideanSpace ℝ (Fin m))}

/-- Global ($r = 0$) affine scale weight $s_{i, 1, 0}$. -/
noncomputable def scaleWeightAffine0 (s q : ι → C(K, ℝ)) (i : ι) : ℝ := by
  classical
  exact if IsConstMap (s i) ∧ IsAffineOnK K (q i) then |constMapVal (s i)| else 0

lemma scaleWeightAffine0_eq_zero_of_not (s q : ι → C(K, ℝ)) (i : ι)
    (h : ¬ (IsConstMap (s i) ∧ IsAffineOnK K (q i))) :
    scaleWeightAffine0 s q i = 0 := by
  classical
  unfold scaleWeightAffine0
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

lemma scaleWeightAffine0_nonneg (s q : ι → C(K, ℝ)) (i : ι) : 0 ≤ scaleWeightAffine0 s q i := by
  unfold scaleWeightAffine0; split_ifs <;> positivity

lemma scaleWeightAffine0_eq_abs_of_const {s q : ι → C(K, ℝ)} {i : ι} {c : ℝ} [hK : Nonempty K]
    (hs : ∀ x : K, s i x = c) (hq : IsAffineOnK K (q i)) : scaleWeightAffine0 s q i = |c| := by
  classical
  have hc : IsConstMap (s i) ∧ IsAffineOnK K (q i) := ⟨⟨c, hs⟩, hq⟩
  unfold scaleWeightAffine0
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), constMapVal_eq_of_forall hK hs]

lemma scaleWeightAffine0_le_norm [CompactSpace K] (s q : ι → C(K, ℝ)) (i : ι) :
    scaleWeightAffine0 s q i ≤ ‖s i‖ := by
  classical
  unfold scaleWeightAffine0; split_ifs with h
  · by_cases hK : Nonempty K
    · rcases h.1 with ⟨c, hc⟩; rw [constMapVal_eq_of_forall hK hc]
      let ⟨x₀⟩ := hK; simpa only [hc x₀, Real.norm_eq_abs] using (s i).norm_coe_le_norm x₀
    · have h0 : constMapVal (s i) = 0 := by
        simp only [constMapVal, hK, false_and, ↓reduceDIte]
      rw [h0, abs_zero]; exact norm_nonneg _
  · exact norm_nonneg _

/-- Global ($r = 0$) concave scale weight $s_{i, 2, 0}$. -/
noncomputable def scaleWeightConcave0 (s q : ι → C(K, ℝ)) (i : ι) : ℝ := by
  classical
  exact if (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConcaveOnK K (q i) then
    constMapVal (s i) else 0

lemma scaleWeightConcave0_eq_zero_of_not (s q : ι → C(K, ℝ)) (i : ι)
    (h : ¬ ((IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConcaveOnK K (q i))) :
    scaleWeightConcave0 s q i = 0 := by
  classical
  unfold scaleWeightConcave0
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

lemma scaleWeightConcave0_nonneg (s q : ι → C(K, ℝ)) (i : ι) : 0 ≤ scaleWeightConcave0 s q i := by
  unfold scaleWeightConcave0; split_ifs with h
  · exact constMapVal_nonneg_of_forall h.1.2
  · exact le_rfl

lemma scaleWeightConcave0_eq_of_const {s q : ι → C(K, ℝ)} {i : ι} {c : ℝ} [hK : Nonempty K]
    (hc0 : 0 ≤ c) (hs : ∀ x : K, s i x = c) (hq : IsConcaveOnK K (q i)) :
    scaleWeightConcave0 s q i = c := by
  classical
  have hc : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConcaveOnK K (q i) :=
    ⟨⟨⟨c, hs⟩, fun x ↦ hs x ▸ hc0⟩, hq⟩
  unfold scaleWeightConcave0
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), constMapVal_eq_of_forall hK hs]

/-- Global ($r = 0$) convex scale weight $s_{i, 3, 0}$. -/
noncomputable def scaleWeightConvex0 (s q : ι → C(K, ℝ)) (i : ι) : ℝ := by
  classical
  exact if (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConvexOnK K (q i) then
    constMapVal (s i) else 0

lemma scaleWeightConvex0_eq_zero_of_not (s q : ι → C(K, ℝ)) (i : ι)
    (h : ¬ ((IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConvexOnK K (q i))) :
    scaleWeightConvex0 s q i = 0 := by
  classical
  unfold scaleWeightConvex0
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

lemma scaleWeightConvex0_nonneg (s q : ι → C(K, ℝ)) (i : ι) : 0 ≤ scaleWeightConvex0 s q i := by
  unfold scaleWeightConvex0; split_ifs with h
  · exact constMapVal_nonneg_of_forall h.1.2
  · exact le_rfl

lemma scaleWeightConvex0_eq_of_const {s q : ι → C(K, ℝ)} {i : ι} {c : ℝ} [hK : Nonempty K]
    (hc0 : 0 ≤ c) (hs : ∀ x : K, s i x = c) (hq : IsConvexOnK K (q i)) :
    scaleWeightConvex0 s q i = c := by
  classical
  have hc : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConvexOnK K (q i) :=
    ⟨⟨⟨c, hs⟩, fun x ↦ hs x ▸ hc0⟩, hq⟩
  unfold scaleWeightConvex0
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), constMapVal_eq_of_forall hK hs]

/-- Global ($r = 0$) affine scale weight sum $\gamma_{1, 0} = \sum_i s_{i, 1, 0}$. -/
noncomputable def scaleWeightSumAffine0 [Fintype ι] (s q : ι → C(K, ℝ)) : ℝ :=
  ∑ i : ι, scaleWeightAffine0 s q i

lemma scaleWeightSumAffine0_def [Fintype ι] (s q : ι → C(K, ℝ)) :
    scaleWeightSumAffine0 s q = ∑ i : ι, scaleWeightAffine0 s q i := rfl

/-- Global ($r = 0$) concave scale weight sum $\gamma_{2, 0} = \sum_i s_{i, 2, 0}$. -/
noncomputable def scaleWeightSumConcave0 [Fintype ι] (s q : ι → C(K, ℝ)) : ℝ :=
  ∑ i : ι, scaleWeightConcave0 s q i

lemma scaleWeightSumConcave0_def [Fintype ι] (s q : ι → C(K, ℝ)) :
    scaleWeightSumConcave0 s q = ∑ i : ι, scaleWeightConcave0 s q i := rfl

/-- Global ($r = 0$) convex scale weight sum $\gamma_{3, 0} = \sum_i s_{i, 3, 0}$. -/
noncomputable def scaleWeightSumConvex0 [Fintype ι] (s q : ι → C(K, ℝ)) : ℝ :=
  ∑ i : ι, scaleWeightConvex0 s q i

lemma scaleWeightSumConvex0_def [Fintype ι] (s q : ι → C(K, ℝ)) :
    scaleWeightSumConvex0 s q = ∑ i : ι, scaleWeightConvex0 s q i := rfl

/-- Coordinate-wise ($r = u + 1$) affine scale weight $s_{i, 1, u}$. -/
noncomputable def scaleWeightAffineCoord (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) : ℝ := by
  classical
  exact if IsConstMap (s i) ∧ IsCoordAffineOnK K u (q i) then |constMapVal (s i)| else 0

lemma scaleWeightAffineCoord_eq_zero_of_not (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι)
    (h : ¬ (IsConstMap (s i) ∧ IsCoordAffineOnK K u (q i))) :
    scaleWeightAffineCoord s q u i = 0 := by
  classical
  unfold scaleWeightAffineCoord
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

lemma scaleWeightAffineCoord_nonneg (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) :
    0 ≤ scaleWeightAffineCoord s q u i := by
  unfold scaleWeightAffineCoord; split_ifs <;> positivity

lemma scaleWeightAffineCoord_eq_abs_of_const {s q : ι → C(K, ℝ)} {u : Fin m} {i : ι} {c : ℝ}
    [hK : Nonempty K] (hs : ∀ x : K, s i x = c) (hq : IsCoordAffineOnK K u (q i)) :
    scaleWeightAffineCoord s q u i = |c| := by
  classical
  have hc : IsConstMap (s i) ∧ IsCoordAffineOnK K u (q i) := ⟨⟨c, hs⟩, hq⟩
  unfold scaleWeightAffineCoord
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), constMapVal_eq_of_forall hK hs]

/-- Coordinate-wise ($r = u + 1$) concave scale weight $s_{i, 2, u}$. -/
noncomputable def scaleWeightConcaveCoord (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) : ℝ := by
  classical
  exact if (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsCoordConcaveOnK K u (q i) then
    constMapVal (s i) else 0

lemma scaleWeightConcaveCoord_eq_zero_of_not (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι)
    (h : ¬ ((IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsCoordConcaveOnK K u (q i))) :
    scaleWeightConcaveCoord s q u i = 0 := by
  classical
  unfold scaleWeightConcaveCoord
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

lemma scaleWeightConcaveCoord_nonneg (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) :
    0 ≤ scaleWeightConcaveCoord s q u i := by
  unfold scaleWeightConcaveCoord; split_ifs with h
  · exact constMapVal_nonneg_of_forall h.1.2
  · exact le_rfl

lemma scaleWeightConcaveCoord_eq_of_const {s q : ι → C(K, ℝ)} {u : Fin m} {i : ι} {c : ℝ}
    [hK : Nonempty K] (hc0 : 0 ≤ c) (hs : ∀ x : K, s i x = c) (hq : IsCoordConcaveOnK K u (q i)) :
    scaleWeightConcaveCoord s q u i = c := by
  classical
  have hc : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsCoordConcaveOnK K u (q i) :=
    ⟨⟨⟨c, hs⟩, fun x ↦ hs x ▸ hc0⟩, hq⟩
  unfold scaleWeightConcaveCoord
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), constMapVal_eq_of_forall hK hs]

/-- Coordinate-wise ($r = u + 1$) convex scale weight $s_{i, 3, u}$. -/
noncomputable def scaleWeightConvexCoord (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) : ℝ := by
  classical
  exact if (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsCoordConvexOnK K u (q i) then
    constMapVal (s i) else 0

lemma scaleWeightConvexCoord_eq_zero_of_not (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι)
    (h : ¬ ((IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsCoordConvexOnK K u (q i))) :
    scaleWeightConvexCoord s q u i = 0 := by
  classical
  unfold scaleWeightConvexCoord
  exact ite_eq_right_iff.mpr fun hc ↦ absurd hc h

lemma scaleWeightConvexCoord_nonneg (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) :
    0 ≤ scaleWeightConvexCoord s q u i := by
  unfold scaleWeightConvexCoord; split_ifs with h
  · exact constMapVal_nonneg_of_forall h.1.2
  · exact le_rfl

lemma scaleWeightConvexCoord_eq_of_const {s q : ι → C(K, ℝ)} {u : Fin m} {i : ι} {c : ℝ}
    [hK : Nonempty K] (hc0 : 0 ≤ c) (hs : ∀ x : K, s i x = c) (hq : IsCoordConvexOnK K u (q i)) :
    scaleWeightConvexCoord s q u i = c := by
  classical
  have hc : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsCoordConvexOnK K u (q i) :=
    ⟨⟨⟨c, hs⟩, fun x ↦ hs x ▸ hc0⟩, hq⟩
  unfold scaleWeightConvexCoord
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), constMapVal_eq_of_forall hK hs]

/-- Coordinate-wise ($r = u + 1$) affine scale weight sum
$\gamma_{1, u} = \sum_i s_{i, 1, u}$. -/
noncomputable def scaleWeightSumAffineCoord [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) : ℝ :=
  ∑ i : ι, scaleWeightAffineCoord s q u i

lemma scaleWeightSumAffineCoord_def [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) :
    scaleWeightSumAffineCoord s q u = ∑ i : ι, scaleWeightAffineCoord s q u i := rfl

/-- Coordinate-wise ($r = u + 1$) concave scale weight sum
$\gamma_{2, u} = \sum_i s_{i, 2, u}$. -/
noncomputable def scaleWeightSumConcaveCoord [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) : ℝ :=
  ∑ i : ι, scaleWeightConcaveCoord s q u i

lemma scaleWeightSumConcaveCoord_def [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) :
    scaleWeightSumConcaveCoord s q u = ∑ i : ι, scaleWeightConcaveCoord s q u i := rfl

/-- Coordinate-wise ($r = u + 1$) convex scale weight sum
$\gamma_{3, u} = \sum_i s_{i, 3, u}$. -/
noncomputable def scaleWeightSumConvexCoord [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) : ℝ :=
  ∑ i : ι, scaleWeightConvexCoord s q u i

lemma scaleWeightSumConvexCoord_def [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) :
    scaleWeightSumConvexCoord s q u = ∑ i : ι, scaleWeightConvexCoord s q u i := rfl

/-- Unified affine scale weight $s_{i, 1, r}$ indexed by $r \in \mathrm{Fin}(m + 1)$ ($r = 0$
global, $r = u.\mathrm{succ}$ coordinate $u$). -/
noncomputable def scaleWeightAffine (s q : ι → C(K, ℝ)) (r : Fin (m + 1)) (i : ι) : ℝ :=
  Fin.cases (scaleWeightAffine0 s q i) (fun u ↦ scaleWeightAffineCoord s q u i) r

/-- Unified concave scale weight $s_{i, 2, r}$ indexed by $r \in \mathrm{Fin}(m + 1)$ ($r = 0$
global, $r = u.\mathrm{succ}$ coordinate $u$). -/
noncomputable def scaleWeightConcave (s q : ι → C(K, ℝ)) (r : Fin (m + 1)) (i : ι) : ℝ :=
  Fin.cases (scaleWeightConcave0 s q i) (fun u ↦ scaleWeightConcaveCoord s q u i) r

/-- Unified convex scale weight $s_{i, 3, r}$ indexed by $r \in \mathrm{Fin}(m + 1)$ ($r = 0$
global, $r = u.\mathrm{succ}$ coordinate $u$). -/
noncomputable def scaleWeightConvex (s q : ι → C(K, ℝ)) (r : Fin (m + 1)) (i : ι) : ℝ :=
  Fin.cases (scaleWeightConvex0 s q i) (fun u ↦ scaleWeightConvexCoord s q u i) r

/-- Unified affine scale weight sum $\gamma_{1, r}$ indexed by $r \in \mathrm{Fin}(m + 1)$. -/
noncomputable def scaleWeightSumAffine [Fintype ι] (s q : ι → C(K, ℝ)) (r : Fin (m + 1)) : ℝ :=
  ∑ i : ι, scaleWeightAffine s q r i

/-- Unified concave scale weight sum $\gamma_{2, r}$ indexed by $r \in \mathrm{Fin}(m + 1)$. -/
noncomputable def scaleWeightSumConcave [Fintype ι] (s q : ι → C(K, ℝ)) (r : Fin (m + 1)) : ℝ :=
  ∑ i : ι, scaleWeightConcave s q r i

/-- Unified convex scale weight sum $\gamma_{3, r}$ indexed by $r \in \mathrm{Fin}(m + 1)$. -/
noncomputable def scaleWeightSumConvex [Fintype ι] (s q : ι → C(K, ℝ)) (r : Fin (m + 1)) : ℝ :=
  ∑ i : ι, scaleWeightConvex s q r i

@[simp] lemma scaleWeightAffine_zero (s q : ι → C(K, ℝ)) (i : ι) :
    scaleWeightAffine s q 0 i = scaleWeightAffine0 s q i := rfl
@[simp] lemma scaleWeightAffine_succ (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) :
    scaleWeightAffine s q u.succ i = scaleWeightAffineCoord s q u i := rfl
@[simp] lemma scaleWeightConcave_zero (s q : ι → C(K, ℝ)) (i : ι) :
    scaleWeightConcave s q 0 i = scaleWeightConcave0 s q i := rfl
@[simp] lemma scaleWeightConcave_succ (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) :
    scaleWeightConcave s q u.succ i = scaleWeightConcaveCoord s q u i := rfl
@[simp] lemma scaleWeightConvex_zero (s q : ι → C(K, ℝ)) (i : ι) :
    scaleWeightConvex s q 0 i = scaleWeightConvex0 s q i := rfl
@[simp] lemma scaleWeightConvex_succ (s q : ι → C(K, ℝ)) (u : Fin m) (i : ι) :
    scaleWeightConvex s q u.succ i = scaleWeightConvexCoord s q u i := rfl
@[simp] lemma scaleWeightSumAffine_zero [Fintype ι] (s q : ι → C(K, ℝ)) :
    scaleWeightSumAffine s q 0 = scaleWeightSumAffine0 s q := rfl
@[simp] lemma scaleWeightSumAffine_succ [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) :
    scaleWeightSumAffine s q u.succ = scaleWeightSumAffineCoord s q u := rfl
@[simp] lemma scaleWeightSumConcave_zero [Fintype ι] (s q : ι → C(K, ℝ)) :
    scaleWeightSumConcave s q 0 = scaleWeightSumConcave0 s q := rfl
@[simp] lemma scaleWeightSumConcave_succ [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) :
    scaleWeightSumConcave s q u.succ = scaleWeightSumConcaveCoord s q u := rfl
@[simp] lemma scaleWeightSumConvex_zero [Fintype ι] (s q : ι → C(K, ℝ)) :
    scaleWeightSumConvex s q 0 = scaleWeightSumConvex0 s q := rfl
@[simp] lemma scaleWeightSumConvex_succ [Fintype ι] (s q : ι → C(K, ℝ)) (u : Fin m) :
    scaleWeightSumConvex s q u.succ = scaleWeightSumConvexCoord s q u := rfl

end ScaleWeights

end MinimumRatioAndScaleWeights

/-! ### Sections 4.3–4.4: Collinearity Defect and Vertical Height Bounds (Lemmas 4.1 & 4.2) -/

section CollinearityHeightBounds

private lemma wordMapSub_nil_eq {m : ℕ} {ι : Type*} {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlK : ∀ i : ι, MapsTo (l i) K K) (y : K) : wordMapSub hlK [] y = y :=
  Subtype.ext (by simp [coe_wordMapSub])

private lemma wordMapSub_cons_eq {m : ℕ} {ι : Type*} {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlK : ∀ i : ι, MapsTo (l i) K K) (i : ι) (w : Dynamics.Word ι) (y : K) :
    wordMapSub hlK (i :: w) y = ⟨l i (wordMapSub hlK w y).1, hlK i (wordMapSub hlK w y).2⟩ :=
  Subtype.ext (by simp [coe_wordMapSub, Dynamics.wordMap_cons])

private lemma abs_defect_le_oscOnPiece_of_convex_combo {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlc : ∀ i : ι, Continuous (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    (w : Dynamics.Word ι) {f : C(K, ℝ)} {y₁ y₂ y₃ : K} {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |f (wordMapSub hlK w y₃) - ((1 - μ) * f (wordMapSub hlK w y₁) +
      μ * f (wordMapSub hlK w y₂))| ≤ oscOnPiece K l w f := by
  let z₁ := wordMapSub hlK w y₁; let z₂ := wordMapSub hlK w y₂; let z₃ := wordMapSub hlK w y₃
  have hz₁ := wordMapSub_mem_ifsCellSub hlK w y₁; have hz₂ := wordMapSub_mem_ifsCellSub hlK w y₂
  have hz₃ := wordMapSub_mem_ifsCellSub hlK w y₃
  have hid : f z₃ - ((1 - μ) * f z₁ + μ * f z₂) =
      (1 - μ) * (f z₃ - f z₁) + μ * (f z₃ - f z₂) := by ring
  calc |f z₃ - ((1 - μ) * f z₁ + μ * f z₂)|
      = |(1 - μ) * (f z₃ - f z₁) + μ * (f z₃ - f z₂)| := by rw [hid]
    _ ≤ |(1 - μ) * (f z₃ - f z₁)| + |μ * (f z₃ - f z₂)| :=
        abs_add_le ((1 - μ) * (f z₃ - f z₁)) (μ * (f z₃ - f z₂))
    _ = (1 - μ) * |f z₃ - f z₁| + μ * |f z₃ - f z₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hμ1), abs_of_nonneg hμ0]
    _ ≤ (1 - μ) * oscOnPiece K l w f + μ * oscOnPiece K l w f := add_le_add
        (mul_le_mul_of_nonneg_left (abs_sub_le_oscOnPiece hK hlc hlK f.continuous hz₃ hz₁)
          (sub_nonneg.mpr hμ1))
        (mul_le_mul_of_nonneg_left (abs_sub_le_oscOnPiece hK hlc hlK f.continuous hz₃ hz₂) hμ0)
    _ = oscOnPiece K l w f := by ring

private lemma collinearity_defect_wordMap_affine_aux {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    {wt : ι → ℝ} (hwt : ∀ (i : ι) (w : Dynamics.Word ι),
      wt i = 0 ∨ ∃ c : ℝ, wt i = |c| ∧ (∀ x : K, s i x = c) ∧
        q i (wordMapSub hlK w y₃) =
          (1 - μ) * q i (wordMapSub hlK w y₁) + μ * q i (wordMapSub hlK w y₂))
    (w : Dynamics.Word ι) :
    Dynamics.wordProd wt w * |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  induction w with
  | nil => rw [Dynamics.wordProd_nil, one_mul, wordMapSub_nil_eq, wordMapSub_nil_eq,
      wordMapSub_nil_eq, hp₁, hp₂, hp₃]
  | cons i w ih =>
    let z₁ := wordMapSub hlK w y₁; let z₂ := wordMapSub hlK w y₂; let z₃ := wordMapSub hlK w y₃
    rw [Dynamics.wordProd_cons, mul_assoc]
    rcases hwt i w with h0 | ⟨c, hwc, hsc, hqc⟩
    · rw [h0, zero_mul]; exact abs_nonneg _
    · have hdef : fStar (wordMapSub hlK (i :: w) y₃) -
          ((1 - μ) * fStar (wordMapSub hlK (i :: w) y₁) +
            μ * fStar (wordMapSub hlK (i :: w) y₂)) =
          c * (fStar z₃ - ((1 - μ) * fStar z₁ + μ * fStar z₂)) := by
        rw [wordMapSub_cons_eq, wordMapSub_cons_eq, wordMapSub_cons_eq, hf i z₁, hf i z₂, hf i z₃]
        rw [hsc z₁, hsc z₂, hsc z₃, hqc]; ring
      rw [hwc, hdef, abs_mul]; exact mul_le_mul_of_nonneg_left ih (abs_nonneg c)

private lemma collinearity_defect_wordMap_concave_aux {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    {wt : ι → ℝ} (hwt : ∀ (i : ι) (w : Dynamics.Word ι),
      wt i = 0 ∨ ∃ c : ℝ, 0 ≤ c ∧ wt i = c ∧ (∀ x : K, s i x = c) ∧
        (1 - μ) * q i (wordMapSub hlK w y₁) + μ * q i (wordMapSub hlK w y₂) ≤
          q i (wordMapSub hlK w y₃))
    (w : Dynamics.Word ι) :
    Dynamics.wordProd wt w * (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)) ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  by_cases hall : ∀ i ∈ w, wt i ≠ 0
  · suffices hsigned : Dynamics.wordProd wt w * (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)) ≤
        fStar (wordMapSub hlK w y₃) -
          ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂)) from
      hsigned.trans (le_abs_self _)
    induction w with
    | nil => rw [Dynamics.wordProd_nil, one_mul, wordMapSub_nil_eq, wordMapSub_nil_eq,
        wordMapSub_nil_eq, hp₁, hp₂, hp₃]
    | cons i w ih =>
      rcases (hwt i w).resolve_left (hall i (List.mem_cons_self ..)) with ⟨c, hc0, hwc, hsc, hqc⟩
      let z₁ := wordMapSub hlK w y₁; let z₂ := wordMapSub hlK w y₂; let z₃ := wordMapSub hlK w y₃
      rw [Dynamics.wordProd_cons, hwc, mul_assoc]
      calc c * (Dynamics.wordProd wt w * _)
          ≤ c * (fStar z₃ - ((1 - μ) * fStar z₁ + μ * fStar z₂)) :=
            mul_le_mul_of_nonneg_left (ih fun j hj ↦ hall j (List.mem_cons_of_mem i hj)) hc0
        _ ≤ c * (fStar z₃ - ((1 - μ) * fStar z₁ + μ * fStar z₂)) +
              (q i z₃ - ((1 - μ) * q i z₁ + μ * q i z₂)) := by linarith
        _ = fStar (wordMapSub hlK (i :: w) y₃) -
              ((1 - μ) * fStar (wordMapSub hlK (i :: w) y₁) +
                μ * fStar (wordMapSub hlK (i :: w) y₂)) := by
            rw [wordMapSub_cons_eq, wordMapSub_cons_eq, wordMapSub_cons_eq,
              hf i z₁, hf i z₂, hf i z₃]
            rw [hsc z₁, hsc z₂, hsc z₃]; ring
  · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ : ∃ i ∈ w, wt i = 0 := by
      by_contra hnone; exact hall fun i hi h0 ↦ hnone ⟨i, hi, h0⟩
    rw [Dynamics.wordProd_def, List.prod_eq_zero (List.mem_map.mpr ⟨i₀, hi₀_mem, hi₀_eq⟩),
      zero_mul]
    exact abs_nonneg _

private lemma collinearity_defect_wordMap_convex_aux {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0) {wt : ι → ℝ}
    (hwt : ∀ (i : ι) (w : Dynamics.Word ι),
      wt i = 0 ∨ ∃ c : ℝ, 0 ≤ c ∧ wt i = c ∧ (∀ x : K, s i x = c) ∧
        q i (wordMapSub hlK w y₃) ≤
          (1 - μ) * q i (wordMapSub hlK w y₁) + μ * q i (wordMapSub hlK w y₂))
    (w : Dynamics.Word ι) :
    Dynamics.wordProd wt w * |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  rw [abs_of_neg hL]
  by_cases hall : ∀ i ∈ w, wt i ≠ 0
  · suffices hsigned :
        Dynamics.wordProd wt w * -(p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)) ≤
          -(fStar (wordMapSub hlK w y₃) -
            ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))) from
      hsigned.trans (neg_le_abs _)
    induction w with
    | nil => rw [Dynamics.wordProd_nil, one_mul, wordMapSub_nil_eq, wordMapSub_nil_eq,
        wordMapSub_nil_eq, hp₁, hp₂, hp₃]
    | cons i w ih =>
      rcases (hwt i w).resolve_left (hall i (List.mem_cons_self ..)) with ⟨c, hc0, hwc, hsc, hqv⟩
      let z₁ := wordMapSub hlK w y₁; let z₂ := wordMapSub hlK w y₂; let z₃ := wordMapSub hlK w y₃
      rw [Dynamics.wordProd_cons, hwc, mul_assoc]
      calc c * (Dynamics.wordProd wt w * _)
          ≤ c * -(fStar z₃ - ((1 - μ) * fStar z₁ + μ * fStar z₂)) :=
            mul_le_mul_of_nonneg_left (ih fun j hj ↦ hall j (List.mem_cons_of_mem i hj)) hc0
        _ ≤ c * -(fStar z₃ - ((1 - μ) * fStar z₁ + μ * fStar z₂)) +
              (((1 - μ) * q i z₁ + μ * q i z₂) - q i z₃) := by linarith
        _ = -(fStar (wordMapSub hlK (i :: w) y₃) -
              ((1 - μ) * fStar (wordMapSub hlK (i :: w) y₁) +
                μ * fStar (wordMapSub hlK (i :: w) y₂))) := by
            rw [wordMapSub_cons_eq, wordMapSub_cons_eq, wordMapSub_cons_eq,
              hf i z₁, hf i z₂, hf i z₃]
            rw [hsc z₁, hsc z₂, hsc z₃]; ring
  · obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ : ∃ i ∈ w, wt i = 0 := by
      by_contra hnone; exact hall fun i hi h0 ↦ hnone ⟨i, hi, h0⟩
    rw [Dynamics.wordProd_def, List.prod_eq_zero (List.mem_map.mpr ⟨i₀, hi₀_mem, hi₀_eq⟩),
      zero_mul]
    exact abs_nonneg _

private lemma wordMapSub_eq_convex_combo_of_sim {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}
    (hsim : ∀ i : ι, IsSimilarityWith (r i) (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    {y₁ y₂ y₃ : K} {μ : ℝ} (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (u : Dynamics.Word ι) :
    ∃ hz : (1 - μ) • (wordMapSub hlK u y₁).1 + μ • (wordMapSub hlK u y₂).1 ∈ K,
      wordMapSub hlK u y₃ =
        ⟨(1 - μ) • (wordMapSub hlK u y₁).1 + μ • (wordMapSub hlK u y₂).1, hz⟩ := by
  have hval : (wordMapSub hlK u y₃).1 =
      (1 - μ) • (wordMapSub hlK u y₁).1 + μ • (wordMapSub hlK u y₂).1 := by
    simp only [coe_wordMapSub]; rw [hy₃]
    induction u with
    | nil => simp
    | cons i u ih =>
      simp only [Dynamics.wordMap_cons, Function.comp_apply, ih, (hsim i).map_convex_combo]
  exact ⟨hval ▸ (wordMapSub hlK u y₃).2, Subtype.ext hval⟩

/-- **Lemma 4.1 (collinearity defect, affine case)**. -/
theorem collinearity_defect_wordMap_affine0 {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}
    (hsim : ∀ i : ι, IsSimilarityWith (r i) (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightAffine0 s q) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  classical
  have : Nonempty K := ⟨y₁⟩
  refine collinearity_defect_wordMap_affine_aux hlK hf hp₁ hp₂ hp₃ (fun i u ↦ ?_) w
  by_cases hcond : IsConstMap (s i) ∧ IsAffineOnK K (q i)
  · rcases hcond with ⟨⟨c, hsc⟩, hqa⟩
    obtain ⟨hz, hsub⟩ := wordMapSub_eq_convex_combo_of_sim hsim hlK hy₃ u
    exact Or.inr ⟨c, scaleWeightAffine0_eq_abs_of_const hsc hqa, hsc,
      hsub ▸ hqa _ _ μ hμ0.le hμ1.le hz⟩
  · left; unfold scaleWeightAffine0; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond

/-- **Lemma 4.1 (Case (i))**: $\mathrm{Osc}_\omega(f^*) \ge s_{\omega_1, 1, 0} \cdots
s_{\omega_k, 1, 0} |L|$ for Euclidean similarities. -/
theorem oscOnPiece_fif_ge_of_noncollinear_affine0 {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}
    (hsim : ∀ i : ι, IsSimilarityWith (r i) (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightAffine0 s q) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤ oscOnPiece K l w fStar :=
  (collinearity_defect_wordMap_affine0 hsim hlK hf hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ w).trans
    (abs_defect_le_oscOnPiece_of_convex_combo hK (fun i ↦ (hsim i).continuous) hlK w
      hμ0.le hμ1.le)

/-- **Lemma 4.1 (collinearity defect, concave case)**. -/
theorem collinearity_defect_wordMap_concave0 {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}
    (hsim : ∀ i : ι, IsSimilarityWith (r i) (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightConcave0 s q) w *
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)) ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  classical
  have : Nonempty K := ⟨y₁⟩
  refine collinearity_defect_wordMap_concave_aux hlK hf hp₁ hp₂ hp₃ (fun i u ↦ ?_) w
  by_cases hcond : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConcaveOnK K (q i)
  · rcases hcond with ⟨⟨⟨c, hsc⟩, hs_nn⟩, hqc⟩
    have hc0 : 0 ≤ c := hsc y₁ ▸ hs_nn y₁
    obtain ⟨hz, hsub⟩ := wordMapSub_eq_convex_combo_of_sim hsim hlK hy₃ u
    exact Or.inr ⟨c, hc0, scaleWeightConcave0_eq_of_const hc0 hsc hqc, hsc,
      hsub ▸ hqc _ _ μ hμ0.le hμ1.le hz⟩
  · left; unfold scaleWeightConcave0; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond

/-- **Lemma 4.1 (Case (ii))**: $\mathrm{Osc}_\omega(f^*) \ge s_{\omega_1, 2, 0} \cdots
s_{\omega_k, 2, 0} L$ for Euclidean similarities. -/
theorem oscOnPiece_fif_ge_of_noncollinear_concave0 {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}
    (hsim : ∀ i : ι, IsSimilarityWith (r i) (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightConcave0 s q) w *
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)) ≤ oscOnPiece K l w fStar :=
  (collinearity_defect_wordMap_concave0 hsim hlK hf hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ w).trans
    (abs_defect_le_oscOnPiece_of_convex_combo hK (fun i ↦ (hsim i).continuous) hlK w
      hμ0.le hμ1.le)

/-- **Lemma 4.1 (collinearity defect, convex case)**. -/
theorem collinearity_defect_wordMap_convex0 {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}
    (hsim : ∀ i : ι, IsSimilarityWith (r i) (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0) (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightConvex0 s q) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  classical
  have : Nonempty K := ⟨y₁⟩
  refine collinearity_defect_wordMap_convex_aux hlK hf hp₁ hp₂ hp₃ hL (fun i u ↦ ?_) w
  by_cases hcond : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsConvexOnK K (q i)
  · rcases hcond with ⟨⟨⟨c, hsc⟩, hs_nn⟩, hqv⟩
    have hc0 : 0 ≤ c := hsc y₁ ▸ hs_nn y₁
    obtain ⟨hz, hsub⟩ := wordMapSub_eq_convex_combo_of_sim hsim hlK hy₃ u
    exact Or.inr ⟨c, hc0, scaleWeightConvex0_eq_of_const hc0 hsc hqv, hsc,
      hsub ▸ hqv _ _ μ hμ0.le hμ1.le hz⟩
  · left; unfold scaleWeightConvex0; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond

/-- **Lemma 4.1 (Case (iii))**: $\mathrm{Osc}_\omega(f^*) \ge s_{\omega_1, 3, 0} \cdots
s_{\omega_k, 3, 0} |L|$ for Euclidean similarities when $L < 0$. -/
theorem oscOnPiece_fif_ge_of_noncollinear_convex0 {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)} {r : ι → ℝ}
    (hsim : ∀ i : ι, IsSimilarityWith (r i) (l i)) (hlK : ∀ i : ι, MapsTo (l i) K K)
    {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} {y₁ y₂ y₃ : K} {μ : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0) (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightConvex0 s q) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤ oscOnPiece K l w fStar :=
  (collinearity_defect_wordMap_convex0 hsim hlK hf hμ0 hμ1 hy₃ hp₁ hp₂ hp₃ hL w).trans
    (abs_defect_le_oscOnPiece_of_convex_combo hK (fun i ↦ (hsim i).continuous) hlK w
      hμ0.le hμ1.le)

private lemma wordMapSub_eq_convex_combo_of_coord {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (lCoord : Fin m → ι → ℝ →ᵃ[ℝ] ℝ)
    (hl_coord : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin m)) (v : Fin m),
      l i x v = lCoord v i (x v))
    (hlK : ∀ i : ι, MapsTo (l i) K K) (u : Fin m) {y₁ y₂ y₃ : K}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    {μ : ℝ} (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1) (w : Dynamics.Word ι) :
    (∀ v : Fin m, v ≠ u → (wordMapSub hlK w y₁).1 v = (wordMapSub hlK w y₂).1 v) ∧
      ∃ hz : (1 - μ) • (wordMapSub hlK w y₁).1 + μ • (wordMapSub hlK w y₂).1 ∈ K,
        wordMapSub hlK w y₃ =
          ⟨(1 - μ) • (wordMapSub hlK w y₁).1 + μ • (wordMapSub hlK w y₂).1, hz⟩ := by
  have hind :
      (∀ v : Fin m, v ≠ u → Dynamics.wordMap l w y₁.1 v = Dynamics.wordMap l w y₂.1 v) ∧
        Dynamics.wordMap l w ((1 - μ) • y₁.1 + μ • y₂.1) =
          (1 - μ) • Dynamics.wordMap l w y₁.1 + μ • Dynamics.wordMap l w y₂.1 := by
    induction w with
    | nil => exact ⟨hagree, rfl⟩
    | cons i w ih =>
      rcases ih with ⟨ih_agree, ih_combo⟩
      refine ⟨fun v hvu ↦ ?_, ?_⟩
      · simp only [Dynamics.wordMap_cons, Function.comp_apply, hl_coord, ih_agree v hvu]
      · ext v
        simp only [Dynamics.wordMap_cons, Function.comp_apply, ih_combo,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hl_coord]
        by_cases hvu : v = u
        · subst hvu; simpa [AffineMap.lineMap_apply_module] using
            AffineMap.apply_lineMap (lCoord v i) (Dynamics.wordMap l w y₁.1 v)
              (Dynamics.wordMap l w y₂.1 v) μ
        · rw [ih_agree v hvu]
          have harg : (1 - μ) * Dynamics.wordMap l w y₂.1 v + μ * Dynamics.wordMap l w y₂.1 v =
              Dynamics.wordMap l w y₂.1 v := by ring
          rw [harg]; ring
  have hval : (wordMapSub hlK w y₃).1 =
      (1 - μ) • (wordMapSub hlK w y₁).1 + μ • (wordMapSub hlK w y₂).1 := by
    simp only [coe_wordMapSub]; rw [hy₃, hind.2]
  exact ⟨fun v hvu ↦ by simpa only [coe_wordMapSub] using hind.1 v hvu,
    hval ▸ (wordMapSub hlK w y₃).2, Subtype.ext hval⟩

private lemma continuous_of_coordAffine {m : ℕ} {ι : Type*}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {lCoord : Fin m → ι → ℝ →ᵃ[ℝ] ℝ}
    (hl_coord : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin m)) (v : Fin m),
      l i x v = lCoord v i (x v)) (i : ι) : Continuous (l i) := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  have hfun : l i = fun x ↦ e.symm (fun v ↦ lCoord v i (e x v)) := by ext x v; exact hl_coord i x v
  rw [hfun]
  exact e.symm.continuous.comp (continuous_pi fun v ↦
    (lCoord v i).continuous_of_finiteDimensional.comp ((continuous_apply v).comp e.continuous))

/-- **Lemma 4.2 (collinearity defect, affine case)**. -/
theorem collinearity_defect_wordMap_affineCoord {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (lCoord : Fin m → ι → ℝ →ᵃ[ℝ] ℝ)
    (hl_coord : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin m)) (v : Fin m),
      l i x v = lCoord v i (x v))
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : K} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightAffineCoord s q u) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  classical
  have : Nonempty K := ⟨y₁⟩
  refine collinearity_defect_wordMap_affine_aux hlK hf hp₁ hp₂ hp₃ (fun i w' ↦ ?_) w
  by_cases hcond : IsConstMap (s i) ∧ IsCoordAffineOnK K u (q i)
  · rcases hcond with ⟨⟨c, hsc⟩, hqa⟩
    obtain ⟨hz_agree, hz, hsub⟩ :=
      wordMapSub_eq_convex_combo_of_coord lCoord hl_coord hlK u hagree hy₃ w'
    exact Or.inr ⟨c, scaleWeightAffineCoord_eq_abs_of_const hsc hqa, hsc,
      hsub ▸ hqa _ _ μ hz_agree hμ0.le hμ1.le hz⟩
  · left; unfold scaleWeightAffineCoord; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond

/-- **Lemma 4.2 (Case (i))**: $\mathrm{Osc}_\omega(f^*) \ge s_{\omega_1, 1, u} \cdots
s_{\omega_k, 1, u} |L|$ for coordinate-wise affine IFS maps. -/
theorem oscOnPiece_fif_ge_of_noncollinear_affineCoord {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (lCoord : Fin m → ι → ℝ →ᵃ[ℝ] ℝ)
    (hl_coord : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin m)) (v : Fin m),
      l i x v = lCoord v i (x v))
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : K} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightAffineCoord s q u) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤ oscOnPiece K l w fStar :=
  (collinearity_defect_wordMap_affineCoord lCoord hl_coord hlK hf u hagree hμ0 hμ1 hy₃
    hp₁ hp₂ hp₃ w).trans
    (abs_defect_le_oscOnPiece_of_convex_combo hK (continuous_of_coordAffine hl_coord) hlK w
      hμ0.le hμ1.le)

/-- **Lemma 4.2 (collinearity defect, concave case)**. -/
theorem collinearity_defect_wordMap_concaveCoord {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (lCoord : Fin m → ι → ℝ →ᵃ[ℝ] ℝ)
    (hl_coord : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin m)) (v : Fin m),
      l i x v = lCoord v i (x v))
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : K} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightConcaveCoord s q u) w *
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)) ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  classical
  have : Nonempty K := ⟨y₁⟩
  refine collinearity_defect_wordMap_concave_aux hlK hf hp₁ hp₂ hp₃ (fun i w' ↦ ?_) w
  by_cases hcond : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsCoordConcaveOnK K u (q i)
  · rcases hcond with ⟨⟨⟨c, hsc⟩, hs_nn⟩, hqc⟩
    have hc0 : 0 ≤ c := hsc y₁ ▸ hs_nn y₁
    obtain ⟨hz_agree, hz, hsub⟩ :=
      wordMapSub_eq_convex_combo_of_coord lCoord hl_coord hlK u hagree hy₃ w'
    exact Or.inr ⟨c, hc0, scaleWeightConcaveCoord_eq_of_const hc0 hsc hqc, hsc,
      hsub ▸ hqc _ _ μ hz_agree hμ0.le hμ1.le hz⟩
  · left; unfold scaleWeightConcaveCoord; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond

/-- **Lemma 4.2 (Case (ii))**: $\mathrm{Osc}_\omega(f^*) \ge s_{\omega_1, 2, u} \cdots
s_{\omega_k, 2, u} L$ for coordinate-wise affine IFS maps. -/
theorem oscOnPiece_fif_ge_of_noncollinear_concaveCoord {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (lCoord : Fin m → ι → ℝ →ᵃ[ℝ] ℝ)
    (hl_coord : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin m)) (v : Fin m),
      l i x v = lCoord v i (x v))
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : K} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightConcaveCoord s q u) w *
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)) ≤ oscOnPiece K l w fStar :=
  (collinearity_defect_wordMap_concaveCoord lCoord hl_coord hlK hf u hagree hμ0 hμ1 hy₃
    hp₁ hp₂ hp₃ w).trans
    (abs_defect_le_oscOnPiece_of_convex_combo hK (continuous_of_coordAffine hl_coord) hlK w
      hμ0.le hμ1.le)

/-- **Lemma 4.2 (collinearity defect, convex case)**. -/
theorem collinearity_defect_wordMap_convexCoord {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (lCoord : Fin m → ι → ℝ →ᵃ[ℝ] ℝ)
    (hl_coord : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin m)) (v : Fin m),
      l i x v = lCoord v i (x v))
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : K} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0) (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightConvexCoord s q u) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤
      |fStar (wordMapSub hlK w y₃) -
        ((1 - μ) * fStar (wordMapSub hlK w y₁) + μ * fStar (wordMapSub hlK w y₂))| := by
  classical
  have : Nonempty K := ⟨y₁⟩
  refine collinearity_defect_wordMap_convex_aux hlK hf hp₁ hp₂ hp₃ hL (fun i w' ↦ ?_) w
  by_cases hcond : (IsConstMap (s i) ∧ ∀ x : K, 0 ≤ s i x) ∧ IsCoordConvexOnK K u (q i)
  · rcases hcond with ⟨⟨⟨c, hsc⟩, hs_nn⟩, hqv⟩
    have hc0 : 0 ≤ c := hsc y₁ ▸ hs_nn y₁
    obtain ⟨hz_agree, hz, hsub⟩ :=
      wordMapSub_eq_convex_combo_of_coord lCoord hl_coord hlK u hagree hy₃ w'
    exact Or.inr ⟨c, hc0, scaleWeightConvexCoord_eq_of_const hc0 hsc hqv, hsc,
      hsub ▸ hqv _ _ μ hz_agree hμ0.le hμ1.le hz⟩
  · left; unfold scaleWeightConvexCoord; exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond

/-- **Lemma 4.2 (Case (iii))**: $\mathrm{Osc}_\omega(f^*) \ge s_{\omega_1, 3, u} \cdots
s_{\omega_k, 3, u} |L|$ for coordinate-wise affine IFS maps when $L < 0$. -/
theorem oscOnPiece_fif_ge_of_noncollinear_convexCoord {m : ℕ} {ι : Type*}
    {K : Set (EuclideanSpace ℝ (Fin m))} (hK : IsCompact K)
    {l : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (lCoord : Fin m → ι → ℝ →ᵃ[ℝ] ℝ)
    (hl_coord : ∀ (i : ι) (x : EuclideanSpace ℝ (Fin m)) (v : Fin m),
      l i x v = lCoord v i (x v))
    (hlK : ∀ i : ι, MapsTo (l i) K K) {s q : ι → C(K, ℝ)} {fStar : C(K, ℝ)}
    (hf : ∀ (i : ι) (x : K), fStar ⟨l i x.1, hlK i x.2⟩ = s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : K} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0) (w : Dynamics.Word ι) :
    Dynamics.wordProd (scaleWeightConvexCoord s q u) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤ oscOnPiece K l w fStar :=
  (collinearity_defect_wordMap_convexCoord lCoord hl_coord hlK hf u hagree hμ0 hμ1 hy₃
    hp₁ hp₂ hp₃ hL w).trans
    (abs_defect_le_oscOnPiece_of_convex_combo hK (continuous_of_coordAffine hl_coord) hlK w
      hμ0.le hμ1.le)

/-- **Lemma 4.2 (Case (i)) specialized to `cubeIFSMap G ε`**. -/
theorem oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_affineCoord {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {s q : CubeIndex G → C(cubeBox G, ℝ)} {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word (CubeIndex G)) :
    Dynamics.wordProd (scaleWeightAffineCoord s q u) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤
      oscOnPiece (cubeBox G) (cubeIFSMap G ε) w fStar :=
  oscOnPiece_fif_ge_of_noncollinear_affineCoord (isCompact_cubeBox G)
    (fun v i ↦ cubeCoordAffineMap G ε v (i v)) (fun _ _ _ ↦ rfl)
    (mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)) hf u hagree hμ0 hμ1 hy₃
    hp₁ hp₂ hp₃ w

/-- **Lemma 4.2 (Case (ii)) specialized to `cubeIFSMap G ε`**. -/
theorem oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_concaveCoord {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {s q : CubeIndex G → C(cubeBox G, ℝ)} {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (w : Dynamics.Word (CubeIndex G)) :
    Dynamics.wordProd (scaleWeightConcaveCoord s q u) w *
      (p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)) ≤
      oscOnPiece (cubeBox G) (cubeIFSMap G ε) w fStar :=
  oscOnPiece_fif_ge_of_noncollinear_concaveCoord (isCompact_cubeBox G)
    (fun v i ↦ cubeCoordAffineMap G ε v (i v)) (fun _ _ _ ↦ rfl)
    (mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)) hf u hagree hμ0 hμ1 hy₃
    hp₁ hp₂ hp₃ w

/-- **Lemma 4.2 (Case (iii)) specialized to `cubeIFSMap G ε`**. -/
theorem oscOnPiece_cubeIFSMap_fif_ge_of_noncollinear_convexCoord {m : ℕ} (G : CubeGrid m)
    (ε : ∀ u : Fin m, Fin (G.subdiv u) → Bool)
    {s q : CubeIndex G → C(cubeBox G, ℝ)} {fStar : C(cubeBox G, ℝ)}
    (hf : ∀ (i : CubeIndex G) (x : cubeBox G),
      fStar ⟨cubeIFSMap G ε i x.1,
        mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε) i x.2⟩ =
        s i x * fStar x + q i x)
    {p : EuclideanSpace ℝ (Fin m) → ℝ} (u : Fin m) {y₁ y₂ y₃ : cubeBox G} {μ : ℝ}
    (hagree : ∀ v : Fin m, v ≠ u → y₁.1 v = y₂.1 v)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hy₃ : y₃.1 = (1 - μ) • y₁.1 + μ • y₂.1)
    (hp₁ : fStar y₁ = p y₁.1) (hp₂ : fStar y₂ = p y₂.1) (hp₃ : fStar y₃ = p y₃.1)
    (hL : p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1) < 0) (w : Dynamics.Word (CubeIndex G)) :
    Dynamics.wordProd (scaleWeightConvexCoord s q u) w *
      |p y₃.1 - ((1 - μ) * p y₁.1 + μ * p y₂.1)| ≤
      oscOnPiece (cubeBox G) (cubeIFSMap G ε) w fStar :=
  oscOnPiece_fif_ge_of_noncollinear_convexCoord (isCompact_cubeBox G)
    (fun v i ↦ cubeCoordAffineMap G ε v (i v)) (fun _ _ _ ↦ rfl)
    (mapsTo_of_iUnion_image_eq (iUnion_cubeIFSMap_cubeBox G ε)) hf u hagree hμ0 hμ1 hy₃
    hp₁ hp₂ hp₃ hL w

end CollinearityHeightBounds

end Papers.arxiv_2410_03144
