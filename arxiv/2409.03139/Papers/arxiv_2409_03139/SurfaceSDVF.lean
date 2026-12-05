module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elliott Ginder, Karel Svadlenka, Takuma
   Muramatsu, "Approximation and application of minimizing movements for surface PDE",
   arXiv:2409.03139 (v1), https://arxiv.org/abs/2409.03139v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.SphericalEnergy
public import TauCeti.Geometry.Manifold.Riemannian.Distance
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.PathELength

/-! # Surface Signed Distance Vector Fields and Surface MBO/HMBO Interface Operators

Intrinsic Riemannian geodesic distances, signed boundary distance functions, simplex-weighted
surface signed distance vector fields (Surface SDVF) guarded on empty and full phases,
closest-point constant-along-normal extensions, zero-level two-phase interface extraction,
maximum-projection multiphase reconstruction, and hyperbolic MBO two-step initial wave
extrapolation, verified under standard Lean axioms.

## Main declarations and source correspondence (`arXiv:2409.03139v1`)
- `\label{chids}`, `\label{sd}` (`main.tex:1004-1055`): `geodesicDist`, `geodesicInfDist`,
  `surfaceSignedDist`, `surfaceSignedDist_compl`, `geodesicDist_le_pathELength`,
  `abs_surfaceSignedDist_sub_le`, `surfaceSignedDist_eq_zero_iff_mem_frontier`.
- `\label{sdvf}`, Fig. `seitantai` (`main.tex:998-1032`): `sdvfWeight`, `phaseSDVFWeight`,
  `surfaceSDVF`, `surfaceSDVF_eq_sum_indicator`, `inner_surfaceSDVF_sub_eq`,
  `inner_surfaceSDVF_lt_of_signedDist_pos`, `equilateralTriangle_threePhase_properties`.
- `\label{algo-2MBO}`–`\label{algo-shmboc}` (`main.tex:1044-1364`): `cpmExtend`,
  `cpmExtend_comp_self`, `zeroLevelInterface`, `zeroLevelInterface_surfaceSignedDist_eq`,
  `reconstructPhase`, `reconstructPhase_cpmExtend`, `iUnion_reconstructPhase`,
  `mem_reconstructPhase_surfaceSDVF`, `hmboInitialWaveField`,
  `hmboInitialWaveField_linear_extrapolation`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2409_03139
open Bundle Filter Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### Piecewise-linear transition weight and regular simplex witness -/
/-- Piecewise-linear transition weight equal to `0` on `(-∞, -ε / 2]`, `(ε / 2 + d) / ε` on
`(-ε / 2, ε / 2)`, and `1` on `[ε / 2, ∞)`. -/
def sdvfWeight (ε d : ℝ) : ℝ :=
  if ε / 2 ≤ d then 1 else if -ε / 2 < d then (ε / 2 + d) / ε else 0
/-- Definitional unfolding of `sdvfWeight`. -/
theorem sdvfWeight_def (ε d : ℝ) : sdvfWeight ε d =
    if ε / 2 ≤ d then 1 else if -ε / 2 < d then (ε / 2 + d) / ε else 0 := by rfl
/-- Pointwise evaluation of `sdvfWeight`. -/
@[simp] theorem sdvfWeight_apply (ε d : ℝ) : sdvfWeight ε d =
    if ε / 2 ≤ d then 1 else if -ε / 2 < d then (ε / 2 + d) / ε else 0 := by rfl

private lemma sdvfWeight_eq_min_max {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    sdvfWeight ε d = min 1 (max 0 ((ε / 2 + d) / ε)) := by
  rw [sdvfWeight_apply]; split_ifs with h1 h2
  · rw [max_eq_right (zero_le_one.trans ((le_div_iff₀ hε).mpr (by linarith))),
      min_eq_left ((le_div_iff₀ hε).mpr (by linarith))]
  · rw [max_eq_right (div_nonneg (by linarith [lt_of_not_ge h1]) hε.le),
      min_eq_right (by rw [div_le_iff₀ hε]; linarith [lt_of_not_ge h1])]
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith [le_of_not_gt h2]) hε.le),
      min_eq_right zero_le_one]

/-- For `0 < ε`, `sdvfWeight ε d` lies in `[0, 1]` for every `d : ℝ`. -/
theorem sdvfWeight_bounds {ε : ℝ} (hε : 0 < ε) (d : ℝ) :
    0 ≤ sdvfWeight ε d ∧ sdvfWeight ε d ≤ 1 := by
  rw [sdvfWeight_eq_min_max hε]
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
/-- Reflection identity `sdvfWeight ε (-d) = 1 - sdvfWeight ε d` for `0 < ε`. -/
theorem sdvfWeight_neg {ε : ℝ} (hε : 0 < ε) (d : ℝ) : sdvfWeight ε (-d) = 1 - sdvfWeight ε d := by
  rw [sdvfWeight_apply, sdvfWeight_apply]; by_cases h1 : ε / 2 ≤ d
  · simp [h1, show ¬ ε / 2 ≤ -d by linarith, show ¬ -ε / 2 < -d by linarith]
  · have hlt := lt_of_not_ge h1; by_cases h2 : -ε / 2 < d
    · simp only [h1, h2, show ¬ ε / 2 ≤ -d by linarith, show -ε / 2 < -d by linarith,
        ↓reduceIte]; field_simp; ring
    · simp [h1, h2, show ε / 2 ≤ -d by linarith [le_of_not_gt h2]]
/-- For `0 < ε`, `sdvfWeight ε` is monotone on `ℝ`. -/
theorem monotone_sdvfWeight {ε : ℝ} (hε : 0 < ε) : Monotone (sdvfWeight ε) := fun _ _ hd ↦ by
  rw [sdvfWeight_eq_min_max hε, sdvfWeight_eq_min_max hε]
  exact min_le_min_left 1 (max_le_max_left 0 (div_le_div_of_nonneg_right (by linarith) hε.le))
/-- Pointwise `(1 / ε)`-Lipschitz bound for `sdvfWeight ε` when `0 < ε`. -/
theorem abs_sdvfWeight_sub_le {ε : ℝ} (hε : 0 < ε) (d₁ d₂ : ℝ) :
    |sdvfWeight ε d₁ - sdvfWeight ε d₂| ≤ (1 / ε) * |d₁ - d₂| := by
  rw [sdvfWeight_eq_min_max hε, sdvfWeight_eq_min_max hε]
  have hmax : ∀ u v : ℝ, |max 0 u - max 0 v| ≤ |u - v| := fun u v ↦ by
    cases le_total 0 u <;> cases le_total 0 v <;> simp only [max_eq_left, max_eq_right, *] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  have hmin : ∀ u v : ℝ, |min 1 u - min 1 v| ≤ |u - v| := fun u v ↦ by
    cases le_total 1 u <;> cases le_total 1 v <;> simp only [min_eq_left, min_eq_right, *] <;>
      rw [abs_le] <;> constructor <;> linarith [le_abs_self (u - v), neg_le_abs (u - v)]
  refine (hmin _ _).trans ((hmax _ _).trans_eq ?_)
  rw [show (ε / 2 + d₁) / ε - (ε / 2 + d₂) / ε = (1 / ε) * (d₁ - d₂) by field_simp; ring,
    abs_mul, abs_of_pos (one_div_pos.mpr hε)]
/-- For `0 < ε`, `sdvfWeight ε` is Lipschitz continuous with constant `Real.toNNReal (1 / ε)`. -/
theorem lipschitzWith_sdvfWeight {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal (1 / ε)) (sdvfWeight ε) :=
  LipschitzWith.of_dist_le_mul fun d₁ d₂ ↦ by
    rw [Real.coe_toNNReal _ (one_div_nonneg.mpr hε.le), Real.dist_eq, Real.dist_eq]
    exact abs_sdvfWeight_sub_le hε d₁ d₂
/-- Three-phase equilateral triangle witness in `ℝ²` with unit vertices, pairwise inner product
`-1 / 2`, zero barycenter sum, and two-dimensional linear span. -/
theorem equilateralTriangle_threePhase_properties :
    InnerProductGeometry.IsRegularSphericalSimplex
      InnerProductGeometry.equilateralTriangleFinTwo ∧
    (∑ i : Fin 3, InnerProductGeometry.equilateralTriangleFinTwo i = 0) ∧
    Module.finrank ℝ
      (Submodule.span ℝ (Set.range InnerProductGeometry.equilateralTriangleFinTwo)) = 2 := by
  have h := InnerProductGeometry.isRegularSphericalSimplex_equilateralTriangleFinTwo
  exact ⟨h, h.sum_eq_zero (by decide), h.finrank_span (by decide)⟩

/-! ### Surface MBO and HMBO extension, interface extraction, and wave extrapolation -/
/-- Closest-point constant-along-normal extension `z (c x)` from `S` to an ambient domain `F`. -/
def cpmExtend {F S W : Type*} (c : F → S) (z : S → W) (x : F) : W := z (c x)
/-- Definitional unfolding of `cpmExtend`. -/
theorem cpmExtend_def {F S W : Type*} (c : F → S) (z : S → W) (x : F) :
    cpmExtend c z x = z (c x) := by rfl
/-- Pointwise evaluation of `cpmExtend`. -/
@[simp] theorem cpmExtend_apply {F S W : Type*} (c : F → S) (z : S → W) (x : F) :
    cpmExtend c z x = z (c x) := by rfl
/-- Restricting `cpmExtend c z` along `f` left-inverted by `c` on `S` recovers `z` on `S`. -/
theorem cpmExtend_comp_self {α F W : Type*} {S : Set α} {c : F → α} {f : α → F}
    (z : α → W) (hcf : ∀ p ∈ S, c (f p) = p) {p : α} (hp : p ∈ S) :
    cpmExtend c z (f p) = z p := by rw [cpmExtend_apply, hcf p hp]
/-- Whenever `c` fixes every point of `S ⊆ F`, `cpmExtend c z` agrees with `z` on `S`. -/
theorem cpmExtend_eq_self_of_mem {F W : Type*} {S : Set F} {c : F → F}
    (z : F → W) (hc : ∀ p ∈ S, c p = p) {p : F} (hp : p ∈ S) :
    cpmExtend c z p = z p := cpmExtend_comp_self (f := id) z hc hp

/-- Zero-level interface `{x ∈ S | u x = 0}` extracted on `S` for two-phase MBO and HMBO. -/
def zeroLevelInterface {F : Type*} (S : Set F) (u : F → ℝ) : Set F := {x ∈ S | u x = 0}
/-- Definitional unfolding of `zeroLevelInterface`. -/
theorem zeroLevelInterface_def {F : Type*} (S : Set F) (u : F → ℝ) :
    zeroLevelInterface S u = {x ∈ S | u x = 0} := by rfl
/-- Membership characterization for `zeroLevelInterface`. -/
@[simp] theorem mem_zeroLevelInterface {F : Type*} {S : Set F} {u : F → ℝ} {x : F} :
    x ∈ zeroLevelInterface S u ↔ x ∈ S ∧ u x = 0 := by rfl
/-- When `c` fixes every point of `S`, `zeroLevelInterface S (cpmExtend c u)` equals
`zeroLevelInterface S u`. -/
theorem zeroLevelInterface_cpmExtend {F : Type*} (S : Set F) {c : F → F} (u : F → ℝ)
    (hc : ∀ x ∈ S, c x = x) :
    zeroLevelInterface S (cpmExtend c u) = zeroLevelInterface S u := by
  ext x; exact ⟨fun ⟨hx, hu⟩ ↦ ⟨hx, hc x hx ▸ hu⟩,
    fun ⟨hx, hu⟩ ↦ ⟨hx, by rw [cpmExtend_apply, hc x hx, hu]⟩⟩

section PhaseReconstruction
variable {K : ℕ} {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Multiphase maximum-projection reconstruction `{x | ∀ j, ⟪u x, p j⟫_ℝ ≤ ⟪u x, p i⟫_ℝ}`. -/
def reconstructPhase (p : Fin K → V) (u : X → V) (i : Fin K) : Set X :=
  {x | ∀ j : Fin K, ⟪u x, p j⟫_ℝ ≤ ⟪u x, p i⟫_ℝ}
/-- Definitional unfolding of `reconstructPhase`. -/
theorem reconstructPhase_def (p : Fin K → V) (u : X → V) (i : Fin K) :
    reconstructPhase p u i = {x | ∀ j : Fin K, ⟪u x, p j⟫_ℝ ≤ ⟪u x, p i⟫_ℝ} := by rfl
/-- Membership characterization for `reconstructPhase`. -/
@[simp] theorem mem_reconstructPhase {p : Fin K → V} {u : X → V} {i : Fin K} {x : X} :
    x ∈ reconstructPhase p u i ↔ ∀ j : Fin K, ⟪u x, p j⟫_ℝ ≤ ⟪u x, p i⟫_ℝ := by rfl
/-- Reconstructing phases from a closest-point extension pulls back surface phases along `c`. -/
theorem reconstructPhase_cpmExtend {F : Type*} (c : F → X) (p : Fin K → V) (u : X → V)
    (i : Fin K) : reconstructPhase p (cpmExtend c u) i = c ⁻¹' reconstructPhase p u i := by rfl
/-- Whenever `1 ≤ K`, the reconstructed phases `reconstructPhase p u i` cover `Set.univ`. -/
theorem iUnion_reconstructPhase (hK : 1 ≤ K) (p : Fin K → V) (u : X → V) :
    ⋃ i : Fin K, reconstructPhase p u i = Set.univ :=
  eq_univ_iff_forall.mpr fun x ↦
    let ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin K ↦ ⟪u x, p j⟫_ℝ)
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
    mem_iUnion.mpr ⟨i, fun j ↦ hi j (Finset.mem_univ j)⟩
end PhaseReconstruction

/-- Two-step extrapolated initial wave displacement `(2 : ℝ) • zCurr x - zPrev x` for HMBO. -/
def hmboInitialWaveField {X V : Type*} [AddCommGroup V] [Module ℝ V] (zCurr zPrev : X → V)
    (x : X) : V := (2 : ℝ) • zCurr x - zPrev x
/-- Definitional unfolding of `hmboInitialWaveField`. -/
theorem hmboInitialWaveField_def {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (zCurr zPrev : X → V) (x : X) :
    hmboInitialWaveField zCurr zPrev x = (2 : ℝ) • zCurr x - zPrev x := by rfl
/-- Pointwise evaluation of `hmboInitialWaveField`. -/
@[simp] theorem hmboInitialWaveField_apply {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (zCurr zPrev : X → V) (x : X) :
    hmboInitialWaveField zCurr zPrev x = (2 : ℝ) • zCurr x - zPrev x := by rfl
/-- For stationary consecutive states `zCurr = zPrev = z`, `hmboInitialWaveField z z = z`. -/
@[simp] theorem hmboInitialWaveField_self {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : X → V) : hmboInitialWaveField z z = z := by
  ext x; rw [hmboInitialWaveField_apply, two_smul, add_sub_cancel_right]
/-- Under a first-step Euler displacement `z₁ = z₀ + τ • v`, `hmboInitialWaveField z₁ z₀` equals
the doubled linear extrapolation `z₀ + (2 * τ) • v`. -/
theorem hmboInitialWaveField_linear_extrapolation {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (z₀ v : X → V) (τ : ℝ) : hmboInitialWaveField (z₀ + τ • v) z₀ = z₀ + (2 * τ) • v := by
  ext x; simp only [hmboInitialWaveField_apply, Pi.add_apply, Pi.smul_apply, smul_add, smul_smul]
  rw [two_smul ℝ (z₀ x), add_right_comm, add_sub_cancel_right]

/-! ### Intrinsic geodesic distance, surface signed distance, and Surface SDVF -/
section ManifoldOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Intrinsic Riemannian geodesic distance `(Manifold.riemannianEDist I x y).toReal` on `M`,
which is finite for all `x, y : M` on a preconnected `C¹` Riemannian manifold
(`TauCeti.Manifold.riemannianEDist_ne_top`). -/
def geodesicDist (x y : M) : ℝ := (Manifold.riemannianEDist I x y).toReal
/-- Definitional unfolding of `geodesicDist`. -/
theorem geodesicDist_def (x y : M) :
    geodesicDist I x y = (Manifold.riemannianEDist I x y).toReal := by rfl
/-- Intrinsic Riemannian infimum distance `(⨅ y ∈ A, Manifold.riemannianEDist I x y).toReal`;
measures genuine intrinsic distance to `A` whenever `A.Nonempty` on a preconnected `C¹`
Riemannian manifold (while `A = ∅` evaluates to `(⊤ : ℝ≥0∞).toReal = 0`). -/
def geodesicInfDist (A : Set M) (x : M) : ℝ := (⨅ y ∈ A, Manifold.riemannianEDist I x y).toReal
/-- Definitional unfolding of `geodesicInfDist`. -/
theorem geodesicInfDist_def (A : Set M) (x : M) :
    geodesicInfDist I A x = (⨅ y ∈ A, Manifold.riemannianEDist I x y).toReal := by rfl
/-- Surface signed distance to `frontier P`, equal to `+geodesicInfDist I (frontier P) x` on `P`
and `-geodesicInfDist I (frontier P) x` on `Pᶜ`. When `(frontier P).Nonempty` on a preconnected
`C¹` Riemannian manifold, this measures the genuine signed geodesic distance to `∂P`; empty and
full phases (`frontier P = ∅`) are guarded explicitly by `phaseSDVFWeight` in `surfaceSDVF`. -/
def surfaceSignedDist (P : Set M) (x : M) : ℝ := by
  classical exact if x ∈ P then geodesicInfDist I (frontier P) x
    else -geodesicInfDist I (frontier P) x
/-- Definitional unfolding of `surfaceSignedDist`. -/
theorem surfaceSignedDist_def (P : Set M) (x : M) : surfaceSignedDist I P x = by
    classical exact if x ∈ P then geodesicInfDist I (frontier P) x
      else -geodesicInfDist I (frontier P) x := by rfl
/-- Evaluation of `surfaceSignedDist I P x` at a point `x ∈ P`. -/
theorem surfaceSignedDist_of_mem {P : Set M} {x : M} (hx : x ∈ P) :
    surfaceSignedDist I P x = geodesicInfDist I (frontier P) x := by
  rw [surfaceSignedDist_def]; simp only [hx, ↓reduceIte]
/-- Evaluation of `surfaceSignedDist I P x` outside `P`. -/
theorem surfaceSignedDist_of_notMem {P : Set M} {x : M} (hx : x ∉ P) :
    surfaceSignedDist I P x = -geodesicInfDist I (frontier P) x := by
  rw [surfaceSignedDist_def]; simp only [hx, ↓reduceIte]
/-- `geodesicDist I` is nonnegative for all `x, y : M`. -/
theorem geodesicDist_nonneg (x y : M) : 0 ≤ geodesicDist I x y := ENNReal.toReal_nonneg
/-- `geodesicDist I` vanishes on the diagonal. -/
@[simp] theorem geodesicDist_self (x : M) : geodesicDist I x x = 0 := by
  simp [geodesicDist_def, Manifold.riemannianEDist_self]
/-- Symmetry of `geodesicDist I`. -/
theorem geodesicDist_comm (x y : M) : geodesicDist I x y = geodesicDist I y x := by
  simp [geodesicDist_def, Manifold.riemannianEDist_comm]
/-- `geodesicInfDist I` is nonnegative everywhere. -/
theorem geodesicInfDist_nonneg (A : Set M) (x : M) : 0 ≤ geodesicInfDist I A x :=
  ENNReal.toReal_nonneg
/-- At any point `x ∈ A`, `geodesicInfDist I A x = 0`. -/
theorem geodesicInfDist_eq_zero_of_mem {A : Set M} {x : M} (hx : x ∈ A) :
    geodesicInfDist I A x = 0 := by
  simp [geodesicInfDist_def, show (⨅ y ∈ A, Manifold.riemannianEDist I x y) = 0 from
    le_antisymm ((biInf_le _ hx).trans_eq Manifold.riemannianEDist_self) bot_le]
/-- Inside `P`, `surfaceSignedDist I P x` is nonnegative. -/
theorem surfaceSignedDist_nonneg_of_mem {P : Set M} {x : M} (hx : x ∈ P) :
    0 ≤ surfaceSignedDist I P x := by
  rw [surfaceSignedDist_of_mem I hx]; exact geodesicInfDist_nonneg I _ _
/-- Outside `P`, `surfaceSignedDist I P x` is nonpositive. -/
theorem surfaceSignedDist_nonpos_of_notMem {P : Set M} {x : M} (hx : x ∉ P) :
    surfaceSignedDist I P x ≤ 0 := by
  rw [surfaceSignedDist_of_notMem I hx]; exact neg_nonpos.mpr (geodesicInfDist_nonneg I _ _)
/-- Along `frontier P`, `surfaceSignedDist I P` vanishes identically. -/
theorem surfaceSignedDist_eq_zero_of_mem_frontier {P : Set M} {x : M} (hx : x ∈ frontier P) :
    surfaceSignedDist I P x = 0 := by
  by_cases hP : x ∈ P
  · rw [surfaceSignedDist_of_mem I hP, geodesicInfDist_eq_zero_of_mem I hx]
  · rw [surfaceSignedDist_of_notMem I hP, geodesicInfDist_eq_zero_of_mem I hx, neg_zero]
/-- Every point of `S ∩ frontier P` belongs to `zeroLevelInterface S (surfaceSignedDist I P)`. -/
theorem frontier_subset_zeroLevelInterface_surfaceSignedDist (S P : Set M) :
    {x ∈ S | x ∈ frontier P} ⊆ zeroLevelInterface S (surfaceSignedDist I P) :=
  fun _ ⟨hxS, hxf⟩ ↦ mem_zeroLevelInterface.mpr
    ⟨hxS, surfaceSignedDist_eq_zero_of_mem_frontier I hxf⟩
/-- Every point of `frontier P` lies in `zeroLevelInterface Set.univ (surfaceSignedDist I P)`. -/
theorem frontier_subset_zeroLevelInterface_univ_surfaceSignedDist (P : Set M) :
    frontier P ⊆ zeroLevelInterface Set.univ (surfaceSignedDist I P) := fun _ hxf ↦
  mem_zeroLevelInterface.mpr ⟨mem_univ _, surfaceSignedDist_eq_zero_of_mem_frontier I hxf⟩
/-- Strict positivity `0 < surfaceSignedDist I P x` implies both `(frontier P).Nonempty` and
`x ∈ interior P`. -/
theorem frontier_nonempty_and_mem_interior_of_signedDist_pos {P : Set M} {x : M}
    (hpos : 0 < surfaceSignedDist I P x) : (frontier P).Nonempty ∧ x ∈ interior P := by
  have hxP : x ∈ P := by by_contra hnot; linarith [surfaceSignedDist_nonpos_of_notMem I hnot]
  have hxf : x ∉ frontier P := fun hf ↦
    hpos.ne' (surfaceSignedDist_eq_zero_of_mem_frontier I hf)
  refine ⟨nonempty_iff_ne_empty.mpr fun hemp ↦ ?_,
    by by_contra hni; exact hxf ⟨subset_closure hxP, hni⟩⟩
  rw [surfaceSignedDist_of_mem I hxP, geodesicInfDist_def, hemp] at hpos; simp at hpos
/-- Complement antisymmetry `surfaceSignedDist I Pᶜ x = -surfaceSignedDist I P x` (measuring
genuine signed distance to the shared interface `frontier Pᶜ = frontier P` when
`(frontier P).Nonempty`). -/
theorem surfaceSignedDist_compl (P : Set M) (x : M) :
    surfaceSignedDist I Pᶜ x = -surfaceSignedDist I P x := by
  by_cases hx : x ∈ P
  · rw [surfaceSignedDist_of_notMem I (notMem_compl_iff.mpr hx),
      surfaceSignedDist_of_mem I hx, frontier_compl]
  · rw [surfaceSignedDist_of_mem I (mem_compl hx), surfaceSignedDist_of_notMem I hx,
      frontier_compl, neg_neg]

private lemma edist_frontier_add_le_of_mem_of_notMem {P : Set M} {x z : M} (hx : x ∈ P)
    (hz : z ∉ P) : (⨅ y ∈ frontier P, Manifold.riemannianEDist I x y) +
      (⨅ y ∈ frontier P, Manifold.riemannianEDist I z y) ≤ Manifold.riemannianEDist I x z := by
  refine le_of_forall_gt fun r hr ↦ ?_
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hhit : ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ frontier P := by
    by_contra hno
    have hcov : Icc (0 : ℝ) 1 ⊆ γ ⁻¹' interior P ∪ γ ⁻¹' (closure P)ᶜ := fun t ht ↦ by
      by_cases hcl : γ t ∈ closure P
      · exact Or.inl (by by_contra hi; exact hno ⟨t, ht, hcl, hi⟩)
      · exact Or.inr hcl
    obtain ⟨t, -, htU, htV⟩ := isPreconnected_Icc _ _ (isOpen_interior.preimage hγ.continuous)
      (isClosed_closure.isOpen_compl.preimage hγ.continuous) hcov
      ⟨0, ⟨le_rfl, zero_le_one⟩, by
        change γ 0 ∈ interior P; by_contra hi
        exact hno ⟨0, ⟨le_rfl, zero_le_one⟩, subset_closure (hγ0.symm ▸ hx), hi⟩⟩
      ⟨1, ⟨zero_le_one, le_rfl⟩,
        fun hcl ↦ hno ⟨1, ⟨zero_le_one, le_rfl⟩, hcl, fun hi ↦ hz (hγ1 ▸ interior_subset hi)⟩⟩
    exact htV (interior_subset_closure htU)
  obtain ⟨t₀, ht₀, hγt₀⟩ := hhit
  exact ((add_le_add ((biInf_le _ hγt₀).trans (Manifold.riemannianEDist_le_pathELength
      hγ.contMDiffOn hγ0 rfl ht₀.1)) ((biInf_le _ hγt₀).trans (Manifold.riemannianEDist_comm
      |>.trans_le (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn rfl hγ1 ht₀.2))))
    |>.trans_eq (Manifold.pathELength_add ht₀.1 ht₀.2)).trans_lt hlen

section ConnectedManifold
variable [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
/-- Curve-length upper bound `geodesicDist I x y ≤ (Manifold.pathELength I γ 0 1).toReal`. -/
theorem geodesicDist_le_pathELength {γ : ℝ → M} {x y : M} (hγ : CMDiff[Icc 0 1] 1 γ)
    (hx : γ 0 = x) (hy : γ 1 = y) :
    geodesicDist I x y ≤ (Manifold.pathELength I γ 0 1).toReal := by
  obtain ⟨η, hη, -, -, hlen, -, -, -⟩ :=
    TauCeti.Manifold.exists_contMDiff_pathELength_eq (I := I) (n := (1 : ℕ∞)) hγ one_ne_zero
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (((contMDiffOn_univ.mpr
    hη).continuousOn_norm_mfderiv le_rfl isOpen_univ (1 : ℝ)).mono (subset_univ (Icc 0 1)))
  refine ENNReal.toReal_mono ?_
    (Manifold.riemannianEDist_le_pathELength hγ hx hy zero_le_one)
  rw [← hlen, Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  refine ne_of_lt ((MeasureTheory.setLIntegral_mono' measurableSet_Icc
    (g := fun _ ↦ ENNReal.ofReal C) fun t ht ↦ ?_).trans_lt (by simp))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((Real.le_norm_self _).trans (hC t ht))

variable [PreconnectedSpace M]
/-- Triangle inequality for `geodesicDist I` on a preconnected `C¹` Riemannian manifold. -/
theorem geodesicDist_triangle (x y z : M) :
    geodesicDist I x z ≤ geodesicDist I x y + geodesicDist I y z := by
  have hxy := TauCeti.Manifold.riemannianEDist_ne_top I x y
  have hyz := TauCeti.Manifold.riemannianEDist_ne_top I y z
  rw [geodesicDist_def, geodesicDist_def, geodesicDist_def, ← ENNReal.toReal_add hxy hyz]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) Manifold.riemannianEDist_triangle
/-- `geodesicInfDist I A` is `1`-Lipschitz under `geodesicDist I` when `A.Nonempty`. -/
theorem abs_geodesicInfDist_sub_le {A : Set M} (hA : A.Nonempty) (x z : M) :
    |geodesicInfDist I A x - geodesicInfDist I A z| ≤ geodesicDist I x z := by
  suffices hle : ∀ u v : M, geodesicInfDist I A u - geodesicInfDist I A v ≤ geodesicDist I u v by
    rw [abs_sub_le_iff]; exact ⟨hle x z, geodesicDist_comm I z x ▸ hle z x⟩
  intro u v; obtain ⟨y₀, hy₀⟩ := hA
  have hfin_v : (⨅ y ∈ A, Manifold.riemannianEDist I v y) ≠ ⊤ :=
    ne_of_lt ((biInf_le _ hy₀).trans_lt (TauCeti.Manifold.riemannianEDist_lt_top I v y₀))
  have huv := TauCeti.Manifold.riemannianEDist_ne_top I u v
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨huv, hfin_v⟩)
    (le_of_forall_gt fun r hr ↦ by
      obtain ⟨a, ha, b, hb, hab⟩ := ENNReal.exists_add_lt_of_add_lt hr
      simp only [iInf_lt_iff, exists_prop] at hb; obtain ⟨y, hyA, hyb⟩ := hb
      exact ((biInf_le _ hyA).trans (Manifold.riemannianEDist_triangle (y := v))).trans_lt
        ((ENNReal.add_lt_add ha hyb).trans hab))
  rw [ENNReal.toReal_add huv hfin_v] at hreal
  dsimp only [geodesicInfDist, geodesicDist]; linarith
/-- `surfaceSignedDist I P` is `1`-Lipschitz under `geodesicDist I` when
`(frontier P).Nonempty`. -/
theorem abs_surfaceSignedDist_sub_le {P : Set M} (hne : (frontier P).Nonempty) (x z : M) :
    |surfaceSignedDist I P x - surfaceSignedDist I P z| ≤ geodesicDist I x z := by
  have hcross {u v : M} (hu : u ∈ P) (hv : v ∉ P) :
      |surfaceSignedDist I P u - surfaceSignedDist I P v| ≤ geodesicDist I u v := by
    rw [surfaceSignedDist_of_mem I hu, surfaceSignedDist_of_notMem I hv, sub_neg_eq_add,
      abs_of_nonneg (add_nonneg (geodesicInfDist_nonneg I _ _) (geodesicInfDist_nonneg I _ _))]
    have hed := edist_frontier_add_le_of_mem_of_notMem I hu hv
    have hfin := TauCeti.Manifold.riemannianEDist_ne_top I u v
    have hsum := ne_of_lt (hed.trans_lt (lt_top_iff_ne_top.mpr hfin))
    simpa only [geodesicInfDist, geodesicDist, ENNReal.toReal_add (ENNReal.add_ne_top.mp hsum).1
      (ENNReal.add_ne_top.mp hsum).2] using ENNReal.toReal_mono hfin hed
  by_cases hx : x ∈ P <;> by_cases hz : z ∈ P
  · rw [surfaceSignedDist_of_mem I hx, surfaceSignedDist_of_mem I hz]
    exact abs_geodesicInfDist_sub_le I hne x z
  · exact hcross hx hz
  · rw [abs_sub_comm, geodesicDist_comm]; exact hcross hz hx
  · rw [surfaceSignedDist_of_notMem I hx, surfaceSignedDist_of_notMem I hz, neg_sub_neg,
      abs_sub_comm]; exact abs_geodesicInfDist_sub_le I hne x z

section T3Manifold
variable [T3Space M]
/-- On a preconnected `T₃` `C¹` Riemannian manifold, `geodesicInfDist I A x = 0` for nonempty `A`
if and only if `x ∈ closure A`. -/
theorem geodesicInfDist_eq_zero_iff_mem_closure {A : Set M} (hA : A.Nonempty) {x : M} :
    geodesicInfDist I A x = 0 ↔ x ∈ closure A := by
  let _ : MetricSpace M := TauCeti.MetricSpace.ofRiemannianMetric I M
  exact (Metric.mem_closure_iff_infDist_zero hA).symm
/-- On a preconnected `T₃` `C¹` Riemannian manifold, when `(frontier P).Nonempty`,
`surfaceSignedDist I P x = 0` holds if and only if `x ∈ frontier P`. -/
theorem surfaceSignedDist_eq_zero_iff_mem_frontier {P : Set M} (hP : (frontier P).Nonempty)
    {x : M} : surfaceSignedDist I P x = 0 ↔ x ∈ frontier P := by
  refine ⟨fun h0 ↦ ?_, surfaceSignedDist_eq_zero_of_mem_frontier I⟩
  have hinf : geodesicInfDist I (frontier P) x = 0 := by
    by_cases hx : x ∈ P
    · rwa [surfaceSignedDist_of_mem I hx] at h0
    · exact neg_eq_zero.mp (surfaceSignedDist_of_notMem I hx ▸ h0)
  exact (isClosed_frontier (s := P)).closure_eq ▸
    (geodesicInfDist_eq_zero_iff_mem_closure I hP).mp hinf
/-- On a preconnected `T₃` `C¹` Riemannian manifold, when `(frontier P).Nonempty`,
`0 < surfaceSignedDist I P x` holds if and only if `x ∈ interior P`. -/
theorem surfaceSignedDist_pos_iff_mem_interior {P : Set M} (hP : (frontier P).Nonempty) {x : M} :
    0 < surfaceSignedDist I P x ↔ x ∈ interior P :=
  ⟨fun h ↦ (frontier_nonempty_and_mem_interior_of_signedDist_pos I h).2, fun hxi ↦
    lt_of_le_of_ne (surfaceSignedDist_nonneg_of_mem I (interior_subset hxi))
      (fun h0 ↦ ((surfaceSignedDist_eq_zero_iff_mem_frontier I hP).mp h0.symm).2 hxi)⟩
/-- On a preconnected `T₃` `C¹` Riemannian manifold, when `(frontier P).Nonempty`,
`zeroLevelInterface S (surfaceSignedDist I P)` equals `S ∩ frontier P`. -/
theorem zeroLevelInterface_surfaceSignedDist_eq (S : Set M) {P : Set M}
    (hP : (frontier P).Nonempty) :
    zeroLevelInterface S (surfaceSignedDist I P) = S ∩ frontier P := by
  ext x
  rw [mem_zeroLevelInterface, mem_inter_iff, surfaceSignedDist_eq_zero_iff_mem_frontier I hP]
end T3Manifold
end ConnectedManifold

/-! ### Phase-guarded SDVF weight and Surface SDVF -/
/-- Phase-level SDVF weight guarding empty and full phases where `frontier P = ∅`: equals
`sdvfWeight ε (surfaceSignedDist I P x)` when `(frontier P).Nonempty`, and falls back to the
exact phase indicator (`1` on `P`, `0` outside `P`) when `frontier P = ∅`. -/
def phaseSDVFWeight (ε : ℝ) (P : Set M) (x : M) : ℝ := by
  classical exact if (frontier P).Nonempty then sdvfWeight ε (surfaceSignedDist I P x)
    else if x ∈ P then 1 else 0
/-- Definitional unfolding of `phaseSDVFWeight`. -/
theorem phaseSDVFWeight_def (ε : ℝ) (P : Set M) (x : M) : phaseSDVFWeight I ε P x = by
    classical exact if (frontier P).Nonempty then sdvfWeight ε (surfaceSignedDist I P x)
      else if x ∈ P then 1 else 0 := by rfl
/-- An empty phase carries identically zero weight in `phaseSDVFWeight`. -/
@[simp] theorem phaseSDVFWeight_empty (ε : ℝ) (x : M) :
    phaseSDVFWeight I ε (∅ : Set M) x = 0 := by rw [phaseSDVFWeight_def]; simp
/-- The full-surface phase `Set.univ` carries identically unit weight in `phaseSDVFWeight`. -/
@[simp] theorem phaseSDVFWeight_univ (ε : ℝ) (x : M) :
    phaseSDVFWeight I ε (Set.univ : Set M) x = 1 := by rw [phaseSDVFWeight_def]; simp
/-- Whenever `(frontier P).Nonempty`, `phaseSDVFWeight I ε P x` coincides with
`sdvfWeight ε (surfaceSignedDist I P x)`. -/
theorem phaseSDVFWeight_of_frontier_nonempty (ε : ℝ) {P : Set M} (hP : (frontier P).Nonempty)
    (x : M) : phaseSDVFWeight I ε P x = sdvfWeight ε (surfaceSignedDist I P x) := by
  rw [phaseSDVFWeight_def]; simp only [hP, ↓reduceIte]
/-- Unconditional complement identity `phaseSDVFWeight I ε Pᶜ x = 1 - phaseSDVFWeight I ε P x`
for every `P : Set M` (including `∅` and `Set.univ`) when `0 < ε`. -/
theorem phaseSDVFWeight_compl {ε : ℝ} (hε : 0 < ε) (P : Set M) (x : M) :
    phaseSDVFWeight I ε Pᶜ x = 1 - phaseSDVFWeight I ε P x := by
  rw [phaseSDVFWeight_def, phaseSDVFWeight_def, frontier_compl]
  by_cases hP : (frontier P).Nonempty
  · simp only [hP, ↓reduceIte, surfaceSignedDist_compl, sdvfWeight_neg hε]
  · simp only [hP, ↓reduceIte]; by_cases hx : x ∈ P <;> simp [hx]
/-- Outside `interior P`, `phaseSDVFWeight I ε P x ≤ 1 / 2` for every `P : Set M` and `0 < ε`
(including `P = ∅`, where `phaseSDVFWeight I ε ∅ x = 0`). -/
theorem phaseSDVFWeight_le_half_of_notMem_interior {ε : ℝ} (hε : 0 < ε) {P : Set M} {x : M}
    (hx : x ∉ interior P) : phaseSDVFWeight I ε P x ≤ 1 / 2 := by
  rw [phaseSDVFWeight_def]
  by_cases hP : (frontier P).Nonempty
  · simp only [hP, ↓reduceIte]
    have hd : surfaceSignedDist I P x ≤ 0 := by
      by_cases hxP : x ∈ P
      · exact (surfaceSignedDist_eq_zero_of_mem_frontier I ⟨subset_closure hxP, hx⟩).le
      · exact surfaceSignedDist_nonpos_of_notMem I hxP
    refine (monotone_sdvfWeight hε hd).trans_eq ?_
    simp only [sdvfWeight_apply, show ¬ ε / 2 ≤ 0 by linarith, show -ε / 2 < 0 by linarith,
      ↓reduceIte]; field_simp; ring
  · have hxP : x ∉ P := fun hm ↦ hP ⟨x, subset_closure hm, hx⟩
    simp only [hP, hxP, ↓reduceIte]; norm_num

section SDVFModule
variable {K : ℕ} {V : Type*} [AddCommMonoid V] [Module ℝ V]
/-- Surface signed distance vector field encoding `P : Fin K → Set M` via `p : Fin K → V` with
phase-guarded weights `phaseSDVFWeight I ε (P i) x`. -/
def surfaceSDVF (ε : ℝ) (p : Fin K → V) (P : Fin K → Set M) (x : M) : V :=
  ∑ i, phaseSDVFWeight I ε (P i) x • p i
/-- Definitional unfolding of `surfaceSDVF`. -/
theorem surfaceSDVF_def (ε : ℝ) (p : Fin K → V) (P : Fin K → Set M) (x : M) :
    surfaceSDVF I ε p P x = ∑ i, phaseSDVFWeight I ε (P i) x • p i := by rfl
/-- Pointwise evaluation of `surfaceSDVF`. -/
@[simp] theorem surfaceSDVF_apply (ε : ℝ) (p : Fin K → V) (P : Fin K → Set M) (x : M) :
    surfaceSDVF I ε p P x = ∑ i, phaseSDVFWeight I ε (P i) x • p i := by rfl
/-- Exact indicator-sum decomposition of `surfaceSDVF` into deep-interior and transition terms
when every phase has a nonempty interface boundary (`∀ i, (frontier (P i)).Nonempty`). -/
theorem surfaceSDVF_eq_sum_indicator (ε : ℝ) (p : Fin K → V) {P : Fin K → Set M}
    (hbdry : ∀ i, (frontier (P i)).Nonempty) (x : M) :
    surfaceSDVF I ε p P x = ∑ i : Fin K,
      (Set.indicator {y : M | ε / 2 ≤ surfaceSignedDist I (P i) y} (fun _ ↦ p i) x +
        Set.indicator {y : M | -ε / 2 < surfaceSignedDist I (P i) y ∧
          surfaceSignedDist I (P i) y < ε / 2}
          (fun y ↦ ((1 / ε) * (ε / 2 + surfaceSignedDist I (P i) y)) • p i) x) := by
  rw [surfaceSDVF_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [phaseSDVFWeight_of_frontier_nonempty I ε (hbdry i) x, sdvfWeight_apply]
  let d := surfaceSignedDist I (P i)
  let S₁ : Set M := {y | ε / 2 ≤ d y}
  let S₂ : Set M := {y | -ε / 2 < d y ∧ d y < ε / 2}
  by_cases h1 : ε / 2 ≤ d x
  · rw [indicator_of_mem (h1 : x ∈ S₁), indicator_of_notMem (fun hm : x ∈ S₂ ↦
      not_lt_of_ge h1 hm.2)]; simp [d, h1]
  · rw [indicator_of_notMem (h1 : x ∉ S₁)]; by_cases h2 : -ε / 2 < d x
    · rw [indicator_of_mem (⟨h2, lt_of_not_ge h1⟩ : x ∈ S₂)]; simp [d, h1, h2, inv_mul_eq_div]
    · rw [indicator_of_notMem (fun hm : x ∈ S₂ ↦ h2 hm.1)]; simp [d, h1, h2]
/-- Deep inside phase `i` (`ε / 2 ≤ surfaceSignedDist I (P i) x` or `P i = Set.univ`), when every
other phase `j ≠ i` is either empty or satisfies `surfaceSignedDist I (P j) x ≤ -ε / 2`,
`surfaceSDVF I ε p P x` evaluates to `p i`. -/
theorem surfaceSDVF_eq_vertex_of_deepInterior {ε : ℝ} (hε : 0 < ε) (p : Fin K → V)
    (P : Fin K → Set M) {i : Fin K} {x : M}
    (hi : ε / 2 ≤ surfaceSignedDist I (P i) x ∨ P i = Set.univ)
    (hj : ∀ j, j ≠ i → P j = ∅ ∨ surfaceSignedDist I (P j) x ≤ -ε / 2) :
    surfaceSDVF I ε p P x = p i := by
  rw [surfaceSDVF_apply, Finset.sum_eq_single i]
  · rcases hi with hi | hPi
    · have hne := (frontier_nonempty_and_mem_interior_of_signedDist_pos I
        (by linarith : 0 < surfaceSignedDist I (P i) x)).1
      rw [phaseSDVFWeight_of_frontier_nonempty I ε hne x, sdvfWeight_apply]
      simp only [hi, ↓reduceIte, one_smul]
    · rw [hPi, phaseSDVFWeight_univ, one_smul]
  · intro j _ hji; rcases hj j hji with hPj | hjle
    · rw [hPj, phaseSDVFWeight_empty, zero_smul]
    · have hne : (frontier (P j)).Nonempty := by
        have hpos : 0 < surfaceSignedDist I (P j)ᶜ x := by rw [surfaceSignedDist_compl]; linarith
        exact frontier_compl (P j) ▸
          (frontier_nonempty_and_mem_interior_of_signedDist_pos I hpos).1
      rw [phaseSDVFWeight_of_frontier_nonempty I ε hne x, sdvfWeight_apply]
      simp only [show ¬ ε / 2 ≤ surfaceSignedDist I (P j) x by linarith,
        show ¬ -ε / 2 < surfaceSignedDist I (P j) x by linarith, ↓reduceIte, zero_smul]
  · exact fun hi_not ↦ absurd (Finset.mem_univ i) hi_not
end SDVFModule

section SimplexInnerSDVF
variable {K : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Pairwise projection difference identity for `surfaceSDVF` with a regular spherical `K`-simplex
(`2 ≤ K`), valid unconditionally for all `P : Fin K → Set M` (including empty or full phases). -/
theorem inner_surfaceSDVF_sub_eq (ε : ℝ) (hK : 2 ≤ K) {p : Fin K → V}
    (hp : InnerProductGeometry.IsRegularSphericalSimplex p) (P : Fin K → Set M) (x : M)
    (i j : Fin K) : ⟪surfaceSDVF I ε p P x, p i - p j⟫_ℝ = ((K : ℝ) / ((K : ℝ) - 1)) *
      (phaseSDVFWeight I ε (P i) x - phaseSDVFWeight I ε (P j) x) := by
  by_cases hij : i = j
  · subst hij; simp
  have hji : j ≠ i := Ne.symm hij
  obtain ⟨hunit, hoff⟩ := InnerProductGeometry.isRegularSphericalSimplex_iff.mp hp
  have hm1 : (K : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  rw [surfaceSDVF_apply, sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩),
    Finset.sum_eq_zero fun k hk ↦ by rw [real_inner_smul_left, inner_sub_right,
      hoff k i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),
      hoff k j (Finset.ne_of_mem_erase hk), sub_self, mul_zero]]
  rw [add_zero, real_inner_smul_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hunit i, hunit j, one_pow,
    hoff i j hij, hoff j i hji, Fintype.card_fin]; field_simp; ring
/-- Strict dominance of vertex `p i` whenever `0 < surfaceSignedDist I (P i) x` or
`P i = Set.univ` and `x ∉ interior (P j)` for all `j ≠ i` (including `P j = ∅`). -/
theorem inner_surfaceSDVF_lt_of_signedDist_pos {ε : ℝ} (hε : 0 < ε) (hK : 2 ≤ K) {p : Fin K → V}
    (hp : InnerProductGeometry.IsRegularSphericalSimplex p) {P : Fin K → Set M} {i : Fin K}
    {x : M} (hi : 0 < surfaceSignedDist I (P i) x ∨ P i = Set.univ)
    (hj : ∀ j, j ≠ i → x ∉ interior (P j)) {j : Fin K} (hji : j ≠ i) :
    ⟪surfaceSDVF I ε p P x, p j⟫_ℝ < ⟪surfaceSDVF I ε p P x, p i⟫_ℝ := by
  have hdiff := inner_surfaceSDVF_sub_eq I ε hK hp P x i j; rw [inner_sub_right] at hdiff
  have hK_pos : 0 < (K : ℝ) / ((K : ℝ) - 1) := div_pos (by positivity [show 0 < K by omega])
    (by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK])
  have hwj : phaseSDVFWeight I ε (P j) x ≤ 1 / 2 :=
    phaseSDVFWeight_le_half_of_notMem_interior I hε (hj j hji)
  have hwi : 1 / 2 < phaseSDVFWeight I ε (P i) x := by
    rcases hi with hi | hPi
    · rw [phaseSDVFWeight_of_frontier_nonempty I ε
        (frontier_nonempty_and_mem_interior_of_signedDist_pos I hi).1 x, sdvfWeight_apply]
      split_ifs <;> [norm_num; (rw [lt_div_iff₀ hε]; linarith); linarith]
    · rw [hPi, phaseSDVFWeight_univ]; norm_num
  linarith [mul_pos hK_pos (show 0 < phaseSDVFWeight I ε (P i) x -
    phaseSDVFWeight I ε (P j) x by linarith)]
/-- `reconstructPhase p (surfaceSDVF I ε p P)` uniquely recovers phase `i` whenever
`0 < surfaceSignedDist I (P i) x` or `P i = Set.univ` and `x ∉ interior (P j)` for all `j ≠ i`
(including when some `P j = ∅`). -/
theorem mem_reconstructPhase_surfaceSDVF {ε : ℝ} (hε : 0 < ε) (hK : 2 ≤ K) {p : Fin K → V}
    (hp : InnerProductGeometry.IsRegularSphericalSimplex p) {P : Fin K → Set M} {i : Fin K}
    {x : M} (hi : 0 < surfaceSignedDist I (P i) x ∨ P i = Set.univ)
    (hj : ∀ j, j ≠ i → x ∉ interior (P j)) :
    x ∈ reconstructPhase p (surfaceSDVF I ε p P) i ∧
      ∀ j, j ≠ i → x ∉ reconstructPhase p (surfaceSDVF I ε p P) j :=
  ⟨fun j ↦ if hji : j = i then hji ▸ le_rfl
    else (inner_surfaceSDVF_lt_of_signedDist_pos I hε hK hp hi hj hji).le,
   fun _ hji hmem ↦
    not_le_of_gt (inner_surfaceSDVF_lt_of_signedDist_pos I hε hK hp hi hj hji) (hmem i)⟩
end SimplexInnerSDVF
end ManifoldOperators
end Papers.arxiv_2409_03139
