module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José M. Isidro, Claudio F. Paganini,
   Alessandro Pesci, "Gravitation as a Statistical Theory on the Light Cone", arXiv:2407.13317
   (v1), https://arxiv.org/abs/2407.13317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.LightConeBundle
public import PaperLib.Geometry.Lorentzian.LorentzTetrad
public import PaperLib.Geometry.PseudoRiemannian.Geodesic

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel

/-!
# Light Cone Bundle, Celestial Sphere Bundle, and Tetrad Geometry

Formalization of Section 2 of Isidro, Paganini, and Pesci,
*Gravitation as a Statistical Theory on the Light Cone* (`arXiv:2407.13317v1`), reusing
`PaperLib.Geometry.Lorentzian.LightConeBundle`,
`PaperLib.Geometry.Lorentzian.LorentzTetrad`,
`PaperLib.Geometry.PseudoRiemannian.Geodesic`, and `TauCeti`'s nondegenerate covariant
derivative and Levi-Civita infrastructure.

## Source correspondence

* `main.tex` (`\label{sec:setup}`, Section 2):
  - Eq. `(2.1)`: `IsNullGeodesic`, `isNullGeodesic_def`, `isNullGeodesic_iff`,
    `isNullGeodesic_of_mem`, `minkowskiStraightLine_isGeodesic`, `minkowskiNullGeodesic_isNull`
    (reusing `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsPseudoGeodesicCurveOn`).
  - Definition 2.1, Eq. `(2.2)` & Bruce (2022) submanifold theorem: `PLCB`, `plcbSet`,
    `PLCBFiber`, `plcbFiberSet`, `surjective_mfderiv_nullQuadraticForm_of_mem_plcbSet`,
    `isRegularPoint_nullQuadraticForm_of_mem_plcbSet`, `isEmbeddedSubmanifold_plcbSet`.
  - Eq. `(2.3)` (`\eqref{eq:nullvectors}`): `spacetime_finrank_eq`, `tetradNullVector`,
    `apply_tetradNullVector_self`, `mem_plcbFiberSet_tetradNullVector_iff`,
    `existsUnique_tetradNullVector_of_mem_plcbFiberSet`, `plcbFiberTetradHomeomorph`.
  - Definition 2.2, Eq. `(2.4)` & Bruce (2022) submanifold theorem: `PCSB`, `pcsbSet`,
    `PCSBFiber`, `pcsbFiberSet`, `isRegularValue_pcsbConstraint`,
    `isEmbeddedSubmanifold_pcsbSet`, `pcsbSetOfPastTimelike`.
  - Corollary 2.3, Eq. `(2.5)`: `plcbGlobalFactorization`, `plcbFiberFactorization`.
  - Four-dimensional Minkowski realization: `minkowskiSpacetime_isLorentzian`,
    `minkowskiPLCB_nonempty`, `minkowskiPCSB_nonempty`, `minkowskiStraightLine_isGeodesic`,
    `minkowskiNullGeodesic_isNull`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Bundle CovariantDerivative Filter LorentzianGeometry Metric Set TauCeti TauCeti.Manifold
  Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2407_13317

/-! ### 1. Null Geodesics -/

section NullGeodesics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A curve `γ : ℝ → M` is a **null geodesic** on `s` for `g` if it is a pseudo-Riemannian
geodesic of `g`'s Levi-Civita connection (`g.IsPseudoGeodesicCurveOn γ s`) whose velocity vector
satisfies `g(γ', γ') = 0` everywhere on `s`. -/
structure IsNullGeodesic (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) : Prop where
  /-- `γ` is a pseudo-Riemannian geodesic of `g` on `s`. -/
  isPseudoGeodesicCurveOn : g.IsPseudoGeodesicCurveOn γ s
  /-- The velocity vector of `γ` is null everywhere on `s`. -/
  null_velocity : ∀ t ∈ s,
    g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 0

theorem isNullGeodesic_def (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) :
    IsNullGeodesic g γ s ↔
      g.IsPseudoGeodesicCurveOn γ s ∧
        ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 0 :=
  ⟨fun h ↦ ⟨h.isPseudoGeodesicCurveOn, h.null_velocity⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

@[simp, grind =]
theorem isNullGeodesic_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (γ : ℝ → M) (s : Set ℝ) :
    IsNullGeodesic g γ s ↔
      g.IsPseudoGeodesicCurveOn γ s ∧
        ∀ t ∈ s, g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) = 0 :=
  isNullGeodesic_def g γ s

/-- A pseudo-Riemannian geodesic of `g` on a preconnected set `s` whose velocity is null at
`t₀ ∈ s` is a null geodesic on `s` (by conservation of `g(γ', γ')` along Levi-Civita geodesics). -/
theorem isNullGeodesic_of_mem {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {γ : ℝ → M} {s : Set ℝ} (hγ : g.IsPseudoGeodesicCurveOn γ s) (hconn : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hnull : g (γ t₀) (curveVelocityWithin I γ s t₀) (curveVelocityWithin I γ s t₀) = 0) :
    IsNullGeodesic g γ s :=
  ⟨hγ, fun _ ht ↦ (hγ.apply_curveVelocityWithin_eq_of_isPreconnected hconn ht ht₀).trans hnull⟩

end NullGeodesics

section GeneralSpacetime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

/-! ### 2. Past Light Cone Bundle (PLCB) -/

/-- The **Past Light Cone Bundle** (PLCB) over `(M, g)` with time orientation `τ`. -/
abbrev PLCB (τ : TimeOrientation g) : Type _ := LorentzianGeometry.PastLightConeBundle τ

/-- The subset `{(x, v) ∈ TM | g_x(v, v) = 0 ∧ 0 < g_x(τ x, v)}` of `TangentBundle I M`. -/
def plcbSet (τ : TimeOrientation g) : Set (TangentBundle I M) :=
  LorentzianGeometry.pastLightConeBundle τ

/-- The fiber of the Past Light Cone Bundle at a point `x : M`. -/
abbrev PLCBFiber (τ : TimeOrientation g) (x : M) : Type _ :=
  LorentzianGeometry.PastLightConeFiber τ x

/-- The past light cone `{v ∈ T_x M | g_x(v, v) = 0 ∧ 0 < g_x(τ x) v}` at `x : M`. -/
def plcbFiberSet (τ : TimeOrientation g) (x : M) : Set (TangentSpace I x) :=
  LorentzianGeometry.pastLightCone τ x

@[simp, grind =]
theorem mem_plcbSet_iff (τ : TimeOrientation g) (p : TangentBundle I M) :
    p ∈ plcbSet τ ↔ g p.proj p.2 p.2 = 0 ∧ 0 < g p.proj (τ p.proj) p.2 := by
  simp [plcbSet]

@[simp, grind =]
theorem mem_plcbFiberSet_iff (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    v ∈ plcbFiberSet τ x ↔ g x v v = 0 ∧ 0 < g x (τ x) v := by
  simp [plcbFiberSet]

/-- Explicit non-vanishing characterization of membership in `plcbSet τ`. -/
theorem mem_plcbSet_iff_ne_zero (τ : TimeOrientation g) (p : TangentBundle I M) :
    p ∈ plcbSet τ ↔ g p.proj p.2 p.2 = 0 ∧ p.2 ≠ 0 ∧ 0 < g p.proj (τ p.proj) p.2 := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, _, hp⟩ ↦ (mem_plcbSet_iff τ p).2 ⟨h0, hp⟩⟩
  have hp := (mem_plcbSet_iff τ p).1 h
  exact ⟨hp.1, (IsPastLightlikeVector.ne_zero ((isPastLightlikeVector_iff _ _ _).2 hp)), hp.2⟩

/-- Explicit non-vanishing characterization of membership in `plcbFiberSet τ x`. -/
theorem mem_plcbFiberSet_iff_ne_zero (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    v ∈ plcbFiberSet τ x ↔ g x v v = 0 ∧ v ≠ 0 ∧ 0 < g x (τ x) v := by
  refine ⟨fun h ↦ ?_, fun ⟨h0, _, hp⟩ ↦ (mem_plcbFiberSet_iff τ x v).2 ⟨h0, hp⟩⟩
  have hv := (mem_plcbFiberSet_iff τ x v).1 h
  exact ⟨hv.1, (IsPastLightlikeVector.ne_zero ((isPastLightlikeVector_iff _ _ _).2 hv)), hv.2⟩

/-- The PLCB subset is the zero level set of `nullQuadraticForm g` inside
`pastHalfSpaceBundle τ`. -/
theorem plcbSet_eq_pastHalfSpaceBundle_inter (τ : TimeOrientation g) :
    plcbSet τ = pastHalfSpaceBundle τ ∩ (nullQuadraticForm g ⁻¹' {0}) := by
  ext p
  simp only [mem_plcbSet_iff, mem_inter_iff, mem_pastHalfSpaceBundle_iff, mem_preimage,
    mem_singleton_iff, nullQuadraticForm_def]
  exact and_comm

/-- At every point of `plcbSet τ`, `mfderiv I.tangent 𝓘(ℝ) (nullQuadraticForm g) p` is
surjective onto `ℝ`. -/
theorem surjective_mfderiv_nullQuadraticForm_of_mem_plcbSet (τ : TimeOrientation g)
    {p : TangentBundle I M} (hp : p ∈ plcbSet τ) :
    Function.Surjective (mfderiv I.tangent 𝓘(ℝ) (nullQuadraticForm g) p) :=
  surjective_mfderiv_nullQuadraticForm_of_mem_pastHalfSpaceBundle τ
    ((mem_pastHalfSpaceBundle_iff τ p).2 ((mem_plcbSet_iff τ p).1 hp).2)

/-- Every point of `plcbSet τ` is a regular point of `nullQuadraticForm g` in
`TangentBundle I M`. -/
theorem isRegularPoint_nullQuadraticForm_of_mem_plcbSet (τ : TimeOrientation g)
    {p : TangentBundle I M} (hp : p ∈ plcbSet τ) :
    IsRegularPoint I.tangent 𝓘(ℝ) (nullQuadraticForm g) p :=
  isRegularPoint_nullQuadraticForm_of_mem_pastHalfSpaceBundle τ
    ((mem_pastHalfSpaceBundle_iff τ p).2 ((mem_plcbSet_iff τ p).1 hp).2)

/-- **Bruce (2022) submanifold theorem for the PLCB**: on any finite-dimensional boundaryless
time-oriented spacetime `(M, g, τ)`, `plcbSet τ` is a smooth (`C^∞`) embedded submanifold of
`TangentBundle I M` of codimension `1` (dimension `2 * finrank ℝ E - 1`). -/
theorem isEmbeddedSubmanifold_plcbSet [FiniteDimensional ℝ E] [I.Boundaryless]
    (τ : TimeOrientation g) :
    Manifold.IsEmbeddedSubmanifold I.tangent ∞ (2 * Module.finrank ℝ E - 1) (plcbSet τ) :=
  isEmbeddedSubmanifold_pastLightConeBundle τ

/-! ### 3. Four-Dimensional Lorentzian Orthonormal Tetrad Parametrization -/

/-- A Lorentzian spacetime metric of signature `(3, 1)` forces `Module.finrank ℝ E = 4`. -/
theorem spacetime_finrank_eq (hg : IsLorentzianMetric 3 g) (x : M) : Module.finrank ℝ E = 4 :=
  finrank_eq_of_isLorentzianMetric hg x

/-- Every point of a four-dimensional time-oriented Lorentzian manifold admits a past-directed
orthonormal tetrad `(e₀, e₁, e₂, e₃)`. -/
theorem exists_lorentzTetrad [FiniteDimensional ℝ E] (hg : IsLorentzianMetric 3 g)
    (τ : TimeOrientation g) (x : M) : Nonempty (LorentzOrthonormalFrame g τ x 3) :=
  exists_lorentzOrthonormalFrame hg τ x

/-- The null vector `λ • (e₀ + k₁ e₁ + k₂ e₂ + k₃ e₃)` parametrized by `λ : ℝ` and
`k : EuclideanSpace ℝ (Fin 3)` in a four-dimensional Lorentzian orthonormal tetrad `F`. -/
def tetradNullVector {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (lam : ℝ) (k : EuclideanSpace ℝ (Fin 3)) : TangentSpace I x :=
  F.nullVector lam k

theorem tetradNullVector_def {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (lam : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    tetradNullVector F lam k = lam • (F.timelike + ∑ i : Fin 3, k i • F.spacelike i) := by rfl

/-- Explicit four-component expansion `λ • (e₀ + k₀ e₁ + k₁ e₂ + k₂ e₃)`. -/
theorem tetradNullVector_eq_components {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (lam : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    tetradNullVector F lam k =
      lam • (F.timelike + k 0 • F.spacelike 0 + k 1 • F.spacelike 1 + k 2 • F.spacelike 2) := by
  simp only [tetradNullVector_def, Fin.sum_univ_three, add_assoc]

/-- Quadratic norm formula `g_x(n, n) = λ² (‖k‖² - 1)` for `tetradNullVector F lam k`. -/
theorem apply_tetradNullVector_self {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (lam : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    g x (tetradNullVector F lam k) (tetradNullVector F lam k) = lam ^ 2 * (‖k‖ ^ 2 - 1) :=
  F.apply_nullVector_self lam k

/-- For any unit vector `k ∈ Metric.sphere 0 1`, `tetradNullVector F lam k` is null. -/
theorem apply_tetradNullVector_self_eq_zero {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (lam : ℝ) {k : EuclideanSpace ℝ (Fin 3)}
    (hk : k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    g x (tetradNullVector F lam k) (tetradNullVector F lam k) = 0 := by
  rw [apply_tetradNullVector_self, mem_sphere_zero_iff_norm.1 hk, one_pow, sub_self, mul_zero]

/-- For `0 < λ` and `k ∈ Metric.sphere 0 1`, `tetradNullVector F lam k` is past-pointing
lightlike. -/
theorem isPastLightlikeVector_tetradNullVector [FiniteDimensional ℝ E]
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {lam : ℝ} (hlam : 0 < lam)
    {k : EuclideanSpace ℝ (Fin 3)} (hk : k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsPastLightlikeVector τ x (tetradNullVector F lam k) :=
  F.isPastLightlikeVector_nullVector hg hlam hk

/-- Characterization of past-lightlike tetrad vectors: `tetradNullVector F lam k` lies in
`plcbFiberSet τ x` iff `0 < λ` and `k ∈ Metric.sphere 0 1`. -/
theorem mem_plcbFiberSet_tetradNullVector_iff [FiniteDimensional ℝ E]
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (lam : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    tetradNullVector F lam k ∈ plcbFiberSet τ x ↔
      0 < lam ∧ k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hlam, hk⟩ ↦
    (mem_plcbFiberSet_iff τ x _).2
      ((isPastLightlikeVector_iff τ x _).1 (F.isPastLightlikeVector_nullVector hg hlam hk))⟩
  have hv := (mem_plcbFiberSet_iff τ x _).1 h
  have hne : lam ≠ 0 := by
    rintro rfl
    have h0 : tetradNullVector F 0 k = 0 := by simp [tetradNullVector_def]
    have hlt := hv.2
    rw [h0, map_zero] at hlt
    exact lt_irrefl 0 hlt
  have hsq : lam ^ 2 * (‖k‖ ^ 2 - 1) = 0 := by
    rw [← apply_tetradNullVector_self F lam k]; exact hv.1
  have hnorm_sq : ‖k‖ ^ 2 - 1 = 0 := (mul_eq_zero.1 hsq).resolve_left (pow_ne_zero 2 hne)
  have hnorm : ‖k‖ = 1 := by
    have hprod : (‖k‖ - 1) * (‖k‖ + 1) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 hprod).resolve_right (by linarith [norm_nonneg k]))
  have hk : k ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    mem_sphere_zero_iff_norm.2 hnorm
  have hu : 0 < g x (τ x) (tetradNullVector F 1 k) :=
    ((isPastLightlikeVector_iff τ x _).1 (F.isPastLightlikeVector_nullVector hg zero_lt_one hk)).2
  have hsmul : tetradNullVector F lam k = lam • tetradNullVector F 1 k := by
    simp only [tetradNullVector_def, one_smul]
  have hpos : 0 < lam * g x (τ x) (tetradNullVector F 1 k) := by
    have hlt := hv.2; rwa [hsmul, map_smul, smul_eq_mul] at hlt
  exact ⟨pos_of_mul_pos_left hpos hu.le, hk⟩

/-- Norm form of the past-lightlike tetrad characterization: `tetradNullVector F lam k` lies
in `plcbFiberSet τ x` iff `0 < λ` and `‖k‖ = 1`. -/
theorem mem_plcbFiberSet_tetradNullVector_iff_norm [FiniteDimensional ℝ E]
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (lam : ℝ) (k : EuclideanSpace ℝ (Fin 3)) :
    tetradNullVector F lam k ∈ plcbFiberSet τ x ↔ 0 < lam ∧ ‖k‖ = 1 := by
  rw [mem_plcbFiberSet_tetradNullVector_iff F hg, mem_sphere_zero_iff_norm]

/-- Injectivity of `tetradNullVector F` for nonzero `λ`. -/
theorem tetradNullVector_eq_iff {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0)
    (k₁ k₂ : EuclideanSpace ℝ (Fin 3)) :
    tetradNullVector F lam₁ k₁ = tetradNullVector F lam₂ k₂ ↔ lam₁ = lam₂ ∧ k₁ = k₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have htime : lam₁ = lam₂ := by
    have h0 := congrArg (g x F.timelike) h
    simp only [tetradNullVector_def] at h0
    have h0' : g x F.timelike (F.nullVector lam₁ k₁) = g x F.timelike (F.nullVector lam₂ k₂) := h0
    simp only [F.apply_timelike_nullVector] at h0'
    linarith
  subst htime
  refine ⟨rfl, ?_⟩
  ext i
  have hi : g x (F.spacelike i) (F.nullVector lam₁ k₁) =
      g x (F.spacelike i) (F.nullVector lam₁ k₂) := congrArg (g x (F.spacelike i)) h
  simp only [F.apply_spacelike_nullVector] at hi
  exact mul_left_cancel₀ hlam₁ hi

/-- **Unique tetrad representation of past-lightlike vectors**: every `v ∈ plcbFiberSet τ x`
admits a unique representation `v = tetradNullVector F q.1.1 q.2.1` on `ℝ>0 × S²`. -/
theorem existsUnique_tetradNullVector_of_mem_plcbFiberSet [FiniteDimensional ℝ E]
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) {v : TangentSpace I x} (hv : v ∈ plcbFiberSet τ x) :
    ∃! q : Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      v = tetradNullVector F q.1.1 q.2.1 := by
  have hv' : IsPastLightlikeVector τ x v :=
    (isPastLightlikeVector_iff τ x v).2 ((mem_plcbFiberSet_iff τ x v).1 hv)
  obtain ⟨hlam, hk, hveq⟩ := F.eq_nullVector_of_isPastLightlikeVector hg hv'
  refine ⟨⟨⟨-g x F.timelike v, hlam⟩, ⟨_, hk⟩⟩, hveq, fun q hq ↦ ?_⟩
  rcases q with ⟨⟨lam', hlam'⟩, ⟨k', hk'⟩⟩
  have hpair := (tetradNullVector_eq_iff F hlam.ne' _ k').1 (hveq.symm.trans hq)
  ext
  · exact hpair.1.symm
  · exact congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u _) hpair.2.symm

/-- Explicit fiberwise tetrad homeomorphism `ℝ>0 × S² ≃ₜ PLCBFiber τ x`. -/
def plcbFiberTetradHomeomorph [FiniteDimensional ℝ E] {τ : TimeOrientation g} {x : M}
    (F : LorentzOrthonormalFrame g τ x 3) (hg : IsLorentzianMetric 3 g) :
    (Set.Ioi (0 : ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₜ PLCBFiber τ x :=
  F.tetradHomeomorph hg

@[simp]
theorem plcbFiberTetradHomeomorph_apply [FiniteDimensional ℝ E]
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g)
    (lam : Set.Ioi (0 : ℝ)) (k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (plcbFiberTetradHomeomorph F hg (lam, k)).val = tetradNullVector F lam.1 k.1 := by rfl

@[simp]
theorem plcbFiberTetradHomeomorph_symm_apply_fst [FiniteDimensional ℝ E]
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (v : PLCBFiber τ x) :
    ((plcbFiberTetradHomeomorph F hg).symm v).1.1 = -g x F.timelike v.val := by rfl

@[simp]
theorem plcbFiberTetradHomeomorph_symm_apply_snd [FiniteDimensional ℝ E]
    {τ : TimeOrientation g} {x : M} (F : LorentzOrthonormalFrame g τ x 3)
    (hg : IsLorentzianMetric 3 g) (v : PLCBFiber τ x) (i : Fin 3) :
    (((plcbFiberTetradHomeomorph F hg).symm v).2.1 : EuclideanSpace ℝ (Fin 3)) i =
      g x (F.spacelike i) v.val / (-g x F.timelike v.val) := by rfl

/-! ### 4. Past Celestial Sphere Bundle (PCSB) -/

/-- The **Past Celestial Sphere Bundle** (PCSB) over `(M, g)` with time orientation `τ`. -/
abbrev PCSB (τ : TimeOrientation g) : Type _ := LorentzianGeometry.PastCelestialSphereBundle τ

/-- The subset `{(x, v) ∈ TM | g_x(v, v) = 0 ∧ g_x(τ x, v) = 1}` of `TangentBundle I M`. -/
def pcsbSet (τ : TimeOrientation g) : Set (TangentBundle I M) :=
  LorentzianGeometry.pastCelestialSphereBundle τ

/-- The fiber of the Past Celestial Sphere Bundle at `x : M`. -/
abbrev PCSBFiber (τ : TimeOrientation g) (x : M) : Type _ :=
  LorentzianGeometry.PastCelestialSphereFiber τ x

/-- The past celestial sphere `{v ∈ T_x M | g_x(v, v) = 0 ∧ g_x(τ x, v) = 1}` at `x : M`. -/
def pcsbFiberSet (τ : TimeOrientation g) (x : M) : Set (TangentSpace I x) :=
  LorentzianGeometry.pastCelestialSphere τ x

@[simp, grind =]
theorem mem_pcsbSet_iff (τ : TimeOrientation g) (p : TangentBundle I M) :
    p ∈ pcsbSet τ ↔ g p.proj p.2 p.2 = 0 ∧ g p.proj (τ p.proj) p.2 = 1 := by
  simp [pcsbSet]

@[simp, grind =]
theorem mem_pcsbFiberSet_iff (τ : TimeOrientation g) (x : M) (v : TangentSpace I x) :
    v ∈ pcsbFiberSet τ x ↔ g x v v = 0 ∧ g x (τ x) v = 1 := by
  simp [pcsbFiberSet]

/-- Every point of `pcsbSet τ` lies in `plcbSet τ`. -/
theorem pcsbSet_subset_plcbSet (τ : TimeOrientation g) : pcsbSet τ ⊆ plcbSet τ :=
  pastCelestialSphereBundle_subset_pastLightConeBundle τ

/-- Every vector in `pcsbFiberSet τ x` lies in `plcbFiberSet τ x`. -/
theorem pcsbFiberSet_subset_plcbFiberSet (τ : TimeOrientation g) (x : M) :
    pcsbFiberSet τ x ⊆ plcbFiberSet τ x :=
  pastCelestialSphere_subset_pastLightCone τ x

/-- The PCSB subset is the preimage of `(0, 1)` under `celestialConstraintMap τ`. -/
theorem pcsbSet_eq_celestialConstraintMap_preimage (τ : TimeOrientation g) :
    pcsbSet τ = celestialConstraintMap τ ⁻¹' {(0, 1)} := by
  ext p
  simp only [mem_pcsbSet_iff, mem_preimage, mem_singleton_iff, celestialConstraintMap_def,
    Prod.ext_iff]

/-- At every point of `pcsbSet τ`, `mfderiv I.tangent 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ) p`
is surjective onto `ℝ × ℝ`. -/
theorem surjective_mfderiv_celestialConstraintMap_of_mem_pcsbSet (τ : TimeOrientation g)
    {p : TangentBundle I M} (hp : p ∈ pcsbSet τ) :
    Function.Surjective (mfderiv I.tangent 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ) p) :=
  surjective_mfderiv_celestialConstraintMap_of_mem_pastCelestialSphereBundle τ
    ((mem_pastCelestialSphereBundle_iff τ p).2 ((mem_pcsbSet_iff τ p).1 hp))

/-- `(0, 1) : ℝ × ℝ` is a regular value of `celestialConstraintMap τ` on `TangentBundle I M`. -/
theorem isRegularValue_pcsbConstraint (τ : TimeOrientation g) :
    IsRegularValue I.tangent 𝓘(ℝ, ℝ × ℝ) (celestialConstraintMap τ) (0, 1) :=
  isRegularValue_celestialConstraintMap τ

/-- **Bruce (2022) submanifold theorem for the PCSB**: on any finite-dimensional boundaryless
time-oriented spacetime `(M, g, τ)` with `1 ≤ finrank ℝ E`, `pcsbSet τ` is a smooth (`C^∞`)
embedded submanifold of `TangentBundle I M` of codimension `2` (dimension
`2 * finrank ℝ E - 2`). -/
theorem isEmbeddedSubmanifold_pcsbSet [FiniteDimensional ℝ E] [I.Boundaryless]
    (τ : TimeOrientation g) (hdim : 1 ≤ Module.finrank ℝ E) :
    Manifold.IsEmbeddedSubmanifold I.tangent ∞ (2 * Module.finrank ℝ E - 2) (pcsbSet τ) :=
  isEmbeddedSubmanifold_pastCelestialSphereBundle τ hdim

/-- The past celestial sphere bundle defined by a past-pointing timelike vector field `X`:
`{(x, v) ∈ TM | g_x(v, v) = 0 ∧ g_x(v, X x) = -1}`. -/
def pcsbSetOfPastTimelike (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : (x : M) → TangentSpace I x) : Set (TangentBundle I M) :=
  {p | g p.proj p.2 p.2 = 0 ∧ g p.proj p.2 (X p.proj) = -1}

@[simp, grind =]
theorem mem_pcsbSetOfPastTimelike_iff (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (X : (x : M) → TangentSpace I x) (p : TangentBundle I M) :
    p ∈ pcsbSetOfPastTimelike g X ↔ g p.proj p.2 p.2 = 0 ∧ g p.proj p.2 (X p.proj) = -1 :=
  Iff.rfl

/-- For the past-pointing timelike vector field `-τ` opposite to `τ`, `pcsbSetOfPastTimelike`
coincides with `pcsbSet τ`. -/
theorem pcsbSetOfPastTimelike_neg_timeOrientation (τ : TimeOrientation g) :
    pcsbSetOfPastTimelike g (fun x ↦ -(τ x)) = pcsbSet τ := by
  ext p
  simp only [mem_pcsbSetOfPastTimelike_iff, mem_pcsbSet_iff, map_neg, neg_apply,
    g.apply_comm p.proj p.2]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A smooth everywhere-timelike vector field `X` determines a `TimeOrientation g` via `-X`. -/
def timeOrientationOfPastTimelike (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hX : ∀ x : M, g x (X x) (X x) < 0) : TimeOrientation g where
  timeField := -X
  timelike x := by
    change g x (-X x) (-X x) < 0
    simp only [map_neg, neg_apply, neg_neg]
    exact hX x

/-- For any smooth everywhere-timelike vector field `X`, `pcsbSetOfPastTimelike g X` equals
`pcsbSet (timeOrientationOfPastTimelike X hX)`. -/
theorem pcsbSetOfPastTimelike_eq_pcsbSet (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hX : ∀ x : M, g x (X x) (X x) < 0) :
    pcsbSetOfPastTimelike g X = pcsbSet (timeOrientationOfPastTimelike X hX) := by
  ext p
  simp only [mem_pcsbSetOfPastTimelike_iff, mem_pcsbSet_iff]
  change g p.proj p.2 p.2 = 0 ∧ g p.proj p.2 (X p.proj) = -1 ↔
    g p.proj p.2 p.2 = 0 ∧ g p.proj (-X p.proj) p.2 = 1
  rw [g.apply_comm p.proj p.2 (X p.proj)]
  simp only [map_neg, neg_apply]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In a Lorentzian spacetime, any smooth past-pointing timelike vector field `X` determines the
same past light cone bundle as `τ` via `timeOrientationOfPastTimelike X hX`. -/
theorem plcbSet_timeOrientationOfPastTimelike_eq [FiniteDimensional ℝ E]
    (hg : IsLorentzianMetric 3 g) (τ : TimeOrientation g)
    (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hX : ∀ x : M, g x (X x) (X x) < 0) (hXp : ∀ x : M, 0 < g x (τ x) (X x)) :
    plcbSet (timeOrientationOfPastTimelike X hX) = plcbSet τ := by
  ext ⟨x, v⟩
  simp only [mem_plcbSet_iff]
  change g x v v = 0 ∧ 0 < g x (-X x) v ↔ g x v v = 0 ∧ 0 < g x (τ x) v
  simp only [map_neg, neg_apply]
  refine and_congr_right fun hvv ↦ ⟨fun hneg ↦ ?_, fun hpos ↦ ?_⟩
  · have hv0 : v ≠ 0 := by
      rintro rfl; simp only [map_zero, neg_zero, lt_self_iff_false] at hneg
    rcases hg.isFutureCausalVector_or_neg τ ((isCausalVector_iff g x v).2 ⟨hvv.le, hv0⟩) with
      ⟨hf, _⟩ | ⟨hb, _⟩
    · exfalso
      have hfut : IsFutureTimelikeVector τ x (-X x) :=
        (isFutureTimelikeVector_iff τ x (-X x)).2
          ⟨by simp only [map_neg, neg_apply, neg_neg]; exact hX x,
           by simp only [map_neg]; linarith [hXp x]⟩
      have hlt := hg.apply_neg_of_isFutureTimelikeVector hfut hf
      simp only [map_neg, neg_apply] at hlt
      linarith
    · have hlt := ((isFutureCausalVector_iff τ x (-v)).1 hb).2
      simp only [map_neg] at hlt
      linarith
  · have hlt := apply_lt_zero_of_isPastTimelike_of_isPastCausal hg (hX x) (hXp x)
      ((isPastCausalVector_iff τ x v).2 ⟨hvv.le, hpos⟩)
    linarith

/-- Every point of `pcsbSetOfPastTimelike g X` for a smooth past-pointing timelike vector field
`X` lies in `plcbSet τ`. -/
theorem pcsbSetOfPastTimelike_subset_plcbSet [FiniteDimensional ℝ E]
    (hg : IsLorentzianMetric 3 g) (τ : TimeOrientation g)
    (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯)
    (hX : ∀ x : M, g x (X x) (X x) < 0) (hXp : ∀ x : M, 0 < g x (τ x) (X x)) :
    pcsbSetOfPastTimelike g X ⊆ plcbSet τ := by
  rw [pcsbSetOfPastTimelike_eq_pcsbSet X hX,
    ← plcbSet_timeOrientationOfPastTimelike_eq hg τ X hX hXp]
  exact pcsbSet_subset_plcbSet _

/-! ### 5. Global and Fiberwise Product Factorization -/

/-- **Global factorization of the PLCB by the PCSB**: homeomorphism `ℝ>0 × CSM ≃ₜ L`. -/
def plcbGlobalFactorization (τ : TimeOrientation g) : (Set.Ioi (0 : ℝ) × PCSB τ) ≃ₜ PLCB τ :=
  LorentzianGeometry.pastLightConeBundleHomeomorph τ

@[simp]
theorem plcbGlobalFactorization_apply (τ : TimeOrientation g)
    (lam : Set.Ioi (0 : ℝ)) (u : PCSB τ) :
    (plcbGlobalFactorization τ (lam, u)).toTotalSpace =
      ⟨u.toTotalSpace.proj, lam.1 • u.toTotalSpace.2⟩ := by rfl

@[simp]
theorem plcbGlobalFactorization_symm_apply_fst (τ : TimeOrientation g) (p : PLCB τ) :
    ((plcbGlobalFactorization τ).symm p).1.1 =
      g p.toTotalSpace.proj (τ p.toTotalSpace.proj) p.toTotalSpace.2 := by rfl

@[simp]
theorem plcbGlobalFactorization_symm_apply_snd (τ : TimeOrientation g) (p : PLCB τ) :
    ((plcbGlobalFactorization τ).symm p).2.toTotalSpace =
      ⟨p.toTotalSpace.proj,
        (g p.toTotalSpace.proj (τ p.toTotalSpace.proj) p.toTotalSpace.2)⁻¹ •
          p.toTotalSpace.2⟩ := by rfl

/-- **Fiberwise factorization of the past light cone by the past celestial sphere**:
homeomorphism `ℝ>0 × CSM_x ≃ₜ L_x`. -/
def plcbFiberFactorization (τ : TimeOrientation g) (x : M) :
    (Set.Ioi (0 : ℝ) × PCSBFiber τ x) ≃ₜ PLCBFiber τ x :=
  LorentzianGeometry.pastLightConeFiberHomeomorph τ x

@[simp]
theorem plcbFiberFactorization_apply (τ : TimeOrientation g) (x : M)
    (lam : Set.Ioi (0 : ℝ)) (u : PCSBFiber τ x) :
    (plcbFiberFactorization τ x (lam, u)).val = lam.1 • u.val := by rfl

@[simp]
theorem plcbFiberFactorization_symm_apply_fst (τ : TimeOrientation g) (x : M)
    (v : PLCBFiber τ x) :
    ((plcbFiberFactorization τ x).symm v).1.1 = g x (τ x) v.val := by rfl

@[simp]
theorem plcbFiberFactorization_symm_apply_snd (τ : TimeOrientation g) (x : M)
    (v : PLCBFiber τ x) :
    ((plcbFiberFactorization τ x).symm v).2.val = (g x (τ x) v.val)⁻¹ • v.val := by rfl

end GeneralSpacetime

/-! ### 6. Non-Degenerate Four-Dimensional Minkowski Realization -/

section MinkowskiRealization

/-- Four-dimensional Minkowski spacetime `(MinkowskiSpace 3, minkowskiMetric 3)` has Lorentzian
signature `(3, 1)`. -/
theorem minkowskiSpacetime_isLorentzian : IsLorentzianMetric 3 (minkowskiMetric 3) :=
  isLorentzianMetric_minkowskiMetric 3

/-- The model space of four-dimensional Minkowski spacetime has dimension `4`. -/
theorem minkowskiSpacetime_finrank : Module.finrank ℝ (MinkowskiSpace 3) = 4 :=
  spacetime_finrank_eq minkowskiSpacetime_isLorentzian 0

private def minkowskiRefDirection : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 0 (1 : ℝ)

private theorem minkowskiRefDirection_mem_sphere :
    minkowskiRefDirection ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, minkowskiRefDirection, PiLp.norm_single, norm_one]

/-- Every fiber of the PLCB in four-dimensional Minkowski spacetime is nonempty. -/
theorem minkowskiPLCBFiber_nonempty (x : MinkowskiSpace 3) :
    Nonempty (PLCBFiber (minkowskiTimeOrientation 3) x) :=
  ⟨plcbFiberTetradHomeomorph (minkowskiFrame 3 x) minkowskiSpacetime_isLorentzian
    (⟨1, zero_lt_one⟩, ⟨minkowskiRefDirection, minkowskiRefDirection_mem_sphere⟩)⟩

/-- The Past Light Cone Bundle of four-dimensional Minkowski spacetime is nonempty. -/
theorem minkowskiPLCB_nonempty : Nonempty (PLCB (minkowskiTimeOrientation 3)) := by
  obtain ⟨v⟩ := minkowskiPLCBFiber_nonempty 0
  exact ⟨⟨⟨0, v.val⟩, v.property⟩⟩

/-- Every fiber of the PCSB in four-dimensional Minkowski spacetime is nonempty. -/
theorem minkowskiPCSBFiber_nonempty (x : MinkowskiSpace 3) :
    Nonempty (PCSBFiber (minkowskiTimeOrientation 3) x) := by
  let v := tetradNullVector (minkowskiFrame 3 x) 1 minkowskiRefDirection
  have hnull : minkowskiMetric 3 x v v = 0 :=
    apply_tetradNullVector_self_eq_zero (minkowskiFrame 3 x) 1 minkowskiRefDirection_mem_sphere
  have hpair : minkowskiMetric 3 x (minkowskiTimeOrientation 3 x) v = 1 := by
    rw [minkowskiMetric_apply, minkowskiTimeOrientation_cast,
      show tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) x v =
        (-1, (1 : ℝ) • minkowskiRefDirection) from
        minkowskiFrame_nullVector_cast 3 x 1 minkowskiRefDirection]
    simp
  exact ⟨⟨v, hnull, hpair⟩⟩

/-- The Past Celestial Sphere Bundle of four-dimensional Minkowski spacetime is nonempty. -/
theorem minkowskiPCSB_nonempty : Nonempty (PCSB (minkowskiTimeOrientation 3)) := by
  obtain ⟨u⟩ := minkowskiPCSBFiber_nonempty 0
  exact ⟨⟨⟨0, u.val⟩, u.null_sq, u.time_pairing⟩⟩

private theorem minkowskiMetric_chartMetric_eq (x₀ : MinkowskiSpace 3) :
    (minkowskiMetric 3).chartMetric x₀ = fun _ ↦ minkowskiBilin 3 := by
  funext z
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun w ↦ ?_
  rw [(minkowskiMetric 3).chartMetric_apply (by simp : z ∈ (extChartAt _ x₀).target),
    extChartAt_model_space_eq_id]
  have hsymm (a : MinkowskiSpace 3) :
      (trivializationAt (MinkowskiSpace 3)
        (TangentSpace 𝓘(ℝ, MinkowskiSpace 3)) x₀).symm z a = a := by
    have h := (trivializationAt (MinkowskiSpace 3)
      (TangentSpace 𝓘(ℝ, MinkowskiSpace 3)) x₀).symm_apply_apply_mk
      (by simp : z ∈ (trivializationAt (MinkowskiSpace 3)
        (TangentSpace 𝓘(ℝ, MinkowskiSpace 3)) x₀).baseSet)
      (a : TangentSpace 𝓘(ℝ, MinkowskiSpace 3) z)
    rwa [trivializationAt_model_space_apply] at h
  change minkowskiMetric 3 z ((trivializationAt (MinkowskiSpace 3)
    (TangentSpace 𝓘(ℝ, MinkowskiSpace 3)) x₀).symm z u) ((trivializationAt (MinkowskiSpace 3)
    (TangentSpace 𝓘(ℝ, MinkowskiSpace 3)) x₀).symm z w) = minkowskiBilin 3 u w
  rw [hsymm u, hsymm w]
  rfl

/-- Every affine straight line `t ↦ x₀ + t • w₀` in four-dimensional Minkowski spacetime is a
pseudo-Riemannian geodesic of `minkowskiMetric 3`. -/
theorem minkowskiStraightLine_isGeodesic (x₀ w₀ : MinkowskiSpace 3) :
    (minkowskiMetric 3).IsPseudoGeodesicCurveOn (fun t : ℝ ↦ x₀ + t • w₀) Set.univ := by
  let g := minkowskiMetric 3
  have hcov : g.IsLeviCivitaConnection g.leviCivitaConnection :=
    g.isLeviCivitaConnection_leviCivitaConnection
  let I₀ := 𝓘(ℝ, MinkowskiSpace 3)
  let γ : ℝ → MinkowskiSpace 3 := fun t ↦ x₀ + t • w₀
  have hcont : ContMDiffOn 𝓘(ℝ, ℝ) I₀ 2 γ Set.univ :=
    (contMDiff_iff_contDiff.2 (by fun_prop)).contMDiffOn
  have hline (r : ℝ) : HasDerivAt γ w₀ r := by
    convert ((hasDerivAt_id r).smul_const w₀).const_add x₀ using 1 <;> simp [γ]
  have hderiv : derivWithin γ Set.univ = fun _ ↦ w₀ := by
    funext r; rw [derivWithin_univ]; exact (hline r).deriv
  rw [ContMDiffNondegenerateMetric.isPseudoGeodesicCurveOn_iff_chart uniqueDiffOn_univ]
  refine ⟨hcont, fun t _ ↦ ?_⟩
  have hcomp : extChartAt I₀ (γ t) ∘ γ = γ := by funext r; simp [I₀]
  have hacc : derivWithin (derivWithin (extChartAt I₀ (γ t) ∘ γ) Set.univ) Set.univ t = 0 := by
    rw [hcomp, hderiv, derivWithin_univ, deriv_const']
  have hchris : christoffelMap (Module.finBasis ℝ (MinkowskiSpace 3))
      (g.leviCivitaConnection.isCovariantDerivativeOn
        (s := (trivializationAt (MinkowskiSpace 3) (TangentSpace I₀) (γ t)).baseSet))
      (γ t) (derivWithin (extChartAt I₀ (γ t) ∘ γ) Set.univ t)
      (derivWithin (extChartAt I₀ (γ t) ∘ γ) Set.univ t) = 0 := by
    rw [hcomp, hderiv, hcov.christoffelMap_apply_eq_christoffelSecondKind
      (Module.finBasis ℝ (MinkowskiSpace 3)) (mem_extChartAt_source (γ t)) (by simp) w₀ w₀]
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    rw [christoffelSecondKind_def, minkowskiMetric_chartMetric_eq (γ t), fderiv_const_apply]
    simp
  rw [hacc, hchris, add_zero]

/-- Every affine line in four-dimensional Minkowski spacetime with null initial velocity `v₀` is a
null geodesic of `minkowskiMetric 3`. -/
theorem minkowskiNullGeodesic_isNull (x₀ : MinkowskiSpace 3)
    (v₀ : TangentSpace 𝓘(ℝ, MinkowskiSpace 3) x₀) (hv₀ : minkowskiMetric 3 x₀ v₀ v₀ = 0) :
    IsNullGeodesic (minkowskiMetric 3)
      (fun t : ℝ ↦ x₀ + t • tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) x₀ v₀) Set.univ := by
  let w₀ := tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) x₀ v₀
  let γ : ℝ → MinkowskiSpace 3 := fun t ↦ x₀ + t • w₀
  refine isNullGeodesic_of_mem (minkowskiStraightLine_isGeodesic x₀ w₀) isPreconnected_univ
    (mem_univ 0) ?_
  have hline0 : HasDerivAt γ w₀ 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const w₀).const_add x₀ using 1 <;> simp [γ]
  have hvel0 : tangentSpaceCastModel 𝓘(ℝ, MinkowskiSpace 3) (γ 0)
      (curveVelocityWithin 𝓘(ℝ, MinkowskiSpace 3) γ Set.univ 0) = w₀ := by
    rw [curveVelocityWithin_univ, curveVelocity_apply, mfderiv_eq_fderiv]
    exact hline0.deriv
  rw [minkowskiMetric_apply, hvel0]
  simpa only [minkowskiMetric_apply] using hv₀

end MinkowskiRealization

end Papers.arxiv_2407_13317
end
