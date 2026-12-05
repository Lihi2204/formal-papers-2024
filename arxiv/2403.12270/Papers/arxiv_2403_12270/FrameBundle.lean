module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Basquens, Antonio Lasanta, Emanuel
   Mompó, Valle Varo, Eduardo J. S. Villaseñor, "Spacetime symmetries and geometric diffusion",
   arXiv:2403.12270 (v1), https://arxiv.org/abs/2403.12270, DOI:
   https://doi.org/10.1088/1751-8121/ad5a57. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import Papers.arxiv_2403_12270.LorentzAlgebra
public import TauCeti.Analysis.Calculus.MeanValue
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Restricted Lorentz Orthonormal Frame Bundle `SO⁺(M)`

This module formalizes Section 2.1 (`\label{section:om}`) of Basquens, Lasanta, Mompó, Varo, and
Villaseñor (`arXiv:2403.12270v1`, *Spacetime symmetries and geometric diffusion*), constructing the
restricted orthonormal frame bundle `SO⁺(M)` over an oriented and
time-oriented `(1 + n)`-dimensional Lorentzian manifold `(M, g)`:

1. **Fiber & total space of `SO⁺(M)`**:
   Future-pointing oriented Lorentzian orthonormal frames `RestrictedFrameFiber hg τ_or o x` and
   `RestrictedFrameBundle hg τ_or o`, with canonical projection `π : SO⁺(M) → M` and right action
   `Φ(u, A) = u · A` of `SO⁺(1, n)`.
2. **Levi-Civita tangent splitting, fundamental fields, soldering form, and basic horizontal
   fields**:
   `FrameTangentVec u` representing `T_u SO⁺(M) ≅ T_{π(u)} M ⊕ 𝔰𝔬(1, n)`, right-action pushforward
   `d(R_A)_u`, fundamental vertical vector fields `λ(X)`, boost fields `V_i = λ(X_{0i})`,
   rotation fields `V_{ij} = λ(X_{ij})`, canonical soldering 1-form `θ_u(W) = u⁻¹(dπ_u W)`, basic
   horizontal vector fields `H_v` (`v ∈ ℝ^{1+n}`) and `H_I = H_{e_I}`, and right-equivariance laws.
3. **Geodesic characterization (`\label{TGeodesics}`) & parallelization
   (`\label{TParallelization}`)**:
   Theorem 1 (`isPseudoGeodesicCurveOn_iff_frameBasicVec`) characterizing geodesics on `(M, g)` as
   projections of horizontal curves in `SO⁺(M)` with constant `H_I`-velocity coefficients, and
   Theorem 2 (`frameParallelizationBasis`) exhibiting the global pointwise frame
   `{H_I, V_i, V_{ij}}` of `T_u SO⁺(M)`.

## Main declarations

* `Papers.«arxiv-2403.12270».IsRestrictedOrthonormalFrame`,
  `Papers.«arxiv-2403.12270».RestrictedFrameFiber`,
  `Papers.«arxiv-2403.12270».RestrictedFrameBundle`,
  `Papers.«arxiv-2403.12270».frameBundleProj`,
  `Papers.«arxiv-2403.12270».frameBasisVec`,
  `Papers.«arxiv-2403.12270».frameRightAction`
* `Papers.«arxiv-2403.12270».FrameTangentVec`,
  `Papers.«arxiv-2403.12270».frameRightActionPushforward`,
  `Papers.«arxiv-2403.12270».frameFundamentalVec`,
  `Papers.«arxiv-2403.12270».boostVec`,
  `Papers.«arxiv-2403.12270».rotationVec`,
  `Papers.«arxiv-2403.12270».frameSolderingForm`,
  `Papers.«arxiv-2403.12270».frameSolderingForm_rightAction`,
  `Papers.«arxiv-2403.12270».frameBasicVec`,
  `Papers.«arxiv-2403.12270».frameBasicBasisVec`,
  `Papers.«arxiv-2403.12270».frameRightActionPushforward_frameBasicVec`
* `Papers.«arxiv-2403.12270».IsHorizontalFrameLiftOn`,
  `Papers.«arxiv-2403.12270».isPseudoGeodesicCurveOn_iff_frameBasicVec`,
  `Papers.«arxiv-2403.12270».frameParallelizationBasis`,
  `Papers.«arxiv-2403.12270».frameParallelizationBasis_apply`

## Source correspondence

* `main.tex` (`arXiv:2403.12270v1`, Section 2.1):
  - Restricted frame bundle `SO⁺(M)`, right action, fundamental vector fields `λ(X)`, soldering
    form `θ`, and basic horizontal fields `H_v`, `H_I`: `RestrictedFrameBundle`,
    `frameRightAction`, `frameFundamentalVec`, `frameSolderingForm`, `frameBasicVec`.
  - Theorem 1 (`\label{TGeodesics}`): `isPseudoGeodesicCurveOn_iff_frameBasicVec`.
  - Theorem 2 (`\label{TParallelization}`): `frameParallelizationBasis`.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric MulOpposite Set Topology
open TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff Manifold Matrix

namespace Papers.arxiv_2403_12270

/-! ### 1. Restricted Orthonormal Frame Bundle `SO⁺(M)` and Right Action -/

section FrameBundleGeometry

variable {n : ℕ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Predicate asserting that `u : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] T_x M` is a restricted (proper,
orthochronous) Lorentzian orthonormal frame at `x ∈ M`. -/
@[expose] def IsRestrictedOrthonormalFrame {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (_hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    (o : TauCeti.Manifold.Orientation I M (Fin (1 + n))) (x : M)
    (u : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I x) : Prop :=
  (∀ i j : Fin (1 + n),
    g x (u (Pi.single i 1)) (u (Pi.single j 1)) = minkowskiMetricMatrix n i j) ∧
    IsFutureTimelikeVector τ_or x (u (Pi.single 0 1)) ∧
    ((Pi.basisFun ℝ (Fin (1 + n))).map u).orientation = o.orientationAt x

/-- The fiber `SO⁺_x(M)` of restricted Lorentzian orthonormal frames over `x ∈ M`. -/
@[expose] def RestrictedFrameFiber {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    (o : TauCeti.Manifold.Orientation I M (Fin (1 + n))) (x : M) : Type _ :=
  Subtype (IsRestrictedOrthonormalFrame hg τ_or o x)

/-- The total space `SO⁺(M) = ⋃_{x ∈ M} SO⁺_x(M)` of restricted Lorentzian orthonormal frames. -/
abbrev RestrictedFrameBundle {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : IsLorentzianMetric n g) (τ_or : TimeOrientation g)
    (o : TauCeti.Manifold.Orientation I M (Fin (1 + n))) :=
  Σ x : M, RestrictedFrameFiber hg τ_or o x

/-- Canonical bundle projection `π : SO⁺(M) → M`. -/
@[expose] def frameBundleProj {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) : M :=
  u.1

/-- The `I`-th tangent basis vector `u(e_I) ∈ T_{π(u)} M` of a frame `u ∈ SO⁺(M)`. -/
@[expose] def frameBasisVec {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) (J : Fin (1 + n)) : TangentSpace I u.1 :=
  u.2.1 (Pi.single J 1)

theorem frameBasisVec_def {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) (J : Fin (1 + n)) :
    frameBasisVec u J = u.2.1 (Pi.single J 1) :=
  rfl

theorem g_frameBasisVec {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) (I₁ J₁ : Fin (1 + n)) :
    g u.1 (frameBasisVec u I₁) (frameBasisVec u J₁) = minkowskiMetricMatrix n I₁ J₁ :=
  u.2.2.1 I₁ J₁

theorem futureTimelike_frameBasisVec_zero {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) :
    IsFutureTimelikeVector τ_or u.1 (frameBasisVec u 0) :=
  u.2.2.2.1

private lemma g_sum_frameBasisVec {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) (c₁ c₂ : Fin (1 + n) → ℝ) :
    g u.1 (∑ k : Fin (1 + n), c₁ k • frameBasisVec u k)
        (∑ l : Fin (1 + n), c₂ l • frameBasisVec u l) =
      ∑ k : Fin (1 + n), minkowskiSign n k * c₁ k * c₂ k := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [g.apply_comm, map_sum]
  rw [Finset.sum_eq_single k]
  · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      g_frameBasisVec, minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true]
    ring
  · intro b _ hb
    simp [map_smul, smul_eq_mul, g_frameBasisVec, minkowskiMetricMatrix_def, hb.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Right action `Φ(u, A) = u · A` of `A ∈ SO⁺(1, n)` on `u ∈ SO⁺(M)`. -/
@[expose] def frameRightAction {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) (A : RestrictedLorentzGroup n) :
    RestrictedFrameBundle hg τ_or o :=
  ⟨u.1, ⟨(Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans u.2.1, by
    have hA_prop := (mem_restrictedLorentzGroup_iff n A.1).mp A.2
    have hvec : ∀ j : Fin (1 + n),
        ((Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans u.2.1) (Pi.single j 1) =
          ∑ k : Fin (1 + n), A.1.val k j • frameBasisVec u k := by
      intro j
      change u.2.1 (A.1.val *ᵥ Pi.single j 1) = _
      have hv : A.1.val *ᵥ Pi.single j 1 = ∑ k : Fin (1 + n), A.1.val k j • Pi.single k 1 := by
        ext i
        rw [Matrix.mulVec_single]
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hv, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smul]; rfl
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · rw [hvec i, hvec j, g_sum_frameBasisVec]
      simp only [minkowskiMetricMatrix_def, Matrix.diagonal_apply]
      have hA := (mem_lorentzGroup_iff n A.1).mp hA_prop.1
      have hij := congrFun (congrFun hA i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetricMatrix_def,
        Matrix.diagonal_apply] at hij
      rw [← hij]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]; ring
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ k) h
    · have htimelike : IsFutureTimelikeVector τ_or u.1 (frameBasisVec u 0) := u.2.2.2.1
      have hpos00 : 0 < A.1.val 0 0 := hA_prop.2.2
      have hnorm : g u.1 (((Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans u.2.1)
          (Pi.single 0 1))
          (((Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans u.2.1)
            (Pi.single 0 1)) = -1 := by
        rw [hvec 0, g_sum_frameBasisVec]
        have hA := (mem_lorentzGroup_iff n A.1).mp hA_prop.1
        have h00 := congrFun (congrFun hA 0) 0
        simp only [Matrix.mul_apply, Matrix.transpose_apply, minkowskiMetricMatrix_def,
          Matrix.diagonal_apply, ↓reduceIte, minkowskiSign_zero] at h00
        rw [← h00]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp only [ite_true]; ring
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hpair : g u.1 (frameBasisVec u 0)
          (((Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans u.2.1)
            (Pi.single 0 1)) = -A.1.val 0 0 := by
        rw [hvec 0, map_sum]
        simp only [map_smul, smul_eq_mul, g_frameBasisVec]
        rw [Finset.sum_eq_single 0]
        · simp [minkowskiMetricMatrix_def, minkowskiSign_zero]
        · intro b _ hb; simp [minkowskiMetricMatrix_def, hb.symm]
        · intro h; exact absurd (Finset.mem_univ 0) h
      have htl : IsTimelikeVector g u.1
          (((Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans u.2.1)
            (Pi.single 0 1)) := by
        rw [isTimelikeVector_iff, hnorm]; norm_num
      rcases hg.isFutureCausalVector_or_neg τ_or htl.isCausalVector with hfut | hpast
      · rw [isFutureTimelikeVector_iff]
        exact ⟨by linarith, (isFutureCausalVector_iff _ _ _).mp hfut.1 |>.2⟩
      · have hneg_pair := hg.apply_nonpos_of_isFutureCausalVector
          htimelike.isFutureCausalVector hpast.1
        simp only [map_neg] at hneg_pair
        linarith
    · let f : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := u.2.1
      let e : TangentSpace I u.1 ≃ₗ[ℝ] TangentSpace I u.1 :=
        f.symm.trans ((Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans f)
      have hmap : ((Pi.basisFun ℝ (Fin (1 + n))).map
          ((Matrix.GeneralLinearGroup.toLin A.1).toLinearEquiv.trans f)) =
          ((Pi.basisFun ℝ (Fin (1 + n))).map f).map e := by
        ext i; simp [e]
      rw [hmap, Module.Basis.orientation_map, ← u.2.2.2.2,
        _root_.Orientation.map_eq_iff_det_pos]
      · have hdet : LinearMap.det e.toLinearMap = A.1.val.det := by
          have hcomp : e.toLinearMap =
              f.toLinearMap.comp ((Matrix.toLin' A.1.val).comp f.symm.toLinearMap) := by
            ext w; simp [e]
          rw [hcomp, LinearMap.det_conj, LinearMap.det_toLin']
        rw [hdet, hA_prop.2.1]
        exact zero_lt_one
      · exact (Module.finrank_eq_card_basis ((Pi.basisFun ℝ (Fin (1 + n))).map f)).symm⟩⟩

/-! ### 2. Tangent Splitting, Fundamental Fields, Soldering Form & Basic Horizontal Fields -/

/-- A tangent vector `W ∈ T_u SO⁺(M)` represented via the Levi-Civita splitting
`T_u SO⁺(M) ≅ T_{π(u)} M ⊕ 𝔰𝔬(1, n)` as a base velocity `baseVec = dπ_u(W) ∈ T_{π(u)} M` and a
skew-adjoint frame generator `vertGen ∈ 𝔰𝔬(1, n)`. -/
@[ext]
structure FrameTangentVec {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (u : RestrictedFrameBundle hg τ_or o) where
  /-- Base tangent component `dπ_u(W) ∈ T_{π(u)} M`. -/
  baseVec : TangentSpace I u.1
  /-- Vertical Lie algebra component `ω_u(W) ∈ 𝔰𝔬(1, n)`. -/
  vertGen : lorentzLieSubalgebra n

section FrameTangentAlgebra

variable {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
  {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
  {u : RestrictedFrameBundle hg τ_or o}

/-- Extensionality for `FrameTangentVec u` without unfolding `lorentzLieSubalgebra`. -/
theorem frameTangentVec_ext {W₁ W₂ : FrameTangentVec u}
    (hb : W₁.baseVec = W₂.baseVec) (hv : W₁.vertGen = W₂.vertGen) : W₁ = W₂ := by
  cases W₁; cases W₂; subst hb; subst hv; rfl

/-- Matrix coercion commutes with finite sums in `lorentzLieSubalgebra n`. -/
theorem coe_sum_lorentzLieSubalgebra {ι : Type*} (s : Finset ι)
    (f : ι → lorentzLieSubalgebra n) :
    ((∑ i ∈ s, f i : lorentzLieSubalgebra n) : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) =
      ∑ i ∈ s, (f i : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : ((f a + ∑ i ∈ s, f i : lorentzLieSubalgebra n) :
        Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) =
      (f a : Matrix _ _ ℝ) + ((∑ i ∈ s, f i : lorentzLieSubalgebra n) : Matrix _ _ ℝ) := rfl
    rw [hadd, ih]

instance : Zero (FrameTangentVec u) := ⟨⟨0, 0⟩⟩
instance : Add (FrameTangentVec u) :=
  ⟨fun W₁ W₂ ↦ ⟨W₁.baseVec + W₂.baseVec, W₁.vertGen + W₂.vertGen⟩⟩
instance : Neg (FrameTangentVec u) := ⟨fun W ↦ ⟨-W.baseVec, -W.vertGen⟩⟩
instance : Sub (FrameTangentVec u) :=
  ⟨fun W₁ W₂ ↦ ⟨W₁.baseVec - W₂.baseVec, W₁.vertGen - W₂.vertGen⟩⟩
instance : SMul ℕ (FrameTangentVec u) := ⟨fun k W ↦ ⟨k • W.baseVec, k • W.vertGen⟩⟩
instance : SMul ℤ (FrameTangentVec u) := ⟨fun k W ↦ ⟨k • W.baseVec, k • W.vertGen⟩⟩
instance : SMul ℝ (FrameTangentVec u) := ⟨fun r W ↦ ⟨r • W.baseVec, r • W.vertGen⟩⟩

instance : AddCommGroup (FrameTangentVec u) where
  add_assoc a b c := frameTangentVec_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _a := frameTangentVec_ext (zero_add _) (zero_add _)
  add_zero _a := frameTangentVec_ext (add_zero _) (add_zero _)
  nsmul k a := k • a
  nsmul_zero _a := frameTangentVec_ext (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ k a := frameTangentVec_ext
    (by change (k + 1) • a.baseVec = k • a.baseVec + a.baseVec; rw [add_smul, one_smul])
    (by change (k + 1) • a.vertGen = k • a.vertGen + a.vertGen; rw [add_smul, one_smul])
  zsmul z a := z • a
  zsmul_zero' _a := frameTangentVec_ext (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' k a := frameTangentVec_ext
    (by change ((k.succ : ℕ) : ℤ) • a.baseVec = (k : ℤ) • a.baseVec + a.baseVec
        rw [Nat.cast_succ, add_smul, one_smul])
    (by change ((k.succ : ℕ) : ℤ) • a.vertGen = (k : ℤ) • a.vertGen + a.vertGen
        rw [Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' k a := frameTangentVec_ext
    (by change (Int.negSucc k) • a.baseVec = -(((k.succ : ℕ) : ℤ) • a.baseVec)
        rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
    (by change (Int.negSucc k) • a.vertGen = -(((k.succ : ℕ) : ℤ) • a.vertGen)
        rw [Int.negSucc_eq, neg_smul, Nat.cast_succ])
  neg_add_cancel _a := frameTangentVec_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := frameTangentVec_ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _a _b := frameTangentVec_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module ℝ (FrameTangentVec u) where
  one_smul _a := frameTangentVec_ext (one_smul ℝ _) (one_smul ℝ _)
  mul_smul r s _a := frameTangentVec_ext (mul_smul r s _) (mul_smul r s _)
  smul_zero _r := frameTangentVec_ext (smul_zero _) (smul_zero _)
  smul_add r _a _b := frameTangentVec_ext (smul_add r _ _) (smul_add r _ _)
  add_smul r s _a := frameTangentVec_ext (add_smul r s _) (add_smul r s _)
  zero_smul _a := frameTangentVec_ext (zero_smul ℝ _) (zero_smul ℝ _)

theorem sum_frameTangentVec_baseVec {ι : Type*} (s : Finset ι)
    (f : ι → FrameTangentVec u) :
    (∑ i ∈ s, f i).baseVec = ∑ i ∈ s, (f i).baseVec := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).baseVec + ·) ih

theorem sum_frameTangentVec_vertGen {ι : Type*} (s : Finset ι)
    (f : ι → FrameTangentVec u) :
    (∑ i ∈ s, f i).vertGen = ∑ i ∈ s, (f i).vertGen := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a).vertGen + ·) ih

/-- Differential `d(R_A)_u : T_u SO⁺(M) →ₗ[ℝ] T_{u·A} SO⁺(M)` of right translation by
`A ∈ SO⁺(1, n)`. -/
@[expose] def frameRightActionPushforward (u : RestrictedFrameBundle hg τ_or o)
    (A : RestrictedLorentzGroup n) :
    FrameTangentVec u →ₗ[ℝ] FrameTangentVec (frameRightAction u A) where
  toFun W := ⟨W.baseVec, ⟨A⁻¹.1.val * W.vertGen.1 * A.1.val, by
    have hA_prop := (mem_restrictedLorentzGroup_iff n A.1).mp A.2
    have hinv_mem : A⁻¹.1 ∈ LorentzGroup n := by
      rw [Subgroup.coe_inv]
      exact (LorentzGroup n).inv_mem hA_prop.1
    have hmem := lorentzLieSubalgebra.ad_mem hinv_mem W.vertGen.2
    have hinv2 : (A⁻¹.1)⁻¹ = A.1 := inv_inv A.1
    rwa [hinv2] at hmem⟩⟩
  map_add' W₁ W₂ := frameTangentVec_ext rfl (by
    ext I J
    change (A⁻¹.1.val * (W₁.vertGen.1 + W₂.vertGen.1) * A.1.val) I J =
      (A⁻¹.1.val * W₁.vertGen.1 * A.1.val + A⁻¹.1.val * W₂.vertGen.1 * A.1.val) I J
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply])
  map_smul' r W := frameTangentVec_ext rfl (by
    ext I J
    change (A⁻¹.1.val * (r • W.vertGen.1) * A.1.val) I J =
      (r • (A⁻¹.1.val * W.vertGen.1 * A.1.val)) I J
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply])

@[simp]
theorem frameRightActionPushforward_baseVec (u : RestrictedFrameBundle hg τ_or o)
    (A : RestrictedLorentzGroup n) (W : FrameTangentVec u) :
    (frameRightActionPushforward u A W).baseVec = W.baseVec :=
  rfl

/-- The fundamental vector field `λ(X)(u) = (0, X) ∈ T_u SO⁺(M)` generated by `X ∈ 𝔰𝔬(1, n)`. -/
@[expose] def frameFundamentalVec (X : lorentzLieSubalgebra n)
    (u : RestrictedFrameBundle hg τ_or o) : FrameTangentVec u :=
  ⟨0, X⟩

theorem frameFundamentalVec_def (X : lorentzLieSubalgebra n)
    (u : RestrictedFrameBundle hg τ_or o) :
    frameFundamentalVec X u = ⟨0, X⟩ :=
  rfl

/-- Fundamental vector fields are vertical: `dπ_u(λ(X)(u)) = 0`. -/
@[simp]
theorem frameFundamentalVec_baseVec (X : lorentzLieSubalgebra n)
    (u : RestrictedFrameBundle hg τ_or o) :
    (frameFundamentalVec X u).baseVec = 0 :=
  rfl

/-- Right-translation equivariance of fundamental vector fields:
`d(R_A)_u(λ(X)(u)) = λ(Ad_{A⁻¹} X)(u · A)`. -/
theorem frameRightActionPushforward_fundamentalVec (u : RestrictedFrameBundle hg τ_or o)
    (A : RestrictedLorentzGroup n) (X : lorentzLieSubalgebra n) :
    frameRightActionPushforward u A (frameFundamentalVec X u) =
      frameFundamentalVec
        ⟨A⁻¹.1.val * X.1 * A.1.val, by
          have hA_prop := (mem_restrictedLorentzGroup_iff n A.1).mp A.2
          have hinv_mem : A⁻¹.1 ∈ LorentzGroup n := by
            rw [Subgroup.coe_inv]
            exact (LorentzGroup n).inv_mem hA_prop.1
          have hmem := lorentzLieSubalgebra.ad_mem hinv_mem X.2
          have hinv2 : (A⁻¹.1)⁻¹ = A.1 := inv_inv A.1
          rwa [hinv2] at hmem⟩
        (frameRightAction u A) :=
  frameTangentVec_ext rfl (Subtype.ext rfl)

/-- The boost fundamental vector field `V_i := λ(X_{0i})` for `i : Fin n`. -/
@[expose] def boostVec (i : Fin n) (u : RestrictedFrameBundle hg τ_or o) : FrameTangentVec u :=
  frameFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)) u

theorem boostVec_def (i : Fin n) (u : RestrictedFrameBundle hg τ_or o) :
    boostVec i u = frameFundamentalVec (lorentzGenerator n 0 (Fin.natAdd 1 i)) u :=
  rfl

/-- The rotation fundamental vector field `V_{ij} := λ(X_{ij})` for `i, j : Fin n`. -/
@[expose] def rotationVec (i j : Fin n) (u : RestrictedFrameBundle hg τ_or o) : FrameTangentVec u :=
  frameFundamentalVec (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)) u

theorem rotationVec_def (i j : Fin n) (u : RestrictedFrameBundle hg τ_or o) :
    rotationVec i j u =
      frameFundamentalVec (lorentzGenerator n (Fin.natAdd 1 i) (Fin.natAdd 1 j)) u :=
  rfl

/-- The canonical soldering 1-form `θ_u(W) = u⁻¹(dπ_u W) ∈ ℝ^{1+n}` on `SO⁺(M)`. -/
def frameSolderingForm (u : RestrictedFrameBundle hg τ_or o) :
    FrameTangentVec u →ₗ[ℝ] (Fin (1 + n) → ℝ) where
  toFun W := u.2.1.symm W.baseVec
  map_add' W₁ W₂ := map_add u.2.1.symm W₁.baseVec W₂.baseVec
  map_smul' r W := map_smul u.2.1.symm r W.baseVec

/-- Right-equivariance of the soldering 1-form: `θ_{u·A}(d(R_A)_u W) = A⁻¹ θ_u(W)`. -/
theorem frameSolderingForm_rightAction (u : RestrictedFrameBundle hg τ_or o)
    (A : RestrictedLorentzGroup n) (W : FrameTangentVec u) :
    frameSolderingForm (frameRightAction u A) (frameRightActionPushforward u A W) =
      A⁻¹.1.val *ᵥ frameSolderingForm u W := by
  apply (frameRightAction u A).2.1.injective
  have h1 : (frameRightAction u A).2.1
      (frameSolderingForm (frameRightAction u A) (frameRightActionPushforward u A W)) =
      W.baseVec := by
    rw [← frameRightActionPushforward_baseVec u A W]
    exact (frameRightAction u A).2.1.apply_symm_apply _
  rw [h1]
  let f : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := u.2.1
  have hmul : A.1.val *ᵥ (A⁻¹.1.val *ᵥ f.symm W.baseVec) =
      (A.1.val * A⁻¹.1.val) *ᵥ f.symm W.baseVec :=
    Matrix.mulVec_mulVec (f.symm W.baseVec) A.1.val A⁻¹.1.val
  change W.baseVec = f (A.1.val *ᵥ (A⁻¹.1.val *ᵥ f.symm W.baseVec))
  rw [hmul, ← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel, Units.val_one, Matrix.one_mulVec,
    f.apply_symm_apply]

/-- The basic horizontal vector field `H_v(u) = (u(v), 0) ∈ T_u SO⁺(M)` for `v ∈ ℝ^{1+n}`. -/
@[expose] def frameBasicVec (v : Fin (1 + n) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) : FrameTangentVec u :=
  ⟨u.2.1 v, 0⟩

theorem frameBasicVec_def (v : Fin (1 + n) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    frameBasicVec v u = ⟨u.2.1 v, 0⟩ :=
  rfl

/-- The `I`-th standard basic horizontal vector field `H_I := H_{e_I}` for `I : Fin (1 + n)`. -/
@[expose] def frameBasicBasisVec (I : Fin (1 + n))
    (u : RestrictedFrameBundle hg τ_or o) : FrameTangentVec u :=
  frameBasicVec (Pi.single I 1) u

theorem frameBasicBasisVec_def (I : Fin (1 + n))
    (u : RestrictedFrameBundle hg τ_or o) :
    frameBasicBasisVec I u = frameBasicVec (Pi.single I 1) u :=
  rfl

/-- The soldering 1-form evaluates to `v` on `H_v(u)`: `θ_u(H_v(u)) = v`. -/
@[simp]
theorem frameSolderingForm_frameBasicVec (v : Fin (1 + n) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    frameSolderingForm u (frameBasicVec v u) = v :=
  u.2.1.symm_apply_apply v

/-- Linearity of `H_v` in `v ∈ ℝ^{1+n}`: `H_{α₁ v₁ + α₂ v₂} = α₁ H_{v₁} + α₂ H_{v₂}`. -/
theorem frameBasicVec_linear (a₁ a₂ : ℝ) (v₁ v₂ : Fin (1 + n) → ℝ)
    (u : RestrictedFrameBundle hg τ_or o) :
    frameBasicVec (a₁ • v₁ + a₂ • v₂) u =
      a₁ • frameBasicVec v₁ u + a₂ • frameBasicVec v₂ u := by
  refine frameTangentVec_ext ?_ ?_
  · change u.2.1 (a₁ • v₁ + a₂ • v₂) = a₁ • u.2.1 v₁ + a₂ • u.2.1 v₂
    simp [map_add, map_smul]
  · change (0 : lorentzLieSubalgebra n) =
      a₁ • (0 : lorentzLieSubalgebra n) + a₂ • (0 : lorentzLieSubalgebra n)
    simp

/-- Right-equivariance of basic horizontal vector fields:
`d(R_A)_u(H_v(u)) = H_{A⁻¹ v}(u · A)`. -/
theorem frameRightActionPushforward_frameBasicVec (u : RestrictedFrameBundle hg τ_or o)
    (A : RestrictedLorentzGroup n) (v : Fin (1 + n) → ℝ) :
    frameRightActionPushforward u A (frameBasicVec v u) =
      frameBasicVec (A⁻¹.1.val *ᵥ v) (frameRightAction u A) := by
  refine frameTangentVec_ext ?_ ?_
  · let f : (Fin (1 + n) → ℝ) ≃ₗ[ℝ] TangentSpace I u.1 := u.2.1
    have hmul : A.1.val *ᵥ (A⁻¹.1.val *ᵥ v) = (A.1.val * A⁻¹.1.val) *ᵥ v :=
      Matrix.mulVec_mulVec v A.1.val A⁻¹.1.val
    change f v = f (A.1.val *ᵥ (A⁻¹.1.val *ᵥ v))
    rw [hmul, ← Units.val_mul, Subgroup.coe_inv, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  · ext I J
    change (A⁻¹.1.val * (0 : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ) * A.1.val) I J =
      ((0 : Matrix (Fin (1 + n)) (Fin (1 + n)) ℝ)) I J
    simp

/-! ### 3. Theorem 1 (`TGeodesics`) & Theorem 2 (`TParallelization`) -/

/-- A smooth lift `ũ(s) = (γ(s), f(s))` of a curve `γ : ℝ → M` to `SO⁺(M)` on `sSet : Set ℝ` is
**Levi-Civita horizontal** if each frame leg `s ↦ f(s)(e_J)` is parallel along `γ` on `sSet`. -/
@[expose] def IsHorizontalFrameLiftOn (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    (uLift : ℝ → RestrictedFrameBundle hg τ_or o) (sSet : Set ℝ) : Prop :=
  MDifferentiableOn 𝓘(ℝ, ℝ) I (fun s ↦ (uLift s).1) sSet ∧
    ∀ J : Fin (1 + n),
      g.leviCivitaConnection.alongCurveWithin (fun s ↦ (uLift s).1)
        (fun s ↦ frameBasisVec (uLift s) J) sSet = 0

/-- **Theorem 1 (`\label{TGeodesics}`, Geodesics)**:
Let `ũ` be a horizontal lift of a smooth curve `γ = π ∘ ũ` to `SO⁺(M)` on an open interval `sSet`.
Then `γ` is a geodesic of `(M, g)` if and only if there exists a constant vector
`v = ∑_I v^I e_I ∈ ℝ^{1+n}` such that `ũ'(s) = ∑_I v^I H_I(ũ(s))` along `sSet`. -/
theorem isPseudoGeodesicCurveOn_iff_frameBasicVec
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {hg : IsLorentzianMetric n g} {τ_or : TimeOrientation g}
    {o : TauCeti.Manifold.Orientation I M (Fin (1 + n))}
    {uLift : ℝ → RestrictedFrameBundle hg τ_or o} {sSet : Set ℝ}
    (hs : IsOpen sSet) (hconn : IsPreconnected sSet)
    (hhoriz : IsHorizontalFrameLiftOn g uLift sSet)
    (hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun s ↦ (uLift s).1) sSet)
    (hleg_smooth : ∀ J : Fin (1 + n),
      ContMDiffOn 𝓘(ℝ, ℝ) I.tangent ∞
        (fun s ↦ TotalSpace.mk' E (uLift s).1 (frameBasisVec (uLift s) J)) sSet) :
    g.IsPseudoGeodesicCurveOn (fun s ↦ (uLift s).1) sSet ↔
      ∃ v : Fin (1 + n) → ℝ, ∀ s ∈ sSet,
        (⟨curveVelocityWithin I (fun r ↦ (uLift r).1) sSet s, 0⟩ :
          FrameTangentVec (uLift s)) =
          ∑ J : Fin (1 + n), v J • frameBasicBasisVec J (uLift s) := by
  let γ : ℝ → M := fun s ↦ (uLift s).1
  have hsum_basis : ∀ (s : ℝ) (v : Fin (1 + n) → ℝ),
      (∑ J : Fin (1 + n), v J • frameBasicBasisVec J (uLift s)) =
        ⟨(uLift s).2.1 v, 0⟩ := by
    intro s v
    refine frameTangentVec_ext ?_ ?_
    · rw [sum_frameTangentVec_baseVec]
      have hv : v = ∑ J : Fin (1 + n), v J • Pi.single J 1 := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hv, map_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      change v J • (uLift s).2.1 (Pi.single J 1) = (uLift s).2.1 (v J • Pi.single J 1)
      exact (map_smul (uLift s).2.1 (v J) (Pi.single J 1)).symm
    · rw [sum_frameTangentVec_vertGen]
      apply Finset.sum_eq_zero
      intro J _
      change v J • (0 : lorentzLieSubalgebra n) = 0
      exact smul_zero (v J)
  constructor
  · intro hgeo
    have hcoeff_deriv : ∀ J : Fin (1 + n), ∀ s ∈ sSet,
        HasDerivWithinAt
          (fun r ↦ minkowskiSign n J *
            g (γ r) (frameBasisVec (uLift r) J) (curveVelocityWithin I γ sSet r))
          0 sSet s := by
      intro J s hs_mem
      have hmem := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)
      have hleg_diff : MDifferentiableOn 𝓘(ℝ, ℝ) I.tangent
          (fun r ↦ TotalSpace.mk' E (γ r) (frameBasisVec (uLift r) J)) sSet :=
        (hleg_smooth J).mdifferentiableOn (by simp)
      have hV := differentiableWithinAt_sectionCoord γ (fun r ↦ frameBasisVec (uLift r) J)
        (hleg_diff s hs_mem) hmem
      have hW := differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs.uniqueDiffOn
        (hγ_smooth.of_le (by norm_num)) hs_mem hmem
      have hprod := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
        |>.hasDerivWithinAt_apply_alongCurveWithin (hhoriz.1 s hs_mem) hV hW
      have hpar : g.leviCivitaConnection.alongCurveWithin γ
          (fun r ↦ frameBasisVec (uLift r) J) sSet s = 0 := by
        rw [hhoriz.2 J]; rfl
      rw [hpar, map_zero, zero_apply, zero_add,
        ← accelerationWithin_def, hgeo.accelerationWithin_eq_zero s hs_mem,
        map_zero] at hprod
      simpa only [mul_zero] using hprod.const_mul (minkowskiSign n J)
    rcases Set.eq_empty_or_nonempty sSet with rfl | ⟨s₀, hs₀⟩
    · exact ⟨0, fun _ h ↦ absurd h (Set.notMem_empty _)⟩
    · let v : Fin (1 + n) → ℝ := fun J ↦
        minkowskiSign n J *
          g (γ s₀) (frameBasisVec (uLift s₀) J) (curveVelocityWithin I γ sSet s₀)
      refine ⟨v, fun s hs_mem ↦ ?_⟩
      rw [hsum_basis]
      refine frameTangentVec_ext ?_ rfl
      dsimp only [FrameTangentVec.baseVec]
      apply ((Pi.basisFun ℝ (Fin (1 + n))).map (uLift s).2.1).ext_elem
      intro J
      have hrepr : ∀ (r : ℝ) (w : TangentSpace I (γ r)),
          ((Pi.basisFun ℝ (Fin (1 + n))).map (uLift r).2.1).repr w J =
            minkowskiSign n J * g (γ r) (frameBasisVec (uLift r) J) w := by
        intro r w
        have hw : w = ∑ K : Fin (1 + n),
            ((Pi.basisFun ℝ (Fin (1 + n))).map (uLift r).2.1).repr w K •
              frameBasisVec (uLift r) K := by
          have hs_sum := (((Pi.basisFun ℝ (Fin (1 + n))).map (uLift r).2.1).sum_repr w).symm
          simpa [Module.Basis.map_apply, Pi.basisFun_apply, frameBasisVec] using hs_sum
        conv_rhs => rw [hw]
        simp only [γ, map_sum, map_smul, smul_eq_mul, g_frameBasisVec]
        rw [Finset.sum_eq_single J]
        · simp only [minkowskiMetricMatrix_def, Matrix.diagonal_apply, ite_true]
          rw [mul_left_comm, minkowskiSign_mul_self, mul_one]
        · intro b _ hb; simp [minkowskiMetricMatrix_def, hb.symm]
        · intro h; exact absurd (Finset.mem_univ J) h
      rw [hrepr s]
      have hconst := hconn.eq_of_hasDerivWithinAt_zero
        (fun r hr ↦ hcoeff_deriv J r hr) hs_mem hs₀
      rw [hconst]
      simp [v]
  · rintro ⟨v, hv⟩
    refine ⟨hs.uniqueDiffOn, hγ_smooth.of_le (by norm_num), fun s hs_mem ↦ ?_⟩
    have hvel : ∀ r ∈ sSet,
        curveVelocityWithin I γ sSet r =
          ∑ J : Fin (1 + n), v J • frameBasisVec (uLift r) J := by
      intro r hr
      have h1 := congrArg FrameTangentVec.baseVec (hv r hr)
      rw [hsum_basis] at h1
      dsimp only [FrameTangentVec.baseVec] at h1
      have hv_exp : v = ∑ J : Fin (1 + n), v J • Pi.single J 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [h1, hv_exp, map_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hv_J : (∑ K : Fin (1 + n), v K • Pi.single K 1) J = v J := by
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv_J]
      exact map_smul (uLift r).2.1 (v J) (Pi.single J 1)
    let Wvel : ∀ r : ℝ, TangentSpace I (γ r) :=
      fun r ↦ ∑ J : Fin (1 + n), v J • frameBasisVec (uLift r) J
    have hev : (fun r ↦ curveVelocityWithin I γ sSet r) =ᶠ[𝓝[sSet] s] Wvel :=
      Filter.eventuallyEq_of_mem (self_mem_nhdsWithin) hvel
    rw [accelerationWithin_def,
      CovariantDerivative.alongCurveWithin_congr g.leviCivitaConnection γ
        (V := curveVelocityWithin I γ sSet) (W := Wvel) hev (hvel s hs_mem)]
    have hmem_s := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ s)
    dsimp only [Wvel]
    rw [g.leviCivitaConnection.alongCurveWithin_sum γ
      Finset.univ (fun J r ↦ v J • frameBasisVec (uLift r) J) (fun J _ ↦ by
        rw [show (fun r ↦ v J • frameBasisVec (uLift r) J) =
            ((fun _ : ℝ ↦ v J) • fun r ↦ frameBasisVec (uLift r) J) from rfl,
          sectionCoord_smul]
        exact (differentiableWithinAt_const (v J)).smul
          (differentiableWithinAt_sectionCoord γ (fun r ↦ frameBasisVec (uLift r) J)
            ((hleg_smooth J).mdifferentiableOn (by simp) s hs_mem) hmem_s))]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    rw [g.leviCivitaConnection.alongCurveWithin_const_smul]
    have hpar : g.leviCivitaConnection.alongCurveWithin γ
        (fun r ↦ frameBasisVec (uLift r) J) sSet s = 0 := by
      rw [hhoriz.2 J]; rfl
    rw [hpar, smul_zero]

/-- **Theorem 2 (`\label{TParallelization}`, Parallelization of `SO⁺(M)`)**:
At every frame `u ∈ SO⁺(M)`, the `(1 + n)` basic horizontal vectors `H_I(u)` (`0 ≤ I ≤ n`),
`n` boost vectors `V_i(u)` (`1 ≤ i ≤ n`), and `n(n - 1)/2` rotation vectors `V_{ij}(u)`
(`1 ≤ i < j ≤ n`) form a basis of `T_u SO⁺(M)`. -/
def frameParallelizationBasis (u : RestrictedFrameBundle hg τ_or o) :
    Module.Basis
      ((Fin (1 + n)) ⊕ {p : Fin (1 + n) × Fin (1 + n) // p.1 < p.2})
      ℝ (FrameTangentVec u) where
  repr :=
    { toFun := fun W ↦
        Finsupp.equivFunOnFinite.symm
          fun idx : (Fin (1 + n)) ⊕ {p : Fin (1 + n) × Fin (1 + n) // p.1 < p.2} ↦
            match idx with
            | Sum.inl I => frameSolderingForm u W I
            | Sum.inr p => minkowskiSign n p.1.2 * W.vertGen.1 p.1.1 p.1.2
      invFun := fun c ↦
        ⟨u.2.1 (fun I ↦ c (Sum.inl I)),
          ∑ p : {p : Fin (1 + n) × Fin (1 + n) // p.1 < p.2},
            c (Sum.inr p) • lorentzGenerator n p.1.1 p.1.2⟩
      left_inv := by
        intro W
        refine frameTangentVec_ext ?_ ?_
        · dsimp only [FrameTangentVec.baseVec]
          have hsol : (fun I ↦ (Finsupp.equivFunOnFinite.symm
              fun idx : (Fin (1 + n)) ⊕ {p : Fin (1 + n) × Fin (1 + n) // p.1 < p.2} ↦
                match idx with
                | Sum.inl I => frameSolderingForm u W I
                | Sum.inr p => minkowskiSign n p.1.2 * W.vertGen.1 p.1.1 p.1.2)
              (Sum.inl I)) = frameSolderingForm u W := by
            ext I
            rw [Finsupp.equivFunOnFinite_symm_apply_apply]
          rw [hsol]
          exact u.2.1.apply_symm_apply W.baseVec
        · ext I J
          dsimp only [FrameTangentVec.vertGen]
          rw [coe_sum_lorentzLieSubalgebra]
          simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
            Finsupp.equivFunOnFinite_symm_apply_apply]
          have hskew := congrFun (congrFun ((mem_lorentzLieSubalgebra_iff n W.vertGen.1).mp
            W.vertGen.2) I) J
          simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
            minkowskiMetricMatrix_def, Matrix.diagonal_apply, Matrix.zero_apply] at hskew
          rw [Finset.sum_eq_single J, Finset.sum_eq_single I] at hskew
          · simp only [ite_true] at hskew
            rcases lt_trichotomy I J with hlt | rfl | hgt
            · rw [Finset.sum_eq_single ⟨(I, J), hlt⟩]
              · simp only [lorentzGenerator_coe, lorentzGeneratorMatrix_apply, ite_true,
                  hlt.ne, ite_false, one_mul, mul_one, zero_mul, mul_zero, sub_zero]
                rw [mul_comm (minkowskiSign n J), mul_assoc, minkowskiSign_mul_self, mul_one]
              · intro b _ hb
                simp only [lorentzGenerator_coe, lorentzGeneratorMatrix_apply]
                have hne : b.1 ≠ (I, J) := fun h ↦ hb (Subtype.ext h)
                have h1 : ¬(I = b.1.1 ∧ b.1.2 = J) := fun ⟨a, b'⟩ ↦ hne (Prod.ext a.symm b')
                have h2 : ¬(I = b.1.2 ∧ b.1.1 = J) := by
                  rintro ⟨rfl, rfl⟩; exact lt_asymm hlt b.2
                split_ifs <;> simp_all
              · intro h; exact absurd (Finset.mem_univ _) h
            · have hdiag : W.vertGen.1 I I * minkowskiSign n I +
                  minkowskiSign n I * W.vertGen.1 I I = 0 := hskew
              have hne : minkowskiSign n I ≠ 0 :=
                left_ne_zero_of_mul_eq_one (minkowskiSign_mul_self n I)
              have h0 : W.vertGen.1 I I = 0 := by
                have h2 : 2 * minkowskiSign n I * W.vertGen.1 I I = 0 := by linarith
                exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hne)
              rw [h0]
              apply Finset.sum_eq_zero
              intro b _
              have hbne : b.1.1 ≠ b.1.2 := b.2.ne
              have hdiag_gen : lorentzGeneratorMatrix n b.1.1 b.1.2 I I = 0 := by
                rw [lorentzGeneratorMatrix_apply]
                by_cases h1 : I = b.1.1
                · simp only [h1, hbne, hbne.symm, ↓reduceIte, mul_zero, zero_mul, sub_self]
                · simp only [h1, Ne.symm h1, ↓reduceIte, mul_zero, zero_mul, sub_self]
              rw [lorentzGenerator_coe, hdiag_gen, mul_zero]
            · rw [Finset.sum_eq_single ⟨(J, I), hgt⟩]
              · simp only [lorentzGenerator_coe, lorentzGeneratorMatrix_apply, hgt.ne.symm,
                  ite_true, ite_false, one_mul, mul_one, zero_mul, mul_zero,
                  zero_sub, mul_neg]
                have hrel : W.vertGen.1 J I * minkowskiSign n J =
                    -(minkowskiSign n I * W.vertGen.1 I J) := by linarith
                calc -(minkowskiSign n I * W.vertGen.1 J I * minkowskiSign n J)
                    = -((W.vertGen.1 J I * minkowskiSign n J) * minkowskiSign n I) := by ring
                  _ = -((-(minkowskiSign n I * W.vertGen.1 I J)) * minkowskiSign n I) := by
                      rw [hrel]
                  _ = minkowskiSign n I * minkowskiSign n I * W.vertGen.1 I J := by ring
                  _ = W.vertGen.1 I J := by rw [minkowskiSign_mul_self, one_mul]
              · intro b _ hb
                simp only [lorentzGenerator_coe, lorentzGeneratorMatrix_apply]
                have hne : b.1 ≠ (J, I) := fun h ↦ hb (Subtype.ext h)
                have h1 : ¬(I = b.1.1 ∧ b.1.2 = J) := by
                  rintro ⟨rfl, rfl⟩; exact lt_asymm hgt b.2
                have h2 : ¬(I = b.1.2 ∧ b.1.1 = J) := fun ⟨a, b'⟩ ↦ hne (Prod.ext b' a.symm)
                split_ifs <;> simp_all
              · intro h; exact absurd (Finset.mem_univ _) h
          · intro b _ hb; simp [hb.symm]
          · intro h; exact absurd (Finset.mem_univ I) h
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ J) h
      right_inv := by
        intro c
        ext idx
        rw [Finsupp.equivFunOnFinite_symm_apply_apply]
        rcases idx with I | p
        · exact congrFun (u.2.1.symm_apply_apply (fun K ↦ c (Sum.inl K))) I
        · rw [coe_sum_lorentzLieSubalgebra]
          simp only [Matrix.sum_apply, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single p]
          · have hlt := p.2
            simp only [lorentzGenerator_coe, lorentzGeneratorMatrix_apply, ite_true, hlt.ne,
              ite_false, one_mul, mul_one, zero_mul, mul_zero, sub_zero]
            rw [mul_left_comm, minkowskiSign_mul_self, mul_one]
          · intro b _ hb
            simp only [lorentzGenerator_coe, lorentzGeneratorMatrix_apply]
            have hne : b.1 ≠ p.1 := fun h ↦ hb (Subtype.ext h)
            have h1 : ¬(p.1.1 = b.1.1 ∧ b.1.2 = p.1.2) := fun ⟨a, b'⟩ ↦ hne (Prod.ext a.symm b')
            have h2 : ¬(p.1.1 = b.1.2 ∧ b.1.1 = p.1.2) := by
              rintro ⟨h2a, h2b⟩
              have hlt1 : p.1.1 < p.1.2 := p.2
              have hlt2 : b.1.1 < b.1.2 := b.2
              rw [h2a, ← h2b] at hlt1
              exact lt_asymm hlt1 hlt2
            split_ifs <;> simp_all
          · intro h; exact absurd (Finset.mem_univ _) h
      map_add' := fun W₁ W₂ ↦ by
        ext idx
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.add_apply]
        rcases idx with I | p
        · simp [map_add]
        · change minkowskiSign n p.1.2 * (W₁.vertGen.1 p.1.1 p.1.2 + W₂.vertGen.1 p.1.1 p.1.2) =
            minkowskiSign n p.1.2 * W₁.vertGen.1 p.1.1 p.1.2 +
              minkowskiSign n p.1.2 * W₂.vertGen.1 p.1.1 p.1.2
          ring
      map_smul' := fun r W ↦ by
        ext idx
        simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rcases idx with I | p
        · simp [map_smul]
        · change minkowskiSign n p.1.2 * (r * W.vertGen.1 p.1.1 p.1.2) =
            r * (minkowskiSign n p.1.2 * W.vertGen.1 p.1.1 p.1.2)
          ring }

/-- The basis elements of `frameParallelizationBasis u` are `H_I(u)` on `Sum.inl I` and
`λ(X_{IJ})(u)` on `Sum.inr ⟨(I, J), _⟩`. -/
theorem frameParallelizationBasis_apply (u : RestrictedFrameBundle hg τ_or o)
    (idx : (Fin (1 + n)) ⊕ {p : Fin (1 + n) × Fin (1 + n) // p.1 < p.2}) :
    frameParallelizationBasis u idx = match idx with
      | Sum.inl I => frameBasicBasisVec I u
      | Sum.inr p => frameFundamentalVec (lorentzGenerator n p.1.1 p.1.2) u := by
  classical
  change (frameParallelizationBasis u).repr.symm (Finsupp.single idx 1) = _
  dsimp only [frameParallelizationBasis, LinearEquiv.coe_symm_mk]
  rcases idx with I | p
  · refine frameTangentVec_ext ?_ ?_
    · dsimp only [FrameTangentVec.baseVec, frameBasicBasisVec, frameBasicVec]
      refine congrArg u.2.1 ?_
      ext I₁
      simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    · ext I₁ J₁
      simp [frameBasicBasisVec, frameBasicVec]
  · refine frameTangentVec_ext ?_ ?_
    · change u.2.1 (fun I₁ ↦ (Finsupp.single (Sum.inr p) (1 : ℝ)) (Sum.inl I₁)) = 0
      have hzero : (fun I₁ : Fin (1 + n) ↦
          (Finsupp.single (Sum.inr p) (1 : ℝ)) (Sum.inl I₁)) = 0 := by
        ext I₁; simp
      rw [hzero, map_zero]
    · ext I₁ J₁
      simp only [frameFundamentalVec, coe_sum_lorentzLieSubalgebra, Matrix.sum_apply,
        SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, lorentzGenerator_coe]
      rw [Finset.sum_eq_single p]
      · simp
      · intro b _ hb
        have hne : (Sum.inr b : (Fin (1 + n)) ⊕ {q : Fin (1 + n) × Fin (1 + n) // q.1 < q.2}) ≠
            Sum.inr p := fun h ↦ hb (Sum.inr.inj h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ p) h

end FrameTangentAlgebra

end FrameBundleGeometry

end Papers.arxiv_2403_12270
