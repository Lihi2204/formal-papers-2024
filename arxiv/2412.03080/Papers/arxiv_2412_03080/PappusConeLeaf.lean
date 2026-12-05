module
/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yunhi Cho and Hyounggyu Choi, "Uniqueness of non-Euclidean Mass Center System and Generalized
Pappus' Centroid Theorems in Three Geometries", arXiv:2412.03080 (v1),
https://arxiv.org/abs/2412.03080. Original paper copyright (c) 2024 Yunhi Cho and Hyounggyu Choi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2412_03080/README.md.
-/

public import Papers.arxiv_2412_03080.PappusConeFrame

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Cone Leaf Embedding, Measure Transport, and Closed-Ball Finiteness

Isometric hyperplane leaf embeddings `coneLeafEmbed` along `coneAxisCurve G m t`, transport of
Hausdorff measure, integrability, total mass, ambient integral material vectors, and centered
masses across `ModelSpace G m → ModelSpace G (m + 1)`, together with unified finite-measure and
integrability criteria for subsets of geodesic balls across all dimensions `1 ≤ n` in
$\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.coneAxisPolarVec`,
  `Papers.arxiv_2412_03080.coneHyperplane`,
  `Papers.arxiv_2412_03080.coneLeafCLM`,
  `Papers.arxiv_2412_03080.coneLeafEmbed`:
  hyperplanar slice along `coneAxisCurve` and canonical isometric embedding.
* `Papers.arxiv_2412_03080.coneLeafEmbed_closedBall`,
  `Papers.arxiv_2412_03080.isRightAngleAt_coneLeafEmbed`,
  `Papers.arxiv_2412_03080.geodesicAngle_coneLeafEmbed`,
  `Papers.arxiv_2412_03080.coneLeafEmbed_stdParamModel_euclidean`,
  `Papers.arxiv_2412_03080.coneLeafEmbed_stdParamModel_ne_euclidean`:
  compatibility of `coneLeafEmbed` with balls, right angles, and Pappus leaf parametrizations.
* `Papers.arxiv_2412_03080.integrableOn_one_coneLeafEmbed_image`,
  `Papers.arxiv_2412_03080.manifoldTotalMass_coneLeafEmbed_image`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_coneLeafEmbed_image`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_coneLeafEmbed_image`,
  `Papers.arxiv_2412_03080.manifoldIntegralVec_coneLeafEmbed_image_of_eq_smul`,
  `Papers.arxiv_2412_03080.manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul`:
  measure, integral, and centered-mass invariance under `coneLeafEmbed`.
* `Papers.arxiv_2412_03080.euclideanHausdorffMeasure_closedBall_lt_top`,
  `Papers.arxiv_2412_03080.isBounded_and_integrableOn_one_of_subset_closedBall`:
  finite Hausdorff measure and unit-density integrability on subsets of geodesic balls (`1 ≤ n`).

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`,
  Subsections 5.4.2–5.4.4 (lines 2317–2428).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2412_03080

open Bornology Filter Function Matrix MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Axis Hyperplane and Isometric Leaf Embedding -/

/-- Polar vector `PolarVector (coneAxisCurve G m t)` with unit normal `coneAxisNormal G m t`. -/
def coneAxisPolarVec {G : GeometryKind} (_hG : G ≠ .euclidean) (m : ℕ) (t : ℝ) :
    PolarVector (coneAxisCurve G m t) where
  vec := coneAxisNormal G m t
  mem_tangent := coneAxisNormal_mem_tangentSpaceAt G m t
  unit_bilin := ambientBilin_coneAxisNormal_self G m t

@[simp, grind =] theorem vec_coneAxisPolarVec {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ)
    (t : ℝ) : (coneAxisPolarVec hG m t).vec = coneAxisNormal G m t := by rfl

/-- Hyperplanar slice through `coneAxisCurve G m t` orthogonal to `coneAxisNormal G m t`
in $\mathbb{E}^{m+1}, \mathbb{S}^{m+1}$, or $\mathbb{H}^{m+1}$. -/
def coneHyperplane (G : GeometryKind) (m : ℕ) (t : ℝ) : Set (ModelSpace G (m + 1)) :=
  if hG : G = .euclidean then
    {q | ⟪q.val - (coneAxisCurve G m t).val, coneAxisNormal G m t⟫ = 0}
  else hyperplaneAt hG (coneAxisPolarVec hG m t)

theorem coneHyperplane_euclidean (m : ℕ) (t : ℝ) :
    coneHyperplane .euclidean m t =
      {q | ⟪q.val - (coneAxisCurve .euclidean m t).val, coneAxisNormal .euclidean m t⟫ = 0} := by
  simp only [coneHyperplane, ↓reduceDIte]

theorem coneHyperplane_of_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ)
    (t : ℝ) : coneHyperplane G m t = hyperplaneAt hG (coneAxisPolarVec hG m t) := by
  simp only [coneHyperplane, hG, ↓reduceDIte]

theorem mem_coneHyperplane_euclidean_iff (m : ℕ) (t : ℝ) (q : ModelSpace .euclidean (m + 1)) :
    q ∈ coneHyperplane .euclidean m t ↔ q.val (Fin.last m).castSucc = t := by
  rw [coneHyperplane_euclidean, Set.mem_ofPred_eq, PiLp.inner_apply, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc]
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, coneAxisNormal_last, ↓reduceIte,
    add_zero, coneAxisNormal_castSucc_castSucc, val_coneAxisCurve_castSucc_castSucc,
    sub_zero, zero_mul, Finset.sum_const_zero, zero_add, coneAxisNormal_last_castSucc,
    cosX_euclidean, one_mul, val_coneAxisCurve_last_castSucc, sinX_euclidean]
  exact sub_eq_zero

/-- Continuous linear map `Ambient m →L[ℝ] Ambient (m + 1)` realizing the slice hyperplane at
parameter `t` along `coneAxisCurve G m t`. -/
def coneLeafCLM (G : GeometryKind) (m : ℕ) (t : ℝ) : Ambient m →L[ℝ] Ambient (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        if G = .euclidean then
          WithLp.toLp 2 (Fin.snoc (Fin.snoc (fun i : Fin m ↦ v i.castSucc)
            (t * v (Fin.last m))) (v (Fin.last m)))
        else
          WithLp.toLp 2 (coneAxisFrame G m t *ᵥ Fin.cons 0 (WithLp.ofLp v))
      map_add' := fun x y ↦ by
        split_ifs
        · ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i <;>
            simp [mul_add]
        · ext i; change (coneAxisFrame G m t *ᵥ Fin.cons 0 (WithLp.ofLp x + WithLp.ofLp y)) i = _
          rw [show Fin.cons (0 : ℝ) (WithLp.ofLp x + WithLp.ofLp y) =
            (Fin.cons (0 : ℝ) (WithLp.ofLp x) : Fin (m + 2) → ℝ) +
              Fin.cons (0 : ℝ) (WithLp.ofLp y) by
              ext k; exact Fin.cases (by simp) (fun _ ↦ rfl) k, Matrix.mulVec_add]; rfl
      map_smul' := fun r x ↦ by
        split_ifs
        · ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i <;>
            simp [mul_left_comm]
        · ext i; change (coneAxisFrame G m t *ᵥ Fin.cons 0 (r • WithLp.ofLp x)) i = _
          rw [show Fin.cons (0 : ℝ) (r • WithLp.ofLp x) =
            r • (Fin.cons (0 : ℝ) (WithLp.ofLp x) : Fin (m + 2) → ℝ) by
              ext k; exact Fin.cases (by simp) (fun _ ↦ rfl) k, Matrix.mulVec_smul]; rfl }

theorem coneLeafCLM_euclidean (m : ℕ) (t : ℝ) (v : Ambient m) :
    coneLeafCLM .euclidean m t v =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin m ↦ v i.castSucc)
          (t * v (Fin.last m))) (v (Fin.last m))) := by
  simp only [coneLeafCLM, ↓reduceIte]; rfl

theorem coneLeafCLM_of_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ) (t : ℝ)
    (v : Ambient m) :
    coneLeafCLM G m t v =
      WithLp.toLp 2 (coneAxisFrame G m t *ᵥ Fin.cons 0 (WithLp.ofLp v)) := by
  simp only [coneLeafCLM, hG, ↓reduceIte]; rfl

private def coneLeafLeftInvCLM (G : GeometryKind) (m : ℕ) (t : ℝ) :
    Ambient (m + 1) →L[ℝ] Ambient m :=
  let F := coneAxisFrame G m t
  let M : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    gramMatrix G (m + 1) * Fᵀ * gramMatrix G (m + 1)
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦
        if G = .euclidean then
          WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ w i.castSucc.castSucc) (w (Fin.last (m + 1))))
        else
          WithLp.toLp 2 (fun j : Fin (m + 1) ↦ (M *ᵥ WithLp.ofLp w) j.succ)
      map_add' := fun x y ↦ by
        split_ifs
        · ext i; refine Fin.lastCases (by simp) (fun k ↦ by simp) i
        · ext j; change (M *ᵥ (WithLp.ofLp x + WithLp.ofLp y)) j.succ = _
          rw [Matrix.mulVec_add]; rfl
      map_smul' := fun r x ↦ by
        split_ifs
        · ext i; refine Fin.lastCases (by simp) (fun k ↦ by simp) i
        · ext j; change (M *ᵥ (r • WithLp.ofLp x)) j.succ = _
          rw [Matrix.mulVec_smul]; rfl }

private lemma coneLeafLeftInvCLM_euclidean (m : ℕ) (t : ℝ) (w : Ambient (m + 1)) :
    coneLeafLeftInvCLM .euclidean m t w =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (fun i : Fin m ↦ w i.castSucc.castSucc) (w (Fin.last (m + 1)))) := by
  simp only [coneLeafLeftInvCLM, ↓reduceIte]; rfl

private lemma coneLeafLeftInvCLM_of_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (t : ℝ) (w : Ambient (m + 1)) :
    coneLeafLeftInvCLM G m t w =
      WithLp.toLp 2 (fun j : Fin (m + 1) ↦
        ((gramMatrix G (m + 1) * (coneAxisFrame G m t)ᵀ * gramMatrix G (m + 1)) *ᵥ
          WithLp.ofLp w) j.succ) := by
  simp only [coneLeafLeftInvCLM, hG, ↓reduceIte]; rfl

private lemma coneLeafLeftInvCLM_comp (G : GeometryKind) (m : ℕ) (t : ℝ) (v : Ambient m) :
    coneLeafLeftInvCLM G m t (coneLeafCLM G m t v) = v := by
  by_cases hG : G = .euclidean
  · subst hG
    rw [coneLeafCLM_euclidean, coneLeafLeftInvCLM_euclidean]
    ext i; refine Fin.lastCases (by simp) (fun k ↦ by simp) i
  · rw [coneLeafCLM_of_ne_euclidean hG, coneLeafLeftInvCLM_of_ne_euclidean hG]
    have hF := isJOrthonormal_coneAxisFrame G m t
    have h1 : gramMatrix G (m + 1) * ((coneAxisFrame G m t)ᵀ * gramMatrix G (m + 1) *
        coneAxisFrame G m t) = gramMatrix G (m + 1) * gramMatrix G (m + 1) := by
      rw [(isJOrthonormal_def G _).mp hF]
    rw [gramMatrix_mul_self] at h1
    have hinv : (gramMatrix G (m + 1) * (coneAxisFrame G m t)ᵀ * gramMatrix G (m + 1)) *
        coneAxisFrame G m t = 1 := by
      simpa [Matrix.mul_assoc] using h1
    ext j
    simp only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Fin.cons_succ]

private lemma ambientBilin_coneLeafCLM {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ) (t : ℝ)
    (u v : Ambient m) :
    ambientBilin G (m + 1) (coneLeafCLM G m t u) (coneLeafCLM G m t v) = ambientBilin G m u v := by
  rw [coneLeafCLM_of_ne_euclidean hG, coneLeafCLM_of_ne_euclidean hG]
  let u' : Ambient (m + 1) := WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp u))
  let v' : Ambient (m + 1) := WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp v))
  rw [show (WithLp.toLp 2 (coneAxisFrame G m t *ᵥ Fin.cons 0 (WithLp.ofLp u)) : Ambient (m + 1)) =
      WithLp.toLp 2 (coneAxisFrame G m t *ᵥ WithLp.ofLp u') from rfl,
    show (WithLp.toLp 2 (coneAxisFrame G m t *ᵥ Fin.cons 0 (WithLp.ofLp v)) : Ambient (m + 1)) =
      WithLp.toLp 2 (coneAxisFrame G m t *ᵥ WithLp.ofLp v') from rfl,
    ambientBilin_mulVec_of_isJOrthonormal (isJOrthonormal_coneAxisFrame G m t),
    ambientBilin_apply, Fin.sum_univ_succ, ambientBilin_apply]
  have hz : u' (Fin.castSucc 0) * v' (Fin.castSucc 0) = 0 := by simp [u', v']
  rw [hz, zero_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (congrArg (deltaSign G * ·) ?_)
  · have hi : i.succ.castSucc = i.castSucc.succ := rfl
    change u' i.succ.castSucc * v' i.succ.castSucc = u i.castSucc * v i.castSucc
    rw [hi]; simp [u', v']
  · have hl : Fin.last (m + 1) = (Fin.last m).succ := rfl
    change u' (Fin.last (m + 1)) * v' (Fin.last (m + 1)) = u (Fin.last m) * v (Fin.last m)
    rw [hl]; simp [u', v']

private lemma coneLeafCLM_mem_modelSet (G : GeometryKind) (m : ℕ) (t : ℝ)
    (q : ModelSpace G m) : coneLeafCLM G m t q.val ∈ modelSet G (m + 1) := by
  cases G
  · rw [mem_modelSet_euclidean, coneLeafCLM_euclidean]; simp [q.last_val_euclidean]
  · rw [mem_modelSet_spherical, ambientBilin_coneLeafCLM (by decide)]
    exact q.ambientBilin_val_self_spherical
  · rw [mem_modelSet_hyperbolic, ambientBilin_coneLeafCLM (by decide)]
    refine ⟨q.ambientBilin_val_self_hyperbolic, ?_⟩
    rw [coneLeafCLM_of_ne_euclidean (by decide), WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.cons_zero, mul_zero, zero_add, Fin.succ_last]
    have hzero : ∑ i : Fin m, coneAxisFrame .hyperbolic m t (Fin.last (m + 1)) i.castSucc.succ *
        (Fin.cons (0 : ℝ) (WithLp.ofLp q.val) : Fin (m + 2) → ℝ) i.castSucc.succ = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [← colVec_apply (coneAxisFrame .hyperbolic m t) i.castSucc.succ (Fin.last (m + 1)),
          colVec_coneAxisFrame_castSucc_succ]; simp [Fin.castSucc_ne_last]
    rw [hzero, zero_add,
      ← colVec_apply (coneAxisFrame .hyperbolic m t) (Fin.last (m + 1)) (Fin.last (m + 1)),
      colVec_coneAxisFrame_last_of_ne_euclidean (by decide),
      val_coneAxisCurve_last, cosX_hyperbolic, ← Fin.succ_last, Fin.cons_succ]
    exact mul_pos (Real.cosh_pos t) q.last_val_pos_hyperbolic

/-- Canonical isometric embedding `ModelSpace G m → ModelSpace G (m + 1)` onto the slice
hyperplane `coneHyperplane G m t`. -/
def coneLeafEmbed (G : GeometryKind) (m : ℕ) (t : ℝ) (q : ModelSpace G m) :
    ModelSpace G (m + 1) :=
  ⟨coneLeafCLM G m t q.val, coneLeafCLM_mem_modelSet G m t q⟩

@[simp, grind =] theorem val_coneLeafEmbed (G : GeometryKind) (m : ℕ) (t : ℝ)
    (q : ModelSpace G m) : (coneLeafEmbed G m t q).val = coneLeafCLM G m t q.val := by rfl

/-- `coneLeafEmbed G m t` is an intrinsic metric isometry across all three geometries. -/
theorem isometry_coneLeafEmbed (G : GeometryKind) (m : ℕ) (t : ℝ) :
    Isometry (coneLeafEmbed G m t) := by
  refine Isometry.of_dist_eq fun p q ↦ ?_
  cases G
  · rw [ModelSpace.dist_euclidean_eq, ModelSpace.dist_euclidean_eq, val_coneLeafEmbed,
      val_coneLeafEmbed, coneLeafCLM_euclidean, coneLeafCLM_euclidean]
    have hlast : p.val (Fin.last m) = 1 ∧ q.val (Fin.last m) = 1 :=
      ⟨p.last_val_euclidean, q.last_val_euclidean⟩
    have hsq : ‖WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
        (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin m ↦ p.val i.castSucc)
          (t * p.val (Fin.last m))) (p.val (Fin.last m))) -
        WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ)
          (Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin m ↦ q.val i.castSucc)
            (t * q.val (Fin.last m))) (q.val (Fin.last m)))‖ ^ 2 = ‖p.val - q.val‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, PiLp.sub_apply,
        Fin.sum_univ_castSucc, hlast.1, hlast.2, sub_self, zero_pow two_ne_zero, add_zero]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rw [ModelSpace.dist_spherical_eq, ModelSpace.dist_spherical_eq, val_coneLeafEmbed,
      val_coneLeafEmbed, ambientBilin_coneLeafCLM (by decide)]
  · rw [ModelSpace.dist_hyperbolic_eq, ModelSpace.dist_hyperbolic_eq, val_coneLeafEmbed,
      val_coneLeafEmbed, ambientBilin_coneLeafCLM (by decide)]

/-- Preserving intrinsic right angles under `coneLeafEmbed` in non-Euclidean space forms. -/
theorem isRightAngleAt_coneLeafEmbed {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ) (t : ℝ)
    (A C B : ModelSpace G m) :
    IsRightAngleAt (coneLeafEmbed G m t A) (coneLeafEmbed G m t C) (coneLeafEmbed G m t B) ↔
      IsRightAngleAt A C B := by
  rw [isRightAngleAt_def, isRightAngleAt_def,
    ambientBilin_geodesicTangentVec hG, ambientBilin_geodesicTangentVec hG,
    (isometry_coneLeafEmbed G m t).dist_eq, (isometry_coneLeafEmbed G m t).dist_eq,
    (isometry_coneLeafEmbed G m t).dist_eq]

/-- Preserving intrinsic geodesic angles under `coneLeafEmbed` in non-Euclidean space forms. -/
theorem geodesicAngle_coneLeafEmbed {G : GeometryKind} (hG : G ≠ .euclidean) (m : ℕ) (t : ℝ)
    {q p r : ModelSpace G m} (hq : sinX G (dist p q) ≠ 0) (hr : sinX G (dist p r) ≠ 0) :
    geodesicAngle (coneLeafEmbed G m t q) (coneLeafEmbed G m t p) (coneLeafEmbed G m t r) =
      geodesicAngle q p r := by
  have hiso := isometry_coneLeafEmbed G m t
  refine Real.injOn_cos (geodesicAngle_mem_Icc _ _ _) (geodesicAngle_mem_Icc _ _ _) ?_
  rw [cos_geodesicAngle hG (by simpa [hiso.dist_eq] using hq) (by simpa [hiso.dist_eq] using hr),
    cos_geodesicAngle hG hq hr, hiso.dist_eq, hiso.dist_eq, hiso.dist_eq]

@[simp, grind =] theorem coneLeafEmbed_basePoint (G : GeometryKind) (m : ℕ) (t : ℝ) :
    coneLeafEmbed G m t (ModelSpace.basePoint G m) = coneAxisCurve G m t := by
  apply ModelSpace.ext
  rw [val_coneLeafEmbed]
  by_cases hG : G = .euclidean
  · subst hG; rw [coneLeafCLM_euclidean]
    ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i <;>
      simp [ModelSpace.val_basePoint, Fin.castSucc_ne_last]
  · rw [coneLeafCLM_of_ne_euclidean hG]
    have hcol : Fin.cons (0 : ℝ) (WithLp.ofLp (ModelSpace.basePoint G m).val) =
        (Pi.single (Fin.last (m + 1)) (1 : ℝ) : Fin (m + 2) → ℝ) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
      · rw [Fin.cons_zero, ← Fin.castSucc_zero]
        simp
      · rw [Fin.cons_succ]
        refine Fin.lastCases ?_ (fun k ↦ ?_) j
        · rw [← Fin.succ_last]; simp [ModelSpace.val_basePoint]
        · simp [ModelSpace.val_basePoint, Fin.castSucc_ne_last]
    rw [hcol, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    ext i
    rw [WithLp.ofLp_toLp, Matrix.col_apply,
      ← colVec_apply (coneAxisFrame G m t) (Fin.last (m + 1)) i,
      colVec_coneAxisFrame_last_of_ne_euclidean hG]

theorem dist_coneLeafEmbed_basePoint_le {G : GeometryKind} {m : ℕ} {t : ℝ}
    (ht : (G = .spherical ∧ t ∈ Icc 0 Real.pi) ∨ (G ≠ .spherical ∧ 0 ≤ t))
    (q : ModelSpace G m) :
    dist (coneLeafEmbed G m t q) (ModelSpace.basePoint G (m + 1)) ≤
      dist q (ModelSpace.basePoint G m) + t := by
  have h1 : dist (coneLeafEmbed G m t q) (coneAxisCurve G m t) =
      dist q (ModelSpace.basePoint G m) := by
    rw [← coneLeafEmbed_basePoint, (isometry_coneLeafEmbed G m t).dist_eq]
  have h2 : dist (coneAxisCurve G m t) (ModelSpace.basePoint G (m + 1)) = t := by
    rw [dist_comm]; exact dist_basePoint_coneAxisCurve m ht
  exact (dist_triangle _ (coneAxisCurve G m t) _).trans (by rw [h1, h2])

/-- Range of `coneLeafEmbed G m t` equals `coneHyperplane G m t`. -/
theorem range_coneLeafEmbed (G : GeometryKind) (m : ℕ) (t : ℝ) :
    Set.range (coneLeafEmbed G m t) = coneHyperplane G m t := by
  ext y; simp only [Set.mem_range]
  by_cases hG : G = .euclidean
  · subst hG; rw [mem_coneHyperplane_euclidean_iff]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨q, rfl⟩; rw [val_coneLeafEmbed, coneLeafCLM_euclidean]
      simp [q.last_val_euclidean]
    · let q0 : Ambient m :=
        WithLp.toLp 2 (Fin.snoc (fun i : Fin m ↦ y.val i.castSucc.castSucc) 1)
      have hq0 : q0 ∈ modelSet .euclidean m := by rw [mem_modelSet_euclidean]; simp [q0]
      refine ⟨⟨q0, hq0⟩, ModelSpace.ext ?_⟩
      rw [val_coneLeafEmbed, coneLeafCLM_euclidean]
      ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i
      · simp [q0, y.last_val_euclidean]
      · simp [q0, hy]
      · simp [q0]
  · rw [coneHyperplane_of_ne_euclidean hG, mem_hyperplaneAt hG, vec_coneAxisPolarVec]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨q, rfl⟩; rw [val_coneLeafEmbed, coneLeafCLM_of_ne_euclidean hG]
      have hcol0 : coneAxisNormal G m t =
          WithLp.toLp 2 (coneAxisFrame G m t *ᵥ (Pi.single 0 (1 : ℝ) : Fin (m + 2) → ℝ)) := by
        rw [← colVec_coneAxisFrame_zero G m t]
        ext i
        change (colVec (coneAxisFrame G m t) 0).ofLp i =
          (coneAxisFrame G m t *ᵥ (Pi.single 0 (1 : ℝ) : Fin (m + 2) → ℝ)) i
        rw [colVec_apply, Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
      rw [show ambientBilin G (m + 1)
          (WithLp.toLp 2 (coneAxisFrame G m t *ᵥ Fin.cons 0 (WithLp.ofLp q.val)))
          (coneAxisNormal G m t) =
        ambientBilin G (m + 1)
          (WithLp.toLp 2 (coneAxisFrame G m t *ᵥ
            WithLp.ofLp (WithLp.toLp 2 (Fin.cons 0 (WithLp.ofLp q.val)))))
          (WithLp.toLp 2 (coneAxisFrame G m t *ᵥ
            WithLp.ofLp (WithLp.toLp 2 (Pi.single 0 (1 : ℝ) : Fin (m + 2) → ℝ)))) by
        rw [← hcol0]]
      rw [ambientBilin_mulVec_of_isJOrthonormal (isJOrthonormal_coneAxisFrame G m t),
        ambientBilin_apply, Fin.sum_univ_succ]
      simp [Fin.succ_ne_zero]
    · set w := (gramMatrix G (m + 1) * (coneAxisFrame G m t)ᵀ * gramMatrix G (m + 1)) *ᵥ
        WithLp.ofLp y.val
      have hF := isJOrthonormal_coneAxisFrame G m t
      have hinv : coneAxisFrame G m t *
          (gramMatrix G (m + 1) * (coneAxisFrame G m t)ᵀ * gramMatrix G (m + 1)) = 1 :=
        mul_eq_one_comm.mpr (by
          have h1 : gramMatrix G (m + 1) * ((coneAxisFrame G m t)ᵀ * gramMatrix G (m + 1) *
              coneAxisFrame G m t) = gramMatrix G (m + 1) * gramMatrix G (m + 1) := by
            rw [(isJOrthonormal_def G _).mp hF]
          rw [gramMatrix_mul_self] at h1; simpa [Matrix.mul_assoc] using h1)
      have hFw : WithLp.toLp 2 (coneAxisFrame G m t *ᵥ w) = y.val := by
        ext i; dsimp only [w]; rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
      have hentry (j : Fin (m + 2)) :
          ((coneAxisFrame G m t)ᵀ *ᵥ (gramMatrix G (m + 1) *ᵥ WithLp.ofLp y.val)) j =
            ambientBilin G (m + 1) y.val (colVec (coneAxisFrame G m t) j) := by
        rw [ambientBilin_eq_dotProduct_mulVec, colVec_def]; rfl
      have hw_eq : w = gramMatrix G (m + 1) *ᵥ
          ((coneAxisFrame G m t)ᵀ *ᵥ (gramMatrix G (m + 1) *ᵥ WithLp.ofLp y.val)) := by
        simp [w, ← Matrix.mulVec_mulVec]
      have hw0 : w 0 = 0 := by
        rw [hw_eq]; change (gramMatrix G (m + 1) *ᵥ _) (0 : Fin (m + 1)).castSucc = _
        rw [gramMatrix_def, Matrix.mulVec_diagonal, Fin.snoc_castSucc, ← gramMatrix_def, one_mul,
          Fin.castSucc_zero, hentry 0, colVec_coneAxisFrame_zero]; exact hy
      let u : Ambient m := WithLp.toLp 2 (fun j : Fin (m + 1) ↦ w j.succ)
      have hu_cons : Fin.cons (0 : ℝ) (WithLp.ofLp u) = w := by
        ext k; refine Fin.cases hw0.symm (fun j ↦ by simp [u]) k
      have hu_bilin : ambientBilin G m u u = deltaSign G := by
        have hself := ambientBilin_mulVec_of_isJOrthonormal hF (WithLp.toLp 2 w) (WithLp.toLp 2 w)
        rw [hFw, y.ambientBilin_val_self_of_ne_euclidean hG, ambientBilin_apply, Fin.sum_univ_succ,
          WithLp.ofLp_toLp, Fin.castSucc_zero] at hself
        rw [hw0, mul_zero, zero_add] at hself
        rw [ambientBilin_apply]; exact hself.symm
      have hu_mem : u ∈ modelSet G m := by
        cases G
        · exact False.elim (hG rfl)
        · rw [mem_modelSet_spherical]; simpa [deltaSign_spherical] using hu_bilin
        · rw [mem_modelSet_hyperbolic]
          refine ⟨by simpa [deltaSign_hyperbolic] using hu_bilin, ?_⟩
          rw [show u (Fin.last m) = w (Fin.last (m + 1)) from rfl, hw_eq]
          change (gramMatrix .hyperbolic (m + 1) *ᵥ _) (Fin.last (m + 1)) > 0
          rw [gramMatrix_def, Matrix.mulVec_diagonal, Fin.snoc_last, ← gramMatrix_def, hentry,
            colVec_coneAxisFrame_last_of_ne_euclidean hG, deltaSign_hyperbolic]
          linarith [ModelSpace.ambientBilin_hyperbolic_le_neg_one y (coneAxisCurve .hyperbolic m t)]
      refine ⟨⟨u, hu_mem⟩, ModelSpace.ext ?_⟩
      rw [val_coneLeafEmbed, coneLeafCLM_of_ne_euclidean hG, hu_cons, hFw]

theorem coneLeafEmbed_closedBall (G : GeometryKind) (m : ℕ) (t R : ℝ) :
    coneLeafEmbed G m t '' Metric.closedBall (ModelSpace.basePoint G m) R =
      Metric.closedBall (coneAxisCurve G m t) R ∩ coneHyperplane G m t := by
  ext y; simp only [Set.mem_image, Metric.mem_closedBall, Set.mem_inter_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨?_, range_coneLeafEmbed G m t ▸ Set.mem_range_self q⟩
    rwa [← coneLeafEmbed_basePoint, (isometry_coneLeafEmbed G m t).dist_eq]
  · rintro ⟨hy, hyH⟩
    rw [← range_coneLeafEmbed G m t, Set.mem_range] at hyH
    rcases hyH with ⟨q, rfl⟩
    refine ⟨q, ?_, rfl⟩
    rwa [← coneLeafEmbed_basePoint, (isometry_coneLeafEmbed G m t).dist_eq] at hy

theorem coneLeafEmbed_stdParamModel_euclidean (m : ℕ) (t : ℝ) (x : Fin m → ℝ) :
    coneLeafEmbed .euclidean m t (stdParamModel .euclidean m x) =
      eucLeafParam (coneAxisCurve .euclidean m t) (coneAxisFrame .euclidean m t) x := by
  apply ModelSpace.ext
  rw [val_coneLeafEmbed, coneLeafCLM_euclidean, val_stdParamModel,
    val_eucLeafParam_coneAxisFrame]
  ext i; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun k ↦ ?_) i <;>
    simp [stdParam_def]

theorem coneLeafEmbed_stdParamModel_ne_euclidean {G : GeometryKind} (hG : G ≠ .euclidean)
    (m : ℕ) (t : ℝ) (φ : Fin m → ℝ) :
    coneLeafEmbed G m t (stdParamModel G m φ) =
      pappusLeafParam hG (coneAxisFrame G m t) φ := by
  apply ModelSpace.ext
  rw [val_coneLeafEmbed, coneLeafCLM_of_ne_euclidean hG, val_stdParamModel,
    val_pappusLeafParam_of_isJOrthonormal hG (isJOrthonormal_coneAxisFrame G m t)
      (colVec_coneAxisFrame_last_of_ne_euclidean hG m t ▸ (coneAxisCurve G m t).property),
    hyperplaneParam_def]

/-! ### 2. Measure, Integral, and Mass-Center Transport Along `coneLeafEmbed` -/

theorem coneLeafEmbed_euclideanHausdorffMeasure_image (G : GeometryKind) (m k : ℕ) (t : ℝ)
    (S : Set (ModelSpace G m)) :
    μHE[k] (coneLeafEmbed G m t '' S) = μHE[k] S :=
  (isometry_coneLeafEmbed G m t).euclideanHausdorffMeasure_image S

private lemma restrict_coneLeafEmbed_image (G : GeometryKind) (m k : ℕ) (t : ℝ)
    (S : Set (ModelSpace G m)) :
    (μHE[k] : Measure (ModelSpace G (m + 1))).restrict (coneLeafEmbed G m t '' S) =
      Measure.map (coneLeafEmbed G m t) ((μHE[k] : Measure (ModelSpace G m)).restrict S) := by
  have hiso := isometry_coneLeafEmbed G m t
  refine Measure.ext fun T hT ↦ ?_
  rw [Measure.map_apply hiso.continuous.measurable hT,
    Measure.restrict_apply (hT.preimage hiso.continuous.measurable),
    Measure.restrict_apply hT, ← hiso.euclideanHausdorffMeasure_image]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
  exact ⟨fun ⟨hyT, x, hxS, hxy⟩ ↦ ⟨x, ⟨hxy ▸ hyT, hxS⟩, hxy⟩,
    fun ⟨x, ⟨hxT, hxS⟩, hxy⟩ ↦ ⟨hxy ▸ hxT, x, hxS, hxy⟩⟩

theorem integrableOn_one_coneLeafEmbed_image (G : GeometryKind) (m k : ℕ) (t : ℝ)
    (S : Set (ModelSpace G m)) :
    IntegrableOn (1 : ModelSpace G (m + 1) → ℝ) (coneLeafEmbed G m t '' S) μHE[k] ↔
      IntegrableOn (1 : ModelSpace G m → ℝ) S μHE[k] := by
  have hemb := (isometry_coneLeafEmbed G m t).isClosedEmbedding.measurableEmbedding
  rw [IntegrableOn, IntegrableOn, restrict_coneLeafEmbed_image, hemb.integrable_map_iff]; rfl

theorem manifoldTotalMass_coneLeafEmbed_image (G : GeometryKind) (m k : ℕ) (t : ℝ)
    (S : Set (ModelSpace G m)) (ρ : ModelSpace G (m + 1) → ℝ) :
    manifoldTotalMass G k (coneLeafEmbed G m t '' S) ρ =
      manifoldTotalMass G k S (fun x ↦ ρ (coneLeafEmbed G m t x)) := by
  have hemb := (isometry_coneLeafEmbed G m t).isClosedEmbedding.measurableEmbedding
  rw [manifoldTotalMass_def, manifoldTotalMass_def, restrict_coneLeafEmbed_image,
    hemb.integral_map]

theorem manifoldIntegralVec_coneLeafEmbed_image (G : GeometryKind) (m k : ℕ) (t : ℝ)
    (S : Set (ModelSpace G m)) (ρ : ModelSpace G (m + 1) → ℝ) :
    manifoldIntegralVec G k (coneLeafEmbed G m t '' S) ρ =
      coneLeafCLM G m t (manifoldIntegralVec G k S (fun x ↦ ρ (coneLeafEmbed G m t x))) := by
  have hemb := (isometry_coneLeafEmbed G m t).isClosedEmbedding.measurableEmbedding
  let L := coneLeafCLM G m t
  let L' := coneLeafLeftInvCLM G m t
  rw [manifoldIntegralVec_def, manifoldIntegralVec_def, restrict_coneLeafEmbed_image,
    hemb.integral_map]
  change (∫ x in S, ρ (coneLeafEmbed G m t x) • L x.val ∂μHE[k]) = _
  have hmap : (fun x : ModelSpace G m ↦ ρ (coneLeafEmbed G m t x) • L x.val) =
      fun x ↦ L (ρ (coneLeafEmbed G m t x) • x.val) := funext fun x ↦ by rw [map_smul]
  have hcomp : (fun x : ModelSpace G m ↦ ρ (coneLeafEmbed G m t x) • x.val) =
      fun x ↦ L' (L (ρ (coneLeafEmbed G m t x) • x.val)) :=
    funext fun x ↦ (coneLeafLeftInvCLM_comp G m t _).symm
  by_cases hint : IntegrableOn (fun x ↦ ρ (coneLeafEmbed G m t x) • x.val) S μHE[k]
  · rw [hmap, L.integral_comp_comm hint]
  · have hni : ¬ IntegrableOn (fun x ↦ L (ρ (coneLeafEmbed G m t x) • x.val)) S μHE[k] :=
      fun hL ↦ hint (hcomp ▸ L'.integrable_comp hL)
    rw [hmap, integral_undef hni, integral_undef hint, map_zero]

theorem manifoldCenteredMass_coneLeafEmbed_image (G : GeometryKind) (m k : ℕ) (t : ℝ)
    (S : Set (ModelSpace G m)) (ρ : ModelSpace G (m + 1) → ℝ)
    (hρ : ∀ y ∈ coneLeafEmbed G m t '' S, 0 ≤ ρ y) :
    manifoldCenteredMass G k (coneLeafEmbed G m t '' S) ρ hρ =
      manifoldCenteredMass G k S (fun x ↦ ρ (coneLeafEmbed G m t x))
        (fun _ hx ↦ hρ _ (Set.mem_image_of_mem _ hx)) := by
  let σ : ModelSpace G m → ℝ := fun x ↦ ρ (coneLeafEmbed G m t x)
  have hσ : ∀ x ∈ S, 0 ≤ σ x := fun x hx ↦ hρ _ (Set.mem_image_of_mem _ hx)
  obtain ⟨α, hα, r, hr⟩ :=
    mem_materialCone.mp (manifoldIntegralVec_mem_materialCone (G := G) (n := m) (k := k) hσ)
  have hm1 : manifoldCenteredMass G k S σ hσ = α := by
    rw [manifoldCenteredMass_def]
    exact MaterialVec.mass_eq_of_eq_smul hα ((vec_manifoldMassVec G k S σ hσ).trans hr)
  have hvec : (manifoldMassVec G k (coneLeafEmbed G m t '' S) ρ hρ).vec =
      α • (coneLeafEmbed G m t r).val := by
    rw [vec_manifoldMassVec, manifoldIntegralVec_coneLeafEmbed_image, hr, map_smul,
      ← val_coneLeafEmbed]
  rw [manifoldCenteredMass_def, MaterialVec.mass_eq_of_eq_smul hα hvec, hm1]

theorem manifoldIntegralVec_coneLeafEmbed_image_of_eq_smul {G : GeometryKind} (m k : ℕ) (t : ℝ)
    {S : Set (ModelSpace G m)} {M : ℝ}
    (hvec : manifoldIntegralVec G k S 1 = M • (ModelSpace.basePoint G m).val) :
    manifoldIntegralVec G k (coneLeafEmbed G m t '' S) 1 = M • (coneAxisCurve G m t).val := by
  rw [manifoldIntegralVec_coneLeafEmbed_image]
  change coneLeafCLM G m t (manifoldIntegralVec G k S 1) = _
  rw [hvec, map_smul, ← val_coneLeafEmbed, coneLeafEmbed_basePoint]

theorem manifoldCenteredMass_coneLeafEmbed_image_of_eq_smul {G : GeometryKind} (m k : ℕ) (t : ℝ)
    {S : Set (ModelSpace G m)} {M : ℝ} (hM : 0 ≤ M)
    (hvec : manifoldIntegralVec G k S 1 = M • (ModelSpace.basePoint G m).val) :
    manifoldCenteredMass G k (coneLeafEmbed G m t '' S) 1 (fun _ _ ↦ zero_le_one) = M :=
  manifoldCenteredMass_eq_of_integralVec_nonneg (fun _ _ ↦ zero_le_one) hM
    (manifoldIntegralVec_coneLeafEmbed_image_of_eq_smul m k t hvec)

/-! ### 3. Finite Hausdorff Measure and Integrability on Subsets of Geodesic Balls -/

/-- Any geodesic closed ball in `ModelSpace G n` (`1 ≤ n`) has finite intrinsic
`n`-dimensional Hausdorff measure across all three geometries. -/
theorem euclideanHausdorffMeasure_closedBall_lt_top {G : GeometryKind} {n : ℕ} (hn : 1 ≤ n)
    (c : ModelSpace G n) (R : ℝ) : μHE[n] (Metric.closedBall c R) < ⊤ := by
  by_cases hR : R < 0
  · rw [Metric.closedBall_eq_empty.mpr hR, measure_empty]; exact ENNReal.zero_lt_top
  push Not at hR
  cases G
  · rw [euclideanHausdorffMeasure_closedBall_euclidean _ hR]; exact ENNReal.ofReal_lt_top
  · set R' : ℝ := min (max R 1) Real.pi
    have hsub : Metric.closedBall c R ⊆ Metric.closedBall c R' :=
      Metric.closedBall_subset_closedBall (le_max_left R 1) |>.trans fun q hq ↦ by
        rw [Metric.mem_closedBall] at hq ⊢
        exact le_min hq (ModelSpace.dist_spherical_mem_Icc q c).2
    refine (measure_mono hsub).trans_lt ?_
    have hR'_pos : 0 < R' := lt_min (lt_of_lt_of_le zero_lt_one (le_max_right R 1)) Real.pi_pos
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos_tot : 0 < manifoldTotalMass .spherical n (Metric.closedBall c R') 1 := by
      rw [manifoldTotalMass_closedBall_spherical hn c hR'_pos.le (min_le_right _ _)]
      refine mul_pos (unitBallVolConst_pos n) (intervalIntegral.integral_pos hR'_pos
        ((continuous_const.mul (Real.continuous_sin.pow (n - 1))).continuousOn)
        (fun φ hφ ↦ mul_nonneg hn_pos.le (pow_nonneg (Real.sin_nonneg_of_mem_Icc
          ⟨hφ.1.le, hφ.2.trans (min_le_right _ _)⟩) _))
        ⟨R' / 2, ⟨by linarith, by linarith⟩, mul_pos hn_pos (pow_pos
          (Real.sin_pos_of_pos_of_lt_pi (by linarith)
            (by linarith [min_le_right (max R 1) Real.pi])) _)⟩)
    have hint : IntegrableOn (1 : ModelSpace .spherical n → ℝ) (Metric.closedBall c R')
        μHE[n] := by
      by_contra hni
      have h0 : manifoldTotalMass .spherical n (Metric.closedBall c R') 1 = 0 := by
        rw [manifoldTotalMass_def]; exact integral_undef hni
      linarith
    change IntegrableOn (fun _ ↦ (1 : ℝ)) (Metric.closedBall c R') μHE[n] at hint
    rw [integrableOn_const_iff] at hint
    exact hint.resolve_left (by simp)
  · refine (measure_mono (Metric.closedBall_subset_closedBall (le_max_left R 1))).trans_lt ?_
    set R' : ℝ := max R 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpos_tot : 0 < manifoldTotalMass .hyperbolic n (Metric.closedBall c R') 1 := by
      rw [manifoldTotalMass_closedBall_hyperbolic hn c hR'_pos.le]
      refine mul_pos (unitBallVolConst_pos n) (intervalIntegral.integral_pos hR'_pos
        ((continuous_const.mul (Real.continuous_sinh.pow (n - 1))).continuousOn)
        (fun φ hφ ↦ mul_nonneg hn_pos.le (pow_nonneg (Real.sinh_nonneg_iff.mpr hφ.1.le) _))
        ⟨R' / 2, ⟨by linarith, by linarith⟩, mul_pos hn_pos (pow_pos
          (Real.sinh_pos_iff.mpr (by linarith)) _)⟩)
    have hint : IntegrableOn (1 : ModelSpace .hyperbolic n → ℝ) (Metric.closedBall c R')
        μHE[n] := by
      by_contra hni
      have h0 : manifoldTotalMass .hyperbolic n (Metric.closedBall c R') 1 = 0 := by
        rw [manifoldTotalMass_def]; exact integral_undef hni
      linarith
    change IntegrableOn (fun _ ↦ (1 : ℝ)) (Metric.closedBall c R') μHE[n] at hint
    rw [integrableOn_const_iff] at hint
    exact hint.resolve_left (by simp)

/-- Any set contained in a geodesic ball of `ModelSpace G n` (`1 ≤ n`) is bounded and has
`IntegrableOn 1 _ μHE[n]`. -/
theorem isBounded_and_integrableOn_one_of_subset_closedBall {G : GeometryKind} {n : ℕ}
    (hn : 1 ≤ n) {S : Set (ModelSpace G n)} {c : ModelSpace G n} {R : ℝ}
    (hsub : S ⊆ Metric.closedBall c R) :
    IsBounded S ∧ IntegrableOn (1 : ModelSpace G n → ℝ) S μHE[n] := by
  refine ⟨Metric.isBounded_closedBall.subset hsub, ?_⟩
  have hfin := euclideanHausdorffMeasure_closedBall_lt_top hn c R
  have hint : IntegrableOn (1 : ModelSpace G n → ℝ) (Metric.closedBall c R) μHE[n] := by
    change IntegrableOn (fun _ ↦ (1 : ℝ)) (Metric.closedBall c R) μHE[n]
    rw [integrableOn_const_iff]
    exact Or.inr hfin
  exact hint.mono_set hsub

end Papers.arxiv_2412_03080
