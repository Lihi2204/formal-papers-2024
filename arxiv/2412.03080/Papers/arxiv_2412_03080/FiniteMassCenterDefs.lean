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

public import Papers.arxiv_2412_03080.MaterialCone

import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Finset.Fold
import Papers.arxiv_2412_03080.Hyperplanes

/-!
# Finite Mass Center Systems, Space-Form Isometry Linearity, and Scalar Homogeneity

Axiomatic definition of mass center systems $\mathcal{F}$ for finite collections of material
points on $\mathbb{X}^n \in \{\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n\}$, ambient linearity of
all intrinsic space-form isometries (`exists_linearMap_of_isometryEquiv`), the binary mass-center
operation $\oplus$ and `ofBinaryOp` constructor, and the identity and scalar homogeneity laws
($\mathbf{a} \oplus \mathbf{0} = \mathbf{a}$ and $(r \mathbf{a}) \oplus (r \mathbf{b}) =
r (\mathbf{a} \oplus \mathbf{b})$ for $r \ge 0$) proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_03080.MaterialVec.mapIsometry`,
  `Papers.arxiv_2412_03080.exists_linearMap_of_isometryEquiv`,
  `Papers.arxiv_2412_03080.MaterialVec.mapIsometry_add`:
  isometry action on $\mathbb{R}^+ \mathbb{X}^n$, ambient linear representation of every
  isometry of $\mathbb{E}^n, \mathbb{S}^n, \mathbb{H}^n$, and additivity of `mapIsometry`.
* `Papers.arxiv_2412_03080.MassCenterSystem`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op`,
  `Papers.arxiv_2412_03080.MassCenterSystem.ext_op`,
  `Papers.arxiv_2412_03080.MassCenterSystem.ofBinaryOp`,
  `Papers.arxiv_2412_03080.MassCenterSystem.centeredMass`,
  `Papers.arxiv_2412_03080.totalMass`,
  `Papers.arxiv_2412_03080.MassCenterSystem.massCenter`:
  finite mass center systems, binary operation $\oplus$, determination by $\oplus$, construction
  from a binary operation, centered mass $m_{\mathrm{cen}}$, total mass $m_{\mathrm{tot}}$, and
  mass center $[\mathbf{a}_1 \oplus \dots \oplus \mathbf{a}_N]$.
* `Papers.arxiv_2412_03080.MassCenterSystem.op_zero_right`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op_zero_left`,
  `Papers.arxiv_2412_03080.MassCenterSystem.op_scaleNonneg`:
  zero-mass identity rule and nonnegative scalar homogeneity of $\oplus$.

## Source correspondence

* `Mass_Center_and_Pappus.tex`, `arXiv:2412.03080v1`, Subsections
  3.1–3.3 (`\label{identity}`, lines 388–525 and 667–680).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function Matrix Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_03080

/-! ### 1. Isometry Action on Material Vectors and Ambient Linearity of Space-Form Isometries -/

namespace MaterialVec

variable {G : GeometryKind} {n : ℕ}

/-- `MaterialVec G n` is a Hausdorff (`T2Space`) space under the subspace topology from
`Ambient n`. -/
instance instT2Space (G : GeometryKind) (n : ℕ) : T2Space (MaterialVec G n) :=
  T2Space.of_injective_continuous (fun _ _ h ↦ MaterialVec.ext h) (continuous_vec G n)

/-- Scaling by a natural number `(k : ℝ)` agrees with `k • a`. -/
@[simp, grind =] theorem scaleNonneg_natCast (k : ℕ) (a : MaterialVec G n) :
    scaleNonneg (k : ℝ) (Nat.cast_nonneg k) a = k • a :=
  MaterialVec.ext (by rw [vec_scaleNonneg, vec_nsmul, Nat.cast_smul_eq_nsmul])

/-- `scaleNonneg r hr a` agrees with `ℝ≥0` scalar multiplication `Real.toNNReal r • a`. -/
theorem scaleNonneg_eq_toNNReal_smul (r : ℝ) (hr : 0 ≤ r) (a : MaterialVec G n) :
    scaleNonneg r hr a = Real.toNNReal r • a :=
  MaterialVec.ext (by simp [Real.coe_toNNReal r hr])

/-- Action of an intrinsic isometry $g : \mathbb{X}^n \simeq_i \mathbb{X}^n$ on material vectors:
$g(\mathbf{a}) = m_{\mathbf{a}} g([\mathbf{a}])$ for $\mathbf{a} \neq \mathbf{0}$ and
$g(\mathbf{0}) = \mathbf{0}$. -/
def mapIsometry (g : ModelSpace G n ≃ᵢ ModelSpace G n) (a : MaterialVec G n) :
    MaterialVec G n := by
  classical exact if ha : a = 0 then 0 else ofMassPoint a.mass a.mass_nonneg (g (a.toModelSpace ha))

theorem mapIsometry_def (g : ModelSpace G n ≃ᵢ ModelSpace G n) (a : MaterialVec G n) :
    mapIsometry g a = by
      classical exact
        if ha : a = 0 then 0 else ofMassPoint a.mass a.mass_nonneg (g (a.toModelSpace ha)) := by
  rfl

@[simp, grind =] theorem mapIsometry_zero (g : ModelSpace G n ≃ᵢ ModelSpace G n) :
    mapIsometry g (0 : MaterialVec G n) = 0 := by
  classical simp [mapIsometry_def]

theorem mapIsometry_of_ne_zero (g : ModelSpace G n ≃ᵢ ModelSpace G n) {a : MaterialVec G n}
    (ha : a ≠ 0) :
    mapIsometry g a = ofMassPoint a.mass a.mass_nonneg (g (a.toModelSpace ha)) := by
  classical simp [mapIsometry_def, ha]

@[simp, grind =] theorem mass_mapIsometry (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (a : MaterialVec G n) : (mapIsometry g a).mass = a.mass := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [mapIsometry_of_ne_zero g ha, mass_ofMassPoint]

@[simp, grind =] theorem mapIsometry_eq_zero_iff (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (a : MaterialVec G n) : mapIsometry g a = 0 ↔ a = 0 := by
  rw [← mass_eq_zero_iff, mass_mapIsometry, mass_eq_zero_iff]

@[simp, grind =] theorem pointVec_mapIsometry (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    {a : MaterialVec G n} (ha : a ≠ 0) :
    (mapIsometry g a).pointVec = (g (a.toModelSpace ha)).val := by
  rw [mapIsometry_of_ne_zero g ha, pointVec_ofMassPoint_of_pos (a.mass_pos_iff.mpr ha)]

@[simp, grind =] theorem toModelSpace_mapIsometry (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    {a : MaterialVec G n} (ha : a ≠ 0)
    (hga : mapIsometry g a ≠ 0 := (mapIsometry_eq_zero_iff g a).not.mpr ha) :
    (mapIsometry g a).toModelSpace hga = g (a.toModelSpace ha) := by
  apply ModelSpace.ext
  rw [val_toModelSpace, pointVec_mapIsometry g ha]

@[simp, grind =] theorem mapIsometry_ofMassPoint (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (m : ℝ) (hm : 0 ≤ m) (p : ModelSpace G n) :
    mapIsometry g (ofMassPoint m hm p) = ofMassPoint m hm (g p) := by
  rcases eq_or_lt_of_le hm with rfl | hmpos
  · simp
  · have hne : ofMassPoint m hm p ≠ 0 :=
      (mass_pos_iff _).mp (by simpa [mass_ofMassPoint] using hmpos)
    rw [mapIsometry_of_ne_zero g hne]
    simp [toModelSpace_ofMassPoint_of_pos hmpos p hne]

@[simp, grind =] theorem mapIsometry_scaleNonneg (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (r : ℝ) (hr : 0 ≤ r) (a : MaterialVec G n) :
    mapIsometry g (scaleNonneg r hr a) = scaleNonneg r hr (mapIsometry g a) := by
  rcases mem_materialCone.mp a.mem_cone with ⟨m, hm, p, hp⟩
  have ha : a = ofMassPoint m hm p := MaterialVec.ext (hp.trans (vec_ofMassPoint m hm p).symm)
  rw [ha, scaleNonneg_ofMassPoint, mapIsometry_ofMassPoint, mapIsometry_ofMassPoint,
    scaleNonneg_ofMassPoint]

@[simp, grind =] theorem mapIsometry_refl (a : MaterialVec G n) :
    mapIsometry (IsometryEquiv.refl (ModelSpace G n)) a = a := by
  rcases mem_materialCone.mp a.mem_cone with ⟨m, hm, p, hp⟩
  have ha : a = ofMassPoint m hm p := MaterialVec.ext (hp.trans (vec_ofMassPoint m hm p).symm)
  rw [ha, mapIsometry_ofMassPoint]
  rfl

/-- Functoriality of `mapIsometry` under composition of isometries. -/
theorem mapIsometry_trans (g₁ g₂ : ModelSpace G n ≃ᵢ ModelSpace G n) (a : MaterialVec G n) :
    mapIsometry (g₁.trans g₂) a = mapIsometry g₂ (mapIsometry g₁ a) := by
  rcases mem_materialCone.mp a.mem_cone with ⟨m, hm, p, hp⟩
  have ha : a = ofMassPoint m hm p := MaterialVec.ext (hp.trans (vec_ofMassPoint m hm p).symm)
  rw [ha, mapIsometry_ofMassPoint, mapIsometry_ofMassPoint, mapIsometry_ofMassPoint]
  rfl

@[simp, grind =] theorem mapIsometry_symm_apply (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (a : MaterialVec G n) : mapIsometry g.symm (mapIsometry g a) = a := by
  rcases mem_materialCone.mp a.mem_cone with ⟨m, hm, p, hp⟩
  have ha : a = ofMassPoint m hm p := MaterialVec.ext (hp.trans (vec_ofMassPoint m hm p).symm)
  rw [ha, mapIsometry_ofMassPoint, mapIsometry_ofMassPoint, g.symm_apply_apply]

@[simp, grind =] theorem mapIsometry_apply_symm (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (a : MaterialVec G n) : mapIsometry g (mapIsometry g.symm a) = a := by
  rcases mem_materialCone.mp a.mem_cone with ⟨m, hm, p, hp⟩
  have ha : a = ofMassPoint m hm p := MaterialVec.ext (hp.trans (vec_ofMassPoint m hm p).symm)
  rw [ha, mapIsometry_ofMassPoint, mapIsometry_ofMassPoint, g.apply_symm_apply]

end MaterialVec

private lemma exists_linearMap_euclidean {n : ℕ}
    (g : ModelSpace .euclidean n ≃ᵢ ModelSpace .euclidean n) :
    ∃ L : Ambient n →ₗ[ℝ] Ambient n, ∀ p : ModelSpace .euclidean n, (g p).val = L p.val := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    (euclideanCoordEquiv n).symm.trans (g.trans (euclideanCoordEquiv n))
  let φ := e.toRealAffineIsometryEquiv
  let A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    φ.linearIsometryEquiv.toLinearMap
  let spMap : Ambient n →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := spatialCoords
      map_add' := fun u v ↦ by ext i; simp
      map_smul' := fun r u ↦ by ext i; simp }
  let L : Ambient n →ₗ[ℝ] Ambient n :=
    { toFun := fun v ↦
        WithLp.toLp 2 (Fin.snoc (fun i ↦ A (spMap v) i + v (Fin.last n) * φ 0 i) (v (Fin.last n)))
      map_add' := fun u v ↦ by
        ext i; refine Fin.lastCases (by simp) (fun k ↦ ?_) i
        simp only [PiLp.add_apply, Fin.snoc_castSucc, map_add]; ring
      map_smul' := fun r u ↦ by
        ext i; refine Fin.lastCases (by simp) (fun k ↦ ?_) i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Fin.snoc_castSucc, map_smul]
        ring }
  refine ⟨L, fun p ↦ ?_⟩
  have hp_symm : (euclideanCoordEquiv n).symm (spatialCoords p.val) = p := by
    rw [← euclideanCoordEquiv_apply, (euclideanCoordEquiv n).symm_apply_apply]
  have he_p : φ (spatialCoords p.val) = spatialCoords (g p).val := by
    change e (spatialCoords p.val) = spatialCoords (g p).val
    simp [e, hp_symm]
  have hvadd : φ (spatialCoords p.val) = A (spatialCoords p.val) + φ 0 := by
    simpa [A, vadd_eq_add] using φ.map_vadd (0 : EuclideanSpace ℝ (Fin n)) (spatialCoords p.val)
  ext i
  refine Fin.lastCases (by simp [L, p.last_val_euclidean, (g p).last_val_euclidean]) (fun k ↦ ?_) i
  have hk : spatialCoords (g p).val k = A (spatialCoords p.val) k + φ 0 k := by
    rw [← he_p, hvadd, PiLp.add_apply]
  simpa [L, spMap, p.last_val_euclidean] using hk

private lemma exists_linearMap_spherical {n : ℕ}
    (g : ModelSpace .spherical n ≃ᵢ ModelSpace .spherical n) :
    ∃ L : Ambient n →ₗ[ℝ] Ambient n, ∀ p : ModelSpace .spherical n, (g p).val = L p.val := by
  let ePt : Fin (n + 1) → ModelSpace .spherical n := fun i ↦
    ⟨EuclideanSpace.single i 1, mem_modelSet_spherical_iff_norm.mpr (by simp)⟩
  have hinner : ∀ p q : ModelSpace .spherical n, ⟪(g p).val, (g q).val⟫ = ⟪p.val, q.val⟫ :=
    fun p q ↦ by
      rw [← ambientBilin_spherical, ← ModelSpace.cos_dist_spherical, g.dist_eq,
        ModelSpace.cos_dist_spherical, ambientBilin_spherical]
  let L : Ambient n →ₗ[ℝ] Ambient n :=
    { toFun := fun v ↦ ∑ i : Fin (n + 1), v i • (g (ePt i)).val
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by simp [Finset.smul_sum, mul_smul] }
  refine ⟨L, fun p ↦ ?_⟩
  have hp_single : ∀ i : Fin (n + 1), ⟪p.val, (ePt i).val⟫ = p.val i := fun i ↦ by
    simp [ePt, PiLp.inner_apply]
  have hsum_sq : ∑ i : Fin (n + 1), p.val i ^ 2 = 1 := by
    have hsq : ‖p.val‖ ^ 2 = 1 := by rw [p.norm_val_spherical, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hgp_L : ⟪(g p).val, L p.val⟫ = 1 := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, inner_sum, real_inner_smul_right, hinner,
      hp_single]
    simpa [pow_two] using hsum_sq
  have hL_L : ⟪L p.val, L p.val⟫ = 1 := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hinner]
    have hdiag : ∀ i : Fin (n + 1),
        ∑ j : Fin (n + 1), p.val i * (p.val j * ⟪(ePt j).val, (ePt i).val⟫) = p.val i ^ 2 :=
      fun i ↦ by
        rw [Finset.sum_eq_single i]
        · have he1 : ⟪(ePt i).val, (ePt i).val⟫ = 1 := by
            rw [real_inner_self_eq_norm_sq, (ePt i).norm_val_spherical, one_pow]
          rw [he1]; ring
        · intro j _ hji
          have he0 : ⟪(ePt j).val, (ePt i).val⟫ = 0 := by
            rw [PiLp.inner_apply, Finset.sum_eq_zero]
            intro x _
            by_cases hx : x = j
            · subst hx; simp [ePt, hji]
            · simp [ePt, hx]
          rw [he0]; ring
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
    exact (Finset.sum_congr rfl fun i _ ↦ hdiag i).trans hsum_sq
  have hnorm_sub : ‖(g p).val - L p.val‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm (g p).val (L p.val), real_inner_self_eq_norm_sq,
      (g p).norm_val_spherical, one_pow, hgp_L, hL_L]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sub))

private lemma exists_linearMap_hyperbolic {n : ℕ}
    (g : ModelSpace .hyperbolic n ≃ᵢ ModelSpace .hyperbolic n) :
    ∃ L : Ambient n →ₗ[ℝ] Ambient n, ∀ p : ModelSpace .hyperbolic n, (g p).val = L p.val := by
  have hbilin : ∀ p q : ModelSpace .hyperbolic n,
      ambientBilin .hyperbolic n (g p).val (g q).val = ambientBilin .hyperbolic n p.val q.val :=
    fun p q ↦ by
      have hc := congrArg Real.cosh (g.dist_eq p q)
      rw [ModelSpace.cosh_dist_hyperbolic, ModelSpace.cosh_dist_hyperbolic] at hc
      linarith
  let pLast : ModelSpace .hyperbolic n := ModelSpace.basePoint .hyperbolic n
  let pSp : Fin n → ModelSpace .hyperbolic n := fun k ↦
    { val := Real.sinh 1 • EuclideanSpace.single k.castSucc 1 + Real.cosh 1 • pLast.val
      property := by
        rw [mem_modelSet_hyperbolic]
        refine ⟨?_, by simp [pLast, Fin.castSucc_ne_last k, Real.cosh_pos 1]⟩
        rw [ambientBilin_apply, deltaSign_hyperbolic]
        have hlast : (Real.sinh 1 • EuclideanSpace.single k.castSucc (1 : ℝ) +
            Real.cosh 1 • pLast.val) (Fin.last n) = Real.cosh 1 := by
          simp [pLast, Fin.castSucc_ne_last k]
        have hsum : ∑ i : Fin n,
            (Real.sinh 1 • EuclideanSpace.single k.castSucc (1 : ℝ) +
              Real.cosh 1 • pLast.val) i.castSucc *
            (Real.sinh 1 • EuclideanSpace.single k.castSucc (1 : ℝ) +
              Real.cosh 1 • pLast.val) i.castSucc = Real.sinh 1 ^ 2 := by
          rw [Finset.sum_eq_single k]
          · simp [pLast, Fin.castSucc_ne_last k, pow_two]
          · intro i _ hik
            have hne : i.castSucc ≠ k.castSucc := fun hc ↦ hik (Fin.castSucc_inj.mp hc)
            simp [pLast, hne, Fin.castSucc_ne_last i]
          · intro hk; exact False.elim (hk (Finset.mem_univ k))
        rw [hsum, hlast]; linarith [Real.cosh_sq_sub_sinh_sq 1] }
  have hsinh_ne : Real.sinh (1 : ℝ) ≠ 0 := Real.sinh_ne_zero.mpr one_ne_zero
  let cols : Fin (n + 1) → Ambient n := fun j ↦
    Fin.lastCases (g pLast).val
      (fun k ↦ (Real.sinh 1)⁻¹ • ((g (pSp k)).val - Real.cosh 1 • (g pLast).val)) j
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := matrixOfCols cols
  have hp_last_last : ambientBilin .hyperbolic n pLast.val pLast.val = -1 :=
    pLast.ambientBilin_val_self_hyperbolic
  have hp_sp_last : ∀ k : Fin n, ambientBilin .hyperbolic n (pSp k).val pLast.val = -Real.cosh 1 :=
    fun k ↦ by
      rw [ambientBilin_apply, deltaSign_hyperbolic]
      have h0 : ∑ i : Fin n, (pSp k).val i.castSucc * pLast.val i.castSucc = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [pLast, Fin.castSucc_ne_last i]
      rw [h0, zero_add]; simp [pSp, pLast, Fin.castSucc_ne_last k]
  have hp_sp_sp : ∀ k l : Fin n, ambientBilin .hyperbolic n (pSp k).val (pSp l).val =
      (if k = l then Real.sinh 1 ^ 2 else 0) - Real.cosh 1 ^ 2 := fun k l ↦ by
    rw [ambientBilin_apply, deltaSign_hyperbolic]
    have hlast : (pSp k).val (Fin.last n) * (pSp l).val (Fin.last n) = Real.cosh 1 ^ 2 := by
      simp [pSp, pLast, Fin.castSucc_ne_last, pow_two]
    rw [hlast]
    by_cases hkl : k = l
    · subst hkl
      have hsum : ∑ i : Fin n, (pSp k).val i.castSucc * (pSp k).val i.castSucc =
          Real.sinh 1 ^ 2 := by
        rw [Finset.sum_eq_single k]
        · simp [pSp, pLast, Fin.castSucc_ne_last k, pow_two]
        · intro i _ hik
          have hne : i.castSucc ≠ k.castSucc := fun hc ↦ hik (Fin.castSucc_inj.mp hc)
          simp [pSp, pLast, hne, Fin.castSucc_ne_last i]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      simp only [hsum, ↓reduceIte]; ring
    · have hsum : ∑ i : Fin n, (pSp k).val i.castSucc * (pSp l).val i.castSucc = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hik : i = k
        · subst hik
          have hne : i.castSucc ≠ l.castSucc := fun hc ↦ hkl (Fin.castSucc_inj.mp hc)
          simp [pSp, pLast, hne, Fin.castSucc_ne_last i]
        · have hne : i.castSucc ≠ k.castSucc := fun hc ↦ hik (Fin.castSucc_inj.mp hc)
          simp [pSp, pLast, hne, Fin.castSucc_ne_last i]
      simp [hsum, hkl]
  have hF : IsJOrthonormal .hyperbolic F := by
    rw [isJOrthonormal_iff_cols]; intro i j; rw [colVec_matrixOfCols, colVec_matrixOfCols]
    refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
    · simp [cols, hbilin, hp_last_last]
    · intro k
      simp only [cols, Fin.lastCases_last, Fin.lastCases_castSucc, map_smul, map_sub, smul_eq_mul,
        gramMatrix_apply_of_ne .hyperbolic (Fin.castSucc_ne_last k).symm]
      rw [ambientBilin_comm .hyperbolic (g pLast).val (g (pSp k)).val, hbilin, hbilin,
        hp_sp_last k, hp_last_last]; ring
    · intro k
      simp only [cols, Fin.lastCases_last, Fin.lastCases_castSucc, map_smul, map_sub,
        LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
        gramMatrix_apply_of_ne .hyperbolic (Fin.castSucc_ne_last k)]
      rw [hbilin, hbilin, hp_sp_last k, hp_last_last]; ring
    · intro a b
      simp only [cols, Fin.lastCases_castSucc, map_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, smul_eq_mul]
      simp_rw [ambientBilin_comm .hyperbolic (g pLast).val (g (pSp _)).val, hbilin, hp_sp_sp,
        hp_sp_last, hp_last_last]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, gramMatrix_apply_castSucc_castSucc]
        field_simp [hsinh_ne]; ring
      · have hne : b.castSucc ≠ a.castSucc := fun hc ↦ hab (Fin.castSucc_inj.mp hc).symm
        simp only [Ne.symm hab, ↓reduceIte, gramMatrix_apply_of_ne .hyperbolic hne]; ring
  let L : Ambient n →ₗ[ℝ] Ambient n :=
    { toFun := fun v ↦ WithLp.toLp 2 (F *ᵥ WithLp.ofLp v)
      map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun r u ↦ by ext i; simp [Matrix.mulVec_smul] }
  refine ⟨L, fun q ↦ ?_⟩
  have hcol_pair : ∀ j : Fin (n + 1),
      ambientBilin .hyperbolic n ((g q).val - L q.val) (colVec F j) = 0 := fun j ↦ by
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    have hL_j : colVec F j = L (EuclideanSpace.single j 1) := by
      ext i; rw [colVec_apply]
      change F i j = (F *ᵥ Pi.single j 1) i
      rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]; rfl
    rw [show ambientBilin .hyperbolic n (L q.val) (colVec F j) =
        ambientBilin .hyperbolic n q.val (EuclideanSpace.single j 1) from by
      rw [hL_j]; exact ambientBilin_mulVec_of_isJOrthonormal hF q.val (EuclideanSpace.single j 1)]
    rw [colVec_matrixOfCols]
    refine Fin.lastCases (by simp [cols, hbilin, pLast]) (fun k ↦ ?_) j
    simp only [cols, Fin.lastCases_castSucc, map_smul, map_sub, smul_eq_mul, hbilin]
    have hpk : (pSp k).val =
        Real.sinh 1 • EuclideanSpace.single k.castSucc 1 + Real.cosh 1 • pLast.val := rfl
    rw [hpk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp [hsinh_ne]; ring
  set z : Ambient n := (g q).val - L q.val
  have hmv : (Fᵀ * gramMatrix .hyperbolic n) *ᵥ WithLp.ofLp z = 0 := by
    ext j; have hj := hcol_pair j; rw [ambientBilin_eq_dotProduct_mulVec] at hj
    calc ((Fᵀ * gramMatrix .hyperbolic n) *ᵥ WithLp.ofLp z) j
        = (Fᵀ *ᵥ (gramMatrix .hyperbolic n *ᵥ WithLp.ofLp z)) j := by rw [Matrix.mulVec_mulVec]
      _ = dotProduct (WithLp.ofLp (colVec F j)) (gramMatrix .hyperbolic n *ᵥ WithLp.ofLp z) := by
          simp [Matrix.mulVec, dotProduct, colVec_apply]
      _ = 0 := hj
  have hz0 : WithLp.ofLp z = 0 := by
    calc WithLp.ofLp z
        = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ WithLp.ofLp z := (Matrix.one_mulVec _).symm
      _ = ((F * gramMatrix .hyperbolic n) * (Fᵀ * gramMatrix .hyperbolic n)) *ᵥ WithLp.ofLp z := by
          rw [mul_gramMatrix_mul_transpose_mul_gramMatrix hF]
      _ = (F * gramMatrix .hyperbolic n) *ᵥ
            ((Fᵀ * gramMatrix .hyperbolic n) *ᵥ WithLp.ofLp z) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  exact sub_eq_zero.mp (WithLp.ofLp_injective 2 hz0)

/-- Ambient linearity of space-form isometries: every intrinsic isometry
$g : \mathbb{X}^n \simeq_i \mathbb{X}^n$ of $\mathbb{E}^n$, $\mathbb{S}^n$, or $\mathbb{H}^n$ is
realized by an ambient $\mathbb{R}$-linear map $L : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$
agreeing with both $g$ on $\mathbb{X}^n$ and `MaterialVec.mapIsometry g` on
$\mathbb{R}^+ \mathbb{X}^n$. -/
theorem exists_linearMap_of_isometryEquiv {G : GeometryKind} {n : ℕ}
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) :
    ∃ L : Ambient n →ₗ[ℝ] Ambient n,
      (∀ p : ModelSpace G n, (g p).val = L p.val) ∧
      (∀ a : MaterialVec G n, (MaterialVec.mapIsometry g a).vec = L a.vec) := by
  obtain ⟨L, hL⟩ : ∃ L : Ambient n →ₗ[ℝ] Ambient n, ∀ p : ModelSpace G n, (g p).val = L p.val := by
    cases G
    · exact exists_linearMap_euclidean g
    · exact exists_linearMap_spherical g
    · exact exists_linearMap_hyperbolic g
  refine ⟨L, hL, fun a ↦ ?_⟩
  rcases mem_materialCone.mp a.mem_cone with ⟨m, hm, p, hp⟩
  have ha : a = MaterialVec.ofMassPoint m hm p :=
    MaterialVec.ext (hp.trans (MaterialVec.vec_ofMassPoint m hm p).symm)
  rw [ha, MaterialVec.mapIsometry_ofMassPoint, MaterialVec.vec_ofMassPoint,
    MaterialVec.vec_ofMassPoint, hL p, map_smul]

namespace MaterialVec

variable {G : GeometryKind} {n : ℕ}

/-- Continuity of `MaterialVec.mapIsometry g` on `MaterialVec G n`. -/
theorem continuous_mapIsometry (g : ModelSpace G n ≃ᵢ ModelSpace G n) :
    Continuous (mapIsometry g) := by
  obtain ⟨L, _, hLa⟩ := exists_linearMap_of_isometryEquiv g
  rw [(isInducing_vec G n).continuous_iff]
  have heq : MaterialVec.vec ∘ mapIsometry g = L ∘ MaterialVec.vec := funext hLa
  rw [heq]
  exact L.continuous_of_finiteDimensional.comp (continuous_vec G n)

/-- Additivity of `mapIsometry` on $\mathbb{R}^+ \mathbb{X}^n$. -/
@[simp, grind =] theorem mapIsometry_add (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (a b : MaterialVec G n) :
    mapIsometry g (a + b) = mapIsometry g a + mapIsometry g b := by
  obtain ⟨L, _, hLa⟩ := exists_linearMap_of_isometryEquiv g
  apply MaterialVec.ext
  rw [vec_add, hLa (a + b), hLa a, hLa b, vec_add, map_add]

@[simp, grind =] theorem mapIsometry_nsmul (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (k : ℕ) (a : MaterialVec G n) :
    mapIsometry g (k • a) = k • mapIsometry g a := by
  rw [← scaleNonneg_natCast, mapIsometry_scaleNonneg, scaleNonneg_natCast]

/-- `MaterialVec.mapIsometry g` commutes with finite sums. -/
theorem mapIsometry_sum (g : ModelSpace G n ≃ᵢ ModelSpace G n) {ι : Type*} (s : Finset ι)
    (f : ι → MaterialVec G n) :
    mapIsometry g (∑ i ∈ s, f i) = ∑ i ∈ s, mapIsometry g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, mapIsometry_add, ih]

end MaterialVec

/-! ### 2. Finite Mass Center Systems (`MassCenterSystem`) and Binary Operation $\oplus$ -/

/-- Axiom of zero mass: all material points with zero mass represent the same zero material vector
`0 : MaterialVec G n`. -/
theorem zero_mass_unique {G : GeometryKind} {n : ℕ} (p q : ModelSpace G n) :
    MaterialVec.ofMassPoint 0 le_rfl p = MaterialVec.ofMassPoint 0 le_rfl q := by
  simp

/-- A mass center system for finite material points $\mathcal{F}$ on $\mathbb{X}^n$, assigning to
every nonempty finite tuple of material vectors a mass center vector satisfying the axioms of
single point, overlapping, permutation and partition, isometry invariance, and continuity. -/
@[ext]
structure MassCenterSystem (G : GeometryKind) (n : ℕ) : Type where
  /-- Evaluation $\mathcal{F}\{\mathbf{a}_1, \dots, \mathbf{a}_N\} = \mathbf{a}_1 \oplus \dots
  \oplus \mathbf{a}_N$ on nonempty `N`-tuples (`1 ≤ N`). -/
  eval : ∀ {N : ℕ}, 1 ≤ N → (Fin N → MaterialVec G n) → MaterialVec G n
  /-- Axiom of single point: $\mathcal{F}(\mathbf{a}) = \mathbf{a}$. -/
  single_point : ∀ (f : Fin 1 → MaterialVec G n), eval (le_refl 1) f = f 0
  /-- Axiom of overlapping: $r_1 \mathbf{a} \oplus r_2 \mathbf{a} = (r_1 + r_2) \mathbf{a}$ for
  $r_1, r_2 \ge 0$. -/
  overlapping : ∀ (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (a : MaterialVec G n),
    eval (by decide : 1 ≤ 2) ![MaterialVec.scaleNonneg r₁ hr₁ a,
      MaterialVec.scaleNonneg r₂ hr₂ a] =
      MaterialVec.scaleNonneg (r₁ + r₂) (add_nonneg hr₁ hr₂) a
  /-- Axiom of permutation and partition: for $1 \le m < N$ and $\sigma \in S_N$,
  $\mathbf{a}_1 \oplus \dots \oplus \mathbf{a}_N = (\mathbf{a}_{\sigma(1)} \oplus \dots \oplus
  \mathbf{a}_{\sigma(m)}) \oplus (\mathbf{a}_{\sigma(m+1)} \oplus \dots \oplus
  \mathbf{a}_{\sigma(N)})$. -/
  perm_partition : ∀ {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m < N) (σ : Equiv.Perm (Fin N))
    (a : Fin N → MaterialVec G n),
    eval (by omega : 1 ≤ N) a =
      eval (by decide : 1 ≤ 2)
        ![eval hm1 (fun i : Fin m ↦ a (σ (Fin.castLE (by omega) i))),
          eval (by omega : 1 ≤ N - m) (fun j : Fin (N - m) ↦ a (σ ⟨m + j.1, by omega⟩))]
  /-- Axiom of isometry invariance: $g(\mathbf{a}_1) \oplus \dots \oplus g(\mathbf{a}_N) =
  g(\mathbf{a}_1 \oplus \dots \oplus \mathbf{a}_N)$. -/
  isometry_invariant : ∀ {N : ℕ} (hN : 1 ≤ N) (g : ModelSpace G n ≃ᵢ ModelSpace G n)
    (a : Fin N → MaterialVec G n),
    eval hN (fun i ↦ MaterialVec.mapIsometry g (a i)) = MaterialVec.mapIsometry g (eval hN a)
  /-- Axiom of continuity: if $t \mapsto \mathbf{a}(t)$ and $t \mapsto \mathbf{b}(t)$ are
  continuous, then $t \mapsto \mathbf{a}(t) \oplus \mathbf{b}(t)$ is continuous. -/
  continuous_pair : ∀ {T : Type} [TopologicalSpace T] (a b : T → MaterialVec G n),
    Continuous a → Continuous b →
      Continuous (fun t ↦ eval (by decide : 1 ≤ 2) ![a t, b t])

/-- The total mass $m_{\mathrm{tot}}(S) = \sum_{i=1}^N m_{\mathbf{a}_i}$ of a finite collection of
material vectors. -/
def totalMass {G : GeometryKind} {n N : ℕ} (a : Fin N → MaterialVec G n) : ℝ :=
  ∑ i : Fin N, (a i).mass

theorem totalMass_def {G : GeometryKind} {n N : ℕ} (a : Fin N → MaterialVec G n) :
    totalMass a = ∑ i : Fin N, (a i).mass := by rfl

@[simp, grind =] theorem totalMass_apply {G : GeometryKind} {n N : ℕ}
    (a : Fin N → MaterialVec G n) : totalMass a = ∑ i : Fin N, (a i).mass := by rfl

/-- Total mass of any finite collection of material vectors is nonnegative. -/
theorem totalMass_nonneg {G : GeometryKind} {n N : ℕ} (a : Fin N → MaterialVec G n) :
    0 ≤ totalMass a :=
  Finset.sum_nonneg fun i _ ↦ (a i).mass_nonneg

namespace MassCenterSystem

variable {G : GeometryKind} {n : ℕ}

/-- Binary mass-center operation $\mathbf{a} \oplus \mathbf{b} := \mathcal{F}\{\mathbf{a},
\mathbf{b}\}$. -/
def op (F : MassCenterSystem G n) (a b : MaterialVec G n) : MaterialVec G n :=
  F.eval (by decide : 1 ≤ 2) ![a, b]

theorem op_def (F : MassCenterSystem G n) (a b : MaterialVec G n) :
    F.op a b = F.eval (by decide : 1 ≤ 2) ![a, b] := by rfl

/-- Overlapping law for `F.op`: $(r_1 \mathbf{a}) \oplus (r_2 \mathbf{a}) = (r_1 + r_2)
\mathbf{a}$. -/
@[simp, grind =] theorem op_overlapping (F : MassCenterSystem G n) (r₁ r₂ : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (a : MaterialVec G n) :
    F.op (MaterialVec.scaleNonneg r₁ hr₁ a) (MaterialVec.scaleNonneg r₂ hr₂ a) =
      MaterialVec.scaleNonneg (r₁ + r₂) (add_nonneg hr₁ hr₂) a :=
  F.overlapping r₁ r₂ hr₁ hr₂ a

/-- Commutativity of $\oplus$: $\mathbf{a} \oplus \mathbf{b} = \mathbf{b} \oplus \mathbf{a}$. -/
theorem op_comm (F : MassCenterSystem G n) (a b : MaterialVec G n) :
    F.op a b = F.op b a := by
  have h := F.perm_partition (le_refl 1) (by decide : 1 < 2) (Equiv.swap 0 1) ![a, b]
  rw [F.single_point, F.single_point] at h
  exact h

/-- Recursive step `F.eval` on `k + 2` vectors equals `F.op (a 0) (F.eval _ (a ∘ Fin.succ))`. -/
theorem eval_eq_fold (F : MassCenterSystem G n) {k : ℕ} (a : Fin (k + 2) → MaterialVec G n) :
    F.eval (by omega : 1 ≤ k + 2) a =
      F.op (a 0) (F.eval (by omega : 1 ≤ k + 1) (fun j : Fin (k + 1) ↦ a j.succ)) := by
  have h := F.perm_partition (N := k + 2) (m := 1) (le_refl 1) (by omega) (Equiv.refl _) a
  rw [F.single_point] at h
  simp only [Equiv.refl_apply, Fin.castLE_zero] at h
  have htail : (fun j : Fin (k + 2 - 1) ↦ a ⟨1 + j.1, by omega⟩) =
      fun j : Fin (k + 1) ↦ a j.succ :=
    funext fun j ↦ congrArg a (Fin.ext (by dsimp; omega))
  exact h.trans (by rw [htail]; rfl)

/-- Associativity of $\oplus$: $(\mathbf{a} \oplus \mathbf{b}) \oplus \mathbf{c} =
\mathbf{a} \oplus (\mathbf{b} \oplus \mathbf{c})$. -/
theorem op_assoc (F : MassCenterSystem G n) (a b c : MaterialVec G n) :
    F.op (F.op a b) c = F.op a (F.op b c) := by
  have h1 := F.eval_eq_fold ![a, b, c]
  have htail1 : (fun j : Fin 2 ↦ (![a, b, c] : Fin 3 → MaterialVec G n) j.succ) = ![b, c] := by
    ext j; fin_cases j <;> rfl
  rw [htail1] at h1
  have h2 := F.perm_partition (N := 3) (m := 2) (by decide) (by decide) (Equiv.refl _) ![a, b, c]
  rw [F.single_point] at h2
  simp only [Equiv.refl_apply] at h2
  have hhead2 : (fun i : Fin 2 ↦ (![a, b, c] : Fin 3 → MaterialVec G n)
      (Fin.castLE (by omega) i)) = ![a, b] := by
    ext i; fin_cases i <;> rfl
  rw [hhead2] at h2
  exact h2.symm.trans h1

/-- Full permutation invariance of `F.eval`. -/
theorem eval_perm (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N) (σ : Equiv.Perm (Fin N))
    (a : Fin N → MaterialVec G n) :
    F.eval hN (fun i ↦ a (σ i)) = F.eval hN a := by
  rcases eq_or_lt_of_le hN with rfl | hN2
  · congr 1; ext i; fin_cases i; simp [Subsingleton.elim (σ 0) 0]
  · have h1 := F.perm_partition (le_refl 1) hN2 σ a
    have h2 := F.perm_partition (le_refl 1) hN2 (Equiv.refl _) (fun i ↦ a (σ i))
    exact h2.trans h1.symm

/-- Two `MassCenterSystem`s are equal if and only if their binary operations `op` agree. -/
theorem ext_op {F₁ F₂ : MassCenterSystem G n}
    (h : ∀ a b : MaterialVec G n, F₁.op a b = F₂.op a b) : F₁ = F₂ := by
  refine MassCenterSystem.ext (funext fun N ↦ funext fun hN ↦ funext fun a ↦ ?_)
  induction N with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero => rw [F₁.single_point, F₂.single_point]
      | succ m => rw [F₁.eval_eq_fold, F₂.eval_eq_fold, h, ih (by omega)]

/-- Continuity of `(a, b) ↦ F.op a b` on `MaterialVec G n × MaterialVec G n`. -/
theorem continuous_op (F : MassCenterSystem G n) :
    Continuous (fun p : MaterialVec G n × MaterialVec G n ↦ F.op p.1 p.2) :=
  F.continuous_pair Prod.fst Prod.snd continuous_fst continuous_snd

/-- Continuity of `t ↦ F.op (a t) (b t)` for continuous `a, b` on any topological space `T`. -/
theorem continuous_op_comp (F : MassCenterSystem G n) {T : Type*} [TopologicalSpace T]
    {a b : T → MaterialVec G n} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t ↦ F.op (a t) (b t)) :=
  F.continuous_op.comp (ha.prodMk hb)

/-- Isometry equivariance of `F.op`: $g(\mathbf{a}) \oplus g(\mathbf{b}) = g(\mathbf{a} \oplus
\mathbf{b})$. -/
@[simp, grind =] theorem mapIsometry_op (F : MassCenterSystem G n)
    (g : ModelSpace G n ≃ᵢ ModelSpace G n) (a b : MaterialVec G n) :
    F.op (MaterialVec.mapIsometry g a) (MaterialVec.mapIsometry g b) =
      MaterialVec.mapIsometry g (F.op a b) := by
  have h := F.isometry_invariant (by decide : 1 ≤ 2) g ![a, b]
  have hpair : (fun i : Fin 2 ↦ MaterialVec.mapIsometry g (![a, b] i)) =
      ![MaterialVec.mapIsometry g a, MaterialVec.mapIsometry g b] := by
    ext i; fin_cases i <;> rfl
  rwa [hpair] at h

/-- Construct a `MassCenterSystem G n` from a commutative, associative, continuous,
isometry-equivariant, overlapping binary operation `op` on `MaterialVec G n`. -/
def ofBinaryOp (op : MaterialVec G n → MaterialVec G n → MaterialVec G n)
    (hcomm : ∀ a b, op a b = op b a)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hoverlap : ∀ (r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (a : MaterialVec G n),
      op (MaterialVec.scaleNonneg r₁ hr₁ a) (MaterialVec.scaleNonneg r₂ hr₂ a) =
        MaterialVec.scaleNonneg (r₁ + r₂) (add_nonneg hr₁ hr₂) a)
    (hiso : ∀ (g : ModelSpace G n ≃ᵢ ModelSpace G n) (a b : MaterialVec G n),
      op (MaterialVec.mapIsometry g a) (MaterialVec.mapIsometry g b) =
        MaterialVec.mapIsometry g (op a b))
    (hcont : Continuous (fun p : MaterialVec G n × MaterialVec G n ↦ op p.1 p.2)) :
    MassCenterSystem G n := by
  have hc : Std.Commutative op := ⟨hcomm⟩
  have ha : Std.Associative op := ⟨hassoc⟩
  have hop_zero_r : ∀ a, op a 0 = a := fun a ↦ by
    simpa using hoverlap 1 0 zero_le_one le_rfl a
  have hop_two : ∀ x y : MaterialVec G n,
      (Finset.univ : Finset (Fin 2)).fold op 0 ![x, y] = op x y := fun x y ↦ by
    have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
    rw [huniv, Finset.fold_insert (by decide), Finset.fold_singleton, hop_zero_r]; rfl
  refine
    { eval := fun {_} _ a ↦ Finset.univ.fold op 0 a
      single_point := fun f ↦ by
        have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by decide
        rw [huniv, Finset.fold_singleton, hop_zero_r]
      overlapping := fun r₁ r₂ hr₁ hr₂ a ↦ (hop_two _ _).trans (hoverlap r₁ r₂ hr₁ hr₂ a)
      perm_partition := fun {N m} hm1 hmN σ a ↦ by
        rw [hop_two]
        let e1 : Fin m ↪ Fin N :=
          ⟨fun i ↦ Fin.castLE (by omega) i,
            fun i j hij ↦ Fin.ext (by simpa using congrArg Fin.val hij)⟩
        let e2 : Fin (N - m) ↪ Fin N :=
          ⟨fun j ↦ ⟨m + j.1, by omega⟩, fun i j hij ↦ Fin.ext (by
            have hv := congrArg Fin.val hij; dsimp at hv; omega)⟩
        have he1_val : ∀ i : Fin m, (e1 i).1 = i.1 := fun _ ↦ rfl
        have he2_val : ∀ j : Fin (N - m), (e2 j).1 = m + j.1 := fun _ ↦ rfl
        have hdisj : Disjoint (Finset.univ.map e1) (Finset.univ.map e2) := by
          rw [Finset.disjoint_left]
          intro k hk1 hk2
          rcases Finset.mem_map.mp hk1 with ⟨i, _, rfl⟩
          rcases Finset.mem_map.mp hk2 with ⟨j, _, hj⟩
          have hv := congrArg Fin.val hj
          rw [he2_val, he1_val] at hv; omega
        have hunion : (Finset.univ.map e1).disjUnion (Finset.univ.map e2) hdisj = Finset.univ := by
          ext k
          simp only [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
          by_cases hk : k.1 < m
          · exact Or.inl ⟨⟨k.1, hk⟩, Fin.ext (he1_val ⟨k.1, hk⟩)⟩
          · exact Or.inr ⟨⟨k.1 - m, by omega⟩, Fin.ext (by rw [he2_val]; dsimp; omega)⟩
        have hperm : Finset.univ.fold op 0 a = Finset.univ.fold op 0 (fun k ↦ a (σ k)) := by
          have hmap : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin N)) := by
            ext k; simp
          conv_lhs => rw [← hmap, Finset.fold_map]
          rfl
        rw [hperm]; conv_lhs => rw [← hunion, ← hop_zero_r 0]
        rw [Finset.fold_disjUnion, Finset.fold_map, Finset.fold_map]; rfl
      isometry_invariant := fun {N} _ g a ↦ by
        suffices ∀ s : Finset (Fin N),
            s.fold op 0 (fun i ↦ MaterialVec.mapIsometry g (a i)) =
              MaterialVec.mapIsometry g (s.fold op 0 a) from this Finset.univ
        intro s; induction s using Finset.cons_induction with
        | empty => simp
        | cons i s hi ih => rw [Finset.fold_cons, Finset.fold_cons, ih, hiso]
      continuous_pair := fun a b ha_cont hb_cont ↦ by
        have heq : (fun t ↦ (Finset.univ : Finset (Fin 2)).fold op 0 ![a t, b t]) =
            fun t ↦ op (a t) (b t) := funext fun t ↦ hop_two (a t) (b t)
        rw [heq]; exact hcont.comp (ha_cont.prodMk hb_cont) }

@[simp, grind =] theorem ofBinaryOp_op (op : MaterialVec G n → MaterialVec G n → MaterialVec G n)
    (hcomm hassoc hoverlap hiso hcont) (a b : MaterialVec G n) :
    (ofBinaryOp op hcomm hassoc hoverlap hiso hcont).op a b = op a b := by
  have hc : Std.Commutative op := ⟨hcomm⟩
  have ha : Std.Associative op := ⟨hassoc⟩
  have hop_zero_r : ∀ x, op x 0 = x := fun x ↦ by
    simpa using hoverlap 1 0 zero_le_one le_rfl x
  change (Finset.univ : Finset (Fin 2)).fold op 0 ![a, b] = op a b
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [huniv, Finset.fold_insert (by decide), Finset.fold_singleton, hop_zero_r]; rfl

/-- The centered mass $m_{\mathrm{cen}}(S) = m_{\mathbf{a}_1 \oplus \dots \oplus \mathbf{a}_N}$ of
a nonempty finite collection of material vectors. -/
def centeredMass (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) : ℝ :=
  (F.eval hN a).mass

theorem centeredMass_def (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) :
    F.centeredMass hN a = (F.eval hN a).mass := by rfl

@[simp, grind =] theorem centeredMass_apply (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) :
    F.centeredMass hN a = (F.eval hN a).mass := by rfl

/-- Centered mass of any nonempty finite collection of material vectors is nonnegative. -/
theorem centeredMass_nonneg (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) : 0 ≤ F.centeredMass hN a :=
  (F.eval hN a).mass_nonneg

/-- The mass center $[\mathbf{a}_1 \oplus \dots \oplus \mathbf{a}_N] \in \mathbb{X}^n$ of a
nonempty finite collection of material vectors with nonzero mass center vector. -/
def massCenter (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) (hne : F.eval hN a ≠ 0) : ModelSpace G n :=
  (F.eval hN a).toModelSpace hne

theorem massCenter_def (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) (hne : F.eval hN a ≠ 0) :
    F.massCenter hN a hne = (F.eval hN a).toModelSpace hne := by rfl

@[simp, grind =] theorem val_massCenter (F : MassCenterSystem G n) {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → MaterialVec G n) (hne : F.eval hN a ≠ 0) :
    (F.massCenter hN a hne).val = (F.eval hN a).pointVec := by
  rw [massCenter_def, MaterialVec.val_toModelSpace]

/-! ### 3. Identity Rule and Scalar Homogeneity -/

/-- Right identity law for $\oplus$: $\mathbf{a} \oplus \mathbf{0} = \mathbf{a}$ for every material
vector $\mathbf{a}$. -/
@[simp, grind =] theorem op_zero_right (F : MassCenterSystem G n) (a : MaterialVec G n) :
    F.op a 0 = a := by
  simpa using F.op_overlapping 1 0 zero_le_one le_rfl a

/-- Left identity law for $\oplus$: $\mathbf{0} \oplus \mathbf{a} = \mathbf{a}$ for every material
vector $\mathbf{a}$. -/
@[simp, grind =] theorem op_zero_left (F : MassCenterSystem G n) (a : MaterialVec G n) :
    F.op 0 a = a := by
  simpa using F.op_overlapping 0 1 le_rfl zero_le_one a

private lemma op_nsmul_self_one (F : MassCenterSystem G n) (m : ℕ) (x : MaterialVec G n) :
    F.op (m • x) x = (m + 1) • x := by
  have h := F.op_overlapping (m : ℝ) 1 (Nat.cast_nonneg m) zero_le_one x
  rw [MaterialVec.scaleNonneg_natCast, MaterialVec.scaleNonneg_one_left] at h
  refine h.trans (MaterialVec.ext ?_)
  rw [MaterialVec.vec_scaleNonneg, MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ]
  congr 1; push_cast; ring

/-- Iterating `F.eval` on `k` copies of `a` (`1 ≤ k`) yields `k • a`. -/
theorem nsmul_eq_iterated_op (F : MassCenterSystem G n) {k : ℕ} (hk : 1 ≤ k)
    (a : MaterialVec G n) :
    F.eval hk (fun _ : Fin k ↦ a) = k • a := by
  induction k with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero => simp [F.single_point]
      | succ l => rw [F.eval_eq_fold, ih (by omega), F.op_comm, op_nsmul_self_one]

/-- Natural-number homogeneity of `F.op`: $(k \mathbf{a}) \oplus (k \mathbf{b}) = k (\mathbf{a}
\oplus \mathbf{b})$ for all $k \in \mathbb{N}$. -/
theorem op_nsmul (F : MassCenterSystem G n) (k : ℕ) (a b : MaterialVec G n) :
    F.op (k • a) (k • b) = k • F.op a b := by
  induction k with
  | zero => simp
  | succ m ih =>
      calc F.op ((m + 1) • a) ((m + 1) • b)
          = F.op (F.op (m • a) a) (F.op (m • b) b) := by
              rw [← op_nsmul_self_one F m a, ← op_nsmul_self_one F m b]
        _ = F.op (F.op (m • a) (m • b)) (F.op a b) := by
            rw [F.op_assoc, ← F.op_assoc a (m • b) b, F.op_comm a (m • b),
              F.op_assoc (m • b) a b, F.op_assoc]
        _ = F.op (m • F.op a b) (F.op a b) := by rw [ih]
        _ = (m + 1) • F.op a b := op_nsmul_self_one F m (F.op a b)

private lemma op_scaleNonneg_nat_div (F : MassCenterSystem G n) (l k : ℕ) (hk : 1 ≤ k)
    (a b : MaterialVec G n) :
    F.op (MaterialVec.scaleNonneg ((l : ℝ) / (k : ℝ)) (by positivity) a)
      (MaterialVec.scaleNonneg ((l : ℝ) / (k : ℝ)) (by positivity) b) =
      MaterialVec.scaleNonneg ((l : ℝ) / (k : ℝ)) (by positivity) (F.op a b) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : ∀ x : MaterialVec G n,
      k • MaterialVec.scaleNonneg ((l : ℝ) / (k : ℝ)) (by positivity) x = l • x := fun x ↦ by
    apply MaterialVec.ext
    rw [MaterialVec.vec_nsmul, MaterialVec.vec_scaleNonneg, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_div_cancel₀ _ hk_ne, Nat.cast_smul_eq_nsmul, ← MaterialVec.vec_nsmul]
  have heq : k • F.op (MaterialVec.scaleNonneg ((l : ℝ) / (k : ℝ)) (by positivity) a)
        (MaterialVec.scaleNonneg ((l : ℝ) / (k : ℝ)) (by positivity) b) =
      k • MaterialVec.scaleNonneg ((l : ℝ) / (k : ℝ)) (by positivity) (F.op a b) := by
    rw [← F.op_nsmul, hmul a, hmul b, F.op_nsmul, hmul (F.op a b)]
  apply MaterialVec.ext
  have hvec := congrArg MaterialVec.vec heq
  rw [MaterialVec.vec_nsmul, MaterialVec.vec_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    ← Nat.cast_smul_eq_nsmul ℝ] at hvec
  exact smul_right_injective (Ambient n) hk_ne hvec

/-- Nonnegative scalar homogeneity of $\oplus$: $(r \mathbf{a}) \oplus (r \mathbf{b}) =
r (\mathbf{a} \oplus \mathbf{b})$ for all $r \ge 0$. -/
@[simp, grind =] theorem op_scaleNonneg (F : MassCenterSystem G n) (r : ℝ) (hr : 0 ≤ r)
    (a b : MaterialVec G n) :
    F.op (MaterialVec.scaleNonneg r hr a) (MaterialVec.scaleNonneg r hr b) =
      MaterialVec.scaleNonneg r hr (F.op a b) := by
  let f₁ : ℝ → MaterialVec G n := fun s ↦ F.op (Real.toNNReal s • a) (Real.toNNReal s • b)
  let f₂ : ℝ → MaterialVec G n := fun s ↦ Real.toNNReal s • F.op a b
  have hf₁ : Continuous f₁ :=
    F.continuous_op_comp (continuous_real_toNNReal.smul continuous_const)
      (continuous_real_toNNReal.smul continuous_const)
  have hf₂ : Continuous f₂ := continuous_real_toNNReal.smul continuous_const
  let seq : ℕ → ℝ := fun m ↦ (⌊r * (m + 1 : ℝ)⌋₊ : ℝ) / (m + 1 : ℝ)
  have hseq_nonneg : ∀ m : ℕ, 0 ≤ seq m := fun m ↦ by dsimp [seq]; positivity
  have hseq_eq : ∀ m : ℕ, f₁ (seq m) = f₂ (seq m) := fun m ↦ by
    dsimp [f₁, f₂]
    rw [← MaterialVec.scaleNonneg_eq_toNNReal_smul (seq m) (hseq_nonneg m) a,
      ← MaterialVec.scaleNonneg_eq_toNNReal_smul (seq m) (hseq_nonneg m) b,
      ← MaterialVec.scaleNonneg_eq_toNNReal_smul (seq m) (hseq_nonneg m) (F.op a b)]
    have hdiv := op_scaleNonneg_nat_div F ⌊r * (m + 1 : ℝ)⌋₊ (m + 1) (by omega) a b
    push_cast at hdiv
    exact hdiv
  have hseq_lim : Tendsto seq atTop (𝓝 r) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun m : ℕ ↦ r - 1 / (m + 1 : ℝ)) (h := fun _ : ℕ ↦ r)
      (by simpa [sub_zero] using
        (tendsto_const_nhds (x := r)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
      tendsto_const_nhds (fun m ↦ ?_) (fun m ↦ ?_)
    · dsimp [seq]
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      rw [le_div_iff₀ hm_pos]
      have hlt := Nat.lt_floor_add_one (r * (m + 1 : ℝ))
      have hmul : (r - 1 / (m + 1 : ℝ)) * (m + 1 : ℝ) = r * (m + 1 : ℝ) - 1 := by
        field_simp [hm_pos.ne']
      linarith
    · dsimp [seq]
      have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      exact (div_le_iff₀ hm_pos).mpr (Nat.floor_le (mul_nonneg hr hm_pos.le))
  have hlim1 : Tendsto (fun m ↦ f₁ (seq m)) atTop (𝓝 (f₁ r)) :=
    (hf₁.tendsto r).comp hseq_lim
  have hlim2 : Tendsto (fun m ↦ f₂ (seq m)) atTop (𝓝 (f₂ r)) :=
    (hf₂.tendsto r).comp hseq_lim
  simp only [hseq_eq] at hlim1
  have heq_r : f₁ r = f₂ r := tendsto_nhds_unique hlim1 hlim2
  dsimp [f₁, f₂] at heq_r
  rwa [← MaterialVec.scaleNonneg_eq_toNNReal_smul r hr a,
    ← MaterialVec.scaleNonneg_eq_toNNReal_smul r hr b,
    ← MaterialVec.scaleNonneg_eq_toNNReal_smul r hr (F.op a b)] at heq_r

/-- Positive-scalar homogeneity of $\oplus$: $(r \mathbf{a}) \oplus (r \mathbf{b}) =
r (\mathbf{a} \oplus \mathbf{b})$ for all $r > 0$. -/
theorem op_scaleNonneg_pos (F : MassCenterSystem G n) {r : ℝ} (hr : 0 < r)
    (a b : MaterialVec G n) :
    F.op (MaterialVec.scaleNonneg r hr.le a) (MaterialVec.scaleNonneg r hr.le b) =
      MaterialVec.scaleNonneg r hr.le (F.op a b) :=
  F.op_scaleNonneg r hr.le a b

end MassCenterSystem

end Papers.arxiv_2412_03080
