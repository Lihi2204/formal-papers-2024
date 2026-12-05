module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Apruzzi, Sakura Schafer-Nameki,
   Alison Warman, "Non-Invertible Symmetries in 6d from Green-Schwarz Automorphisms",
   arXiv:2411.09674 (v1), https://arxiv.org/abs/2411.09674v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.LinearAlgebra.FiniteBilinearModule.KleinFour
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Triality
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection

/-!
# Defect Group, Lagrangian Polarizations, and $S_3$ Green-Schwarz Automorphisms

Formalization of the defect group, quadratic spin and braiding pairings, Lagrangian polarizations,
absolute theories, $S_3$ Green-Schwarz (GS) automorphisms, topological operations $(\sigma, \tau)$,
and 't Hooft anomaly obstructions for the 6d $\mathcal{N}=(2,0)$ $\mathfrak{so}(8)$ SCFT from
Apruzzi, Schafer-Nameki, and Warman (`arXiv:2411.09674v1`, Section 2.1–2.2, Table 1, Fig. 1,
Section 4.1.1 & 4.2.4). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2411_09674

open Matrix TauCeti TauCeti.IntegralLattice

/-! ## 1. Even symmetric nondegenerate integral lattices and defect groups -/

section MatrixDefect

variable {r : ℕ}

/-- The image $K \mathbb{Z}^r \subseteq \mathbb{Z}^r$ of an integral square matrix `K`. -/
def defectSubmodule (K : Matrix (Fin r) (Fin r) ℤ) : Submodule ℤ (Fin r → ℤ) :=
  LinearMap.range K.mulVecLin

/-- The defect group $\mathbb{D} = \mathbb{Z}^r / K \mathbb{Z}^r$ of an integral matrix `K`. -/
abbrev MatrixDefectGroup (K : Matrix (Fin r) (Fin r) ℤ) : Type :=
  (Fin r → ℤ) ⧸ defectSubmodule K

/-- Every element of `MatrixDefectGroup K` is annihilated by `|K.det|` via `K * K.adjugate`. -/
theorem abs_det_zsmul_eq_zero (K : Matrix (Fin r) (Fin r) ℤ) (x : MatrixDefectGroup K) :
    |K.det| • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    refine ⟨Int.sign K.det • (K.adjugate *ᵥ v), ?_⟩
    rw [LinearMap.map_smul, mulVecLin_apply, mulVec_mulVec, mul_adjugate, smul_mulVec,
      one_mulVec, smul_smul, Int.sign_mul_self, Int.natCast_natAbs]

/-- The defect group of a nondegenerate integral matrix (`K.det ≠ 0`) is finite. -/
theorem finite_matrixDefectGroup {K : Matrix (Fin r) (Fin r) ℤ} (hK : K.det ≠ 0) :
    Finite (MatrixDefectGroup K) := by
  refine Module.finite_of_fg_torsion (MatrixDefectGroup K) fun x ↦
    ⟨⟨K.det, mem_nonZeroDivisors_of_ne_zero hK⟩, ?_⟩
  change K.det • x = 0
  rw [← Int.sign_mul_abs K.det, mul_smul, abs_det_zsmul_eq_zero, smul_zero]

private noncomputable def rawBilin (K : Matrix (Fin r) (Fin r) ℤ) (u v : Fin r → ℤ) : ℚ :=
  (fun i ↦ (u i : ℚ)) ⬝ᵥ ((K.map (Int.castRingHom ℚ))⁻¹ *ᵥ fun i ↦ (v i : ℚ))

private lemma even_mulVec_dotProduct_self :
    ∀ {n : ℕ} {K : Matrix (Fin n) (Fin n) ℤ} (_ : K.IsSymm) (_ : ∀ i, Even (K i i))
      (w : Fin n → ℤ), Even ((K *ᵥ w) ⬝ᵥ w)
  | 0, _, _, _, _ => by simp [dotProduct]
  | n + 1, K, hSymm, hEven, w => by
    let K' : Matrix (Fin n) (Fin n) ℤ := fun i j ↦ K i.succ j.succ
    have hind := even_mulVec_dotProduct_self
      (show K'.IsSymm by ext i j; exact hSymm.apply i.succ j.succ)
      (fun i ↦ hEven i.succ) (w ∘ Fin.succ)
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, Function.comp_apply, K'] at hind ⊢
    have hcross : ∑ x : Fin n, K x.succ 0 * w 0 * w x.succ =
        ∑ x : Fin n, K 0 x.succ * w x.succ * w 0 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hSymm.apply 0 x.succ]; ring
    have hrew : (K 0 0 * w 0 + ∑ x : Fin n, K 0 x.succ * w x.succ) * w 0 +
        ∑ x : Fin n, (K x.succ 0 * w 0 +
          ∑ y : Fin n, K x.succ y.succ * w y.succ) * w x.succ =
        K 0 0 * (w 0 * w 0) + 2 * ∑ x : Fin n, K 0 x.succ * w x.succ * w 0 +
          ∑ x : Fin n, (∑ y : Fin n, K x.succ y.succ * w y.succ) * w x.succ := by
      simp only [Finset.sum_add_distrib, Finset.sum_mul, add_mul]; rw [hcross]; ring
    rw [hrew]; exact (((hEven 0).mul_right _).add (even_two_mul _)).add hind

private lemma rawBilin_symm {K : Matrix (Fin r) (Fin r) ℤ} (hSymm : K.IsSymm)
    (u v : Fin r → ℤ) : rawBilin K u v = rawBilin K v u := by
  have hInv : ((K.map (Int.castRingHom ℚ))⁻¹)ᵀ = (K.map (Int.castRingHom ℚ))⁻¹ := by
    rw [transpose_nonsing_inv, ← Matrix.transpose_map, hSymm.eq]
  rw [rawBilin, rawBilin, dotProduct_mulVec, ← vecMul_transpose, hInv, dotProduct_comm]

private lemma rawBilin_add_left (K : Matrix (Fin r) (Fin r) ℤ) (u₁ u₂ v : Fin r → ℤ) :
    rawBilin K (u₁ + u₂) v = rawBilin K u₁ v + rawBilin K u₂ v := by
  have h : (fun i ↦ ((u₁ + u₂) i : ℚ)) = (fun i ↦ (u₁ i : ℚ)) + fun i ↦ (u₂ i : ℚ) := by
    ext i; simp
  rw [rawBilin, rawBilin, rawBilin, h, add_dotProduct]

private lemma rawBilin_add_right {K : Matrix (Fin r) (Fin r) ℤ} (hSymm : K.IsSymm)
    (u v₁ v₂ : Fin r → ℤ) : rawBilin K u (v₁ + v₂) = rawBilin K u v₁ + rawBilin K u v₂ := by
  rw [rawBilin_symm hSymm, rawBilin_add_left, rawBilin_symm hSymm u v₁, rawBilin_symm hSymm u v₂]

private lemma rawBilin_mulVec_right {K : Matrix (Fin r) (Fin r) ℤ} (hDet : K.det ≠ 0)
    (u w : Fin r → ℤ) : rawBilin K u (K *ᵥ w) = ((u ⬝ᵥ w : ℤ) : ℚ) := by
  have hU : IsUnit ((Int.castRingHom ℚ).mapMatrix K).det := by
    rw [← RingHom.map_det]; exact Ne.isUnit (Int.cast_ne_zero.mpr hDet)
  rw [RingHom.mapMatrix_apply] at hU
  have hv : (fun i ↦ ((K *ᵥ w) i : ℚ)) = K.map (Int.castRingHom ℚ) *ᵥ fun i ↦ (w i : ℚ) := by
    ext i; simp [mulVec, dotProduct]
  rw [rawBilin, hv, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]; simp [dotProduct]

/-- The $\mathbb{Q}/\mathbb{Z}$-valued braiding pairing
$([u], [v]) \mapsto u^T K^{-1} v \bmod \mathbb{Z}$ on `MatrixDefectGroup K` (eq. (4.4)). -/
noncomputable def defectBraiding {K : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : K.IsSymm) (hDet : K.det ≠ 0) :
    MatrixDefectGroup K → MatrixDefectGroup K → AddCircle (1 : ℚ) :=
  Quotient.lift₂
    (fun u v ↦ (((fun i ↦ (u i : ℚ)) ⬝ᵥ
      ((K.map (Int.castRingHom ℚ))⁻¹ *ᵥ fun i ↦ (v i : ℚ)) : ℚ) : AddCircle (1 : ℚ)))
    (fun u₁ v₁ u₂ v₂ hu hv ↦ by
      change ((rawBilin K u₁ v₁ : ℚ) : AddCircle (1 : ℚ)) = (rawBilin K u₂ v₂ : AddCircle (1 : ℚ))
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      obtain ⟨wu, hwu⟩ := (Submodule.quotientRel_def (defectSubmodule K)).mp hu
      obtain ⟨wv, hwv⟩ := (Submodule.quotientRel_def (defectSubmodule K)).mp hv
      have hu' : u₁ = u₂ + K *ᵥ wu := by rw [← mulVecLin_apply, hwu]; abel
      have hv' : v₁ = v₂ + K *ᵥ wv := by rw [← mulVecLin_apply, hwv]; abel
      refine ⟨u₂ ⬝ᵥ wv + v₂ ⬝ᵥ wu + (K *ᵥ wu) ⬝ᵥ wv, ?_⟩
      rw [zsmul_one, hu', hv', rawBilin_add_left, rawBilin_add_right hSymm,
        rawBilin_add_right hSymm, rawBilin_mulVec_right hDet,
        rawBilin_symm hSymm (K *ᵥ wu) v₂, rawBilin_mulVec_right hDet, rawBilin_mulVec_right hDet]
      push_cast; ring)

/-- Evaluation of `defectBraiding` on quotient representatives. -/
@[simp] theorem defectBraiding_mk {K : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : K.IsSymm) (hDet : K.det ≠ 0) (u v : Fin r → ℤ) :
    defectBraiding hSymm hDet (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) =
      (((fun i ↦ (u i : ℚ)) ⬝ᵥ
        ((K.map (Int.castRingHom ℚ))⁻¹ *ᵥ fun i ↦ (v i : ℚ)) : ℚ) : AddCircle (1 : ℚ)) := rfl

/-- Symmetry of `defectBraiding`. -/
theorem defectBraiding_symm {K : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : K.IsSymm) (hDet : K.det ≠ 0) (x y : MatrixDefectGroup K) :
    defectBraiding hSymm hDet x y = defectBraiding hSymm hDet y x := by
  induction x using Submodule.Quotient.induction_on with
  | _ u => induction y using Submodule.Quotient.induction_on with
    | _ v => exact congrArg _ (rawBilin_symm hSymm u v)

/-- The $\mathbb{Q}/\mathbb{Z}$-valued quadratic spin
$[v] \mapsto \frac{1}{2} v^T K^{-1} v \bmod \mathbb{Z}$ on `MatrixDefectGroup K` (eq. (4.3)). -/
noncomputable def defectSpin {K : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : K.IsSymm) (hEven : ∀ i, Even (K i i)) (hDet : K.det ≠ 0) :
    MatrixDefectGroup K → AddCircle (1 : ℚ) :=
  Quotient.lift
    (fun v ↦ (((1 / 2 : ℚ) * ((fun i ↦ (v i : ℚ)) ⬝ᵥ
      ((K.map (Int.castRingHom ℚ))⁻¹ *ᵥ fun i ↦ (v i : ℚ))) : ℚ) : AddCircle (1 : ℚ)))
    (fun v₁ v₂ hv ↦ by
      change (((1 / 2 : ℚ) * rawBilin K v₁ v₁ : ℚ) : AddCircle (1 : ℚ)) =
        (((1 / 2 : ℚ) * rawBilin K v₂ v₂ : ℚ) : AddCircle (1 : ℚ))
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
      obtain ⟨w, hw⟩ := (Submodule.quotientRel_def (defectSubmodule K)).mp hv
      have hv' : v₁ = v₂ + K *ᵥ w := by rw [← mulVecLin_apply, hw]; abel
      obtain ⟨k, hk⟩ := even_mulVec_dotProduct_self hSymm hEven w
      refine ⟨v₂ ⬝ᵥ w + k, ?_⟩
      rw [zsmul_one, hv', rawBilin_add_left, rawBilin_add_right hSymm, rawBilin_add_right hSymm,
        rawBilin_mulVec_right hDet, rawBilin_symm hSymm (K *ᵥ w) v₂, rawBilin_mulVec_right hDet,
        rawBilin_mulVec_right hDet, hk]
      push_cast; ring)

/-- Evaluation of `defectSpin` on a quotient representative. -/
@[simp] theorem defectSpin_mk {K : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : K.IsSymm) (hEven : ∀ i, Even (K i i)) (hDet : K.det ≠ 0) (v : Fin r → ℤ) :
    defectSpin hSymm hEven hDet (Submodule.Quotient.mk v) =
      (((1 / 2 : ℚ) * ((fun i ↦ (v i : ℚ)) ⬝ᵥ
        ((K.map (Int.castRingHom ℚ))⁻¹ *ᵥ fun i ↦ (v i : ℚ))) : ℚ) : AddCircle (1 : ℚ)) := rfl

/-- Quadratic refinement relation connecting `defectSpin` and `defectBraiding` (eq. (4.4)). -/
theorem defectSpin_add {K : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : K.IsSymm) (hEven : ∀ i, Even (K i i)) (hDet : K.det ≠ 0)
    (x y : MatrixDefectGroup K) :
    defectSpin hSymm hEven hDet (x + y) =
      defectSpin hSymm hEven hDet x + defectSpin hSymm hEven hDet y +
        defectBraiding hSymm hDet x y := by
  induction x using Submodule.Quotient.induction_on with
  | _ u => induction y using Submodule.Quotient.induction_on with
    | _ v =>
      rw [← Submodule.Quotient.mk_add, defectSpin_mk, defectSpin_mk, defectSpin_mk,
        defectBraiding_mk, ← AddCircle.coe_add, ← AddCircle.coe_add]
      congr 1; change (1 / 2 : ℚ) * rawBilin K (u + v) (u + v) =
        (1 / 2 : ℚ) * rawBilin K u u + (1 / 2 : ℚ) * rawBilin K v v + rawBilin K u v
      rw [rawBilin_add_left, rawBilin_add_right hSymm, rawBilin_add_right hSymm,
        rawBilin_symm hSymm v u]; ring

/-- Contragredient action $[v] \mapsto [(\eta^T)^{-1} v]$ of an orthogonal lattice automorphism
$\eta$ ($\eta^T K \eta = K$, `IsUnit η.det`) on `MatrixDefectGroup K` (eq. (2.1)). -/
noncomputable def defectContragredientEquiv (K : Matrix (Fin r) (Fin r) ℤ)
    {η : Matrix (Fin r) (Fin r) ℤ} (hη : ηᵀ * K * η = K) (hUnit : IsUnit η.det) :
    MatrixDefectGroup K ≃+ MatrixDefectGroup K :=
  have hUnitT : IsUnit ηᵀ.det := by simpa using hUnit
  { toFun := (Submodule.mapQ (defectSubmodule K) (defectSubmodule K) (ηᵀ)⁻¹.mulVecLin
      fun _ ⟨w, hw⟩ ↦ ⟨η *ᵥ w, by
        have hc : (ηᵀ)⁻¹ * K = K * η := by
          calc (ηᵀ)⁻¹ * K = (ηᵀ)⁻¹ * (ηᵀ * K * η) := by rw [hη]
            _ = ((ηᵀ)⁻¹ * ηᵀ) * (K * η) := by simp only [Matrix.mul_assoc]
            _ = K * η := by rw [nonsing_inv_mul _ hUnitT, Matrix.one_mul]
        rw [← hw]; simp only [mulVecLin_apply, mulVec_mulVec, hc]⟩).toAddMonoidHom
    invFun := (Submodule.mapQ (defectSubmodule K) (defectSubmodule K) ηᵀ.mulVecLin
      fun _ ⟨w, hw⟩ ↦ ⟨η⁻¹ *ᵥ w, by
        have hc : ηᵀ * K = K * η⁻¹ := by
          calc ηᵀ * K = (ηᵀ * K * η) * η⁻¹ := by
                rw [Matrix.mul_assoc, mul_nonsing_inv _ hUnit, Matrix.mul_one]
            _ = K * η⁻¹ := by rw [hη]
        rw [← hw]; simp only [mulVecLin_apply, mulVec_mulVec, hc]⟩).toAddMonoidHom
    left_inv := fun x ↦ by induction x using Submodule.Quotient.induction_on with
      | _ v =>
        simp only [LinearMap.toAddMonoidHom_coe, Submodule.mapQ_apply, mulVecLin_apply]
        rw [mulVec_mulVec, mul_nonsing_inv _ hUnitT, one_mulVec]
    right_inv := fun x ↦ by induction x using Submodule.Quotient.induction_on with
      | _ v =>
        simp only [LinearMap.toAddMonoidHom_coe, Submodule.mapQ_apply, mulVecLin_apply]
        rw [mulVec_mulVec, nonsing_inv_mul _ hUnitT, one_mulVec]
    map_add' := fun x y ↦ map_add _ x y }

/-- Evaluation of `defectContragredientEquiv` on a quotient representative. -/
@[simp] theorem defectContragredientEquiv_apply (K : Matrix (Fin r) (Fin r) ℤ)
    {η : Matrix (Fin r) (Fin r) ℤ} (hη : ηᵀ * K * η = K) (hUnit : IsUnit η.det)
    (v : Fin r → ℤ) :
    defectContragredientEquiv K hη hUnit (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk ((ηᵀ)⁻¹ *ᵥ v) := by simp [defectContragredientEquiv]

private lemma rawBilin_contragredient (K : Matrix (Fin r) (Fin r) ℤ)
    {η : Matrix (Fin r) (Fin r) ℤ} (hη : ηᵀ * K * η = K) (hUnit : IsUnit η.det)
    (u v : Fin r → ℤ) : rawBilin K ((ηᵀ)⁻¹ *ᵥ u) ((ηᵀ)⁻¹ *ᵥ v) = rawBilin K u v := by
  have hUnitT : IsUnit ηᵀ.det := by simpa using hUnit
  let g : Matrix (Fin r) (Fin r) ℤ →+* Matrix (Fin r) (Fin r) ℚ :=
    RingHom.mapMatrix (Int.castRingHom ℚ)
  have hinv : (ηᵀ)⁻¹.map (Int.castRingHom ℚ) = (ηᵀ.map (Int.castRingHom ℚ))⁻¹ :=
    (Matrix.inv_eq_left_inv (by
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← g.map_mul,
        nonsing_inv_mul _ hUnitT, g.map_one])).symm
  have hrat : (η.map (Int.castRingHom ℚ))ᵀ * K.map (Int.castRingHom ℚ) *
      η.map (Int.castRingHom ℚ) = K.map (Int.castRingHom ℚ) := by
    rw [← Matrix.transpose_map]
    simpa only [g, RingHom.mapMatrix_apply, RingHom.map_mul] using congrArg g hη
  have hconj : (η.map (Int.castRingHom ℚ))⁻¹ * (K.map (Int.castRingHom ℚ))⁻¹ *
      ((η.map (Int.castRingHom ℚ))⁻¹)ᵀ = (K.map (Int.castRingHom ℚ))⁻¹ := by
    rw [transpose_nonsing_inv, Matrix.mul_assoc, ← Matrix.mul_inv_rev, ← Matrix.mul_inv_rev, hrat]
  have hv (w : Fin r → ℤ) : (fun i ↦ (((ηᵀ)⁻¹ *ᵥ w) i : ℚ)) =
      ((η.map (Int.castRingHom ℚ))⁻¹)ᵀ *ᵥ fun i ↦ (w i : ℚ) := by
    have h1 : (fun i ↦ (((ηᵀ)⁻¹ *ᵥ w) i : ℚ)) =
        (ηᵀ)⁻¹.map (Int.castRingHom ℚ) *ᵥ fun i ↦ (w i : ℚ) := by
      ext i; simp [mulVec, dotProduct]
    rw [h1, hinv, transpose_nonsing_inv, ← Matrix.transpose_map]
  rw [rawBilin, rawBilin, hv u, hv v, mulVec_transpose, dotProduct_mulVec, vecMul_vecMul,
    dotProduct_mulVec, vecMul_vecMul, hconj, ← dotProduct_mulVec]

/-- The contragredient action of an orthogonal lattice automorphism preserves `defectBraiding`. -/
theorem defectBraiding_defectContragredientEquiv {K : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : K.IsSymm) (hDet : K.det ≠ 0) {η : Matrix (Fin r) (Fin r) ℤ}
    (hη : ηᵀ * K * η = K) (hUnit : IsUnit η.det) (x y : MatrixDefectGroup K) :
    defectBraiding hSymm hDet
        (defectContragredientEquiv K hη hUnit x) (defectContragredientEquiv K hη hUnit y) =
      defectBraiding hSymm hDet x y := by
  induction x using Submodule.Quotient.induction_on with
  | _ u => induction y using Submodule.Quotient.induction_on with
    | _ v => exact congrArg _ (rawBilin_contragredient K hη hUnit u v)

/-- The contragredient action of an orthogonal lattice automorphism preserves `defectSpin`. -/
theorem defectSpin_defectContragredientEquiv {K : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : K.IsSymm) (hEven : ∀ i, Even (K i i)) (hDet : K.det ≠ 0)
    {η : Matrix (Fin r) (Fin r) ℤ} (hη : ηᵀ * K * η = K) (hUnit : IsUnit η.det)
    (x : MatrixDefectGroup K) :
    defectSpin hSymm hEven hDet (defectContragredientEquiv K hη hUnit x) =
      defectSpin hSymm hEven hDet x := by
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    exact congrArg (fun q : ℚ ↦ (((1 / 2 : ℚ) * q : ℚ) : AddCircle (1 : ℚ)))
      (rawBilin_contragredient K hη hUnit v v)

end MatrixDefect

/-! ## 2. The $\mathfrak{so}(8)$ Cartan matrix and canonical `checkerboardLattice 4` defect group -/

/-- The $4 \times 4$ Cartan matrix $K_{\mathfrak{so}(8)}$ of type $D_4$ (eq. (4.6)). -/
def so8CartanMatrix : Matrix (Fin 4) (Fin 4) ℤ := (TauCeti.DynkinType.D 4).cartanMatrix
/-- `so8CartanMatrix` coincides with Mathlib's `CartanMatrix.D 4`. -/
theorem so8CartanMatrix_eq_cartanMatrix_D : so8CartanMatrix = CartanMatrix.D 4 :=
  TauCeti.DynkinType.cartanMatrix_D 4
/-- `so8CartanMatrix` is symmetric. -/
theorem so8CartanMatrix_isSymm : so8CartanMatrix.IsSymm :=
  so8CartanMatrix_eq_cartanMatrix_D ▸ CartanMatrix.D_isSymm 4
/-- Every diagonal entry of `so8CartanMatrix` is even (equal to `2`). -/
theorem so8CartanMatrix_diag_even : ∀ i : Fin 4, Even (so8CartanMatrix i i) := fun i ↦ by
  rw [so8CartanMatrix_eq_cartanMatrix_D, CartanMatrix.D_diag]; exact even_two
/-- The determinant of `so8CartanMatrix` is `4`. -/
theorem so8CartanMatrix_det : so8CartanMatrix.det = 4 :=
  so8CartanMatrix_eq_cartanMatrix_D ▸ CartanMatrix.D_det (by norm_num)

/-- Canonical defect group $\mathbb{D} = \Lambda^\vee / \Lambda \cong \mathbb{Z}_2 \oplus
\mathbb{Z}_2$ of the 6d $\mathcal{N}=(2,0)$ $\mathfrak{so}(8)$ theory (eq. (2.5), (4.7)). -/
abbrev So8DefectGroup : Type := (checkerboardLattice 4).DiscriminantGroup
/-- Canonical finite quadratic module on `So8DefectGroup`. -/
noncomputable abbrev so8DefectQuadModule : FiniteQuadraticModule :=
  (checkerboardLattice 4).discriminantQuadraticModule (isEven_checkerboardLattice 4)
/-- The $\mathbb{Q}/\mathbb{Z}$-valued quadratic spin $s(x)$ on `So8DefectGroup` (eq. (4.8)). -/
noncomputable def so8Spin (x : So8DefectGroup) : AddCircle (1 : ℚ) :=
  so8DefectQuadModule.quadratic x
/-- The $\mathbb{Q}/\mathbb{Z}$-valued braiding pairing $b(x, y)$ on `So8DefectGroup`
(eq. (4.9)). -/
noncomputable def so8Braiding (x y : So8DefectGroup) : AddCircle (1 : ℚ) :=
  so8DefectQuadModule.toFiniteBilinearModule.pairing x y
/-- Canonical additive equivalence $\mathbb{Z}_2 \times \mathbb{Z}_2 \simeq^+ \mathbb{D}$
(eq. (2.5)). -/
noncomputable def so8DefectEquiv : ZMod 2 × ZMod 2 ≃+ So8DefectGroup :=
  zmodTwoProdAddEquivCheckerboardDiscriminantGroup 4 ⟨2, rfl⟩
/-- The identity defect class $1 \in \mathbb{D}$. -/
noncomputable def idClass : So8DefectGroup := 0
/-- The spinor defect class $S \in \mathbb{D}$. -/
noncomputable def spinorClass : So8DefectGroup := checkerboardSpinorClass 4
/-- Defining equation of `spinorClass`. -/
theorem spinorClass_def : spinorClass = checkerboardSpinorClass 4 := rfl
/-- The cospinor defect class $C \in \mathbb{D}$. -/
noncomputable def cospinorClass : So8DefectGroup := checkerboardCospinorClass 4
/-- Defining equation of `cospinorClass`. -/
theorem cospinorClass_def : cospinorClass = checkerboardCospinorClass 4 := rfl
/-- The vector defect class $V \in \mathbb{D}$. -/
noncomputable def vectorClass : So8DefectGroup := checkerboardVectorClass 4
/-- Defining equation of `vectorClass`. -/
theorem vectorClass_def : vectorClass = checkerboardVectorClass 4 := rfl

/-- Exhaustion of `So8DefectGroup` by `{0, spinorClass, cospinorClass, vectorClass}`. -/
theorem so8DefectGroup_cases (x : So8DefectGroup) :
    x = 0 ∨ x = spinorClass ∨ x = cospinorClass ∨ x = vectorClass := by
  rcases checkerboardDiscriminantGroup_eq_zero_or_vectorClass_or_spinorClass_or_cospinorClass x
    with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- Every element of `So8DefectGroup` has order dividing `2`: `x + x = 0` (eq. (4.14)). -/
theorem so8DefectGroup_add_self (x : So8DefectGroup) : x + x = 0 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := so8DefectEquiv.surjective x
  rw [← map_add, show (a, b) + (a, b) = 0 by fin_cases a <;> fin_cases b <;> rfl, map_zero]

/-- Negation is the identity on `So8DefectGroup`. -/
theorem so8DefectGroup_neg (x : So8DefectGroup) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (so8DefectGroup_add_self x)
/-- Fusion $V + S = C$ in `So8DefectGroup` (eq. (4.7), (4.15)). -/
theorem vectorClass_add_spinorClass : vectorClass + spinorClass = cospinorClass :=
  checkerboardVectorClass_add_checkerboardSpinorClass 4
/-- Fusion $S + C = V$ in `So8DefectGroup`. -/
theorem spinorClass_add_cospinorClass : spinorClass + cospinorClass = vectorClass := by
  rw [← vectorClass_add_spinorClass, add_comm vectorClass spinorClass, ← add_assoc,
    so8DefectGroup_add_self, zero_add]
/-- Fusion $V + C = S$ in `So8DefectGroup`. -/
theorem vectorClass_add_cospinorClass : vectorClass + cospinorClass = spinorClass := by
  rw [← vectorClass_add_spinorClass, ← add_assoc, so8DefectGroup_add_self, zero_add]
/-- Spin of the trivial class is `0` (eq. (4.8)). -/
@[simp] theorem so8Spin_zero : so8Spin 0 = 0 := so8DefectQuadModule.quadratic.map_zero
/-- Spin of the vector class is `1 / 2` (eq. (4.8)). -/
@[simp] theorem so8Spin_vectorClass :
    so8Spin vectorClass = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
  discriminantQuadraticMap_checkerboardVectorClass 4
/-- Spin of the spinor class is `1 / 2` (eq. (4.8)). -/
@[simp] theorem so8Spin_spinorClass :
    so8Spin spinorClass = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  change (checkerboardLattice 4).discriminantQuadraticMap (isEven_checkerboardLattice 4)
    (checkerboardSpinorClass 4) = _
  rw [discriminantQuadraticMap_checkerboardSpinorClass]; norm_num
/-- Spin of the cospinor class is `1 / 2` (eq. (4.8)). -/
@[simp] theorem so8Spin_cospinorClass :
    so8Spin cospinorClass = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  change (checkerboardLattice 4).discriminantQuadraticMap (isEven_checkerboardLattice 4)
    (checkerboardCospinorClass 4) = _
  rw [discriminantQuadraticMap_checkerboardCospinorClass 4]; norm_num

private lemma half_ne_zero_addCircle : ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ≠ 0 := by
  rw [Ne, AddCircle.coe_eq_zero_iff]; rintro ⟨k, hk⟩; rw [zsmul_one] at hk
  have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (show ((2 * k : ℤ) : ℚ) = 1 by push_cast; linarith)
  omega

private lemma so8Spin_eq_half_of_ne_zero {x : So8DefectGroup} (hx : x ≠ 0) :
    so8Spin x = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  rcases so8DefectGroup_cases x with rfl | rfl | rfl | rfl
  · exact absurd rfl hx
  · exact so8Spin_spinorClass
  · exact so8Spin_cospinorClass
  · exact so8Spin_vectorClass

/-- Braiding of any class in `So8DefectGroup` with itself is `0` (eq. (4.9)). -/
@[simp] theorem so8Braiding_self (x : So8DefectGroup) : so8Braiding x x = 0 := by
  let x' : so8DefectQuadModule := x
  refine (so8DefectQuadModule.polar_eq_pairing' x' x').symm.trans ?_
  rw [QuadraticMap.polar_self, two_nsmul]
  change so8Spin x + so8Spin x = 0
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [so8Spin_eq_half_of_ne_zero hx, ← AddCircle.coe_add, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by norm_num⟩

/-- Braiding of any two distinct nontrivial classes in `So8DefectGroup` is `1 / 2` (eq. (4.9)). -/
theorem so8Braiding_of_ne {x y : So8DefectGroup} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x ≠ y) :
    so8Braiding x y = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  let x' : so8DefectQuadModule := x; let y' : so8DefectQuadModule := y
  refine (so8DefectQuadModule.polar_eq_pairing' x' y').symm.trans ?_
  change so8Spin (x + y) - so8Spin x - so8Spin y = ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
  have hsum : x + y ≠ 0 := fun h ↦ hxy <| by
    calc x = x + (x + y) := by rw [h, add_zero]
      _ = (x + x) + y := (add_assoc x x y).symm
      _ = y := by rw [so8DefectGroup_add_self, zero_add]
  rw [so8Spin_eq_half_of_ne_zero hsum, so8Spin_eq_half_of_ne_zero hx,
    so8Spin_eq_half_of_ne_zero hy, ← AddCircle.coe_sub, ← AddCircle.coe_sub, ← sub_eq_zero,
    ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨-1, by norm_num⟩

/-! ## 3. Three Lagrangian subgroups and six polarization pairs -/

/-- The three nontrivial defect labels $\{S, C, V\}$ of the $\mathfrak{so}(8)$ theory. -/
inductive TrialityLabel : Type
  /-- Spinor label $S$. -/ | S
  /-- Cospinor label $C$. -/ | C
  /-- Vector label $V$. -/ | V
  deriving DecidableEq

/-- Finiteness instance on `TrialityLabel`. -/
instance : Fintype TrialityLabel := ⟨{.S, .C, .V}, fun x ↦ by cases x <;> simp⟩

/-- Embedding of `TrialityLabel` into the three nontrivial classes of `So8DefectGroup`. -/
noncomputable def defectClass : TrialityLabel → So8DefectGroup
  | .S => spinorClass | .C => cospinorClass | .V => vectorClass

/-- `defectClass` on spinor label `.S`. -/
theorem defectClass_S : defectClass .S = spinorClass := rfl
/-- `defectClass` on cospinor label `.C`. -/
theorem defectClass_C : defectClass .C = cospinorClass := rfl
/-- `defectClass` on vector label `.V`. -/
theorem defectClass_V : defectClass .V = vectorClass := rfl

/-- `defectClass` is injective. -/
theorem defectClass_injective : Function.Injective defectClass := by
  intro I J h; cases I <;> cases J <;> solve
    | rfl
    | exact absurd h (checkerboardSpinorClass_ne_checkerboardCospinorClass 4)
    | exact absurd h (checkerboardSpinorClass_ne_checkerboardVectorClass 4)
    | exact absurd h.symm (checkerboardSpinorClass_ne_checkerboardCospinorClass 4)
    | exact absurd h (checkerboardCospinorClass_ne_checkerboardVectorClass 4)
    | exact absurd h.symm (checkerboardSpinorClass_ne_checkerboardVectorClass 4)
    | exact absurd h.symm (checkerboardCospinorClass_ne_checkerboardVectorClass 4)

/-- Every `defectClass I` is nontrivial. -/
theorem defectClass_ne_zero (I : TrialityLabel) : defectClass I ≠ 0 := by
  cases I
  · exact checkerboardSpinorClass_ne_zero 4
  · exact checkerboardCospinorClass_ne_zero 4
  · exact checkerboardVectorClass_ne_zero 4

/-- Spin of every `defectClass I` is `1 / 2`. -/
@[simp] theorem so8Spin_defectClass (I : TrialityLabel) :
    so8Spin (defectClass I) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  cases I <;> simp [defectClass]

/-- Every element of `So8DefectGroup` is either `0` or `defectClass I` for some `I`. -/
theorem so8DefectGroup_eq_zero_or_defectClass (x : So8DefectGroup) :
    x = 0 ∨ ∃ I : TrialityLabel, x = defectClass I := by
  rcases so8DefectGroup_cases x with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨.S, rfl⟩
  · exact Or.inr ⟨.C, rfl⟩
  · exact Or.inr ⟨.V, rfl⟩

private lemma defectClass_add_of_ne {I J K : TrialityLabel}
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    defectClass I + defectClass J = defectClass K := by
  cases I <;> cases J <;> cases K <;> solve
    | exact absurd rfl hIJ | exact absurd rfl hIK | exact absurd rfl hJK
    | exact vectorClass_add_spinorClass | exact spinorClass_add_cospinorClass
    | exact vectorClass_add_cospinorClass
    | (rw [add_comm]; exact vectorClass_add_spinorClass)
    | (rw [add_comm]; exact spinorClass_add_cospinorClass)
    | (rw [add_comm]; exact vectorClass_add_cospinorClass)

/-- The three $\mathbb{Z}_2$ Lagrangian subgroups $L_I = \langle I \rangle \subset \mathbb{D}$
for $I \in \{S, C, V\}$ (eq. (2.6)). -/
noncomputable def lagrangianSubgroup (I : TrialityLabel) : AddSubgroup So8DefectGroup :=
  AddSubgroup.zmultiples (defectClass I)

/-- Defining equation of `lagrangianSubgroup`. -/
theorem lagrangianSubgroup_def (I : TrialityLabel) :
    lagrangianSubgroup I = AddSubgroup.zmultiples (defectClass I) := rfl

/-- Membership in `lagrangianSubgroup I`: $\{0, \mathrm{defectClass}\ I\}$. -/
theorem mem_lagrangianSubgroup_iff (I : TrialityLabel) (x : So8DefectGroup) :
    x ∈ lagrangianSubgroup I ↔ x = 0 ∨ x = defectClass I := by
  rw [lagrangianSubgroup, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
  · rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h0 : (m + m) • defectClass I = 0 := by
        rw [← mul_two, mul_zsmul, two_zsmul, so8DefectGroup_add_self, smul_zero]
      exact Or.inl (hk.symm.trans h0)
    · have h1 : (2 * m + 1) • defectClass I = defectClass I := by
        rw [add_zsmul, mul_comm 2 m, mul_zsmul, two_zsmul, so8DefectGroup_add_self, smul_zero,
          zero_add, one_zsmul]
      exact Or.inr (hk.symm.trans h1)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_zsmul _⟩
    · exact ⟨1, one_zsmul _⟩

/-- Each Lagrangian subgroup `lagrangianSubgroup I` has order `2`. -/
theorem natCard_lagrangianSubgroup (I : TrialityLabel) :
    Nat.card (lagrangianSubgroup I) = 2 := by
  rw [lagrangianSubgroup, Nat.card_zmultiples]
  exact addOrderOf_eq_prime (by rw [two_nsmul]; exact so8DefectGroup_add_self _)
    (defectClass_ne_zero I)

/-- `lagrangianSubgroup` is injective on `TrialityLabel`. -/
theorem lagrangianSubgroup_injective : Function.Injective lagrangianSubgroup := by
  intro I J h
  have hmem : defectClass I ∈ lagrangianSubgroup J :=
    h ▸ AddSubgroup.mem_zmultiples (defectClass I)
  rcases (mem_lagrangianSubgroup_iff J _).mp hmem with h0 | hIJ
  · exact absurd h0 (defectClass_ne_zero I)
  · exact defectClass_injective hIJ

/-- Each `lagrangianSubgroup I` is Lagrangian for the bilinear Dirac pairing (eq. (2.6)). -/
theorem isLagrangian_bilinear_lagrangianSubgroup (I : TrialityLabel) :
    so8DefectQuadModule.toFiniteBilinearModule.IsLagrangian (lagrangianSubgroup I) := by
  have hIsoElem : so8DefectQuadModule.toFiniteBilinearModule.IsIsotropicElem (defectClass I) :=
    (FiniteBilinearModule.isIsotropicElem_def _ _).2 (so8Braiding_self _)
  have hIso : so8DefectQuadModule.toFiniteBilinearModule.IsIsotropic (lagrangianSubgroup I) := by
    rw [lagrangianSubgroup]
    exact (FiniteBilinearModule.isIsotropic_zmultiples_iff _ _).2 hIsoElem
  refine FiniteBilinearModule.IsIsotropic.isLagrangian_of_card_sq_eq _ hIso
    (isNondegenerate_discriminantQuadraticModule _ _) ?_
  change Nat.card (lagrangianSubgroup I) ^ 2 = Nat.card (checkerboardLattice 4).DiscriminantGroup
  rw [natCard_lagrangianSubgroup, natCard_discriminantGroup_checkerboardLattice]
  decide

/-- None of `lagrangianSubgroup I` is quadratically Lagrangian (spin-$1/2$ obstruction). -/
theorem not_isLagrangian_quadratic_lagrangianSubgroup (I : TrialityLabel) :
    ¬ so8DefectQuadModule.IsLagrangian (lagrangianSubgroup I) := by
  intro hL
  have hiso : so8DefectQuadModule.IsIsotropic (lagrangianSubgroup I) :=
    FiniteQuadraticModule.IsLagrangian.isIsotropic so8DefectQuadModule hL
  have hisoElem : so8DefectQuadModule.IsIsotropicElem (defectClass I) := by
    rw [lagrangianSubgroup] at hiso
    exact (FiniteQuadraticModule.isIsotropic_zmultiples_iff so8DefectQuadModule _).1 hiso
  have h0 : so8DefectQuadModule.quadratic (defectClass I) = 0 :=
    (FiniteQuadraticModule.isIsotropicElem_def so8DefectQuadModule _).1 hisoElem
  change so8Spin (defectClass I) = 0 at h0
  rw [so8Spin_defectClass] at h0
  exact half_ne_zero_addCircle h0

/-- Every order-2 subgroup of `So8DefectGroup` is uniquely `lagrangianSubgroup I`. -/
theorem eq_lagrangianSubgroup_of_natCard_eq_two {H : AddSubgroup So8DefectGroup}
    (hH : Nat.card H = 2) : ∃! I : TrialityLabel, H = lagrangianSubgroup I := by
  have hnontriv : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨x, hxH⟩, hxne⟩ := exists_ne (0 : H)
  rcases so8DefectGroup_eq_zero_or_defectClass x with rfl | ⟨I, rfl⟩
  · exact absurd rfl (fun h ↦ hxne (Subtype.ext h))
  have hle : lagrangianSubgroup I ≤ H := AddSubgroup.zmultiples_le.mpr hxH
  have hcard : Nat.card H ≤ Nat.card (lagrangianSubgroup I) := by
    rw [hH, natCard_lagrangianSubgroup]
  have heq : H = lagrangianSubgroup I := (AddSubgroup.eq_of_le_of_card_ge hle hcard).symm
  exact ⟨I, heq, fun J hJ ↦ lagrangianSubgroup_injective (hJ.symm.trans heq)⟩

/-- A polarization pair $(L_J, \overline{L}_I)$ with distinct electric label $J$ and magnetic
label $I$ in $\{S, C, V\}$ (eq. (2.7)). -/
@[ext]
structure PolarizationPair : Type where
  /-- Electric Lagrangian subgroup label $J$. -/ electric : TrialityLabel
  /-- Magnetic (global 2-form symmetry) Lagrangian subgroup label $I$. -/ magnetic : TrialityLabel
  /-- Distinctness condition $J \neq I$. -/ ne : electric ≠ magnetic
  deriving DecidableEq

/-- Explicit equivalence between `PolarizationPair` and `Fin 6`. -/
def polarizationPairEquivFinSix : PolarizationPair ≃ Fin 6 where
  toFun p := match p.electric, p.magnetic with
    | .S, .C => 0 | .C, .S => 1 | .V, .S => 2 | .S, .V => 3 | .C, .V => 4 | _, _ => 5
  invFun i := match i with
    | 0 => ⟨.S, .C, by decide⟩ | 1 => ⟨.C, .S, by decide⟩ | 2 => ⟨.V, .S, by decide⟩
    | 3 => ⟨.S, .V, by decide⟩ | 4 => ⟨.C, .V, by decide⟩ | 5 => ⟨.V, .C, by decide⟩
  left_inv p := by obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;> solve
    | exact absurd rfl hne | rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finiteness instance on `PolarizationPair`. -/
instance : Fintype PolarizationPair :=
  Fintype.ofEquiv (Fin 6) polarizationPairEquivFinSix.symm

/-- There are exactly `6` polarization pairs (eq. (2.7)). -/
theorem card_polarizationPair : Fintype.card PolarizationPair = 6 := by
  rw [Fintype.card_congr polarizationPairEquivFinSix, Fintype.card_fin]

/-- Direct sum span $L_J \sqcup \overline{L}_I = \mathbb{D}$ for every polarization pair
(eq. (2.6)). -/
theorem lagrangianSubgroup_sup_eq_top (p : PolarizationPair) :
    lagrangianSubgroup p.electric ⊔ lagrangianSubgroup p.magnetic = ⊤ := by
  rw [eq_top_iff]; intro x _
  rcases so8DefectGroup_eq_zero_or_defectClass x with rfl | ⟨I, rfl⟩
  · exact zero_mem _
  · rcases eq_or_ne I p.electric with rfl | h1
    · exact AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples _)
    · rcases eq_or_ne I p.magnetic with rfl | h2
      · exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
      · rw [← defectClass_add_of_ne p.ne h1.symm h2.symm]
        exact AddSubgroup.add_mem_sup (AddSubgroup.mem_zmultiples _) (AddSubgroup.mem_zmultiples _)

/-- Trivial intersection $L_J \sqcap \overline{L}_I = \bot$ for every polarization pair
(eq. (2.6)). -/
theorem lagrangianSubgroup_inf_eq_bot (p : PolarizationPair) :
    lagrangianSubgroup p.electric ⊓ lagrangianSubgroup p.magnetic = ⊥ := by
  rw [eq_bot_iff]; rintro x ⟨hx1, hx2⟩
  rcases (mem_lagrangianSubgroup_iff p.electric x).mp hx1 with rfl | rfl
  · rfl
  · rcases (mem_lagrangianSubgroup_iff p.magnetic _).mp hx2 with h0 | heq
    · exact absurd h0 (defectClass_ne_zero _)
    · exact absurd (defectClass_injective heq) p.ne

/-- The absolute theory $Ss(8)_+ = (L_S, \overline{L}_C)$ (eq. (2.7)). -/
def ss8Plus : PolarizationPair := ⟨.S, .C, by decide⟩
/-- The absolute theory $Sc(8)_+ = (L_C, \overline{L}_S)$ (eq. (2.7)). -/
def sc8Plus : PolarizationPair := ⟨.C, .S, by decide⟩
/-- The absolute theory $SO(8)_+ = (L_V, \overline{L}_S)$ (eq. (2.7)). -/
def so8Plus : PolarizationPair := ⟨.V, .S, by decide⟩
/-- The absolute theory $Ss(8)_- = (L_S, \overline{L}_V)$ (eq. (2.7)). -/
def ss8Minus : PolarizationPair := ⟨.S, .V, by decide⟩
/-- The absolute theory $Sc(8)_- = (L_C, \overline{L}_V)$ (eq. (2.7)). -/
def sc8Minus : PolarizationPair := ⟨.C, .V, by decide⟩
/-- The absolute theory $SO(8)_- = (L_V, \overline{L}_C)$ (eq. (2.7)). -/
def so8Minus : PolarizationPair := ⟨.V, .C, by decide⟩

/-- Exhaustion of `PolarizationPair` by the six absolute theories of eq. (2.7). -/
theorem polarizationPair_cases (p : PolarizationPair) :
    p = ss8Plus ∨ p = sc8Plus ∨ p = so8Plus ∨ p = ss8Minus ∨ p = sc8Minus ∨ p = so8Minus := by
  obtain ⟨J, I, hne⟩ := p
  cases J <;> cases I <;> solve
    | exact absurd rfl hne | simp [ss8Plus, sc8Plus, so8Plus, ss8Minus, sc8Minus, so8Minus]

end Papers.arxiv_2411_09674
