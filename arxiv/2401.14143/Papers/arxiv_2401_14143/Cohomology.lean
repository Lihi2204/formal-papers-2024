module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biswadeep Karmakar, Deepanshi Saraf,
   Mahender Singh, "Generalized (co)homology of symmetric quandles over homogeneous Beck
   modules", arXiv:2401.14143 (arXiv:2401.14143v1), https://arxiv.org/abs/2401.14143, DOI:
   https://doi.org/10.1016/j.jpaa.2025.107956. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14143.DegenerateSubcomplex
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Generalized Homology and Cohomology of Symmetric Racks and Symmetric Quandles

Generalized homology and cohomology chain/cochain complexes and (co)homology groups of symmetric
racks and symmetric quandles over modules for their symmetric rack and symmetric quandle algebras on
`TauCeti.BalancedTensorProduct`, following Section 6 of
Karmakar--Saraf--Singh (`arXiv:2401.14143v1`). Explicit low-degree cocycles, trivial-coefficient
specializations, and non-vacuity benchmarks are in `LowDegreeCohomology.lean`.

## Main declarations

* `BalancedTensor.lTensor`, `BalancedTensor.quotientEquiv`, `BalancedTensor.freeEquiv`.
* `SymRackQuotChain.dSucc`, `SymRackQuotChain.d_succ_basepoint_indep`,
  `SymQuandleQuotChain.dSucc`, `SymQuandleQuotChain.d_succ_basepoint_indep`.
* `SymRackHomologyChain` (`quotientEquiv`, `freeEquiv`, `d`, `d_comp_d`, `dSucc`),
  `SymRackHomology`, `SymQuandleHomologyChain` (`quotientEquiv`, `freeEquiv`, `d`, `d_comp_d`,
  `dSucc`), `SymQuandleHomology`.
* `SymRackCochain` (`d`, `d_comp_d`, `dSucc`), `SymRackCohomology` (`equivSucc`),
  `SymRackCohomologySucc`, `SymRackCohomology₂`, `SymQuandleCochain` (`d`, `d_comp_d`, `dSucc`),
  `SymQuandleCohomology` (`equivSucc`), `SymQuandleCohomologySucc`, `SymQuandleCohomology₂`.

## Source correspondence

* `2024Jan25gencohomsymmetricracks.tex` (`arXiv:2401.14143v1`):
  - Section 6, `\label{section generalized cohomology}` (`lines 998–1003`):
    `SymRackHomologyChain`, `SymRackHomology`, `SymRackCochain`, `SymRackCohomology`,
    `SymRackCohomologySucc`, `SymRackCohomology₂`, `SymRackCohomology.equivSucc`.
  - Section 6, `\label{section generalized cohomology}` (`lines 1060–1064`):
    `SymQuandleHomologyChain`, `SymQuandleHomology`, `SymQuandleCochain`, `SymQuandleCohomology`,
    `SymQuandleCohomologySucc`, `SymQuandleCohomology₂`, `SymQuandleCohomology.equivSucc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_14143

open Quandle
open scoped Quandles

universe u v w u₁ u₂

/-! ### Helper Equivalences on `TauCeti.BalancedTensorProduct` -/

namespace BalancedTensor

section Helpers
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {N : Type w} [AddCommGroup N] [Module R N]

private theorem linearMap_ext {P : Type*} [AddCommGroup P] {mP : Module ℤ P}
    {mB : Module ℤ (TauCeti.BalancedTensorProduct ℤ R M N)}
    {f g : @LinearMap ℤ ℤ _ _ (RingHom.id ℤ) _ P _ _ mB mP}
    (h : ∀ m n, f (TauCeti.BalancedTensorProduct.tmul ℤ R m n) =
      g (TauCeti.BalancedTensorProduct.tmul ℤ R m n)) : f = g := by
  refine LinearMap.ext fun x ↦
    TauCeti.BalancedTensorProduct.induction_on ℤ R x h fun a b ha hb ↦ ?_
  rw [map_add, map_add, ha, hb]

private def liftAdd {P : Type*} [AddCommGroup P] (f : M →+ N →+ P)
    (hf : ∀ (r : R) (m : M) (n : N), f (MulOpposite.op r • m) n = f m (r • n)) :
    TauCeti.BalancedTensorProduct ℤ R M N →+ P :=
  let fLin : M →+ (N →ₗ[ℤ] P) :=
    { toFun := fun m ↦ (f m).toIntLinearMap
      map_zero' := LinearMap.ext fun n ↦ by simp
      map_add' := fun m₁ m₂ ↦ LinearMap.ext fun n ↦ by simp }
  (TauCeti.BalancedTensorProduct.lift (P := P) fLin.toIntLinearMap
    (fun r m n ↦ hf r m n)).toAddMonoidHom

@[simp] private theorem liftAdd_tmul {P : Type*} [AddCommGroup P] (f : M →+ N →+ P)
    (hf : ∀ (r : R) (m : M) (n : N), f (MulOpposite.op r • m) n = f m (r • n)) (m : M) (n : N) :
    liftAdd (R := R) f hf (TauCeti.BalancedTensorProduct.tmul ℤ R m n) = f m n :=
  TauCeti.BalancedTensorProduct.lift_tmul _ _ m n
end Helpers

section Functoriality
variable {R : Type u} [Ring R] (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {N₁ : Type u₁} [AddCommGroup N₁] [Module R N₁]
  {N₂ : Type u₂} [AddCommGroup N₂] [Module R N₂]
  {N₃ : Type*} [AddCommGroup N₃] [Module R N₃]

/-- Left tensoring `M ⊗_R -` on `R`-linear maps `g : N₁ →ₗ[R] N₂`, realized via
`TauCeti.BalancedTensorProduct.map` over `ℤ`. -/
def lTensor (g : N₁ →ₗ[R] N₂) :
    TauCeti.BalancedTensorProduct ℤ R M N₁ →ₗ[ℤ] TauCeti.BalancedTensorProduct ℤ R M N₂ :=
  TauCeti.BalancedTensorProduct.map (LinearMap.id : M →ₗ[ℤ] M) (g.restrictScalars ℤ)
    (fun _ _ ↦ rfl) (fun r n ↦ g.map_smul r n)
theorem lTensor_def (g : N₁ →ₗ[R] N₂) :
    lTensor M g = TauCeti.BalancedTensorProduct.map (LinearMap.id : M →ₗ[ℤ] M)
      (g.restrictScalars ℤ) (fun _ _ ↦ rfl) (fun r n ↦ g.map_smul r n) := (rfl)
@[simp] theorem lTensor_tmul (g : N₁ →ₗ[R] N₂) (m : M) (n : N₁) :
    lTensor M g (TauCeti.BalancedTensorProduct.tmul ℤ R m n) =
      TauCeti.BalancedTensorProduct.tmul ℤ R m (g n) :=
  TauCeti.BalancedTensorProduct.map_tmul (LinearMap.id : M →ₗ[ℤ] M) (g.restrictScalars ℤ) _ _ m n
@[simp] theorem lTensor_id : lTensor M (LinearMap.id : N₁ →ₗ[R] N₁) = LinearMap.id :=
  linearMap_ext fun m n ↦ by simp
@[simp] theorem lTensor_zero : lTensor M (0 : N₁ →ₗ[R] N₂) = 0 :=
  linearMap_ext fun m n ↦ by simp
/-- Functoriality of `BalancedTensor.lTensor` under composition of `R`-linear maps. -/
theorem lTensor_comp (g : N₂ →ₗ[R] N₃) (f : N₁ →ₗ[R] N₂) :
    lTensor M (g.comp f) = (lTensor M g).comp (lTensor M f) :=
  linearMap_ext fun m n ↦ by simp
end Functoriality

section RightExactness
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
  {N : Type w} [AddCommGroup N] [Module R N]

variable (M) in
/-- Image in `M ⊗_R N` of `M ⊗_R D` for an `R`-submodule `D ≤ N`. -/
abbrev rangeSubtype (D : Submodule R N) : Submodule ℤ (TauCeti.BalancedTensorProduct ℤ R M N) :=
  LinearMap.range (lTensor M (N₁ := D) D.subtype)

/-- Right-exactness of `M ⊗_R -` on quotients: for any `R`-submodule `D ≤ N`,
`(M ⊗_R N) / im(M ⊗_R D → M ⊗_R N) ≃ₗ[ℤ] M ⊗_R (N ⧸ D)`. -/
def quotientEquiv (D : Submodule R N) :
    (TauCeti.BalancedTensorProduct ℤ R M N ⧸ rangeSubtype M D) ≃ₗ[ℤ]
      TauCeti.BalancedTensorProduct ℤ R M (N ⧸ D) :=
  let fwd : (TauCeti.BalancedTensorProduct ℤ R M N ⧸ rangeSubtype M D) →ₗ[ℤ]
      TauCeti.BalancedTensorProduct ℤ R M (N ⧸ D) :=
    Submodule.liftQ (rangeSubtype M D) (lTensor M (N₂ := N ⧸ D) D.mkQ) <| by
      rintro _ ⟨x, rfl⟩; rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← lTensor_comp]
      have h0 : D.mkQ.comp D.subtype = 0 := LinearMap.ext fun d ↦
        (Submodule.Quotient.mk_eq_zero D).mpr d.2
      rw [h0, lTensor_zero, LinearMap.zero_apply]
  let rawMap (m : M) : N →+ (TauCeti.BalancedTensorProduct ℤ R M N ⧸ rangeSubtype M D) :=
    { toFun := fun n ↦ (rangeSubtype M D).mkQ (TauCeti.BalancedTensorProduct.tmul ℤ R m n)
      map_zero' := by rw [TauCeti.BalancedTensorProduct.tmul_zero, map_zero]
      map_add' := fun n₁ n₂ ↦ by rw [TauCeti.BalancedTensorProduct.tmul_add, map_add] }
  let qm (m : M) : (N ⧸ D) →+ (TauCeti.BalancedTensorProduct ℤ R M N ⧸ rangeSubtype M D) :=
    (Submodule.liftQ (D.restrictScalars ℤ) (rawMap m).toIntLinearMap <| by
      intro d hd; rw [LinearMap.mem_ker]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨TauCeti.BalancedTensorProduct.tmul ℤ R m ⟨d, hd⟩,
          lTensor_tmul M D.subtype m ⟨d, hd⟩⟩).toAddMonoidHom
  let bwd : TauCeti.BalancedTensorProduct ℤ R M (N ⧸ D) →+
      (TauCeti.BalancedTensorProduct ℤ R M N ⧸ rangeSubtype M D) :=
    liftAdd
      { toFun := qm
        map_zero' := AddMonoidHom.ext fun q ↦ Submodule.Quotient.induction_on D q fun n ↦ by
          change rawMap 0 n = 0; simp [rawMap]
        map_add' := fun m₁ m₂ ↦ AddMonoidHom.ext fun q ↦
          Submodule.Quotient.induction_on D q fun n ↦ by
            change rawMap (m₁ + m₂) n = rawMap m₁ n + rawMap m₂ n
            simp [rawMap, TauCeti.BalancedTensorProduct.add_tmul] }
      (fun r m q ↦ Submodule.Quotient.induction_on D q fun n ↦ by
        change rawMap (MulOpposite.op r • m) n = rawMap m (r • n)
        simp [rawMap, TauCeti.BalancedTensorProduct.balance])
  ({ toFun := fwd, invFun := bwd
     left_inv := fun z ↦ Submodule.Quotient.induction_on (rangeSubtype M D) z fun x ↦
       TauCeti.BalancedTensorProduct.induction_on ℤ R x
         (fun m n ↦ by
           change bwd (fwd (Submodule.Quotient.mk
             (TauCeti.BalancedTensorProduct.tmul ℤ R m n))) = _
           rw [Submodule.liftQ_apply, lTensor_tmul]; dsimp only [bwd]; rw [liftAdd_tmul]; rfl)
         (fun a b ha hb ↦ by rw [Submodule.Quotient.mk_add, map_add, map_add, ha, hb])
     right_inv := fun y ↦ TauCeti.BalancedTensorProduct.induction_on ℤ R y
       (fun m q ↦ Submodule.Quotient.induction_on D q fun n ↦ by
         change fwd (bwd (TauCeti.BalancedTensorProduct.tmul ℤ R m (Submodule.Quotient.mk n))) = _
         dsimp only [bwd]; rw [liftAdd_tmul]; exact lTensor_tmul M D.mkQ m n)
       (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
     map_add' := map_add fwd } : _ ≃+ _).toIntLinearEquiv

@[simp] theorem quotientEquiv_mk_tmul (D : Submodule R N) (m : M) (n : N) :
    quotientEquiv D (Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul ℤ R m n)) =
      TauCeti.BalancedTensorProduct.tmul ℤ R m (Submodule.Quotient.mk n) :=
  lTensor_tmul M D.mkQ m n
@[simp] theorem quotientEquiv_symm_tmul_mk (D : Submodule R N) (m : M) (n : N) :
    (quotientEquiv D).symm (TauCeti.BalancedTensorProduct.tmul ℤ R m (Submodule.Quotient.mk n)) =
      Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul ℤ R m n) :=
  (quotientEquiv D).symm_apply_eq.mpr (quotientEquiv_mk_tmul D m n).symm
end RightExactness

section FreeEquiv
variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- Canonical `ℤ`-linear equivalence `M ⊗_R (I →₀ R) ≃ₗ[ℤ] (I →₀ M)` sending
`tmul ℤ R m (single i r) ↦ single i (op r • m)`. -/
noncomputable def freeEquiv (I : Type w) :
    TauCeti.BalancedTensorProduct ℤ R M (I →₀ R) ≃ₗ[ℤ] (I →₀ M) :=
  let evalMap (m : M) : (I →₀ R) →ₗ[ℤ] (I →₀ M) :=
    Finsupp.lsum ℤ fun i : I ↦
      { toFun := fun r : R ↦ Finsupp.single i (MulOpposite.op r • m)
        map_add' := fun r₁ r₂ ↦ by rw [MulOpposite.op_add, add_smul, Finsupp.single_add]
        map_smul' := fun k r ↦ by
          simp only [RingHom.id_apply, zsmul_eq_mul, Finsupp.smul_single]
          congr 1; rw [Int.cast_comm, MulOpposite.op_mul, mul_smul, MulOpposite.op_intCast,
            Int.cast_smul_eq_zsmul] }
  let fwd : TauCeti.BalancedTensorProduct ℤ R M (I →₀ R) →+ (I →₀ M) :=
    liftAdd
      { toFun := fun m ↦ (evalMap m).toAddMonoidHom
        map_zero' := AddMonoidHom.ext fun f ↦ Finsupp.induction_linear f (by simp)
          (fun a b ha hb ↦ by
            simp only [LinearMap.toAddMonoidHom_coe, map_add, AddMonoidHom.zero_apply] at ha hb ⊢
            rw [ha, hb, add_zero])
          (fun i r ↦ by simp [evalMap])
        map_add' := fun m₁ m₂ ↦ AddMonoidHom.ext fun f ↦ Finsupp.induction_linear f (by simp)
          (fun a b ha hb ↦ by
            simp only [LinearMap.toAddMonoidHom_coe, map_add, AddMonoidHom.add_apply] at ha hb ⊢
            rw [ha, hb])
          (fun i r ↦ by simp [evalMap, smul_add, Finsupp.single_add]) }
      (fun r m n ↦ Finsupp.induction_linear n (by simp)
        (fun a b ha hb ↦ by simp only [smul_add, map_add] at ha hb ⊢; rw [ha, hb])
        fun i s ↦ by simp [evalMap, Finsupp.smul_single, smul_eq_mul, MulOpposite.op_mul, mul_smul])
  let bwd : (I →₀ M) →+ TauCeti.BalancedTensorProduct ℤ R M (I →₀ R) :=
    Finsupp.liftAddHom fun i : I ↦
      { toFun := fun m ↦ TauCeti.BalancedTensorProduct.tmul ℤ R m (Finsupp.single i (1 : R))
        map_zero' := TauCeti.BalancedTensorProduct.zero_tmul ℤ R _
        map_add' := fun m₁ m₂ ↦ TauCeti.BalancedTensorProduct.add_tmul ℤ R m₁ m₂ _ }
  ({ toFun := fwd, invFun := bwd
     left_inv := fun x ↦ TauCeti.BalancedTensorProduct.induction_on ℤ R x
       (fun m n ↦ Finsupp.induction_linear n (by simp [fwd, bwd])
         (fun a b ha hb ↦ by rw [TauCeti.BalancedTensorProduct.tmul_add, map_add, map_add, ha, hb])
         (fun i r ↦ by
           simp only [fwd, bwd, liftAdd_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
             LinearMap.toAddMonoidHom_coe, evalMap, Finsupp.lsum_single, LinearMap.coe_mk,
             AddHom.coe_mk, Finsupp.liftAddHom_apply_single]
           rw [TauCeti.BalancedTensorProduct.balance, Finsupp.smul_single, smul_eq_mul, mul_one]))
       (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
     right_inv := fun f ↦ Finsupp.induction_linear f (by simp)
       (fun a b ha hb ↦ by rw [map_add, map_add, ha, hb])
       (fun i m ↦ by simp [fwd, bwd, evalMap])
     map_add' := map_add fwd } : _ ≃+ _).toIntLinearEquiv

@[simp] theorem freeEquiv_tmul_single (I : Type w) (m : M) (i : I) (r : R) :
    freeEquiv I (TauCeti.BalancedTensorProduct.tmul ℤ R m (Finsupp.single i r)) =
      Finsupp.single i (MulOpposite.op r • m) := by simp [freeEquiv]
@[simp] theorem freeEquiv_symm_single (I : Type w) (i : I) (m : M) :
    (freeEquiv (R := R) (M := M) I).symm (Finsupp.single i m) =
      TauCeti.BalancedTensorProduct.tmul ℤ R m (Finsupp.single i (1 : R)) :=
  (freeEquiv I).symm_apply_eq.mpr <| ((freeEquiv_tmul_single I m i 1).trans (by simp)).symm
end FreeEquiv

end BalancedTensor

/-! ### Basepoint-Free Higher Differentials on Quotient Chain Complexes -/

namespace SymRack
section BasepointFree
variable {R : Type v} [Ring R] {X : Type u}

/-- Basepoint-free invariance of `D_{n+2}^{SR}` under the higher boundary map `∂_{n+2}`. -/
theorem boundarySuccSucc_degen_le [SymmetricRack X] (hR : SymRackAlgebra X →+* R) (n : ℕ) :
    Submodule.map (liftChain (boundarySuccSuccBasis hR (n := n))) (rackDegenSubmodule hR (n + 2)) ≤
      rackDegenSubmodule hR (n + 1) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨p⟩⟩
  · rintro _ ⟨c, _, rfl⟩
    have hc : c = 0 := Finsupp.ext fun x ↦ isEmptyElim (x 0)
    rw [hc, map_zero]; exact Submodule.zero_mem _
  · exact boundary_degen_le hR p (n + 2)

/-- Basepoint-free invariance of `D_{n+2}^{SQ}` under the higher boundary map `∂_{n+2}`. -/
theorem boundarySuccSucc_quandleDegen_le [SymmetricQuandle X]
    (hQ : SymQuandleAlgebra X →+* R) (n : ℕ) :
    Submodule.map
      (liftChain (boundarySuccSuccBasis
        (hQ.comp (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom) (n := n)))
      (quandleDegenSubmodule hQ (n + 2)) ≤ quandleDegenSubmodule hQ (n + 1) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨p⟩⟩
  · rintro _ ⟨c, _, rfl⟩
    have hc : c = 0 := Finsupp.ext fun x ↦ isEmptyElim (x 0)
    rw [hc, map_zero]; exact Submodule.zero_mem _
  · exact boundary_quandleDegen_le hQ p (n + 2)
end BasepointFree
end SymRack

namespace SymRackQuotChain
variable {X : Type u} [SymmetricRack X]

/-- Basepoint-free higher boundary map `∂_{n+2} : C_{n+2}^{SR}(X, ρ_X) →ₗ C_{n+1}^{SR}(X, ρ_X)`,
valid for every symmetric rack `X` without requiring a basepoint `p : X`. -/
noncomputable def dSucc (n : ℕ) :
    SymRackQuotChain X (n + 2) →ₗ[SymRackAlgebra X] SymRackQuotChain X (n + 1) :=
  Submodule.mapQ (SymRackDegen X (n + 2)) (SymRackDegen X (n + 1))
    (SymRack.liftChain (SymRack.boundarySuccSuccBasis (RingHom.id (SymRackAlgebra X))))
    (Submodule.map_le_iff_le_comap.mp
      (SymRack.boundarySuccSucc_degen_le (RingHom.id (SymRackAlgebra X)) n))
theorem dSucc_def (n : ℕ) :
    dSucc (X := X) n = Submodule.mapQ (SymRackDegen X (n + 2)) (SymRackDegen X (n + 1))
      (SymRack.liftChain (SymRack.boundarySuccSuccBasis (RingHom.id (SymRackAlgebra X))))
      (Submodule.map_le_iff_le_comap.mp
        (SymRack.boundarySuccSucc_degen_le (RingHom.id (SymRackAlgebra X)) n)) := (rfl)
@[simp] theorem dSucc_mk (n : ℕ) (c : SymRackChain X (n + 2)) :
    dSucc n (mk c) =
      mk (SymRack.liftChain (SymRack.boundarySuccSuccBasis (RingHom.id (SymRackAlgebra X))) c) :=
  (rfl)
/-- On any symmetric rack with a basepoint `p : X`, `dSucc n` equals `d p (n + 1)`. -/
theorem dSucc_eq_d (p : X) (n : ℕ) : dSucc (X := X) n = d p (n + 1) := (rfl)
/-- The higher quotient boundary map `d p (n + 1)` is independent of the basepoint `p : X`. -/
theorem d_succ_basepoint_indep (p₁ p₂ : X) (n : ℕ) : d p₁ (n + 1) = d p₂ (n + 1) := (rfl)
/-- The basepoint-free higher differentials satisfy `dSucc n ∘ dSucc (n + 1) = 0`. -/
theorem dSucc_comp_dSucc (n : ℕ) : (dSucc (X := X) n).comp (dSucc (n + 1)) = 0 := by
  refine hom_ext fun x ↦ ?_; simp only [LinearMap.comp_apply, LinearMap.zero_apply, dSucc_mk]
  have h := LinearMap.congr_fun
    (SymRack.boundarySuccSucc_comp_zero (RingHom.id (SymRackAlgebra X)) n) (Finsupp.single x 1)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h; rw [h, map_zero]
/-- Explicit formula for `dSucc 0` on `mk (single ![x₀, x₁] 1)`. -/
theorem dSucc_zero_mk (x₀ x₁ : X) :
    dSucc 0 (mk (Finsupp.single ![x₀, x₁] 1)) =
      SymRackAlgebra.phi x₀ x₁ • mk (Finsupp.single ![x₀] 1) -
      mk (Finsupp.single ![x₁ ◃ x₀] 1) +
      SymRackAlgebra.psi x₀ x₁ • mk (Finsupp.single ![x₁] 1) := by
  rw [dSucc_eq_d x₀ 0, d_mk, SymRack.boundary_two, map_add, map_sub, map_smul, map_smul]; rfl
/-- Explicit formula for `dSucc 1` on `mk (single ![x₀, x₁, x₂] 1)`. -/
theorem dSucc_one_mk (x₀ x₁ x₂ : X) :
    dSucc 1 (mk (Finsupp.single ![x₀, x₁, x₂] 1)) =
      -(SymRackAlgebra.phi (x₂ ◃ x₀) (x₂ ◃ x₁) • mk (Finsupp.single ![x₀, x₂] 1)) +
      SymRackAlgebra.phi (x₁ ◃ x₀) x₂ • mk (Finsupp.single ![x₀, x₁] 1) +
      mk (Finsupp.single ![x₁ ◃ x₀, x₂] 1) - mk (Finsupp.single ![x₂ ◃ x₀, x₂ ◃ x₁] 1) -
      SymRackAlgebra.psi (x₂ ◃ x₀) (x₂ ◃ x₁) • mk (Finsupp.single ![x₁, x₂] 1) := by
  rw [dSucc_eq_d x₀ 1, d_mk, SymRack.boundary_three, map_sub, map_sub, map_add, map_add, map_neg,
    map_smul, map_smul, map_smul]; rfl
end SymRackQuotChain

namespace SymQuandleQuotChain
variable {X : Type u} [SymmetricQuandle X]

/-- Basepoint-free higher boundary map `∂_{n+2} : C_{n+2}^{SQ}(X, ρ_X) →ₗ C_{n+1}^{SQ}(X, ρ_X)`,
valid for every symmetric quandle `X` without requiring a basepoint `p : X`. -/
noncomputable def dSucc (n : ℕ) :
    SymQuandleQuotChain X (n + 2) →ₗ[SymQuandleAlgebra X] SymQuandleQuotChain X (n + 1) :=
  Submodule.mapQ (SymQuandleDegen X (n + 2)) (SymQuandleDegen X (n + 1))
    (SymRack.liftChain (SymRack.boundarySuccSuccBasis
      (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom))
    (Submodule.map_le_iff_le_comap.mp
      (SymRack.boundarySuccSucc_quandleDegen_le (RingHom.id (SymQuandleAlgebra X)) n))
theorem dSucc_def (n : ℕ) :
    dSucc (X := X) n = Submodule.mapQ (SymQuandleDegen X (n + 2)) (SymQuandleDegen X (n + 1))
      (SymRack.liftChain (SymRack.boundarySuccSuccBasis
        (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom))
      (Submodule.map_le_iff_le_comap.mp
        (SymRack.boundarySuccSucc_quandleDegen_le (RingHom.id (SymQuandleAlgebra X)) n)) := (rfl)
@[simp] theorem dSucc_mk (n : ℕ) (c : SymQuandleChain X (n + 2)) :
    dSucc n (mk c) = mk (SymRack.liftChain (SymRack.boundarySuccSuccBasis
      (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom) c) := (rfl)
/-- On any symmetric quandle with a basepoint `p : X`, `dSucc n` equals `d p (n + 1)`. -/
theorem dSucc_eq_d (p : X) (n : ℕ) : dSucc (X := X) n = d p (n + 1) := (rfl)
/-- The higher quotient boundary map `d p (n + 1)` is independent of the basepoint `p : X`. -/
theorem d_succ_basepoint_indep (p₁ p₂ : X) (n : ℕ) : d p₁ (n + 1) = d p₂ (n + 1) := (rfl)
/-- The basepoint-free higher differentials satisfy `dSucc n ∘ dSucc (n + 1) = 0`. -/
theorem dSucc_comp_dSucc (n : ℕ) : (dSucc (X := X) n).comp (dSucc (n + 1)) = 0 := by
  refine hom_ext fun x ↦ ?_; simp only [LinearMap.comp_apply, LinearMap.zero_apply, dSucc_mk]
  have h := LinearMap.congr_fun
    (SymRack.boundarySuccSucc_comp_zero (SymRackAlgebra.toSymQuandleAlgebra (X := X)).toRingHom n)
    (Finsupp.single x 1)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h; rw [h, map_zero]
/-- Explicit formula for `dSucc 0` on `mk (single ![x₀, x₁] 1)`. -/
theorem dSucc_zero_mk (x₀ x₁ : X) :
    dSucc 0 (mk (Finsupp.single ![x₀, x₁] 1)) =
      SymQuandleAlgebra.phi x₀ x₁ • mk (Finsupp.single ![x₀] 1) -
      mk (Finsupp.single ![x₁ ◃ x₀] 1) +
      SymQuandleAlgebra.psi x₀ x₁ • mk (Finsupp.single ![x₁] 1) := by
  rw [dSucc_eq_d x₀ 0, d_mk, SymRack.boundary_two, map_add, map_sub, map_smul, map_smul]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, SymRackAlgebra.toSymQuandleAlgebra_phi,
    SymRackAlgebra.toSymQuandleAlgebra_psi]
/-- Explicit formula for `dSucc 1` on `mk (single ![x₀, x₁, x₂] 1)`. -/
theorem dSucc_one_mk (x₀ x₁ x₂ : X) :
    dSucc 1 (mk (Finsupp.single ![x₀, x₁, x₂] 1)) =
      -(SymQuandleAlgebra.phi (x₂ ◃ x₀) (x₂ ◃ x₁) • mk (Finsupp.single ![x₀, x₂] 1)) +
      SymQuandleAlgebra.phi (x₁ ◃ x₀) x₂ • mk (Finsupp.single ![x₀, x₁] 1) +
      mk (Finsupp.single ![x₁ ◃ x₀, x₂] 1) - mk (Finsupp.single ![x₂ ◃ x₀, x₂ ◃ x₁] 1) -
      SymQuandleAlgebra.psi (x₂ ◃ x₀) (x₂ ◃ x₁) • mk (Finsupp.single ![x₁, x₂] 1) := by
  rw [dSucc_eq_d x₀ 1, d_mk, SymRack.boundary_three, map_sub, map_sub, map_add, map_add, map_neg,
    map_smul, map_smul, map_smul]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, SymRackAlgebra.toSymQuandleAlgebra_phi,
    SymRackAlgebra.toSymQuandleAlgebra_psi]
end SymQuandleQuotChain

/-! ### Symmetric Rack and Symmetric Quandle Homology -/

section Homology

/-- Symmetric rack homology chain group `C_n^{SR}((X, ρ_X), M) := M ⊗_{ℤ(X, ρ_X)} C_n^{SR}(X, ρ_X)`
for a right `SymRackAlgebra X`-module `M`, constructed via `TauCeti.BalancedTensorProduct`. -/
abbrev SymRackHomologyChain (X : Type u) [SymmetricRack X]
    (M : Type v) [AddCommGroup M] [Module (SymRackAlgebra X)ᵐᵒᵖ M] (n : ℕ) : Type (max u v) :=
  TauCeti.BalancedTensorProduct ℤ (SymRackAlgebra X) M (SymRackQuotChain X n)

namespace SymRackHomologyChain
variable {X : Type u} [SymmetricRack X]
  {M : Type v} [AddCommGroup M] [Module (SymRackAlgebra X)ᵐᵒᵖ M]

variable (X M) in
/-- Canonical `ℤ`-linear equivalence identifying
`(M ⊗ C_n(X, ρ_X)) / im(M ⊗ D_n^{SR}(X, ρ_X))` with `SymRackHomologyChain X M n`. -/
noncomputable def quotientEquiv (n : ℕ) :
    (TauCeti.BalancedTensorProduct ℤ (SymRackAlgebra X) M (SymRackChain X n) ⧸
      BalancedTensor.rangeSubtype M (SymRackDegen X n)) ≃ₗ[ℤ] SymRackHomologyChain X M n :=
  BalancedTensor.quotientEquiv (SymRackDegen X n)
@[simp] theorem quotientEquiv_mk_tmul (n : ℕ) (m : M) (c : SymRackChain X n) :
    quotientEquiv X M n
      (Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m c)) =
      TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m (SymRackQuotChain.mk c) :=
  BalancedTensor.quotientEquiv_mk_tmul (SymRackDegen X n) m c
@[simp] theorem quotientEquiv_symm_tmul_mk (n : ℕ) (m : M) (c : SymRackChain X n) :
    (quotientEquiv X M n).symm
      (TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m (SymRackQuotChain.mk c)) =
      Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m c) :=
  BalancedTensor.quotientEquiv_symm_tmul_mk (SymRackDegen X n) m c

variable (X M) in
/-- Canonical `ℤ`-linear equivalence identifying `M ⊗_{ℤ(X, ρ_X)} C_n(X, ρ_X)` with
`(Fin n → X) →₀ M`. -/
noncomputable def freeEquiv (n : ℕ) :
    TauCeti.BalancedTensorProduct ℤ (SymRackAlgebra X) M (SymRackChain X n) ≃ₗ[ℤ]
      ((Fin n → X) →₀ M) :=
  BalancedTensor.freeEquiv (Fin n → X)
@[simp] theorem freeEquiv_tmul_single (n : ℕ) (m : M) (x : Fin n → X) (r : SymRackAlgebra X) :
    freeEquiv X M n
      (TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m (Finsupp.single x r)) =
      Finsupp.single x (MulOpposite.op r • m) :=
  BalancedTensor.freeEquiv_tmul_single (Fin n → X) m x r
@[simp] theorem freeEquiv_symm_single (n : ℕ) (x : Fin n → X) (m : M) :
    (freeEquiv X M n).symm (Finsupp.single x m) =
      TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m
        (Finsupp.single x (1 : SymRackAlgebra X)) :=
  BalancedTensor.freeEquiv_symm_single (Fin n → X) x m

/-- Induced boundary map `∂_{n+1} : C_{n+1}^{SR}((X, ρ_X), M) →ₗ[ℤ] C_n^{SR}((X, ρ_X), M)`. -/
noncomputable def d (p : X) (n : ℕ) :
    SymRackHomologyChain X M (n + 1) →ₗ[ℤ] SymRackHomologyChain X M n :=
  BalancedTensor.lTensor M (SymRackQuotChain.d p n)
theorem d_def (p : X) (n : ℕ) :
    d (X := X) (M := M) p n = BalancedTensor.lTensor M (SymRackQuotChain.d p n) := (rfl)
@[simp] theorem d_tmul (p : X) (n : ℕ) (m : M) (c : SymRackQuotChain X (n + 1)) :
    d p n (TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m c) =
      TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m (SymRackQuotChain.d p n c) :=
  BalancedTensor.lTensor_tmul M (SymRackQuotChain.d p n) m c
/-- The symmetric rack homology chain complex satisfies `d p n ∘ d p (n + 1) = 0`. -/
theorem d_comp_d (p : X) (n : ℕ) : (d (X := X) (M := M) p n).comp (d p (n + 1)) = 0 := by
  rw [d_def, d_def, ← BalancedTensor.lTensor_comp, SymRackQuotChain.d_comp_d,
    BalancedTensor.lTensor_zero]
/-- Basepoint-free higher homology boundary map `∂_{n+2}` on `SymRackHomologyChain`. -/
noncomputable def dSucc (n : ℕ) :
    SymRackHomologyChain X M (n + 2) →ₗ[ℤ] SymRackHomologyChain X M (n + 1) :=
  BalancedTensor.lTensor M (SymRackQuotChain.dSucc n)
theorem dSucc_def (n : ℕ) :
    dSucc (X := X) (M := M) n = BalancedTensor.lTensor M (SymRackQuotChain.dSucc n) := (rfl)
@[simp] theorem dSucc_tmul (n : ℕ) (m : M) (c : SymRackQuotChain X (n + 2)) :
    dSucc n (TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m c) =
      TauCeti.BalancedTensorProduct.tmul ℤ (SymRackAlgebra X) m (SymRackQuotChain.dSucc n c) :=
  BalancedTensor.lTensor_tmul M (SymRackQuotChain.dSucc n) m c
/-- On any symmetric rack with a basepoint `p : X`, `dSucc n` equals `d p (n + 1)`. -/
theorem dSucc_eq_d (p : X) (n : ℕ) : dSucc (X := X) (M := M) n = d p (n + 1) := by
  rw [dSucc_def, d_def, SymRackQuotChain.dSucc_eq_d]
/-- The basepoint-free higher homology differentials satisfy `dSucc n ∘ dSucc (n + 1) = 0`. -/
theorem dSucc_comp_dSucc (n : ℕ) :
    (dSucc (X := X) (M := M) n).comp (dSucc (n + 1)) = 0 := by
  rw [dSucc_def, dSucc_def, ← BalancedTensor.lTensor_comp, SymRackQuotChain.dSucc_comp_dSucc,
    BalancedTensor.lTensor_zero]
end SymRackHomologyChain

/-- Generalized symmetric rack homology group `H_n^{SR}((X, ρ_X), M)` with coefficients in a right
`SymRackAlgebra X`-module `M` and basepoint `p : X`. -/
abbrev SymRackHomology (X : Type u) [SymmetricRack X] (p : X)
    (M : Type v) [AddCommGroup M] [Module (SymRackAlgebra X)ᵐᵒᵖ M] : ℕ → Type (max u v)
  | 0 => SymRackHomologyChain X M 0 ⧸
      LinearMap.range (SymRackHomologyChain.d (X := X) (M := M) p 0)
  | n + 1 => LinearMap.ker (SymRackHomologyChain.d (X := X) (M := M) p n) ⧸
      (LinearMap.range (SymRackHomologyChain.d (X := X) (M := M) p (n + 1))).comap
        (LinearMap.ker (SymRackHomologyChain.d (X := X) (M := M) p n)).subtype

namespace SymRackHomology
variable {X : Type u} [SymmetricRack X] {p : X}
  {M : Type v} [AddCommGroup M] [Module (SymRackAlgebra X)ᵐᵒᵖ M]
/-- Abelian group structure on `SymRackHomology X p M n`. -/
noncomputable instance instAddCommGroup : ∀ n : ℕ, AddCommGroup (SymRackHomology X p M n)
  | 0 => inferInstanceAs (AddCommGroup (_ ⧸ _))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))
end SymRackHomology

/-- Symmetric quandle homology chain group
`C_n^{SQ}((X, ρ_X), M) := M ⊗_{ℤ_Q(X, ρ_X)} C_n^{SQ}(X, ρ_X)` for a right `SymQuandleAlgebra X`-
module `M`, constructed via `TauCeti.BalancedTensorProduct`. -/
abbrev SymQuandleHomologyChain (X : Type u) [SymmetricQuandle X]
    (M : Type v) [AddCommGroup M] [Module (SymQuandleAlgebra X)ᵐᵒᵖ M] (n : ℕ) : Type (max u v) :=
  TauCeti.BalancedTensorProduct ℤ (SymQuandleAlgebra X) M (SymQuandleQuotChain X n)

namespace SymQuandleHomologyChain
variable {X : Type u} [SymmetricQuandle X]
  {M : Type v} [AddCommGroup M] [Module (SymQuandleAlgebra X)ᵐᵒᵖ M]

variable (X M) in
/-- Canonical `ℤ`-linear equivalence identifying
`(M ⊗ C_n(X, ρ_X)) / im(M ⊗ D_n^{SQ}(X, ρ_X))` with `SymQuandleHomologyChain X M n`. -/
noncomputable def quotientEquiv (n : ℕ) :
    (TauCeti.BalancedTensorProduct ℤ (SymQuandleAlgebra X) M (SymQuandleChain X n) ⧸
      BalancedTensor.rangeSubtype M (SymQuandleDegen X n)) ≃ₗ[ℤ] SymQuandleHomologyChain X M n :=
  BalancedTensor.quotientEquiv (SymQuandleDegen X n)
@[simp] theorem quotientEquiv_mk_tmul (n : ℕ) (m : M) (c : SymQuandleChain X n) :
    quotientEquiv X M n
      (Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m c)) =
      TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m (SymQuandleQuotChain.mk c) :=
  BalancedTensor.quotientEquiv_mk_tmul (SymQuandleDegen X n) m c
@[simp] theorem quotientEquiv_symm_tmul_mk (n : ℕ) (m : M) (c : SymQuandleChain X n) :
    (quotientEquiv X M n).symm
      (TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m (SymQuandleQuotChain.mk c)) =
      Submodule.Quotient.mk (TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m c) :=
  BalancedTensor.quotientEquiv_symm_tmul_mk (SymQuandleDegen X n) m c

variable (X M) in
/-- Canonical `ℤ`-linear equivalence identifying `M ⊗_{ℤ_Q(X, ρ_X)} C_n(X, ρ_X)` with
`(Fin n → X) →₀ M`. -/
noncomputable def freeEquiv (n : ℕ) :
    TauCeti.BalancedTensorProduct ℤ (SymQuandleAlgebra X) M (SymQuandleChain X n) ≃ₗ[ℤ]
      ((Fin n → X) →₀ M) :=
  BalancedTensor.freeEquiv (Fin n → X)
@[simp] theorem freeEquiv_tmul_single (n : ℕ) (m : M) (x : Fin n → X) (r : SymQuandleAlgebra X) :
    freeEquiv X M n
      (TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m (Finsupp.single x r)) =
      Finsupp.single x (MulOpposite.op r • m) :=
  BalancedTensor.freeEquiv_tmul_single (Fin n → X) m x r
@[simp] theorem freeEquiv_symm_single (n : ℕ) (x : Fin n → X) (m : M) :
    (freeEquiv X M n).symm (Finsupp.single x m) =
      TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m
        (Finsupp.single x (1 : SymQuandleAlgebra X)) :=
  BalancedTensor.freeEquiv_symm_single (Fin n → X) x m

/-- Induced boundary map `∂_{n+1} : C_{n+1}^{SQ}((X, ρ_X), M) →ₗ[ℤ] C_n^{SQ}((X, ρ_X), M)`. -/
noncomputable def d (p : X) (n : ℕ) :
    SymQuandleHomologyChain X M (n + 1) →ₗ[ℤ] SymQuandleHomologyChain X M n :=
  BalancedTensor.lTensor M (SymQuandleQuotChain.d p n)
theorem d_def (p : X) (n : ℕ) :
    d (X := X) (M := M) p n = BalancedTensor.lTensor M (SymQuandleQuotChain.d p n) := (rfl)
@[simp] theorem d_tmul (p : X) (n : ℕ) (m : M) (c : SymQuandleQuotChain X (n + 1)) :
    d p n (TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m c) =
      TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m
        (SymQuandleQuotChain.d p n c) :=
  BalancedTensor.lTensor_tmul M (SymQuandleQuotChain.d p n) m c
/-- The symmetric quandle homology chain complex satisfies `d p n ∘ d p (n + 1) = 0`. -/
theorem d_comp_d (p : X) (n : ℕ) : (d (X := X) (M := M) p n).comp (d p (n + 1)) = 0 := by
  rw [d_def, d_def, ← BalancedTensor.lTensor_comp, SymQuandleQuotChain.d_comp_d,
    BalancedTensor.lTensor_zero]
/-- Basepoint-free higher homology boundary map `∂_{n+2}` on `SymQuandleHomologyChain`. -/
noncomputable def dSucc (n : ℕ) :
    SymQuandleHomologyChain X M (n + 2) →ₗ[ℤ] SymQuandleHomologyChain X M (n + 1) :=
  BalancedTensor.lTensor M (SymQuandleQuotChain.dSucc n)
theorem dSucc_def (n : ℕ) :
    dSucc (X := X) (M := M) n = BalancedTensor.lTensor M (SymQuandleQuotChain.dSucc n) := (rfl)
@[simp] theorem dSucc_tmul (n : ℕ) (m : M) (c : SymQuandleQuotChain X (n + 2)) :
    dSucc n (TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m c) =
      TauCeti.BalancedTensorProduct.tmul ℤ (SymQuandleAlgebra X) m
        (SymQuandleQuotChain.dSucc n c) :=
  BalancedTensor.lTensor_tmul M (SymQuandleQuotChain.dSucc n) m c
/-- On any symmetric quandle with a basepoint `p : X`, `dSucc n` equals `d p (n + 1)`. -/
theorem dSucc_eq_d (p : X) (n : ℕ) : dSucc (X := X) (M := M) n = d p (n + 1) := by
  rw [dSucc_def, d_def, SymQuandleQuotChain.dSucc_eq_d]
/-- The basepoint-free higher homology differentials satisfy `dSucc n ∘ dSucc (n + 1) = 0`. -/
theorem dSucc_comp_dSucc (n : ℕ) :
    (dSucc (X := X) (M := M) n).comp (dSucc (n + 1)) = 0 := by
  rw [dSucc_def, dSucc_def, ← BalancedTensor.lTensor_comp, SymQuandleQuotChain.dSucc_comp_dSucc,
    BalancedTensor.lTensor_zero]
end SymQuandleHomologyChain

/-- Generalized symmetric quandle homology group `H_n^{SQ}((X, ρ_X), M)` with coefficients in a
right `SymQuandleAlgebra X`-module `M` and basepoint `p : X`. -/
abbrev SymQuandleHomology (X : Type u) [SymmetricQuandle X] (p : X)
    (M : Type v) [AddCommGroup M] [Module (SymQuandleAlgebra X)ᵐᵒᵖ M] : ℕ → Type (max u v)
  | 0 => SymQuandleHomologyChain X M 0 ⧸
      LinearMap.range (SymQuandleHomologyChain.d (X := X) (M := M) p 0)
  | n + 1 =>
      LinearMap.ker (SymQuandleHomologyChain.d (X := X) (M := M) p n) ⧸
        (LinearMap.range (SymQuandleHomologyChain.d (X := X) (M := M) p (n + 1))).comap
          (LinearMap.ker (SymQuandleHomologyChain.d (X := X) (M := M) p n)).subtype

namespace SymQuandleHomology
variable {X : Type u} [SymmetricQuandle X] {p : X}
  {M : Type v} [AddCommGroup M] [Module (SymQuandleAlgebra X)ᵐᵒᵖ M]
/-- Abelian group structure on `SymQuandleHomology X p M n`. -/
noncomputable instance instAddCommGroup (n : ℕ) : AddCommGroup (SymQuandleHomology X p M n) :=
  match n with
  | 0 => inferInstanceAs (AddCommGroup (_ ⧸ _))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))
end SymQuandleHomology

end Homology

/-! ### Symmetric Rack and Symmetric Quandle Cochains and Cohomology -/

section Cohomology

private noncomputable def subquotAddEquivOfEq {C₁ C₂ C₃ : Type*} [AddCommGroup C₁]
    [AddCommGroup C₂] [AddCommGroup C₃] {f₁ f₂ : C₁ →ₗ[ℤ] C₂} {g₁ g₂ : C₂ →ₗ[ℤ] C₃}
    (hf : f₁ = f₂) (hg : g₁ = g₂) :
    (LinearMap.ker g₁ ⧸ (LinearMap.range f₁).comap (LinearMap.ker g₁).subtype) ≃+
      (LinearMap.ker g₂ ⧸ (LinearMap.range f₂).comap (LinearMap.ker g₂).subtype) := by
  subst hf hg; exact AddEquiv.refl _

/-- Symmetric rack cochain group `C^n_{SR}((X, ρ_X), A) := Hom_{ℤ(X, ρ_X)}(C_n^{SR}(X, ρ_X), A)`
for a left `SymRackAlgebra X`-module `A`. -/
abbrev SymRackCochain (X : Type u) [SymmetricRack X]
    (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A] (n : ℕ) : Type (max u v) :=
  SymRackQuotChain X n →ₗ[SymRackAlgebra X] A

namespace SymRackCochain
variable {X : Type u} [SymmetricRack X] {A : Type v} [AddCommGroup A] [Module (SymRackAlgebra X) A]
/-- Induced coboundary map `δ^n : C^n_{SR}((X, ρ_X), A) →ₗ[ℤ] C^{n+1}_{SR}((X, ρ_X), A)`. -/
noncomputable def d (p : X) (n : ℕ) :
    SymRackCochain X A n →ₗ[ℤ] SymRackCochain X A (n + 1) :=
  { toFun := fun f ↦ f.comp (SymRackQuotChain.d p n), map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl }
theorem d_def (p : X) (n : ℕ) (f : SymRackCochain X A n) :
    d p n f = f.comp (SymRackQuotChain.d p n) := (rfl)
@[simp] theorem d_apply (p : X) (n : ℕ) (f : SymRackCochain X A n)
    (c : SymRackQuotChain X (n + 1)) : d p n f c = f (SymRackQuotChain.d p n c) := (rfl)
/-- The symmetric rack cochain complex satisfies `d p (n + 1) ∘ d p n = 0`. -/
theorem d_comp_d (p : X) (n : ℕ) : (d (X := X) (A := A) p (n + 1)).comp (d p n) = 0 := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d_apply]
  change f ((SymRackQuotChain.d p n).comp (SymRackQuotChain.d p (n + 1)) c) = 0
  rw [SymRackQuotChain.d_comp_d, LinearMap.zero_apply, map_zero]
/-- Basepoint-free higher coboundary map `δ^{n+1} : C^{n+1}_{SR} →ₗ[ℤ] C^{n+2}_{SR}`. -/
noncomputable def dSucc (n : ℕ) :
    SymRackCochain X A (n + 1) →ₗ[ℤ] SymRackCochain X A (n + 2) :=
  { toFun := fun f ↦ f.comp (SymRackQuotChain.dSucc n), map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl }
theorem dSucc_def (n : ℕ) (f : SymRackCochain X A (n + 1)) :
    dSucc n f = f.comp (SymRackQuotChain.dSucc n) := (rfl)
@[simp] theorem dSucc_apply (n : ℕ) (f : SymRackCochain X A (n + 1))
    (c : SymRackQuotChain X (n + 2)) : dSucc n f c = f (SymRackQuotChain.dSucc n c) := (rfl)
/-- On any symmetric rack with a basepoint `p : X`, `dSucc n` equals `d p (n + 1)`. -/
theorem dSucc_eq_d (p : X) (n : ℕ) : dSucc (X := X) (A := A) n = d p (n + 1) := by
  refine LinearMap.ext fun f ↦ ?_; rw [dSucc_def, d_def, SymRackQuotChain.dSucc_eq_d]
/-- The basepoint-free higher coboundary maps satisfy `dSucc (n + 1) ∘ dSucc n = 0`. -/
theorem dSucc_comp_dSucc (n : ℕ) :
    (dSucc (X := X) (A := A) (n + 1)).comp (dSucc n) = 0 := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dSucc_apply]
  change f ((SymRackQuotChain.dSucc n).comp (SymRackQuotChain.dSucc (n + 1)) c) = 0
  rw [SymRackQuotChain.dSucc_comp_dSucc, LinearMap.zero_apply, map_zero]
end SymRackCochain

/-- Generalized symmetric rack cohomology group `H^n_{SR}((X, ρ_X), A)` with coefficients in a
left `SymRackAlgebra X`-module `A` and basepoint `p : X`. -/
abbrev SymRackCohomology (X : Type u) [SymmetricRack X] (p : X)
    (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A] : ℕ → Type (max u v)
  | 0 => LinearMap.ker (SymRackCochain.d (X := X) (A := A) p 0)
  | n + 1 => LinearMap.ker (SymRackCochain.d (X := X) (A := A) p (n + 1)) ⧸
      (LinearMap.range (SymRackCochain.d (X := X) (A := A) p n)).comap
        (LinearMap.ker (SymRackCochain.d (X := X) (A := A) p (n + 1))).subtype

/-- Basepoint-free higher symmetric rack cohomology group `H^{n+2}_{SR}((X, ρ_X), A)`, defined for
every symmetric rack `X` without requiring a basepoint. -/
abbrev SymRackCohomologySucc (X : Type u) [SymmetricRack X]
    (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A] (n : ℕ) : Type (max u v) :=
  LinearMap.ker (SymRackCochain.dSucc (X := X) (A := A) (n + 1)) ⧸
    (LinearMap.range (SymRackCochain.dSucc (X := X) (A := A) n)).comap
      (LinearMap.ker (SymRackCochain.dSucc (X := X) (A := A) (n + 1))).subtype

/-- Basepoint-free second symmetric rack cohomology group `H^2_{SR}((X, ρ_X), A)`. -/
abbrev SymRackCohomology₂ (X : Type u) [SymmetricRack X]
    (A : Type v) [AddCommGroup A] [Module (SymRackAlgebra X) A] : Type (max u v) :=
  SymRackCohomologySucc X A 0

namespace SymRackCohomology
variable {X : Type u} [SymmetricRack X] {A : Type v} [AddCommGroup A] [Module (SymRackAlgebra X) A]
/-- Abelian group structure on `SymRackCohomology X p A n`. -/
noncomputable instance instAddCommGroup (p : X) : ∀ n : ℕ, AddCommGroup (SymRackCohomology X p A n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker _))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))
/-- Canonical additive equivalence identifying `SymRackCohomology X p A (n + 2)` with the
basepoint-free cohomology group `SymRackCohomologySucc X A n`. -/
noncomputable def equivSucc (p : X) (n : ℕ) :
    SymRackCohomology X p A (n + 2) ≃+ SymRackCohomologySucc X A n :=
  subquotAddEquivOfEq (SymRackCochain.dSucc_eq_d (X := X) (A := A) p n).symm
    (SymRackCochain.dSucc_eq_d (X := X) (A := A) p (n + 1)).symm
end SymRackCohomology

/-- Symmetric quandle cochain group
`C^n_{SQ}((X, ρ_X), M) := Hom_{ℤ_Q(X, ρ_X)}(C_n^{SQ}(X, ρ_X), M)` for a left
`SymQuandleAlgebra X`-module `M`. -/
abbrev SymQuandleCochain (X : Type u) [SymmetricQuandle X]
    (M : Type v) [AddCommGroup M] [Module (SymQuandleAlgebra X) M] (n : ℕ) : Type (max u v) :=
  SymQuandleQuotChain X n →ₗ[SymQuandleAlgebra X] M

namespace SymQuandleCochain
variable {X : Type u} [SymmetricQuandle X]
  {M : Type v} [AddCommGroup M] [Module (SymQuandleAlgebra X) M]
/-- Induced coboundary map `δ^n : C^n_{SQ}((X, ρ_X), M) →ₗ[ℤ] C^{n+1}_{SQ}((X, ρ_X), M)`. -/
noncomputable def d (p : X) (n : ℕ) :
    SymQuandleCochain X M n →ₗ[ℤ] SymQuandleCochain X M (n + 1) :=
  { toFun := fun f ↦ f.comp (SymQuandleQuotChain.d p n), map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl }
theorem d_def (p : X) (n : ℕ) (f : SymQuandleCochain X M n) :
    d p n f = f.comp (SymQuandleQuotChain.d p n) := (rfl)
@[simp] theorem d_apply (p : X) (n : ℕ) (f : SymQuandleCochain X M n)
    (c : SymQuandleQuotChain X (n + 1)) : d p n f c = f (SymQuandleQuotChain.d p n c) := (rfl)
/-- The symmetric quandle cochain complex satisfies `d p (n + 1) ∘ d p n = 0`. -/
theorem d_comp_d (p : X) (n : ℕ) : (d (X := X) (M := M) p (n + 1)).comp (d p n) = 0 := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, d_apply]
  change f ((SymQuandleQuotChain.d p n).comp (SymQuandleQuotChain.d p (n + 1)) c) = 0
  rw [SymQuandleQuotChain.d_comp_d, LinearMap.zero_apply, map_zero]
/-- Basepoint-free higher coboundary map `δ^{n+1} : C^{n+1}_{SQ} →ₗ[ℤ] C^{n+2}_{SQ}`. -/
noncomputable def dSucc (n : ℕ) :
    SymQuandleCochain X M (n + 1) →ₗ[ℤ] SymQuandleCochain X M (n + 2) :=
  { toFun := fun f ↦ f.comp (SymQuandleQuotChain.dSucc n), map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl }
theorem dSucc_def (n : ℕ) (f : SymQuandleCochain X M (n + 1)) :
    dSucc n f = f.comp (SymQuandleQuotChain.dSucc n) := (rfl)
@[simp] theorem dSucc_apply (n : ℕ) (f : SymQuandleCochain X M (n + 1))
    (c : SymQuandleQuotChain X (n + 2)) : dSucc n f c = f (SymQuandleQuotChain.dSucc n c) := (rfl)
/-- On any symmetric quandle with a basepoint `p : X`, `dSucc n` equals `d p (n + 1)`. -/
theorem dSucc_eq_d (p : X) (n : ℕ) : dSucc (X := X) (M := M) n = d p (n + 1) := by
  refine LinearMap.ext fun f ↦ ?_; rw [dSucc_def, d_def, SymQuandleQuotChain.dSucc_eq_d]
/-- The basepoint-free higher coboundary maps satisfy `dSucc (n + 1) ∘ dSucc n = 0`. -/
theorem dSucc_comp_dSucc (n : ℕ) :
    (dSucc (X := X) (M := M) (n + 1)).comp (dSucc n) = 0 := by
  refine LinearMap.ext fun f ↦ LinearMap.ext fun c ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, dSucc_apply]
  change f ((SymQuandleQuotChain.dSucc n).comp (SymQuandleQuotChain.dSucc (n + 1)) c) = 0
  rw [SymQuandleQuotChain.dSucc_comp_dSucc, LinearMap.zero_apply, map_zero]
end SymQuandleCochain

/-- Generalized symmetric quandle cohomology group `H^n_{SQ}((X, ρ_X), M)` with coefficients in a
left `SymQuandleAlgebra X`-module `M` and basepoint `p : X`. -/
abbrev SymQuandleCohomology (X : Type u) [SymmetricQuandle X] (p : X)
    (M : Type v) [AddCommGroup M] [Module (SymQuandleAlgebra X) M] : ℕ → Type (max u v)
  | 0 => LinearMap.ker (SymQuandleCochain.d (X := X) (M := M) p 0)
  | n + 1 => LinearMap.ker (SymQuandleCochain.d (X := X) (M := M) p (n + 1)) ⧸
      (LinearMap.range (SymQuandleCochain.d (X := X) (M := M) p n)).comap
        (LinearMap.ker (SymQuandleCochain.d (X := X) (M := M) p (n + 1))).subtype

/-- Basepoint-free higher symmetric quandle cohomology group `H^{n+2}_{SQ}((X, ρ_X), M)`, defined
for every symmetric quandle `X` without requiring a basepoint. -/
abbrev SymQuandleCohomologySucc (X : Type u) [SymmetricQuandle X]
    (M : Type v) [AddCommGroup M] [Module (SymQuandleAlgebra X) M] (n : ℕ) : Type (max u v) :=
  LinearMap.ker (SymQuandleCochain.dSucc (X := X) (M := M) (n + 1)) ⧸
    (LinearMap.range (SymQuandleCochain.dSucc (X := X) (M := M) n)).comap
      (LinearMap.ker (SymQuandleCochain.dSucc (X := X) (M := M) (n + 1))).subtype

/-- Basepoint-free second symmetric quandle cohomology group `H^2_{SQ}((X, ρ_X), M)`. -/
abbrev SymQuandleCohomology₂ (X : Type u) [SymmetricQuandle X]
    (M : Type v) [AddCommGroup M] [Module (SymQuandleAlgebra X) M] : Type (max u v) :=
  SymQuandleCohomologySucc X M 0

namespace SymQuandleCohomology
variable {X : Type u} [SymmetricQuandle X]
  {M : Type v} [AddCommGroup M] [Module (SymQuandleAlgebra X) M]
/-- Abelian group structure on `SymQuandleCohomology X p M n`. -/
noncomputable instance instAddCommGroup (p : X) :
    ∀ n : ℕ, AddCommGroup (SymQuandleCohomology X p M n)
  | 0 => inferInstanceAs (AddCommGroup (LinearMap.ker _))
  | _ + 1 => inferInstanceAs (AddCommGroup (_ ⧸ _))
/-- Canonical additive equivalence identifying `SymQuandleCohomology X p M (n + 2)` with the
basepoint-free cohomology group `SymQuandleCohomologySucc X M n`. -/
noncomputable def equivSucc (p : X) (n : ℕ) :
    SymQuandleCohomology X p M (n + 2) ≃+ SymQuandleCohomologySucc X M n :=
  subquotAddEquivOfEq (SymQuandleCochain.dSucc_eq_d (X := X) (M := M) p n).symm
    (SymQuandleCochain.dSucc_eq_d (X := X) (M := M) p (n + 1)).symm
end SymQuandleCohomology

end Cohomology

end Papers.arxiv_2401_14143
