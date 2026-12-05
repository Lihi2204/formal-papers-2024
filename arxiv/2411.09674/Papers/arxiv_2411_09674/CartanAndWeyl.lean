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

public import Papers.arxiv_2411_09674.GSAutomorphisms
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.Dynkin
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Reflection

/-!
# $K_{\mathfrak{so}(8)}$ Defect Group Isometry, Weyl Kernel, and Fig. 1 Branch Classification

Formalization identifying the matrix defect group $\mathbb{Z}^4 / K_{\mathfrak{so}(8)}
\mathbb{Z}^4$ (`MatrixDefectGroup so8CartanMatrix`) with `So8DefectGroup` preserving quadratic
spin and braiding, proving inner Weyl group triviality (`weylGroup ≤ discriminantKernel`) and
unique factorization $\mathcal{O}(\mathrm{GS}) \cdot \mathcal{W}(\mathrm{GS})$, and classifying
the two triality orbits of Fig. 1 (`arXiv:2411.09674v1`, Section 2.1, Eq. (2.2), Fig. 1,
Eqs. (4.3)–(4.9)). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2411_09674

open Matrix TauCeti TauCeti.IntegralLattice

private lemma d4_simplyLaced : (TauCeti.DynkinType.D 4).IsSimplyLaced :=
  TauCeti.DynkinType.isSimplyLaced_D 4

private abbrev D4Space : Type := Fin (TauCeti.DynkinType.D 4).rank → ℚ

private noncomputable abbrev d4RootLattice :=
  (TauCeti.DynkinType.D 4).rootLattice d4_simplyLaced

private noncomputable def d4ToCheckerboard :
    d4RootLattice.Isometry (checkerboardLattice 4) :=
  TauCeti.DynkinType.rootLatticeIsometryCheckerboard 4 le_rfl d4_simplyLaced

private noncomputable def d4SimpleBasis :
    Module.Basis (Fin 4) ℤ d4RootLattice.carrier :=
  ((TauCeti.DynkinType.D 4).simpleRootBasis d4_simplyLaced).reindex
    (finCongr (TauCeti.DynkinType.rank_D 4))

private lemma d4SimpleBasis_apply (i : Fin 4) :
    d4SimpleBasis i = (TauCeti.DynkinType.D 4).simpleRootBasis d4_simplyLaced
      ((finCongr (TauCeti.DynkinType.rank_D 4)).symm i) := by
  rw [d4SimpleBasis, Module.Basis.reindex_apply]

private lemma d4SimpleBasis_form (i j : Fin 4) :
    d4RootLattice.form ((d4SimpleBasis i : d4RootLattice) : D4Space)
        ((d4SimpleBasis j : d4RootLattice) : D4Space) =
      (so8CartanMatrix i j : ℚ) := by
  let b0 := (TauCeti.DynkinType.D 4).simpleRootBasis d4_simplyLaced
  let e := finCongr (TauCeti.DynkinType.rank_D 4)
  have hgi := d4RootLattice.intCast_gramMatrix_apply b0 (e.symm i) (e.symm j)
  rw [TauCeti.DynkinType.gramMatrix_simpleRootBasis (t := TauCeti.DynkinType.D 4)
    (ht := d4_simplyLaced)] at hgi
  rw [d4SimpleBasis_apply, d4SimpleBasis_apply, ← hgi]
  congr 1

private noncomputable def d4DualBasis (i : Fin 4) : d4RootLattice.dualCarrier :=
  d4RootLattice.dualBasisElem d4SimpleBasis i

private noncomputable def rawBilin4 (u v : Fin 4 → ℤ) : ℚ :=
  (fun i ↦ (u i : ℚ)) ⬝ᵥ ((so8CartanMatrix.map (Int.castRingHom ℚ))⁻¹ *ᵥ fun i ↦ (v i : ℚ))

private lemma d4DualBasis_form (i j : Fin 4) :
    d4RootLattice.form (d4DualBasis i) (d4DualBasis j) =
      ((so8CartanMatrix.map (Int.castRingHom ℚ))⁻¹ i j) := by
  let _ : DecidableEq (Fin 4) := fun _ _ ↦ Classical.propDecidable _
  have hM : d4RootLattice.form.toMatrix (d4SimpleBasis.extendOfIsFullLattice ℚ) =
      so8CartanMatrix.map (Int.castRingHom ℚ) := by
    ext r c
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.map_apply]
    have hr : d4SimpleBasis.extendOfIsFullLattice ℚ r =
        ((d4SimpleBasis r : d4RootLattice) : D4Space) :=
      d4SimpleBasis.extendOfIsFullLattice_apply ℚ r
    have hc : d4SimpleBasis.extendOfIsFullLattice ℚ c =
        ((d4SimpleBasis c : d4RootLattice) : D4Space) :=
      d4SimpleBasis.extendOfIsFullLattice_apply ℚ c
    rw [hr, hc]
    exact d4SimpleBasis_form r c
  have hSymm : (so8CartanMatrix.map (Int.castRingHom ℚ))ᵀ =
      so8CartanMatrix.map (Int.castRingHom ℚ) := by
    rw [← Matrix.transpose_map]
    exact congrArg (Matrix.map · (Int.castRingHom ℚ)) so8CartanMatrix_isSymm.eq
  have hdual := LinearMap.BilinForm.toMatrix_dualBasis
    d4RootLattice.form d4RootLattice.form_nondegenerate (d4SimpleBasis.extendOfIsFullLattice ℚ)
  rw [hM, hSymm] at hdual
  have hij := congrArg (fun M ↦ M i j) hdual
  rw [LinearMap.BilinForm.toMatrix_apply] at hij
  rw [d4DualBasis, d4DualBasis, d4RootLattice.coe_dualBasisElem, d4RootLattice.coe_dualBasisElem]
  convert hij

private noncomputable def matrixToD4DualLin :
    (Fin 4 → ℤ) →ₗ[ℤ] d4RootLattice.dualCarrier where
  toFun v := ∑ i : Fin 4, v i • d4DualBasis i
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

private lemma matrixToD4DualLin_apply (v : Fin 4 → ℤ) :
    matrixToD4DualLin v = ∑ i : Fin 4, v i • d4DualBasis i := rfl

private lemma mem_d4RootLattice_carrier_of_dualCoeffs (w : Fin 4 → ℤ) :
    (matrixToD4DualLin (so8CartanMatrix *ᵥ w) : D4Space) ∈ d4RootLattice.carrier := by
  have heq : (matrixToD4DualLin (so8CartanMatrix *ᵥ w) : D4Space) =
      (∑ i : Fin 4, w i • ((d4SimpleBasis i : d4RootLattice) : D4Space)) := by
    let x := matrixToD4DualLin (so8CartanMatrix *ᵥ w)
    let y : d4RootLattice.dualCarrier :=
      ⟨∑ i : Fin 4, w i • ((d4SimpleBasis i : d4RootLattice) : D4Space),
       d4RootLattice.le_dualCarrier
         (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (d4SimpleBasis i).2)⟩
    have hx := LinearEquiv.injective d4RootLattice.dualPairingEquiv
    suffices d4RootLattice.dualPairingEquiv x = d4RootLattice.dualPairingEquiv y from
      congrArg Subtype.val (hx this)
    apply LinearMap.ext; intro z
    rw [← d4SimpleBasis.sum_repr z, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_zsmul, zsmul_eq_mul, ← Int.cast_inj (α := ℚ), Int.cast_mul,
      d4RootLattice.dualPairingEquiv_cast]
    have hxj : d4RootLattice.form (x : D4Space) ((d4SimpleBasis j : d4RootLattice) : D4Space) =
        ((so8CartanMatrix *ᵥ w) j : ℚ) := by
      let _ : DecidableEq (Fin 4) := fun _ _ ↦ Classical.propDecidable _
      dsimp only [x]
      rw [matrixToD4DualLin_apply, Submodule.coe_sum, map_sum, LinearMap.sum_apply]
      have hbj : ((d4SimpleBasis j : d4RootLattice) : D4Space) =
          d4SimpleBasis.extendOfIsFullLattice ℚ j :=
        (d4SimpleBasis.extendOfIsFullLattice_apply ℚ j).symm
      rw [hbj, Finset.sum_eq_single j]
      · rw [SetLike.val_smul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
          d4DualBasis, d4RootLattice.coe_dualBasisElem,
          LinearMap.BilinForm.apply_dualBasis_left]
        simp
      · intro i _ hij
        rw [SetLike.val_smul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
          d4DualBasis, d4RootLattice.coe_dualBasisElem,
          LinearMap.BilinForm.apply_dualBasis_left]
        simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hyj : d4RootLattice.form (y : D4Space) ((d4SimpleBasis j : d4RootLattice) : D4Space) =
        ((so8CartanMatrix *ᵥ w) j : ℚ) := by
      dsimp only [y]
      rw [map_sum, LinearMap.sum_apply]
      have hg : ∀ i : Fin 4,
          d4RootLattice.form (w i • ((d4SimpleBasis i : d4RootLattice) : D4Space))
              ((d4SimpleBasis j : d4RootLattice) : D4Space) =
            (w i : ℚ) * (so8CartanMatrix i j : ℚ) := fun i ↦ by
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, d4SimpleBasis_form i j]
      simp_rw [hg, Matrix.mulVec, dotProduct]
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [so8CartanMatrix_isSymm.apply j i, mul_comm]
    rw [hxj, hyj]
  rw [heq]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (d4SimpleBasis i).2

private lemma matrixToD4DualLin_mem_carrier_iff (v : Fin 4 → ℤ) :
    (matrixToD4DualLin v : D4Space) ∈ d4RootLattice.carrier ↔
      v ∈ defectSubmodule so8CartanMatrix := by
  constructor
  · intro hv
    obtain ⟨w, hw⟩ : ∃ w : Fin 4 → ℤ,
        (matrixToD4DualLin v : D4Space) =
          ∑ i : Fin 4, w i • ((d4SimpleBasis i : d4RootLattice) : D4Space) := by
      let y : d4RootLattice := ⟨matrixToD4DualLin v, hv⟩
      refine ⟨fun i ↦ d4SimpleBasis.repr y i, ?_⟩
      have hs := congrArg Subtype.val (d4SimpleBasis.sum_repr y).symm
      dsimp only [y] at hs
      rw [Submodule.coe_sum] at hs
      simpa only [SetLike.val_smul] using hs
    refine ⟨w, ?_⟩
    ext j
    have hvj : d4RootLattice.form (matrixToD4DualLin v : D4Space)
        ((d4SimpleBasis j : d4RootLattice) : D4Space) = (v j : ℚ) := by
      let _ : DecidableEq (Fin 4) := fun _ _ ↦ Classical.propDecidable _
      rw [matrixToD4DualLin_apply, Submodule.coe_sum, map_sum, LinearMap.sum_apply]
      have hbj : ((d4SimpleBasis j : d4RootLattice) : D4Space) =
          d4SimpleBasis.extendOfIsFullLattice ℚ j :=
        (d4SimpleBasis.extendOfIsFullLattice_apply ℚ j).symm
      rw [hbj, Finset.sum_eq_single j]
      · rw [SetLike.val_smul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
          d4DualBasis, d4RootLattice.coe_dualBasisElem,
          LinearMap.BilinForm.apply_dualBasis_left]
        simp
      · intro i _ hij
        rw [SetLike.val_smul, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul,
          d4DualBasis, d4RootLattice.coe_dualBasisElem,
          LinearMap.BilinForm.apply_dualBasis_left]
        simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hwj : d4RootLattice.form
        (∑ i : Fin 4, w i • ((d4SimpleBasis i : d4RootLattice) : D4Space))
        ((d4SimpleBasis j : d4RootLattice) : D4Space) = ((so8CartanMatrix *ᵥ w) j : ℚ) := by
      rw [map_sum, LinearMap.sum_apply]
      have hg : ∀ i : Fin 4,
          d4RootLattice.form (w i • ((d4SimpleBasis i : d4RootLattice) : D4Space))
              ((d4SimpleBasis j : d4RootLattice) : D4Space) =
            (w i : ℚ) * (so8CartanMatrix i j : ℚ) := fun i ↦ by
        rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, d4SimpleBasis_form i j]
      simp_rw [hg, Matrix.mulVec, dotProduct]; push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [so8CartanMatrix_isSymm.apply j i, mul_comm]
    rw [hw] at hvj
    exact Int.cast_injective (α := ℚ) (hwj.symm.trans hvj)
  · rintro ⟨w, rfl⟩
    exact mem_d4RootLattice_carrier_of_dualCoeffs w

private noncomputable def matrixToD4DualEquiv :
    (Fin 4 → ℤ) ≃+ d4RootLattice.dualCarrier :=
  let dBasis := d4RootLattice.dualCarrierBasis d4SimpleBasis
  { toFun := matrixToD4DualLin
    invFun := fun x i ↦ dBasis.repr x i
    left_inv := fun v ↦ by
      ext i
      rw [matrixToD4DualLin_apply]
      have hbd : (fun j : Fin 4 ↦ d4DualBasis j) = fun j : Fin 4 ↦ dBasis j := by
        funext j; exact (d4RootLattice.dualCarrierBasis_apply d4SimpleBasis j).symm
      simp_rw [hbd, map_sum, LinearEquiv.map_smul, dBasis.repr_self]
      simp [Finsupp.single_apply]
    right_inv := fun x ↦ by
      rw [matrixToD4DualLin_apply]
      have hbd : (fun j : Fin 4 ↦ d4DualBasis j) = fun j : Fin 4 ↦ dBasis j := by
        funext j; exact (d4RootLattice.dualCarrierBasis_apply d4SimpleBasis j).symm
      simp_rw [hbd]
      exact dBasis.sum_repr x
    map_add' := fun u v ↦ matrixToD4DualLin.map_add u v }

private noncomputable def matrixToD4DiscriminantEquiv :
    MatrixDefectGroup so8CartanMatrix ≃+ d4RootLattice.DiscriminantGroup :=
  let phi := matrixToD4DualEquiv
  let q := (defectSubmodule so8CartanMatrix).mkQ
  let q' := d4RootLattice.carrierInDual.mkQ
  { toFun := Quotient.lift (fun v ↦ q' (phi v)) fun u v huv ↦ by
      have huv' := (Submodule.quotientRel_def (defectSubmodule so8CartanMatrix)).mp huv
      rw [← sub_eq_zero, ← map_sub, ← phi.map_sub]
      change (Submodule.Quotient.mk (phi (u - v)) : d4RootLattice.DiscriminantGroup) = 0
      rw [IntegralLattice.discriminantGroup_mk_eq_zero_iff]
      exact (matrixToD4DualLin_mem_carrier_iff (u - v)).2 huv'
    invFun := Quotient.lift (fun x ↦ q (phi.symm x)) fun x y hxy ↦ by
      have hxy' := (Submodule.quotientRel_def d4RootLattice.carrierInDual).mp hxy
      rw [← sub_eq_zero, ← map_sub, ← phi.symm.map_sub]
      change (Submodule.Quotient.mk (phi.symm (x - y)) : MatrixDefectGroup so8CartanMatrix) = 0
      rw [Submodule.Quotient.mk_eq_zero, ← matrixToD4DualLin_mem_carrier_iff]
      have hcoe : phi (phi.symm (x - y)) = x - y := phi.apply_symm_apply _
      change (phi (phi.symm (x - y)) : D4Space) ∈ d4RootLattice.carrier
      rw [hcoe]
      exact (IntegralLattice.mem_carrierInDual_iff _ _).1 hxy'
    left_inv := fun z ↦ by
      induction z using Submodule.Quotient.induction_on with
      | _ v =>
        change Quotient.lift _ _ (q' (phi v)) = q v
        change q (phi.symm (phi v)) = q v
        rw [phi.symm_apply_apply]
    right_inv := fun z ↦ by
      induction z using Submodule.Quotient.induction_on with
      | _ x =>
        change Quotient.lift _ _ (q (phi.symm x)) = q' x
        change q' (phi (phi.symm x)) = q' x
        rw [phi.apply_symm_apply]
    map_add' := fun z₁ z₂ ↦ by
      induction z₁ using Submodule.Quotient.induction_on with
      | _ u => induction z₂ using Submodule.Quotient.induction_on with
        | _ v =>
          change q' (phi (u + v)) = q' (phi u) + q' (phi v)
          rw [phi.map_add, map_add] }

private lemma matrixToD4DiscriminantEquiv_mk (v : Fin 4 → ℤ) :
    matrixToD4DiscriminantEquiv (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (matrixToD4DualLin v) := rfl

/-- Canonical additive equivalence $\mathbb{Z}^4 / K_{\mathfrak{so}(8)}\mathbb{Z}^4 \simeq^+
\mathbb{D}$ identifying the Cartan-matrix defect group (eq. (4.6)) with `So8DefectGroup`. -/
noncomputable def matrixDefectGroupSo8Equiv :
    MatrixDefectGroup so8CartanMatrix ≃+ So8DefectGroup :=
  matrixToD4DiscriminantEquiv.trans d4ToCheckerboard.discriminantGroupEquiv.toAddEquiv

private lemma d4DualBasis_rawBilin (u v : Fin 4 → ℤ) :
    d4RootLattice.form (matrixToD4DualLin u) (matrixToD4DualLin v) = rawBilin4 u v := by
  have hu : (matrixToD4DualLin u : D4Space) = ∑ i : Fin 4, u i • (d4DualBasis i : D4Space) := by
    rw [matrixToD4DualLin_apply]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  have hv : (matrixToD4DualLin v : D4Space) = ∑ j : Fin 4, v j • (d4DualBasis j : D4Space) := by
    rw [matrixToD4DualLin_apply]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [hu, hv, rawBilin4]
  simp only [map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply]
  simp only [zsmul_eq_mul, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [d4DualBasis_form i j]; ring

/-- `matrixDefectGroupSo8Equiv` preserves quadratic spin $s(x)$ (eq. (4.3), (4.8)). -/
theorem so8Spin_matrixDefectGroupSo8Equiv (x : MatrixDefectGroup so8CartanMatrix) :
    so8Spin (matrixDefectGroupSo8Equiv x) =
      defectSpin so8CartanMatrix_isSymm so8CartanMatrix_diag_even
        (by rw [so8CartanMatrix_det]; norm_num) x := by
  induction x using Submodule.Quotient.induction_on with
  | _ v =>
    have heq : matrixDefectGroupSo8Equiv (Submodule.Quotient.mk v) =
        d4ToCheckerboard.discriminantGroupEquiv
          (Submodule.Quotient.mk (matrixToD4DualLin v)) := by
      dsimp only [matrixDefectGroupSo8Equiv]
      rw [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, matrixToD4DiscriminantEquiv_mk]; rfl
    rw [heq, Isometry.discriminantGroupEquiv_mk]
    change (checkerboardLattice 4).discriminantQuadraticMap (isEven_checkerboardLattice 4)
        (Submodule.Quotient.mk (d4ToCheckerboard.dualCarrierEquiv (matrixToD4DualLin v))) = _
    rw [IntegralLattice.discriminantQuadraticMap_mk, Isometry.coe_dualCarrierEquiv_apply,
      d4ToCheckerboard.map_app, d4DualBasis_rawBilin v v, defectSpin_mk]
    congr 1; change rawBilin4 v v / 2 = (1 / 2 : ℚ) * rawBilin4 v v; ring

/-- `matrixDefectGroupSo8Equiv` preserves the braiding pairing $b(x, y)$ (eq. (4.4), (4.9)). -/
theorem so8Braiding_matrixDefectGroupSo8Equiv (x y : MatrixDefectGroup so8CartanMatrix) :
    so8Braiding (matrixDefectGroupSo8Equiv x) (matrixDefectGroupSo8Equiv y) =
      defectBraiding so8CartanMatrix_isSymm
        (by rw [so8CartanMatrix_det]; norm_num) x y := by
  induction x using Submodule.Quotient.induction_on with
  | _ u => induction y using Submodule.Quotient.induction_on with
    | _ v =>
      have hx : matrixDefectGroupSo8Equiv (Submodule.Quotient.mk u) =
          d4ToCheckerboard.discriminantGroupEquiv
            (Submodule.Quotient.mk (matrixToD4DualLin u)) := by
        dsimp only [matrixDefectGroupSo8Equiv]
        rw [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, matrixToD4DiscriminantEquiv_mk]; rfl
      have hy : matrixDefectGroupSo8Equiv (Submodule.Quotient.mk v) =
          d4ToCheckerboard.discriminantGroupEquiv
            (Submodule.Quotient.mk (matrixToD4DualLin v)) := by
        dsimp only [matrixDefectGroupSo8Equiv]
        rw [AddEquiv.trans_apply, LinearEquiv.coe_toAddEquiv, matrixToD4DiscriminantEquiv_mk]; rfl
      rw [hx, hy, Isometry.discriminantGroupEquiv_mk, Isometry.discriminantGroupEquiv_mk]
      change (checkerboardLattice 4).discriminantPairing
          (Submodule.Quotient.mk (d4ToCheckerboard.dualCarrierEquiv (matrixToD4DualLin u)))
          (Submodule.Quotient.mk (d4ToCheckerboard.dualCarrierEquiv (matrixToD4DualLin v))) = _
      rw [IntegralLattice.discriminantPairing_mk, Isometry.coe_dualCarrierEquiv_apply,
        Isometry.coe_dualCarrierEquiv_apply, d4ToCheckerboard.map_app,
        d4DualBasis_rawBilin u v, defectBraiding_mk]
      rfl

/-- Inner Weyl group $\mathcal{W}(\mathrm{GS})$ of `checkerboardLattice 4` is trivial on the
defect group: `weylGroup ≤ discriminantKernel` (Sec. 2.1, eq. (2.2)). -/
theorem weylGroup_le_discriminantKernel :
    (checkerboardLattice 4).weylGroup ≤
      Isometry.discriminantKernel (checkerboardLattice 4) := by
  rw [IntegralLattice.weylGroup_le_iff]
  intro x _
  rw [Isometry.mem_discriminantKernel_iff]
  intro y hy
  rw [IntegralLattice.rootReflection_apply]
  have hmem : ∀ w ∈ (checkerboardLattice 4).carrier,
      (checkerboardLattice 4).form y w ∈ (1 : Submodule ℤ ℚ) :=
    (LinearMap.BilinForm.mem_dualSubmodule _).mp hy
  obtain ⟨z, hz⟩ := Submodule.mem_one.mp (hmem x x.2)
  have hxy : (checkerboardLattice 4).form (x : Fin 4 → ℚ) y = (z : ℚ) := by
    rw [(checkerboardLattice 4).isSymm.eq, ← hz]; simp
  rw [sub_sub_cancel_left, neg_mem_iff, hxy, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ z x.2

/-- Disjointness of inner Weyl automorphisms and outer GS automorphisms:
`range gsIsometry ⊓ weylGroup = ⊥` (Sec. 2.1, eq. (2.2)). -/
theorem gsIsometry_range_inf_weylGroup_eq_bot :
    gsIsometry.range ⊓ (checkerboardLattice 4).weylGroup = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨⟨π, rfl⟩, hw⟩
  have hker := weylGroup_le_discriminantKernel hw
  have hdisc : (gsIsometry π).discriminantGroupEquiv = LinearEquiv.refl ℤ So8DefectGroup := by
    rw [← Isometry.discriminantGroupHom_apply]
    exact (Isometry.ker_discriminantGroupHom _).ge hker
  have h1 : (1 : Equiv.Perm TrialityLabel) = π := gsIsometry_discriminant_injective (by
    change (gsIsometry 1).discriminantGroupEquiv = (gsIsometry π).discriminantGroupEquiv
    rw [map_one, Isometry.one_def, Isometry.discriminantGroupEquiv_refl, hdisc])
  rw [← h1, map_one]; rfl

/-- Full outer-by-Weyl factorization $\mathcal{O}(\mathrm{GS}) \cdot \mathcal{W}(\mathrm{GS})$
as a semidirect-like product inside `Isometry (checkerboardLattice 4) (checkerboardLattice 4)`:
every element of `gsIsometry.range ⊔ weylGroup` factors uniquely as `g * w` with
`g ∈ gsIsometry.range` and `w ∈ weylGroup`. -/
theorem gsIsometry_weylGroup_unique_factorization :
    ∀ h ∈ gsIsometry.range ⊔ (checkerboardLattice 4).weylGroup,
      ∃! gw : gsIsometry.range × (checkerboardLattice 4).weylGroup, h = (gw.1 : _) * gw.2 := by
  intro h hh
  have hmem : ∃ g ∈ gsIsometry.range, ∃ w ∈ (checkerboardLattice 4).weylGroup, g * w = h :=
    (Subgroup.mem_sup_of_normal_right (s := gsIsometry.range)
      (t := (checkerboardLattice 4).weylGroup)).mp hh
  rcases hmem with ⟨g, hg, w, hw, rfl⟩
  refine ⟨⟨⟨g, hg⟩, ⟨w, hw⟩⟩, rfl, ?_⟩
  rintro ⟨⟨g', hg'⟩, ⟨w', hw'⟩⟩ heq
  have hcomm : g'⁻¹ * g = w' * w⁻¹ := by
    calc g'⁻¹ * g = g'⁻¹ * (g * w) * w⁻¹ := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = g'⁻¹ * (g' * w') * w⁻¹ := by rw [← heq]
      _ = w' * w⁻¹ := by rw [← mul_assoc g'⁻¹, inv_mul_cancel, one_mul]
  have hbot : g'⁻¹ * g = 1 := by
    have hin : g'⁻¹ * g ∈ gsIsometry.range ⊓ (checkerboardLattice 4).weylGroup :=
      ⟨gsIsometry.range.mul_mem (gsIsometry.range.inv_mem hg') hg,
       hcomm ▸ (checkerboardLattice 4).weylGroup.mul_mem hw'
         ((checkerboardLattice 4).weylGroup.inv_mem hw)⟩
    rwa [gsIsometry_range_inf_weylGroup_eq_bot] at hin
  have hgg : g = g' := (inv_mul_eq_one.mp hbot).symm
  have hww : w = w' := by
    have h1 : w' * w⁻¹ = 1 := hcomm.symm.trans hbot
    exact (mul_inv_eq_one.mp h1).symm
  exact Prod.ext (Subtype.ext hgg.symm) (Subtype.ext hww.symm)

/-- Per-polarization branch classification for Fig. 1 (`fig:GS2_GS3`): splitting the six
polarizations into the cyclic orbit $\{SO(8)_-, Sc(8)_+, Ss(8)_-\}$ (closed by
$\mathrm{GS3} \circ \sigma\tau$ and $\overline{\mathrm{GS3}} \circ \tau\sigma$) and the
anti-cyclic orbit $\{SO(8)_+, Ss(8)_+, Sc(8)_-\}$ (closed by
$\overline{\mathrm{GS3}} \circ \sigma\tau$ and $\mathrm{GS3} \circ \tau\sigma$). -/
theorem fig1_triality_branch_classification (p : PolarizationPair) :
    (p = so8Minus ∨ p = sc8Plus ∨ p = ss8Minus ↔
      gs3Perm • sigmaOp (tauOp p) = p ∧ gs3BarPerm • tauOp (sigmaOp p) = p) ∧
    (p = so8Plus ∨ p = ss8Plus ∨ p = sc8Minus ↔
      gs3BarPerm • sigmaOp (tauOp p) = p ∧ gs3Perm • tauOp (sigmaOp p) = p) := by
  rcases polarizationPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide

end Papers.arxiv_2411_09674
