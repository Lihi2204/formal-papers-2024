module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "A Schur-Weyl duality
   analogue based on a commutative bilinear operation", arXiv:2406.02478v1,
   https://arxiv.org/abs/2406.02478v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.SymmetricPower.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.RepresentationTheory.Basic
public import Papers.arxiv_2406_02478.Partitions
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.LinearAlgebra.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.Tensor.Power
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Symmetric Tensor Centralizer Algebra

This module formalizes the commutative tensor quotient construction, the basis `v_λ` and
dimension of `V^{⊠ k}`, the invariance property of the place-permutation `S_k`-action, the
diagonal `GL_n(ℂ)` and `S_n` representations, the analogue of Jones' characterization of
`End_{S_n}(V^{⊠ k})`, the matrix-unit and orbit-sum basis `{T^λ_μ}` of `End_{S_n}(V^{⊠ k})`,
the tensor-power centralizer `End_{S_n}(⨂[ℂ]^k V)`, and the `k = 2, n = 4` benchmark examples.

## Main declarations

* `commTensorRel`, `CommTensorSquare`, `commBox`, `commTensorSquareEquivSymTwo`: the freest
  commutative bilinear quotient `V ⊠ V` and its isomorphism with `Sym[ℂ]^2 V`.
* `commTensorPowerRel`, `CommTensorPower`, `commTensorPowerEquivSym`: the `k`-fold commutative
  tensor quotient and its isomorphism with `Sym[ℂ]^k V`.
* `boxBasis`, `finrank_symPower_eq_card_boundedPartition`, `finrank_symPower_eq_choose`:
  partition-indexed basis `{v_λ}` and dimension formula for `Sym[ℂ]^k V`.
* `placeAction`, `invariance_property`: place-permutation `S_k`-action and `End_{S_k} = End`.
* `glRep`, `glBoxRep`, `permBoxRep`, `centralizerAlg`: diagonal `GL_n(ℂ)` and `S_n` actions on
  `Sym[ℂ]^k V` and the centralizer algebra `End_{S_n}(Sym[ℂ]^k V)`.
* `glTensorRep`, `permTensorRep`, `tensorCentralizerAlg`, `tensorOrbitBasis`,
  `finrank_tensorCentralizerAlg_eq_card_tensorOrbitClass`: diagonal `GL_n(ℂ)` and `S_n` actions
  on `⨂[ℂ]^k V`, the tensor-power centralizer `End_{S_n}(⨂[ℂ]^k V)`, and its orbit basis.
* `endMatrix`, `mem_centralizerAlg_iff_endMatrix_eq_on_orbits`: analogue of Jones' lemma.
* `elemUnit`, `orbitSum`, `orbitBasis`, `finrank_centralizerAlg_eq_card_orbitClass`: matrix
  units, orbit sums, orbit basis for `centralizerAlg`, and its dimension formula.
* `k = 2, n = 4` examples verifying the 12-term expansion of `T^{(2,1)}_{(1,1)}`,
  `Module.finrank ℂ (centralizerAlg v 2) = 9`, `finrank_tensorCentralizerAlg_two_four`, and
  `finrank_centralizerAlg_two_four_lt_tensorCentralizerAlg`.

## Source correspondence

* `CommutativeTensorV91.tex`, lines 69--112 (`\label{gdiag}`, `\label{EndSnVtensor}`):
  `glTensorRep`, `permTensorRep`, `tensorCentralizerAlg`.
* `CommutativeTensorV91.tex`, lines 115--247: `CommTensorSquare`, `commTensorSquareEquivSymTwo`,
  `CommTensorPower`, `commTensorPowerEquivSym`, `boxBasis`, `finrank_symPower_eq_choose`,
  `placeAction`, `invariance_property`, `glRep`, `glBoxRep`, `permBoxRep`,
  `permBoxRep_ne_placeAction_two_two`.
* `CommutativeTensorV91.tex`, lines 258--567 (`\label{analogueJones}`, `\label{containmentlemma}`,
  `\label{2029405390191481P1M1A}`, `\label{Cbasis}`, `\label{T2111E}`,
  `\label{dimension9example}`): `endMatrix`, `mem_centralizerAlg_iff_endMatrix_eq_on_orbits`,
  `elemUnit`, `orbitSum`, `orbitSum_mem_centralizerAlg`, `span_orbitSum_eq_top`, `orbitBasis`,
  `finrank_centralizerAlg_eq_card_orbitClass`, `finrank_tensorCentralizerAlg_two_four`,
  `finrank_centralizerAlg_two_four_lt_tensorCentralizerAlg`, and the `k = 2, n = 4` examples.
-/

@[expose] public section

open scoped TensorProduct

namespace Papers.arxiv_2406_02478

/-! ### 1. Commutative tensor quotient and isomorphism with `Sym[ℂ]^k V` -/

section CommTensorQuotient

variable (V : Type*) [AddCommGroup V] [Module ℂ V]

/-- The subspace `R₂ / R₁` inside `V ⊗[ℂ] V` spanned by commutators `v ⊗ₜ w - w ⊗ₜ v`. -/
def commTensorRel : Submodule ℂ (V ⊗[ℂ] V) :=
  Submodule.span ℂ {t | ∃ v w : V, t = v ⊗ₜ[ℂ] w - w ⊗ₜ[ℂ] v}

/-- The freest commutative bilinear quotient `V ⊠ V := (V ⊗[ℂ] V) ⧸ commTensorRel V`. -/
abbrev CommTensorSquare : Type _ :=
  (V ⊗[ℂ] V) ⧸ commTensorRel V

variable {V}

/-- The canonical commutative bilinear pairing `v ⊠ w : CommTensorSquare V`. -/
def commBox (v w : V) : CommTensorSquare V :=
  (commTensorRel V).mkQ (v ⊗ₜ[ℂ] w)

/-- Commutativity of the pairing `commBox v w = commBox w v`. -/
theorem commBox_comm (v w : V) : commBox v w = commBox w v := by
  rw [commBox, commBox, ← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  exact Submodule.subset_span ⟨v, w, rfl⟩

/-- The pairing `commBox` bundled as a `ℂ`-bilinear map. -/
def commBoxBilin : V →ₗ[ℂ] V →ₗ[ℂ] CommTensorSquare V where
  toFun v := (commTensorRel V).mkQ.comp (TensorProduct.mk ℂ V V v)
  map_add' v₁ v₂ := by
    ext w
    simp [map_add]
  map_smul' c v := by
    ext w
    simp [map_smul]

/-- Evaluation of `commBoxBilin` agrees with `commBox`. -/
@[simp]
theorem commBoxBilin_apply (v w : V) : commBoxBilin v w = commBox v w :=
  rfl

private theorem commTensorRel_le_ker_lift {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] W) (hB : ∀ v w : V, B v w = B w v) :
    commTensorRel V ≤ LinearMap.ker (TensorProduct.lift B) := by
  rw [commTensorRel, Submodule.span_le]
  rintro _ ⟨v, w, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, TensorProduct.lift.tmul,
    TensorProduct.lift.tmul, hB v w, sub_self]

/-- Universal lift out of `CommTensorSquare V` for a symmetric `ℂ`-bilinear map. -/
def commTensorSquareLift {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] W) (hB : ∀ v w : V, B v w = B w v) :
    CommTensorSquare V →ₗ[ℂ] W :=
  (commTensorRel V).liftQ (TensorProduct.lift B) (by exact commTensorRel_le_ker_lift B hB)

/-- Evaluating `commTensorSquareLift` on `commBox v w` returns `B v w`. -/
@[simp]
theorem commTensorSquareLift_commBox {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : V →ₗ[ℂ] V →ₗ[ℂ] W) (hB : ∀ v w : V, B v w = B w v) (v w : V) :
    commTensorSquareLift B hB (commBox v w) = B v w := by
  simp [commTensorSquareLift, commBox]

/-- Extensionality for linear maps out of `CommTensorSquare V` on pure elements `commBox v w`. -/
theorem commTensorSquare_ext {W : Type*} [AddCommGroup W] [Module ℂ W]
    {f g : CommTensorSquare V →ₗ[ℂ] W} (h : ∀ v w : V, f (commBox v w) = g (commBox v w)) :
    f = g := by
  refine (commTensorRel V).quot_hom_ext f g fun t => ?_
  have hlin : f.comp (commTensorRel V).mkQ = g.comp (commTensorRel V).mkQ :=
    TensorProduct.ext' h
  exact LinearMap.congr_fun hlin t

/-- Submodule of symmetric `ℂ`-bilinear maps `V →ₗ[ℂ] V →ₗ[ℂ] W`. -/
def symmetricBilinSubmodule (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Submodule ℂ (V →ₗ[ℂ] V →ₗ[ℂ] W) where
  carrier := {B | ∀ v w : V, B v w = B w v}
  zero_mem' _ _ := rfl
  add_mem' h₁ h₂ v w := by simp [h₁ v w, h₂ v w]
  smul_mem' c B hB v w := by simp [hB v w]

/-- Pullback of a linear map out of `CommTensorSquare V` to a `ℂ`-bilinear map on `V`. -/
def postCompCommBoxBilin {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : CommTensorSquare V →ₗ[ℂ] W) : V →ₗ[ℂ] V →ₗ[ℂ] W where
  toFun v := f.comp (commBoxBilin v)
  map_add' v₁ v₂ := by
    ext w
    simp
  map_smul' c v := by
    ext w
    simp

/-- Universal `ℂ`-linear equivalence between symmetric bilinear maps `V →ₗ[ℂ] V →ₗ[ℂ] W` and
linear maps `CommTensorSquare V →ₗ[ℂ] W`. -/
def commTensorSquareLiftEquiv {W : Type*} [AddCommGroup W] [Module ℂ W] :
    symmetricBilinSubmodule (V := V) W ≃ₗ[ℂ] (CommTensorSquare V →ₗ[ℂ] W) where
  toFun B := commTensorSquareLift B.1 B.2
  invFun f :=
    ⟨postCompCommBoxBilin f, fun v w => by
      simp [postCompCommBoxBilin, commBox_comm]⟩
  left_inv B := by
    apply Subtype.ext
    ext v w
    exact commTensorSquareLift_commBox B.1 B.2 v w
  right_inv f := by
    apply commTensorSquare_ext
    intro v w
    simp [postCompCommBoxBilin]
  map_add' B₁ B₂ := commTensorSquare_ext fun v w => by
    have h1 := commTensorSquareLift_commBox B₁.1 B₁.2 v w
    have h2 := commTensorSquareLift_commBox B₂.1 B₂.2 v w
    have h12 := commTensorSquareLift_commBox (B₁ + B₂).1 (B₁ + B₂).2 v w
    change (commTensorSquareLift (B₁ + B₂).1 (B₁ + B₂).2) (commBox v w) =
      (commTensorSquareLift B₁.1 B₁.2) (commBox v w) +
        (commTensorSquareLift B₂.1 B₂.2) (commBox v w)
    rw [h12, h1, h2]; rfl
  map_smul' c B := commTensorSquare_ext fun v w => by
    have h := commTensorSquareLift_commBox B.1 B.2 v w
    have hc := commTensorSquareLift_commBox (c • B).1 (c • B).2 v w
    change (commTensorSquareLift (c • B).1 (c • B).2) (commBox v w) =
      c • (commTensorSquareLift B.1 B.2) (commBox v w)
    rw [hc, h]; rfl

/-- Applying `commTensorSquareLiftEquiv` to a symmetric bilinear map yields its lift out of
`CommTensorSquare V`. -/
@[simp]
theorem commTensorSquareLiftEquiv_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (B : symmetricBilinSubmodule (V := V) W) :
    commTensorSquareLiftEquiv B = commTensorSquareLift B.1 B.2 :=
  rfl

/-- Evaluating the inverse of `commTensorSquareLiftEquiv` at `v, w` yields `f (commBox v w)`. -/
@[simp]
theorem commTensorSquareLiftEquiv_symm_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : CommTensorSquare V →ₗ[ℂ] W) (v w : V) :
    (commTensorSquareLiftEquiv.symm f).1 v w = f (commBox v w) :=
  rfl

/-- Lifting the pullback `postCompCommBoxBilin f` along `commTensorSquareLift` recovers `f`. -/
@[simp]
theorem commTensorSquareLift_symm {W : Type*} [AddCommGroup W] [Module ℂ W]
    (f : CommTensorSquare V →ₗ[ℂ] W) :
    commTensorSquareLift (postCompCommBoxBilin f)
      (fun v w => by simp [postCompCommBoxBilin, commBox_comm]) = f :=
  commTensorSquareLiftEquiv.right_inv f

omit [AddCommGroup V] [Module ℂ V] in
private theorem vec2_update0 (v₁ v₂ w : V) :
    (![v₂, w] : Fin 2 → V) = Function.update ![v₁, w] 0 v₂ := by
  ext i; fin_cases i <;> rfl

omit [AddCommGroup V] [Module ℂ V] in
private theorem vec2_update1 (v w₁ w₂ : V) :
    (![v, w₂] : Fin 2 → V) = Function.update ![v, w₁] 1 w₂ := by
  ext i; fin_cases i <;> rfl

private theorem symTwoBilin_add_right (v w₁ w₂ : V) :
    (⨂ₛ[ℂ] i, ![v, w₁ + w₂] i) = (⨂ₛ[ℂ] i, ![v, w₁] i) + (⨂ₛ[ℂ] i, ![v, w₂] i) := by
  rw [vec2_update1 v w₁ (w₁ + w₂), (SymmetricPower.tprod ℂ).map_update_add,
    ← vec2_update1 v w₁ w₁, ← vec2_update1 v w₁ w₂]

private theorem symTwoBilin_smul_right (v : V) (c : ℂ) (w : V) :
    (⨂ₛ[ℂ] i, ![v, c • w] i) = c • (⨂ₛ[ℂ] i, ![v, w] i) := by
  rw [vec2_update1 v w (c • w), (SymmetricPower.tprod ℂ).map_update_smul, ← vec2_update1 v w w]
  rfl

private theorem symTwoBilin_add_left (v₁ v₂ w : V) :
    (⨂ₛ[ℂ] i, ![v₁ + v₂, w] i) = (⨂ₛ[ℂ] i, ![v₁, w] i) + (⨂ₛ[ℂ] i, ![v₂, w] i) := by
  rw [vec2_update0 v₁ (v₁ + v₂) w, (SymmetricPower.tprod ℂ).map_update_add,
    ← vec2_update0 v₁ v₁ w, ← vec2_update0 v₁ v₂ w]

private theorem symTwoBilin_smul_left (c : ℂ) (v w : V) :
    (⨂ₛ[ℂ] i, ![c • v, w] i) = c • (⨂ₛ[ℂ] i, ![v, w] i) := by
  rw [vec2_update0 v (c • v) w, (SymmetricPower.tprod ℂ).map_update_smul, ← vec2_update0 v v w]
  rfl

private theorem symTwoBilin_symm (v w : V) :
    (⨂ₛ[ℂ] i, ![v, w] i) = (⨂ₛ[ℂ] i, ![w, v] i) := by
  have h : (![w, v] : Fin 2 → V) = fun i => ![v, w] (Equiv.swap 0 1 i) := by
    ext i; fin_cases i <;> rfl
  rw [h, SymmetricPower.tprod_equiv]

private theorem commBoxMultilinear_domDomCongr (e : Equiv.Perm (Fin 2)) (m : Fin 2 → V) :
    commBox (m (e 0)) (m (e 1)) = commBox (m 0) (m 1) := by
  have h0 : e 0 = 0 ∨ e 0 = 1 := by omega
  have h1 : e 1 = 0 ∨ e 1 = 1 := by omega
  have hne : e 0 ≠ e 1 := e.injective.ne (by decide)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact False.elim (hne (h0.trans h1.symm))
  · rw [h0, h1]
  · rw [h0, h1, commBox_comm]
  · exact False.elim (hne (h0.trans h1.symm))

/-- Canonical `ℂ`-linear isomorphism between `CommTensorSquare V` (`V ⊠ V`) and `Sym[ℂ]^2 V`,
sending `commBox v w` to `⨂ₛ[ℂ] i, ![v, w] i`. -/
noncomputable def commTensorSquareEquivSymTwo : CommTensorSquare V ≃ₗ[ℂ] Sym[ℂ]^2 V :=
  let symTwoBilin : V →ₗ[ℂ] V →ₗ[ℂ] Sym[ℂ]^2 V :=
    { toFun := fun v =>
        { toFun := fun w => ⨂ₛ[ℂ] i, ![v, w] i
          map_add' := fun w₁ w₂ => by exact symTwoBilin_add_right v w₁ w₂
          map_smul' := fun c w => by exact symTwoBilin_smul_right v c w }
      map_add' := fun v₁ v₂ => by ext w; exact symTwoBilin_add_left v₁ v₂ w
      map_smul' := fun c v => by ext w; exact symTwoBilin_smul_left c v w }
  let commBoxMulti : MultilinearMap (RingHom.id ℂ) (fun _ : Fin 2 => V) (CommTensorSquare V) :=
    { toFun := fun m => commBox (m 0) (m 1)
      map_update_add' := fun m i x y => by
        classical
        fin_cases i
        · simp [commBox, TensorProduct.add_tmul]
        · simp [commBox, TensorProduct.tmul_add]
      map_update_smul' := fun {dec} m i c x => by
        obtain rfl : dec = instDecidableEqFin 2 := Subsingleton.elim _ _
        fin_cases i
        · simp only [Fin.zero_eta, Function.update_self,
            Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
          exact LinearMap.congr_fun (commBoxBilin.map_smul c x) (m 1)
        · simp only [Fin.mk_one, Function.update_self,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
          exact (commBoxBilin (m 0)).map_smul c x }
  LinearEquiv.ofLinearMap
    (commTensorSquareLift symTwoBilin (by exact symTwoBilin_symm))
    (SymmetricPower.lift commBoxMulti fun e => by ext m; exact commBoxMultilinear_domDomCongr e m)
    (SymmetricPower.ext fun m => by
      simp only [LinearMap.comp_apply, SymmetricPower.lift_tprod, commBoxMulti,
        MultilinearMap.coe_mk, commTensorSquareLift_commBox, LinearMap.id_apply]
      have hm : (![m 0, m 1] : Fin 2 → V) = m := by ext i; fin_cases i <;> rfl
      simp [symTwoBilin, hm])
    (commTensorSquare_ext fun v w => by simp [symTwoBilin, commBoxMulti])

/-- Forward action of `commTensorSquareEquivSymTwo` on `commBox v w`. -/
@[simp]
theorem commTensorSquareEquivSymTwo_commBox (v w : V) :
    commTensorSquareEquivSymTwo (commBox v w) = ⨂ₛ[ℂ] i, ![v, w] i :=
  rfl

/-- Inverse action of `commTensorSquareEquivSymTwo` on pure symmetric `2`-tensors. -/
@[simp]
theorem commTensorSquareEquivSymTwo_symm_tprod (m : Fin 2 → V) :
    (commTensorSquareEquivSymTwo (V := V)).symm (⨂ₛ[ℂ] i, m i) = commBox (m 0) (m 1) := by
  apply commTensorSquareEquivSymTwo.injective
  simp only [LinearEquiv.apply_symm_apply, commTensorSquareEquivSymTwo_commBox]
  congr 1
  ext i
  fin_cases i <;> rfl

end CommTensorQuotient

section CommTensorPowerQuotient

/-- The subspace inside `⨂[ℂ] (_ : Fin k), V` spanned by all factor-permutation differences
`(⨂ₜ i, f i) - ⨂ₜ i, f (σ i)`. -/
def commTensorPowerRel (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Submodule ℂ (⨂[ℂ] (_ : Fin k), V) :=
  Submodule.span ℂ
    {t | ∃ (f : Fin k → V) (σ : Equiv.Perm (Fin k)),
      t = (⨂ₜ[ℂ] i, f i) - ⨂ₜ[ℂ] i, f (σ i)}

/-- The `k`-fold commutative tensor quotient `V^{⊠ k}`. -/
abbrev CommTensorPower (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] : Type _ :=
  (⨂[ℂ] (_ : Fin k), V) ⧸ commTensorPowerRel k V

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem commTensorPowerRel_le_ker_mk (k : ℕ) :
    commTensorPowerRel k V ≤ LinearMap.ker (SymmetricPower.mk ℂ (Fin k) V) := by
  rw [commTensorPowerRel, Submodule.span_le]
  rintro _ ⟨f, σ, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, SymmetricPower.mk_tprod,
    SymmetricPower.mk_tprod, SymmetricPower.tprod_equiv σ f, sub_self]

private theorem commTensorPowerMultilinear_domDomCongr (k : ℕ) (e : Equiv.Perm (Fin k))
    (f : Fin k → V) :
    (((commTensorPowerRel k V).mkQ).compMultilinearMap (PiTensorProduct.tprod ℂ)).domDomCongr e
      f = ((commTensorPowerRel k V).mkQ).compMultilinearMap (PiTensorProduct.tprod ℂ) f := by
  simp only [MultilinearMap.domDomCongr_apply, LinearMap.compMultilinearMap_apply]
  rw [← sub_eq_zero, ← map_sub]
  refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  rw [← neg_sub]
  refine Submodule.neg_mem _ (Submodule.subset_span ⟨f, e, rfl⟩)

/-- Canonical `ℂ`-linear isomorphism between `CommTensorPower k V` and `Sym[ℂ]^k V`. -/
noncomputable def commTensorPowerEquivSym (k : ℕ) : CommTensorPower k V ≃ₗ[ℂ] Sym[ℂ]^k V :=
  LinearEquiv.ofLinearMap
    ((commTensorPowerRel k V).liftQ (SymmetricPower.mk ℂ (Fin k) V)
      (by exact commTensorPowerRel_le_ker_mk k))
    (SymmetricPower.lift
      (((commTensorPowerRel k V).mkQ).compMultilinearMap (PiTensorProduct.tprod ℂ))
      fun e => by ext f; exact commTensorPowerMultilinear_domDomCongr k e f)
    (SymmetricPower.ext fun f => by simp)
    ((commTensorPowerRel k V).quot_hom_ext _ _ fun t => by
      induction t using PiTensorProduct.induction_on with
      | smul_tprod r f => simp [map_smul]
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hx hy ⊢
        rw [Submodule.Quotient.mk_add, map_add, map_add, hx, hy])

/-- Forward action of `commTensorPowerEquivSym` on quotient classes of pure tensors. -/
@[simp]
theorem commTensorPowerEquivSym_mk (k : ℕ) (f : Fin k → V) :
    commTensorPowerEquivSym (V := V) k
        (Submodule.Quotient.mk (⨂ₜ[ℂ] i, f i) : CommTensorPower k V) =
      ⨂ₛ[ℂ] i, f i :=
  rfl

/-- Inverse action of `commTensorPowerEquivSym` on pure symmetric `k`-tensors. -/
@[simp]
theorem commTensorPowerEquivSym_symm_tprod (k : ℕ) (f : Fin k → V) :
    (commTensorPowerEquivSym (V := V) k).symm (⨂ₛ[ℂ] i, f i) =
      Submodule.Quotient.mk (⨂ₜ[ℂ] i, f i) :=
  (commTensorPowerEquivSym (V := V) k).symm_apply_eq.mpr rfl

end CommTensorPowerQuotient

/-! ### 2. Partition-indexed basis and dimension of `Sym[ℂ]^k V` -/

section BoxBasis

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The basis `{v_λ}` of `Sym[ℂ]^k V` indexed by `BoundedPartition k n`, induced by a basis
`v : Module.Basis (Fin n) ℂ V`. -/
noncomputable def boxBasis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Module.Basis (BoundedPartition k n) ℂ (Sym[ℂ]^k V) :=
  (v.symmetricPower k).reindex (boundedPartitionEquivSym k n).symm

/-- Evaluation of `boxBasis v k` at a bounded partition `lam`. -/
theorem boxBasis_apply {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam : BoundedPartition k n) :
    boxBasis v k lam = SymmetricPower.tprodOfSym ℂ v (boundedPartitionEquivSym k n lam) := by
  simp [boxBasis]

/-- Coordinates in `boxBasis v k` coincide with those in `v.symmetricPower k` via
`boundedPartitionEquivSym`. -/
theorem boxBasis_repr {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (x : Sym[ℂ]^k V) (lam : BoundedPartition k n) :
    (boxBasis v k).repr x lam = (v.symmetricPower k).repr x (boundedPartitionEquivSym k n lam) := by
  simp [boxBasis]

/-- A pure symmetric tensor of basis vectors indexed by `f : Fin k → Fin n` equals the
corresponding `boxBasis` vector. -/
theorem boxBasis_ofFn {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) (f : Fin k → Fin n) :
    (⨂ₛ[ℂ] i, v (f i)) = boxBasis v k ((boundedPartitionEquivSym k n).symm (Sym.ofFn f)) := by
  rw [boxBasis_apply, Equiv.apply_symm_apply, SymmetricPower.tprodOfSym_ofFn]

/-- The dimension of `Sym[ℂ]^k V` equals the number of bounded partitions `BoundedPartition k n`.
-/
theorem finrank_symPower_eq_card_boundedPartition {n : ℕ} (v : Module.Basis (Fin n) ℂ V)
    (k : ℕ) :
    Module.finrank ℂ (Sym[ℂ]^k V) = Fintype.card (BoundedPartition k n) :=
  Module.finrank_eq_card_basis (boxBasis v k)

/-- For `n > 0`, the dimension of `Sym[ℂ]^k V` equals `Nat.choose (n + k - 1) (n - 1)`. -/
theorem finrank_symPower_eq_choose {n : ℕ} (hn : 0 < n) (v : Module.Basis (Fin n) ℂ V)
    (k : ℕ) :
    Module.finrank ℂ (Sym[ℂ]^k V) = (n + k - 1).choose (n - 1) := by
  rw [finrank_symPower_eq_card_boundedPartition v k, card_boundedPartition_eq_choose k hn]

end BoxBasis

/-! ### 3. Place-permutation action of `S_k` and invariance property -/

section PlaceAction

/-- The place-permutation representation of `S_k` on `Sym[ℂ]^k V`, permuting tensor slots. -/
noncomputable def placeAction (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Representation ℂ (Equiv.Perm (Fin k)) (Sym[ℂ]^k V) where
  toFun σ := (SymmetricPower.reindex ℂ V σ).toLinearMap
  map_one' := by
    rw [SymmetricPower.reindex_perm_eq_refl]
    rfl
  map_mul' σ τ := by
    simp only [SymmetricPower.reindex_perm_eq_refl, LinearEquiv.refl_toLinearMap]
    rfl

/-- Action of `placeAction` on a pure symmetric tensor permutes its factor indices by `σ.symm`.
-/
theorem placeAction_apply_tprod (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (σ : Equiv.Perm (Fin k)) (w : Fin k → V) :
    placeAction k V σ (⨂ₛ[ℂ] i, w i) = ⨂ₛ[ℂ] i, w (σ.symm i) :=
  SymmetricPower.reindex_tprod ℂ V σ w

/-- Every permutation in `S_k` acts trivially on `Sym[ℂ]^k V`. -/
@[simp]
theorem placeAction_eq_one (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V]
    (σ : Equiv.Perm (Fin k)) :
    placeAction k V σ = 1 := by
  change (SymmetricPower.reindex ℂ V σ).toLinearMap = 1
  rw [SymmetricPower.reindex_perm_eq_refl]
  rfl

/-- Invariance property: every `ℂ`-linear endomorphism of `Sym[ℂ]^k V` centralizes the
place-permutation `S_k`-action (`End_{S_k}(V^{⊠ k}) = End(V^{⊠ k})`). -/
theorem invariance_property (k : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Subalgebra.centralizer ℂ (Set.range (placeAction k V)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨σ, rfl⟩
  simp

end PlaceAction

/-! ### 4. Diagonal `GL_n(ℂ)` and `S_n` actions on `Sym[ℂ]^k V` and `⨂[ℂ]^k V` -/

section GroupActions

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The natural representation of `GL_n(ℂ)` on `V` with respect to a basis `v`. -/
noncomputable def glRep {n : ℕ} (v : Module.Basis (Fin n) ℂ V) :
    Representation ℂ (GL (Fin n) ℂ) V where
  toFun g :=
    v.equivFun.symm.toLinearMap ∘ₗ
      (g : Matrix (Fin n) (Fin n) ℂ).mulVecLin ∘ₗ
      v.equivFun.toLinearMap
  map_one' := by
    ext x
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp only [mul_apply_eq_comp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Units.val_mul, Matrix.mulVecLin_mul, LinearEquiv.apply_symm_apply]

/-- Action of `glRep v g` on a basis vector `v i` expands in the `i`-th column of `g`. -/
theorem glRep_apply_basis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (g : GL (Fin n) ℂ)
    (i : Fin n) :
    glRep v g (v i) = ∑ j : Fin n, (g : Matrix (Fin n) (Fin n) ℂ) j i • v j := by
  have heq : v.equivFun (v i) = Pi.single i (1 : ℂ) := by
    ext j
    simp [Pi.single_apply, eq_comm]
  simp only [glRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, heq, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Module.Basis.equivFun_symm_apply, Matrix.col_apply]

/-- The diagonal `GL_n(ℂ)` representation on `Sym[ℂ]^k V`. -/
noncomputable def glBoxRep {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Representation ℂ (GL (Fin n) ℂ) (Sym[ℂ]^k V) :=
  (glRep v).symmetricPower k

/-- Action of `glBoxRep` on a pure symmetric tensor applies `glRep v g` to each factor. -/
@[simp]
theorem glBoxRep_apply_tprod {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (g : GL (Fin n) ℂ) (w : Fin k → V) :
    glBoxRep v k g (⨂ₛ[ℂ] i, w i) = ⨂ₛ[ℂ] i, glRep v g (w i) :=
  Representation.symmetricPower_apply_tprod (glRep v) k g w

/-- The diagonal `S_n` representation on `Sym[ℂ]^k V` obtained by restricting `glBoxRep` along
the permutation matrix embedding `TauCeti.permutationGL`. -/
noncomputable def permBoxRep {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) (Sym[ℂ]^k V) :=
  (glBoxRep v k).comp TauCeti.permutationGL

/-- Action of `permBoxRep` on a pure symmetric tensor applies the permutation matrix action of
`σ` to each factor. -/
@[simp]
theorem permBoxRep_apply_tprod {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (w : Fin k → V) :
    permBoxRep v k σ (⨂ₛ[ℂ] i, w i) = ⨂ₛ[ℂ] i, glRep v (TauCeti.permutationGL σ) (w i) :=
  glBoxRep_apply_tprod v k (TauCeti.permutationGL σ) w

/-- The permutation matrix `TauCeti.permutationGL σ` maps basis vector `v i` to `v (σ i)`. -/
theorem glRep_permutationGL_apply_basis {n : ℕ} (v : Module.Basis (Fin n) ℂ V)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    glRep v (TauCeti.permutationGL σ) (v i) = v (σ i) := by
  rw [glRep_apply_basis, TauCeti.permutationGL_coe]
  rw [Finset.sum_eq_single (σ i)]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  · intro j _ hj
    have hne : (Equiv.symm σ) j ≠ i := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hne]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Action of `permBoxRep v k σ` on a basis element `boxBasis v k lam` yields
`boxBasis v k (σ • lam)`. -/
theorem permBoxRep_apply_boxBasis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (lam : BoundedPartition k n) :
    permBoxRep v k σ (boxBasis v k lam) = boxBasis v k (σ • lam) := by
  obtain ⟨f, hf⟩ := Sym.ofFn_surjective (boundedPartitionEquivSym k n lam)
  rw [boxBasis_apply, ← hf, SymmetricPower.tprodOfSym_ofFn, permBoxRep_apply_tprod]
  simp_rw [glRep_permutationGL_apply_basis]
  rw [boxBasis_apply, BoundedPartition.boundedPartitionEquivSym_smul, ← hf, Sym.map_ofFn,
    SymmetricPower.tprodOfSym_ofFn]
  rfl

/-- For `n = 2, k = 2`, the `S_2`-action `permBoxRep` via permutation matrices is nontrivial,
whereas the place-permutation `S_2`-action `placeAction` is trivial. -/
theorem permBoxRep_ne_placeAction_two_two :
    permBoxRep (Pi.basisFun ℂ (Fin 2)) 2 ≠ placeAction 2 (Fin 2 → ℂ) := by
  intro h
  let v := Pi.basisFun ℂ (Fin 2)
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let p11 : BoundedPartition 2 2 :=
    BoundedPartition.ofList [1, 1] (by decide) (by decide)
  have h1 : permBoxRep v 2 σ (boxBasis v 2 p11) = boxBasis v 2 (σ • p11) :=
    permBoxRep_apply_boxBasis v 2 σ p11
  have h2 : permBoxRep v 2 σ (boxBasis v 2 p11) = boxBasis v 2 p11 := by
    rw [h, placeAction_eq_one, one_apply_eq_self]
  have heq : σ • p11 = p11 := (boxBasis v 2).injective (h1.symm.trans h2)
  have hmult := congrArg (fun p : BoundedPartition 2 2 => p.partMultFin 0) heq
  simp [p11, σ, BoundedPartition.partMultFin_smul_inv,
    BoundedPartition.ofList_partMultFin] at hmult

/-- The centralizer algebra `End_{S_n}(Sym[ℂ]^k V)` of endomorphisms commuting with the
diagonal `S_n`-action. -/
noncomputable def centralizerAlg {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Subalgebra ℂ (Module.End ℂ (Sym[ℂ]^k V)) :=
  Subalgebra.centralizer ℂ (Set.range (permBoxRep v k))

/-- Membership in `centralizerAlg v k` is equivalent to commuting with `permBoxRep v k σ` for
all `σ : Equiv.Perm (Fin n)`. -/
theorem mem_centralizerAlg_iff {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (B : Module.End ℂ (Sym[ℂ]^k V)) :
    B ∈ centralizerAlg v k ↔
      ∀ σ : Equiv.Perm (Fin n), B * permBoxRep v k σ = permBoxRep v k σ * B := by
  rw [centralizerAlg, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h σ; exact (h _ ⟨σ, rfl⟩).symm
  · rintro h _ ⟨σ, rfl⟩; exact (h σ).symm

/-- The diagonal `GL_n(ℂ)` representation on the tensor power `⨂[ℂ]^k V`. -/
noncomputable def glTensorRep {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Representation ℂ (GL (Fin n) ℂ) (⨂[ℂ]^k V) :=
  (glRep v).tensorPower k

/-- Action of `glTensorRep` on a pure tensor applies `glRep v g` to each factor. -/
@[simp]
theorem glTensorRep_apply_tprod {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (g : GL (Fin n) ℂ) (w : Fin k → V) :
    glTensorRep v k g (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (fun i => glRep v g (w i)) := by
  simp [glTensorRep]

/-- The diagonal `S_n` representation on `⨂[ℂ]^k V` obtained by restricting `glTensorRep` along
the permutation matrix embedding `TauCeti.permutationGL`. -/
noncomputable def permTensorRep {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Representation ℂ (Equiv.Perm (Fin n)) (⨂[ℂ]^k V) :=
  (glTensorRep v k).comp TauCeti.permutationGL

/-- Action of `permTensorRep` on a pure tensor applies the permutation matrix action of `σ` to
each factor. -/
@[simp]
theorem permTensorRep_apply_tprod {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (w : Fin k → V) :
    permTensorRep v k σ (PiTensorProduct.tprod ℂ w) =
      PiTensorProduct.tprod ℂ (fun i => glRep v (TauCeti.permutationGL σ) (w i)) :=
  glTensorRep_apply_tprod v k (TauCeti.permutationGL σ) w

/-- The tensor-power centralizer algebra `End_{S_n}(⨂[ℂ]^k V)` of endomorphisms commuting with
the diagonal `S_n`-action. -/
noncomputable def tensorCentralizerAlg {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Subalgebra ℂ (Module.End ℂ (⨂[ℂ]^k V)) :=
  Subalgebra.centralizer ℂ (Set.range (permTensorRep v k))

end GroupActions

/-! ### 5. Analogue of Jones' lemma -/

section JonesAnalogue

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Matrix of `B : Module.End ℂ (Sym[ℂ]^k V)` in the `boxBasis v k` basis, where
`endMatrix v k B mu lam` is the coefficient `B^λ_μ` of `v_μ` in `B(v_λ)`. -/
noncomputable def endMatrix {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (B : Module.End ℂ (Sym[ℂ]^k V)) :
    Matrix (BoundedPartition k n) (BoundedPartition k n) ℂ :=
  LinearMap.toMatrix (boxBasis v k) (boxBasis v k) B

/-- Matrix entry `endMatrix v k B mu lam` is the `mu`-coordinate of `B (boxBasis v k lam)`. -/
theorem endMatrix_apply {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (B : Module.End ℂ (Sym[ℂ]^k V)) (mu lam : BoundedPartition k n) :
    endMatrix v k B mu lam = (boxBasis v k).repr (B (boxBasis v k lam)) mu := by
  rw [endMatrix, LinearMap.toMatrix_apply]

/-- Basis expansion of `B (boxBasis v k lam)` in terms of `endMatrix v k B`. -/
theorem apply_boxBasis_eq_sum {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (B : Module.End ℂ (Sym[ℂ]^k V)) (lam : BoundedPartition k n) :
    B (boxBasis v k lam) =
      ∑ mu : BoundedPartition k n, endMatrix v k B mu lam • boxBasis v k mu := by
  conv_lhs => rw [← (boxBasis v k).sum_repr (B (boxBasis v k lam))]
  exact Finset.sum_congr rfl fun mu _ => by rw [endMatrix_apply]

private theorem repr_permBoxRep {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : Sym[ℂ]^k V) (mu : BoundedPartition k n) :
    (boxBasis v k).repr (permBoxRep v k σ x) (σ • mu) = (boxBasis v k).repr x mu := by
  let L₁ : Sym[ℂ]^k V →ₗ[ℂ] ℂ :=
    { toFun := fun y => (boxBasis v k).repr (permBoxRep v k σ y) (σ • mu)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  let L₂ : Sym[ℂ]^k V →ₗ[ℂ] ℂ :=
    { toFun := fun y => (boxBasis v k).repr y mu
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  suffices h : L₁ = L₂ from LinearMap.congr_fun h x
  refine (boxBasis v k).ext fun nu => ?_
  simp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, permBoxRep_apply_boxBasis,
    Module.Basis.repr_self, Finsupp.single_apply,
    show σ • nu = σ • mu ↔ nu = mu from (MulAction.injective σ).eq_iff]

/-- Analogue of Jones' lemma: an endomorphism `B` lies in `centralizerAlg v k` if and only if
its matrix entries `B^λ_μ` are invariant under the diagonal `S_n`-action. -/
theorem mem_centralizerAlg_iff_endMatrix_eq_on_orbits {n : ℕ} (v : Module.Basis (Fin n) ℂ V)
    (k : ℕ) (B : Module.End ℂ (Sym[ℂ]^k V)) :
    B ∈ centralizerAlg v k ↔
      ∀ (σ : Equiv.Perm (Fin n)) (lam mu : BoundedPartition k n),
        endMatrix v k B mu lam = endMatrix v k B (σ • mu) (σ • lam) := by
  rw [centralizerAlg, Subalgebra.mem_centralizer_iff]
  constructor
  · intro hB σ lam mu
    have happ := LinearMap.congr_fun (hB _ ⟨σ, rfl⟩) (boxBasis v k lam)
    simp only [mul_apply_eq_comp, permBoxRep_apply_boxBasis] at happ
    rw [endMatrix_apply, endMatrix_apply, ← happ, repr_permBoxRep]
  · rintro h _ ⟨σ, rfl⟩
    refine (boxBasis v k).ext fun lam => (boxBasis v k).ext_elem fun nu => ?_
    have hnu : σ • (σ⁻¹ • nu) = nu := smul_inv_smul σ nu
    rw [← hnu]
    simp only [mul_apply_eq_comp, permBoxRep_apply_boxBasis, repr_permBoxRep]
    rw [← endMatrix_apply, ← endMatrix_apply, h σ lam (σ⁻¹ • nu)]

end JonesAnalogue

/-! ### 6. Matrix units `E^λ_μ`, orbit sums `T^λ_μ`, and basis for `centralizerAlg` -/

section OrbitBasis

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Matrix unit `E^λ_μ` sending `v_λ` to `v_μ` and `v_ν` (`ν ≠ λ`) to `0`. -/
noncomputable def elemUnit {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu : BoundedPartition k n) : Module.End ℂ (Sym[ℂ]^k V) :=
  (boxBasis v k).constr ℂ fun nu => if nu = lam then boxBasis v k mu else 0

/-- Action of matrix unit `elemUnit v k lam mu` on `boxBasis v k nu`. -/
theorem elemUnit_apply_boxBasis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu nu : BoundedPartition k n) :
    elemUnit v k lam mu (boxBasis v k nu) = if nu = lam then boxBasis v k mu else 0 := by
  simp [elemUnit]

/-- Matrix unit `elemUnit v k lam mu` maps `boxBasis v k lam` to `boxBasis v k mu`. -/
@[simp]
theorem elemUnit_apply_boxBasis_self {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu : BoundedPartition k n) :
    elemUnit v k lam mu (boxBasis v k lam) = boxBasis v k mu := by
  simp [elemUnit_apply_boxBasis]

/-- Matrix unit `elemUnit v k lam mu` annihilates `boxBasis v k nu` whenever `nu ≠ lam`. -/
theorem elemUnit_apply_boxBasis_ne {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu nu : BoundedPartition k n) (hne : nu ≠ lam) :
    elemUnit v k lam mu (boxBasis v k nu) = 0 := by
  simp [elemUnit_apply_boxBasis, hne]

/-- Matrix entries of `elemUnit v k lam mu` in `boxBasis v k`. -/
@[simp]
theorem endMatrix_elemUnit {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu gam nu : BoundedPartition k n) :
    endMatrix v k (elemUnit v k lam mu) gam nu = if nu = lam ∧ gam = mu then 1 else 0 := by
  rw [endMatrix_apply, elemUnit_apply_boxBasis]
  by_cases hnu : nu = lam <;> by_cases hgam : gam = mu <;> simp [hnu, hgam]

/-- Expansion of any endomorphism of `Sym[ℂ]^k V` in the matrix-unit basis `elemUnit`. -/
theorem eq_sum_endMatrix_smul_elemUnit {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (B : Module.End ℂ (Sym[ℂ]^k V)) :
    B = ∑ nu : BoundedPartition k n, ∑ gam : BoundedPartition k n,
      endMatrix v k B gam nu • elemUnit v k nu gam := by
  refine (boxBasis v k).ext fun lam => (boxBasis v k).ext_elem fun mu => ?_
  rw [← endMatrix_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply']
  simp_rw [LinearMap.sum_apply, map_sum, Finset.sum_apply', LinearMap.smul_apply, map_smul,
    Finsupp.smul_apply, smul_eq_mul, ← endMatrix_apply, endMatrix_elemUnit, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_eq_single lam, Finset.sum_eq_single mu]
  · simp
  · intro g _ hg; simp [hg.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro nu _ hnu; simp [hnu.symm]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- The orbit sum `T^λ_μ = ∑_{(ν, γ) ∼ (λ, μ)} E^ν_γ`. -/
noncomputable def orbitSum {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu : BoundedPartition k n) : Module.End ℂ (Sym[ℂ]^k V) :=
  ∑ p ∈ Finset.univ.filter (fun p : BoundedPartition k n × BoundedPartition k n =>
    pairSim k n (lam, mu) p), elemUnit v k p.1 p.2

/-- Unfolding lemma for `orbitSum`. -/
theorem orbitSum_def {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu : BoundedPartition k n) :
    orbitSum v k lam mu =
      ∑ p ∈ Finset.univ.filter (fun p : BoundedPartition k n × BoundedPartition k n =>
        pairSim k n (lam, mu) p), elemUnit v k p.1 p.2 :=
  rfl

/-- Matrix entries of `orbitSum v k lam mu` indicate membership in the `S_n`-orbit of
`(lam, mu)`. -/
theorem endMatrix_orbitSum {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu gam nu : BoundedPartition k n) :
    endMatrix v k (orbitSum v k lam mu) gam nu =
      if pairSim k n (lam, mu) (nu, gam) then 1 else 0 := by
  rw [endMatrix_apply, orbitSum, LinearMap.sum_apply, map_sum, Finset.sum_apply']
  have hterm : ∀ p : BoundedPartition k n × BoundedPartition k n,
      (boxBasis v k).repr (elemUnit v k p.1 p.2 (boxBasis v k nu)) gam =
        if p = (nu, gam) then 1 else 0 := by
    intro p
    rw [← endMatrix_apply, endMatrix_elemUnit]
    by_cases hp : p = (nu, gam)
    · subst hp; simp
    · simp [hp, show ¬(nu = p.1 ∧ gam = p.2) from fun ⟨h1, h2⟩ => hp (Prod.ext h1.symm h2.symm)]
  simp_rw [hterm]
  by_cases hsim : pairSim k n (lam, mu) (nu, gam) <;> simp [hsim]

/-- Every orbit sum `orbitSum v k lam mu` lies in `centralizerAlg v k`. -/
theorem orbitSum_mem_centralizerAlg {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu : BoundedPartition k n) :
    orbitSum v k lam mu ∈ centralizerAlg v k := by
  rw [mem_centralizerAlg_iff_endMatrix_eq_on_orbits]
  intro σ nu gam
  simp only [endMatrix_orbitSum]
  have hstep : pairSim k n (σ • nu, σ • gam) (nu, gam) := ⟨σ, rfl, rfl⟩
  have hiff : pairSim k n (lam, mu) (nu, gam) ↔ pairSim k n (lam, mu) (σ • nu, σ • gam) :=
    ⟨fun h => (pairSim_equivalence k n).trans h ((pairSim_equivalence k n).symm hstep),
      fun h => (pairSim_equivalence k n).trans h hstep⟩
  simp [hiff]

/-- Orbit sums of `pairSim`-equivalent pairs coincide. -/
theorem orbitSum_eq_of_pairSim {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    {a b c d : BoundedPartition k n} (h : pairSim k n (a, b) (c, d)) :
    orbitSum v k a b = orbitSum v k c d := by
  simp only [orbitSum]
  congr 1; ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hp => (pairSim_equivalence k n).trans ((pairSim_equivalence k n).symm h) hp,
    fun hp => (pairSim_equivalence k n).trans h hp⟩

/-- The well-defined orbit-sum map `OrbitClass k n → centralizerAlg v k`. -/
noncomputable def orbitBasisFun {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    OrbitClass k n → centralizerAlg v k :=
  Quotient.lift
    (fun p : BoundedPartition k n × BoundedPartition k n =>
      ⟨orbitSum v k p.1 p.2, orbitSum_mem_centralizerAlg v k p.1 p.2⟩)
    (fun _ _ h => Subtype.ext (orbitSum_eq_of_pairSim v k h))

/-- Underlying endomorphism of `orbitBasisFun v k` on a quotient class is `orbitSum v k`. -/
@[simp]
theorem coe_orbitBasisFun_mk {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (lam mu : BoundedPartition k n) :
    ((orbitBasisFun v k (Quotient.mk (pairSimSetoid k n) (lam, mu)) :
      centralizerAlg v k) : Module.End ℂ (Sym[ℂ]^k V)) = orbitSum v k lam mu :=
  rfl

private theorem endMatrix_sum_orbitBasisFun {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (a : OrbitClass k n → ℂ) (p : BoundedPartition k n × BoundedPartition k n) :
    endMatrix v k ((∑ c : OrbitClass k n, a c • orbitBasisFun v k c :
        centralizerAlg v k) : Module.End ℂ (Sym[ℂ]^k V)) p.2 p.1 =
      a (Quotient.mk (pairSimSetoid k n) p) := by
  have hcoe : ((∑ c : OrbitClass k n, a c • orbitBasisFun v k c :
      centralizerAlg v k) : Module.End ℂ (Sym[ℂ]^k V)) =
      ∑ c : OrbitClass k n, a c • (orbitBasisFun v k c : Module.End ℂ (Sym[ℂ]^k V)) := by
    change (centralizerAlg v k).val (∑ c : OrbitClass k n, a c • orbitBasisFun v k c) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => map_smul _ _ _
  rw [hcoe, endMatrix_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply']
  simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Quotient.mk (pairSimSetoid k n) p)]
  · rw [coe_orbitBasisFun_mk, ← endMatrix_apply, endMatrix_orbitSum]
    simp [(pairSim_equivalence k n).refl p]
  · intro c' _ hne
    induction c' using Quotient.inductionOn with
    | h q =>
      rw [coe_orbitBasisFun_mk, ← endMatrix_apply, endMatrix_orbitSum]
      have hnsim : ¬pairSim k n (q.1, q.2) (p.1, p.2) := fun hsim => hne (Quotient.sound hsim)
      simp [hnsim]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Orbit sums span the centralizer algebra `centralizerAlg v k`. -/
theorem span_orbitSum_eq_top {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Submodule.span ℂ (Set.range (orbitBasisFun v k)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨B, hB⟩ _
  have hB' := (mem_centralizerAlg_iff_endMatrix_eq_on_orbits v k B).mp hB
  let coeff : OrbitClass k n → ℂ :=
    Quotient.lift (fun p : BoundedPartition k n × BoundedPartition k n => endMatrix v k B p.2 p.1)
      (fun p q ⟨σ, h1, h2⟩ => by rw [h1, h2]; exact (hB' σ q.1 q.2).symm)
  have hsum : (⟨B, hB⟩ : centralizerAlg v k) =
      ∑ c : OrbitClass k n, coeff c • orbitBasisFun v k c := by
    apply Subtype.ext
    refine (boxBasis v k).ext fun lam => (boxBasis v k).ext_elem fun mu => ?_
    rw [← endMatrix_apply, ← endMatrix_apply, endMatrix_sum_orbitBasisFun v k coeff (lam, mu)]
    rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- Orbit sums indexed by `OrbitClass k n` are `ℂ`-linearly independent. -/
theorem linearIndependent_orbitBasisFun {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    LinearIndependent ℂ (orbitBasisFun v k) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf c
  induction c using Quotient.inductionOn with
  | h p =>
    have hf1 := congrArg (fun x : centralizerAlg v k =>
      endMatrix v k (x : Module.End ℂ (Sym[ℂ]^k V)) p.2 p.1) hf
    have hzero : endMatrix v k ((0 : centralizerAlg v k) : Module.End ℂ (Sym[ℂ]^k V)) p.2 p.1 =
        0 := by
      simp [endMatrix]
    rw [endMatrix_sum_orbitBasisFun, hzero] at hf1
    exact hf1

/-- The orbit-sum basis `{T^C}` of the centralizer algebra `centralizerAlg v k`. -/
noncomputable def orbitBasis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Module.Basis (OrbitClass k n) ℂ (centralizerAlg v k) :=
  Module.Basis.mk (linearIndependent_orbitBasisFun v k) (span_orbitSum_eq_top v k).ge

/-- Evaluation of `orbitBasis v k` on an orbit class `c` returns `orbitBasisFun v k c`. -/
@[simp]
theorem orbitBasis_apply {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (c : OrbitClass k n) :
    orbitBasis v k c = orbitBasisFun v k c := by
  simp [orbitBasis]

/-- The dimension of `centralizerAlg v k` equals the number of orbit classes `OrbitClass k n`. -/
theorem finrank_centralizerAlg_eq_card_orbitClass {n : ℕ} (v : Module.Basis (Fin n) ℂ V)
    (k : ℕ) :
    Module.finrank ℂ (centralizerAlg v k) = Fintype.card (OrbitClass k n) :=
  Module.finrank_eq_card_basis (orbitBasis v k)

end OrbitBasis

/-! ### 7. Tensor-power centralizer `End_{S_n}(⨂[ℂ]^k V)` -/

section TensorCentralizer

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The tensor-power basis of `⨂[ℂ]^k V` indexed by `Fin k → Fin n`. -/
noncomputable def tensorBasis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Module.Basis (Fin k → Fin n) ℂ (⨂[ℂ]^k V) :=
  Basis.piTensorProduct (fun _ => v)

/-- Evaluation of `tensorBasis v k` at `f : Fin k → Fin n` yields `⨂ₜ[ℂ] i, v (f i)`. -/
theorem tensorBasis_apply {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f : Fin k → Fin n) :
    tensorBasis v k f = ⨂ₜ[ℂ] i, v (f i) := by
  simp [tensorBasis]

/-- Action of `permTensorRep v k σ` on `tensorBasis v k f` yields `tensorBasis v k (σ ∘ f)`. -/
theorem permTensorRep_apply_tensorBasis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (f : Fin k → Fin n) :
    permTensorRep v k σ (tensorBasis v k f) = tensorBasis v k (σ ∘ f) := by
  simp [tensorBasis, glRep_permutationGL_apply_basis, Function.comp_def]

/-- Matrix of `B : Module.End ℂ (⨂[ℂ]^k V)` in the `tensorBasis v k` basis. -/
noncomputable def tensorEndMatrix {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (B : Module.End ℂ (⨂[ℂ]^k V)) : Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ :=
  LinearMap.toMatrix (tensorBasis v k) (tensorBasis v k) B

/-- Matrix entry `tensorEndMatrix v k B g f` is the `g`-coordinate of `B (tensorBasis v k f)`. -/
theorem tensorEndMatrix_apply {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (B : Module.End ℂ (⨂[ℂ]^k V)) (g f : Fin k → Fin n) :
    tensorEndMatrix v k B g f = (tensorBasis v k).repr (B (tensorBasis v k f)) g := by
  rw [tensorEndMatrix, LinearMap.toMatrix_apply]

private theorem repr_permTensorRep {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (σ : Equiv.Perm (Fin n)) (x : ⨂[ℂ]^k V) (g : Fin k → Fin n) :
    (tensorBasis v k).repr (permTensorRep v k σ x) (σ ∘ g) = (tensorBasis v k).repr x g := by
  let L₁ : (⨂[ℂ]^k V) →ₗ[ℂ] ℂ :=
    { toFun := fun y => (tensorBasis v k).repr (permTensorRep v k σ y) (σ ∘ g)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  let L₂ : (⨂[ℂ]^k V) →ₗ[ℂ] ℂ :=
    { toFun := fun y => (tensorBasis v k).repr y g
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  suffices h : L₁ = L₂ from LinearMap.congr_fun h x
  refine (tensorBasis v k).ext fun h => ?_
  simp only [L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, permTensorRep_apply_tensorBasis,
    Module.Basis.repr_self, Finsupp.single_apply,
    show σ ∘ h = σ ∘ g ↔ h = g from
      ⟨fun hh => funext fun i => σ.injective (congrFun hh i), congrArg (σ ∘ ·)⟩]

/-- Jones' lemma for `⨂[ℂ]^k V`: `B` lies in `tensorCentralizerAlg v k` if and only if its
matrix entries in `tensorBasis v k` are constant on diagonal `S_n`-orbits. -/
theorem mem_tensorCentralizerAlg_iff_tensorEndMatrix_eq {n : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (k : ℕ) (B : Module.End ℂ (⨂[ℂ]^k V)) :
    B ∈ tensorCentralizerAlg v k ↔
      ∀ (σ : Equiv.Perm (Fin n)) (f g : Fin k → Fin n),
        tensorEndMatrix v k B g f = tensorEndMatrix v k B (σ ∘ g) (σ ∘ f) := by
  rw [tensorCentralizerAlg, Subalgebra.mem_centralizer_iff]
  constructor
  · intro hB σ f g
    have happ := LinearMap.congr_fun (hB _ ⟨σ, rfl⟩) (tensorBasis v k f)
    simp only [mul_apply_eq_comp, permTensorRep_apply_tensorBasis] at happ
    rw [tensorEndMatrix_apply, tensorEndMatrix_apply, ← happ, repr_permTensorRep]
  · rintro h _ ⟨σ, rfl⟩
    refine (tensorBasis v k).ext fun f => (tensorBasis v k).ext_elem fun u => ?_
    have hu : σ ∘ (σ.symm ∘ u) = u := by ext i; simp
    rw [← hu]
    simp only [mul_apply_eq_comp, permTensorRep_apply_tensorBasis, repr_permTensorRep]
    rw [← tensorEndMatrix_apply, ← tensorEndMatrix_apply, h σ f (σ.symm ∘ u)]

/-- Matrix unit on `⨂[ℂ]^k V` sending `tensorBasis v k f` to `tensorBasis v k g` and all other
basis vectors to `0`. -/
noncomputable def tensorElemUnit {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g : Fin k → Fin n) : Module.End ℂ (⨂[ℂ]^k V) :=
  (tensorBasis v k).constr ℂ fun h => if h = f then tensorBasis v k g else 0

/-- Action of matrix unit `tensorElemUnit v k f g` on `tensorBasis v k h`. -/
theorem tensorElemUnit_apply_tensorBasis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g h : Fin k → Fin n) :
    tensorElemUnit v k f g (tensorBasis v k h) = if h = f then tensorBasis v k g else 0 := by
  simp [tensorElemUnit]

/-- Matrix unit `tensorElemUnit v k f g` maps `tensorBasis v k f` to `tensorBasis v k g`. -/
@[simp]
theorem tensorElemUnit_apply_tensorBasis_self {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g : Fin k → Fin n) :
    tensorElemUnit v k f g (tensorBasis v k f) = tensorBasis v k g := by
  simp [tensorElemUnit_apply_tensorBasis]

/-- Matrix unit `tensorElemUnit v k f g` annihilates `tensorBasis v k h` whenever `h ≠ f`. -/
theorem tensorElemUnit_apply_tensorBasis_ne {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g h : Fin k → Fin n) (hne : h ≠ f) :
    tensorElemUnit v k f g (tensorBasis v k h) = 0 := by
  simp [tensorElemUnit_apply_tensorBasis, hne]

/-- Matrix entries of `tensorElemUnit v k f g` in `tensorBasis v k`. -/
@[simp]
theorem tensorEndMatrix_tensorElemUnit {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g u h : Fin k → Fin n) :
    tensorEndMatrix v k (tensorElemUnit v k f g) u h = if h = f ∧ u = g then 1 else 0 := by
  rw [tensorEndMatrix_apply, tensorElemUnit_apply_tensorBasis]
  by_cases hhf : h = f <;> by_cases hug : u = g <;> simp [hhf, hug]

/-- Diagonal `S_n`-orbit equivalence relation on pairs of index tuples in `Fin k → Fin n`. -/
def tensorPairSim (k n : ℕ) (p q : (Fin k → Fin n) × (Fin k → Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), p.1 = σ ∘ q.1 ∧ p.2 = σ ∘ q.2

/-- Unfolding lemma for `tensorPairSim`. -/
theorem tensorPairSim_def (k n : ℕ) (p q : (Fin k → Fin n) × (Fin k → Fin n)) :
    tensorPairSim k n p q ↔ ∃ σ : Equiv.Perm (Fin n), p.1 = σ ∘ q.1 ∧ p.2 = σ ∘ q.2 :=
  Iff.rfl

/-- `tensorPairSim k n` is an equivalence relation. -/
theorem tensorPairSim_equivalence (k n : ℕ) : Equivalence (tensorPairSim k n) where
  refl p := ⟨1, rfl, rfl⟩
  symm := by rintro p q ⟨σ, h₁, h₂⟩; exact ⟨σ⁻¹, by ext i; simp [h₁], by ext i; simp [h₂]⟩
  trans := by
    rintro p q r ⟨σ, h₁, h₂⟩ ⟨τ, k₁, k₂⟩
    exact ⟨σ * τ, by ext i; simp [h₁, k₁], by ext i; simp [h₂, k₂]⟩

/-- The `Setoid` on `(Fin k → Fin n) × (Fin k → Fin n)` induced by `tensorPairSim`. -/
def tensorPairSimSetoid (k n : ℕ) : Setoid ((Fin k → Fin n) × (Fin k → Fin n)) where
  r := tensorPairSim k n
  iseqv := tensorPairSim_equivalence k n

/-- Orbit classes of pairs of `k`-tuples in `Fin n` under the diagonal `S_n`-action. -/
abbrev TensorOrbitClass (k n : ℕ) : Type := Quotient (tensorPairSimSetoid k n)

/-- Decidability of `tensorPairSim k n`. -/
noncomputable instance instDecidableRelTensorPairSim (k n : ℕ) :
    DecidableRel (tensorPairSim k n) :=
  Classical.decRel _

/-- `TensorOrbitClass k n` is finite as a quotient of a finite type. -/
noncomputable instance instFintypeTensorOrbitClass (k n : ℕ) :
    Fintype (TensorOrbitClass k n) :=
  @Quotient.fintype _ _ (tensorPairSimSetoid k n) (instDecidableRelTensorPairSim k n)

/-- The orbit sum `∑_{q ∼ (f, g)} E^q` of matrix units on `⨂[ℂ]^k V`. -/
noncomputable def tensorOrbitSum {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g : Fin k → Fin n) : Module.End ℂ (⨂[ℂ]^k V) :=
  ∑ p ∈ Finset.univ.filter (fun p : (Fin k → Fin n) × (Fin k → Fin n) =>
    tensorPairSim k n (f, g) p), tensorElemUnit v k p.1 p.2

/-- Unfolding lemma for `tensorOrbitSum`. -/
theorem tensorOrbitSum_def {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g : Fin k → Fin n) :
    tensorOrbitSum v k f g =
      ∑ p ∈ Finset.univ.filter (fun p : (Fin k → Fin n) × (Fin k → Fin n) =>
        tensorPairSim k n (f, g) p), tensorElemUnit v k p.1 p.2 :=
  rfl

/-- Matrix entries of `tensorOrbitSum v k f g` indicate `tensorPairSim`-orbit membership. -/
theorem tensorEndMatrix_tensorOrbitSum {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g u h : Fin k → Fin n) :
    tensorEndMatrix v k (tensorOrbitSum v k f g) u h =
      if tensorPairSim k n (f, g) (h, u) then 1 else 0 := by
  rw [tensorEndMatrix_apply, tensorOrbitSum, LinearMap.sum_apply, map_sum, Finset.sum_apply']
  have hterm (p : (Fin k → Fin n) × (Fin k → Fin n)) : (tensorBasis v k).repr
      (tensorElemUnit v k p.1 p.2 (tensorBasis v k h)) u = if p = (h, u) then 1 else 0 := by
    rw [← tensorEndMatrix_apply, tensorEndMatrix_tensorElemUnit]
    by_cases hp : p = (h, u)
    · subst hp; simp
    · simp [hp, show ¬(h = p.1 ∧ u = p.2) from fun ⟨h1, h2⟩ => hp (Prod.ext h1.symm h2.symm)]
  simp_rw [hterm]
  by_cases hsim : tensorPairSim k n (f, g) (h, u) <;> simp [hsim]

/-- Every `tensorOrbitSum v k f g` lies in `tensorCentralizerAlg v k`. -/
theorem tensorOrbitSum_mem_tensorCentralizerAlg {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (f g : Fin k → Fin n) :
    tensorOrbitSum v k f g ∈ tensorCentralizerAlg v k := by
  rw [mem_tensorCentralizerAlg_iff_tensorEndMatrix_eq]
  intro σ h u; simp only [tensorEndMatrix_tensorOrbitSum]
  have hs : tensorPairSim k n (σ ∘ h, σ ∘ u) (h, u) := ⟨σ, rfl, rfl⟩
  have hiff : tensorPairSim k n (f, g) (h, u) ↔ tensorPairSim k n (f, g) (σ ∘ h, σ ∘ u) :=
    ⟨fun hp => (tensorPairSim_equivalence k n).trans hp ((tensorPairSim_equivalence k n).symm hs),
      fun hp => (tensorPairSim_equivalence k n).trans hp hs⟩
  simp [hiff]

/-- Orbit sums of `tensorPairSim`-equivalent pairs coincide. -/
theorem tensorOrbitSum_eq_of_sim {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    {p q : (Fin k → Fin n) × (Fin k → Fin n)} (h : tensorPairSim k n p q) :
    tensorOrbitSum v k p.1 p.2 = tensorOrbitSum v k q.1 q.2 := by
  simp only [tensorOrbitSum]; congr 1; ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hr => (tensorPairSim_equivalence k n).trans
      ((tensorPairSim_equivalence k n).symm h) hr,
    fun hr => (tensorPairSim_equivalence k n).trans h hr⟩

/-- The well-defined orbit-sum map `TensorOrbitClass k n → tensorCentralizerAlg v k`. -/
noncomputable def tensorOrbitBasisFun {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    TensorOrbitClass k n → tensorCentralizerAlg v k :=
  Quotient.lift
    (fun p : (Fin k → Fin n) × (Fin k → Fin n) =>
      ⟨tensorOrbitSum v k p.1 p.2, tensorOrbitSum_mem_tensorCentralizerAlg v k p.1 p.2⟩)
    (fun _ _ h => Subtype.ext (tensorOrbitSum_eq_of_sim v k h))

/-- Underlying endomorphism of `tensorOrbitBasisFun v k` on a quotient class is
`tensorOrbitSum v k`. -/
@[simp]
theorem coe_tensorOrbitBasisFun_mk {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (p : (Fin k → Fin n) × (Fin k → Fin n)) :
    ((tensorOrbitBasisFun v k (Quotient.mk (tensorPairSimSetoid k n) p) :
      tensorCentralizerAlg v k) : Module.End ℂ (⨂[ℂ]^k V)) = tensorOrbitSum v k p.1 p.2 := rfl

private theorem tensorEndMatrix_sum_tensorOrbitBasisFun {n : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (k : ℕ) (a : TensorOrbitClass k n → ℂ)
    (p : (Fin k → Fin n) × (Fin k → Fin n)) :
    tensorEndMatrix v k ((∑ c : TensorOrbitClass k n, a c • tensorOrbitBasisFun v k c :
        tensorCentralizerAlg v k) : Module.End ℂ (⨂[ℂ]^k V)) p.2 p.1 =
      a (Quotient.mk (tensorPairSimSetoid k n) p) := by
  have hcoe : ((∑ c : TensorOrbitClass k n, a c • tensorOrbitBasisFun v k c :
      tensorCentralizerAlg v k) : Module.End ℂ (⨂[ℂ]^k V)) =
      ∑ c : TensorOrbitClass k n, a c • (tensorOrbitBasisFun v k c : Module.End ℂ (⨂[ℂ]^k V)) := by
    change (tensorCentralizerAlg v k).val
      (∑ c : TensorOrbitClass k n, a c • tensorOrbitBasisFun v k c) = _
    rw [map_sum]; refine Finset.sum_congr rfl fun c _ => map_smul _ _ _
  rw [hcoe, tensorEndMatrix_apply, LinearMap.sum_apply, map_sum, Finset.sum_apply']
  simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (Quotient.mk (tensorPairSimSetoid k n) p)]
  · rw [coe_tensorOrbitBasisFun_mk, ← tensorEndMatrix_apply, tensorEndMatrix_tensorOrbitSum]
    simp [(tensorPairSim_equivalence k n).refl p]
  · intro c' _ hne; induction c' using Quotient.inductionOn with
    | h q =>
      rw [coe_tensorOrbitBasisFun_mk, ← tensorEndMatrix_apply, tensorEndMatrix_tensorOrbitSum]
      simp [show ¬tensorPairSim k n q p from fun hs => hne (Quotient.sound hs)]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Orbit sums span `tensorCentralizerAlg v k`. -/
theorem span_tensorOrbitSum_eq_top {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Submodule.span ℂ (Set.range (tensorOrbitBasisFun v k)) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨B, hB⟩ _
  have hB' := (mem_tensorCentralizerAlg_iff_tensorEndMatrix_eq v k B).mp hB
  let coeff : TensorOrbitClass k n → ℂ :=
    Quotient.lift (fun p : (Fin k → Fin n) × (Fin k → Fin n) => tensorEndMatrix v k B p.2 p.1)
      (fun p q ⟨σ, h1, h2⟩ => by rw [h1, h2]; exact (hB' σ q.1 q.2).symm)
  have hsum : (⟨B, hB⟩ : tensorCentralizerAlg v k) =
      ∑ c : TensorOrbitClass k n, coeff c • tensorOrbitBasisFun v k c := by
    apply Subtype.ext
    refine (tensorBasis v k).ext fun f => (tensorBasis v k).ext_elem fun g => ?_
    rw [← tensorEndMatrix_apply, ← tensorEndMatrix_apply,
      tensorEndMatrix_sum_tensorOrbitBasisFun v k coeff (f, g)]
    rfl
  rw [hsum]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

/-- Orbit sums indexed by `TensorOrbitClass k n` are `ℂ`-linearly independent. -/
theorem linearIndependent_tensorOrbitBasisFun {n : ℕ} (v : Module.Basis (Fin n) ℂ V)
    (k : ℕ) : LinearIndependent ℂ (tensorOrbitBasisFun v k) := by
  rw [Fintype.linearIndependent_iff]; intro f hf c
  induction c using Quotient.inductionOn with
  | h p =>
    have hf1 := congrArg (fun x : tensorCentralizerAlg v k =>
      tensorEndMatrix v k (x : Module.End ℂ (⨂[ℂ]^k V)) p.2 p.1) hf
    have hzero : tensorEndMatrix v k
        ((0 : tensorCentralizerAlg v k) : Module.End ℂ (⨂[ℂ]^k V)) p.2 p.1 = 0 := by
      simp [tensorEndMatrix]
    rw [tensorEndMatrix_sum_tensorOrbitBasisFun, hzero] at hf1
    exact hf1

/-- The orbit-sum basis of `tensorCentralizerAlg v k` indexed by `TensorOrbitClass k n`. -/
noncomputable def tensorOrbitBasis {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Module.Basis (TensorOrbitClass k n) ℂ (tensorCentralizerAlg v k) :=
  Module.Basis.mk (linearIndependent_tensorOrbitBasisFun v k) (span_tensorOrbitSum_eq_top v k).ge

/-- Evaluation of `tensorOrbitBasis v k` on an orbit class `c` returns `tensorOrbitBasisFun v k c`.
-/
@[simp]
theorem tensorOrbitBasis_apply {n : ℕ} (v : Module.Basis (Fin n) ℂ V) (k : ℕ)
    (c : TensorOrbitClass k n) :
    tensorOrbitBasis v k c = tensorOrbitBasisFun v k c := by
  simp [tensorOrbitBasis]

/-- The dimension of `tensorCentralizerAlg v k` equals `Fintype.card (TensorOrbitClass k n)`. -/
theorem finrank_tensorCentralizerAlg_eq_card_tensorOrbitClass {n : ℕ}
    (v : Module.Basis (Fin n) ℂ V) (k : ℕ) :
    Module.finrank ℂ (tensorCentralizerAlg v k) = Fintype.card (TensorOrbitClass k n) :=
  Module.finrank_eq_card_basis (tensorOrbitBasis v k)

end TensorCentralizer

/-! ### 8. Examples for `k = 2, n = 4` -/

section ExampleK2N4

/-- The bounded partition `(1, 1)` for `k = 2, n = 4`. -/
def p11 : BoundedPartition 2 4 := BoundedPartition.ofList [1, 1] (by decide) (by decide)

/-- The bounded partition `(2, 1)` for `k = 2, n = 4`. -/
def p21 : BoundedPartition 2 4 := BoundedPartition.ofList [2, 1] (by decide) (by decide)

/-- The bounded partition `(2, 2)` for `k = 2, n = 4`. -/
def p22 : BoundedPartition 2 4 := BoundedPartition.ofList [2, 2] (by decide) (by decide)

/-- The bounded partition `(3, 1)` for `k = 2, n = 4`. -/
def p31 : BoundedPartition 2 4 := BoundedPartition.ofList [3, 1] (by decide) (by decide)

/-- The bounded partition `(3, 2)` for `k = 2, n = 4`. -/
def p32 : BoundedPartition 2 4 := BoundedPartition.ofList [3, 2] (by decide) (by decide)

/-- The bounded partition `(3, 3)` for `k = 2, n = 4`. -/
def p33 : BoundedPartition 2 4 := BoundedPartition.ofList [3, 3] (by decide) (by decide)

/-- The bounded partition `(4, 1)` for `k = 2, n = 4`. -/
def p41 : BoundedPartition 2 4 := BoundedPartition.ofList [4, 1] (by decide) (by decide)

/-- The bounded partition `(4, 2)` for `k = 2, n = 4`. -/
def p42 : BoundedPartition 2 4 := BoundedPartition.ofList [4, 2] (by decide) (by decide)

/-- The bounded partition `(4, 3)` for `k = 2, n = 4`. -/
def p43 : BoundedPartition 2 4 := BoundedPartition.ofList [4, 3] (by decide) (by decide)

/-- The bounded partition `(4, 4)` for `k = 2, n = 4`. -/
def p44 : BoundedPartition 2 4 := BoundedPartition.ofList [4, 4] (by decide) (by decide)

private def listOfFin10 : Fin 10 → List ℕ :=
  ![[1, 1], [2, 1], [2, 2], [3, 1], [3, 2], [3, 3], [4, 1], [4, 2], [4, 3], [4, 4]]

/-- Enumeration of the 10 bounded partitions in `BoundedPartition 2 4`. -/
def allParts24 : Fin 10 → BoundedPartition 2 4 :=
  ![p11, p21, p22, p31, p32, p33, p41, p42, p43, p44]

private theorem allParts24_parts (i : Fin 10) :
    (allParts24 i).partition.parts = (listOfFin10 i : Multiset ℕ) := by fin_cases i <;> rfl

private theorem allParts24_partMultFin (i : Fin 10) (r : Fin 4) :
    (allParts24 i).partMultFin r = (listOfFin10 i).count (r.1 + 1) := by
  fin_cases i <;> exact BoundedPartition.ofList_partMultFin _ (by decide) (by decide) r

private theorem allParts24_injective : Function.Injective allParts24 := by
  intro i j hij
  have hp := congrArg (fun p : BoundedPartition 2 4 => p.partition.parts) hij
  rw [allParts24_parts, allParts24_parts, Multiset.coe_eq_coe] at hp
  exact (by decide : ∀ a b : Fin 10, (listOfFin10 a).Perm (listOfFin10 b) → a = b) i j hp

private theorem allParts24_surjective : Function.Surjective allParts24 := by
  have hc : Fintype.card (BoundedPartition 2 4) = 10 := by
    rw [card_boundedPartition_eq_choose 2 (by decide)]; decide
  exact ((Fintype.bijective_iff_injective_and_card allParts24).mpr
    ⟨allParts24_injective, by simp [hc]⟩).surjective

private def omList (ij : Fin 10 × Fin 10) : List (ℕ × ℕ) :=
  (List.finRange 4).map fun r : Fin 4 =>
    ((listOfFin10 ij.1).count (r.1 + 1), (listOfFin10 ij.2).count (r.1 + 1))

private theorem orbitMultiset_allParts24 (i j : Fin 10) :
    orbitMultiset (allParts24 i, allParts24 j) = (omList (i, j) : Multiset (ℕ × ℕ)) := by
  rw [orbitMultiset_eq_coe_ofFn, Sym.coe_ofFn, omList, List.ofFn_eq_map]
  congr 1; refine List.map_congr_left fun r _ => ?_
  rw [allParts24_partMultFin, allParts24_partMultFin]

private theorem pairSim_allParts24_iff (i j k l : Fin 10) :
    pairSim 2 4 (allParts24 i, allParts24 j) (allParts24 k, allParts24 l) ↔
      (omList (i, j)).Perm (omList (k, l)) := by
  rw [pairSim_iff_orbitMultiset_eq, orbitMultiset_allParts24, orbitMultiset_allParts24,
    Multiset.coe_eq_coe]

private def pair2111Idx : List (Fin 10 × Fin 10) :=
  [(1, 0), (3, 0), (6, 0), (4, 2), (7, 2), (1, 2),
   (3, 5), (4, 5), (8, 5), (6, 9), (7, 9), (8, 9)]

private theorem pair2111Idx_nodup : pair2111Idx.Nodup := by decide

private theorem filter_pairSim_p21_p11 :
    Finset.univ.filter (fun p : BoundedPartition 2 4 × BoundedPartition 2 4 =>
      pairSim 2 4 (p21, p11) p) =
      (pair2111Idx.map fun ij => (allParts24 ij.1, allParts24 ij.2)).toFinset := by
  ext ⟨a, b⟩
  obtain ⟨i, rfl⟩ := allParts24_surjective a; obtain ⟨j, rfl⟩ := allParts24_surjective b
  have hp21 : p21 = allParts24 1 := rfl; have hp11 : p11 = allParts24 0 := rfl
  rw [hp21, hp11]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_map,
    pairSim_allParts24_iff]
  constructor
  · intro hp
    exact ⟨(i, j), (by decide : ∀ i j : Fin 10,
      (omList (1, 0)).Perm (omList (i, j)) → (i, j) ∈ pair2111Idx) i j hp, rfl⟩
  · rintro ⟨⟨k, l⟩, hmem, heq⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hi := allParts24_injective h1; have hj := allParts24_injective h2
    subst hi; subst hj
    exact (by decide : ∀ ij ∈ pair2111Idx, (omList (1, 0)).Perm (omList ij)) (k, l) hmem

/-- The 12-term matrix-unit expansion of the orbit sum `orbitSum v 2 p21 p11` for `n = 4`. -/
theorem orbitSum_p21_p11_eq_sum :
    let v := Pi.basisFun ℂ (Fin 4)
    orbitSum v 2 p21 p11 =
      elemUnit v 2 p21 p11 + elemUnit v 2 p31 p11 + elemUnit v 2 p41 p11 +
      elemUnit v 2 p32 p22 + elemUnit v 2 p42 p22 + elemUnit v 2 p21 p22 +
      elemUnit v 2 p31 p33 + elemUnit v 2 p32 p33 + elemUnit v 2 p43 p33 +
      elemUnit v 2 p41 p44 + elemUnit v 2 p42 p44 + elemUnit v 2 p43 p44 := by
  intro v; rw [orbitSum, filter_pairSim_p21_p11]
  have hinj : Function.Injective
      (fun ij : Fin 10 × Fin 10 => (allParts24 ij.1, allParts24 ij.2)) := by
    intro ⟨a, b⟩ ⟨c, d⟩ h; obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (allParts24_injective h1) (allParts24_injective h2)
  rw [List.sum_toFinset _ (pair2111Idx_nodup.map hinj), List.map_map]
  simp [pair2111Idx, allParts24, add_assoc]

/-- `orbitSum v 2 p21 p11` equals `orbitSum v 2 p31 p11`. -/
theorem orbitSum_p21_p11_eq_p31_p11 :
    let v := Pi.basisFun ℂ (Fin 4)
    orbitSum v 2 p21 p11 = orbitSum v 2 p31 p11 :=
  orbitSum_eq_of_pairSim _ 2 ((pairSim_allParts24_iff 1 0 3 0).mpr (by decide))

/-- `orbitSum v 2 p21 p11` equals `orbitSum v 2 p41 p11`. -/
theorem orbitSum_p21_p11_eq_p41_p11 :
    let v := Pi.basisFun ℂ (Fin 4)
    orbitSum v 2 p21 p11 = orbitSum v 2 p41 p11 :=
  orbitSum_eq_of_pairSim _ 2 ((pairSim_allParts24_iff 1 0 6 0).mpr (by decide))

/-- `orbitSum v 2 p21 p11` equals `orbitSum v 2 p21 p22`. -/
theorem orbitSum_p21_p11_eq_p21_p22 :
    let v := Pi.basisFun ℂ (Fin 4)
    orbitSum v 2 p21 p11 = orbitSum v 2 p21 p22 :=
  orbitSum_eq_of_pairSim _ 2 ((pairSim_allParts24_iff 1 0 1 2).mpr (by decide))

/-- Index pairs for the 9 representative orbit classes of `k = 2, n = 4`. -/
def rep9Idx : Fin 9 → Fin 10 × Fin 10 :=
  ![(1, 8), (0, 4), (1, 3), (4, 0), (0, 2), (1, 1), (0, 1), (1, 0), (0, 0)]

/-- The 9 representative orbit classes for `k = 2, n = 4`. -/
def rep9OrbitClass : Fin 9 → OrbitClass 2 4 := fun r =>
  Quotient.mk (pairSimSetoid 2 4) (allParts24 (rep9Idx r).1, allParts24 (rep9Idx r).2)

/-- The 9-element parameterization `rep9OrbitClass` is a bijection onto `OrbitClass 2 4`. -/
theorem rep9OrbitClass_bijective : Function.Bijective rep9OrbitClass := by
  constructor
  · intro r₁ r₂ hr
    have hsim : pairSim 2 4 (allParts24 (rep9Idx r₁).1, allParts24 (rep9Idx r₁).2)
        (allParts24 (rep9Idx r₂).1, allParts24 (rep9Idx r₂).2) := Quotient.exact hr
    rw [pairSim_allParts24_iff] at hsim
    exact (by decide : ∀ a b : Fin 9, (omList (rep9Idx a)).Perm (omList (rep9Idx b)) → a = b)
      r₁ r₂ hsim
  · intro c; induction c using Quotient.inductionOn with
    | h p =>
      rcases p with ⟨a, b⟩
      obtain ⟨i, rfl⟩ := allParts24_surjective a; obtain ⟨j, rfl⟩ := allParts24_surjective b
      obtain ⟨r, hr⟩ := (by decide :
        ∀ i j : Fin 10, ∃ r : Fin 9, (omList (rep9Idx r)).Perm (omList (i, j))) i j
      exact ⟨r, Quotient.sound ((pairSim_allParts24_iff (rep9Idx r).1 (rep9Idx r).2 i j).mpr hr)⟩

/-- The number of `S_4`-orbit classes of pairs in `BoundedPartition 2 4` is `9`. -/
theorem card_orbitClass_two_four : Fintype.card (OrbitClass 2 4) = 9 := by
  rw [← Fintype.card_fin 9]
  exact Fintype.card_congr (Equiv.ofBijective rep9OrbitClass rep9OrbitClass_bijective).symm

/-- For `k = 2, n = 4`, the centralizer `centralizerAlg` has dimension `9`. -/
theorem finrank_centralizerAlg_two_four :
    Module.finrank ℂ (centralizerAlg (Pi.basisFun ℂ (Fin 4)) 2) = 9 := by
  rw [finrank_centralizerAlg_eq_card_orbitClass, card_orbitClass_two_four]

/-- For `k = 2, n = 4`, `centralizerAlg` is a proper subalgebra of `End(Sym[ℂ]^2 V)`. -/
theorem finrank_centralizerAlg_two_four_lt_end :
    Module.finrank ℂ (centralizerAlg (Pi.basisFun ℂ (Fin 4)) 2) <
      Module.finrank ℂ (Module.End ℂ (Sym[ℂ]^2 (Fin 4 → ℂ))) := by
  have hsym : Module.finrank ℂ (Sym[ℂ]^2 (Fin 4 → ℂ)) = 10 := by
    rw [finrank_symPower_eq_choose (by decide) (Pi.basisFun ℂ (Fin 4)) 2]; decide
  have hend : Module.finrank ℂ (Module.End ℂ (Sym[ℂ]^2 (Fin 4 → ℂ))) = 100 := by
    rw [Module.finrank_linearMap, hsym]
  rw [finrank_centralizerAlg_two_four, hend]; decide

private def tuple4 (p : (Fin 2 → Fin 4) × (Fin 2 → Fin 4)) : Fin 4 → Fin 4 :=
  ![p.1 0, p.1 1, p.2 0, p.2 1]

private def eqPattern (p : (Fin 2 → Fin 4) × (Fin 2 → Fin 4)) :
    Bool × Bool × Bool × Bool × Bool × Bool :=
  (decide (p.1 0 = p.1 1), decide (p.1 0 = p.2 0), decide (p.1 0 = p.2 1),
   decide (p.1 1 = p.2 0), decide (p.1 1 = p.2 1), decide (p.2 0 = p.2 1))

private theorem tensorPairSim_two_four_iff_eqPattern
    (p q : (Fin 2 → Fin 4) × (Fin 2 → Fin 4)) :
    tensorPairSim 2 4 p q ↔ eqPattern p = eqPattern q := by
  constructor
  · rintro ⟨σ, h1, h2⟩
    simp [eqPattern, congrFun h1 0, congrFun h1 1, congrFun h2 0, congrFun h2 1,
      σ.injective.eq_iff]
  · intro heq
    have htu : ∀ i j : Fin 4, tuple4 p i = tuple4 p j ↔ tuple4 q i = tuple4 q j := by
      simp only [eqPattern, Prod.mk.injEq, decide_eq_decide] at heq
      rcases heq with ⟨h01, h02, h03, h12, h13, h23⟩
      let sym {a b c d : Fin 4} (h : a = b ↔ c = d) : b = a ↔ d = c := by
        rw [eq_comm, eq_comm (a := d)]; exact h
      intro i j
      fin_cases i <;> fin_cases j <;> dsimp [tuple4]
      all_goals first
        | simp | exact h01 | exact h02 | exact h03 | exact h12 | exact h13 | exact h23
        | exact sym h01 | exact sym h02 | exact sym h03 | exact sym h12 | exact sym h13
        | exact sym h23
    classical
    let sw := Finset.univ.image (tuple4 q); let su := Finset.univ.image (tuple4 p)
    have hsw i : tuple4 q i ∈ sw := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hsu i : tuple4 p i ∈ su := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    let idxW (x : {a // a ∈ sw}) := Classical.choose (Finset.mem_image.mp x.2)
    have hidxW x : tuple4 q (idxW x) = x.1 := (Classical.choose_spec (Finset.mem_image.mp x.2)).2
    let idxU (y : {a // a ∈ su}) := Classical.choose (Finset.mem_image.mp y.2)
    have hidxU y : tuple4 p (idxU y) = y.1 := (Classical.choose_spec (Finset.mem_image.mp y.2)).2
    let e1 : {a // a ∈ sw} ≃ {a // a ∈ su} :=
      { toFun := fun x => ⟨tuple4 p (idxW x), hsu _⟩
        invFun := fun y => ⟨tuple4 q (idxU y), hsw _⟩
        left_inv := fun x => Subtype.ext (by rw [← hidxW x]; exact (htu _ _).mp (hidxU _))
        right_inv := fun y => Subtype.ext (by rw [← hidxU y]; exact (htu _ _).mpr (hidxW _)) }
    have hcardC : Fintype.card {a // a ∉ sw} = Fintype.card {a // a ∉ su} := by
      have hc1 := Fintype.card_congr (Equiv.sumCompl (· ∈ sw))
      have hc2 := Fintype.card_congr (Equiv.sumCompl (· ∈ su))
      rw [Fintype.card_sum] at hc1 hc2; have := Fintype.card_congr e1; omega
    let σ : Equiv.Perm (Fin 4) := (Equiv.sumCompl (· ∈ sw)).symm.trans
      ((e1.sumCongr (Fintype.equivOfCardEq hcardC)).trans (Equiv.sumCompl (· ∈ su)))
    have hσ (i : Fin 4) : σ (tuple4 q i) = tuple4 p i := by
      have hi : (Equiv.sumCompl (· ∈ sw)).symm (tuple4 q i) = Sum.inl ⟨tuple4 q i, hsw i⟩ :=
        Equiv.sumCompl_symm_apply_of_pos (hsw i)
      dsimp only [σ, Equiv.trans_apply]; rw [hi]
      exact (htu (idxW ⟨tuple4 q i, hsw i⟩) i).mpr (hidxW _)
    refine ⟨σ, funext fun k => ?_, funext fun k => ?_⟩
    · fin_cases k <;> [exact (hσ 0).symm; exact (hσ 1).symm]
    · fin_cases k <;> [exact (hσ 2).symm; exact (hσ 3).symm]

private def rep15 : Fin 15 → (Fin 2 → Fin 4) × (Fin 2 → Fin 4) :=
  ![(![0, 0], ![0, 0]), (![0, 0], ![0, 1]), (![0, 0], ![1, 0]), (![0, 0], ![1, 1]),
    (![0, 0], ![1, 2]), (![0, 1], ![0, 0]), (![0, 1], ![0, 1]), (![0, 1], ![0, 2]),
    (![0, 1], ![1, 0]), (![0, 1], ![2, 0]), (![0, 1], ![1, 1]), (![0, 1], ![1, 2]),
    (![0, 1], ![2, 1]), (![0, 1], ![2, 2]), (![0, 1], ![2, 3])]

/-- The number of `S_4`-orbit classes of pairs of `2`-tuples in `Fin 4` is `15` (the Bell number
`B_4`). -/
theorem card_tensorOrbitClass_two_four : Fintype.card (TensorOrbitClass 2 4) = 15 := by
  let f : Fin 15 → TensorOrbitClass 2 4 := fun r => Quotient.mk (tensorPairSimSetoid 2 4) (rep15 r)
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hsim := (tensorPairSim_two_four_iff_eqPattern (rep15 a) (rep15 b)).mp
        (Quotient.exact hab)
      exact (by decide : ∀ x y : Fin 15, eqPattern (rep15 x) = eqPattern (rep15 y) → x = y) a b hsim
    · intro c; induction c using Quotient.inductionOn with
      | h p =>
        let τ : Equiv.Perm (Fin 4) := Equiv.swap 0 (p.1 0)
        let q : (Fin 2 → Fin 4) × (Fin 2 → Fin 4) := (τ ∘ p.1, τ ∘ p.2)
        have hq0 : q.1 0 = 0 := Equiv.swap_apply_right 0 (p.1 0)
        obtain ⟨r, hr⟩ := (by decide : ∀ b c d : Fin 4,
          ∃ r : Fin 15, eqPattern (rep15 r) = eqPattern (![0, b], ![c, d])) (q.1 1) (q.2 0) (q.2 1)
        have hq1 : (![0, q.1 1] : Fin 2 → Fin 4) = q.1 := by
          refine funext fun i => ?_; fin_cases i <;> [exact hq0.symm; rfl]
        have hq2 : (![q.2 0, q.2 1] : Fin 2 → Fin 4) = q.2 := by
          refine funext fun i => ?_; fin_cases i <;> rfl
        rw [hq1, hq2] at hr
        exact ⟨r, Quotient.sound ((tensorPairSim_equivalence 2 4).trans
          ((tensorPairSim_two_four_iff_eqPattern (rep15 r) q).mpr hr) ⟨τ, rfl, rfl⟩)⟩
  rw [← Fintype.card_fin 15]
  exact Fintype.card_congr (Equiv.ofBijective f hbij).symm

/-- For `k = 2, n = 4`, the tensor-power centralizer `tensorCentralizerAlg v 2` has dimension
`15`. -/
theorem finrank_tensorCentralizerAlg_two_four {V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : Module.Basis (Fin 4) ℂ V) :
    Module.finrank ℂ (tensorCentralizerAlg v 2) = 15 := by
  rw [finrank_tensorCentralizerAlg_eq_card_tensorOrbitClass, card_tensorOrbitClass_two_four]

/-- For `k = 2, n = 4`, the dimension of `End_{S_4}(Sym[ℂ]^2 V)` is strictly less than the
dimension of the tensor-power centralizer `End_{S_4}(⨂[ℂ]^2 V)`. -/
theorem finrank_centralizerAlg_two_four_lt_tensorCentralizerAlg :
    Module.finrank ℂ (centralizerAlg (Pi.basisFun ℂ (Fin 4)) 2) <
      Module.finrank ℂ (tensorCentralizerAlg (Pi.basisFun ℂ (Fin 4)) 2) := by
  rw [finrank_centralizerAlg_two_four, finrank_tensorCentralizerAlg_two_four]
  decide

end ExampleK2N4

end Papers.arxiv_2406_02478
