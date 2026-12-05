module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Hou, Zhanpeng Cui, "Quasi-triangular,
   triangular, factorizable anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation",
   arXiv:2412.20028, https://arxiv.org/abs/2412.20028. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_20028/README.md.
-/

public import Papers.arxiv_2412_20028.GradedAffine
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Completed Tensor Products and Completed Anti-Leibniz Coalgebras

This module formalizes completed tensor products, degree-finite completed map extensions,
completed cocommutative and anti-Leibniz coalgebras, the Laurent polynomial completed coalgebra,
and the affinization equivalence for completed anti-Leibniz coalgebras from Section 4 of Bo Hou
and Zhanpeng Cui, *Quasi-triangular, triangular, factorizable
anti-Leibniz bialgebras and anti-Leibniz Yang-Baxter equation* (`arXiv:2412.20028`), under
standard Lean axioms:

- Completed tensor products (`CompletedTensor2`, `CompletedTensor3`, `IterTensor`,
  `CompletedTensorN`, `TensorPower`), canonical inclusions (`embedCompletedTensor2`), and the
  finite-dimensional isomorphism $U\,\hat{\otimes}\,V \simeq_k U \otimes_k V$
  (`completedTensor2EquivTensor`).
- Completed twist operators (`completedSwap`, `completedSwap12`) and degree-finite completed tensor
  extensions (`HasDegreeFinitePreimage`, `completedMap`), avoiding junk infinite sums.
- Degree-finite completed coproducts (`comulSlice`, `IsDegreeFiniteComul`, `completedComulLeft`,
  `completedComulRight`, `completedCoassocLeft`, `completedCoassocRight`), completed cocommutative
  coalgebras (`IsCompletedCocommCoalgebra`, `CompletedCocommCoalgebra`), and completed anti-Leibniz
  coalgebras (`IsCompletedAntiLeibnizCoalgebra`, `CompletedAntiLeibnizCoalgebra`).
- The Laurent polynomial completed cocommutative coalgebra (`laurentComul`,
  `isCompletedCocommCoalgebra_laurentComul`, `laurentCompletedCoalgebra`) and affinization of
  anti-Leibniz coalgebras (`affineCompletedComul`, `isCompletedAntiLeibnizCoalgebra_affine`,
  `isCompletedAntiLeibnizCoalgebra_affine_laurent_iff`).

## Main declarations

- `CompletedTensor2`, `CompletedTensor3`, `IterTensor`, `CompletedTensorN`, `TensorPower`,
  `embedCompletedTensor2`, `retractCompletedTensor2`, `completedTensor2EquivTensor`,
  `completedSwap`, `completedSwap12`.
- `mapSlice`, `HasDegreeFinitePreimage`, `completedMap`, `completedMap_apply_eq_sum`,
  `completedMap_id`, `completedMap_add_left`, `completedMap_add_right`, `completedMap_neg_left`,
  `completedSwap_completedMap`.
- `comulSlice`, `IsDegreeFiniteComul`, `completedComulLeft`, `completedComulRight`,
  `completedCoassocLeft`, `completedCoassocRight`, `IsCompletedCocommCoalgebra`,
  `CompletedCocommCoalgebra`, `IsCompletedAntiLeibnizCoalgebra`, `CompletedAntiLeibnizCoalgebra`.
- `laurentGen`, `laurentComul`, `laurentComul_T`, `isDegreeFiniteComul_laurentComul`,
  `isCompletedCocommCoalgebra_laurentComul`, `laurentCompletedCoalgebra`.
- `tensorBullet2Piece`, `completedBullet2`, `tensorBullet3Piece`, `completedBullet3`,
  `hasDegreeFinitePreimage_affineMap`, `completedMap_affineMap_bullet2`, `completedSwap_bullet2`,
  `affineCompletedComul`, `isDegreeFiniteComul_affineCompletedComul`,
  `isCompletedAntiLeibnizCoalgebra_affine`, `eq_zero_of_completedBullet2_laurent_zero`,
  `isCompletedAntiLeibnizCoalgebra_affine_laurent_iff`.

## Source correspondence

- `\label{def:anL-coa}` (`antLeib.tex`, lines 2475–2530): `CompletedTensor2`, `CompletedTensor3`,
  `CompletedTensorN`, `completedTensor2EquivTensor`, `completedSwap`, `completedSwap12`,
  `completedMap`, `IsCompletedCocommCoalgebra`, `CompletedCocommCoalgebra`,
  `IsCompletedAntiLeibnizCoalgebra`, `CompletedAntiLeibnizCoalgebra`.
- `\label{ex:lau-coa}` (`antLeib.tex`, lines 2532–2538): `laurentComul`, `laurentComul_T`,
  `isCompletedCocommCoalgebra_laurentComul`, `laurentCompletedCoalgebra`.
- `\label{lem:canL-co}` (`antLeib.tex`, lines 2543–2606): `affineCompletedComul`,
  `isCompletedAntiLeibnizCoalgebra_affine`, `isCompletedAntiLeibnizCoalgebra_affine_laurent_iff`.
-/

@[expose] public section
open scoped TensorProduct
namespace Papers.arxiv_2412_20028

/-! ### Completed tensor products and finite-dimensional equivalence -/

/-- Completed tensor product $U\,\hat{\otimes}\,V := \prod_{i, j \in \mathbb{Z}} U_i \otimes_k V_j$
of two $\mathbb{Z}$-graded $k$-vector spaces. -/
abbrev CompletedTensor2 {k U V : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V) : Type _ :=
  ∀ (i j : ℤ), GU.piece i ⊗[k] GV.piece j

/-- Three-fold completed tensor product $V^{\hat{\otimes} 3}$ of a $\mathbb{Z}$-graded space. -/
abbrev CompletedTensor3 {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) : Type _ :=
  ∀ (i j l : ℤ), (GV.piece i ⊗[k] GV.piece j) ⊗[k] GV.piece l

/-- Bundled carrier and $k$-module structure for recursively constructed $n$-fold tensor powers. -/
structure IterTensorData.{u, v} (k : Type u) [Field k] where
  /-- Underlying carrier type of the $n$-fold tensor product. -/
  carrier : Type (max u v)
  /-- Additive commutative group structure on `carrier`. -/
  addCommGroup : AddCommGroup carrier
  /-- Scalar $k$-module structure on `carrier`. -/
  module : Module k carrier

/-- Recursive construction of left-associated $n$-fold tensor products. -/
def iterTensorBuild.{u, v} (k : Type u) [Field k] {ι : Type*} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] :
    ∀ (n : ℕ), (Fin n → ι) → IterTensorData.{u, v} k
  | 0, _ => ⟨ULift.{v} k, inferInstance, inferInstance⟩
  | 1, idx => ⟨ULift.{u} (M (idx 0)), inferInstance, inferInstance⟩
  | n + 2, idx =>
    let prev := iterTensorBuild k M (n + 1) (Fin.init idx)
    let _ : AddCommGroup prev.carrier := prev.addCommGroup
    let _ : Module k prev.carrier := prev.module
    let T := prev.carrier ⊗[k] M (idx (Fin.last (n + 1)))
    ⟨T, inferInstanceAs (AddCommGroup T), inferInstanceAs (Module k T)⟩

/-- Iterated left-associated $n$-fold tensor product $M_{\mathrm{idx}(0)} \otimes_k \cdots \otimes_k
M_{\mathrm{idx}(n - 1)}$ of an indexed family of $k$-modules. -/
structure IterTensor.{u, v} (k : Type u) [Field k] {ι : Type*} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {n : ℕ} (idx : Fin n → ι) :
    Type (max u v) where
  /-- Underlying element of the iterated tensor product. -/
  val : (iterTensorBuild k M n idx).carrier

/-- Additive group structure on `IterTensor`. -/
instance instAddCommGroupIterTensor.{u, v} (k : Type u) [Field k] {ι : Type*} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {n : ℕ} (idx : Fin n → ι) :
    AddCommGroup (IterTensor k M idx) :=
  let _ : AddCommGroup (iterTensorBuild k M n idx).carrier :=
    (iterTensorBuild k M n idx).addCommGroup
  { add a b := ⟨a.val + b.val⟩, zero := ⟨0⟩, neg a := ⟨-a.val⟩, sub a b := ⟨a.val - b.val⟩,
    nsmul n a := ⟨n • a.val⟩, zsmul z a := ⟨z • a.val⟩,
    add_assoc _ _ _ := congrArg IterTensor.mk (add_assoc _ _ _),
    zero_add _ := congrArg IterTensor.mk (zero_add _),
    add_zero _ := congrArg IterTensor.mk (add_zero _),
    nsmul_zero _ := congrArg IterTensor.mk (zero_nsmul _),
    nsmul_succ _ _ := congrArg IterTensor.mk (succ_nsmul _ _),
    zsmul_zero' _ := congrArg IterTensor.mk (SubNegMonoid.zsmul_zero' _),
    zsmul_succ' _ _ := congrArg IterTensor.mk (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' _ _ := congrArg IterTensor.mk (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel _ := congrArg IterTensor.mk (neg_add_cancel _),
    sub_eq_add_neg _ _ := congrArg IterTensor.mk (sub_eq_add_neg _ _),
    add_comm _ _ := congrArg IterTensor.mk (add_comm _ _) }

/-- $k$-module structure on `IterTensor`. -/
instance instModuleIterTensor.{u, v} (k : Type u) [Field k] {ι : Type*} (M : ι → Type v)
    [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] {n : ℕ} (idx : Fin n → ι) :
    Module k (IterTensor k M idx) :=
  let _ : AddCommGroup (iterTensorBuild k M n idx).carrier :=
    (iterTensorBuild k M n idx).addCommGroup
  let _ : Module k (iterTensorBuild k M n idx).carrier :=
    (iterTensorBuild k M n idx).module
  { smul c a := ⟨c • a.val⟩,
    one_smul _ := congrArg IterTensor.mk (one_smul _ _),
    mul_smul _ _ _ := congrArg IterTensor.mk (mul_smul _ _ _),
    smul_zero _ := by change IterTensor.mk (_ • (0 : _)) = IterTensor.mk 0; rw [smul_zero],
    smul_add _ _ _ := congrArg IterTensor.mk (smul_add _ _ _),
    add_smul _ _ _ := congrArg IterTensor.mk (add_smul _ _ _),
    zero_smul _ := by change IterTensor.mk ((0 : k) • _) = IterTensor.mk 0; rw [zero_smul] }

/-- $n$-fold completed tensor product
$C\,\hat{\otimes}\,\cdots\,\hat{\otimes}\,C = \prod_{i_1, \dots, i_n \in \mathbb{Z}}
C_{i_1} \otimes_k \cdots \otimes_k C_{i_n}$. -/
abbrev CompletedTensorN {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (GC : ZGradedSpace k C) (n : ℕ) : Type _ :=
  ∀ idx : Fin n → ℤ, IterTensor k (fun i ↦ GC.piece i) idx

/-- Uncompleted $n$-fold tensor power $C \otimes_k \cdots \otimes_k C$. -/
abbrev TensorPower (k C : Type*) [Field k] [AddCommGroup C] [Module k C] (n : ℕ) : Type _ :=
  IterTensor k (fun _ : Unit ↦ C) (fun _ : Fin n ↦ ())

/-- Bidegree-$(i, j)$ coordinate projection on `CompletedTensor2 GU GV`. -/
def completedTensor2Proj {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V)
    (i j : ℤ) : CompletedTensor2 GU GV →ₗ[k] GU.piece i ⊗[k] GV.piece j where
  toFun X := X i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem completedTensor2Proj_apply {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V)
    (i j : ℤ) (X : CompletedTensor2 GU GV) :
    completedTensor2Proj GU GV i j X = X i j := rfl

/-- Canonical $k$-linear inclusion $U \otimes_k V \to_k U\,\hat{\otimes}\,V$. -/
def embedCompletedTensor2 {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V) :
    U ⊗[k] V →ₗ[k] CompletedTensor2 GU GV :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    TensorProduct.lift ((TensorProduct.mk k (GU.piece i) (GV.piece j)).compl₁₂
      (GU.proj i) (GV.proj j))

/-- Evaluation of `embedCompletedTensor2` on pure tensors. -/
@[simp, grind =] theorem embedCompletedTensor2_tmul {k U V : Type*} [Field k] [AddCommGroup U]
    [Module k U] [AddCommGroup V] [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V)
    (u : U) (v : V) (i j : ℤ) :
    embedCompletedTensor2 GU GV (u ⊗ₜ[k] v) i j = GU.proj i u ⊗ₜ[k] GV.proj j v := by
  simp [embedCompletedTensor2]

/-- Finite-sum summation map $U\,\hat{\otimes}\,V \to_k U \otimes_k V$ when $U$ and $V$ are
finite-dimensional. -/
noncomputable def retractCompletedTensor2 {k U V : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V)
    [FiniteDimensional k U] [FiniteDimensional k V] :
    CompletedTensor2 GU GV →ₗ[k] U ⊗[k] V :=
  let hU := GU.finiteDimensional_iff_finite_nonzero_pieces.mp inferInstance
  let hV := GV.finiteDimensional_iff_finite_nonzero_pieces.mp inferInstance
  ∑ i ∈ hU.toFinset, ∑ j ∈ hV.toFinset,
    (TensorProduct.map (GU.piece i).subtype (GV.piece j).subtype).comp
      (completedTensor2Proj GU GV i j)

/-- When $U$ and $V$ are finite-dimensional $\mathbb{Z}$-graded vector spaces over $k$, the
completed tensor product $U\,\hat{\otimes}\,V$ is canonically linearly isomorphic to the algebraic
tensor product $U \otimes_k V$. -/
noncomputable def completedTensor2EquivTensor {k U V : Type*} [Field k] [AddCommGroup U]
    [Module k U] [AddCommGroup V] [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V)
    [FiniteDimensional k U] [FiniteDimensional k V] :
    CompletedTensor2 GU GV ≃ₗ[k] U ⊗[k] V := by
  let hU :=
    GU.finiteDimensional_iff_finite_nonzero_pieces.mp (inferInstance : FiniteDimensional k U)
  let hV :=
    GV.finiteDimensional_iff_finite_nonzero_pieces.mp (inferInstance : FiniteDimensional k V)
  refine LinearEquiv.ofLinearMap (retractCompletedTensor2 GU GV) (embedCompletedTensor2 GU GV) ?_ ?_
  · refine LinearMap.ext fun t ↦ TensorProduct.inductionOn t (fun u v ↦ ?_) (fun _ _ hx hy ↦ ?_)
    · change retractCompletedTensor2 GU GV (embedCompletedTensor2 GU GV (u ⊗ₜ[k] v)) = u ⊗ₜ[k] v
      simp only [retractCompletedTensor2, LinearMap.sum_apply, LinearMap.comp_apply,
        completedTensor2Proj_apply, embedCompletedTensor2_tmul, TensorProduct.map_tmul,
        Submodule.coe_subtype, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul]
      rw [GU.sum_proj_eq u fun i hi ↦ hU.mem_toFinset.mpr fun hbot ↦ hi <| Subtype.ext <|
            (Submodule.mem_bot k).mp (hbot ▸ (GU.proj i u).2),
          GV.sum_proj_eq v fun j hj ↦ hV.mem_toFinset.mpr fun hbot ↦ hj <| Subtype.ext <|
            (Submodule.mem_bot k).mp (hbot ▸ (GV.proj j v).2)]
    · simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢; rw [hx, hy]
  · refine LinearMap.ext fun X ↦ funext fun p ↦ funext fun q ↦ ?_
    change embedCompletedTensor2 GU GV (retractCompletedTensor2 GU GV X) p q = X p q
    simp only [retractCompletedTensor2, LinearMap.sum_apply, LinearMap.comp_apply,
      completedTensor2Proj_apply, map_sum, Finset.sum_apply]
    have hterm : ∀ i j : ℤ,
        embedCompletedTensor2 GU GV
          (TensorProduct.map (GU.piece i).subtype (GV.piece j).subtype (X i j)) p q =
          TensorProduct.map ((GU.proj p).comp (GU.piece i).subtype)
            ((GV.proj q).comp (GV.piece j).subtype) (X i j) := fun i j ↦
      TensorProduct.inductionOn (X i j) (fun _ _ ↦ by simp)
        (fun _ _ hx hy ↦ by simp only [map_add, Pi.add_apply, hx, hy])
    simp_rw [hterm]
    by_cases hp : p ∈ hU.toFinset
    · rw [Finset.sum_eq_single p
        (fun i _ hip ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [GU.proj_comp_subtype_ne hip, TensorProduct.map_zero_left, LinearMap.zero_apply])
        (fun hnot ↦ absurd hp hnot)]
      by_cases hq : q ∈ hV.toFinset
      · rw [Finset.sum_eq_single q
          (fun j _ hjq ↦ by
            rw [GV.proj_comp_subtype_ne hjq, TensorProduct.map_zero_right, LinearMap.zero_apply])
          (fun hnot ↦ absurd hq hnot), GU.proj_comp_subtype_same, GV.proj_comp_subtype_same,
          TensorProduct.map_id, LinearMap.id_apply]
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          rw [GV.proj_comp_subtype_ne (fun (h : j = q) ↦ hq (h ▸ hj)),
            TensorProduct.map_zero_right, LinearMap.zero_apply]]
        have hbot : GV.piece q = ⊥ := by by_contra hne; exact hq (hV.mem_toFinset.mpr hne)
        symm
        refine TensorProduct.inductionOn (X p q) (fun a b ↦ ?_) (fun _ _ hx hy ↦ by simp [hx, hy])
        have hb0 : b = 0 := Subtype.ext ((Submodule.mem_bot k).mp (hbot ▸ b.2))
        rw [hb0, TensorProduct.tmul_zero]
    · rw [Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦ by
        rw [GU.proj_comp_subtype_ne (fun (h : i = p) ↦ hp (h ▸ hi)),
          TensorProduct.map_zero_left, LinearMap.zero_apply]]
      have hbot : GU.piece p = ⊥ := by by_contra hne; exact hp (hU.mem_toFinset.mpr hne)
      symm
      refine TensorProduct.inductionOn (X p q) (fun a b ↦ ?_) (fun _ _ hx hy ↦ by simp [hx, hy])
      have ha0 : a = 0 := Subtype.ext ((Submodule.mem_bot k).mp (hbot ▸ a.2))
      simp [ha0]

/-- Evaluation of `(completedTensor2EquivTensor GU GV).symm`. -/
@[simp] theorem completedTensor2EquivTensor_symm_apply {k U V : Type*} [Field k] [AddCommGroup U]
    [Module k U] [AddCommGroup V] [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V)
    [FiniteDimensional k U] [FiniteDimensional k V] (t : U ⊗[k] V) :
    (completedTensor2EquivTensor GU GV).symm t = embedCompletedTensor2 GU GV t := rfl

/-- Completed twist isomorphism $\hat{\tau} : V\,\hat{\otimes}\,V \simeq_k V\,\hat{\otimes}\,V$. -/
def completedSwap {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) : CompletedTensor2 GV GV ≃ₗ[k] CompletedTensor2 GV GV where
  toFun X i j := TensorProduct.comm k (GV.piece j) (GV.piece i) (X j i)
  invFun X i j := TensorProduct.comm k (GV.piece j) (GV.piece i) (X j i)
  left_inv _ := funext fun _ ↦ funext fun _ ↦ by simp
  right_inv _ := funext fun _ ↦ funext fun _ ↦ by simp
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ by simp

/-- Evaluation of `completedSwap`. -/
@[simp, grind =] theorem completedSwap_apply {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (X : CompletedTensor2 GV GV) (i j : ℤ) :
    completedSwap GV X i j = TensorProduct.comm k (GV.piece j) (GV.piece i) (X j i) := rfl

/-- Involution law $\hat{\tau}(\hat{\tau}(X)) = X$. -/
@[simp] theorem completedSwap_completedSwap {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (X : CompletedTensor2 GV GV) :
    completedSwap GV (completedSwap GV X) = X :=
  (completedSwap GV).left_inv X

private theorem comm_rTensor_invol {k U V W : Type*} [Field k] [AddCommGroup U] [Module k U]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] (x : (U ⊗[k] V) ⊗[k] W) :
    ((TensorProduct.comm k V U).toLinearMap.rTensor W)
      (((TensorProduct.comm k U V).toLinearMap.rTensor W) x) = x := by
  refine TensorProduct.inductionOn x (fun xy _ ↦ ?_) fun _ _ hu hv ↦ by simp only [map_add, hu, hv]
  refine TensorProduct.inductionOn xy (fun _ _ ↦ by simp) fun _ _ hu hv ↦ by
    simp only [TensorProduct.add_tmul, map_add] at hu hv ⊢; rw [hu, hv]

/-- Completed twist on the first two tensor factors
$\hat{\tau}\,\hat{\otimes}\,\mathrm{id} : V\,\hat{\otimes}\,V\,\hat{\otimes}\,V \simeq_k
V\,\hat{\otimes}\,V\,\hat{\otimes}\,V$. -/
def completedSwap12 {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) : CompletedTensor3 GV ≃ₗ[k] CompletedTensor3 GV where
  toFun Y p q r := (TensorProduct.comm k (GV.piece q) (GV.piece p)).rTensor (GV.piece r) (Y q p r)
  invFun Y p q r := (TensorProduct.comm k (GV.piece q) (GV.piece p)).rTensor (GV.piece r) (Y q p r)
  left_inv _ := by exact funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ comm_rTensor_invol _
  right_inv _ := by exact funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ comm_rTensor_invol _
  map_add' _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ by simp

/-- Evaluation of `completedSwap12`. -/
@[simp, grind =] theorem completedSwap12_apply {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (GV : ZGradedSpace k V) (Y : CompletedTensor3 GV) (p q r : ℤ) :
    completedSwap12 GV Y p q r =
      (TensorProduct.comm k (GV.piece q) (GV.piece p)).rTensor (GV.piece r) (Y q p r) := rfl

section CompletedMap
variable {k : Type*} [Field k]

/-- Degree-$(i, i')$ block $\pi_{i'} \circ f|_{U_i} : U_i \to_k U'_{i'}$ of a linear map
$f : U \to_k U'$. -/
def mapSlice {U U' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U'] [Module k U']
    (GU : ZGradedSpace k U) (GU' : ZGradedSpace k U') (f : U →ₗ[k] U') (i i' : ℤ) :
    GU.piece i →ₗ[k] GU'.piece i' :=
  (GU'.proj i').comp (f.comp (GU.piece i).subtype)

/-- Evaluation of `mapSlice`. -/
@[simp, grind =] theorem mapSlice_apply {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] (GU : ZGradedSpace k U) (GU' : ZGradedSpace k U')
    (f : U →ₗ[k] U') (i i' : ℤ) (x : GU.piece i) :
    mapSlice GU GU' f i i' x = GU'.proj i' (f x.1) := rfl

/-- Degree-finiteness condition guaranteeing that every target degree $i' \in \mathbb{Z}$ receives
nonzero contributions from only finitely many source degrees $i \in \mathbb{Z}$, so that completed
tensor map extensions involve only genuine finite sums. -/
def HasDegreeFinitePreimage {U U' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup U']
    [Module k U'] (GU : ZGradedSpace k U) (GU' : ZGradedSpace k U') (f : U →ₗ[k] U') : Prop :=
  ∀ i' : ℤ, Set.Finite {i : ℤ | mapSlice GU GU' f i i' ≠ 0}

/-- `LinearMap.id` satisfies `HasDegreeFinitePreimage`. -/
theorem HasDegreeFinitePreimage.id {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) : HasDegreeFinitePreimage GV GV LinearMap.id := fun i' ↦
  (Set.finite_singleton i').subset fun i hi ↦ by
    by_contra hne; exact hi (by simp [mapSlice, GV.proj_comp_subtype_ne hne])

/-- The zero linear map satisfies `HasDegreeFinitePreimage`. -/
theorem HasDegreeFinitePreimage.zero {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] (GU : ZGradedSpace k U) (GU' : ZGradedSpace k U') :
    HasDegreeFinitePreimage GU GU' 0 := fun _ ↦
  Set.finite_empty.subset fun _ hi ↦ hi (by simp [mapSlice])

/-- Closure of `HasDegreeFinitePreimage` under addition. -/
theorem HasDegreeFinitePreimage.add {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'}
    {f g : U →ₗ[k] U'} (hf : HasDegreeFinitePreimage GU GU' f)
    (hg : HasDegreeFinitePreimage GU GU' g) : HasDegreeFinitePreimage GU GU' (f + g) := fun i' ↦
  ((hf i').union (hg i')).subset fun i hi ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    have hadd : mapSlice GU GU' (f + g) i i' = mapSlice GU GU' f i i' + mapSlice GU GU' g i i' :=
      LinearMap.ext fun _ ↦ by simp [mapSlice]
    exact hi (by rw [hadd, hnot.1, hnot.2, add_zero])

/-- Closure of `HasDegreeFinitePreimage` under negation. -/
theorem HasDegreeFinitePreimage.neg {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'}
    {f : U →ₗ[k] U'} (hf : HasDegreeFinitePreimage GU GU' f) :
    HasDegreeFinitePreimage GU GU' (-f) := fun i' ↦
  (hf i').subset fun i hi h0 ↦ hi <| LinearMap.ext fun x ↦ by
    simpa [mapSlice] using LinearMap.congr_fun h0 x

/-- Closure of `HasDegreeFinitePreimage` under subtraction. -/
theorem HasDegreeFinitePreimage.sub {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'}
    {f g : U →ₗ[k] U'} (hf : HasDegreeFinitePreimage GU GU' f)
    (hg : HasDegreeFinitePreimage GU GU' g) : HasDegreeFinitePreimage GU GU' (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Closure of `HasDegreeFinitePreimage` under scalar multiplication. -/
theorem HasDegreeFinitePreimage.smul {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'}
    (c : k) {f : U →ₗ[k] U'} (hf : HasDegreeFinitePreimage GU GU' f) :
    HasDegreeFinitePreimage GU GU' (c • f) := fun i' ↦
  (hf i').subset fun i hi h0 ↦ hi <| by
    have hsm : mapSlice GU GU' (c • f) i i' = c • mapSlice GU GU' f i i' :=
      LinearMap.ext fun _ ↦ by simp [mapSlice]
    rw [hsm, h0, smul_zero]

/-- Closure of `HasDegreeFinitePreimage` under finite sums. -/
theorem HasDegreeFinitePreimage.sum {ι U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'}
    (s : Finset ι) (F : ι → U →ₗ[k] U')
    (hF : ∀ x ∈ s, HasDegreeFinitePreimage GU GU' (F x)) :
    HasDegreeFinitePreimage GU GU' (∑ x ∈ s, F x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasDegreeFinitePreimage.zero GU GU'
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hF x (Finset.mem_insert_of_mem hx))

/-- Every linear map out of a finite-dimensional `ZGradedSpace` satisfies
`HasDegreeFinitePreimage`. -/
theorem HasDegreeFinitePreimage.of_finiteDimensional {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] (GU : ZGradedSpace k U) (GU' : ZGradedSpace k U')
    [FiniteDimensional k U] (f : U →ₗ[k] U') : HasDegreeFinitePreimage GU GU' f := fun _ ↦
  (GU.finiteDimensional_iff_finite_nonzero_pieces.mp inferInstance).subset fun _ hi hbot ↦ hi <|
    LinearMap.ext fun x ↦ by
      have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot k).mp (hbot ▸ x.2))
      rw [hx0, map_zero, LinearMap.zero_apply]

/-- Every homogeneous linear map of shift $d \in \mathbb{Z}$ ($f(U_i) \subseteq U'_{i + d}$)
satisfies `HasDegreeFinitePreimage`. -/
theorem HasDegreeFinitePreimage.of_homogeneous {U U' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'}
    (f : U →ₗ[k] U') (d : ℤ) (hhom : ∀ (i : ℤ) {x : U}, x ∈ GU.piece i → f x ∈ GU'.piece (i + d)) :
    HasDegreeFinitePreimage GU GU' f := fun i' ↦
  (Set.finite_singleton (i' - d)).subset fun i hi ↦ by
    by_contra hne
    simp only [Set.mem_singleton_iff] at hne
    exact hi <| LinearMap.ext fun x ↦
      GU'.proj_coe_ne (fun h ↦ hne (by linarith)) ⟨f x.1, hhom i x.2⟩

/-- Left multiplication by any element $a \in A$ in a $\mathbb{Z}$-graded algebra satisfies
`HasDegreeFinitePreimage`. -/
theorem IsGradedMul.hasDegreeFinitePreimage_leftMul {A : Type*} [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] {GA : ZGradedSpace k A}
    (hGA : IsGradedMul GA) (a : A) :
    HasDegreeFinitePreimage GA GA (leftMul k A a) := by
  classical
  let S : Finset ℤ := (GA.finite_support_proj a).toFinset
  have ha : ∑ d ∈ S, (GA.proj d a : A) = a :=
    GA.sum_proj_eq a fun d hd ↦ (GA.finite_support_proj a).mem_toFinset.mpr hd
  rw [← ha, map_sum]
  refine HasDegreeFinitePreimage.sum S _ fun d _ ↦
    HasDegreeFinitePreimage.of_homogeneous _ d fun i x hx ↦ ?_
  have hm := hGA (GA.proj d a).2 hx
  rwa [add_comm d i] at hm

/-- Right multiplication by any element $a \in A$ in a $\mathbb{Z}$-graded algebra satisfies
`HasDegreeFinitePreimage`. -/
theorem IsGradedMul.hasDegreeFinitePreimage_rightMul {A : Type*} [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] {GA : ZGradedSpace k A}
    (hGA : IsGradedMul GA) (a : A) :
    HasDegreeFinitePreimage GA GA (rightMul k A a) := by
  classical
  let S : Finset ℤ := (GA.finite_support_proj a).toFinset
  have ha : ∑ d ∈ S, (GA.proj d a : A) = a :=
    GA.sum_proj_eq a fun d hd ↦ (GA.finite_support_proj a).mem_toFinset.mpr hd
  rw [← ha, map_sum]
  exact HasDegreeFinitePreimage.sum S _ fun d _ ↦
    HasDegreeFinitePreimage.of_homogeneous _ d fun _ _ hx ↦ hGA hx (GA.proj d a).2

/-- Completed tensor product $f\,\hat{\otimes}\,g : U\,\hat{\otimes}\,V \to_k U'\,\hat{\otimes}\,V'$
of two degree-finite linear maps, defined via genuine finite sums over the finite degree preimages
of each target bidegree $(i', j')$. -/
noncomputable def completedMap {U U' V V' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'} {GV : ZGradedSpace k V}
    {GV' : ZGradedSpace k V'} (f : U →ₗ[k] U') (hf : HasDegreeFinitePreimage GU GU' f)
    (g : V →ₗ[k] V') (hg : HasDegreeFinitePreimage GV GV' g) :
    CompletedTensor2 GU GV →ₗ[k] CompletedTensor2 GU' GV' :=
  LinearMap.pi fun i' ↦
    (LinearMap.pi fun j' ↦
      ∑ i ∈ (hf i').toFinset, ∑ j ∈ (hg j').toFinset,
        (TensorProduct.map (mapSlice GU GU' f i i') (mapSlice GV GV' g j j')).comp
          (completedTensor2Proj GU GV i j) :
      CompletedTensor2 GU GV →ₗ[k] ∀ j', GU'.piece i' ⊗[k] GV'.piece j')

/-- Finite-superset evaluation formula for `completedMap`: any finite sets $S_U, S_V \subseteq
\mathbb{Z}$ containing the nonzero preimage degrees at $(i', j')$ compute
`(completedMap f hf g hg X) i' j'` identically. -/
theorem completedMap_apply_eq_sum {U U' V V' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'} {GV : ZGradedSpace k V}
    {GV' : ZGradedSpace k V'} (f : U →ₗ[k] U') (hf : HasDegreeFinitePreimage GU GU' f)
    (g : V →ₗ[k] V') (hg : HasDegreeFinitePreimage GV GV' g) (X : CompletedTensor2 GU GV)
    (i' j' : ℤ) {Su Sv : Finset ℤ}
    (hSu : ∀ i : ℤ, mapSlice GU GU' f i i' ≠ 0 → i ∈ Su)
    (hSv : ∀ j : ℤ, mapSlice GV GV' g j j' ≠ 0 → j ∈ Sv) :
    completedMap f hf g hg X i' j' =
      ∑ i ∈ Su, ∑ j ∈ Sv,
        TensorProduct.map (mapSlice GU GU' f i i') (mapSlice GV GV' g j j') (X i j) := by
  simp only [completedMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    completedTensor2Proj_apply]
  have h1 : ∀ i : ℤ,
      ∑ j ∈ (hg j').toFinset,
          TensorProduct.map (mapSlice GU GU' f i i') (mapSlice GV GV' g j j') (X i j) =
        ∑ j ∈ Sv,
          TensorProduct.map (mapSlice GU GU' f i i') (mapSlice GV GV' g j j') (X i j) := fun _ ↦ by
    refine Finset.sum_subset (fun j hj ↦ hSv j ((hg j').mem_toFinset.mp hj)) fun j _ hjnot ↦ ?_
    have h0 : mapSlice GV GV' g j j' = 0 := by
      by_contra hne; exact hjnot ((hg j').mem_toFinset.mpr hne)
    rw [h0, TensorProduct.map_zero_right, LinearMap.zero_apply]
  simp_rw [h1]
  refine Finset.sum_subset (fun i hi ↦ hSu i ((hf i').mem_toFinset.mp hi)) fun i _ hinot ↦ ?_
  have h0 : mapSlice GU GU' f i i' = 0 := by
    by_contra hne; exact hinot ((hf i').mem_toFinset.mpr hne)
  exact Finset.sum_eq_zero fun _ _ ↦ by rw [h0, TensorProduct.map_zero_left, LinearMap.zero_apply]

/-- Proof irrelevance of `completedMap` in the degree-finiteness witnesses. -/
theorem completedMap_congr {U U' V V' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'} {GV : ZGradedSpace k V}
    {GV' : ZGradedSpace k V'} {f f' : U →ₗ[k] U'} (hff' : f = f')
    (hf : HasDegreeFinitePreimage GU GU' f) (hf' : HasDegreeFinitePreimage GU GU' f')
    {g g' : V →ₗ[k] V'} (hgg' : g = g') (hg : HasDegreeFinitePreimage GV GV' g)
    (hg' : HasDegreeFinitePreimage GV GV' g') :
    completedMap f hf g hg = completedMap f' hf' g' hg' := by
  subst hff'; subst hgg'; rfl

/-- Identity law $(\mathrm{id}\,\hat{\otimes}\,\mathrm{id}) = \mathrm{id}$ for `completedMap`. -/
@[simp] theorem completedMap_id {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V]
    [Module k V] (GU : ZGradedSpace k U) (GV : ZGradedSpace k V)
    (hU : HasDegreeFinitePreimage GU GU LinearMap.id)
    (hV : HasDegreeFinitePreimage GV GV LinearMap.id) (X : CompletedTensor2 GU GV) :
    completedMap LinearMap.id hU LinearMap.id hV X = X := by
  funext i' j'
  rw [completedMap_apply_eq_sum LinearMap.id hU LinearMap.id hV X i' j'
    (Su := {i'}) (Sv := {j'})
    (fun i hi ↦ Finset.mem_singleton.mpr <| by
      by_contra hne; exact hi (by simp [mapSlice, GU.proj_comp_subtype_ne hne]))
    (fun j hj ↦ Finset.mem_singleton.mpr <| by
      by_contra hne; exact hj (by simp [mapSlice, GV.proj_comp_subtype_ne hne]))]
  simp [mapSlice]

/-- Left additivity $(f_1 + f_2)\,\hat{\otimes}\,g = f_1\,\hat{\otimes}\,g +
f_2\,\hat{\otimes}\,g$. -/
theorem completedMap_add_left {U U' V V' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'} {GV : ZGradedSpace k V}
    {GV' : ZGradedSpace k V'} (f₁ f₂ : U →ₗ[k] U') (hf₁ : HasDegreeFinitePreimage GU GU' f₁)
    (hf₂ : HasDegreeFinitePreimage GU GU' f₂) (hf₁₂ : HasDegreeFinitePreimage GU GU' (f₁ + f₂))
    (g : V →ₗ[k] V') (hg : HasDegreeFinitePreimage GV GV' g) (X : CompletedTensor2 GU GV) :
    completedMap (f₁ + f₂) hf₁₂ g hg X =
      completedMap f₁ hf₁ g hg X + completedMap f₂ hf₂ g hg X := by
  classical
  funext i' j'
  let Su : Finset ℤ := (hf₁ i').toFinset ∪ (hf₂ i').toFinset
  let Sv : Finset ℤ := (hg j').toFinset
  have hSu₁ : ∀ i, mapSlice GU GU' f₁ i i' ≠ 0 → i ∈ Su := fun i hi ↦
    Finset.mem_union_left _ ((hf₁ i').mem_toFinset.mpr hi)
  have hSu₂ : ∀ i, mapSlice GU GU' f₂ i i' ≠ 0 → i ∈ Su := fun i hi ↦
    Finset.mem_union_right _ ((hf₂ i').mem_toFinset.mpr hi)
  have hSu₁₂ : ∀ i, mapSlice GU GU' (f₁ + f₂) i i' ≠ 0 → i ∈ Su := fun i hi ↦ by
    by_contra hnot
    have h1 : mapSlice GU GU' f₁ i i' = 0 := by by_contra h; exact hnot (hSu₁ i h)
    have h2 : mapSlice GU GU' f₂ i i' = 0 := by by_contra h; exact hnot (hSu₂ i h)
    have hadd : mapSlice GU GU' (f₁ + f₂) i i' =
        mapSlice GU GU' f₁ i i' + mapSlice GU GU' f₂ i i' := LinearMap.ext fun _ ↦ by simp
    exact hi (by rw [hadd, h1, h2, add_zero])
  have hSv : ∀ j, mapSlice GV GV' g j j' ≠ 0 → j ∈ Sv := fun j hj ↦ (hg j').mem_toFinset.mpr hj
  change _ = completedMap f₁ hf₁ g hg X i' j' + completedMap f₂ hf₂ g hg X i' j'
  rw [completedMap_apply_eq_sum (f₁ + f₂) hf₁₂ g hg X i' j' hSu₁₂ hSv,
    completedMap_apply_eq_sum f₁ hf₁ g hg X i' j' hSu₁ hSv,
    completedMap_apply_eq_sum f₂ hf₂ g hg X i' j' hSu₂ hSv, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hslice : mapSlice GU GU' (f₁ + f₂) i i' =
      mapSlice GU GU' f₁ i i' + mapSlice GU GU' f₂ i i' := LinearMap.ext fun _ ↦ by simp
  rw [hslice, TensorProduct.map_add_left, LinearMap.add_apply]

/-- Right additivity $f\,\hat{\otimes}\,(g_1 + g_2) = f\,\hat{\otimes}\,g_1 +
f\,\hat{\otimes}\,g_2$. -/
theorem completedMap_add_right {U U' V V' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'} {GV : ZGradedSpace k V}
    {GV' : ZGradedSpace k V'} (f : U →ₗ[k] U') (hf : HasDegreeFinitePreimage GU GU' f)
    (g₁ g₂ : V →ₗ[k] V') (hg₁ : HasDegreeFinitePreimage GV GV' g₁)
    (hg₂ : HasDegreeFinitePreimage GV GV' g₂) (hg₁₂ : HasDegreeFinitePreimage GV GV' (g₁ + g₂))
    (X : CompletedTensor2 GU GV) :
    completedMap f hf (g₁ + g₂) hg₁₂ X =
      completedMap f hf g₁ hg₁ X + completedMap f hf g₂ hg₂ X := by
  classical
  funext i' j'
  let Su : Finset ℤ := (hf i').toFinset
  let Sv : Finset ℤ := (hg₁ j').toFinset ∪ (hg₂ j').toFinset
  have hSu : ∀ i, mapSlice GU GU' f i i' ≠ 0 → i ∈ Su := fun i hi ↦ (hf i').mem_toFinset.mpr hi
  have hSv₁ : ∀ j, mapSlice GV GV' g₁ j j' ≠ 0 → j ∈ Sv := fun j hj ↦
    Finset.mem_union_left _ ((hg₁ j').mem_toFinset.mpr hj)
  have hSv₂ : ∀ j, mapSlice GV GV' g₂ j j' ≠ 0 → j ∈ Sv := fun j hj ↦
    Finset.mem_union_right _ ((hg₂ j').mem_toFinset.mpr hj)
  have hSv₁₂ : ∀ j, mapSlice GV GV' (g₁ + g₂) j j' ≠ 0 → j ∈ Sv := fun j hj ↦ by
    by_contra hnot
    have h1 : mapSlice GV GV' g₁ j j' = 0 := by by_contra h; exact hnot (hSv₁ j h)
    have h2 : mapSlice GV GV' g₂ j j' = 0 := by by_contra h; exact hnot (hSv₂ j h)
    have hadd : mapSlice GV GV' (g₁ + g₂) j j' =
        mapSlice GV GV' g₁ j j' + mapSlice GV GV' g₂ j j' := LinearMap.ext fun _ ↦ by simp
    exact hj (by rw [hadd, h1, h2, add_zero])
  change _ = completedMap f hf g₁ hg₁ X i' j' + completedMap f hf g₂ hg₂ X i' j'
  rw [completedMap_apply_eq_sum f hf (g₁ + g₂) hg₁₂ X i' j' hSu hSv₁₂,
    completedMap_apply_eq_sum f hf g₁ hg₁ X i' j' hSu hSv₁,
    completedMap_apply_eq_sum f hf g₂ hg₂ X i' j' hSu hSv₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hslice : mapSlice GV GV' (g₁ + g₂) j j' =
      mapSlice GV GV' g₁ j j' + mapSlice GV GV' g₂ j j' := LinearMap.ext fun _ ↦ by simp
  rw [hslice, TensorProduct.map_add_right, LinearMap.add_apply]

/-- Left negation $(-f)\,\hat{\otimes}\,g = -(f\,\hat{\otimes}\,g)$. -/
theorem completedMap_neg_left {U U' V V' : Type*} [AddCommGroup U] [Module k U]
    [AddCommGroup U'] [Module k U'] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {GU : ZGradedSpace k U} {GU' : ZGradedSpace k U'} {GV : ZGradedSpace k V}
    {GV' : ZGradedSpace k V'} (f : U →ₗ[k] U') (hf : HasDegreeFinitePreimage GU GU' f)
    (hfn : HasDegreeFinitePreimage GU GU' (-f)) (g : V →ₗ[k] V')
    (hg : HasDegreeFinitePreimage GV GV' g) (X : CompletedTensor2 GU GV) :
    completedMap (-f) hfn g hg X = -completedMap f hf g hg X := by
  funext i' j'
  have hSu : ∀ i, mapSlice GU GU' f i i' ≠ 0 → i ∈ (hf i').toFinset :=
    fun i hi ↦ (hf i').mem_toFinset.mpr hi
  have hSun : ∀ i, mapSlice GU GU' (-f) i i' ≠ 0 → i ∈ (hf i').toFinset := fun i hi ↦
    hSu i fun h0 ↦ hi <| LinearMap.ext fun x ↦ by
      simpa [mapSlice] using LinearMap.congr_fun h0 x
  have hSv : ∀ j, mapSlice GV GV' g j j' ≠ 0 → j ∈ (hg j').toFinset :=
    fun j hj ↦ (hg j').mem_toFinset.mpr hj
  change _ = -(completedMap f hf g hg X i' j')
  rw [completedMap_apply_eq_sum (-f) hfn g hg X i' j' hSun hSv,
    completedMap_apply_eq_sum f hf g hg X i' j' hSu hSv, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hslice : mapSlice GU GU' (-f) i i' = -mapSlice GU GU' f i i' :=
    LinearMap.ext fun _ ↦ by simp [mapSlice]
  rw [hslice]
  refine TensorProduct.inductionOn (X i j)
    (fun a b ↦ by simp only [TensorProduct.map_tmul, LinearMap.neg_apply, TensorProduct.neg_tmul])
    fun u v hu hv ↦ by rw [map_add, map_add, neg_add, hu, hv]

/-- Naturality of `completedSwap` with respect to `completedMap`:
$\hat{\tau}((f\,\hat{\otimes}\,g)(X)) = (g\,\hat{\otimes}\,f)(\hat{\tau}(X))$. -/
theorem completedSwap_completedMap {V V' : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup V'] [Module k V'] {GV : ZGradedSpace k V} {GV' : ZGradedSpace k V'}
    (f : V →ₗ[k] V') (hf : HasDegreeFinitePreimage GV GV' f)
    (g : V →ₗ[k] V') (hg : HasDegreeFinitePreimage GV GV' g) (X : CompletedTensor2 GV GV) :
    completedSwap GV' (completedMap f hf g hg X) =
      completedMap g hg f hf (completedSwap GV X) := by
  funext i' j'; simp only [completedSwap_apply]
  have hL := completedMap_apply_eq_sum f hf g hg X j' i'
    (fun i hi ↦ (hf j').mem_toFinset.mpr hi) (fun j hj ↦ (hg i').mem_toFinset.mpr hj)
  have hR := completedMap_apply_eq_sum g hg f hf (completedSwap GV X) i' j'
    (fun j hj ↦ (hg i').mem_toFinset.mpr hj) (fun i hi ↦ (hf j').mem_toFinset.mpr hi)
  rw [hL, hR, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [completedSwap_apply]
  refine TensorProduct.inductionOn (X i j)
    (fun a b ↦ by
      rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
        TensorProduct.map_tmul])
    fun u v hu hv ↦ by simp only [map_add, hu, hv]

/-- Bidegree-$(p, q)$ component $\hat{\Delta}|_{V_i}^{p, q} : V_i \to_k V_p \otimes_k V_q$ of a
completed comultiplication $\hat{\Delta}$. -/
def comulSlice {V : Type*} [AddCommGroup V] [Module k V] (GV : ZGradedSpace k V)
    (Δ : V →ₗ[k] CompletedTensor2 GV GV) (i p q : ℤ) :
    GV.piece i →ₗ[k] GV.piece p ⊗[k] GV.piece q :=
  (completedTensor2Proj GV GV p q).comp (Δ.comp (GV.piece i).subtype)

/-- Evaluation of `comulSlice`. -/
@[simp, grind =] theorem comulSlice_apply {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV) (i p q : ℤ) (x : GV.piece i) :
    comulSlice GV Δ i p q x = Δ x.1 p q := rfl

/-- Degree-finiteness condition on $\hat{\Delta} : V \to_k V\,\hat{\otimes}\,V$ ensuring that for
every $(p, q) \in \mathbb{Z}^2$, only finitely many source degrees $i \in \mathbb{Z}$ have nonzero
$(p, q)$-coproduct component, so $(\hat{\Delta}\,\hat{\otimes}\,\mathrm{id})$ and
$(\mathrm{id}\,\hat{\otimes}\,\hat{\Delta})$ are genuine finite sums. -/
def IsDegreeFiniteComul {V : Type*} [AddCommGroup V] [Module k V] (GV : ZGradedSpace k V)
    (Δ : V →ₗ[k] CompletedTensor2 GV GV) : Prop :=
  ∀ p q : ℤ, Set.Finite {i : ℤ | comulSlice GV Δ i p q ≠ 0}

/-- Every completed coproduct on a finite-dimensional `ZGradedSpace` satisfies
`IsDegreeFiniteComul`. -/
theorem IsDegreeFiniteComul.of_finiteDimensional {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) [FiniteDimensional k V] (Δ : V →ₗ[k] CompletedTensor2 GV GV) :
    IsDegreeFiniteComul GV Δ := fun _ _ ↦
  (GV.finiteDimensional_iff_finite_nonzero_pieces.mp inferInstance).subset fun _ hi hbot ↦ hi <|
    LinearMap.ext fun x ↦ by
      have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot k).mp (hbot ▸ x.2))
      simp [hx0]

/-- Completed operator $\hat{\Delta}\,\hat{\otimes}\,\mathrm{id} : V\,\hat{\otimes}\,V \to_k
V\,\hat{\otimes}\,V\,\hat{\otimes}\,V$. -/
noncomputable def completedComulLeft {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV)
    (hfin : IsDegreeFiniteComul GV Δ) : CompletedTensor2 GV GV →ₗ[k] CompletedTensor3 GV :=
  LinearMap.pi fun p ↦ LinearMap.pi fun q ↦ LinearMap.pi fun r ↦
    ∑ i ∈ (hfin p q).toFinset,
      ((comulSlice GV Δ i p q).rTensor (GV.piece r)).comp (completedTensor2Proj GV GV i r)

/-- Completed operator $\mathrm{id}\,\hat{\otimes}\,\hat{\Delta} : V\,\hat{\otimes}\,V \to_k
V\,\hat{\otimes}\,V\,\hat{\otimes}\,V$. -/
noncomputable def completedComulRight {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV)
    (hfin : IsDegreeFiniteComul GV Δ) : CompletedTensor2 GV GV →ₗ[k] CompletedTensor3 GV :=
  LinearMap.pi fun p ↦ LinearMap.pi fun q ↦ LinearMap.pi fun r ↦
    ∑ j ∈ (hfin q r).toFinset,
      (TensorProduct.assoc k (GV.piece p) (GV.piece q) (GV.piece r)).symm.toLinearMap.comp
        (((comulSlice GV Δ j q r).lTensor (GV.piece p)).comp (completedTensor2Proj GV GV p j))

/-- Left iterated completed coproduct $(\hat{\Delta}\,\hat{\otimes}\,\mathrm{id})\hat{\Delta} :
V \to_k V\,\hat{\otimes}\,V\,\hat{\otimes}\,V$. -/
noncomputable def completedCoassocLeft {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV)
    (hfin : IsDegreeFiniteComul GV Δ) : V →ₗ[k] CompletedTensor3 GV :=
  (completedComulLeft GV Δ hfin).comp Δ

/-- Evaluation of `completedCoassocLeft`. -/
@[simp, grind =] theorem completedCoassocLeft_apply {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV)
    (hfin : IsDegreeFiniteComul GV Δ) (v : V) :
    completedCoassocLeft GV Δ hfin v = completedComulLeft GV Δ hfin (Δ v) := rfl

/-- Right iterated completed coproduct $(\mathrm{id}\,\hat{\otimes}\,\hat{\Delta})\hat{\Delta} :
V \to_k V\,\hat{\otimes}\,V\,\hat{\otimes}\,V$. -/
noncomputable def completedCoassocRight {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV)
    (hfin : IsDegreeFiniteComul GV Δ) : V →ₗ[k] CompletedTensor3 GV :=
  (completedComulRight GV Δ hfin).comp Δ

/-- Evaluation of `completedCoassocRight`. -/
@[simp, grind =] theorem completedCoassocRight_apply {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV)
    (hfin : IsDegreeFiniteComul GV Δ) (v : V) :
    completedCoassocRight GV Δ hfin v = completedComulRight GV Δ hfin (Δ v) := rfl

/-- Finite-superset evaluation formula for `completedComulLeft`. -/
theorem completedComulLeft_apply_eq_sum {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV)
    (hfin : IsDegreeFiniteComul GV Δ) (X : CompletedTensor2 GV GV) (p q r : ℤ) {S : Finset ℤ}
    (hS : ∀ i : ℤ, comulSlice GV Δ i p q ≠ 0 → i ∈ S) :
    completedComulLeft GV Δ hfin X p q r =
      ∑ i ∈ S, (comulSlice GV Δ i p q).rTensor (GV.piece r) (X i r) := by
  simp only [completedComulLeft, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    completedTensor2Proj_apply]
  refine Finset.sum_subset (fun i hi ↦ hS i ((hfin p q).mem_toFinset.mp hi)) fun i _ hinot ↦ ?_
  have h0 : comulSlice GV Δ i p q = 0 := by
    by_contra hne; exact hinot ((hfin p q).mem_toFinset.mpr hne)
  rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- Finite-superset evaluation formula for `completedComulRight`. -/
theorem completedComulRight_apply_eq_sum {V : Type*} [AddCommGroup V] [Module k V]
    (GV : ZGradedSpace k V) (Δ : V →ₗ[k] CompletedTensor2 GV GV)
    (hfin : IsDegreeFiniteComul GV Δ) (X : CompletedTensor2 GV GV) (p q r : ℤ) {S : Finset ℤ}
    (hS : ∀ j : ℤ, comulSlice GV Δ j q r ≠ 0 → j ∈ S) :
    completedComulRight GV Δ hfin X p q r =
      ∑ j ∈ S, (TensorProduct.assoc k (GV.piece p) (GV.piece q) (GV.piece r)).symm
        ((comulSlice GV Δ j q r).lTensor (GV.piece p) (X p j)) := by
  simp only [completedComulRight, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, completedTensor2Proj_apply]
  refine Finset.sum_subset (fun j hj ↦ hS j ((hfin q r).mem_toFinset.mp hj)) fun j _ hjnot ↦ ?_
  have h0 : comulSlice GV Δ j q r = 0 := by
    by_contra hne; exact hjnot ((hfin q r).mem_toFinset.mpr hne)
  rw [h0, LinearMap.lTensor_zero, LinearMap.zero_apply, map_zero]

end CompletedMap

/-- Predicate that $(C, \bar{\Delta})$ is a completed cocommutative coassociative coalgebra on a
$\mathbb{Z}$-graded vector space $C$. -/
def IsCompletedCocommCoalgebra {k C : Type*} [Field k] [AddCommGroup C] [Module k C]
    (GC : ZGradedSpace k C) (Δbar : C →ₗ[k] CompletedTensor2 GC GC) : Prop :=
  ∃ hfin : IsDegreeFiniteComul GC Δbar,
    (∀ c : C, completedSwap GC (Δbar c) = Δbar c) ∧
    completedCoassocLeft GC Δbar hfin = completedCoassocRight GC Δbar hfin

/-- Equational characterization of `IsCompletedCocommCoalgebra`. -/
@[simp, grind =] theorem isCompletedCocommCoalgebra_iff {k C : Type*} [Field k] [AddCommGroup C]
    [Module k C] (GC : ZGradedSpace k C) (Δbar : C →ₗ[k] CompletedTensor2 GC GC) :
    IsCompletedCocommCoalgebra GC Δbar ↔
      ∃ hfin : IsDegreeFiniteComul GC Δbar,
        (∀ c : C, completedSwap GC (Δbar c) = Δbar c) ∧
        completedCoassocLeft GC Δbar hfin = completedCoassocRight GC Δbar hfin := Iff.rfl

/-- Bundled completed cocommutative coassociative coalgebra over a field $k$. -/
structure CompletedCocommCoalgebra (k C : Type*) [Field k] [AddCommGroup C] [Module k C] extends
    ZGradedSpace k C where
  /-- Completed coproduct $\bar{\Delta} : C \to_k C\,\hat{\otimes}\,C$. -/
  comul : C →ₗ[k] CompletedTensor2 toZGradedSpace toZGradedSpace
  /-- Degree-finiteness of `comul`. -/
  degree_finite : IsDegreeFiniteComul toZGradedSpace comul
  /-- Completed cocommutativity $\hat{\tau}\bar{\Delta} = \bar{\Delta}$. -/
  cocomm : ∀ c : C, completedSwap toZGradedSpace (comul c) = comul c
  /-- Completed coassociativity
  $(\bar{\Delta}\,\hat{\otimes}\,\mathrm{id})\bar{\Delta} =
  (\mathrm{id}\,\hat{\otimes}\,\bar{\Delta})\bar{\Delta}$. -/
  coassoc : completedCoassocLeft toZGradedSpace comul degree_finite =
    completedCoassocRight toZGradedSpace comul degree_finite

/-- Predicate that $(A, \hat{\Delta})$ is a completed anti-Leibniz coalgebra on a
$\mathbb{Z}$-graded vector space $A$. -/
def IsCompletedAntiLeibnizCoalgebra {k A : Type*} [Field k] [AddCommGroup A] [Module k A]
    (GA : ZGradedSpace k A) (Δ : A →ₗ[k] CompletedTensor2 GA GA) : Prop :=
  ∃ hfin : IsDegreeFiniteComul GA Δ,
    ∀ a : A, completedCoassocLeft GA Δ hfin a + completedCoassocRight GA Δ hfin a +
      completedSwap12 GA (completedCoassocRight GA Δ hfin a) = 0

/-- Equational characterization of `IsCompletedAntiLeibnizCoalgebra`. -/
@[simp, grind =] theorem isCompletedAntiLeibnizCoalgebra_iff {k A : Type*} [Field k]
    [AddCommGroup A] [Module k A] (GA : ZGradedSpace k A) (Δ : A →ₗ[k] CompletedTensor2 GA GA) :
    IsCompletedAntiLeibnizCoalgebra GA Δ ↔
      ∃ hfin : IsDegreeFiniteComul GA Δ,
        ∀ a : A, completedCoassocLeft GA Δ hfin a + completedCoassocRight GA Δ hfin a +
          completedSwap12 GA (completedCoassocRight GA Δ hfin a) = 0 := Iff.rfl

/-- Bundled completed anti-Leibniz coalgebra over a field $k$. -/
structure CompletedAntiLeibnizCoalgebra (k A : Type*) [Field k] [AddCommGroup A] [Module k A]
    extends ZGradedSpace k A where
  /-- Completed coproduct $\hat{\Delta} : A \to_k A\,\hat{\otimes}\,A$. -/
  comul : A →ₗ[k] CompletedTensor2 toZGradedSpace toZGradedSpace
  /-- Degree-finiteness of `comul`. -/
  degree_finite : IsDegreeFiniteComul toZGradedSpace comul
  /-- Completed anti-Leibniz coidentity
  $(\hat{\Delta}\,\hat{\otimes}\,\mathrm{id})\hat{\Delta} +
  (\mathrm{id}\,\hat{\otimes}\,\hat{\Delta})\hat{\Delta} +
  (\hat{\tau}\,\hat{\otimes}\,\mathrm{id})(\mathrm{id}\,\hat{\otimes}\,\hat{\Delta})\hat{\Delta}
  = 0$. -/
  coalg_anti_leibniz : ∀ a : A,
    completedCoassocLeft toZGradedSpace comul degree_finite a +
      completedCoassocRight toZGradedSpace comul degree_finite a +
      completedSwap12 toZGradedSpace
        (completedCoassocRight toZGradedSpace comul degree_finite a) = 0

/-! ### Laurent polynomial coalgebra and affine completed anti-Leibniz coalgebras -/

private theorem laurent_single_eq_smul_T {k : Type*} [Field k] (i : ℤ) (c : k) :
    AddMonoidAlgebra.single i c = c • (LaurentPolynomial.T i : LaurentPolynomial k) := by
  rw [LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.single_eq_C_mul_T]

/-- Basis generator $\mathbb{t}^i$ viewed as an element of `(laurentGrading k).piece i`. -/
noncomputable def laurentGen (k : Type*) [Field k] (i : ℤ) : (laurentGrading k).piece i :=
  ⟨LaurentPolynomial.T i, mem_laurentPiece_T k i⟩

/-- Coercion of `laurentGen k i` to `LaurentPolynomial k`. -/
@[simp] theorem laurentGen_coe (k : Type*) [Field k] (i : ℤ) :
    (laurentGen k i : LaurentPolynomial k) = LaurentPolynomial.T i := rfl

/-- Completed coproduct $\bar{\Delta} : k[\mathbb{t}, \mathbb{t}^{-1}] \to_k
k[\mathbb{t}, \mathbb{t}^{-1}]\,\hat{\otimes}\,k[\mathbb{t}, \mathbb{t}^{-1}]$ defined by
$\bar{\Delta}(\mathbb{t}^m) = \sum_{i \in \mathbb{Z}} \mathbb{t}^i \otimes \mathbb{t}^{m - i}$. -/
noncomputable def laurentComul (k : Type*) [Field k] :
    LaurentPolynomial k →ₗ[k] CompletedTensor2 (laurentGrading k) (laurentGrading k) :=
  LinearMap.pi fun i ↦ LinearMap.pi fun j ↦
    (LinearMap.toSpanSingleton k
        ((laurentGrading k).piece i ⊗[k] (laurentGrading k).piece j)
        (laurentGen k i ⊗ₜ[k] laurentGen k j)).comp
      ((Finsupp.lapply (R := k) (i + j)).comp (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap)

/-- Evaluation of `laurentComul` on an arbitrary Laurent polynomial. -/
@[simp, grind =] theorem laurentComul_apply {k : Type*} [Field k] (p : LaurentPolynomial k)
    (i j : ℤ) :
    laurentComul k p i j = p.coeff (i + j) • (laurentGen k i ⊗ₜ[k] laurentGen k j) := rfl

/-- Evaluation of `laurentComul` on Laurent monomials $\mathbb{t}^m$: the $(i, j)$-component is
$\mathbb{t}^i \otimes \mathbb{t}^j$ when $i + j = m$ and $0$ otherwise. -/
theorem laurentComul_T {k : Type*} [Field k] (m i j : ℤ) :
    laurentComul k (LaurentPolynomial.T m) i j =
      if i + j = m then laurentGen k i ⊗ₜ[k] laurentGen k j else 0 := by
  rw [laurentComul_apply, LaurentPolynomial.T_apply]
  by_cases h : i + j = m
  · rw [ite_eq_left_iff.mpr fun hm ↦ absurd h.symm hm,
      ite_eq_left_iff.mpr fun hm ↦ absurd h hm, one_smul]
  · rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm.symm h,
      ite_eq_right_iff.mpr fun hm ↦ absurd hm h, zero_smul]

private theorem laurentComul_slice_eq_zero_of_ne {k : Type*} [Field k] {i m n : ℤ}
    (hne : i ≠ m + n) : comulSlice (laurentGrading k) (laurentComul k) i m n = 0 :=
  LinearMap.ext fun x ↦ by
    obtain ⟨c, hc⟩ := mem_laurentPiece_iff.mp x.2
    change laurentComul k x.1 m n = 0
    rw [← hc, laurentComul_apply, ← laurent_single_eq_smul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (Ne.symm hne), zero_smul]

/-- Degree-finiteness of `laurentComul`. -/
theorem isDegreeFiniteComul_laurentComul (k : Type*) [Field k] :
    IsDegreeFiniteComul (laurentGrading k) (laurentComul k) := fun p q ↦
  (Set.finite_singleton (p + q)).subset fun _ hi ↦
    Classical.byContradiction fun hne ↦ hi (laurentComul_slice_eq_zero_of_ne hne)

/-- `laurentComul k` makes `LaurentPolynomial k` a completed cocommutative coassociative
coalgebra. -/
theorem isCompletedCocommCoalgebra_laurentComul (k : Type*) [Field k] :
    IsCompletedCocommCoalgebra (laurentGrading k) (laurentComul k) := by
  refine ⟨isDegreeFiniteComul_laurentComul k, fun _ ↦ funext fun i ↦ funext fun j ↦ ?_, ?_⟩
  · rw [completedSwap_apply, laurentComul_apply, laurentComul_apply, map_smul,
      TensorProduct.comm_tmul, add_comm j i]
  · refine LinearMap.ext fun f ↦ funext fun p ↦ funext fun q ↦ funext fun r ↦ ?_
    rw [completedCoassocLeft_apply, completedCoassocRight_apply,
      completedComulLeft_apply_eq_sum (laurentGrading k) (laurentComul k) _ _ p q r (S := {p + q})
        (fun _ hi ↦ Finset.mem_singleton.mpr <|
          Classical.byContradiction fun hne ↦ hi (laurentComul_slice_eq_zero_of_ne hne)),
      completedComulRight_apply_eq_sum (laurentGrading k) (laurentComul k) _ _ p q r (S := {q + r})
        (fun _ hj ↦ Finset.mem_singleton.mpr <|
          Classical.byContradiction fun hne ↦ hj (laurentComul_slice_eq_zero_of_ne hne)),
      Finset.sum_singleton, Finset.sum_singleton, laurentComul_apply, laurentComul_apply,
      map_smul, map_smul, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      comulSlice_apply, comulSlice_apply, laurentGen_coe, laurentGen_coe,
      laurentComul_T, laurentComul_T]
    simp only [ite_true, TensorProduct.smul_tmul', TensorProduct.assoc_symm_tmul, add_assoc]

/-- The bundled Laurent polynomial completed cocommutative coalgebra
$(k[\mathbb{t}, \mathbb{t}^{-1}], \bar{\Delta})$. -/
noncomputable def laurentCompletedCoalgebra (k : Type*) [Field k] :
    CompletedCocommCoalgebra k (LaurentPolynomial k) where
  toZGradedSpace := laurentGrading k
  comul := laurentComul k
  degree_finite := isDegreeFiniteComul_laurentComul k
  cocomm := (isCompletedCocommCoalgebra_laurentComul k).choose_spec.1
  coassoc := (isCompletedCocommCoalgebra_laurentComul k).choose_spec.2

section AffineCoalgebra
variable {k : Type*} [Field k] (A : Type*) [NonUnitalNonAssocRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [FiniteDimensional k A]
  {C : Type*} [NonUnitalNonAssocRing C] [Module k C] [IsScalarTower k C C] [SMulCommClass k C C]
  (GC : ZGradedSpace k C)

/-- Bidegree-$(i, j)$ shuffle map $(A \otimes_k A) \to_k (C_i \otimes_k C_j) \to_k
(A \otimes_k C)_i \otimes_k (A \otimes_k C)_j$. -/
noncomputable def tensorBullet2Piece (i j : ℤ) :
    (A ⊗[k] A) →ₗ[k] (GC.piece i ⊗[k] GC.piece j) →ₗ[k]
      (affineGrading A GC).piece i ⊗[k] (affineGrading A GC).piece j :=
  TensorProduct.curry <|
    (TensorProduct.map (affineGradingPieceEquiv A GC i).toLinearMap
        (affineGradingPieceEquiv A GC j).toLinearMap).comp
      (TensorProduct.tensorTensorTensorComm k A A (GC.piece i) (GC.piece j)).toLinearMap

/-- Evaluation of `tensorBullet2Piece` on pure tensors. -/
@[simp, grind =] theorem tensorBullet2Piece_tmul (i j : ℤ) (a₁ a₂ : A) (c₁ : GC.piece i)
    (c₂ : GC.piece j) :
    tensorBullet2Piece A GC i j (a₁ ⊗ₜ[k] a₂) (c₁ ⊗ₜ[k] c₂) =
      affineGradingPieceEquiv A GC i (a₁ ⊗ₜ[k] c₁) ⊗ₜ[k]
        affineGradingPieceEquiv A GC j (a₂ ⊗ₜ[k] c₂) := rfl

/-- Global $2$-fold shuffle product $t \bullet X$ in
$(A \otimes_k C)\,\hat{\otimes}\,(A \otimes_k C)$ for $t \in A \otimes_k A$ and
$X \in C\,\hat{\otimes}\,C$. -/
noncomputable def completedBullet2 :
    (A ⊗[k] A) →ₗ[k] CompletedTensor2 GC GC →ₗ[k]
      CompletedTensor2 (affineGrading A GC) (affineGrading A GC) :=
  LinearMap.mk₂ k (fun (t : A ⊗[k] A) (X : CompletedTensor2 GC GC) i j ↦
      tensorBullet2Piece A GC i j t (X i j))
    (fun (t₁ t₂ : A ⊗[k] A) (X : CompletedTensor2 GC GC) ↦ funext fun i ↦ funext fun j ↦ by
      change tensorBullet2Piece A GC i j (t₁ + t₂) (X i j) =
        tensorBullet2Piece A GC i j t₁ (X i j) + tensorBullet2Piece A GC i j t₂ (X i j)
      rw [map_add, LinearMap.add_apply])
    (fun (c : k) (t : A ⊗[k] A) (X : CompletedTensor2 GC GC) ↦ funext fun i ↦ funext fun j ↦ by
      change tensorBullet2Piece A GC i j (c • t) (X i j) = c • tensorBullet2Piece A GC i j t (X i j)
      rw [map_smul, LinearMap.smul_apply])
    (fun (t : A ⊗[k] A) (X₁ X₂ : CompletedTensor2 GC GC) ↦ funext fun i ↦ funext fun j ↦ by
      change tensorBullet2Piece A GC i j t (X₁ i j + X₂ i j) =
        tensorBullet2Piece A GC i j t (X₁ i j) + tensorBullet2Piece A GC i j t (X₂ i j)
      rw [map_add])
    (fun (c : k) (t : A ⊗[k] A) (X : CompletedTensor2 GC GC) ↦ funext fun i ↦ funext fun j ↦ by
      change tensorBullet2Piece A GC i j t (c • X i j) = c • tensorBullet2Piece A GC i j t (X i j)
      rw [map_smul])

/-- Evaluation of `completedBullet2`. -/
@[simp, grind =] theorem completedBullet2_apply (t : A ⊗[k] A) (X : CompletedTensor2 GC GC)
    (i j : ℤ) :
    completedBullet2 A GC t X i j = tensorBullet2Piece A GC i j t (X i j) := rfl

/-- Tridegree-$(p, q, r)$ shuffle map $((A \otimes_k A) \otimes_k A) \to_k
((C_p \otimes_k C_q) \otimes_k C_r) \to_k
((A \otimes_k C)_p \otimes_k (A \otimes_k C)_q) \otimes_k (A \otimes_k C)_r$. -/
noncomputable def tensorBullet3Piece (p q r : ℤ) :
    ((A ⊗[k] A) ⊗[k] A) →ₗ[k] ((GC.piece p ⊗[k] GC.piece q) ⊗[k] GC.piece r) →ₗ[k]
      ((affineGrading A GC).piece p ⊗[k] (affineGrading A GC).piece q) ⊗[k]
        (affineGrading A GC).piece r :=
  TensorProduct.curry <|
    (TensorProduct.map
        (TensorProduct.lift (tensorBullet2Piece A GC p q))
        (affineGradingPieceEquiv A GC r).toLinearMap).comp
      (TensorProduct.tensorTensorTensorComm k (A ⊗[k] A) A
        (GC.piece p ⊗[k] GC.piece q) (GC.piece r)).toLinearMap

/-- Evaluation of `tensorBullet3Piece` on pure tensors. -/
@[simp, grind =] theorem tensorBullet3Piece_tmul (p q r : ℤ) (a₁ a₂ a₃ : A)
    (c₁ : GC.piece p) (c₂ : GC.piece q) (c₃ : GC.piece r) :
    tensorBullet3Piece A GC p q r ((a₁ ⊗ₜ[k] a₂) ⊗ₜ[k] a₃) ((c₁ ⊗ₜ[k] c₂) ⊗ₜ[k] c₃) =
      (affineGradingPieceEquiv A GC p (a₁ ⊗ₜ[k] c₁) ⊗ₜ[k]
          affineGradingPieceEquiv A GC q (a₂ ⊗ₜ[k] c₂)) ⊗ₜ[k]
        affineGradingPieceEquiv A GC r (a₃ ⊗ₜ[k] c₃) := by
  rw [tensorBullet3Piece, TensorProduct.curry_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.tensorTensorTensorComm_tmul,
    TensorProduct.map_tmul, TensorProduct.lift.tmul, tensorBullet2Piece_tmul,
    LinearEquiv.coe_toLinearMap]

/-- Global $3$-fold shuffle product $t \bullet Y \in (A \otimes_k C)^{\hat{\otimes} 3}$ for
$t \in (A \otimes_k A) \otimes_k A$ and $Y \in C^{\hat{\otimes} 3}$. -/
noncomputable def completedBullet3 :
    ((A ⊗[k] A) ⊗[k] A) →ₗ[k] CompletedTensor3 GC →ₗ[k]
      CompletedTensor3 (affineGrading A GC) :=
  LinearMap.mk₂ k (fun (t : (A ⊗[k] A) ⊗[k] A) (Y : CompletedTensor3 GC) p q r ↦
      tensorBullet3Piece A GC p q r t (Y p q r))
    (fun (t₁ t₂ : (A ⊗[k] A) ⊗[k] A) (Y : CompletedTensor3 GC) ↦
      funext fun p ↦ funext fun q ↦ funext fun r ↦ by
        change tensorBullet3Piece A GC p q r (t₁ + t₂) (Y p q r) =
          tensorBullet3Piece A GC p q r t₁ (Y p q r) + tensorBullet3Piece A GC p q r t₂ (Y p q r)
        rw [map_add, LinearMap.add_apply])
    (fun (c : k) (t : (A ⊗[k] A) ⊗[k] A) (Y : CompletedTensor3 GC) ↦
      funext fun p ↦ funext fun q ↦ funext fun r ↦ by
        change tensorBullet3Piece A GC p q r (c • t) (Y p q r) =
          c • tensorBullet3Piece A GC p q r t (Y p q r)
        rw [map_smul, LinearMap.smul_apply])
    (fun (t : (A ⊗[k] A) ⊗[k] A) (Y₁ Y₂ : CompletedTensor3 GC) ↦
      funext fun p ↦ funext fun q ↦ funext fun r ↦ by
        change tensorBullet3Piece A GC p q r t (Y₁ p q r + Y₂ p q r) =
          tensorBullet3Piece A GC p q r t (Y₁ p q r) + tensorBullet3Piece A GC p q r t (Y₂ p q r)
        rw [map_add])
    (fun (c : k) (t : (A ⊗[k] A) ⊗[k] A) (Y : CompletedTensor3 GC) ↦
      funext fun p ↦ funext fun q ↦ funext fun r ↦ by
        change tensorBullet3Piece A GC p q r t (c • Y p q r) =
          c • tensorBullet3Piece A GC p q r t (Y p q r)
        rw [map_smul])

/-- Evaluation of `completedBullet3`. -/
@[simp, grind =] theorem completedBullet3_apply (t : (A ⊗[k] A) ⊗[k] A) (Y : CompletedTensor3 GC)
    (p q r : ℤ) :
    completedBullet3 A GC t Y p q r = tensorBullet3Piece A GC p q r t (Y p q r) := rfl

variable {A GC}

/-- Degree-finiteness of `affineMap φ ψ` whenever `ψ` satisfies `HasDegreeFinitePreimage`. -/
theorem hasDegreeFinitePreimage_affineMap (φ : A →ₗ[k] A) {ψ : C →ₗ[k] C}
    (hψ : HasDegreeFinitePreimage GC GC ψ) :
    HasDegreeFinitePreimage (affineGrading A GC) (affineGrading A GC) (affineMap φ ψ) := fun i' ↦
  (hψ i').subset fun i hi h0 ↦ hi <| LinearMap.ext fun z ↦ by
    obtain ⟨t, rfl⟩ := (affineGradingPieceEquiv A GC i).surjective z
    change mapSlice (affineGrading A GC) (affineGrading A GC) (affineMap φ ψ) i i'
      (affineGradingPieceEquiv A GC i t) = 0
    refine TensorProduct.inductionOn t (fun a y ↦ ?_) (fun u v hu hv ↦ by
      simp only [map_add, hu, hv, add_zero])
    rw [mapSlice_apply, affineGradingPieceEquiv_coe_tmul, affineMap_affineTmul,
      affineGrading_proj_affineTmul]
    have hy0 : GC.proj i' (ψ y.1) = 0 := LinearMap.congr_fun h0 y
    rw [hy0, TensorProduct.tmul_zero, map_zero]; rfl

private theorem mapSlice_affineMap_eq (φ : A →ₗ[k] A) (ψ : C →ₗ[k] C) (p p' : ℤ)
    (a : A) (y : GC.piece p) :
    mapSlice (affineGrading A GC) (affineGrading A GC) (affineMap φ ψ) p p'
        (affineGradingPieceEquiv A GC p (a ⊗ₜ[k] y)) =
      affineGradingPieceEquiv A GC p' (φ a ⊗ₜ[k] mapSlice GC GC ψ p p' y) := by
  rw [mapSlice_apply, affineGradingPieceEquiv_coe_tmul, affineMap_affineTmul,
    affineGrading_proj_affineTmul]; rfl

private theorem map_tensorBullet2Piece (φ₁ φ₂ : A →ₗ[k] A) (ψ₁ ψ₂ : C →ₗ[k] C)
    (i i' j j' : ℤ) (t : A ⊗[k] A) (w : GC.piece i ⊗[k] GC.piece j) :
    TensorProduct.map
        (mapSlice (affineGrading A GC) (affineGrading A GC) (affineMap φ₁ ψ₁) i i')
        (mapSlice (affineGrading A GC) (affineGrading A GC) (affineMap φ₂ ψ₂) j j')
        (tensorBullet2Piece A GC i j t w) =
      tensorBullet2Piece A GC i' j' (TensorProduct.map φ₁ φ₂ t)
        (TensorProduct.map (mapSlice GC GC ψ₁ i i') (mapSlice GC GC ψ₂ j j') w) := by
  refine TensorProduct.inductionOn t (fun a₁ a₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, LinearMap.add_apply, hu, hv]
  refine TensorProduct.inductionOn w (fun c₁ c₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, hu, hv]
  rw [tensorBullet2Piece_tmul, TensorProduct.map_tmul, mapSlice_affineMap_eq,
    mapSlice_affineMap_eq, TensorProduct.map_tmul, TensorProduct.map_tmul, tensorBullet2Piece_tmul]

/-- Intertwining of `completedMap` of `affineMap`s with `completedBullet2`. -/
theorem completedMap_affineMap_bullet2 (φ₁ φ₂ : A →ₗ[k] A) {ψ₁ ψ₂ : C →ₗ[k] C}
    (hψ₁ : HasDegreeFinitePreimage GC GC ψ₁) (hψ₂ : HasDegreeFinitePreimage GC GC ψ₂)
    (h₁ : HasDegreeFinitePreimage (affineGrading A GC) (affineGrading A GC) (affineMap φ₁ ψ₁))
    (h₂ : HasDegreeFinitePreimage (affineGrading A GC) (affineGrading A GC) (affineMap φ₂ ψ₂))
    (t : A ⊗[k] A) (X : CompletedTensor2 GC GC) :
    completedMap (affineMap φ₁ ψ₁) h₁ (affineMap φ₂ ψ₂) h₂ (completedBullet2 A GC t X) =
      completedBullet2 A GC (TensorProduct.map φ₁ φ₂ t) (completedMap ψ₁ hψ₁ ψ₂ hψ₂ X) := by
  funext i' j'
  have hSu_C : ∀ i, mapSlice GC GC ψ₁ i i' ≠ 0 → i ∈ (hψ₁ i').toFinset :=
    fun i hi ↦ (hψ₁ i').mem_toFinset.mpr hi
  have hSv_C : ∀ j, mapSlice GC GC ψ₂ j j' ≠ 0 → j ∈ (hψ₂ j').toFinset :=
    fun j hj ↦ (hψ₂ j').mem_toFinset.mpr hj
  have hSu_A : ∀ i, mapSlice (affineGrading A GC) (affineGrading A GC) (affineMap φ₁ ψ₁) i i' ≠ 0 →
      i ∈ (hψ₁ i').toFinset := fun i hi ↦ hSu_C i fun h0 ↦ hi <| LinearMap.ext fun z ↦ by
    obtain ⟨w, rfl⟩ := (affineGradingPieceEquiv A GC i).surjective z
    change mapSlice (affineGrading A GC) (affineGrading A GC) (affineMap φ₁ ψ₁) i i'
      (affineGradingPieceEquiv A GC i w) = 0
    refine TensorProduct.inductionOn w (fun a y ↦ ?_) (fun u v hu hv ↦ by
      simp only [map_add, hu, hv, add_zero])
    rw [mapSlice_affineMap_eq, LinearMap.congr_fun h0 y, LinearMap.zero_apply,
      TensorProduct.tmul_zero, map_zero]
  have hSv_A : ∀ j, mapSlice (affineGrading A GC) (affineGrading A GC) (affineMap φ₂ ψ₂) j j' ≠ 0 →
      j ∈ (hψ₂ j').toFinset := fun j hj ↦ hSv_C j fun h0 ↦ hj <| LinearMap.ext fun z ↦ by
    obtain ⟨w, rfl⟩ := (affineGradingPieceEquiv A GC j).surjective z
    change mapSlice (affineGrading A GC) (affineGrading A GC) (affineMap φ₂ ψ₂) j j'
      (affineGradingPieceEquiv A GC j w) = 0
    refine TensorProduct.inductionOn w (fun a y ↦ ?_) (fun u v hu hv ↦ by
      simp only [map_add, hu, hv, add_zero])
    rw [mapSlice_affineMap_eq, LinearMap.congr_fun h0 y, LinearMap.zero_apply,
      TensorProduct.tmul_zero, map_zero]
  rw [completedMap_apply_eq_sum _ h₁ _ h₂ _ i' j' hSu_A hSv_A, completedBullet2_apply,
    completedMap_apply_eq_sum _ hψ₁ _ hψ₂ _ i' j' hSu_C hSv_C, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [completedBullet2_apply, map_tensorBullet2Piece]

/-- Intertwining of `completedSwap` with `completedBullet2`. -/
theorem completedSwap_bullet2 (t : A ⊗[k] A) (X : CompletedTensor2 GC GC) :
    completedSwap (affineGrading A GC) (completedBullet2 A GC t X) =
      completedBullet2 A GC (TensorProduct.comm k A A t) (completedSwap GC X) := by
  funext i j; simp only [completedSwap_apply, completedBullet2_apply]
  refine TensorProduct.inductionOn t (fun a₁ a₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, LinearMap.add_apply, hu, hv]
  refine TensorProduct.inductionOn (X j i) (fun c₁ c₂ ↦ rfl) fun u v hu hv ↦ by
    simp only [map_add, hu, hv]

/-- Affine completed coproduct $\hat{\Delta} : A \otimes_k C \to_k
(A \otimes_k C)\,\hat{\otimes}\,(A \otimes_k C)$ defined by
$\hat{\Delta}(a \otimes c) = \Delta(a) \bullet \bar{\Delta}(c)$. -/
noncomputable def affineCompletedComul (Δ : A →ₗ[k] A ⊗[k] A)
    (Δbar : C →ₗ[k] CompletedTensor2 GC GC) :
    AffineAlg k A C →ₗ[k] CompletedTensor2 (affineGrading A GC) (affineGrading A GC) :=
  (TensorProduct.lift ((completedBullet2 A GC).compl₁₂ Δ Δbar)).comp
    (BilAlg.toVal (tensorMulBil k A C)).toLinearMap

/-- Evaluation of `affineCompletedComul` on pure tensors $a \otimes c$. -/
@[simp, grind =] theorem affineCompletedComul_affineTmul (Δ : A →ₗ[k] A ⊗[k] A)
    (Δbar : C →ₗ[k] CompletedTensor2 GC GC) (a : A) (c : C) :
    affineCompletedComul Δ Δbar (affineTmul k a c) = completedBullet2 A GC (Δ a) (Δbar c) := by
  rw [affineCompletedComul, affineTmul_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    BilAlg.toVal_ofVal, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply]

/-- Degree-finiteness of `affineCompletedComul Δ Δbar` whenever `Δbar` satisfies
`IsDegreeFiniteComul`. -/
theorem isDegreeFiniteComul_affineCompletedComul (Δ : A →ₗ[k] A ⊗[k] A)
    {Δbar : C →ₗ[k] CompletedTensor2 GC GC} (hC : IsDegreeFiniteComul GC Δbar) :
    IsDegreeFiniteComul (affineGrading A GC) (affineCompletedComul Δ Δbar) := fun p q ↦
  (hC p q).subset fun i hi h0 ↦ hi <| LinearMap.ext fun z ↦ by
    obtain ⟨t, rfl⟩ := (affineGradingPieceEquiv A GC i).surjective z
    change comulSlice (affineGrading A GC) (affineCompletedComul Δ Δbar) i p q
      (affineGradingPieceEquiv A GC i t) = 0
    refine TensorProduct.inductionOn t (fun a y ↦ ?_) fun u v hu hv ↦ by
      simp only [map_add, hu, hv, add_zero]
    rw [comulSlice_apply, affineGradingPieceEquiv_coe_tmul, affineCompletedComul_affineTmul,
      completedBullet2_apply, show Δbar y.1 p q = 0 from LinearMap.congr_fun h0 y, map_zero]

private theorem comulSlice_affine_eq (Δ : A →ₗ[k] A ⊗[k] A)
    (Δbar : C →ₗ[k] CompletedTensor2 GC GC) (i p q : ℤ) (a : A) (y : GC.piece i) :
    comulSlice (affineGrading A GC) (affineCompletedComul Δ Δbar) i p q
        (affineGradingPieceEquiv A GC i (a ⊗ₜ[k] y)) =
      tensorBullet2Piece A GC p q (Δ a) (comulSlice GC Δbar i p q y) := by
  rw [comulSlice_apply, affineGradingPieceEquiv_coe_tmul, affineCompletedComul_affineTmul,
    completedBullet2_apply, comulSlice_apply]

private theorem bullet2_tmul_eq_bullet3 (p q r : ℤ) (w₁ : A ⊗[k] A) (a₃ : A)
    (w₂ : GC.piece p ⊗[k] GC.piece q) (c₃ : GC.piece r) :
    tensorBullet2Piece A GC p q w₁ w₂ ⊗ₜ[k] affineGradingPieceEquiv A GC r (a₃ ⊗ₜ[k] c₃) =
      tensorBullet3Piece A GC p q r (w₁ ⊗ₜ[k] a₃) (w₂ ⊗ₜ[k] c₃) := by
  refine TensorProduct.inductionOn w₁ (fun b₁ b₂ ↦ ?_) fun u v hu hv ↦ by
    rw [map_add, LinearMap.add_apply, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add,
      LinearMap.add_apply, hu, hv]
  refine TensorProduct.inductionOn w₂ (fun d₁ d₂ ↦ ?_) fun u v hu hv ↦ by
    rw [map_add, TensorProduct.add_tmul, TensorProduct.add_tmul, map_add, hu, hv]
  rw [tensorBullet2Piece_tmul, tensorBullet3Piece_tmul]

private theorem assoc_symm_tmul_bullet2_eq_bullet3 (p q r : ℤ) (a₁ : A) (w₁ : A ⊗[k] A)
    (c₁ : GC.piece p) (w₂ : GC.piece q ⊗[k] GC.piece r) :
    (TensorProduct.assoc k ((affineGrading A GC).piece p) ((affineGrading A GC).piece q)
        ((affineGrading A GC).piece r)).symm
        (affineGradingPieceEquiv A GC p (a₁ ⊗ₜ[k] c₁) ⊗ₜ[k] tensorBullet2Piece A GC q r w₁ w₂) =
      tensorBullet3Piece A GC p q r ((TensorProduct.assoc k A A A).symm (a₁ ⊗ₜ[k] w₁))
        ((TensorProduct.assoc k (GC.piece p) (GC.piece q) (GC.piece r)).symm (c₁ ⊗ₜ[k] w₂)) := by
  refine TensorProduct.inductionOn w₁ (fun b₁ b₂ ↦ ?_) fun u v hu hv ↦ by
    rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add,
      map_add, map_add, LinearMap.add_apply, hu, hv]
  refine TensorProduct.inductionOn w₂ (fun d₁ d₂ ↦ ?_) fun u v hu hv ↦ by
    rw [map_add, TensorProduct.tmul_add, map_add, TensorProduct.tmul_add, map_add, map_add, hu, hv]
  rw [tensorBullet2Piece_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
    TensorProduct.assoc_symm_tmul, tensorBullet3Piece_tmul]

private theorem comm12_tensorBullet3Piece (p q r : ℤ) (t : (A ⊗[k] A) ⊗[k] A)
    (w : (GC.piece q ⊗[k] GC.piece p) ⊗[k] GC.piece r) :
    (TensorProduct.comm k ((affineGrading A GC).piece q)
        ((affineGrading A GC).piece p)).rTensor ((affineGrading A GC).piece r)
        (tensorBullet3Piece A GC q p r t w) =
      tensorBullet3Piece A GC p q r ((TensorProduct.comm k A A).rTensor A t)
        ((TensorProduct.comm k (GC.piece q) (GC.piece p)).rTensor (GC.piece r) w) := by
  refine TensorProduct.inductionOn t (fun ab a₃ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, LinearMap.add_apply, hu, hv]
  refine TensorProduct.inductionOn ab (fun a₁ a₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hu, hv]
  refine TensorProduct.inductionOn w (fun cd c₃ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, hu, hv]
  refine TensorProduct.inductionOn cd (fun c₁ c₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [TensorProduct.add_tmul, map_add, hu, hv]
  rw [tensorBullet3Piece_tmul, LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul,
    LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul, LinearEquiv.rTensor_tmul,
    TensorProduct.comm_tmul, tensorBullet3Piece_tmul]

private theorem rTensor_comulSlice_bullet2 (Δ : A →ₗ[k] A ⊗[k] A)
    (Δbar : C →ₗ[k] CompletedTensor2 GC GC) (i p q r : ℤ)
    (t : A ⊗[k] A) (w : GC.piece i ⊗[k] GC.piece r) :
    ((comulSlice (affineGrading A GC) (affineCompletedComul Δ Δbar) i p q).rTensor
        ((affineGrading A GC).piece r)) (tensorBullet2Piece A GC i r t w) =
      tensorBullet3Piece A GC p q r (Δ.rTensor A t)
        (((comulSlice GC Δbar i p q).rTensor (GC.piece r)) w) := by
  refine TensorProduct.inductionOn t (fun a₁ a₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, LinearMap.add_apply, hu, hv]
  refine TensorProduct.inductionOn w (fun c₁ c₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, hu, hv]
  rw [tensorBullet2Piece_tmul, LinearMap.rTensor_tmul, comulSlice_affine_eq,
    LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, bullet2_tmul_eq_bullet3]

private theorem assoc_lTensor_comulSlice_bullet2 (Δ : A →ₗ[k] A ⊗[k] A)
    (Δbar : C →ₗ[k] CompletedTensor2 GC GC) (j p q r : ℤ)
    (t : A ⊗[k] A) (w : GC.piece p ⊗[k] GC.piece j) :
    (TensorProduct.assoc k ((affineGrading A GC).piece p) ((affineGrading A GC).piece q)
        ((affineGrading A GC).piece r)).symm
        (((comulSlice (affineGrading A GC) (affineCompletedComul Δ Δbar) j q r).lTensor
            ((affineGrading A GC).piece p)) (tensorBullet2Piece A GC p j t w)) =
      tensorBullet3Piece A GC p q r ((TensorProduct.assoc k A A A).symm (Δ.lTensor A t))
        ((TensorProduct.assoc k (GC.piece p) (GC.piece q) (GC.piece r)).symm
          (((comulSlice GC Δbar j q r).lTensor (GC.piece p)) w)) := by
  refine TensorProduct.inductionOn t (fun a₁ a₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, LinearMap.add_apply, hu, hv]
  refine TensorProduct.inductionOn w (fun c₁ c₂ ↦ ?_) fun u v hu hv ↦ by
    simp only [map_add, hu, hv]
  rw [tensorBullet2Piece_tmul, LinearMap.lTensor_tmul, comulSlice_affine_eq,
    LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, assoc_symm_tmul_bullet2_eq_bullet3]

private theorem completedComulLeft_bullet2 (Δ : A →ₗ[k] A ⊗[k] A)
    {Δbar : C →ₗ[k] CompletedTensor2 GC GC} (hC : IsDegreeFiniteComul GC Δbar)
    (hAC : IsDegreeFiniteComul (affineGrading A GC) (affineCompletedComul Δ Δbar))
    (t : A ⊗[k] A) (X : CompletedTensor2 GC GC) :
    completedComulLeft (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC
        (completedBullet2 A GC t X) =
      completedBullet3 A GC (Δ.rTensor A t) (completedComulLeft GC Δbar hC X) := by
  funext p q r
  let S : Finset ℤ := (hC p q).toFinset
  have hS_C : ∀ i, comulSlice GC Δbar i p q ≠ 0 → i ∈ S := fun i hi ↦ (hC p q).mem_toFinset.mpr hi
  have hS_AC : ∀ i, comulSlice (affineGrading A GC) (affineCompletedComul Δ Δbar) i p q ≠ 0 →
      i ∈ S := fun i hi ↦ hS_C i fun h0 ↦ hi <| LinearMap.ext fun z ↦ by
    obtain ⟨w, rfl⟩ := (affineGradingPieceEquiv A GC i).surjective z
    change comulSlice (affineGrading A GC) (affineCompletedComul Δ Δbar) i p q
      (affineGradingPieceEquiv A GC i w) = 0
    refine TensorProduct.inductionOn w (fun a y ↦ ?_) fun u v hu hv ↦ by
      simp only [map_add, hu, hv, add_zero]
    rw [comulSlice_affine_eq, LinearMap.congr_fun h0 y, LinearMap.zero_apply, map_zero]
  rw [completedComulLeft_apply_eq_sum _ _ hAC _ p q r hS_AC, completedBullet3_apply,
    completedComulLeft_apply_eq_sum _ _ hC _ p q r hS_C, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [completedBullet2_apply]; exact rTensor_comulSlice_bullet2 Δ Δbar i p q r t (X i r)

private theorem completedComulRight_bullet2 (Δ : A →ₗ[k] A ⊗[k] A)
    {Δbar : C →ₗ[k] CompletedTensor2 GC GC} (hC : IsDegreeFiniteComul GC Δbar)
    (hAC : IsDegreeFiniteComul (affineGrading A GC) (affineCompletedComul Δ Δbar))
    (t : A ⊗[k] A) (X : CompletedTensor2 GC GC) :
    completedComulRight (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC
        (completedBullet2 A GC t X) =
      completedBullet3 A GC ((TensorProduct.assoc k A A A).symm (Δ.lTensor A t))
        (completedComulRight GC Δbar hC X) := by
  funext p q r
  let S : Finset ℤ := (hC q r).toFinset
  have hS_C : ∀ j, comulSlice GC Δbar j q r ≠ 0 → j ∈ S := fun j hj ↦ (hC q r).mem_toFinset.mpr hj
  have hS_AC : ∀ j, comulSlice (affineGrading A GC) (affineCompletedComul Δ Δbar) j q r ≠ 0 →
      j ∈ S := fun j hj ↦ hS_C j fun h0 ↦ hj <| LinearMap.ext fun z ↦ by
    obtain ⟨w, rfl⟩ := (affineGradingPieceEquiv A GC j).surjective z
    change comulSlice (affineGrading A GC) (affineCompletedComul Δ Δbar) j q r
      (affineGradingPieceEquiv A GC j w) = 0
    refine TensorProduct.inductionOn w (fun a y ↦ ?_) fun u v hu hv ↦ by
      simp only [map_add, hu, hv, add_zero]
    rw [comulSlice_affine_eq, LinearMap.congr_fun h0 y, LinearMap.zero_apply, map_zero]
  rw [completedComulRight_apply_eq_sum _ _ hAC _ p q r hS_AC, completedBullet3_apply,
    completedComulRight_apply_eq_sum _ _ hC _ p q r hS_C, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [completedBullet2_apply]; exact assoc_lTensor_comulSlice_bullet2 Δ Δbar j p q r t (X p j)

private theorem completedSwap12_bullet3 (t : (A ⊗[k] A) ⊗[k] A) (Y : CompletedTensor3 GC) :
    completedSwap12 (affineGrading A GC) (completedBullet3 A GC t Y) =
      completedBullet3 A GC ((TensorProduct.comm k A A).rTensor A t) (completedSwap12 GC Y) := by
  funext p q r; simp only [completedSwap12_apply, completedBullet3_apply]
  exact comm12_tensorBullet3Piece p q r t (Y q p r)

omit [IsScalarTower k C C] [SMulCommClass k C C] in
private theorem completedSwap12_coassocLeft_of_cocomm
    {Δbar : C →ₗ[k] CompletedTensor2 GC GC} (hfin : IsDegreeFiniteComul GC Δbar)
    (hcocomm : ∀ c : C, completedSwap GC (Δbar c) = Δbar c) (c : C) :
    completedSwap12 GC (completedCoassocLeft GC Δbar hfin c) =
      completedCoassocLeft GC Δbar hfin c := by
  funext p q r
  let S : Finset ℤ := (hfin p q).toFinset ∪ (hfin q p).toFinset
  have hSpq : ∀ i, comulSlice GC Δbar i p q ≠ 0 → i ∈ S := fun i hi ↦
    Finset.mem_union_left _ ((hfin p q).mem_toFinset.mpr hi)
  have hSqp : ∀ i, comulSlice GC Δbar i q p ≠ 0 → i ∈ S := fun i hi ↦
    Finset.mem_union_right _ ((hfin q p).mem_toFinset.mpr hi)
  simp only [completedSwap12_apply, completedCoassocLeft_apply]
  rw [completedComulLeft_apply_eq_sum GC Δbar hfin (Δbar c) q p r hSqp,
    completedComulLeft_apply_eq_sum GC Δbar hfin (Δbar c) p q r hSpq, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hslice : (TensorProduct.comm k (GC.piece q) (GC.piece p)).toLinearMap.comp
      (comulSlice GC Δbar i q p) = comulSlice GC Δbar i p q :=
    LinearMap.ext fun x ↦ congrFun (congrFun (hcocomm x.1) p) q
  refine TensorProduct.inductionOn (Δbar c i r) (fun u v ↦ ?_) fun x y hx hy ↦ by
    simp only [map_add, hx, hy]
  rw [LinearMap.rTensor_tmul, LinearEquiv.rTensor_tmul, LinearMap.rTensor_tmul]
  exact congrArg (· ⊗ₜ[k] v) (LinearMap.congr_fun hslice u)

private theorem completedBullet3_add_left (t₁ t₂ : (A ⊗[k] A) ⊗[k] A) (Y : CompletedTensor3 GC) :
    completedBullet3 A GC (t₁ + t₂) Y =
      completedBullet3 A GC t₁ Y + completedBullet3 A GC t₂ Y := by
  funext p q r
  change tensorBullet3Piece A GC p q r (t₁ + t₂) (Y p q r) =
    tensorBullet3Piece A GC p q r t₁ (Y p q r) + tensorBullet3Piece A GC p q r t₂ (Y p q r)
  rw [map_add, LinearMap.add_apply]

private theorem isCompletedAntiLeibniz_affineTmul {Δ : A →ₗ[k] A ⊗[k] A}
    {Δbar : C →ₗ[k] CompletedTensor2 GC GC} (hCfin : IsDegreeFiniteComul GC Δbar)
    (hcocomm : ∀ c : C, completedSwap GC (Δbar c) = Δbar c)
    (hcoassoc : completedCoassocLeft GC Δbar hCfin = completedCoassocRight GC Δbar hCfin)
    (hAC : IsDegreeFiniteComul (affineGrading A GC) (affineCompletedComul Δ Δbar))
    (a : A) (c : C) :
    completedCoassocLeft (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC
        (affineTmul k a c) +
      completedCoassocRight (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC
        (affineTmul k a c) +
      completedSwap12 (affineGrading A GC)
        (completedCoassocRight (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC
          (affineTmul k a c)) =
      completedBullet3 A GC
        (Δ.rTensor A (Δ a) + (TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a)) +
          (TensorProduct.comm k A A).rTensor A
            ((TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a))))
        (completedCoassocLeft GC Δbar hCfin c) := by
  have hL : completedCoassocLeft (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC
        (affineTmul k a c) =
      completedBullet3 A GC (Δ.rTensor A (Δ a)) (completedCoassocLeft GC Δbar hCfin c) := by
    rw [completedCoassocLeft_apply, affineCompletedComul_affineTmul,
      completedComulLeft_bullet2 Δ hCfin hAC, completedCoassocLeft_apply]
  have hcr : completedComulRight GC Δbar hCfin (Δbar c) =
      completedCoassocLeft GC Δbar hCfin c := (LinearMap.congr_fun hcoassoc c).symm
  have hR : completedCoassocRight (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC
        (affineTmul k a c) =
      completedBullet3 A GC ((TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a)))
        (completedCoassocLeft GC Δbar hCfin c) := by
    rw [completedCoassocRight_apply, affineCompletedComul_affineTmul,
      completedComulRight_bullet2 Δ hCfin hAC, hcr]
  have hS : completedSwap12 (affineGrading A GC)
        (completedCoassocRight (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC
          (affineTmul k a c)) =
      completedBullet3 A GC ((TensorProduct.comm k A A).rTensor A
        ((TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a))))
        (completedCoassocLeft GC Δbar hCfin c) :=
    (congrArg (completedSwap12 (affineGrading A GC)) hR).trans <|
      (completedSwap12_bullet3 _ _).trans <|
        congrArg (completedBullet3 A GC _) (completedSwap12_coassocLeft_of_cocomm hCfin hcocomm c)
  exact (congrArg₂ (· + ·) (congrArg₂ (· + ·) hL hR) hS).trans <|
    (congrArg (· + _) (completedBullet3_add_left _ _ _).symm).trans
      (completedBullet3_add_left _ _ _).symm

/-- Affinization of a finite-dimensional anti-Leibniz coalgebra $(A, \Delta)$ by a completed
cocommutative coalgebra $(C, \bar{\Delta})$ yields a completed anti-Leibniz coalgebra
$(A \otimes_k C, \hat{\Delta})$. -/
theorem isCompletedAntiLeibnizCoalgebra_affine {Δ : A →ₗ[k] A ⊗[k] A}
    (hA : IsAntiLeibnizCoalgebra Δ) {Δbar : C →ₗ[k] CompletedTensor2 GC GC}
    (hC : IsCompletedCocommCoalgebra GC Δbar) :
    IsCompletedAntiLeibnizCoalgebra (affineGrading A GC) (affineCompletedComul Δ Δbar) := by
  rcases hC with ⟨hCfin, hcocomm, hcoassoc⟩
  have hAC := isDegreeFiniteComul_affineCompletedComul Δ hCfin
  refine ⟨hAC, fun z ↦ ?_⟩
  let Φ : AffineAlg k A C →ₗ[k] CompletedTensor3 (affineGrading A GC) :=
    completedCoassocLeft (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC +
      completedCoassocRight (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC +
      (completedSwap12 (affineGrading A GC)).toLinearMap.comp
        (completedCoassocRight (affineGrading A GC) (affineCompletedComul Δ Δbar) hAC)
  have hΦ : ∀ w : AffineAlg k A C, Φ w = 0 := fun w ↦
    affineAlg_inductionOn (P := fun w ↦ Φ w = 0) w
      (fun a c ↦ (isCompletedAntiLeibniz_affineTmul hCfin hcocomm hcoassoc hAC a c).trans <| by
        rw [hA a, map_zero, LinearMap.zero_apply])
      (fun x y hx hy ↦ by rw [map_add, hx, hy, add_zero])
  exact hΦ z

end AffineCoalgebra

private noncomputable def laurentDegZeroProj {k : Type*} [Field k] (A : Type*)
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [FiniteDimensional k A] :
    (affineGrading A (laurentGrading k)).piece 0 →ₗ[k] A :=
  (TensorProduct.rid k A).toLinearMap.comp
    (((laurentGradingPieceEquiv k 0).toLinearMap.lTensor A).comp
      (affineGradingPieceEquiv A (laurentGrading k) 0).symm.toLinearMap)

private theorem laurentDegZeroProj_apply {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] [FiniteDimensional k A] (b : A) :
    laurentDegZeroProj A
        (affineGradingPieceEquiv A (laurentGrading k) 0 (b ⊗ₜ[k] laurentGen k 0)) = b := by
  have h3 : laurentGradingPieceEquiv k 0 (laurentGen k 0) = 1 := by
    rw [laurentGradingPieceEquiv_apply, laurentGen_coe, LaurentPolynomial.T_zero]
    simp
  rw [laurentDegZeroProj, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap]
  have hsymm := (affineGradingPieceEquiv A (laurentGrading k) 0).symm_apply_apply
    (b ⊗ₜ[k] laurentGen k 0)
  change (TensorProduct.rid k A) ((LinearMap.lTensor A (laurentGradingPieceEquiv k 0).toLinearMap)
    ((affineGradingPieceEquiv A (laurentGrading k) 0).symm
      (affineGradingPieceEquiv A (laurentGrading k) 0 (b ⊗ₜ[k] laurentGen k 0)))) = b
  rw [hsymm, LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, h3, TensorProduct.rid_tmul,
    one_smul]

/-- Injectivity of `completedBullet2 A (laurentGrading k) · (laurentComul k 1)` on
$A \otimes_k A$. -/
theorem eq_zero_of_completedBullet2_laurent_zero {k A : Type*} [Field k] [NonUnitalNonAssocRing A]
    [Module k A] [IsScalarTower k A A] [SMulCommClass k A A] [FiniteDimensional k A]
    (t : A ⊗[k] A)
    (h : completedBullet2 A (laurentGrading k) t (laurentComul k 1) = 0) : t = 0 := by
  have h00 : tensorBullet2Piece A (laurentGrading k) 0 0 t (laurentComul k 1 0 0) = 0 :=
    congrFun (congrFun h (0 : ℤ)) (0 : ℤ)
  have hl00 : laurentComul k (1 : LaurentPolynomial k) 0 0 =
      laurentGen k 0 ⊗ₜ[k] laurentGen k 0 := by
    rw [← LaurentPolynomial.T_zero, laurentComul_T, add_zero, ite_eq_left_iff]
    intro hne; exact absurd rfl hne
  rw [hl00] at h00
  let P₂ : (affineGrading A (laurentGrading k)).piece 0 ⊗[k]
      (affineGrading A (laurentGrading k)).piece 0 →ₗ[k] A ⊗[k] A :=
    TensorProduct.map (laurentDegZeroProj A) (laurentDegZeroProj A)
  have hP₂ : ∀ w : A ⊗[k] A,
      P₂ (tensorBullet2Piece A (laurentGrading k) 0 0 w (laurentGen k 0 ⊗ₜ[k] laurentGen k 0)) =
        w := fun w ↦
    TensorProduct.inductionOn w
      (fun a₁ a₂ ↦ by
        rw [tensorBullet2Piece_tmul, TensorProduct.map_tmul, laurentDegZeroProj_apply,
          laurentDegZeroProj_apply])
      (fun u v hu hv ↦ by rw [map_add, LinearMap.add_apply, map_add, hu, hv])
  have hres := congrArg P₂ h00
  rwa [hP₂ t, map_zero] at hres

private theorem isAntiLeibnizCoalgebra_of_completed_affine_laurent {k A : Type*} [Field k]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [FiniteDimensional k A] {Δ : A →ₗ[k] A ⊗[k] A}
    (h : IsCompletedAntiLeibnizCoalgebra (affineGrading A (laurentGrading k))
      (affineCompletedComul Δ (laurentComul k))) : IsAntiLeibnizCoalgebra Δ := by
  rcases h with ⟨hAC, hco⟩
  rcases isCompletedCocommCoalgebra_laurentComul k with ⟨hLfin, hcocomm, hcoassoc⟩
  intro a
  let t₃ : (A ⊗[k] A) ⊗[k] A :=
    Δ.rTensor A (Δ a) + (TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a)) +
      (TensorProduct.comm k A A).rTensor A
        ((TensorProduct.assoc k A A A).symm (Δ.lTensor A (Δ a)))
  have h1 : completedBullet3 A (laurentGrading k) t₃
      (completedCoassocLeft (laurentGrading k) (laurentComul k) hLfin 1) = 0 :=
    (isCompletedAntiLeibniz_affineTmul hLfin hcocomm hcoassoc hAC a 1).symm.trans
      (hco (affineTmul k a 1))
  have hz0 : completedBullet3 A (laurentGrading k) t₃
      (completedCoassocLeft (laurentGrading k) (laurentComul k) hLfin 1) 0 0 0 = 0 :=
    congrFun (congrFun (congrFun h1 (0 : ℤ)) (0 : ℤ)) (0 : ℤ)
  have hY000 : completedCoassocLeft (laurentGrading k) (laurentComul k) hLfin 1 0 0 0 =
      (laurentGen k 0 ⊗ₜ[k] laurentGen k 0) ⊗ₜ[k] laurentGen k 0 := by
    rw [completedCoassocLeft_apply, ← LaurentPolynomial.T_zero,
      completedComulLeft_apply_eq_sum (laurentGrading k) (laurentComul k) hLfin _ 0 0 0 (S := {0})
        (fun _ hi ↦ Finset.mem_singleton.mpr <|
          Classical.byContradiction fun hne ↦ hi (laurentComul_slice_eq_zero_of_ne hne)),
      Finset.sum_singleton]
    rw [laurentComul_T, zero_add, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
      LinearMap.rTensor_tmul, comulSlice_apply, laurentGen_coe, laurentComul_T, add_zero,
      ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne]
  rw [completedBullet3_apply, hY000] at hz0
  let P₃ := TensorProduct.map
    (TensorProduct.map (laurentDegZeroProj (k := k) A) (laurentDegZeroProj (k := k) A))
    (laurentDegZeroProj (k := k) A)
  have hP₃ : ∀ w : (A ⊗[k] A) ⊗[k] A,
      P₃ (tensorBullet3Piece A (laurentGrading k) 0 0 0 w
        ((laurentGen k 0 ⊗ₜ[k] laurentGen k 0) ⊗ₜ[k] laurentGen k 0)) = w := fun w ↦
    TensorProduct.inductionOn w
      (fun ab a₃ ↦ TensorProduct.inductionOn ab
        (fun a₁ a₂ ↦ by
          simp only [P₃, tensorBullet3Piece_tmul, TensorProduct.map_tmul, laurentDegZeroProj_apply])
        fun u v hu hv ↦ by simp only [TensorProduct.add_tmul, map_add, LinearMap.add_apply, hu, hv])
      fun u v hu hv ↦ by simp only [map_add, LinearMap.add_apply, hu, hv]
  have hres := congrArg P₃ hz0; rwa [hP₃ t₃, map_zero] at hres

/-- Over the Laurent polynomial completed coalgebra $(k[\mathbb{t}, \mathbb{t}^{-1}],
\bar{\Delta})$, $(A \otimes_k k[\mathbb{t}, \mathbb{t}^{-1}], \hat{\Delta})$ is a completed
anti-Leibniz coalgebra if and only if $(A, \Delta)$ is an anti-Leibniz coalgebra. -/
theorem isCompletedAntiLeibnizCoalgebra_affine_laurent_iff {k A : Type*} [Field k]
    [NonUnitalNonAssocRing A] [Module k A] [IsScalarTower k A A] [SMulCommClass k A A]
    [FiniteDimensional k A] (Δ : A →ₗ[k] A ⊗[k] A) :
    IsCompletedAntiLeibnizCoalgebra (affineGrading A (laurentGrading k))
        (affineCompletedComul Δ (laurentComul k)) ↔
      IsAntiLeibnizCoalgebra Δ :=
  ⟨isAntiLeibnizCoalgebra_of_completed_affine_laurent, fun hA ↦
    isCompletedAntiLeibnizCoalgebra_affine hA (isCompletedCocommCoalgebra_laurentComul k)⟩

end Papers.arxiv_2412_20028
