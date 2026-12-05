module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Grabowska, Paweł Korzeb, Kuba
   Krawczyk, "Tulczyjew triple on the Atiyah algebroid with connection", arXiv:2401.01700 (v1),
   https://arxiv.org/abs/2401.01700. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Adjoint.Smooth
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic

/-!
# Adjoint and Coadjoint Bundles of a Principal Bundle

Formalizes the algebraic coadjoint operators (`Ad^*_g`, `ad^*_X`), the adjoint bundle
`ad P = P ×_Ad 𝔤` with its fibrewise Lie bracket (`main.tex` L260), and the coadjoint bundle
`ad^* P = P ×_{Ad^*} 𝔤^*` with its natural duality pairing (`main.tex` §5), from
Grabowska–Korzeb–Krawczyk, *Tulczyjew triple on the Atiyah algebroid with connection*
(`arXiv:2401.01700v1`).

## Main declarations

* `AdDual`, `adDual`: dual adjoint operators `Ad^*_g A = A ∘ Ad_g` and `ad^*_X A = A ∘ ad_X`.
* `AdjointFiber`, `CoadjointFiber`: wrapper fibers carrying smooth left adjoint and coadjoint
  `G`-actions.
* `AdjointBundle`, `CoadjointBundle`: the associated bundles `ad P` and `ad^* P`.
* `adjointBundleBracket`, `adjointCoadjointPairing`: fibrewise Lie bracket on `ad P` and
  canonical pairing `ad^* P ×_B ad P → ℝ`.
-/

public section

noncomputable section

open Bundle Manifold MulOpposite TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2401_01700

/-! ### Algebraic coadjoint operators (`Ad^*` and `ad^*`) -/

section CoadjointOperators

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- The dual adjoint operator `Ad^*_g A := A ∘ Ad_g` (`main.tex` §5). -/
def AdDual [LieGroup IG 1 G] (g : G) (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    StrongDual ℝ (GroupLieAlgebra IG G) :=
  A.comp (Lie.adjointContinuousLinearMap (I := IG) g)

@[simp]
theorem AdDual_apply [LieGroup IG 1 G] (g : G) (A : StrongDual ℝ (GroupLieAlgebra IG G))
    (X : GroupLieAlgebra IG G) :
    AdDual (IG := IG) g A X = A (Lie.adjointContinuousLinearMap (I := IG) g X) :=
  (rfl)

@[simp]
theorem AdDual_one [LieGroup IG 1 G] (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    AdDual (IG := IG) (1 : G) A = A := by
  ext X; rw [AdDual_apply, Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply]

@[simp]
theorem AdDual_mul [LieGroup IG 1 G] (g h : G) (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    AdDual (IG := IG) (g * h) A = AdDual (IG := IG) h (AdDual (IG := IG) g A) := by
  ext X
  rw [AdDual_apply, AdDual_apply, AdDual_apply, Lie.adjointContinuousLinearMap_mul,
    ContinuousLinearMap.comp_apply]

private theorem adjoint_adjoint_inv [LieGroup IG 1 G] (g : G) (X : GroupLieAlgebra IG G) :
    Lie.adjointContinuousLinearMap (I := IG) g
        (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X) = X := by
  have h := DFunLike.congr_fun (Lie.adjointContinuousLinearMap_mul (I := IG) g g⁻¹).symm X
  simpa [mul_inv_cancel, Lie.adjointContinuousLinearMap_one] using h

private theorem adjoint_inv_adjoint [LieGroup IG 1 G] (g : G) (X : GroupLieAlgebra IG G) :
    Lie.adjointContinuousLinearMap (I := IG) g⁻¹
        (Lie.adjointContinuousLinearMap (I := IG) g X) = X := by
  have h := DFunLike.congr_fun (Lie.adjointContinuousLinearMap_mul (I := IG) g⁻¹ g).symm X
  simpa [inv_mul_cancel, Lie.adjointContinuousLinearMap_one] using h

theorem AdDual_apply_adjoint_inv [LieGroup IG 1 G] (g : G)
    (A : StrongDual ℝ (GroupLieAlgebra IG G)) (X : GroupLieAlgebra IG G) :
    AdDual (IG := IG) g A (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X) = A X := by
  rw [AdDual_apply, adjoint_adjoint_inv]

/-- The infinitesimal dual adjoint operator `ad^*_X A := A ∘ ad_X` (`main.tex` L230, L570). -/
def adDual [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]
    (X : GroupLieAlgebra IG G) (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    StrongDual ℝ (GroupLieAlgebra IG G) :=
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ A ⁅X, Y⁆, map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }

@[simp]
theorem adDual_apply [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]
    (X : GroupLieAlgebra IG G) (A : StrongDual ℝ (GroupLieAlgebra IG G))
    (Y : GroupLieAlgebra IG G) :
    let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
    let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
    adDual (IG := IG) X A Y = A ⁅X, Y⁆ := (rfl)

theorem adDual_apply_self [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]
    (X : GroupLieAlgebra IG G) (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    adDual (IG := IG) X A X = 0 := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  rw [adDual_apply, lie_self, map_zero]

theorem AdDual_adDual [FiniteDimensional ℝ EG] [LieGroup IG ∞ G]
    (g : G) (X : GroupLieAlgebra IG G) (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    AdDual (IG := IG) g (adDual (IG := IG) X A) =
      adDual (IG := IG) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X)
        (AdDual (IG := IG) g A) := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  ext Y
  rw [AdDual_apply, adDual_apply, adDual_apply, AdDual_apply,
    Lie.adjointContinuousLinearMap_lie (I := IG) g, adjoint_adjoint_inv]

end CoadjointOperators

/-! ### Adjoint and coadjoint bundles `ad P` and `ad^* P` -/

/-- Local wrapper around `GroupLieAlgebra IG G` carrying the smooth left adjoint `G`-action. -/
@[ext]
structure AdjointFiber {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] where
  /-- The underlying Lie algebra element. -/
  val : GroupLieAlgebra IG G

/-- Local wrapper around `StrongDual ℝ (GroupLieAlgebra IG G)` carrying the smooth left
coadjoint `G`-action `g • α = α ∘ Ad_{g⁻¹}`. -/
@[ext]
structure CoadjointFiber {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G] where
  /-- The underlying dual Lie algebra element. -/
  val : StrongDual ℝ (GroupLieAlgebra IG G)

namespace AdjointFiber

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

instance : Zero (AdjointFiber IG G) := ⟨⟨0⟩⟩
instance : Add (AdjointFiber IG G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (AdjointFiber IG G) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (AdjointFiber IG G) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (AdjointFiber IG G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (AdjointFiber IG G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℝ (AdjointFiber IG G) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

@[simp] theorem val_zero : (0 : AdjointFiber IG G).val = 0 := (rfl)
@[simp] theorem val_add (x y : AdjointFiber IG G) : (x + y).val = x.val + y.val := (rfl)
@[simp] theorem val_neg (x : AdjointFiber IG G) : (-x).val = -x.val := (rfl)
@[simp] theorem val_sub (x y : AdjointFiber IG G) : (x - y).val = x.val - y.val := (rfl)
@[simp] theorem val_smul_real (c : ℝ) (x : AdjointFiber IG G) : (c • x).val = c • x.val := (rfl)

instance : AddCommGroup (AdjointFiber IG G) :=
  Function.Injective.addCommGroup AdjointFiber.val (fun _ _ h ↦ AdjointFiber.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (AdjointFiber IG G) :=
  Function.Injective.module ℝ
    { toFun := AdjointFiber.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ AdjointFiber.ext h) (fun _ _ ↦ rfl)

/-- Linear equivalence identifying `AdjointFiber IG G` with the model space `EG`. -/
def valLinearEquiv : AdjointFiber IG G ≃ₗ[ℝ] EG :=
  { toFun := fun x ↦ x.val, invFun := fun v ↦ ⟨v⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

instance : NormedAddCommGroup (AdjointFiber IG G) :=
  NormedAddCommGroup.induced (AdjointFiber IG G) EG valLinearEquiv valLinearEquiv.injective

instance : NormedSpace ℝ (AdjointFiber IG G) :=
  NormedSpace.induced ℝ (AdjointFiber IG G) EG valLinearEquiv

/-- Canonical linear isometry equivalence `AdjointFiber IG G ≃ₗᵢ[ℝ] EG`. -/
def toModelEquiv : AdjointFiber IG G ≃ₗᵢ[ℝ] EG :=
  { toLinearEquiv := valLinearEquiv, norm_map' := fun _ ↦ rfl }

@[simp] theorem toModelEquiv_apply (x : AdjointFiber IG G) : toModelEquiv x = x.val := (rfl)
@[simp] theorem toModelEquiv_symm_apply (v : EG) :
    (toModelEquiv (IG := IG) (G := G)).symm v = ⟨v⟩ := (rfl)

instance [FiniteDimensional ℝ EG] : FiniteDimensional ℝ (AdjointFiber IG G) :=
  (valLinearEquiv (IG := IG) (G := G)).symm.finiteDimensional

instance : Bracket (AdjointFiber IG G) (AdjointFiber IG G) := ⟨fun x y ↦ ⟨⁅x.val, y.val⁆⟩⟩

@[simp] theorem val_bracket (x y : AdjointFiber IG G) : ⁅x, y⁆.val = ⁅x.val, y.val⁆ := (rfl)

instance [CompleteSpace EG] [LieGroup IG (minSmoothness ℝ 3) G] :
    LieRing (AdjointFiber IG G) where
  add_lie _ _ _ := AdjointFiber.ext (add_lie _ _ _)
  lie_add _ _ _ := AdjointFiber.ext (lie_add _ _ _)
  lie_self _ := AdjointFiber.ext (lie_self _)
  leibniz_lie _ _ _ := AdjointFiber.ext (leibniz_lie _ _ _)

instance [CompleteSpace EG] [LieGroup IG (minSmoothness ℝ 3) G] :
    LieAlgebra ℝ (AdjointFiber IG G) where
  lie_smul _ _ _ := AdjointFiber.ext (lie_smul _ _ _)

instance [LieGroup IG 1 G] : SMul G (AdjointFiber IG G) :=
  ⟨fun g x ↦ ⟨Lie.adjointContinuousLinearMap (I := IG) g x.val⟩⟩

@[simp] theorem val_smul [LieGroup IG 1 G] (g : G) (x : AdjointFiber IG G) :
    (g • x).val = Lie.adjointContinuousLinearMap (I := IG) g x.val := (rfl)

instance [LieGroup IG 1 G] : MulAction G (AdjointFiber IG G) where
  one_smul x := AdjointFiber.ext (by
    rw [val_smul, Lie.adjointContinuousLinearMap_one, ContinuousLinearMap.id_apply])
  mul_smul g h x := AdjointFiber.ext (by
    rw [val_smul, val_smul, val_smul, Lie.adjointContinuousLinearMap_mul,
      ContinuousLinearMap.comp_apply])

instance [LieGroup IG 1 G] : DistribMulAction G (AdjointFiber IG G) where
  smul_zero g := AdjointFiber.ext (by rw [val_smul, val_zero, map_zero])
  smul_add g x y :=
    AdjointFiber.ext (by rw [val_smul, val_add, val_add, val_smul, val_smul, map_add])

instance [LieGroup IG 1 G] : SMulCommClass G ℝ (AdjointFiber IG G) where
  smul_comm g c x :=
    AdjointFiber.ext (by rw [val_smul, val_smul_real, val_smul_real, val_smul, map_smul])

instance [LieGroup IG ∞ G] :
    ContMDiffSMul IG 𝓘(ℝ, AdjointFiber IG G) ∞ G (AdjointFiber IG G) where
  contMDiff_smul := by
    have h1 : ContMDiff (IG.prod 𝓘(ℝ, AdjointFiber IG G)) 𝓘(ℝ, EG →L[ℝ] EG) ∞
        (fun p : G × AdjointFiber IG G ↦
          (show EG →L[ℝ] EG from Lie.adjointContinuousLinearMap (I := IG) p.1)) :=
      (Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G)).comp
        (contMDiff_fst (I := IG) (J := 𝓘(ℝ, AdjointFiber IG G)))
    have h2 : ContMDiff (IG.prod 𝓘(ℝ, AdjointFiber IG G)) 𝓘(ℝ, EG) ∞
        (fun p : G × AdjointFiber IG G ↦ (toModelEquiv (IG := IG) (G := G)) p.2) :=
      (toModelEquiv (IG := IG) (G := G)).contDiff.comp_contMDiff
        (contMDiff_snd (I := IG) (J := 𝓘(ℝ, AdjointFiber IG G)))
    exact (toModelEquiv (IG := IG) (G := G)).symm.contDiff.comp_contMDiff (h1.clm_apply h2)

instance [LieGroup IG ∞ G] : ContinuousSMul G (AdjointFiber IG G) where
  continuous_smul :=
    (contMDiff_smul (I := IG) (I' := 𝓘(ℝ, AdjointFiber IG G)) (n := ∞)
      (G := G) (M := AdjointFiber IG G)).continuous

end AdjointFiber

namespace CoadjointFiber

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

instance : Zero (CoadjointFiber IG G) := ⟨⟨0⟩⟩
instance : Add (CoadjointFiber IG G) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (CoadjointFiber IG G) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (CoadjointFiber IG G) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance : SMul ℕ (CoadjointFiber IG G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℤ (CoadjointFiber IG G) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance : SMul ℝ (CoadjointFiber IG G) := ⟨fun c x ↦ ⟨c • x.val⟩⟩

@[simp] theorem val_zero : (0 : CoadjointFiber IG G).val = 0 := (rfl)
@[simp] theorem val_add (x y : CoadjointFiber IG G) : (x + y).val = x.val + y.val := (rfl)
@[simp] theorem val_neg (x : CoadjointFiber IG G) : (-x).val = -x.val := (rfl)
@[simp] theorem val_sub (x y : CoadjointFiber IG G) : (x - y).val = x.val - y.val := (rfl)
@[simp] theorem val_smul_real (c : ℝ) (x : CoadjointFiber IG G) : (c • x).val = c • x.val := (rfl)

instance : AddCommGroup (CoadjointFiber IG G) :=
  Function.Injective.addCommGroup CoadjointFiber.val (fun _ _ h ↦ CoadjointFiber.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (CoadjointFiber IG G) :=
  Function.Injective.module ℝ
    { toFun := CoadjointFiber.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ CoadjointFiber.ext h) (fun _ _ ↦ rfl)

/-- Linear equivalence identifying `CoadjointFiber IG G` with `StrongDual ℝ EG`. -/
def valLinearEquiv : CoadjointFiber IG G ≃ₗ[ℝ] StrongDual ℝ EG :=
  { toFun := fun x ↦ x.val, invFun := fun A ↦ ⟨A⟩, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

instance : NormedAddCommGroup (CoadjointFiber IG G) :=
  NormedAddCommGroup.induced (CoadjointFiber IG G) (StrongDual ℝ EG)
    valLinearEquiv valLinearEquiv.injective

instance : NormedSpace ℝ (CoadjointFiber IG G) :=
  NormedSpace.induced ℝ (CoadjointFiber IG G) (StrongDual ℝ EG) valLinearEquiv

/-- Canonical linear isometry equivalence `CoadjointFiber IG G ≃ₗᵢ[ℝ] StrongDual ℝ EG`. -/
def toStrongDualEquiv : CoadjointFiber IG G ≃ₗᵢ[ℝ] StrongDual ℝ EG :=
  { toLinearEquiv := valLinearEquiv, norm_map' := fun _ ↦ rfl }

@[simp] theorem toStrongDualEquiv_apply (x : CoadjointFiber IG G) :
    toStrongDualEquiv x = x.val := (rfl)
@[simp] theorem toStrongDualEquiv_symm_apply (A : StrongDual ℝ EG) :
    (toStrongDualEquiv (IG := IG) (G := G)).symm A = ⟨A⟩ := (rfl)

instance [FiniteDimensional ℝ EG] : FiniteDimensional ℝ (CoadjointFiber IG G) :=
  (valLinearEquiv (IG := IG) (G := G)).symm.finiteDimensional

instance [LieGroup IG 1 G] : SMul G (CoadjointFiber IG G) :=
  ⟨fun g α ↦ ⟨AdDual (IG := IG) g⁻¹ α.val⟩⟩

@[simp] theorem val_smul [LieGroup IG 1 G] (g : G) (α : CoadjointFiber IG G) :
    (g • α).val = AdDual (IG := IG) g⁻¹ α.val := (rfl)

instance [LieGroup IG 1 G] : MulAction G (CoadjointFiber IG G) where
  one_smul α := CoadjointFiber.ext (by rw [val_smul, inv_one, AdDual_one])
  mul_smul g h α :=
    CoadjointFiber.ext (by rw [val_smul, val_smul, val_smul, mul_inv_rev, AdDual_mul])

instance [LieGroup IG 1 G] : DistribMulAction G (CoadjointFiber IG G) where
  smul_zero g := CoadjointFiber.ext (by ext X; rw [val_smul, AdDual_apply]; rfl)
  smul_add g α β := CoadjointFiber.ext (by ext X; rw [val_smul, AdDual_apply]; rfl)

instance [LieGroup IG 1 G] : SMulCommClass G ℝ (CoadjointFiber IG G) where
  smul_comm g c α := CoadjointFiber.ext (by ext X; rw [val_smul, AdDual_apply]; rfl)

instance [LieGroup IG ∞ G] :
    ContMDiffSMul IG 𝓘(ℝ, CoadjointFiber IG G) ∞ G (CoadjointFiber IG G) where
  contMDiff_smul := by
    have h1 : ContMDiff (IG.prod 𝓘(ℝ, CoadjointFiber IG G)) 𝓘(ℝ, StrongDual ℝ EG) ∞
        (fun p : G × CoadjointFiber IG G ↦ (toStrongDualEquiv (IG := IG) (G := G)) p.2) :=
      (toStrongDualEquiv (IG := IG) (G := G)).contDiff.comp_contMDiff
        (contMDiff_snd (I := IG) (J := 𝓘(ℝ, CoadjointFiber IG G)))
    have h2 : ContMDiff (IG.prod 𝓘(ℝ, CoadjointFiber IG G)) 𝓘(ℝ, EG →L[ℝ] EG) ∞
        (fun p : G × CoadjointFiber IG G ↦
          (show EG →L[ℝ] EG from Lie.adjointContinuousLinearMap (I := IG) p.1⁻¹)) :=
      (Lie.contMDiff_adjointContinuousLinearMap (I := IG) (G := G)).comp
        ((contMDiff_inv IG ∞).comp (contMDiff_fst (I := IG) (J := 𝓘(ℝ, CoadjointFiber IG G))))
    exact (toStrongDualEquiv (IG := IG) (G := G)).symm.contDiff.comp_contMDiff (h1.clm_comp h2)

instance [LieGroup IG ∞ G] : ContinuousSMul G (CoadjointFiber IG G) where
  continuous_smul :=
    (contMDiff_smul (I := IG) (I' := 𝓘(ℝ, CoadjointFiber IG G)) (n := ∞)
      (G := G) (M := CoadjointFiber IG G)).continuous

end CoadjointFiber

/-- The **adjoint bundle** `ad P := P ×_Ad 𝔤` (`main.tex` L260). -/
abbrev AdjointBundle {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] : B → Type _ :=
  TauCeti.AssociatedBundle G P (AdjointFiber IG G)

/-- The **coadjoint bundle** `ad^* P := P ×_{Ad^*} 𝔤^*` (`main.tex` §5.1). -/
abbrev CoadjointBundle {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    {HG : Type*} [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    {B : Type*} [TopologicalSpace B]
    (P : B → Type*) [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] : B → Type _ :=
  TauCeti.AssociatedBundle G P (CoadjointFiber IG G)

section AdjointCoadjointBundles

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]

/-- The adjoint bundle `ad P` is a smooth vector bundle over `B`. -/
theorem contMDiffVectorBundle_adjointBundle [FiniteDimensional ℝ EG]
    [ContMDiffFiberBundle ∞ G P IB IG] :
    ContMDiffVectorBundle ∞ (AdjointFiber IG G) (AdjointBundle IG G P) IB :=
  TauCeti.AssociatedBundle.contMDiffVectorBundle IG

/-- The coadjoint bundle `ad^* P` is a smooth vector bundle over `B`. -/
theorem contMDiffVectorBundle_coadjointBundle [FiniteDimensional ℝ EG]
    [ContMDiffFiberBundle ∞ G P IB IG] :
    ContMDiffVectorBundle ∞ (CoadjointFiber IG G) (CoadjointBundle IG G P) IB :=
  TauCeti.AssociatedBundle.contMDiffVectorBundle IG

/-- Right-equivariance of quotient classes in `ad P`: `[p · g, Ad_{g⁻¹} X] = [p, X]`. -/
theorem mk_smul_adjoint {b : B} (p : P b) (g : G) (X : GroupLieAlgebra IG G) :
    AssociatedBundle.mk G (op g • p)
        (AdjointFiber.mk (IG := IG) (G := G) (Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X)) =
      AssociatedBundle.mk G p (AdjointFiber.mk (IG := IG) (G := G) X) := by
  rw [AssociatedBundle.mk_smul]
  exact congrArg (AssociatedBundle.mk G p) (AdjointFiber.ext (adjoint_adjoint_inv g X))

/-- Right-equivariance of quotient classes in `ad^* P`: `[p · g, Ad^*_g A] = [p, A]`. -/
theorem mk_smul_AdDual {b : B} (p : P b) (g : G) (A : StrongDual ℝ (GroupLieAlgebra IG G)) :
    AssociatedBundle.mk G (op g • p)
        (CoadjointFiber.mk (IG := IG) (G := G) (AdDual (IG := IG) g A)) =
      AssociatedBundle.mk G p (CoadjointFiber.mk (IG := IG) (G := G) A) := by
  rw [AssociatedBundle.mk_smul]
  congr 1; apply CoadjointFiber.ext; ext X
  rw [CoadjointFiber.val_smul, AdDual_apply, AdDual_apply_adjoint_inv]

/-- Fibrewise Lie bracket on `ad P`: `[[p, X], [p, Y]]_{ad P} = [p, [X, Y]_𝔤]` (`main.tex` L260).
-/
def adjointBundleBracket {b : B}
    (u v : AdjointBundle IG G P b) : AdjointBundle IG G P b :=
  let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  let e := AssociatedBundle.mkContinuousLinearEquiv ℝ G (P := P) (F := AdjointFiber IG G) p₀
  AssociatedBundle.mk G p₀ ⁅e.symm u, e.symm v⁆

@[simp]
theorem adjointBundleBracket_mk [CompleteSpace EG] {b : B} (p : P b) (X Y : AdjointFiber IG G) :
    adjointBundleBracket (IG := IG) (G := G) (P := P)
      (AssociatedBundle.mk G p X) (AssociatedBundle.mk G p Y) =
      AssociatedBundle.mk G p ⁅X, Y⁆ := by
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  dsimp only [adjointBundleBracket]
  set p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  rw [AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
    AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk]
  set g := TauCeti.PrincipalBundle.division G p₀ p
  have hlie : ⁅g • X, g • Y⁆ = g • ⁅X, Y⁆ :=
    AdjointFiber.ext (Lie.adjointContinuousLinearMap_lie (I := IG) g X.val Y.val).symm
  rw [hlie, ← AssociatedBundle.mk_smul, TauCeti.PrincipalBundle.smul_division]

/-- The fibrewise Lie bracket on `ad P` is skew-symmetric. -/
theorem adjointBundleBracket_skew [CompleteSpace EG] {b : B}
    (u v : AdjointBundle IG G P b) :
    adjointBundleBracket (IG := IG) (G := G) (P := P) u v =
      -adjointBundleBracket (IG := IG) (G := G) (P := P) v u := by
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨p, X, rfl⟩ := AssociatedBundle.exists_mk (G := G) (P := P) u
  obtain ⟨Y, rfl⟩ := (AssociatedBundle.mk_bijective (G := G) (P := P) p).2 v
  rw [adjointBundleBracket_mk, adjointBundleBracket_mk, ← lie_skew,
    ← neg_one_smul ℝ ⁅Y, X⁆, AssociatedBundle.mk_smul_scalar, neg_one_smul]

/-- The natural duality pairing between `ad^* P` and `ad P`: `⟨[p, A], [p, X]⟩ = A(X)`. -/
def adjointCoadjointPairing {b : B}
    (α : CoadjointBundle IG G P b) (u : AdjointBundle IG G P b) : ℝ :=
  let p₀ : P b := (FiberBundle.homeomorphAt G P b).symm 1
  let eA := AssociatedBundle.mkContinuousLinearEquiv ℝ G (P := P) (F := CoadjointFiber IG G) p₀
  let eX := AssociatedBundle.mkContinuousLinearEquiv ℝ G (P := P) (F := AdjointFiber IG G) p₀
  (eA.symm α).val (eX.symm u).val

@[simp]
theorem adjointCoadjointPairing_mk {b : B} (p : P b)
    (A : CoadjointFiber IG G) (X : AdjointFiber IG G) :
    adjointCoadjointPairing (IG := IG) (G := G) (P := P)
      (AssociatedBundle.mk G p A) (AssociatedBundle.mk G p X) = A.val X.val := by
  dsimp only [adjointCoadjointPairing]
  rw [AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
    AssociatedBundle.mkContinuousLinearEquiv_symm_apply_mk,
    CoadjointFiber.val_smul, AdjointFiber.val_smul, AdDual_apply, adjoint_inv_adjoint]

theorem adjointCoadjointPairing_add_left {b : B}
    (α β : CoadjointBundle IG G P b) (u : AdjointBundle IG G P b) :
    adjointCoadjointPairing (IG := IG) (G := G) (P := P) (α + β) u =
      adjointCoadjointPairing (IG := IG) (G := G) (P := P) α u +
        adjointCoadjointPairing (IG := IG) (G := G) (P := P) β u := by
  obtain ⟨p, A, rfl⟩ := AssociatedBundle.exists_mk (G := G) (P := P) α
  obtain ⟨B', rfl⟩ := (AssociatedBundle.mk_bijective (G := G) (P := P) p).2 β
  obtain ⟨X, rfl⟩ := (AssociatedBundle.mk_bijective (G := G) (P := P) p).2 u
  rw [← AssociatedBundle.mk_add, adjointCoadjointPairing_mk, adjointCoadjointPairing_mk,
    adjointCoadjointPairing_mk, CoadjointFiber.val_add, add_apply]

theorem adjointCoadjointPairing_add_right {b : B}
    (α : CoadjointBundle IG G P b) (u v : AdjointBundle IG G P b) :
    adjointCoadjointPairing (IG := IG) (G := G) (P := P) α (u + v) =
      adjointCoadjointPairing (IG := IG) (G := G) (P := P) α u +
        adjointCoadjointPairing (IG := IG) (G := G) (P := P) α v := by
  obtain ⟨p, A, rfl⟩ := AssociatedBundle.exists_mk (G := G) (P := P) α
  obtain ⟨X, rfl⟩ := (AssociatedBundle.mk_bijective (G := G) (P := P) p).2 u
  obtain ⟨Y, rfl⟩ := (AssociatedBundle.mk_bijective (G := G) (P := P) p).2 v
  rw [← AssociatedBundle.mk_add, adjointCoadjointPairing_mk, adjointCoadjointPairing_mk,
    adjointCoadjointPairing_mk, AdjointFiber.val_add, map_add]

theorem adjointCoadjointPairing_smul_left {b : B} (c : ℝ)
    (α : CoadjointBundle IG G P b) (u : AdjointBundle IG G P b) :
    adjointCoadjointPairing (IG := IG) (G := G) (P := P) (c • α) u =
      c * adjointCoadjointPairing (IG := IG) (G := G) (P := P) α u := by
  obtain ⟨p, A, rfl⟩ := AssociatedBundle.exists_mk (G := G) (P := P) α
  obtain ⟨X, rfl⟩ := (AssociatedBundle.mk_bijective (G := G) (P := P) p).2 u
  rw [← AssociatedBundle.mk_smul_scalar, adjointCoadjointPairing_mk, adjointCoadjointPairing_mk,
    CoadjointFiber.val_smul_real, smul_apply, smul_eq_mul]

theorem adjointCoadjointPairing_smul_right {b : B} (c : ℝ)
    (α : CoadjointBundle IG G P b) (u : AdjointBundle IG G P b) :
    adjointCoadjointPairing (IG := IG) (G := G) (P := P) α (c • u) =
      c * adjointCoadjointPairing (IG := IG) (G := G) (P := P) α u := by
  obtain ⟨p, A, rfl⟩ := AssociatedBundle.exists_mk (G := G) (P := P) α
  obtain ⟨X, rfl⟩ := (AssociatedBundle.mk_bijective (G := G) (P := P) p).2 u
  rw [← AssociatedBundle.mk_smul_scalar, adjointCoadjointPairing_mk, adjointCoadjointPairing_mk,
    AdjointFiber.val_smul_real, map_smul, smul_eq_mul]

end AdjointCoadjointBundles

end Papers.arxiv_2401_01700
