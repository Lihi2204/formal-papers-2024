module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruba Prakash Biswas, Priti Sharma, Sandip
   Jana, Jens Schwaiger, "Comparability of Metrics and Norms in terms of Basis of Exponential
   Vector Space", arXiv:2411.15141, https://arxiv.org/abs/2411.15141. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15141.Defs
public import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.MulAction

/-!
# Examples of Exponential Vector Spaces and Invariance of EVS Properties

Formalizes the foundational examples and structural invariance results from Sections 1 and 2 of
`arXiv:2411.15141`:
- the product exponential vector space `[0, ∞) × V` (`NNRealProdVec`) and its specialization to
  `[0, ∞)` (`e:vect`);
- the Vietoris hyperspace `NonemptyCompacts V` of nonempty compact subsets of a Hausdorff
  topological vector space (`ex:vietor`);
- order-isomorphism operations and preservation of primitive spaces, primitive sets, testing
  sets, generators, orderly independence, bases, feasible sets, and balanced, homogeneous, and
  convex elements (`d:mor`, `d:sp`, `d:zp`, `d:ap`, `d:balanced`, `d:homo`, `d:convex`);
- the sub-evs `symmetricZeroCompacts` showing that a homogeneous exponential vector space need
  not be balanced (`d:homo`).

## Main declarations

- `NNRealProdVec`: the exponential vector space `[0, ∞) × V` (`e:vect`), with its primitive space
  isomorphic to `V`, `TopologicalEVS` structure, and specialization to `[0, ∞)`.
- `VietorisEVS`: scoped algebraic, order, and Vietoris topological exponential vector space
  structure on `TopologicalSpace.NonemptyCompacts V` (`ex:vietor`).
- `EVSOrderIso.toEVSOrderHom`, `EVSOrderIso.refl`, `EVSOrderIso.symm`, `EVSOrderIso.trans`,
  `EVSTopOrderIso.toEVSOrderIso`: morphism and isomorphism operations (`d:mor`).
- `EVSOrderIso.image_primitiveSpace`, `EVSOrderIso.image_primitiveSet`,
  `EVSOrderIso.image_testingSet`, `EVSOrderIso.image_feasibleSet`: preservation under
  order-isomorphisms (`d:mor`, `d:primitive`, `d:feasible`).
- `symmetricZeroCompacts`, `symmetricZeroCompacts_homogeneous`,
  `symmetricZeroCompacts_not_balanced`: a homogeneous evs over `ℝ` that is not balanced
  (`d:homo`).

## Source correspondence

- `main.tex`: Examples `e:vect`, `ex:vietor`; Definitions `d:mor`,
  `d:sp`, `d:zp`, `d:ap`, `d:balanced`, `d:homo`, `d:convex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15141

open Filter Topology
open scoped NNReal

attribute [local simp] ExponentialVectorSpace.one_smul ExponentialVectorSpace.smul_eq_zero_iff
attribute [local instance] TopologicalEVS.continuousAdd TopologicalEVS.continuousSMul
section NNRealProdVec

/-- The product `[0, ∞) × V` equipped with the exponential vector space structure (`e:vect`). -/
@[ext]
structure NNRealProdVec (𝕜 : Type*) (V : Type*) where
  /-- Nonnegative real coordinate in `[0, ∞)`. -/
  fst : ℝ≥0
  /-- Vector coordinate in `V`. -/
  snd : V

/-- Equivalence between `NNRealProdVec 𝕜 V` and `ℝ≥0 × V`. -/
@[expose]
def NNRealProdVec.equivProd (𝕜 : Type*) (V : Type*) : NNRealProdVec 𝕜 V ≃ ℝ≥0 × V where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem NNRealProdVec.equivProd_apply (𝕜 V : Type*) (x : NNRealProdVec 𝕜 V) :
    NNRealProdVec.equivProd 𝕜 V x = (x.fst, x.snd) :=
  rfl

@[simp]
theorem NNRealProdVec.equivProd_symm_apply (𝕜 V : Type*) (p : ℝ≥0 × V) :
    (NNRealProdVec.equivProd 𝕜 V).symm p = ⟨p.1, p.2⟩ :=
  rfl

instance {𝕜 V : Type*} [Zero V] : Zero (NNRealProdVec 𝕜 V) where
  zero := ⟨0, 0⟩

@[simp]
theorem NNRealProdVec.fst_zero {𝕜 V : Type*} [Zero V] : (0 : NNRealProdVec 𝕜 V).fst = 0 :=
  rfl

@[simp]
theorem NNRealProdVec.snd_zero {𝕜 V : Type*} [Zero V] : (0 : NNRealProdVec 𝕜 V).snd = 0 :=
  rfl

instance {𝕜 V : Type*} [Add V] : Add (NNRealProdVec 𝕜 V) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩

@[simp]
theorem NNRealProdVec.fst_add {𝕜 V : Type*} [Add V] (x y : NNRealProdVec 𝕜 V) :
    (x + y).fst = x.fst + y.fst :=
  rfl

@[simp]
theorem NNRealProdVec.snd_add {𝕜 V : Type*} [Add V] (x y : NNRealProdVec 𝕜 V) :
    (x + y).snd = x.snd + y.snd :=
  rfl

instance {𝕜 V : Type*} [AddCommMonoid V] : AddCommMonoid (NNRealProdVec 𝕜 V) where
  add_assoc a b c := NNRealProdVec.ext (add_assoc a.fst b.fst c.fst) (add_assoc a.snd b.snd c.snd)
  zero_add a := NNRealProdVec.ext (zero_add a.fst) (zero_add a.snd)
  add_zero a := NNRealProdVec.ext (add_zero a.fst) (add_zero a.snd)
  add_comm a b := NNRealProdVec.ext (add_comm a.fst b.fst) (add_comm a.snd b.snd)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

instance {𝕜 V : Type*} : PartialOrder (NNRealProdVec 𝕜 V) where
  le x y := x.fst ≤ y.fst ∧ x.snd = y.snd
  le_refl _ := ⟨le_rfl, rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm _ _ h1 h2 := NNRealProdVec.ext (le_antisymm h1.1 h2.1) h1.2

@[simp]
theorem NNRealProdVec.le_iff {𝕜 V : Type*} {x y : NNRealProdVec 𝕜 V} :
    x ≤ y ↔ x.fst ≤ y.fst ∧ x.snd = y.snd :=
  Iff.rfl

instance {𝕜 V : Type*} [RCLike 𝕜] [SMul 𝕜 V] : SMul 𝕜 (NNRealProdVec 𝕜 V) where
  smul α x := ⟨‖α‖₊ * x.fst, α • x.snd⟩

@[simp]
theorem NNRealProdVec.fst_smul {𝕜 V : Type*} [RCLike 𝕜] [SMul 𝕜 V] (α : 𝕜)
    (x : NNRealProdVec 𝕜 V) : (α • x).fst = ‖α‖₊ * x.fst :=
  rfl

@[simp]
theorem NNRealProdVec.snd_smul {𝕜 V : Type*} [RCLike 𝕜] [SMul 𝕜 V] (α : 𝕜)
    (x : NNRealProdVec 𝕜 V) : (α • x).snd = α • x.snd :=
  rfl

instance {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] :
    ExponentialVectorSpace 𝕜 (NNRealProdVec 𝕜 V) where
  add_le_add_right h z := ⟨add_le_add_left h.1 z.fst, by simp [h.2]⟩
  smul_le_smul h α :=
    ⟨mul_le_mul_of_nonneg_left h.1 (zero_le : (0 : ℝ≥0) ≤ _), by simp [h.2]⟩
  smul_add α x y := NNRealProdVec.ext (mul_add _ _ _) (smul_add α x.snd y.snd)
  mul_smul α β x := NNRealProdVec.ext
    (by simp [mul_assoc]) (mul_smul α β x.snd)
  add_smul_le α β x :=
    ⟨(mul_le_mul_of_nonneg_right (nnNorm_add_le α β) (zero_le : (0 : ℝ≥0) ≤ _)).trans_eq
      (add_mul _ _ _), add_smul α β x.snd⟩
  one_smul x := NNRealProdVec.ext (by simp) (one_smul 𝕜 x.snd)
  smul_eq_zero_iff α x := by
    constructor
    · intro h
      have h1 : ‖α‖₊ * x.fst = 0 := congrArg NNRealProdVec.fst h
      have h2 : α • x.snd = 0 := congrArg NNRealProdVec.snd h
      by_cases hα : α = 0
      · exact Or.inl hα
      · right
        have hfst : x.fst = 0 :=
          (mul_eq_zero.mp h1).resolve_left (nnNorm_ne_zero_iff.mpr hα)
        have hsnd : x.snd = 0 := (smul_eq_zero.mp h2).resolve_left hα
        exact NNRealProdVec.ext hfst hsnd
    · rintro (rfl | rfl)
      · ext <;> simp
      · ext <;> simp
  add_neg_one_smul_eq_zero_iff x := by
    rw [mem_primitiveSpace]
    have hsnd : x.snd + (-1 : 𝕜) • x.snd = 0 := by
      rw [neg_one_smul, add_neg_cancel]
    constructor
    · intro h y hy
      have h1 : x.fst + x.fst = 0 := by
        simpa using congrArg NNRealProdVec.fst h
      have hfst : x.fst = 0 := add_self_eq_zero.mp h1
      have hyfst : y.fst = 0 :=
        le_antisymm (hy.1.trans_eq hfst) (zero_le : (0 : ℝ≥0) ≤ y.fst)
      exact NNRealProdVec.ext (hyfst.trans hfst.symm) hy.2
    · intro hmin
      have hle : (⟨0, x.snd⟩ : NNRealProdVec 𝕜 V) ≤ x :=
        ⟨(zero_le : (0 : ℝ≥0) ≤ x.fst), rfl⟩
      have hfst : x.fst = 0 := (congrArg NNRealProdVec.fst (hmin _ hle)).symm
      ext
      · simp [hfst]
      · exact hsnd
  exists_primitive_le x := by
    refine ⟨⟨0, x.snd⟩, mem_primitiveSpace.mpr fun y hy => ?_,
      ⟨(zero_le : (0 : ℝ≥0) ≤ x.fst), rfl⟩⟩
    have hyfst : y.fst = 0 := le_antisymm hy.1 (zero_le : (0 : ℝ≥0) ≤ y.fst)
    exact NNRealProdVec.ext hyfst hy.2

/-- The primitive space of `NNRealProdVec 𝕜 V` consists of elements with first coordinate `0`
(`e:vect`). -/
theorem NNRealProdVec.primitiveSpace_eq (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] :
    primitiveSpace (NNRealProdVec 𝕜 V) = {x : NNRealProdVec 𝕜 V | x.fst = 0} := by
  ext x
  have hiff := ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := 𝕜) x
  rw [← hiff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have h1 : x.fst + x.fst = 0 := by
      simpa using congrArg NNRealProdVec.fst h
    exact add_self_eq_zero.mp h1
  · intro h
    ext
    · simp [h]
    · simp

/-- Linear isomorphism between the primitive space of `NNRealProdVec 𝕜 V` and `V` (`e:vect`). -/
noncomputable def NNRealProdVec.primitiveLinearEquiv (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V]
    [Module 𝕜 V] :
    @LinearEquiv 𝕜 𝕜 _ _ (RingHom.id 𝕜) (RingHom.id 𝕜) inferInstance inferInstance
      (primitiveSpace (NNRealProdVec 𝕜 V)) V
      (@AddCommGroup.toAddCommMonoid _ (@instAddCommGroupPrimitiveSpace 𝕜 (NNRealProdVec 𝕜 V) _ _))
      inferInstance
      (@instModulePrimitiveSpace 𝕜 (NNRealProdVec 𝕜 V) _ _)
      inferInstance :=
  @LinearEquiv.mk 𝕜 𝕜 _ _ (RingHom.id 𝕜) (RingHom.id 𝕜) inferInstance inferInstance
    (primitiveSpace (NNRealProdVec 𝕜 V)) V
    (@AddCommGroup.toAddCommMonoid _ (@instAddCommGroupPrimitiveSpace 𝕜 (NNRealProdVec 𝕜 V) _ _))
    inferInstance
    (@instModulePrimitiveSpace 𝕜 (NNRealProdVec 𝕜 V) _ _)
    inferInstance
    (@LinearMap.mk 𝕜 𝕜 _ _ (RingHom.id 𝕜)
      (primitiveSpace (NNRealProdVec 𝕜 V)) V
      (@AddCommGroup.toAddCommMonoid _ (@instAddCommGroupPrimitiveSpace 𝕜 (NNRealProdVec 𝕜 V) _ _))
      inferInstance
      (@instModulePrimitiveSpace 𝕜 (NNRealProdVec 𝕜 V) _ _)
      inferInstance
      (@AddHom.mk (primitiveSpace (NNRealProdVec 𝕜 V)) V
        (@AddZeroClass.toAdd _ (@AddMonoid.toAddZeroClass _
          (@AddCommMonoid.toAddMonoid _
            (@AddCommGroup.toAddCommMonoid _
              (@instAddCommGroupPrimitiveSpace 𝕜 (NNRealProdVec 𝕜 V) _ _)))))
        inferInstance
        (fun p => p.1.snd)
        (fun _ _ => rfl))
      (fun _ _ => rfl))
    (fun v => ⟨⟨0, v⟩, by rw [NNRealProdVec.primitiveSpace_eq 𝕜 V]; rfl⟩)
    (fun p => by
      apply Subtype.ext
      have hp := (Set.ext_iff.mp (NNRealProdVec.primitiveSpace_eq 𝕜 V) p.1).mp p.2
      exact NNRealProdVec.ext hp.symm rfl)
    (fun _ => rfl)

instance {𝕜 V : Type*} [TopologicalSpace V] : TopologicalSpace (NNRealProdVec 𝕜 V) :=
  TopologicalSpace.induced (NNRealProdVec.equivProd 𝕜 V) inferInstance

/-- Homeomorphism between `NNRealProdVec 𝕜 V` and the product `ℝ≥0 × V` (`e:vect`). -/
@[expose]
def NNRealProdVec.homeomorphProd (𝕜 V : Type*) [TopologicalSpace V] :
    NNRealProdVec 𝕜 V ≃ₜ ℝ≥0 × V where
  toEquiv := NNRealProdVec.equivProd 𝕜 V
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem NNRealProdVec.continuous_fstCoord {𝕜 V : Type*} [TopologicalSpace V] :
    Continuous (NNRealProdVec.fst : NNRealProdVec 𝕜 V → ℝ≥0) :=
  continuous_fst.comp (continuous_induced_dom : Continuous (NNRealProdVec.equivProd 𝕜 V))

theorem NNRealProdVec.continuous_sndCoord {𝕜 V : Type*} [TopologicalSpace V] :
    Continuous (NNRealProdVec.snd : NNRealProdVec 𝕜 V → V) :=
  continuous_snd.comp (continuous_induced_dom : Continuous (NNRealProdVec.equivProd 𝕜 V))

instance {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] :
    TopologicalEVS 𝕜 (NNRealProdVec 𝕜 V) where
  continuousAdd := by
    refine ⟨(NNRealProdVec.homeomorphProd 𝕜 V).isInducing.continuous_iff.mpr ?_⟩
    have hfst1 : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V => p.1.fst :=
      NNRealProdVec.continuous_fstCoord.comp continuous_fst
    have hfst2 : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V => p.2.fst :=
      NNRealProdVec.continuous_fstCoord.comp continuous_snd
    have hsnd1 : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V => p.1.snd :=
      NNRealProdVec.continuous_sndCoord.comp continuous_fst
    have hsnd2 : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V => p.2.snd :=
      NNRealProdVec.continuous_sndCoord.comp continuous_snd
    exact (hfst1.add hfst2).prodMk (hsnd1.add hsnd2)
  continuousSMul := by
    refine ⟨(NNRealProdVec.homeomorphProd 𝕜 V).isInducing.continuous_iff.mpr ?_⟩
    have hnorm : Continuous fun p : 𝕜 × NNRealProdVec 𝕜 V => ‖p.1‖₊ :=
      continuous_nnNorm.comp continuous_fst
    have hfst2 : Continuous fun p : 𝕜 × NNRealProdVec 𝕜 V => p.2.fst :=
      NNRealProdVec.continuous_fstCoord.comp continuous_snd
    have hsnd2 : Continuous fun p : 𝕜 × NNRealProdVec 𝕜 V => p.2.snd :=
      NNRealProdVec.continuous_sndCoord.comp continuous_snd
    exact (hnorm.mul hfst2).prodMk (continuous_fst.smul hsnd2)
  orderClosedTopology := by
    have hfst1 : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V => p.1.fst :=
      NNRealProdVec.continuous_fstCoord.comp continuous_fst
    have hfst2 : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V => p.2.fst :=
      NNRealProdVec.continuous_fstCoord.comp continuous_snd
    have hsnd1 : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V => p.1.snd :=
      NNRealProdVec.continuous_sndCoord.comp continuous_fst
    have hsnd2 : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V => p.2.snd :=
      NNRealProdVec.continuous_sndCoord.comp continuous_snd
    have hmap : Continuous fun p : NNRealProdVec 𝕜 V × NNRealProdVec 𝕜 V =>
        ((p.1.fst, p.1.snd), (p.2.fst, p.2.snd)) :=
      (hfst1.prodMk hsnd1).prodMk (hfst2.prodMk hsnd2)
    have h1 : IsClosed {q : (ℝ≥0 × V) × (ℝ≥0 × V) | q.1.1 ≤ q.2.1} :=
      isClosed_le (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd)
    have h2 : IsClosed {q : (ℝ≥0 × V) × (ℝ≥0 × V) | q.1.2 = q.2.2} :=
      isClosed_eq (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)
    have h12 : IsClosed {q : (ℝ≥0 × V) × (ℝ≥0 × V) | q.1.1 ≤ q.2.1 ∧ q.1.2 = q.2.2} := by
      simpa [Set.ofPred_and] using h1.inter h2
    exact ⟨h12.preimage hmap⟩

/-- Homeomorphism identifying `NNRealProdVec 𝕜 PUnit` with `[0, ∞)` (`e:vect`). -/
@[expose]
def NNRealProdVec.punitHomeomorphNNReal (𝕜 : Type*) : NNRealProdVec 𝕜 PUnit ≃ₜ ℝ≥0 :=
  (NNRealProdVec.homeomorphProd 𝕜 PUnit).trans (Homeomorph.prodPUnit ℝ≥0)

@[simp]
theorem NNRealProdVec.punitHomeomorphNNReal_apply (𝕜 : Type*) (x : NNRealProdVec 𝕜 PUnit) :
    NNRealProdVec.punitHomeomorphNNReal 𝕜 x = x.fst :=
  rfl

namespace NNRealEVS

/-- Scoped scalar action `α • r := ‖α‖₊ * r` on `[0, ∞)` (`e:vect`). -/
scoped instance nnrealSMul {𝕜 : Type*} [RCLike 𝕜] : SMul 𝕜 ℝ≥0 where
  smul α r := ‖α‖₊ * r

/-- Scoped exponential vector space structure on `[0, ∞)` (`e:vect`). -/
scoped instance nnrealEVS {𝕜 : Type*} [RCLike 𝕜] : ExponentialVectorSpace 𝕜 ℝ≥0 where
  add_le_add_right h z := add_le_add_left h z
  smul_le_smul h α := mul_le_mul_of_nonneg_left h (zero_le : (0 : ℝ≥0) ≤ _)
  smul_add α r s := mul_add _ r s
  mul_smul α β r := by
    change ‖α * β‖₊ * r = ‖α‖₊ * (‖β‖₊ * r)
    simp [mul_assoc]
  add_smul_le α β r :=
    (mul_le_mul_of_nonneg_right (nnNorm_add_le α β) (zero_le : (0 : ℝ≥0) ≤ _)).trans_eq
      (add_mul _ _ r)
  one_smul r := by
    change ‖(1 : 𝕜)‖₊ * r = r
    simp
  smul_eq_zero_iff α r := by
    change ‖α‖₊ * r = 0 ↔ α = 0 ∨ r = 0
    simp [mul_eq_zero, nnNorm_eq_zero]
  add_neg_one_smul_eq_zero_iff r := by
    change r + ‖(-1 : 𝕜)‖₊ * r = 0 ↔ r ∈ primitiveSpace ℝ≥0
    simp only [nnNorm_neg, nnNorm_one, one_mul, add_self_eq_zero, mem_primitiveSpace]
    refine ⟨?_, fun hmin => (hmin (0 : ℝ≥0) (zero_le : (0 : ℝ≥0) ≤ r)).symm⟩
    rintro rfl y hy
    exact le_antisymm hy (zero_le : (0 : ℝ≥0) ≤ y)
  exists_primitive_le r :=
    ⟨(0 : ℝ≥0), mem_primitiveSpace.mpr fun y hy =>
      le_antisymm hy (zero_le : (0 : ℝ≥0) ≤ y), (zero_le : (0 : ℝ≥0) ≤ r)⟩

/-- Scoped topological exponential vector space structure on `[0, ∞)` (`e:vect`). -/
scoped instance nnrealTopologicalEVS {𝕜 : Type*} [RCLike 𝕜] : TopologicalEVS 𝕜 ℝ≥0 where
  continuousAdd := inferInstance
  continuousSMul := ⟨(continuous_nnNorm.comp continuous_fst).mul continuous_snd⟩
  orderClosedTopology := inferInstance

/-- Topological order-isomorphism between `NNRealProdVec 𝕜 PUnit` and `[0, ∞)` (`e:vect`). -/
@[expose]
def punitEVSTopOrderIso (𝕜 : Type*) [RCLike 𝕜] :
    EVSTopOrderIso 𝕜 (NNRealProdVec 𝕜 PUnit) ℝ≥0 where
  toHomeomorph :=
    { toFun := fun x => x.fst
      invFun := fun r => ⟨r, ()⟩
      left_inv := fun _ => NNRealProdVec.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl
      continuous_toFun := NNRealProdVec.continuous_fstCoord
      continuous_invFun := continuous_induced_rng.mpr (continuous_id.prodMk continuous_const) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_le_map_iff' {x y} :=
    ⟨fun (h : x.fst ≤ y.fst) => ⟨h, Subsingleton.elim _ _⟩,
     fun (h : x.fst ≤ y.fst ∧ x.snd = y.snd) => h.1⟩

end NNRealEVS

end NNRealProdVec

section VietorisEVS

namespace VietorisEVS

open scoped VietorisEVS

/-- Zero element `{0}` in `NonemptyCompacts V` (`ex:vietor`). -/
scoped instance nonemptyCompactsZero {V : Type*} [TopologicalSpace V] [Zero V] :
    Zero (TopologicalSpace.NonemptyCompacts V) where
  zero := {(0 : V)}

@[simp]
theorem mem_zero {V : Type*} [TopologicalSpace V] [Zero V] {z : V} :
    z ∈ (0 : TopologicalSpace.NonemptyCompacts V) ↔ z = 0 :=
  Iff.rfl

/-- Minkowski addition of nonempty compact sets (`ex:vietor`). -/
scoped instance nonemptyCompactsAdd {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] : Add (TopologicalSpace.NonemptyCompacts V) where
  add A B := (A ×ˢ B).map (fun p : V × V => p.1 + p.2) continuous_add

@[simp]
theorem mem_add {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    {A B : TopologicalSpace.NonemptyCompacts V} {z : V} :
    z ∈ A + B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = z := by
  change z ∈ (fun p : V × V => p.1 + p.2) '' ((A : Set V) ×ˢ (B : Set V)) ↔ _
  simp only [Set.mem_image, Set.mem_prod, Prod.exists, SetLike.mem_coe]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ => ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ => ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Commutative monoid structure on `NonemptyCompacts V` under Minkowski addition (`ex:vietor`). -/
scoped instance nonemptyCompactsAddCommMonoid {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] : AddCommMonoid (TopologicalSpace.NonemptyCompacts V) where
  add_assoc A B C := by
    ext z
    simp only [SetLike.mem_coe, mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩
  zero_add A := by
    ext z
    simp only [SetLike.mem_coe, mem_add, mem_zero, exists_eq_left, zero_add, exists_eq_right]
  add_zero A := by
    ext z
    simp only [SetLike.mem_coe, mem_add, mem_zero, exists_eq_left, add_zero, exists_eq_right]
  add_comm A B := by
    ext z
    simp only [SetLike.mem_coe, mem_add]
    exact ⟨fun ⟨a, ha, b, hb, h⟩ => ⟨b, hb, a, ha, (add_comm a b).symm.trans h⟩,
      fun ⟨b, hb, a, ha, h⟩ => ⟨a, ha, b, hb, (add_comm a b).trans h⟩⟩
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

/-- Scalar multiplication on `NonemptyCompacts V` (`ex:vietor`). -/
scoped instance nonemptyCompactsSMul {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [ContinuousSMul 𝕜 V] :
    SMul 𝕜 (TopologicalSpace.NonemptyCompacts V) where
  smul α A := A.map (fun x : V => α • x) (continuous_const_smul α)

@[simp]
theorem mem_smul {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [ContinuousSMul 𝕜 V] {α : 𝕜} {A : TopologicalSpace.NonemptyCompacts V} {z : V} :
    z ∈ α • A ↔ ∃ a ∈ A, α • a = z :=
  Iff.rfl

/-- Exponential vector space structure on `NonemptyCompacts V` (`ex:vietor`). -/
scoped instance nonemptyCompactsEVS {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] :
    ExponentialVectorSpace 𝕜 (TopologicalSpace.NonemptyCompacts V) where
  add_le_add_right {A B} h C z hz := by
    rw [mem_add] at hz ⊢
    rcases hz with ⟨a, ha, c, hc, rfl⟩
    exact ⟨a, h ha, c, hc, rfl⟩
  smul_le_smul {A B} h α z hz := by
    rw [mem_smul] at hz ⊢
    rcases hz with ⟨a, ha, rfl⟩
    exact ⟨a, h ha, rfl⟩
  smul_add α A B := by
    ext z
    simp only [SetLike.mem_coe, mem_smul, mem_add]
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨α • a, ⟨a, ha, rfl⟩, α • b, ⟨b, hb, rfl⟩, (smul_add α a b).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, smul_add α a b⟩
  mul_smul α β A := by
    ext z
    simp only [SetLike.mem_coe, mem_smul]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨β • a, ⟨a, ha, rfl⟩, (mul_smul α β a).symm⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, mul_smul α β a⟩
  add_smul_le α β A z hz := by
    rw [mem_smul] at hz
    rw [mem_add]
    rcases hz with ⟨a, ha, rfl⟩
    exact ⟨α • a, ⟨a, ha, rfl⟩, β • a, ⟨a, ha, rfl⟩, (add_smul α β a).symm⟩
  one_smul A := by
    ext z
    simp only [SetLike.mem_coe, mem_smul, one_smul, exists_eq_right]
  smul_eq_zero_iff α A := by
    constructor
    · intro h
      by_cases hα : α = 0
      · exact Or.inl hα
      · right
        ext z
        simp only [SetLike.mem_coe, mem_zero]
        constructor
        · intro hz
          have hz0 : α • z ∈ α • A := ⟨z, hz, rfl⟩
          rw [h, mem_zero] at hz0
          exact (smul_eq_zero.mp hz0).resolve_left hα
        · rintro rfl
          rcases A.nonempty with ⟨a, ha⟩
          have ha0 : α • a ∈ α • A := ⟨a, ha, rfl⟩
          rw [h, mem_zero] at ha0
          have heq : a = 0 := (smul_eq_zero.mp ha0).resolve_left hα
          rwa [heq] at ha
    · rintro (rfl | rfl)
      · ext z
        simp only [SetLike.mem_coe, mem_smul, mem_zero, zero_smul, exists_and_right]
        exact ⟨fun h => h.2.symm, fun hz => ⟨A.nonempty, hz.symm⟩⟩
      · ext z
        simp only [SetLike.mem_coe, mem_smul, mem_zero, smul_zero, exists_eq_left, eq_comm]
  add_neg_one_smul_eq_zero_iff A := by
    rw [mem_primitiveSpace]
    constructor
    · intro h B hBA
      ext z
      refine ⟨fun hz => hBA hz, fun hzA => ?_⟩
      rcases B.nonempty with ⟨b, hbB⟩
      have hbA : b ∈ A := hBA hbB
      have hmem : z + (-1 : 𝕜) • b ∈ A + (-1 : 𝕜) • A := by
        rw [mem_add]
        exact ⟨z, hzA, (-1 : 𝕜) • b, ⟨b, hbA, rfl⟩, rfl⟩
      rw [h, mem_zero, neg_one_smul, add_neg_eq_zero] at hmem
      rwa [hmem]
    · intro hmin
      rcases A.nonempty with ⟨x, hx⟩
      have hsub : ({x} : TopologicalSpace.NonemptyCompacts V) ≤ A :=
        TopologicalSpace.NonemptyCompacts.singleton_le_iff.mpr hx
      have hA : ({x} : TopologicalSpace.NonemptyCompacts V) = A := hmin _ hsub
      rw [← hA]
      ext z
      simp [eq_comm]
  exists_primitive_le A := by
    rcases A.nonempty with ⟨x, hx⟩
    refine ⟨{x}, mem_primitiveSpace.mpr fun B hBx => ?_,
      TopologicalSpace.NonemptyCompacts.singleton_le_iff.mpr hx⟩
    ext z
    constructor
    · intro hz
      exact hBx hz
    · intro hz
      have hzx : z = x := hz
      rcases B.nonempty with ⟨b, hb⟩
      have hbx : b = x := hBx hb
      rwa [hzx, ← hbx]

/-- The primitive space of `NonemptyCompacts V` consists of singletons (`ex:vietor`). -/
theorem primitiveSpace_eq (𝕜 V : Type*) [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] :
    primitiveSpace (TopologicalSpace.NonemptyCompacts V) =
      Set.range (fun x : V => ({x} : TopologicalSpace.NonemptyCompacts V)) := by
  ext A
  have hiff := ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := 𝕜) A
  rw [← hiff]
  constructor
  · intro h
    rcases A.nonempty with ⟨x, hx⟩
    refine ⟨x, ?_⟩
    dsimp only
    ext z
    constructor
    · intro hz
      have hzx : z = x := hz
      rwa [hzx]
    · intro hzA
      have hmem : z + (-1 : 𝕜) • x ∈ A + (-1 : 𝕜) • A := by
        rw [mem_add]
        exact ⟨z, hzA, (-1 : 𝕜) • x, ⟨x, hx, rfl⟩, rfl⟩
      rw [h, mem_zero, neg_one_smul, add_neg_eq_zero] at hmem
      exact hmem
  · rintro ⟨x, rfl⟩
    ext z
    simp [eq_comm]

/-- Topological exponential vector space structure on `NonemptyCompacts V` with the Vietoris
topology (`ex:vietor`). -/
scoped instance nonemptyCompactsTopologicalEVS {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V]
    [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul 𝕜 V] [T2Space V] :
    TopologicalEVS 𝕜 (TopologicalSpace.NonemptyCompacts V) where
  continuousAdd :=
    ⟨continuous_add.nonemptyCompacts_map.comp TopologicalSpace.NonemptyCompacts.continuous_prod⟩
  continuousSMul := by
    refine ⟨?_⟩
    have hcur : Continuous (Function.uncurry
        (fun (p : 𝕜 × TopologicalSpace.NonemptyCompacts V) (x : V) => p.1 • x)) :=
      (continuous_fst.comp continuous_fst).smul continuous_snd
    exact continuous_snd.nonemptyCompacts_map' hcur
  orderClosedTopology := by
    refine ⟨isOpen_compl_iff.mp (isOpen_prod_iff.mpr fun A B hAB => ?_)⟩
    have hnotSub : ¬((A : Set V) ⊆ (B : Set V)) := hAB
    rw [Set.not_subset] at hnotSub
    rcases hnotSub with ⟨a, haA, haB⟩
    rcases B.isCompact.separation_of_notMem haB with ⟨U, W, hU, hW, hBU, haW, hUW⟩
    refine ⟨{K : TopologicalSpace.NonemptyCompacts V | ((K : Set V) ∩ W).Nonempty},
      {L : TopologicalSpace.NonemptyCompacts V | (L : Set V) ⊆ U},
      TopologicalSpace.NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hW,
      TopologicalSpace.NonemptyCompacts.isOpen_subsets_of_isOpen hU,
      ⟨a, haA, haW⟩, hBU, ?_⟩
    rintro ⟨K, L⟩ ⟨⟨x, hxK, hxW⟩, hLU⟩ hKL
    exact Set.disjoint_left.mp hUW (hLU (hKL hxK)) hxW

end VietorisEVS

end VietorisEVS

section MorphismsAndProperties

instance {K X Y : Type*} [Field K] [ExponentialVectorSpace K X]
    [ExponentialVectorSpace K Y] : CoeFun (EVSOrderIso K X Y) (fun _ => X → Y) :=
  ⟨fun f => f.toEquiv⟩

section Refl

variable (K X : Type*) [Field K] [ExponentialVectorSpace K X]

/-- Identity order-isomorphism on an exponential vector space (`d:mor`). -/
@[expose]
def EVSOrderIso.refl : EVSOrderIso K X X where
  toEquiv := Equiv.refl X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_le_map_iff' := Iff.rfl

@[simp]
theorem EVSOrderIso.refl_apply (x : X) : EVSOrderIso.refl K X x = x :=
  rfl

end Refl

section IsoAPI

variable {K X Y Z : Type*} [Field K] [ExponentialVectorSpace K X]
  [ExponentialVectorSpace K Y] [ExponentialVectorSpace K Z]

@[simp]
theorem EVSOrderIso.map_add (f : EVSOrderIso K X Y) (x y : X) : f (x + y) = f x + f y :=
  f.map_add' x y

@[simp]
theorem EVSOrderIso.map_smul (f : EVSOrderIso K X Y) (α : K) (x : X) : f (α • x) = α • f x :=
  f.map_smul' α x

@[simp]
theorem EVSOrderIso.map_le_map_iff (f : EVSOrderIso K X Y) {x y : X} : f x ≤ f y ↔ x ≤ y :=
  f.map_le_map_iff'

@[simp]
theorem EVSOrderIso.map_zero (f : EVSOrderIso K X Y) : f 0 = 0 := by
  calc
    f 0 = f ((0 : K) • (0 : X)) := by rw [zero_smul_evs]
    _ = (0 : K) • f 0 := f.map_smul 0 0
    _ = 0 := zero_smul_evs _

/-- View an order-isomorphism as an order-morphism (`d:mor`). -/
@[expose]
def EVSOrderIso.toEVSOrderHom (f : EVSOrderIso K X Y) : EVSOrderHom K X Y where
  toFun := f
  map_add' := f.map_add'
  map_smul' := f.map_smul'
  monotone' _ _ h := f.map_le_map_iff.mpr h
  lift_le' _ y h := ⟨y, rfl, f.map_le_map_iff.mp h⟩
  lift_ge' x _ h := ⟨x, rfl, f.map_le_map_iff.mp h⟩

@[simp]
theorem EVSOrderIso.toEVSOrderHom_apply (f : EVSOrderIso K X Y) (x : X) :
    f.toEVSOrderHom x = f x :=
  rfl

/-- Inverse of an order-isomorphism between exponential vector spaces (`d:mor`). -/
@[expose]
def EVSOrderIso.symm (f : EVSOrderIso K X Y) : EVSOrderIso K Y X where
  toEquiv := f.toEquiv.symm
  map_add' y₁ y₂ := f.toEquiv.injective (by simp)
  map_smul' α y := f.toEquiv.injective (by simp)
  map_le_map_iff' := by
    intro y₁ y₂
    rw [← f.map_le_map_iff]
    simp

@[simp]
theorem EVSOrderIso.coe_symm (f : EVSOrderIso K X Y) : ⇑f.symm = f.toEquiv.symm :=
  rfl

@[simp]
theorem EVSOrderIso.symm_apply_apply (f : EVSOrderIso K X Y) (x : X) : f.symm (f x) = x :=
  f.toEquiv.symm_apply_apply x

theorem EVSOrderIso.apply_symm_apply (f : EVSOrderIso K X Y) (y : Y) : f (f.symm y) = y :=
  f.toEquiv.apply_symm_apply y

/-- Composition of order-isomorphisms between exponential vector spaces (`d:mor`). -/
@[expose]
def EVSOrderIso.trans (f : EVSOrderIso K X Y) (g : EVSOrderIso K Y Z) : EVSOrderIso K X Z where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_add' x₁ x₂ := by simp
  map_smul' α x := by simp
  map_le_map_iff' := by simp

@[simp]
theorem EVSOrderIso.trans_apply (f : EVSOrderIso K X Y) (g : EVSOrderIso K Y Z) (x : X) :
    (f.trans g) x = g (f x) :=
  rfl

instance {𝕜 A B : Type*} [RCLike 𝕜] [TopologicalSpace A] [TopologicalSpace B]
    [ExponentialVectorSpace 𝕜 A] [ExponentialVectorSpace 𝕜 B] :
    CoeFun (EVSTopOrderIso 𝕜 A B) (fun _ => A → B) :=
  ⟨fun f => f.toHomeomorph⟩

/-- Forget topology to view a topological order-isomorphism as an order-isomorphism (`d:mor`). -/
@[expose]
def EVSTopOrderIso.toEVSOrderIso {𝕜 A B : Type*} [RCLike 𝕜] [TopologicalSpace A]
    [TopologicalSpace B] [ExponentialVectorSpace 𝕜 A] [ExponentialVectorSpace 𝕜 B]
    (f : EVSTopOrderIso 𝕜 A B) : EVSOrderIso 𝕜 A B where
  toEquiv := f.toHomeomorph.toEquiv
  map_add' := f.map_add'
  map_smul' := f.map_smul'
  map_le_map_iff' := f.map_le_map_iff'

@[simp]
theorem EVSTopOrderIso.toEVSOrderIso_apply {𝕜 A B : Type*} [RCLike 𝕜] [TopologicalSpace A]
    [TopologicalSpace B] [ExponentialVectorSpace 𝕜 A] [ExponentialVectorSpace 𝕜 B]
    (f : EVSTopOrderIso 𝕜 A B) (x : A) : f.toEVSOrderIso x = f x :=
  rfl

end IsoAPI

section Preservation

variable {K X Y : Type*} [Field K] [ExponentialVectorSpace K X] [ExponentialVectorSpace K Y]

theorem EVSOrderIso.mem_primitiveSpace_iff (f : EVSOrderIso K X Y) {x : X} :
    f x ∈ primitiveSpace Y ↔ x ∈ primitiveSpace X := by
  simp only [mem_primitiveSpace]
  constructor
  · intro h y hy
    exact f.toEquiv.injective (h (f y) (f.map_le_map_iff.mpr hy))
  · intro h z hz
    have hle : f.symm z ≤ x := f.map_le_map_iff.mp (by simpa using hz)
    have heq : f (f.symm z) = f x := congrArg f (h (f.symm z) hle)
    simpa using heq

theorem EVSOrderIso.image_primitiveSpace (f : EVSOrderIso K X Y) :
    f '' primitiveSpace X = primitiveSpace Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact f.mem_primitiveSpace_iff.mpr hx
  · intro hy
    refine ⟨f.symm y, f.mem_primitiveSpace_iff.mp (by simpa using hy), f.apply_symm_apply y⟩

theorem EVSOrderIso.mem_primitiveSet_iff (f : EVSOrderIso K X Y) {x p : X} :
    f p ∈ primitiveSet K (f x) ↔ p ∈ primitiveSet K x := by
  simp [mem_primitiveSet, f.mem_primitiveSpace_iff]

theorem EVSOrderIso.image_primitiveSet (f : EVSOrderIso K X Y) (x : X) :
    f '' primitiveSet K x = primitiveSet K (f x) := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact f.mem_primitiveSet_iff.mpr hp
  · intro hq
    refine ⟨f.symm q, f.mem_primitiveSet_iff.mp (by simpa using hq), f.apply_symm_apply q⟩

theorem EVSOrderIso.mem_testingSet_iff (f : EVSOrderIso K X Y) {x z : X} :
    f z ∈ testingSet K (f x) ↔ z ∈ testingSet K x := by
  simp only [mem_testingSet]
  constructor
  · rintro ⟨α, hα, q, hq, hle⟩
    have hfq : f (f.symm q) = q := f.apply_symm_apply q
    refine ⟨α, hα, f.symm q, f.mem_primitiveSpace_iff.mp (by simpa using hq), ?_⟩
    rw [← f.map_le_map_iff, f.map_add, f.map_smul, hfq]
    exact hle
  · rintro ⟨α, hα, p, hp, hle⟩
    refine ⟨α, hα, f p, f.mem_primitiveSpace_iff.mpr hp, ?_⟩
    calc
      α • f x + f p = f (α • x + p) := by rw [← f.map_smul, ← f.map_add]
      _ ≤ f z := f.map_le_map_iff.mpr hle

theorem EVSOrderIso.image_testingSet (f : EVSOrderIso K X Y) (x : X) :
    f '' testingSet K x = testingSet K (f x) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact f.mem_testingSet_iff.mpr hz
  · intro hw
    refine ⟨f.symm w, f.mem_testingSet_iff.mp (by simpa using hw), f.apply_symm_apply w⟩

theorem EVSOrderIso.mem_feasibleSet_iff (f : EVSOrderIso K X Y) {x : X} :
    f x ∈ feasibleSet K Y ↔ x ∈ feasibleSet K X := by
  simp only [mem_feasibleSet, mem_nonPrimitiveSet, f.mem_primitiveSpace_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun y hy hyx => ?_⟩
    rw [← f.mem_testingSet_iff]
    exact h (f y) (by rwa [f.mem_primitiveSpace_iff]) (f.map_le_map_iff.mpr hyx)
  · rintro ⟨hx, h⟩
    refine ⟨hx, fun z hz hzx => ?_⟩
    rw [← f.apply_symm_apply z, f.mem_testingSet_iff]
    refine h (f.symm z) ?_ (f.map_le_map_iff.mp (by simpa using hzx))
    rw [← f.mem_primitiveSpace_iff]
    simpa using hz

theorem EVSOrderIso.image_feasibleSet (f : EVSOrderIso K X Y) :
    f '' feasibleSet K X = feasibleSet K Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact f.mem_feasibleSet_iff.mpr hx
  · intro hy
    refine ⟨f.symm y, f.mem_feasibleSet_iff.mp (by simpa using hy), f.apply_symm_apply y⟩

/-- Invariance of single primitivity under order-isomorphisms (`d:sp`). -/
theorem EVSOrderIso.subsingleton_primitiveSet_iff (f : EVSOrderIso K X Y) :
    (∀ x : X, (primitiveSet K x).Subsingleton) ↔ ∀ y : Y, (primitiveSet K y).Subsingleton := by
  constructor
  · intro h y
    have hsub := (h (f.symm y)).image f
    rwa [f.image_primitiveSet, f.apply_symm_apply] at hsub
  · intro h x
    have hsub := (h (f x)).image f.symm
    have himg : f.symm '' primitiveSet K (f x) = primitiveSet K x := by
      rw [← f.image_primitiveSet]
      ext z
      simp
    rwa [himg] at hsub

/-- Invariance of zero primitivity under order-isomorphisms (`d:zp`). -/
theorem EVSOrderIso.primitiveSet_eq_zero_iff (f : EVSOrderIso K X Y) :
    (∀ x : X, primitiveSet K x = {0}) ↔ ∀ y : Y, primitiveSet K y = {0} := by
  constructor
  · intro h y
    rw [← f.apply_symm_apply y, ← f.image_primitiveSet, h (f.symm y), Set.image_singleton,
      f.map_zero]
  · intro h x
    apply f.toEquiv.injective.image_injective
    rw [f.image_primitiveSet, h (f x), Set.image_singleton, f.map_zero]

/-- Invariance of additive primitivity under order-isomorphisms (`d:ap`). -/
theorem EVSOrderIso.additive_primitiveSet_iff (f : EVSOrderIso K X Y) :
    (∀ x₁ x₂ : X, primitiveSet K (x₁ + x₂) =
      {z : X | ∃ p ∈ primitiveSet K x₁, ∃ q ∈ primitiveSet K x₂, z = p + q}) ↔
    (∀ y₁ y₂ : Y, primitiveSet K (y₁ + y₂) =
      {w : Y | ∃ p' ∈ primitiveSet K y₁, ∃ q' ∈ primitiveSet K y₂, w = p' + q'}) := by
  constructor
  · intro h y₁ y₂
    have hy : y₁ + y₂ = f (f.symm y₁ + f.symm y₂) := by simp
    rw [hy, ← f.image_primitiveSet, h (f.symm y₁) (f.symm y₂)]
    ext w
    constructor
    · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
      have hfp : f p ∈ primitiveSet K y₁ := by
        simpa [f.apply_symm_apply] using (f.mem_primitiveSet_iff.mpr hp)
      have hfq : f q ∈ primitiveSet K y₂ := by
        simpa [f.apply_symm_apply] using (f.mem_primitiveSet_iff.mpr hq)
      exact ⟨f p, hfp, f q, hfq, f.map_add p q⟩
    · rintro ⟨p', hp', q', hq', rfl⟩
      refine ⟨f.symm p' + f.symm q', ⟨f.symm p', ?_, f.symm q', ?_, rfl⟩, by simp⟩
      · rw [← f.mem_primitiveSet_iff]; simpa using hp'
      · rw [← f.mem_primitiveSet_iff]; simpa using hq'
  · intro h x₁ x₂
    apply f.toEquiv.injective.image_injective
    rw [f.image_primitiveSet, f.map_add, h (f x₁) (f x₂)]
    ext w
    constructor
    · rintro ⟨p', hp', q', hq', rfl⟩
      refine ⟨f.symm p' + f.symm q', ⟨f.symm p', ?_, f.symm q', ?_, rfl⟩, by simp⟩
      · rw [← f.mem_primitiveSet_iff]; simpa using hp'
      · rw [← f.mem_primitiveSet_iff]; simpa using hq'
    · rintro ⟨_, ⟨p, hp, q, hq, rfl⟩, rfl⟩
      exact ⟨f p, f.mem_primitiveSet_iff.mpr hp, f q, f.mem_primitiveSet_iff.mpr hq, f.map_add p q⟩

/-- Invariance of the balanced condition under order-isomorphisms (`d:balanced`). -/
theorem EVSOrderIso.balanced_iff {𝕜 A B : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 A]
    [ExponentialVectorSpace 𝕜 B] (f : EVSOrderIso 𝕜 A B) :
    (∀ x : A, ∀ α : 𝕜, ‖α‖ ≤ 1 → α • x ≤ x) ↔ ∀ y : B, ∀ α : 𝕜, ‖α‖ ≤ 1 → α • y ≤ y := by
  constructor
  · intro h y α hα
    rw [← f.apply_symm_apply y, ← f.map_smul, f.map_le_map_iff]
    exact h (f.symm y) α hα
  · intro h x α hα
    rw [← f.map_le_map_iff, f.map_smul]
    exact h (f x) α hα

/-- Invariance of the homogeneous condition under order-isomorphisms (`d:homo`). -/
theorem EVSOrderIso.homogeneous_iff {𝕜 A B : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 A]
    [ExponentialVectorSpace 𝕜 B] (f : EVSOrderIso 𝕜 A B) :
    (∀ x : A, ∀ α : 𝕜, α • x = (‖α‖ : 𝕜) • x) ↔ ∀ y : B, ∀ α : 𝕜, α • y = (‖α‖ : 𝕜) • y := by
  constructor
  · intro h y α
    rw [← f.apply_symm_apply y, ← f.map_smul, ← f.map_smul, h (f.symm y) α]
  · intro h x α
    apply f.toEquiv.injective
    rw [f.map_smul, f.map_smul, h (f x) α]

/-- Invariance of the convex condition under order-isomorphisms (`d:convex`). -/
theorem EVSOrderIso.convex_iff {𝕜 A B : Type*} [RCLike 𝕜] [ExponentialVectorSpace 𝕜 A]
    [ExponentialVectorSpace 𝕜 B] (f : EVSOrderIso 𝕜 A B) :
    (∀ x : A, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      ((r : 𝕜) + (s : 𝕜)) • x = (r : 𝕜) • x + (s : 𝕜) • x) ↔
    (∀ y : B, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s →
      ((r : 𝕜) + (s : 𝕜)) • y = (r : 𝕜) • y + (s : 𝕜) • y) := by
  constructor
  · intro h y r s hr hs
    rw [← f.apply_symm_apply y, ← f.map_smul, ← f.map_smul, ← f.map_smul, ← f.map_add,
      h (f.symm y) r s hr hs]
  · intro h x r s hr hs
    apply f.toEquiv.injective
    rw [f.map_smul, f.map_add, f.map_smul, f.map_smul, h (f x) r s hr hs]

end Preservation

section EVSPropertyInvariance

/-- Single primitivity is an evs property (`d:sp`). -/
theorem isEVSProperty_isSinglePrimitive.{u} (K : Type*) [Field K] :
    IsEVSProperty.{u} K (fun X _ => IsSinglePrimitive K X) := by
  rw [isEVSProperty_iff]
  intro X Y _ _ ⟨f⟩
  simpa only [isSinglePrimitive_iff] using f.subsingleton_primitiveSet_iff

/-- Zero primitivity is an evs property (`d:zp`). -/
theorem isEVSProperty_isZeroPrimitive.{u} (K : Type*) [Field K] :
    IsEVSProperty.{u} K (fun X _ => IsZeroPrimitive K X) := by
  rw [isEVSProperty_iff]
  intro X Y _ _ ⟨f⟩
  simpa only [isZeroPrimitive_iff] using f.primitiveSet_eq_zero_iff

/-- Additive primitivity is an evs property (`d:ap`). -/
theorem isEVSProperty_isAdditivePrimitive.{u} (K : Type*) [Field K] :
    IsEVSProperty.{u} K (fun X _ => IsAdditivePrimitive K X) := by
  rw [isEVSProperty_iff]
  intro X Y _ _ ⟨f⟩
  simpa only [isAdditivePrimitive_iff] using f.additive_primitiveSet_iff

/-- Being balanced is an evs property (`d:balanced`). -/
theorem isEVSProperty_isBalancedEVS.{u} (𝕜 : Type*) [RCLike 𝕜] :
    IsEVSProperty.{u} 𝕜 (fun X _ => IsBalancedEVS 𝕜 X) := by
  rw [isEVSProperty_iff]
  intro X Y _ _ ⟨f⟩
  simpa only [isBalancedEVS_iff, isBalancedElem_iff] using f.balanced_iff

/-- Being homogeneous is an evs property (`d:homo`). -/
theorem isEVSProperty_isHomogeneousEVS.{u} (𝕜 : Type*) [RCLike 𝕜] :
    IsEVSProperty.{u} 𝕜 (fun X _ => IsHomogeneousEVS 𝕜 X) := by
  rw [isEVSProperty_iff]
  intro X Y _ _ ⟨f⟩
  simpa only [isHomogeneousEVS_iff, isHomogeneousElem_iff] using f.homogeneous_iff

/-- Being convex is an evs property (`d:convex`). -/
theorem isEVSProperty_isConvexEVS.{u} (𝕜 : Type*) [RCLike 𝕜] :
    IsEVSProperty.{u} 𝕜 (fun X _ => IsConvexEVS 𝕜 X) := by
  rw [isEVSProperty_iff]
  intro X Y _ _ ⟨f⟩
  simpa only [isConvexEVS_iff, isConvexElem_iff] using f.convex_iff

end EVSPropertyInvariance

section HomogeneousCounterexample

open scoped VietorisEVS

/-- The sub-evs of symmetric nonempty compact subsets of `ℝ` containing `0`, witnessing that a
homogeneous exponential vector space need not be balanced (`d:homo`). -/
def symmetricZeroCompacts : SubEVS ℝ (TopologicalSpace.NonemptyCompacts ℝ) where
  carrier := {A : TopologicalSpace.NonemptyCompacts ℝ | (-1 : ℝ) • A = A ∧ (0 : ℝ) ∈ A}
  zero_mem' := by
    refine ⟨?_, by simp⟩
    ext x
    simp
  add_mem' {A B} hA hB := by
    refine ⟨?_, ?_⟩
    · rw [ExponentialVectorSpace.smul_add, hA.1, hB.1]
    · rw [VietorisEVS.mem_add]
      exact ⟨0, hA.2, 0, hB.2, zero_add 0⟩
  smul_mem' α {A} hA := by
    refine ⟨?_, ?_⟩
    · calc
        (-1 : ℝ) • (α • A) = ((-1 : ℝ) * α) • A := (ExponentialVectorSpace.mul_smul _ _ _).symm
        _ = (α * (-1 : ℝ)) • A := by rw [mul_comm]
        _ = α • ((-1 : ℝ) • A) := ExponentialVectorSpace.mul_smul _ _ _
        _ = α • A := by rw [hA.1]
    · rw [VietorisEVS.mem_smul]
      exact ⟨0, hA.2, smul_zero α⟩
  primitive_iff' A hA := by
    rw [ExponentialVectorSpace.add_neg_one_smul_eq_zero_iff (K := ℝ), mem_primitiveSpace]
    refine ⟨fun hmin B _ hBA => hmin B hBA, fun hmin => ?_⟩
    have h0le : (0 : TopologicalSpace.NonemptyCompacts ℝ) ≤ A :=
      TopologicalSpace.NonemptyCompacts.singleton_le_iff.mpr hA.2
    have h0mem : (0 : TopologicalSpace.NonemptyCompacts ℝ) ∈
        {B : TopologicalSpace.NonemptyCompacts ℝ | (-1 : ℝ) • B = B ∧ (0 : ℝ) ∈ B} :=
      ⟨by ext x; simp, by simp⟩
    have hA0 : (0 : TopologicalSpace.NonemptyCompacts ℝ) = A := hmin 0 h0mem h0le
    rw [← hA0]
    exact mem_primitiveSpace.mp (zero_mem_primitiveSpace (K := ℝ))
  exists_primitive_le' A hA := by
    have h0mem : (0 : TopologicalSpace.NonemptyCompacts ℝ) ∈
        {B : TopologicalSpace.NonemptyCompacts ℝ | (-1 : ℝ) • B = B ∧ (0 : ℝ) ∈ B} :=
      ⟨by ext x; simp, by simp⟩
    have h0le : (0 : TopologicalSpace.NonemptyCompacts ℝ) ≤ A :=
      TopologicalSpace.NonemptyCompacts.singleton_le_iff.mpr hA.2
    refine ⟨0, h0mem, fun B _ hB0 => ?_, h0le⟩
    exact mem_primitiveSpace.mp (zero_mem_primitiveSpace (K := ℝ)) B hB0

/-- Every element of `symmetricZeroCompacts` satisfies the homogeneity identity (`d:homo`). -/
theorem symmetricZeroCompacts_homogeneous (A : symmetricZeroCompacts) (α : ℝ) :
    α • A = (‖α‖ : ℝ) • A := by
  ext1
  change α • A.1 = (‖α‖ : ℝ) • A.1
  rcases le_total 0 α with hα | hα
  · rw [Real.norm_of_nonneg hα]
  · rw [Real.norm_of_nonpos hα]
    have hneg : (-α : ℝ) = α * (-1 : ℝ) := by ring
    calc
      α • A.1 = α • ((-1 : ℝ) • A.1) := by rw [A.2.1]
      _ = (α * (-1 : ℝ)) • A.1 := (ExponentialVectorSpace.mul_smul _ _ _).symm
      _ = (-α) • A.1 := by rw [← hneg]

/-- `symmetricZeroCompacts` is a homogeneous exponential vector space (`d:homo`). -/
theorem symmetricZeroCompacts_isHomogeneousEVS :
    IsHomogeneousEVS ℝ symmetricZeroCompacts :=
  isHomogeneousEVS_iff.mpr fun A => isHomogeneousElem_iff.mpr (symmetricZeroCompacts_homogeneous A)

/-- `symmetricZeroCompacts` is not balanced (`d:homo`). -/
theorem symmetricZeroCompacts_not_balanced :
    ¬ ∀ (A : symmetricZeroCompacts) (α : ℝ), ‖α‖ ≤ 1 → α • A ≤ A := by
  intro hbal
  let K : TopologicalSpace.NonemptyCompacts ℝ :=
    ⟨⟨{-1, 0, 1}, isCompact_singleton.union (isCompact_singleton.union isCompact_singleton)⟩,
      ⟨0, by simp⟩⟩
  have hKcoe : (K : Set ℝ) = {-1, 0, 1} := rfl
  have hK : K ∈ symmetricZeroCompacts := by
    refine ⟨?_, ?_⟩
    · ext x
      simp only [hKcoe, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩ <;> norm_num
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, Or.inr (Or.inr rfl), by norm_num⟩
        · exact ⟨0, Or.inr (Or.inl rfl), by norm_num⟩
        · exact ⟨-1, Or.inl rfl, by norm_num⟩
    · rw [← SetLike.mem_coe, hKcoe]
      simp
  have hhalf := hbal ⟨K, hK⟩ (1 / 2 : ℝ) (by norm_num)
  have hsub : ((1 / 2 : ℝ) • K) ≤ K := hhalf
  have hmem : (1 / 2 : ℝ) ∈ K := by
    apply hsub
    rw [VietorisEVS.mem_smul]
    refine ⟨1, ?_, by norm_num⟩
    rw [← SetLike.mem_coe, hKcoe]
    simp
  rw [← SetLike.mem_coe, hKcoe] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  norm_num at hmem

/-- `symmetricZeroCompacts` is not a balanced exponential vector space (`d:homo`). -/
theorem symmetricZeroCompacts_not_isBalancedEVS :
    ¬ IsBalancedEVS ℝ symmetricZeroCompacts := by
  rw [isBalancedEVS_iff]
  simpa only [isBalancedElem_iff] using symmetricZeroCompacts_not_balanced

end HomogeneousCounterexample

end MorphismsAndProperties

end Papers.arxiv_2411_15141
end
