module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agissilaos Athanassoulis, Theodoros
   Katsaounis, Irene Kyza, "Efficient numerical approximations for a non-conservative Nonlinear
   Schrodinger equation appearing in wind-forced ocean waves", arXiv:2401.16835,
   https://arxiv.org/abs/2401.16835. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16835.ConformingCubeMesh

/-!
# Unified Conforming Finite Element Partition (`ℙ^ℓ` Simplices or `ℚ^ℓ` Cubes)

This module unifies conforming, shape-regular, quasi-uniform simplicial meshes
(`FiniteElement.IsConformingMesh`, total-degree `ℙ^ℓ` elements) and conforming,
quasi-uniform $d$-dimensional cube meshes (`IsConformingCubeMesh`, coordinate-degree `ℚ^ℓ`
elements) under `ConformingPartition` and `ConformingScalarSpace`, matching `main.tex:177–185`.

All declarations are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_16835

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-- Conforming, shape-regular, quasi-uniform finite element partition `𝒯_h` of `Ω ⊆ ℝ^d`
whose elements are either simplices (`FiniteElement.IsConformingMesh`, total-degree `ℙ^ℓ`) or
$d$-dimensional cubes (`IsConformingCubeMesh`, coordinate-degree `ℚ^ℓ`), matching
`main.tex:177-185`. -/
inductive ConformingPartition {d : ℕ} (Ω : Set Euc[d]) : Type
  | simplicial {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) : ConformingPartition Ω
  | cube {mesh : Finset (CubeCell d)} {Q : ℝ}
      (hmesh : IsConformingCubeMesh Ω mesh Q) : ConformingPartition Ω

namespace ConformingPartition

variable {d : ℕ} {Ω : Set Euc[d]}

theorem isOpen (T : ConformingPartition Ω) : IsOpen Ω :=
  match T with
  | .simplicial hmesh => hmesh.isOpen
  | .cube hmesh => hmesh.isOpen

theorem isCompact_closure (T : ConformingPartition Ω) : IsCompact (closure Ω) :=
  match T with
  | .simplicial hmesh => hmesh.isCompact_closure
  | .cube hmesh => hmesh.isCompact_closure

theorem isBounded (T : ConformingPartition Ω) : Bornology.IsBounded Ω :=
  match T with
  | .simplicial hmesh => hmesh.isBounded
  | .cube hmesh => hmesh.isBounded

end ConformingPartition

/-- Membership predicate in the underlying Lagrange submodule (`ℙ^ℓ` on simplices or `ℚ^ℓ` on
cubes) for a function `f : Euc[d] → ℝ`. -/
@[expose]
def MemPartitionSubmodule {d : ℕ} {Ω : Set Euc[d]}
    (T : ConformingPartition Ω) (ℓ : ℕ) (f : Euc[d] → ℝ) : Prop :=
  match T with
  | @ConformingPartition.simplicial _ _ mesh _ _ _ =>
      f ∈ FiniteElement.lagrangeSimplexSubmodule Ω mesh ℓ
  | @ConformingPartition.cube _ _ mesh _ _ =>
      f ∈ lagrangeCubeSubmodule Ω mesh ℓ

/-- Unified real conforming scalar finite element space on `T : ConformingPartition Ω`
(`ℙ^ℓ` on simplicial meshes and `ℚ^ℓ` on $d$-dimensional cube meshes), vanishing identically
outside `closure Ω`. -/
@[ext]
structure ConformingScalarSpace {d : ℕ} {Ω : Set Euc[d]}
    (T : ConformingPartition Ω) (ℓ : ℕ) where
  /-- Underlying scalar function `ℝ^d → ℝ`. -/
  toFun : Euc[d] → ℝ
  /-- Membership in the simplicial `ℙ^ℓ` or cube `ℚ^ℓ` Lagrange submodule. -/
  mem_space' : MemPartitionSubmodule T ℓ toFun
  /-- Identical vanishing outside `closure Ω`. -/
  eq_zero_of_notMem' : ∀ x ∉ closure Ω, toFun x = 0

namespace ConformingScalarSpace

section Algebraic

variable {d : ℕ} {Ω : Set Euc[d]} {T : ConformingPartition Ω} {ℓ : ℕ}

instance instFunLike : FunLike (ConformingScalarSpace T ℓ) Euc[d] ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[simp, grind =] theorem toFun_eq_coe (f : ConformingScalarSpace T ℓ) : f.toFun = ⇑f := rfl
theorem apply_eq_zero_of_notMem_closure (f : ConformingScalarSpace T ℓ) {x : Euc[d]}
    (hx : x ∉ closure Ω) : f x = 0 := f.eq_zero_of_notMem' x hx

theorem continuousOn_closure (f : ConformingScalarSpace T ℓ) :
    ContinuousOn (f : Euc[d] → ℝ) (closure Ω) := by
  cases T with
  | simplicial _ => exact f.mem_space'.1
  | cube _ => exact f.mem_space'.1

theorem mem_space_zero : MemPartitionSubmodule T ℓ (0 : Euc[d] → ℝ) := by
  cases T with
  | simplicial _ => exact Submodule.zero_mem _
  | cube _ => exact Submodule.zero_mem _

theorem mem_space_add {f g : Euc[d] → ℝ}
    (hf : MemPartitionSubmodule T ℓ f) (hg : MemPartitionSubmodule T ℓ g) :
    MemPartitionSubmodule T ℓ (f + g) := by
  cases T with
  | simplicial _ => exact (FiniteElement.lagrangeSimplexSubmodule _ _ ℓ).add_mem hf hg
  | cube _ => exact (lagrangeCubeSubmodule _ _ ℓ).add_mem hf hg

theorem mem_space_neg {f : Euc[d] → ℝ} (hf : MemPartitionSubmodule T ℓ f) :
    MemPartitionSubmodule T ℓ (-f) := by
  cases T with
  | simplicial _ => exact (FiniteElement.lagrangeSimplexSubmodule _ _ ℓ).neg_mem hf
  | cube _ => exact (lagrangeCubeSubmodule _ _ ℓ).neg_mem hf

theorem mem_space_sub {f g : Euc[d] → ℝ}
    (hf : MemPartitionSubmodule T ℓ f) (hg : MemPartitionSubmodule T ℓ g) :
    MemPartitionSubmodule T ℓ (f - g) := by
  cases T with
  | simplicial _ => exact (FiniteElement.lagrangeSimplexSubmodule _ _ ℓ).sub_mem hf hg
  | cube _ => exact (lagrangeCubeSubmodule _ _ ℓ).sub_mem hf hg

theorem mem_space_smul (c : ℝ) {f : Euc[d] → ℝ} (hf : MemPartitionSubmodule T ℓ f) :
    MemPartitionSubmodule T ℓ (c • f) := by
  cases T with
  | simplicial _ => exact (FiniteElement.lagrangeSimplexSubmodule _ _ ℓ).smul_mem c hf
  | cube _ => exact (lagrangeCubeSubmodule _ _ ℓ).smul_mem c hf

theorem mem_space_nsmul (n : ℕ) {f : Euc[d] → ℝ} (hf : MemPartitionSubmodule T ℓ f) :
    MemPartitionSubmodule T ℓ (n • f) := by
  have hsm : n • f = (n : ℝ) • f := by ext x; simp
  rw [hsm]
  exact mem_space_smul (n : ℝ) hf

theorem mem_space_zsmul (n : ℤ) {f : Euc[d] → ℝ} (hf : MemPartitionSubmodule T ℓ f) :
    MemPartitionSubmodule T ℓ (n • f) := by
  have hsm : n • f = (n : ℝ) • f := by ext x; simp
  rw [hsm]
  exact mem_space_smul (n : ℝ) hf

instance instZero : Zero (ConformingScalarSpace T ℓ) :=
  ⟨⟨0, mem_space_zero, fun _ _ ↦ rfl⟩⟩

instance instAdd : Add (ConformingScalarSpace T ℓ) :=
  ⟨fun f g ↦ ⟨f + g, mem_space_add f.mem_space' g.mem_space',
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx,
      g.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instNeg : Neg (ConformingScalarSpace T ℓ) :=
  ⟨fun f ↦ ⟨-f, mem_space_neg f.mem_space',
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instSub : Sub (ConformingScalarSpace T ℓ) :=
  ⟨fun f g ↦ ⟨f - g, mem_space_sub f.mem_space' g.mem_space',
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx,
      g.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instSMulNat : SMul ℕ (ConformingScalarSpace T ℓ) :=
  ⟨fun n f ↦ ⟨n • f, mem_space_nsmul n f.mem_space',
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instSMulInt : SMul ℤ (ConformingScalarSpace T ℓ) :=
  ⟨fun n f ↦ ⟨n • f, mem_space_zsmul n f.mem_space',
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instSMulReal : SMul ℝ (ConformingScalarSpace T ℓ) :=
  ⟨fun c f ↦ ⟨c • f, mem_space_smul c f.mem_space',
    fun _ hx ↦ by simp [f.apply_eq_zero_of_notMem_closure hx]⟩⟩

instance instAddCommGroup : AddCommGroup (ConformingScalarSpace T ℓ) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule : Module ℝ (ConformingScalarSpace T ℓ) :=
  DFunLike.coe_injective.module ℝ
    { toFun := DFunLike.coe, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

@[simp, grind =] theorem coe_zero : ⇑(0 : ConformingScalarSpace T ℓ) = 0 := rfl
@[simp, grind =] theorem coe_add (f g : ConformingScalarSpace T ℓ) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp, grind =] theorem coe_neg (f : ConformingScalarSpace T ℓ) : ⇑(-f) = -⇑f := rfl
@[simp, grind =] theorem coe_sub (f g : ConformingScalarSpace T ℓ) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp, grind =] theorem coe_smul (c : ℝ) (f : ConformingScalarSpace T ℓ) :
    ⇑(c • f) = c • ⇑f := rfl

theorem ext_iff_eqOn_closure {f g : ConformingScalarSpace T ℓ} :
    f = g ↔ EqOn (f : Euc[d] → ℝ) g (closure Ω) := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ DFunLike.coe_injective (funext fun x ↦ ?_)⟩
  by_cases hx : x ∈ closure Ω
  · exact h hx
  · rw [f.apply_eq_zero_of_notMem_closure hx, g.apply_eq_zero_of_notMem_closure hx]

theorem ext_iff_eqOn_domain {f g : ConformingScalarSpace T ℓ} :
    f = g ↔ EqOn (f : Euc[d] → ℝ) g Ω := by
  refine ⟨fun h ↦ h ▸ eqOn_refl _ _, fun h ↦ ext_iff_eqOn_closure.mpr fun x hx ↦ ?_⟩
  have : (nhdsWithin x Ω).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  exact tendsto_nhds_unique
    ((f.continuousOn_closure x hx).mono_left (nhdsWithin_mono x subset_closure))
    (((g.continuousOn_closure x hx).mono_left (nhdsWithin_mono x subset_closure)).congr'
      (eventuallyEq_nhdsWithin_iff.mpr (.of_forall fun _ hy ↦ (h hy).symm)))

/-- `InnerProductSpace.Core` on `ConformingScalarSpace T ℓ` with `L^2(Ω)` inner product. -/
@[expose, instance_reducible]
def innerProductCore : InnerProductSpace.Core ℝ (ConformingScalarSpace T ℓ) where
  inner f g := ∫ x in Ω, f x * g x
  conj_inner_symm f g := by
    simp only [conj_trivial]
    exact setIntegral_congr_fun T.isOpen.measurableSet fun x _ ↦ mul_comm (g x) (f x)
  re_inner_nonneg _ := integral_nonneg fun _ ↦ mul_self_nonneg _
  add_left f₁ f₂ g := by
    have h₁ : IntegrableOn (fun x ↦ f₁ x * g x) Ω volume :=
      ((f₁.continuousOn_closure.mul g.continuousOn_closure).integrableOn_compact
        T.isCompact_closure).mono_set subset_closure
    have h₂ : IntegrableOn (fun x ↦ f₂ x * g x) Ω volume :=
      ((f₂.continuousOn_closure.mul g.continuousOn_closure).integrableOn_compact
        T.isCompact_closure).mono_set subset_closure
    simp_rw [coe_add, Pi.add_apply, add_mul]; exact integral_add h₁ h₂
  smul_left f g r := by
    simp_rw [coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, conj_trivial]
    exact integral_const_mul r _
  definite f hf := ext_iff_eqOn_domain.mpr fun x hx ↦ by
    have hint : IntegrableOn (fun y ↦ f y * f y) Ω volume :=
      ((f.continuousOn_closure.mul f.continuousOn_closure).integrableOn_compact
        T.isCompact_closure).mono_set subset_closure
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ mul_self_nonneg _) hint).mp hf
    have hmul : f x * f x = 0 := Measure.eqOn_open_of_ae_eq hae T.isOpen
      ((f.continuousOn_closure.mul f.continuousOn_closure).mono subset_closure)
      continuousOn_const hx
    exact mul_self_eq_zero.mp hmul

instance instNormedAddCommGroup : NormedAddCommGroup (ConformingScalarSpace T ℓ) :=
  innerProductCore.toNormedAddCommGroup

instance instInnerProductSpace : InnerProductSpace ℝ (ConformingScalarSpace T ℓ) :=
  InnerProductSpace.ofCore innerProductCore.toCore

theorem inner_def (f g : ConformingScalarSpace T ℓ) : ⟪f, g⟫_ℝ = ∫ x in Ω, f x * g x := rfl

@[simp]
theorem norm_sq_eq_setIntegral (f : ConformingScalarSpace T ℓ) :
    ‖f‖ ^ 2 = ∫ x in Ω, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq f, inner_def]
  simp_rw [sq]

/-- Linear equivalence
`ConformingScalarSpace (.simplicial hmesh) ℓ ≃ₗ[ℝ] FiniteElement.ConformingScalarFE hmesh ℓ`. -/
@[expose]
def toSimplicialEquiv {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) :
    ConformingScalarSpace (.simplicial hmesh) ℓ ≃ₗ[ℝ]
      FiniteElement.ConformingScalarFE hmesh ℓ where
  toFun f := ⟨f, f.mem_space', f.eq_zero_of_notMem'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f, f.2, f.3⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Linear equivalence `ConformingScalarSpace (.cube hmesh) ℓ ≃ₗ[ℝ]
ConformingCubeScalarFE hmesh ℓ`. -/
@[expose]
def toCubeEquiv {mesh : Finset (CubeCell d)} {Q : ℝ}
    (hmesh : IsConformingCubeMesh Ω mesh Q) :
    ConformingScalarSpace (.cube hmesh) ℓ ≃ₗ[ℝ] ConformingCubeScalarFE hmesh ℓ where
  toFun f := ⟨f, f.mem_space', f.eq_zero_of_notMem'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f, f.2, f.3⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [NeZero d]

instance instFiniteDimensional : FiniteDimensional ℝ (ConformingScalarSpace T ℓ) := by
  cases T with
  | simplicial hmesh => exact (toSimplicialEquiv hmesh).symm.finiteDimensional
  | cube hmesh => exact (toCubeEquiv hmesh).symm.finiteDimensional

instance instCompleteSpace : CompleteSpace (ConformingScalarSpace T ℓ) :=
  FiniteDimensional.completeSpace ℝ (ConformingScalarSpace T ℓ)

/-- Bundled linear piecewise gradient `gradLM` on `ConformingScalarSpace T ℓ`. -/
@[expose]
def gradLM : ConformingScalarSpace T ℓ →ₗ[ℝ] (Euc[d] → Euc[d]) :=
  match T with
  | .simplicial hmesh =>
    FiniteElement.ConformingFE.gradLM.comp (toSimplicialEquiv hmesh).toLinearMap
  | .cube hmesh =>
    piecewiseCubeGrad.comp
      (ConformingCubeScalarFE.toSubmoduleLM.comp (toCubeEquiv hmesh).toLinearMap)

/-- Piecewise spatial gradient `q.grad` of `q : ConformingScalarSpace T ℓ`. -/
@[expose]
def grad (q : ConformingScalarSpace T ℓ) : Euc[d] → Euc[d] := gradLM q

@[simp, grind =]
theorem gradLM_apply (q : ConformingScalarSpace T ℓ) (x : Euc[d]) :
    gradLM q x = q.grad x := rfl

theorem memLp_grad (q : ConformingScalarSpace T ℓ) :
    MemLp q.grad 2 (volume.restrict Ω) := by
  cases T with
  | simplicial hmesh =>
    exact FiniteElement.memLp_piecewiseGrad hmesh
      (FiniteElement.ConformingFE.toSubmoduleLM (toSimplicialEquiv hmesh q))
  | cube hmesh =>
    exact memLp_piecewiseCubeGrad hmesh
      (ConformingCubeScalarFE.toSubmoduleLM (toCubeEquiv hmesh q))

/-- Canonical linear Sobolev embedding `ConformingScalarSpace T ℓ →ₗ[ℝ] W^{1,2}(Ω)`. -/
@[expose]
def toW1p : ConformingScalarSpace T ℓ →ₗ[ℝ] TauCeti.W1p volume ⟨Ω, T.isOpen⟩ 2 :=
  match T with
  | .simplicial hmesh =>
    (FiniteElement.scalarFEToW1p hmesh).comp (toSimplicialEquiv hmesh).toLinearMap
  | .cube hmesh =>
    (cubeScalarFEToW1p hmesh).comp (toCubeEquiv hmesh).toLinearMap

theorem value_toW1p_ae (q : ConformingScalarSpace T ℓ) :
    (TauCeti.W1p.value (toW1p q) : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] (q : Euc[d] → ℝ) := by
  cases T with
  | simplicial hmesh => exact FiniteElement.value_scalarFEToW1p_ae hmesh (toSimplicialEquiv hmesh q)
  | cube hmesh => exact value_cubeScalarFEToW1p_ae hmesh (toCubeEquiv hmesh q)

theorem gradient_toW1p_ae (q : ConformingScalarSpace T ℓ) :
    (TauCeti.W1p.gradient (toW1p q) : Euc[d] → Euc[d]) =ᵐ[volume.restrict Ω] q.grad := by
  cases T with
  | simplicial hmesh =>
    exact FiniteElement.gradient_scalarFEToW1p_ae hmesh (toSimplicialEquiv hmesh q)
  | cube hmesh =>
    exact gradient_cubeScalarFEToW1p_ae hmesh (toCubeEquiv hmesh q)

theorem toW1p_mem_w1p0Submodule {q : ConformingScalarSpace T ℓ}
    (hq0 : ∀ x ∈ frontier Ω, q x = 0) :
    toW1p q ∈ TauCeti.w1p0Submodule volume ⟨Ω, T.isOpen⟩ 2 :=
  TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) T.isBounded
    q.continuousOn_closure hq0 (value_toW1p_ae q)

end Algebraic

end ConformingScalarSpace

section CubeWitness2D

private lemma unitSquareBubble_mem_coordPolySubmodule :
    (fun x : Euc[2] ↦ x 0 * (1 - x 0) * x 1 * (1 - x 1)) ∈ coordPolySubmodule 2 2 := by
  let a : Fin 2 → ℕ := ![1, 1]
  let b : Fin 2 → ℕ := ![2, 1]
  let c : Fin 2 → ℕ := ![1, 2]
  let d : Fin 2 → ℕ := ![2, 2]
  have ha : coordMonomialFun a ∈ coordPolySubmodule 2 2 :=
    coordMonomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide
  have hb : coordMonomialFun b ∈ coordPolySubmodule 2 2 :=
    coordMonomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide
  have hc : coordMonomialFun c ∈ coordPolySubmodule 2 2 :=
    coordMonomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide
  have hd : coordMonomialFun d ∈ coordPolySubmodule 2 2 :=
    coordMonomialFun_mem_coordPolySubmodule fun i ↦ by fin_cases i <;> decide
  have heq : (fun x : Euc[2] ↦ x 0 * (1 - x 0) * x 1 * (1 - x 1)) =
      coordMonomialFun a - coordMonomialFun b - coordMonomialFun c + coordMonomialFun d := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, coordMonomialFun_apply, Fin.prod_univ_two, a, b, c, d,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ha hb) hc) hd

/-- Concrete 2D cube-mesh Dirichlet non-vacuity witness: on the singleton unit-square cube mesh
`(0, 1)^2`, there is a nonzero coordinate-degree `ℚ^2` element vanishing on `frontier Ω`. -/
theorem exists_nontrivial_cube_dirichlet_2d :
    ∃ (Ω : Set Euc[2]) (mesh : Finset (CubeCell 2)) (Q : ℝ)
      (hmesh : IsConformingCubeMesh Ω mesh Q)
      (χ : ConformingScalarSpace (.cube hmesh) 2),
      (∀ x ∈ frontier Ω, χ x = 0) ∧ χ ≠ 0 := by
  let K : CubeCell 2 := ⟨fun _ ↦ 0, 1, one_pos⟩
  let hmesh : IsConformingCubeMesh K.openSet {K} 1 := isConformingCubeMesh_singleton K
  let b : Euc[2] → ℝ := fun x ↦ x 0 * (1 - x 0) * x 1 * (1 - x 1)
  have hb_cont : Continuous b :=
    ((((EuclideanSpace.proj (0 : Fin 2)).continuous).mul
      (continuous_const.sub (EuclideanSpace.proj (0 : Fin 2)).continuous)).mul
      (EuclideanSpace.proj (1 : Fin 2)).continuous).mul
      (continuous_const.sub (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hb_mem : MemPartitionSubmodule (.cube hmesh) 2 ((closure K.openSet).indicator b) := by
    refine ⟨hb_cont.continuousOn.congr fun _ hx ↦ Set.indicator_of_mem hx b, fun L hL ↦ ?_⟩
    simp only [Finset.mem_singleton] at hL; subst hL
    refine ⟨b, unitSquareBubble_mem_coordPolySubmodule, fun x hx ↦ ?_⟩
    exact Set.indicator_of_mem (K.closure_openSet_eq_closedSet ▸ hx) b
  let χ : ConformingScalarSpace (.cube hmesh) 2 :=
    ⟨(closure K.openSet).indicator b, hb_mem, fun _ hx ↦ Set.indicator_of_notMem hx b⟩
  refine ⟨K.openSet, {K}, 1, hmesh, χ, fun x hx ↦ ?_, fun h0 ↦ ?_⟩
  · have hx_cl : x ∈ closure K.openSet := frontier_subset_closure hx
    rw [show χ x = b x from Set.indicator_of_mem hx_cl b]
    rw [K.frontier_openSet_eq_iUnion_face, mem_iUnion] at hx
    obtain ⟨s, hs⟩ := hx
    cases s with
    | inl i =>
      have hi := (K.mem_face_inl_iff.mp hs).2
      fin_cases i <;> (simp [K] at hi; simp [b, hi])
    | inr i =>
      have hi := (K.mem_face_inr_iff.mp hs).2
      fin_cases i <;> (simp [K] at hi; simp [b, hi])
  · let mid : Euc[2] := WithLp.toLp 2 (fun _ ↦ 1 / 2)
    have hmid_mem : mid ∈ K.openSet := fun _ ↦ by
      change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 0 + 1; norm_num
    have hval0 : χ mid = 0 := congrArg (fun u : ConformingScalarSpace (.cube hmesh) 2 ↦ u mid) h0
    have hval : χ mid = 1 / 16 := by
      rw [show χ mid = b mid from Set.indicator_of_mem (subset_closure hmid_mem) b]
      simp [b, mid]; norm_num
    linarith

end CubeWitness2D

end Papers.arxiv_2401_16835

end
