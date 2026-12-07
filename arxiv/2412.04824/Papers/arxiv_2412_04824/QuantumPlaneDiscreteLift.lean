/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Taylor spectrum of a Banach
   module over the quantum plane", arXiv:2412.04824, https://arxiv.org/abs/2412.04824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04824.Defs
public import PaperLib.Analysis.LocallyConvex.BalancedTensorModule
public import PaperLib.Analysis.LocallyConvex.TopologicalHomology
import PaperLib.Analysis.LocallyConvex.ProjectiveTensorLift
import TauCeti.QuantumGroups.QuantumPlane.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend

/-!
# Discrete Seminorm Lifting and Resolution Differentials (`arXiv:2412.04824`)

Supporting infrastructure for the three-term admissible free left
`QuantumPlaneAnalytic q`-module resolution $\mathcal{R}(\mathcal{O}_q(\mathbb{C}^2)
\widehat{\otimes} X)$:
- Coefficient spaces `resolutionCoeff X` and their locally convex instances.
- Monomial bases `yBasis q` and `xBasis q hq0` of `DiscreteQuantumPlane q`, weighted
  $\ell^1$ submultiplicative seminorms `weightedL1Seminorm`, and continuous lifting
  `liftFromDiscrete` to `FreeLeftModule ℂ (QuantumPlaneAnalytic q) F`.
- Augmentation `resEps`, differentials `resD0`, `resD1`, `resD`, section `resS0`, and
  uniform monomial seminorm bounds `monomial_tmul_bound`.
-/

public section

open Filter Topology LocallyConvex
open scoped NNReal

namespace Papers.arxiv_2412_04824

universe u

section ResolutionCoeff

/-- Coefficient spaces of the three-term admissible free resolution of a left
`QuantumPlaneAnalytic q`-module `X`: degrees `0`, `1`, `2` are `X`, `X × X`, `X`, and higher
degrees are the trivial space `Fin 0 → X`. -/
abbrev resolutionCoeff (X : Type u) : ℕ → Type u
  | 0 => X
  | 1 => X × X
  | 2 => X
  | _ + 3 => Fin 0 → X

namespace resolutionCoeff

variable {X : Type u}

/-- Degreewise `AddCommGroup` instance for `resolutionCoeff X`. -/
scoped instance instAddCommGroup [AddCommGroup X] : ∀ n, AddCommGroup (resolutionCoeff X n)
  | 0 => inferInstanceAs (AddCommGroup X)
  | 1 => inferInstanceAs (AddCommGroup (X × X))
  | 2 => inferInstanceAs (AddCommGroup X)
  | _ + 3 => inferInstanceAs (AddCommGroup (Fin 0 → X))

/-- Degreewise `Module ℂ` instance for `resolutionCoeff X`. -/
scoped instance instModule [AddCommGroup X] [Module ℂ X] : ∀ n, Module ℂ (resolutionCoeff X n)
  | 0 => inferInstanceAs (Module ℂ X)
  | 1 => inferInstanceAs (Module ℂ (X × X))
  | 2 => inferInstanceAs (Module ℂ X)
  | _ + 3 => inferInstanceAs (Module ℂ (Fin 0 → X))

/-- Degreewise `UniformSpace` instance for `resolutionCoeff X`. -/
scoped instance instUniformSpace [UniformSpace X] : ∀ n, UniformSpace (resolutionCoeff X n)
  | 0 => inferInstanceAs (UniformSpace X)
  | 1 => inferInstanceAs (UniformSpace (X × X))
  | 2 => inferInstanceAs (UniformSpace X)
  | _ + 3 => inferInstanceAs (UniformSpace (Fin 0 → X))

/-- Degreewise `IsUniformAddGroup` instance for `resolutionCoeff X`. -/
scoped instance instIsUniformAddGroup [AddCommGroup X] [UniformSpace X] [IsUniformAddGroup X] :
    ∀ n, IsUniformAddGroup (resolutionCoeff X n)
  | 0 => inferInstanceAs (IsUniformAddGroup X)
  | 1 => inferInstanceAs (IsUniformAddGroup (X × X))
  | 2 => inferInstanceAs (IsUniformAddGroup X)
  | _ + 3 => inferInstanceAs (IsUniformAddGroup (Fin 0 → X))

/-- Degreewise `T2Space` instance for `resolutionCoeff X`. -/
scoped instance instT2Space [UniformSpace X] [T2Space X] : ∀ n, T2Space (resolutionCoeff X n)
  | 0 => inferInstanceAs (T2Space X)
  | 1 => inferInstanceAs (T2Space (X × X))
  | 2 => inferInstanceAs (T2Space X)
  | _ + 3 => inferInstanceAs (T2Space (Fin 0 → X))

/-- Degreewise `CompleteSpace` instance for `resolutionCoeff X`. -/
scoped instance instCompleteSpace [UniformSpace X] [CompleteSpace X] :
    ∀ n, CompleteSpace (resolutionCoeff X n)
  | 0 => inferInstanceAs (CompleteSpace X)
  | 1 => inferInstanceAs (CompleteSpace (X × X))
  | 2 => inferInstanceAs (CompleteSpace X)
  | _ + 3 => inferInstanceAs (CompleteSpace (Fin 0 → X))

/-- Degreewise `ContinuousSMul ℂ` instance for `resolutionCoeff X`. -/
scoped instance instContinuousSMul [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [ContinuousSMul ℂ X] :
    ∀ n, ContinuousSMul ℂ (resolutionCoeff X n)
  | 0 => inferInstanceAs (ContinuousSMul ℂ X)
  | 1 => inferInstanceAs (ContinuousSMul ℂ (X × X))
  | 2 => inferInstanceAs (ContinuousSMul ℂ X)
  | _ + 3 => inferInstanceAs (ContinuousSMul ℂ (Fin 0 → X))

/-- Degreewise `PolynormableSpace ℂ` instance for `resolutionCoeff X`. -/
scoped instance instPolynormableSpace [AddCommGroup X] [Module ℂ X] [UniformSpace X]
    [PolynormableSpace ℂ X] : ∀ n, PolynormableSpace ℂ (resolutionCoeff X n)
  | 0 => inferInstanceAs (PolynormableSpace ℂ X)
  | 1 => inferInstanceAs (PolynormableSpace ℂ (X × X))
  | 2 => inferInstanceAs (PolynormableSpace ℂ X)
  | _ + 3 => inferInstanceAs (PolynormableSpace ℂ (Fin 0 → X))

/-- Subsingleton instance in degrees `n + 3` for `resolutionCoeff X`. -/
scoped instance instSubsingletonHigh (n : ℕ) : Subsingleton (resolutionCoeff X (n + 3)) :=
  inferInstanceAs (Subsingleton (Fin 0 → X))

end resolutionCoeff

end ResolutionCoeff

open scoped resolutionCoeff

section DiscreteSeminormsAndLift

/-- Monomial basis `y^j * x^k` of `DiscreteQuantumPlane q`. -/
noncomputable def yBasis (q : ℂ) :
    Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q) :=
  (TauCeti.QuantumPlane.basis (q⁻¹)).map (DiscreteQuantumPlane.toAlgEquiv q).symm.toLinearEquiv

theorem yBasis_apply (q : ℂ) (j k : ℕ) :
    yBasis q (j, k) = DiscreteQuantumPlane.y q ^ j * DiscreteQuantumPlane.x q ^ k := by
  apply (DiscreteQuantumPlane.toAlgEquiv q).injective
  simp only [yBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    AlgEquiv.apply_symm_apply, map_mul, map_pow,
    DiscreteQuantumPlane.toAlgEquiv_x, DiscreteQuantumPlane.toAlgEquiv_y,
    TauCeti.QuantumPlane.basis_apply]

theorem yBasis_mul (q : ℂ) (j k a b : ℕ) :
    yBasis q (j, k) * yBasis q (a, b) = (q⁻¹) ^ (k * a) • yBasis q (j + a, k + b) := by
  apply (DiscreteQuantumPlane.toAlgEquiv q).injective
  simp only [yBasis, Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply,
    map_mul, map_smul, AlgEquiv.apply_symm_apply,
    TauCeti.QuantumPlane.basis_mul_basis]

theorem discrete_x_pow_mul_y_pow (q : ℂ) (k j : ℕ) :
    DiscreteQuantumPlane.x q ^ k * DiscreteQuantumPlane.y q ^ j =
      (q⁻¹) ^ (k * j) • (DiscreteQuantumPlane.y q ^ j * DiscreteQuantumPlane.x q ^ k) := by
  apply (DiscreteQuantumPlane.toAlgEquiv q).injective
  simp only [map_mul, map_pow, map_smul, DiscreteQuantumPlane.toAlgEquiv_x,
    DiscreteQuantumPlane.toAlgEquiv_y]
  exact TauCeti.QuantumPlane.x_pow_mul_y_pow (q := q⁻¹) k j

theorem discrete_y_pow_mul_x_pow {q : ℂ} (hq0 : q ≠ 0) (j k : ℕ) :
    DiscreteQuantumPlane.y q ^ j * DiscreteQuantumPlane.x q ^ k =
      q ^ (k * j) • (DiscreteQuantumPlane.x q ^ k * DiscreteQuantumPlane.y q ^ j) := by
  rw [discrete_x_pow_mul_y_pow, smul_smul, ← mul_pow, mul_inv_cancel₀ hq0, one_pow, one_smul]

/-- Monomial basis `x^k * y^j` of `DiscreteQuantumPlane q` when `q ≠ 0`. -/
noncomputable def xBasis (q : ℂ) (hq0 : q ≠ 0) :
    Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q) :=
  ((yBasis q).reindex (Equiv.prodComm ℕ ℕ)).unitsSMul
    (fun kj ↦ Units.mk0 ((q⁻¹) ^ (kj.1 * kj.2)) (pow_ne_zero _ (inv_ne_zero hq0)))

theorem xBasis_apply {q : ℂ} (hq0 : q ≠ 0) (k j : ℕ) :
    xBasis q hq0 (k, j) = DiscreteQuantumPlane.x q ^ k * DiscreteQuantumPlane.y q ^ j := by
  simp only [xBasis, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply,
    Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Units.smul_def, Units.val_mk0]
  rw [yBasis_apply, discrete_x_pow_mul_y_pow]

theorem xBasis_mul {q : ℂ} (hq0 : q ≠ 0) (k j a b : ℕ) :
    xBasis q hq0 (k, j) * xBasis q hq0 (a, b) = q ^ (j * a) • xBasis q hq0 (k + a, j + b) := by
  rw [xBasis_apply, xBasis_apply, xBasis_apply]
  calc (DiscreteQuantumPlane.x q ^ k * DiscreteQuantumPlane.y q ^ j) *
        (DiscreteQuantumPlane.x q ^ a * DiscreteQuantumPlane.y q ^ b)
      = DiscreteQuantumPlane.x q ^ k *
          (DiscreteQuantumPlane.y q ^ j * DiscreteQuantumPlane.x q ^ a) *
          DiscreteQuantumPlane.y q ^ b := by simp only [mul_assoc]
    _ = DiscreteQuantumPlane.x q ^ k *
          (q ^ (a * j) • (DiscreteQuantumPlane.x q ^ a * DiscreteQuantumPlane.y q ^ j)) *
          DiscreteQuantumPlane.y q ^ b := by rw [discrete_y_pow_mul_x_pow hq0]
    _ = q ^ (j * a) • ((DiscreteQuantumPlane.x q ^ k * DiscreteQuantumPlane.x q ^ a) *
          (DiscreteQuantumPlane.y q ^ j * DiscreteQuantumPlane.y q ^ b)) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, mul_comm a j]
    _ = q ^ (j * a) •
          (DiscreteQuantumPlane.x q ^ (k + a) * DiscreteQuantumPlane.y q ^ (j + b)) := by
          rw [← pow_add, ← pow_add]

/-- Finite-sum triangle inequality for a complex seminorm. -/
theorem seminorm_sum_le {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (p : Seminorm ℂ E) (s : Finset ι) (f : ι → E) :
    p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add p _ _).trans (add_le_add_right ih (p (f a)))

private theorem basis_repr_sum {q : ℂ} (b : Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q))
    (a : DiscreteQuantumPlane q) :
    ∑ ij ∈ (b.repr a).support, b.repr a ij • b ij = a := by
  have h := b.linearCombination_repr a
  simpa [Finsupp.linearCombination_apply, Finsupp.sum] using h

/-- Weighted $\ell^1$ seminorm associated to a `ℕ × ℕ`-indexed basis `b` of
`DiscreteQuantumPlane q` and weight `M ≥ 0`. -/
noncomputable def weightedL1Seminorm {q : ℂ}
    (b : Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q)) (M : ℝ) (hM : 0 ≤ M) :
    Seminorm ℂ (DiscreteQuantumPlane q) where
  toFun a := ∑ ij ∈ (b.repr a).support, ‖b.repr a ij‖ * M ^ (ij.1 + ij.2)
  map_zero' := by simp
  add_le' a₁ a₂ := by
    classical
    simp only [map_add]
    have hsub : (b.repr a₁ + b.repr a₂).support ⊆ (b.repr a₁).support ∪ (b.repr a₂).support :=
      Finsupp.support_add
    calc ∑ ij ∈ (b.repr a₁ + b.repr a₂).support,
            ‖(b.repr a₁ + b.repr a₂) ij‖ * M ^ (ij.1 + ij.2)
        ≤ ∑ ij ∈ (b.repr a₁).support ∪ (b.repr a₂).support,
            ‖(b.repr a₁ + b.repr a₂) ij‖ * M ^ (ij.1 + ij.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            mul_nonneg (norm_nonneg _) (pow_nonneg hM _)
      _ ≤ ∑ ij ∈ (b.repr a₁).support ∪ (b.repr a₂).support,
            (‖b.repr a₁ ij‖ * M ^ (ij.1 + ij.2) + ‖b.repr a₂ ij‖ * M ^ (ij.1 + ij.2)) := by
          refine Finset.sum_le_sum fun ij _ ↦ ?_
          rw [Finsupp.add_apply, ← add_mul]
          exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hM _)
      _ = ∑ ij ∈ (b.repr a₁).support, ‖b.repr a₁ ij‖ * M ^ (ij.1 + ij.2) +
            ∑ ij ∈ (b.repr a₂).support, ‖b.repr a₂ ij‖ * M ^ (ij.1 + ij.2) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · exact (Finset.sum_subset Finset.subset_union_left fun ij _ hnot ↦ by
              simp [Finsupp.notMem_support_iff.mp hnot]).symm
          · exact (Finset.sum_subset Finset.subset_union_right fun ij _ hnot ↦ by
              simp [Finsupp.notMem_support_iff.mp hnot]).symm
  neg' a := by
    simp only [map_neg, Finsupp.support_neg, Finsupp.neg_apply, norm_neg]
  smul' c a := by
    classical
    simp only [map_smul]
    have hsub : (c • b.repr a).support ⊆ (b.repr a).support := Finsupp.support_smul
    rw [Finset.sum_subset hsub (fun ij _ hnot ↦ by
      simp [Finsupp.notMem_support_iff.mp hnot])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_assoc]

theorem weightedL1Seminorm_apply {q : ℂ}
    (b : Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q)) (M : ℝ) (hM : 0 ≤ M)
    (a : DiscreteQuantumPlane q) :
    weightedL1Seminorm b M hM a =
      ∑ ij ∈ (b.repr a).support, ‖b.repr a ij‖ * M ^ (ij.1 + ij.2) := by rfl

theorem weightedL1Seminorm_apply_basis {q : ℂ}
    (b : Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q)) (M : ℝ) (hM : 0 ≤ M) (ij : ℕ × ℕ) :
    weightedL1Seminorm b M hM (b ij) = M ^ (ij.1 + ij.2) := by
  rw [weightedL1Seminorm_apply, b.repr_self]
  simp

/-- Submultiplicativity of `weightedL1Seminorm b M hM` whenever basis products scale by scalars
of norm `≤ 1`. -/
theorem weightedL1Seminorm_isSubmultiplicative {q : ℂ}
    (b : Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q)) (M : ℝ) (hM : 0 ≤ M)
    (hmul : ∀ ij ab : ℕ × ℕ,
      ∃ c : ℂ, ‖c‖ ≤ 1 ∧ b ij * b ab = c • b (ij.1 + ab.1, ij.2 + ab.2)) :
    (weightedL1Seminorm b M hM).IsSubmultiplicative := by
  rw [Seminorm.isSubmultiplicative_iff]
  intro a₁ a₂
  let Q := weightedL1Seminorm b M hM
  have h1 : a₁ = ∑ ij ∈ (b.repr a₁).support, b.repr a₁ ij • b ij := (basis_repr_sum b a₁).symm
  have h2 : a₂ = ∑ ab ∈ (b.repr a₂).support, b.repr a₂ ab • b ab := (basis_repr_sum b a₂).symm
  have hprod : a₁ * a₂ =
      ∑ ij ∈ (b.repr a₁).support, ∑ ab ∈ (b.repr a₂).support,
        (b.repr a₁ ij * b.repr a₂ ab) • (b ij * b ab) := by
    conv_lhs => rw [h1, h2]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hprod]
  calc Q (∑ ij ∈ (b.repr a₁).support, ∑ ab ∈ (b.repr a₂).support,
            (b.repr a₁ ij * b.repr a₂ ab) • (b ij * b ab))
      ≤ ∑ ij ∈ (b.repr a₁).support, Q (∑ ab ∈ (b.repr a₂).support,
            (b.repr a₁ ij * b.repr a₂ ab) • (b ij * b ab)) := seminorm_sum_le Q _ _
    _ ≤ ∑ ij ∈ (b.repr a₁).support, ∑ ab ∈ (b.repr a₂).support,
            Q ((b.repr a₁ ij * b.repr a₂ ab) • (b ij * b ab)) :=
          Finset.sum_le_sum fun _ _ ↦ seminorm_sum_le Q _ _
    _ ≤ ∑ ij ∈ (b.repr a₁).support, ∑ ab ∈ (b.repr a₂).support,
            (‖b.repr a₁ ij‖ * M ^ (ij.1 + ij.2)) * (‖b.repr a₂ ab‖ * M ^ (ab.1 + ab.2)) := by
          refine Finset.sum_le_sum fun ij _ ↦ Finset.sum_le_sum fun ab _ ↦ ?_
          obtain ⟨c, hc, hbm⟩ := hmul ij ab
          rw [hbm, map_smul_eq_mul, map_smul_eq_mul, norm_mul,
            weightedL1Seminorm_apply_basis]
          have hexp : M ^ (ij.1 + ab.1 + (ij.2 + ab.2)) =
              M ^ (ij.1 + ij.2) * M ^ (ab.1 + ab.2) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]
          have hnn : 0 ≤ ‖b.repr a₁ ij‖ * ‖b.repr a₂ ab‖ *
              (M ^ (ij.1 + ij.2) * M ^ (ab.1 + ab.2)) :=
            mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg (pow_nonneg hM _) (pow_nonneg hM _))
          calc ‖b.repr a₁ ij‖ * ‖b.repr a₂ ab‖ * (‖c‖ * (M ^ (ij.1 + ij.2) * M ^ (ab.1 + ab.2)))
              = ‖c‖ * (‖b.repr a₁ ij‖ * ‖b.repr a₂ ab‖ *
                  (M ^ (ij.1 + ij.2) * M ^ (ab.1 + ab.2))) := by ring
            _ ≤ 1 * (‖b.repr a₁ ij‖ * ‖b.repr a₂ ab‖ *
                  (M ^ (ij.1 + ij.2) * M ^ (ab.1 + ab.2))) :=
                mul_le_mul_of_nonneg_right hc hnn
            _ = (‖b.repr a₁ ij‖ * M ^ (ij.1 + ij.2)) * (‖b.repr a₂ ab‖ * M ^ (ab.1 + ab.2)) := by
                ring
    _ = Q a₁ * Q a₂ := by
          rw [weightedL1Seminorm_apply, weightedL1Seminorm_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij _ ↦ (Finset.mul_sum _ _ _).symm

/-- Extend a basis-level bilinear seminorm bound to all elements of `DiscreteQuantumPlane q`
using `weightedL1Seminorm`. -/
theorem bilin_bound_of_basis_bound {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [AddCommGroup G] [Module ℂ G]
    (b : Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q)) (M : ℝ) (hM : 0 ≤ M)
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (r : Seminorm ℂ G) (qF : Seminorm ℂ F) (C : ℝ)
    (hbasis : ∀ (i j : ℕ) (x : F), r (B₀ (b (i, j)) x) ≤ C * M ^ (i + j) * qF x) :
    ∀ a x, r (B₀ a x) ≤ C * weightedL1Seminorm b M hM a * qF x := by
  intro a x
  have ha : a = ∑ ij ∈ (b.repr a).support, b.repr a ij • b ij := (basis_repr_sum b a).symm
  conv_lhs => rw [ha]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  calc r (∑ ij ∈ (b.repr a).support, b.repr a ij • B₀ (b ij) x)
      ≤ ∑ ij ∈ (b.repr a).support, r (b.repr a ij • B₀ (b ij) x) := seminorm_sum_le r _ _
    _ = ∑ ij ∈ (b.repr a).support, ‖b.repr a ij‖ * r (B₀ (b ij) x) :=
          Finset.sum_congr rfl fun ij _ ↦ map_smul_eq_mul r _ _
    _ ≤ ∑ ij ∈ (b.repr a).support, ‖b.repr a ij‖ * (C * M ^ (ij.1 + ij.2) * qF x) :=
          Finset.sum_le_sum fun ij _ ↦
            mul_le_mul_of_nonneg_left (hbasis ij.1 ij.2 x) (norm_nonneg _)
    _ = C * weightedL1Seminorm b M hM a * qF x := by
          rw [weightedL1Seminorm_apply, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij _ ↦ by ring

private theorem envelope_seminorm_bound {q : ℂ} (p : Seminorm ℂ (QuantumPlaneAnalytic q))
    (hp : Continuous p) :
    ∃ (p_sub : Seminorm ℂ (DiscreteQuantumPlane q)) (C : ℝ),
      p_sub.IsSubmultiplicative ∧ 0 ≤ C ∧
      ∀ a : DiscreteQuantumPlane q, p (toQuantumPlaneAnalytic q a) ≤ C * p_sub a := by
  have hws := IsArensMichaelAlgebra.withSeminorms_submultiplicative
    (𝕜 := ℂ) (A := QuantumPlaneAnalytic q)
  obtain ⟨s, C, _, hle⟩ := Seminorm.bound_of_continuous hws p hp
  have hsup_sub : (s.sup (fun i ↦ i.1)).IsSubmultiplicative :=
    Seminorm.isSubmultiplicative_finsetSup fun i _ ↦ i.2.2
  refine ⟨(s.sup (fun i ↦ i.1)).comp (toQuantumPlaneAnalytic q).toLinearMap, (C : ℝ),
    Seminorm.isSubmultiplicative_comp_algHom hsup_sub (toQuantumPlaneAnalytic q),
    C.coe_nonneg, fun a ↦ ?_⟩
  have h1 := hle (toQuantumPlaneAnalytic q a)
  rw [smul_apply, NNReal.smul_def, smul_eq_mul] at h1
  exact h1

private noncomputable def extendSubmultSeminorm {q : ℂ}
    (p : Seminorm ℂ (DiscreteQuantumPlane q)) (hp : p.IsSubmultiplicative) :
    Seminorm ℂ (QuantumPlaneAnalytic q) :=
  let _ := IsArensMichaelAlgebra.of_normed
    (𝕜 := ℂ) (A := ArensMichael.LocalAlgebraCompletion p hp)
  let φ : QuantumPlaneAnalytic q →A[ℂ] ArensMichael.LocalAlgebraCompletion p hp :=
    (isEnvelope_toQuantumPlaneAnalytic q).extend _
      (ArensMichael.toLocalAlgebraCompletion p hp) continuous_of_discreteTopology
  (normSeminorm ℂ (ArensMichael.LocalAlgebraCompletion p hp)).comp φ.toLinearMap

private theorem continuous_extendSubmultSeminorm {q : ℂ}
    (p : Seminorm ℂ (DiscreteQuantumPlane q)) (hp : p.IsSubmultiplicative) :
    Continuous (extendSubmultSeminorm p hp) := by
  let _ := IsArensMichaelAlgebra.of_normed
    (𝕜 := ℂ) (A := ArensMichael.LocalAlgebraCompletion p hp)
  exact continuous_norm.comp
    ((isEnvelope_toQuantumPlaneAnalytic q).extend _
      (ArensMichael.toLocalAlgebraCompletion p hp) continuous_of_discreteTopology).continuous

private theorem extendSubmultSeminorm_apply {q : ℂ}
    (p : Seminorm ℂ (DiscreteQuantumPlane q)) (hp : p.IsSubmultiplicative)
    (a : DiscreteQuantumPlane q) :
    extendSubmultSeminorm p hp (toQuantumPlaneAnalytic q a) = p a := by
  let _ := IsArensMichaelAlgebra.of_normed
    (𝕜 := ℂ) (A := ArensMichael.LocalAlgebraCompletion p hp)
  change ‖((isEnvelope_toQuantumPlaneAnalytic q).extend _
    (ArensMichael.toLocalAlgebraCompletion p hp) continuous_of_discreteTopology)
    (toQuantumPlaneAnalytic q a)‖ = p a
  rw [ArensMichael.IsEnvelope.extend_apply]
  exact ArensMichael.norm_toLocalAlgebraCompletion p hp a

private theorem submult_pow_le {q : ℂ} {p : Seminorm ℂ (DiscreteQuantumPlane q)}
    (hp : p.IsSubmultiplicative) (a : DiscreteQuantumPlane q) {M : ℝ} (hM1 : 1 ≤ M)
    (ha : p a ≤ M) :
    ∀ n : ℕ, p (a ^ n) ≤ max 1 (p 1) * M ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ']
      calc p (a * a ^ n) ≤ p a * p (a ^ n) := hp.mul_le a (a ^ n)
        _ ≤ M * (max 1 (p 1) * M ^ n) :=
            mul_le_mul ha (submult_pow_le hp a hM1 ha n) (apply_nonneg p _) (by linarith)
        _ = max 1 (p 1) * M ^ (n + 1) := by rw [pow_succ']; ring

private theorem submult_monomial_bound {q : ℂ} {p : Seminorm ℂ (DiscreteQuantumPlane q)}
    (hp : p.IsSubmultiplicative) :
    ∃ (K M : ℝ), 0 ≤ K ∧ 1 ≤ M ∧
      (∀ j k : ℕ, p (DiscreteQuantumPlane.y q ^ j * DiscreteQuantumPlane.x q ^ k) ≤
        K * M ^ (j + k)) ∧
      (∀ k j : ℕ, p (DiscreteQuantumPlane.x q ^ k * DiscreteQuantumPlane.y q ^ j) ≤
        K * M ^ (k + j)) := by
  let K₀ := max 1 (p 1)
  let M := max 1 (max (p (DiscreteQuantumPlane.x q)) (p (DiscreteQuantumPlane.y q)))
  have hK₀ : 0 ≤ K₀ := by positivity
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMx : p (DiscreteQuantumPlane.x q) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMy : p (DiscreteQuantumPlane.y q) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K₀ * K₀, M, mul_nonneg hK₀ hK₀, hM1, fun j k ↦ ?_, fun k j ↦ ?_⟩
  · calc p (DiscreteQuantumPlane.y q ^ j * DiscreteQuantumPlane.x q ^ k)
        ≤ p (DiscreteQuantumPlane.y q ^ j) * p (DiscreteQuantumPlane.x q ^ k) := hp.mul_le _ _
      _ ≤ (K₀ * M ^ j) * (K₀ * M ^ k) :=
          mul_le_mul (submult_pow_le hp _ hM1 hMy j) (submult_pow_le hp _ hM1 hMx k)
            (apply_nonneg p _) (mul_nonneg hK₀ (pow_nonneg (by linarith) j))
      _ = (K₀ * K₀) * M ^ (j + k) := by rw [pow_add]; ring
  · calc p (DiscreteQuantumPlane.x q ^ k * DiscreteQuantumPlane.y q ^ j)
        ≤ p (DiscreteQuantumPlane.x q ^ k) * p (DiscreteQuantumPlane.y q ^ j) := hp.mul_le _ _
      _ ≤ (K₀ * M ^ k) * (K₀ * M ^ j) :=
          mul_le_mul (submult_pow_le hp _ hM1 hMx k) (submult_pow_le hp _ hM1 hMy j)
            (apply_nonneg p _) (mul_nonneg hK₀ (pow_nonneg (by linarith) k))
      _ = (K₀ * K₀) * M ^ (k + j) := by rw [pow_add]; ring

private theorem eq_zero_of_forall_continuous_seminorm {G : Type*}
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [T2Space G] [PolynormableSpace ℂ G]
    {g : G} (hg : ∀ r : Seminorm ℂ G, Continuous r → r g = 0) : g = 0 := by
  by_contra hne
  have hmem : ({g}ᶜ : Set G) ∈ 𝓝 (0 : G) :=
    isClosed_singleton.isOpen_compl.mem_nhds (by simp [Ne.symm hne])
  obtain ⟨r, hr, hsub⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ G).mem_iff.mp hmem
  have hball : g ∈ r.ball 0 1 := by
    rw [Seminorm.mem_ball_zero, hg r hr]
    exact zero_lt_one
  exact hsub hball rfl

private noncomputable abbrev discreteRange (q : ℂ) : Submodule ℂ (QuantumPlaneAnalytic q) :=
  LinearMap.range (toQuantumPlaneAnalytic q).toLinearMap

private theorem isUniformAddGroup_discreteRange (q : ℂ) :
    IsUniformAddGroup (discreteRange q) := by
  refine ⟨?_⟩
  have hInd : IsUniformInducing
      (Subtype.val : discreteRange q → QuantumPlaneAnalytic q) := ⟨rfl⟩
  rw [hInd.uniformContinuous_iff]
  exact uniformContinuous_sub.comp
    (uniformContinuous_subtype_val.prodMap uniformContinuous_subtype_val)

private theorem denseRange_discreteRange_subtypeL (q : ℂ) :
    DenseRange ((discreteRange q).subtypeL : discreteRange q →L[ℂ] QuantumPlaneAnalytic q) := by
  refine denseRange_iff_closure_range.mpr ?_
  have hEq : Set.range ((discreteRange q).subtypeL : discreteRange q → QuantumPlaneAnalytic q) =
      Set.range (toQuantumPlaneAnalytic q) := by
    ext z
    constructor
    · rintro ⟨⟨_, a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩; exact ⟨⟨toQuantumPlaneAnalytic q a, a, rfl⟩, rfl⟩
  rw [hEq]
  exact (denseRange_toQuantumPlaneAnalytic q).closure_eq

private theorem discreteBilin_wellDefined {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [AddCommGroup G] [Module ℂ G]
    [TopologicalSpace G] [T2Space G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x)
    {a₁ a₂ : DiscreteQuantumPlane q} (x : F)
    (hEq : toQuantumPlaneAnalytic q a₁ = toQuantumPlaneAnalytic q a₂) :
    B₀ a₁ x = B₀ a₂ x := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  refine eq_zero_of_forall_continuous_seminorm fun r hr ↦ ?_
  obtain ⟨p, qF, C, hp_sub, _, _, hle⟩ := hB r hr
  have hp0 : p (a₁ - a₂) = 0 := by
    rw [← extendSubmultSeminorm_apply p hp_sub, map_sub, hEq, sub_self, map_zero]
  exact le_antisymm ((hle (a₁ - a₂) x).trans (by simp [hp0])) (apply_nonneg r _)

private noncomputable def discreteSubmapLM {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [T2Space G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x) (x : F) :
    discreteRange q →ₗ[ℂ] G where
  toFun u := B₀ (Classical.choose u.2) x
  map_add' u v := by
    have hu := Classical.choose_spec u.2
    have hv := Classical.choose_spec v.2
    have huv := Classical.choose_spec (u + v).2
    have hEq : toQuantumPlaneAnalytic q (Classical.choose (u + v).2) =
        toQuantumPlaneAnalytic q (Classical.choose u.2 + Classical.choose v.2) := by
      rw [map_add]; exact huv.trans (congrArg₂ (· + ·) hu.symm hv.symm)
    rw [discreteBilin_wellDefined B₀ hB x hEq, map_add, LinearMap.add_apply]
  map_smul' c u := by
    simp only [RingHom.id_apply]
    have hu := Classical.choose_spec u.2
    have hcu := Classical.choose_spec (c • u).2
    have hEq : toQuantumPlaneAnalytic q (Classical.choose (c • u).2) =
        toQuantumPlaneAnalytic q (c • Classical.choose u.2) := by
      rw [map_smul]; exact hcu.trans (congrArg (c • ·) hu.symm)
    rw [discreteBilin_wellDefined B₀ hB x hEq, map_smul, LinearMap.smul_apply]

private noncomputable def discreteSubmap {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G]
    [T2Space G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x) (x : F) :
    discreteRange q →L[ℂ] G where
  toLinearMap := discreteSubmapLM B₀ hB x
  cont := by
    have _ : PolynormableSpace ℂ (discreteRange q) :=
      IsInducing.subtypeVal.polynormableSpace (f := (discreteRange q).subtype)
    refine WithSeminorms.continuous_of_isBounded
      (PolynormableSpace.withSeminorms ℂ (discreteRange q))
      (PolynormableSpace.withSeminorms ℂ G) (discreteSubmapLM B₀ hB x) fun ⟨r, hr⟩ ↦ ?_
    obtain ⟨p, qF, C, hp_sub, _, hC, hle⟩ := hB r hr
    let pSub : Seminorm ℂ (discreteRange q) :=
      (extendSubmultSeminorm p hp_sub).comp (discreteRange q).subtype
    have hpSub : Continuous pSub :=
      (continuous_extendSubmultSeminorm p hp_sub).comp continuous_subtype_val
    let idx : {p : Seminorm ℂ (discreteRange q) // Continuous p} := ⟨pSub, hpSub⟩
    let Cnn : ℝ≥0 := ⟨C * qF x, mul_nonneg hC (apply_nonneg qF x)⟩
    refine ⟨{idx}, Cnn, fun u ↦ ?_⟩
    rw [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul]
    have hu : toQuantumPlaneAnalytic q (Classical.choose u.2) = u.1 := Classical.choose_spec u.2
    have hpeq : extendSubmultSeminorm p hp_sub u.1 = p (Classical.choose u.2) := by
      simpa [extendSubmultSeminorm_apply] using
        congrArg (extendSubmultSeminorm p hp_sub) hu.symm
    change r (B₀ (Classical.choose u.2) x) ≤ (C * qF x) * extendSubmultSeminorm p hp_sub u.1
    rw [hpeq]
    calc r (B₀ (Classical.choose u.2) x)
        ≤ C * p (Classical.choose u.2) * qF x := hle (Classical.choose u.2) x
      _ = (C * qF x) * p (Classical.choose u.2) := by ring

private noncomputable def discreteExt {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [T2Space G] [CompleteSpace G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x) (x : F) :
    QuantumPlaneAnalytic q →L[ℂ] G :=
  let _ : ContinuousSMul ℂ G := (PolynormableSpace.withSeminorms ℂ G).continuousSMul
  have _ : IsUniformAddGroup (discreteRange q) := isUniformAddGroup_discreteRange q
  (discreteSubmap B₀ hB x).extend (discreteRange q).subtypeL

private theorem discreteExt_apply {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [T2Space G] [CompleteSpace G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x)
    (a : DiscreteQuantumPlane q) (x : F) :
    discreteExt B₀ hB x (toQuantumPlaneAnalytic q a) = B₀ a x := by
  let _ : ContinuousSMul ℂ G := (PolynormableSpace.withSeminorms ℂ G).continuousSMul
  have _ : IsUniformAddGroup (discreteRange q) := isUniformAddGroup_discreteRange q
  let u : discreteRange q := ⟨toQuantumPlaneAnalytic q a, ⟨a, rfl⟩⟩
  have h1 : discreteExt B₀ hB x ((discreteRange q).subtypeL u) = discreteSubmap B₀ hB x u :=
    ContinuousLinearMap.extend_eq (f := discreteSubmap B₀ hB x)
      (denseRange_discreteRange_subtypeL q) ⟨rfl⟩ u
  refine h1.trans ?_
  exact discreteBilin_wellDefined B₀ hB x (Classical.choose_spec u.2)

private noncomputable def discreteExtBilin {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [T2Space G] [CompleteSpace G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x) :
    QuantumPlaneAnalytic q →ₗ[ℂ] F →ₗ[ℂ] G where
  toFun a :=
    { toFun x := discreteExt B₀ hB x a
      map_add' x y := by
        have h1 : Continuous (discreteExt B₀ hB (x + y)) := (discreteExt B₀ hB (x + y)).continuous
        have h2 : Continuous fun z ↦ discreteExt B₀ hB x z + discreteExt B₀ hB y z :=
          (discreteExt B₀ hB x).continuous.add (discreteExt B₀ hB y).continuous
        exact congrFun ((denseRange_toQuantumPlaneAnalytic q).equalizer h1 h2
          (funext fun a₀ ↦ by
            change discreteExt B₀ hB (x + y) (toQuantumPlaneAnalytic q a₀) =
              discreteExt B₀ hB x (toQuantumPlaneAnalytic q a₀) +
              discreteExt B₀ hB y (toQuantumPlaneAnalytic q a₀)
            rw [discreteExt_apply, discreteExt_apply, discreteExt_apply, map_add])) a
      map_smul' c x := by
        let _ : ContinuousSMul ℂ G := (PolynormableSpace.withSeminorms ℂ G).continuousSMul
        simp only [RingHom.id_apply]
        have h1 : Continuous (discreteExt B₀ hB (c • x)) := (discreteExt B₀ hB (c • x)).continuous
        have h2 : Continuous fun z ↦ c • discreteExt B₀ hB x z :=
          continuous_const.smul (discreteExt B₀ hB x).continuous
        exact congrFun ((denseRange_toQuantumPlaneAnalytic q).equalizer h1 h2
          (funext fun a₀ ↦ by
            change discreteExt B₀ hB (c • x) (toQuantumPlaneAnalytic q a₀) =
              c • discreteExt B₀ hB x (toQuantumPlaneAnalytic q a₀)
            rw [discreteExt_apply, discreteExt_apply, map_smul])) a }
  map_add' a₁ a₂ := LinearMap.ext fun x ↦ (discreteExt B₀ hB x).map_add a₁ a₂
  map_smul' c a := LinearMap.ext fun x ↦ (discreteExt B₀ hB x).map_smul c a

private theorem discreteExtBilin_bound {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [T2Space G] [CompleteSpace G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x)
    (r : Seminorm ℂ G) (hr : Continuous r) :
    ∃ (p : Seminorm ℂ (QuantumPlaneAnalytic q)) (qF : Seminorm ℂ F) (C : ℝ),
      Continuous p ∧ Continuous qF ∧ ∀ a x, r (discreteExtBilin B₀ hB a x) ≤ C * p a * qF x := by
  obtain ⟨p, qF, C, hp_sub, hqF, _, hle⟩ := hB r hr
  let pEnv := extendSubmultSeminorm p hp_sub
  have hpEnv : Continuous pEnv := continuous_extendSubmultSeminorm p hp_sub
  refine ⟨pEnv, qF, C, hpEnv, hqF, fun a x ↦ ?_⟩
  have hclosed : IsClosed {z : QuantumPlaneAnalytic q |
      r (discreteExt B₀ hB x z) ≤ C * pEnv z * qF x} :=
    isClosed_le (hr.comp (discreteExt B₀ hB x).continuous)
      ((continuous_const.mul hpEnv).mul continuous_const)
  have hmem : a ∈ closure (Set.range (toQuantumPlaneAnalytic q)) :=
    (denseRange_toQuantumPlaneAnalytic q) a
  refine closure_minimal ?_ hclosed hmem
  rintro _ ⟨a₀, rfl⟩
  change r (discreteExt B₀ hB x (toQuantumPlaneAnalytic q a₀)) ≤
    C * extendSubmultSeminorm p hp_sub (toQuantumPlaneAnalytic q a₀) * qF x
  rw [discreteExt_apply, extendSubmultSeminorm_apply]
  exact hle a₀ x

/-- Lift a bilinear map `B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G` satisfying continuous
submultiplicative seminorm bounds to `FreeLeftModule ℂ (QuantumPlaneAnalytic q) F →L[ℂ] G`. -/
noncomputable def liftFromDiscrete {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [T2Space G] [CompleteSpace G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x) :
    FreeLeftModule ℂ (QuantumPlaneAnalytic q) F →L[ℂ] G :=
  (CompletedProjectiveTensor.liftOfBound (discreteExtBilin B₀ hB)
    (discreteExtBilin_bound B₀ hB)).comp
    (FreeLeftModule.equivTensor ℂ (QuantumPlaneAnalytic q) F).toContinuousLinearMap

theorem liftFromDiscrete_tmul {q : ℂ} {F G : Type*}
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℂ G] [UniformSpace G] [IsUniformAddGroup G]
    [T2Space G] [CompleteSpace G] [PolynormableSpace ℂ G]
    (B₀ : DiscreteQuantumPlane q →ₗ[ℂ] F →ₗ[ℂ] G)
    (hB : ∀ r : Seminorm ℂ G, Continuous r →
      ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qF : Seminorm ℂ F) (C : ℝ),
        p.IsSubmultiplicative ∧ Continuous qF ∧ 0 ≤ C ∧
        ∀ a x, r (B₀ a x) ≤ C * p a * qF x)
    (a : DiscreteQuantumPlane q) (x : F) :
    liftFromDiscrete B₀ hB
      (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) F (toQuantumPlaneAnalytic q a) x) =
      B₀ a x := by
  unfold liftFromDiscrete
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    FreeLeftModule.equivTensor_apply, FreeLeftModule.toTensor_tmul,
    CompletedProjectiveTensor.liftOfBound_tmul]
  exact discreteExt_apply B₀ hB a x

/-- Continuous linear maps out of `FreeLeftModule ℂ (QuantumPlaneAnalytic q) E` are determined
on pure tensors `toQuantumPlaneAnalytic q (b (i, j)) ⊗ e` for any basis `b`. -/
theorem freeLeftModule_ext_basis {q : ℂ} {E G : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [ContinuousSub E]
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G] [T2Space G]
    (b : Module.Basis (ℕ × ℕ) ℂ (DiscreteQuantumPlane q))
    {f g : FreeLeftModule ℂ (QuantumPlaneAnalytic q) E →L[ℂ] G}
    (h : ∀ (i j : ℕ) (e : E),
      f (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) E
        (toQuantumPlaneAnalytic q (b (i, j))) e) =
      g (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) E
        (toQuantumPlaneAnalytic q (b (i, j))) e)) :
    f = g := by
  refine FreeLeftModule.continuousLinearMap_ext fun a e ↦ ?_
  have hf_cont : Continuous fun a' : QuantumPlaneAnalytic q ↦
      f (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) E a' e) :=
    f.continuous.comp (FreeLeftModule.continuous_tmul.comp (continuous_id.prodMk continuous_const))
  have hg_cont : Continuous fun a' : QuantumPlaneAnalytic q ↦
      g (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) E a' e) :=
    g.continuous.comp (FreeLeftModule.continuous_tmul.comp (continuous_id.prodMk continuous_const))
  refine congrFun ((denseRange_toQuantumPlaneAnalytic q).equalizer hf_cont hg_cont
    (funext fun a₀ ↦ ?_)) a
  let lf : DiscreteQuantumPlane q →ₗ[ℂ] G :=
    { toFun u := f (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) E (toQuantumPlaneAnalytic q u) e)
      map_add' u v := by rw [map_add, map_add, LinearMap.add_apply, map_add]
      map_smul' c u := by simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply] }
  let lg : DiscreteQuantumPlane q →ₗ[ℂ] G :=
    { toFun u := g (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) E (toQuantumPlaneAnalytic q u) e)
      map_add' u v := by rw [map_add, map_add, LinearMap.add_apply, map_add]
      map_smul' c u := by simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply] }
  have hlin : lf = lg := b.ext fun ⟨i, j⟩ ↦ h i j e
  exact LinearMap.congr_fun hlin a₀

end DiscreteSeminormsAndLift

section DifferentialsAndBounds

theorem xHat_pow_mul_yHat_pow (q : ℂ) (k j : ℕ) :
    xHat q ^ k * yHat q ^ j = (q⁻¹) ^ (k * j) • (yHat q ^ j * xHat q ^ k) := by
  rw [xHat_def, yHat_def, ← map_pow, ← map_pow, ← map_mul, discrete_x_pow_mul_y_pow, map_smul,
    map_mul, map_pow, map_pow]

theorem yHat_pow_mul_xHat_pow {q : ℂ} (hq0 : q ≠ 0) (j k : ℕ) :
    yHat q ^ j * xHat q ^ k = q ^ (k * j) • (xHat q ^ k * yHat q ^ j) := by
  rw [xHat_def, yHat_def, ← map_pow, ← map_pow, ← map_mul, discrete_y_pow_mul_x_pow hq0,
    map_smul, map_mul, map_pow, map_pow]

theorem leftOpX_pow_apply {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] (k : ℕ) (ξ : X) :
    (leftOpX q X ^ k) ξ = xHat q ^ k • ξ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ']
      change leftOpX q X ((leftOpX q X ^ k) ξ) = _
      rw [ih, leftOpX_apply, ← mul_smul, ← pow_succ']

theorem leftOpY_pow_apply {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] (j : ℕ) (ξ : X) :
    (leftOpY q X ^ j) ξ = yHat q ^ j • ξ := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ']
      change leftOpY q X ((leftOpY q X ^ j) ξ) = _
      rw [ih, leftOpY_apply, ← mul_smul, ← pow_succ']

theorem leftOpX_pow_leftOpY {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] (k : ℕ) (ξ : X) :
    (leftOpX q X ^ k) (leftOpY q X ξ) = (q⁻¹) ^ k • leftOpY q X ((leftOpX q X ^ k) ξ) := by
  rw [leftOpX_pow_apply, leftOpY_apply, leftOpX_pow_apply, leftOpY_apply, ← mul_smul, ← mul_smul]
  have h := xHat_pow_mul_yHat_pow q k 1
  simp only [mul_one, pow_one] at h
  rw [h, smul_assoc]

theorem leftOpY_pow_leftOpX {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] (hq0 : q ≠ 0) (j : ℕ) (ξ : X) :
    (leftOpY q X ^ j) (leftOpX q X ξ) = q ^ j • leftOpX q X ((leftOpY q X ^ j) ξ) := by
  rw [leftOpY_pow_apply, leftOpX_apply, leftOpY_pow_apply, leftOpX_apply, ← mul_smul, ← mul_smul]
  have h := yHat_pow_mul_xHat_pow hq0 j 1
  simp only [one_mul, pow_one] at h
  rw [h, smul_assoc]

theorem nat_mul_pow_le_two_mul_pow (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    (n : ℝ) * M ^ n ≤ (2 * M) ^ n := by
  have h1 : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hM n)

variable {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X]
  [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
  [ContinuousSMul (QuantumPlaneAnalytic q) X]

omit [IsUniformAddGroup X] [T2Space X] [CompleteSpace X] in
/-- Uniform geometric seminorm bound on pure tensors with monomial coefficients and monomial
module actions. -/
theorem monomial_tmul_bound {Y : Type*} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y]
    [IsUniformAddGroup Y] [PolynormableSpace ℂ Y]
    (g : X →L[ℂ] Y) (r : Seminorm ℂ (FreeLeftModule ℂ (QuantumPlaneAnalytic q) Y))
    (hr : Continuous r) :
    ∃ (C M : ℝ) (qX : Seminorm ℂ X),
      0 ≤ C ∧ 1 ≤ M ∧ Continuous qX ∧
      (∀ (j₁ k₁ j₂ k₂ : ℕ) (ξ : X),
        r (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) Y
          (yHat q ^ j₁ * xHat q ^ k₁) (g ((yHat q ^ j₂ * xHat q ^ k₂) • ξ))) ≤
        C * M ^ (j₁ + k₁ + j₂ + k₂) * qX ξ) ∧
      (∀ (k₁ j₁ k₂ j₂ : ℕ) (ξ : X),
        r (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) Y
          (xHat q ^ k₁ * yHat q ^ j₁) (g ((xHat q ^ k₂ * yHat q ^ j₂) • ξ))) ≤
        C * M ^ (k₁ + j₁ + k₂ + j₂) * qX ξ) := by
  obtain ⟨pA₁, qY, C₁, hpA₁, hqY, hC₁, htmul⟩ :=
    LocallyConvex.bilinear_seminorm_bound_of_continuous
      (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) Y) FreeLeftModule.continuous_tmul hr
  let smulLM : QuantumPlaneAnalytic q →ₗ[ℂ] X →ₗ[ℂ] X :=
    { toFun a :=
        { toFun ξ := a • ξ
          map_add' := smul_add a
          map_smul' c ξ := by simp only [RingHom.id_apply]; exact smul_comm a c ξ }
      map_add' a₁ a₂ := LinearMap.ext fun ξ ↦ add_smul a₁ a₂ ξ
      map_smul' c a := LinearMap.ext fun ξ ↦ smul_assoc c a ξ }
  let qYg : Seminorm ℂ X := qY.comp g.toLinearMap
  have hqYg : Continuous qYg := hqY.comp g.continuous
  obtain ⟨pA₂, qX, C₂, hpA₂, hqX, hC₂, hsmul⟩ :=
    LocallyConvex.bilinear_seminorm_bound_of_continuous smulLM continuous_smul hqYg
  obtain ⟨p₁, C₃, hp₁, hC₃, hpA₁_le⟩ := envelope_seminorm_bound pA₁ hpA₁
  obtain ⟨p₂, C₄, hp₂, hC₄, hpA₂_le⟩ := envelope_seminorm_bound pA₂ hpA₂
  obtain ⟨K₁, M₁, hK₁, hM₁, hmy₁, hmx₁⟩ := submult_monomial_bound hp₁
  obtain ⟨K₂, M₂, hK₂, hM₂, hmy₂, hmx₂⟩ := submult_monomial_bound hp₂
  let M := max M₁ M₂
  have hM1 : 1 ≤ M := hM₁.trans (le_max_left _ _)
  have hM0 : 0 ≤ M := by linarith
  have hM₁_le : M₁ ≤ M := le_max_left _ _
  have hM₂_le : M₂ ≤ M := le_max_right _ _
  let C := C₁ * C₃ * K₁ * (C₂ * C₄ * K₂)
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, M, qX, hC0, hM1, hqX, fun j₁ k₁ j₂ k₂ ξ ↦ ?_, fun k₁ j₁ k₂ j₂ ξ ↦ ?_⟩
  · have ha₁ : yHat q ^ j₁ * xHat q ^ k₁ =
        toQuantumPlaneAnalytic q
          (DiscreteQuantumPlane.y q ^ j₁ * DiscreteQuantumPlane.x q ^ k₁) := by
      simp [xHat_def, yHat_def, map_mul, map_pow]
    have ha₂ : yHat q ^ j₂ * xHat q ^ k₂ =
        toQuantumPlaneAnalytic q
          (DiscreteQuantumPlane.y q ^ j₂ * DiscreteQuantumPlane.x q ^ k₂) := by
      simp [xHat_def, yHat_def, map_mul, map_pow]
    have h1 : pA₁ (yHat q ^ j₁ * xHat q ^ k₁) ≤ C₃ * K₁ * M ^ (j₁ + k₁) := by
      rw [ha₁]
      calc pA₁ (toQuantumPlaneAnalytic q _) ≤ C₃ * p₁ _ := hpA₁_le _
        _ ≤ C₃ * (K₁ * M₁ ^ (j₁ + k₁)) := mul_le_mul_of_nonneg_left (hmy₁ j₁ k₁) hC₃
        _ ≤ C₃ * (K₁ * M ^ (j₁ + k₁)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM₁_le _) hK₁) hC₃
        _ = C₃ * K₁ * M ^ (j₁ + k₁) := by ring
    have h2 : pA₂ (yHat q ^ j₂ * xHat q ^ k₂) ≤ C₄ * K₂ * M ^ (j₂ + k₂) := by
      rw [ha₂]
      calc pA₂ (toQuantumPlaneAnalytic q _) ≤ C₄ * p₂ _ := hpA₂_le _
        _ ≤ C₄ * (K₂ * M₂ ^ (j₂ + k₂)) := mul_le_mul_of_nonneg_left (hmy₂ j₂ k₂) hC₄
        _ ≤ C₄ * (K₂ * M ^ (j₂ + k₂)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM₂_le _) hK₂) hC₄
        _ = C₄ * K₂ * M ^ (j₂ + k₂) := by ring
    calc r (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) Y
            (yHat q ^ j₁ * xHat q ^ k₁) (g ((yHat q ^ j₂ * xHat q ^ k₂) • ξ)))
        ≤ C₁ * pA₁ (yHat q ^ j₁ * xHat q ^ k₁) *
            qY (g ((yHat q ^ j₂ * xHat q ^ k₂) • ξ)) := htmul _ _
      _ ≤ C₁ * (C₃ * K₁ * M ^ (j₁ + k₁)) *
            (C₂ * (C₄ * K₂ * M ^ (j₂ + k₂)) * qX ξ) := by
          have hqY_le : qY (g ((yHat q ^ j₂ * xHat q ^ k₂) • ξ)) ≤
              C₂ * (C₄ * K₂ * M ^ (j₂ + k₂)) * qX ξ :=
            (hsmul (yHat q ^ j₂ * xHat q ^ k₂) ξ).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 hC₂) (apply_nonneg qX ξ))
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₁) hqY_le (apply_nonneg qY _)
            (mul_nonneg hC₁ (mul_nonneg (mul_nonneg hC₃ hK₁) (pow_nonneg hM0 _)))
      _ = C * M ^ (j₁ + k₁ + j₂ + k₂) * qX ξ := by
          have hexp : M ^ (j₁ + k₁ + j₂ + k₂) = M ^ (j₁ + k₁) * M ^ (j₂ + k₂) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]; ring
  · have ha₁ : xHat q ^ k₁ * yHat q ^ j₁ =
        toQuantumPlaneAnalytic q
          (DiscreteQuantumPlane.x q ^ k₁ * DiscreteQuantumPlane.y q ^ j₁) := by
      simp [xHat_def, yHat_def, map_mul, map_pow]
    have ha₂ : xHat q ^ k₂ * yHat q ^ j₂ =
        toQuantumPlaneAnalytic q
          (DiscreteQuantumPlane.x q ^ k₂ * DiscreteQuantumPlane.y q ^ j₂) := by
      simp [xHat_def, yHat_def, map_mul, map_pow]
    have h1 : pA₁ (xHat q ^ k₁ * yHat q ^ j₁) ≤ C₃ * K₁ * M ^ (k₁ + j₁) := by
      rw [ha₁]
      calc pA₁ (toQuantumPlaneAnalytic q _) ≤ C₃ * p₁ _ := hpA₁_le _
        _ ≤ C₃ * (K₁ * M₁ ^ (k₁ + j₁)) := mul_le_mul_of_nonneg_left (hmx₁ k₁ j₁) hC₃
        _ ≤ C₃ * (K₁ * M ^ (k₁ + j₁)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM₁_le _) hK₁) hC₃
        _ = C₃ * K₁ * M ^ (k₁ + j₁) := by ring
    have h2 : pA₂ (xHat q ^ k₂ * yHat q ^ j₂) ≤ C₄ * K₂ * M ^ (k₂ + j₂) := by
      rw [ha₂]
      calc pA₂ (toQuantumPlaneAnalytic q _) ≤ C₄ * p₂ _ := hpA₂_le _
        _ ≤ C₄ * (K₂ * M₂ ^ (k₂ + j₂)) := mul_le_mul_of_nonneg_left (hmx₂ k₂ j₂) hC₄
        _ ≤ C₄ * (K₂ * M ^ (k₂ + j₂)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hM₂_le _) hK₂) hC₄
        _ = C₄ * K₂ * M ^ (k₂ + j₂) := by ring
    calc r (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) Y
            (xHat q ^ k₁ * yHat q ^ j₁) (g ((xHat q ^ k₂ * yHat q ^ j₂) • ξ)))
        ≤ C₁ * pA₁ (xHat q ^ k₁ * yHat q ^ j₁) *
            qY (g ((xHat q ^ k₂ * yHat q ^ j₂) • ξ)) := htmul _ _
      _ ≤ C₁ * (C₃ * K₁ * M ^ (k₁ + j₁)) *
            (C₂ * (C₄ * K₂ * M ^ (k₂ + j₂)) * qX ξ) := by
          have hqY_le : qY (g ((xHat q ^ k₂ * yHat q ^ j₂) • ξ)) ≤
              C₂ * (C₄ * K₂ * M ^ (k₂ + j₂)) * qX ξ :=
            (hsmul (xHat q ^ k₂ * yHat q ^ j₂) ξ).trans
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left h2 hC₂) (apply_nonneg qX ξ))
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₁) hqY_le (apply_nonneg qY _)
            (mul_nonneg hC₁ (mul_nonneg (mul_nonneg hC₃ hK₁) (pow_nonneg hM0 _)))
      _ = C * M ^ (k₁ + j₁ + k₂ + j₂) * qX ξ := by
          have hexp : M ^ (k₁ + j₁ + k₂ + j₂) = M ^ (k₁ + j₁) * M ^ (k₂ + j₂) := by
            rw [← pow_add]; congr 1; omega
          rw [hexp]; ring

end DifferentialsAndBounds

section ResolutionMaps

/-- Augmentation `ε : O_q(ℂ²) ⊗̂ X →L[ℂ] X`, `a ⊗ ξ ↦ a • ξ`. -/
noncomputable def resEps (q : ℂ) (X : Type u) [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    FreeLeftModule ℂ (QuantumPlaneAnalytic q) X →L[ℂ] X :=
  FreeLeftModule.lift (ContinuousLinearMap.id ℂ X)

/-- Degree-0 differential `d 0 : O_q(ℂ²) ⊗̂ (X × X) →L[ℂ] O_q(ℂ²) ⊗̂ X`. -/
noncomputable def resD0 (q : ℂ) (X : Type u) [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace ℂ X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) X :=
  let u := FreeLeftModule.unitCLM ℂ (QuantumPlaneAnalytic q) X
  let g0 : X × X →L[ℂ] FreeLeftModule ℂ (QuantumPlaneAnalytic q) X :=
    (u.comp (leftOpX q X) - (FreeLeftModule.leftMul (xHat q)).comp u).comp (.fst ℂ X X) +
    (u.comp (leftOpY q X) - (FreeLeftModule.leftMul (yHat q)).comp u).comp (.snd ℂ X X)
  FreeLeftModule.lift g0

/-- Degree-1 differential `d 1 : O_q(ℂ²) ⊗̂ X →L[ℂ] O_q(ℂ²) ⊗̂ (X × X)`. -/
noncomputable def resD1 (q : ℂ) (X : Type u) [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace ℂ X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    FreeLeftModule ℂ (QuantumPlaneAnalytic q) X →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
  let u := FreeLeftModule.unitCLM ℂ (QuantumPlaneAnalytic q) (X × X)
  let inl := ContinuousLinearMap.inl ℂ X X
  let inr := ContinuousLinearMap.inr ℂ X X
  let g1 : X →L[ℂ] FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
    ((FreeLeftModule.leftMul (yHat q)).comp (u.comp inl) -
      q • (u.comp (inl.comp (leftOpY q X)))) +
    (u.comp (inr.comp (leftOpX q X)) -
      q • ((FreeLeftModule.leftMul (xHat q)).comp (u.comp inr)))
  FreeLeftModule.lift g1

/-- Resolution differentials in all degrees. -/
noncomputable def resD (q : ℂ) (X : Type u) [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [PolynormableSpace ℂ X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    ∀ n : ℕ, FreeLeftModule ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X (n + 1)) →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X n)
  | 0 => resD0 q X
  | 1 => resD1 q X
  | _ + 2 => 0

/-- Augmentation section `s0 : X →L[ℂ] O_q(ℂ²) ⊗̂ X`, `ξ ↦ 1 ⊗ ξ`. -/
noncomputable def resS0 (q : ℂ) (X : Type u) [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] :
    X →L[ℂ] FreeLeftModule ℂ (QuantumPlaneAnalytic q) X :=
  FreeLeftModule.unitCLM ℂ (QuantumPlaneAnalytic q) X

section
variable {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]

theorem resS0_apply (ξ : X) :
    resS0 q X ξ = FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X 1 ξ :=
  FreeLeftModule.unitCLM_apply ξ

end

section
variable {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X]
  [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
  [ContinuousSMul (QuantumPlaneAnalytic q) X]

theorem resD0_tmul (a : QuantumPlaneAnalytic q) (ξ η : X) :
    resD0 q X (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) a (ξ, η)) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X a (leftOpX q X ξ) -
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (a * xHat q) ξ +
      (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X a (leftOpY q X η) -
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (a * yHat q) η) := by
  unfold resD0
  rw [FreeLeftModule.lift_tmul]
  simp only [add_apply, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', FreeLeftModule.unitCLM_apply, FreeLeftModule.leftMul_tmul,
    mul_one, smul_add, smul_sub, FreeLeftModule.smul_tmul]

theorem resD1_tmul (a : QuantumPlaneAnalytic q) (ξ : X) :
    resD1 q X (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X a ξ) =
      (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) (a * yHat q) (ξ, 0) -
        q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) a (leftOpY q X ξ, 0)) +
      (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) a (0, leftOpX q X ξ) -
        q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) (a * xHat q) (0, ξ)) := by
  unfold resD1
  rw [FreeLeftModule.lift_tmul]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, FreeLeftModule.unitCLM_apply,
    FreeLeftModule.leftMul_tmul, mul_one, smul_add, smul_sub, smul_comm a q,
    FreeLeftModule.smul_tmul]

theorem resD_zero : resD q X 0 = resD0 q X := by rfl
theorem resD_one : resD q X 1 = resD1 q X := by rfl
theorem resD_succ_succ (n : ℕ) : resD q X (n + 2) = 0 := by rfl

theorem resD_smul (n : ℕ) (a : QuantumPlaneAnalytic q)
    (u : FreeLeftModule ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X (n + 1))) :
    resD q X n (a • u) = a • resD q X n u := by
  match n with
  | 0 =>
      change resD0 q X (a • u) = a • resD0 q X u
      unfold resD0
      exact FreeLeftModule.lift_smul _ a u
  | 1 =>
      change resD1 q X (a • u) = a • resD1 q X u
      unfold resD1
      exact FreeLeftModule.lift_smul _ a u
  | _ + 2 => simp [resD_succ_succ]

theorem resD0_comp_resD1 (hq0 : q ≠ 0) :
    (resD0 q X).comp (resD1 q X) = 0 := by
  let _ : ContinuousSMul ℂ X := (PolynormableSpace.withSeminorms ℂ X).continuousSMul
  refine FreeLeftModule.continuousLinearMap_ext fun a ξ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, zero_apply, resD1_tmul, map_add,
    map_sub, map_smul, resD0_tmul, map_zero, sub_zero, add_zero]
  have hxy : q • (a * xHat q * yHat q) = a * yHat q * xHat q := by
    rw [mul_assoc, xHat_mul_yHat, mul_smul_comm, smul_smul, mul_inv_cancel₀ hq0, one_smul,
      mul_assoc]
  have hTS : q • leftOpX q X (leftOpY q X ξ) = leftOpY q X (leftOpX q X ξ) := by
    have h := DFunLike.congr_fun (leftOpX_comp_leftOpY q X) ξ
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at h
    rw [h, smul_smul, mul_inv_cancel₀ hq0, one_smul]
  have h1 : q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (a * xHat q * yHat q) ξ =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (a * yHat q * xHat q) ξ := by
    rw [← LinearMap.smul_apply, ← (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X).map_smul,
      hxy]
  have h2 : q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X a (leftOpX q X (leftOpY q X ξ)) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X a (leftOpY q X (leftOpX q X ξ)) := by
    rw [← (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X a).map_smul, hTS]
  simp only [smul_sub, smul_add, smul_zero, h1, h2]
  abel

end

section
variable {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X]
  [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
  [ContinuousSMul (QuantumPlaneAnalytic q) X]

theorem resEps_tmul (a : QuantumPlaneAnalytic q) (ξ : X) :
    resEps q X (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X a ξ) = a • ξ :=
  FreeLeftModule.lift_tmul (ContinuousLinearMap.id ℂ X) a ξ

theorem resEps_smul (a : QuantumPlaneAnalytic q)
    (u : FreeLeftModule ℂ (QuantumPlaneAnalytic q) X) :
    resEps q X (a • u) = a • resEps q X u :=
  FreeLeftModule.lift_smul (ContinuousLinearMap.id ℂ X) a u

theorem resEps_comp_resD0 :
    (resEps q X).comp (resD0 q X) = 0 := by
  refine FreeLeftModule.continuousLinearMap_ext fun a ⟨ξ, η⟩ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, zero_apply, resD0_tmul, map_add,
    map_sub, resEps_tmul, leftOpX_apply, leftOpY_apply, mul_smul]
  abel

theorem resEps_comp_resS0 :
    (resEps q X).comp (resS0 q X) = ContinuousLinearMap.id ℂ X := by
  ext e
  exact FreeLeftModule.lift_unitCLM (ContinuousLinearMap.id ℂ X) e

end

end ResolutionMaps

end Papers.arxiv_2412_04824
