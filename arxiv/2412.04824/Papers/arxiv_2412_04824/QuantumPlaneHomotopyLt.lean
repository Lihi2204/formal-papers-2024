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

public import Papers.arxiv_2412_04824.QuantumPlaneDiscreteLift
import Mathlib.Analysis.Complex.Basic

/-!
# Contracting Homotopy for `‖q‖ < 1` (`arXiv:2412.04824`)

Constructs the continuous `ℂ`-linear contracting homotopy maps `resS0Case2` and `resS1Case2`
for the three-term admissible free left `QuantumPlaneAnalytic q`-module resolution
$\mathcal{R}(\mathcal{O}_q(\mathbb{C}^2) \widehat{\otimes} X)$ in the regime $0 < \|q\| < 1$,
using the ordered basis $x^k y^j$ of `DiscreteQuantumPlane q`, and proves the three homotopy
identities `homotopy0_case2`, `homotopy1_case2`, and `homotopy2_case2`.
-/

public section

open Filter Topology LocallyConvex
open scoped NNReal

namespace Papers.arxiv_2412_04824

universe u

section HomotopyCase2

private noncomputable def s0BilinCase2 (q : ℂ) (hq0 : q ≠ 0) (X : Type u) [AddCommGroup X]
    [Module ℂ X] [UniformSpace X] [Module (QuantumPlaneAnalytic q) X]
    [IsScalarTower ℂ (QuantumPlaneAnalytic q) X] [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    DiscreteQuantumPlane q →ₗ[ℂ] X →ₗ[ℂ] FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
  (xBasis q hq0).constr ℂ fun kj ↦
    { toFun ξ :=
        -(∑ s ∈ Finset.range kj.1,
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ s) ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ), 0)) -
        (∑ r ∈ Finset.range kj.2,
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ kj.1 * yHat q ^ r) (0, (leftOpY q X ^ (kj.2 - 1 - r)) ξ))
      map_add' ξ₁ ξ₂ := by
        have hsum1 :
            ∑ s ∈ Finset.range kj.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ s)
                ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) (ξ₁ + ξ₂)), 0) =
            (∑ s ∈ Finset.range kj.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ s) ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ₁), 0)) +
            (∑ s ∈ Finset.range kj.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ s) ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ₂), 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_add, map_add, show ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ₁) +
              (leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ₂), (0 : X)) =
              ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ₁), 0) +
              ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ₂), 0) by ext <;> simp,
            map_add]
        have hsum2 :
            ∑ r ∈ Finset.range kj.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ kj.1 * yHat q ^ r) (0, (leftOpY q X ^ (kj.2 - 1 - r)) (ξ₁ + ξ₂)) =
            (∑ r ∈ Finset.range kj.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ kj.1 * yHat q ^ r) (0, (leftOpY q X ^ (kj.2 - 1 - r)) ξ₁)) +
            (∑ r ∈ Finset.range kj.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ kj.1 * yHat q ^ r) (0, (leftOpY q X ^ (kj.2 - 1 - r)) ξ₂)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_add, show ((0 : X), (leftOpY q X ^ (kj.2 - 1 - r)) ξ₁ +
              (leftOpY q X ^ (kj.2 - 1 - r)) ξ₂) =
              (0, (leftOpY q X ^ (kj.2 - 1 - r)) ξ₁) +
              (0, (leftOpY q X ^ (kj.2 - 1 - r)) ξ₂) by ext <;> simp, map_add]
        rw [hsum1, hsum2]
        abel
      map_smul' c ξ := by
        simp only [RingHom.id_apply]
        have hsum1 :
            ∑ s ∈ Finset.range kj.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ s)
                ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) (c • ξ)), 0) =
            c • ∑ s ∈ Finset.range kj.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ s) ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ), 0) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_smul, map_smul, show (c • (leftOpX q X ^ (kj.1 - 1 - s))
              ((leftOpY q X ^ kj.2) ξ), (0 : X)) =
              c • ((leftOpX q X ^ (kj.1 - 1 - s)) ((leftOpY q X ^ kj.2) ξ), 0) by ext <;> simp,
            map_smul]
        have hsum2 :
            ∑ r ∈ Finset.range kj.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ kj.1 * yHat q ^ r) (0, (leftOpY q X ^ (kj.2 - 1 - r)) (c • ξ)) =
            c • ∑ r ∈ Finset.range kj.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ kj.1 * yHat q ^ r) (0, (leftOpY q X ^ (kj.2 - 1 - r)) ξ) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, show ((0 : X), c • (leftOpY q X ^ (kj.2 - 1 - r)) ξ) =
              c • (0, (leftOpY q X ^ (kj.2 - 1 - r)) ξ) by ext <;> simp, map_smul]
        rw [hsum1, hsum2, smul_sub, smul_neg] }

private noncomputable def s1BilinCase2 (q : ℂ) (hq0 : q ≠ 0) (X : Type u) [AddCommGroup X]
    [Module ℂ X] [UniformSpace X] [Module (QuantumPlaneAnalytic q) X]
    [IsScalarTower ℂ (QuantumPlaneAnalytic q) X] [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    DiscreteQuantumPlane q →ₗ[ℂ] (X × X) →ₗ[ℂ] FreeLeftModule ℂ (QuantumPlaneAnalytic q) X :=
  (xBasis q hq0).constr ℂ fun kj ↦
    { toFun p :=
        ∑ r ∈ Finset.range kj.2,
          q ^ (kj.2 - 1 - r) •
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
              (xHat q ^ kj.1 * yHat q ^ r) ((leftOpY q X ^ (kj.2 - 1 - r)) p.1)
      map_add' p₁ p₂ := by
        simp only [Prod.fst_add, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' c p := by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        change q ^ (kj.2 - 1 - r) • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
            (xHat q ^ kj.1 * yHat q ^ r) ((leftOpY q X ^ (kj.2 - 1 - r)) (c • p.1)) = _
        rw [map_smul, map_smul, smul_comm] }

variable {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X]
  [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
  [ContinuousSMul (QuantumPlaneAnalytic q) X]

omit [IsUniformAddGroup X] [PolynormableSpace ℂ X] in
private theorem s0BilinCase2_apply (hq0 : q ≠ 0) (k j : ℕ) (ξ : X) :
    s0BilinCase2 q hq0 X (xBasis q hq0 (k, j)) ξ =
      -(∑ s ∈ Finset.range k,
          FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) ξ), 0)) -
      (∑ r ∈ Finset.range j,
          FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) ξ)) := by
  simp [s0BilinCase2]

private theorem s0BilinCase2_bound (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (r : Seminorm ℂ (FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X))) (hr : Continuous r) :
    ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qX : Seminorm ℂ X) (C : ℝ),
      p.IsSubmultiplicative ∧ Continuous qX ∧ 0 ≤ C ∧
      ∀ a ξ, r (s0BilinCase2 q hq0 X a ξ) ≤ C * p a * qX ξ := by
  obtain ⟨C₁, M₁, qX₁, hC₁, hM₁, hqX₁, _, hb₁⟩ :=
    monomial_tmul_bound (q := q) (ContinuousLinearMap.inl ℂ X X) r hr
  obtain ⟨C₂, M₂, qX₂, hC₂, hM₂, hqX₂, _, hb₂⟩ :=
    monomial_tmul_bound (q := q) (ContinuousLinearMap.inr ℂ X X) r hr
  let C := max C₁ C₂
  let M := max M₁ M₂
  let qX := qX₁ + qX₂
  have hC0 : 0 ≤ C := hC₁.trans (le_max_left _ _)
  have hM1 : 1 ≤ M := hM₁.trans (le_max_left _ _)
  have hM0 : 0 ≤ M := by linarith
  have h2M0 : 0 ≤ 2 * M := by linarith
  have hsub : (weightedL1Seminorm (xBasis q hq0) (2 * M) h2M0).IsSubmultiplicative := by
    refine weightedL1Seminorm_isSubmultiplicative (xBasis q hq0) (2 * M) h2M0 fun ⟨k, j⟩ ⟨a, b⟩ ↦ ?_
    refine ⟨q ^ (j * a), ?_, xBasis_mul hq0 k j a b⟩
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  refine ⟨weightedL1Seminorm (xBasis q hq0) (2 * M) h2M0, qX, C, hsub, hqX₁.add hqX₂, hC0, ?_⟩
  refine bilin_bound_of_basis_bound (xBasis q hq0) (2 * M) h2M0 (s0BilinCase2 q hq0 X) r qX C
    fun k j ξ ↦ ?_
  rw [s0BilinCase2_apply]
  let S₁ : FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
    ∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
      (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) ξ), 0)
  let S₂ : FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
    ∑ t ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
      (xHat q ^ k * yHat q ^ t) (0, (leftOpY q X ^ (j - 1 - t)) ξ)
  have htri : r (-S₁ - S₂) ≤ r S₁ + r S₂ := by
    calc r (-S₁ - S₂) ≤ r (-S₁) + r S₂ := map_sub_le_add r (-S₁) S₂
      _ = r S₁ + r S₂ := by rw [map_neg_eq_map]
  have hsum1 : r S₁ ≤ (k : ℝ) * (C * M ^ (k + j) * qX ξ) := by
    refine (seminorm_sum_le r _ _).trans ?_
    calc ∑ s ∈ Finset.range k,
            r (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) ξ), 0))
        ≤ ∑ _s ∈ Finset.range k, (C * M ^ (k + j) * qX ξ) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsk : s < k := Finset.mem_range.mp hs
          have hterm := hb₁ s 0 (k - 1 - s) j ξ
          simp only [pow_zero, mul_one, ContinuousLinearMap.inl_apply, mul_smul,
            ← leftOpY_pow_apply, ← leftOpX_pow_apply] at hterm
          refine hterm.trans ?_
          have hexp : s + 0 + (k - 1 - s) + j ≤ k + j := by omega
          have hpow : M₁ ^ (s + 0 + (k - 1 - s) + j) ≤ M ^ (k + j) :=
            (pow_le_pow_left₀ (by linarith) (le_max_left M₁ M₂) _).trans
              (pow_le_pow_right₀ hM1 hexp)
          have hqle : qX₁ ξ ≤ qX ξ := le_add_of_nonneg_right (apply_nonneg qX₂ ξ)
          exact mul_le_mul (mul_le_mul (le_max_left C₁ C₂) hpow (pow_nonneg (by linarith) _) hC0)
            hqle (apply_nonneg qX₁ ξ) (mul_nonneg hC0 (pow_nonneg hM0 _))
      _ = (k : ℝ) * (C * M ^ (k + j) * qX ξ) := by simp
  have hsum2 : r S₂ ≤ (j : ℝ) * (C * M ^ (k + j) * qX ξ) := by
    refine (seminorm_sum_le r _ _).trans ?_
    calc ∑ t ∈ Finset.range j,
            r (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ t) (0, (leftOpY q X ^ (j - 1 - t)) ξ))
        ≤ ∑ _t ∈ Finset.range j, (C * M ^ (k + j) * qX ξ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htj : t < j := Finset.mem_range.mp ht
          have hterm := hb₂ k t 0 (j - 1 - t) ξ
          simp only [pow_zero, one_mul, ContinuousLinearMap.inr_apply,
            ← leftOpY_pow_apply] at hterm
          refine hterm.trans ?_
          have hexp : k + t + 0 + (j - 1 - t) ≤ k + j := by omega
          have hpow : M₂ ^ (k + t + 0 + (j - 1 - t)) ≤ M ^ (k + j) :=
            (pow_le_pow_left₀ (by linarith) (le_max_right M₁ M₂) _).trans
              (pow_le_pow_right₀ hM1 hexp)
          have hqle : qX₂ ξ ≤ qX ξ := le_add_of_nonneg_left (apply_nonneg qX₁ ξ)
          exact mul_le_mul (mul_le_mul (le_max_right C₁ C₂) hpow (pow_nonneg (by linarith) _) hC0)
            hqle (apply_nonneg qX₂ ξ) (mul_nonneg hC0 (pow_nonneg hM0 _))
      _ = (j : ℝ) * (C * M ^ (k + j) * qX ξ) := by simp
  calc r (-S₁ - S₂)
      ≤ (k : ℝ) * (C * M ^ (k + j) * qX ξ) + (j : ℝ) * (C * M ^ (k + j) * qX ξ) :=
        htri.trans (add_le_add hsum1 hsum2)
    _ = C * (((k + j : ℕ) : ℝ) * M ^ (k + j)) * qX ξ := by push_cast; ring
    _ ≤ C * (2 * M) ^ (k + j) * qX ξ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (nat_mul_pow_le_two_mul_pow (k + j) hM0) hC0)
          (apply_nonneg qX ξ)

omit [IsUniformAddGroup X] [PolynormableSpace ℂ X] in
private theorem s1BilinCase2_apply (hq0 : q ≠ 0) (k j : ℕ) (ξ η : X) :
    s1BilinCase2 q hq0 X (xBasis q hq0 (k, j)) (ξ, η) =
      ∑ r ∈ Finset.range j,
        q ^ (j - 1 - r) •
          FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
            (xHat q ^ k * yHat q ^ r) ((leftOpY q X ^ (j - 1 - r)) ξ) := by
  simp [s1BilinCase2]

private theorem s1BilinCase2_bound (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (r : Seminorm ℂ (FreeLeftModule ℂ (QuantumPlaneAnalytic q) X)) (hr : Continuous r) :
    ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qP : Seminorm ℂ (X × X)) (C : ℝ),
      p.IsSubmultiplicative ∧ Continuous qP ∧ 0 ≤ C ∧
      ∀ u xy, r (s1BilinCase2 q hq0 X u xy) ≤ C * p u * qP xy := by
  obtain ⟨C, M, qX, hC, hM1, hqX, _, hb⟩ :=
    monomial_tmul_bound (q := q) (ContinuousLinearMap.id ℂ X) r hr
  have hM0 : 0 ≤ M := by linarith
  have h2M0 : 0 ≤ 2 * M := by linarith
  have hsub : (weightedL1Seminorm (xBasis q hq0) (2 * M) h2M0).IsSubmultiplicative := by
    refine weightedL1Seminorm_isSubmultiplicative (xBasis q hq0) (2 * M) h2M0 fun ⟨k, j⟩ ⟨a, b⟩ ↦ ?_
    refine ⟨q ^ (j * a), ?_, xBasis_mul hq0 k j a b⟩
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  let qP : Seminorm ℂ (X × X) := qX.comp (LinearMap.fst ℂ X X)
  have hqP : Continuous qP := hqX.comp continuous_fst
  refine ⟨weightedL1Seminorm (xBasis q hq0) (2 * M) h2M0, qP, C, hsub, hqP, hC, ?_⟩
  refine bilin_bound_of_basis_bound (xBasis q hq0) (2 * M) h2M0 (s1BilinCase2 q hq0 X) r qP C
    fun k j ⟨ξ, η⟩ ↦ ?_
  rw [s1BilinCase2_apply]
  refine (seminorm_sum_le r _ _).trans ?_
  calc ∑ t ∈ Finset.range j,
          r (q ^ (j - 1 - t) • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
            (xHat q ^ k * yHat q ^ t) ((leftOpY q X ^ (j - 1 - t)) ξ))
      ≤ ∑ _t ∈ Finset.range j, (C * M ^ (k + j) * qX ξ) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have htj : t < j := Finset.mem_range.mp ht
        rw [map_smul_eq_mul, norm_pow]
        have hqle : ‖q‖ ^ (j - 1 - t) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
        have hterm := hb k t 0 (j - 1 - t) ξ
        simp only [pow_zero, one_mul, ContinuousLinearMap.id_apply, ← leftOpY_pow_apply] at hterm
        have hexp : k + t + 0 + (j - 1 - t) ≤ k + j := by omega
        have hpow : M ^ (k + t + 0 + (j - 1 - t)) ≤ M ^ (k + j) := pow_le_pow_right₀ hM1 hexp
        calc ‖q‖ ^ (j - 1 - t) * r _ ≤ 1 * (C * M ^ (k + t + 0 + (j - 1 - t)) * qX ξ) :=
              mul_le_mul hqle hterm (apply_nonneg r _) zero_le_one
          _ ≤ C * M ^ (k + j) * qX ξ := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
                (apply_nonneg qX ξ)
    _ = C * ((j : ℝ) * M ^ (k + j)) * qX ξ := by simp; ring
    _ ≤ C * (((k + j : ℕ) : ℝ) * M ^ (k + j)) * qX ξ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (apply_nonneg qX ξ)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left j k) (pow_nonneg hM0 _)
    _ ≤ C * (2 * M) ^ (k + j) * qP (ξ, η) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (nat_mul_pow_le_two_mul_pow (k + j) hM0) hC)
          (apply_nonneg qX ξ)

/-- Degree-0 contracting homotopy map in the regime `‖q‖ < 1`. -/
noncomputable def resS0Case2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    FreeLeftModule ℂ (QuantumPlaneAnalytic q) X →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
  liftFromDiscrete (s0BilinCase2 q hq0 X) (s0BilinCase2_bound hq0 hq)

/-- Degree-1 contracting homotopy map in the regime `‖q‖ < 1`. -/
noncomputable def resS1Case2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) X :=
  liftFromDiscrete (s1BilinCase2 q hq0 X) (s1BilinCase2_bound hq0 hq)

/-- Degree-0 homotopy identity `d₀ ∘ s₀' + s₀ ∘ ε = id` for `‖q‖ < 1`. -/
theorem homotopy0_case2 [T2Space X] [CompleteSpace X] (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (resD0 q X).comp (resS0Case2 (X := X) hq0 hq) + (resS0 q X).comp (resEps q X) =
      ContinuousLinearMap.id ℂ _ := by
  refine freeLeftModule_ext_basis (xBasis q hq0) fun k j ξ ↦ ?_
  have hkj : toQuantumPlaneAnalytic q (xBasis q hq0 (k, j)) = xHat q ^ k * yHat q ^ j := by
    rw [xBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, resS0Case2,
    liftFromDiscrete_tmul, s0BilinCase2_apply, map_sub, map_neg, map_sum, resD0_tmul, map_zero,
    sub_zero, add_zero, zero_add, resEps_tmul, resS0_apply]
  have h1 : -(∑ s ∈ Finset.range k,
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ s) (leftOpX q X ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) ξ))) -
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ s * xHat q) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) ξ)))) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (xHat q ^ k) ((leftOpY q X ^ j) ξ) -
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X 1
        ((leftOpX q X ^ k) ((leftOpY q X ^ j) ξ)) := by
    let f : ℕ → FreeLeftModule ℂ (QuantumPlaneAnalytic q) X := fun s ↦
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
        (xHat q ^ s) ((leftOpX q X ^ (k - s)) ((leftOpY q X ^ j) ξ))
    have htele := Finset.sum_range_sub f k
    have hterm : -(∑ s ∈ Finset.range k,
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ s) (leftOpX q X ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) ξ))) -
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ s * xHat q) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) ξ)))) =
        ∑ s ∈ Finset.range k, (f (s + 1) - f s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s < k := Finset.mem_range.mp hs
      have hpow1 : leftOpX q X ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) ξ)) =
          (leftOpX q X ^ (k - s)) ((leftOpY q X ^ j) ξ) := by
        rw [show k - s = (k - 1 - s) + 1 by omega, pow_succ']; rfl
      have hsub : k - 1 - s = k - (s + 1) := by omega
      rw [hpow1, hsub, ← pow_succ, neg_sub]
    rw [hterm, htele]
    simp [f]
  have h2 : -(∑ r ∈ Finset.range j,
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ k * yHat q ^ r) (leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ξ)) -
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ k * yHat q ^ r * yHat q) ((leftOpY q X ^ (j - 1 - r)) ξ))) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (xHat q ^ k * yHat q ^ j) ξ -
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (xHat q ^ k) ((leftOpY q X ^ j) ξ) := by
    let g : ℕ → FreeLeftModule ℂ (QuantumPlaneAnalytic q) X := fun r ↦
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
        (xHat q ^ k * yHat q ^ r) ((leftOpY q X ^ (j - r)) ξ)
    have htele := Finset.sum_range_sub g j
    have hterm : -(∑ r ∈ Finset.range j,
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ k * yHat q ^ r) (leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ξ)) -
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ k * yHat q ^ r * yHat q) ((leftOpY q X ^ (j - 1 - r)) ξ))) =
        ∑ r ∈ Finset.range j, (g (r + 1) - g r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r < j := Finset.mem_range.mp hr
      have hpow1 : leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ξ) = (leftOpY q X ^ (j - r)) ξ := by
        rw [show j - r = (j - 1 - r) + 1 by omega, pow_succ']; rfl
      have hpow2 : xHat q ^ k * yHat q ^ r * yHat q = xHat q ^ k * yHat q ^ (r + 1) := by
        rw [mul_assoc, ← pow_succ]
      have hsub : j - 1 - r = j - (r + 1) := by omega
      rw [hpow1, hpow2, hsub, neg_sub]
    rw [hterm, htele]
    simp [g]
  have hact : toQuantumPlaneAnalytic q (xBasis q hq0 (k, j)) • ξ =
      (leftOpX q X ^ k) ((leftOpY q X ^ j) ξ) := by
    rw [hkj, mul_smul, ← leftOpY_pow_apply, ← leftOpX_pow_apply]
  rw [h1, sub_eq_add_neg _ (∑ r ∈ Finset.range j, _), h2, hact, hkj]
  abel

/-- Degree-2 homotopy identity `s₁' ∘ d₁ = id` for `‖q‖ < 1`. -/
theorem homotopy2_case2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (resS1Case2 (X := X) hq0 hq).comp (resD1 q X) = ContinuousLinearMap.id ℂ _ := by
  refine freeLeftModule_ext_basis (xBasis q hq0) fun k j ξ ↦ ?_
  have hkj : toQuantumPlaneAnalytic q (xBasis q hq0 (k, j)) = xHat q ^ k * yHat q ^ j := by
    rw [xBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def]
  have hkj_y : toQuantumPlaneAnalytic q (xBasis q hq0 (k, j)) * yHat q =
      toQuantumPlaneAnalytic q (xBasis q hq0 (k, j + 1)) := by
    rw [hkj, xBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def, mul_assoc, pow_succ]
  have hkj_x : toQuantumPlaneAnalytic q (xBasis q hq0 (k, j)) * xHat q =
      q ^ j • toQuantumPlaneAnalytic q (xBasis q hq0 (k + 1, j)) := by
    rw [hkj, xBasis_apply, map_mul, map_pow, map_pow, ← xHat_def, ← yHat_def, mul_assoc]
    have h := yHat_pow_mul_xHat_pow hq0 j 1
    simp only [one_mul, pow_one] at h
    rw [h, mul_smul_comm, ← mul_assoc, ← pow_succ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, resD1_tmul, hkj_x,
    hkj_y, map_add, map_sub, map_smul, LinearMap.smul_apply,
    (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)).map_smul,
    resS1Case2, liftFromDiscrete_tmul, s1BilinCase2_apply]
  simp only [map_zero, smul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  have h1 : ∑ r ∈ Finset.range (j + 1), q ^ (j + 1 - 1 - r) •
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
        (xHat q ^ k * yHat q ^ r) ((leftOpY q X ^ (j + 1 - 1 - r)) ξ) =
      q • (∑ r ∈ Finset.range j, q ^ (j - 1 - r) •
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (xHat q ^ k * yHat q ^ r) ((leftOpY q X ^ (j - 1 - r)) (leftOpY q X ξ))) +
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (xHat q ^ k * yHat q ^ j) ξ := by
    rw [Finset.sum_range_succ, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r < j := Finset.mem_range.mp hr
      have hqpow : q * q ^ (j - 1 - r) = q ^ (j + 1 - 1 - r) := by
        rw [← pow_succ']; congr 1; omega
      have hS : (leftOpY q X ^ (j - 1 - r)) (leftOpY q X ξ) =
          (leftOpY q X ^ (j + 1 - 1 - r)) ξ := by
        rw [show j + 1 - 1 - r = (j - 1 - r) + 1 by omega, pow_succ]; rfl
      rw [smul_smul, hqpow, hS]
    · simp
  rw [h1, hkj]
  abel

/-- Degree-1 homotopy identity `d₁ ∘ s₁' + s₀' ∘ d₀ = id` for `‖q‖ < 1`. -/
theorem homotopy1_case2 (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (resD1 q X).comp (resS1Case2 (X := X) hq0 hq) +
      (resS0Case2 (X := X) hq0 hq).comp (resD0 q X) =
      ContinuousLinearMap.id ℂ _ := by
  refine freeLeftModule_ext_basis (xBasis q hq0) fun k j ⟨ξ, η⟩ ↦ ?_
  have hkj : toQuantumPlaneAnalytic q (xBasis q hq0 (k, j)) = xHat q ^ k * yHat q ^ j := by
    rw [xBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def]
  have hkj_y : toQuantumPlaneAnalytic q (xBasis q hq0 (k, j)) * yHat q =
      toQuantumPlaneAnalytic q (xBasis q hq0 (k, j + 1)) := by
    rw [hkj, xBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def, mul_assoc, pow_succ]
  have hkj_x : toQuantumPlaneAnalytic q (xBasis q hq0 (k, j)) * xHat q =
      q ^ j • toQuantumPlaneAnalytic q (xBasis q hq0 (k + 1, j)) := by
    rw [hkj, xBasis_apply, map_mul, map_pow, map_pow, ← xHat_def, ← yHat_def, mul_assoc]
    have h := yHat_pow_mul_xHat_pow hq0 j 1
    simp only [one_mul, pow_one] at h
    rw [h, mul_smul_comm, ← mul_assoc, ← pow_succ]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, resS1Case2,
    resS0Case2, liftFromDiscrete_tmul, s1BilinCase2_apply, resD0_tmul, hkj_x, hkj_y, map_add,
    map_sub, map_sum, map_smul, LinearMap.smul_apply,
    (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X).map_smul, s0BilinCase2_apply, resD1_tmul]
  have hη_part :
      (-(∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) (leftOpY q X η)), 0)) -
        ∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) (leftOpY q X η))) -
      (-(∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ (j + 1)) η), 0)) -
        ∑ r ∈ Finset.range (j + 1), FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j + 1 - 1 - r)) η)) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
        (xHat q ^ k * yHat q ^ j) (0, η) := by
    have hsum_r : ∑ r ∈ Finset.range (j + 1),
          FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j + 1 - 1 - r)) η) =
        (∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) (leftOpY q X η))) +
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ k * yHat q ^ j) (0, η) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrj : r < j := Finset.mem_range.mp hr
        have hS : (leftOpY q X ^ (j + 1 - 1 - r)) η =
            (leftOpY q X ^ (j - 1 - r)) (leftOpY q X η) := by
          rw [show j + 1 - 1 - r = (j - 1 - r) + 1 by omega, pow_succ]; rfl
        rw [hS]
      · simp
    have hsum_s : ∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) (leftOpY q X η)), 0) =
        ∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ (j + 1)) η), 0) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hS : (leftOpY q X ^ j) (leftOpY q X η) = (leftOpY q X ^ (j + 1)) η := by
        rw [pow_succ]; rfl
      rw [hS]
    rw [hsum_r, hsum_s]; abel
  have hξ_part :
      (∑ r ∈ Finset.range j, q ^ (j - 1 - r) •
          ((FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r * yHat q) ((leftOpY q X ^ (j - 1 - r)) ξ, 0) -
            q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r)
              (leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ξ), 0)) +
          (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r)
              (0, leftOpX q X ((leftOpY q X ^ (j - 1 - r)) ξ)) -
            q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r * xHat q) (0, (leftOpY q X ^ (j - 1 - r)) ξ)))) +
      ((-(∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) (leftOpX q X ξ)), 0)) -
        ∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) (leftOpX q X ξ))) -
      q ^ j • (-(∑ s ∈ Finset.range (k + 1), FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ s) ((leftOpX q X ^ (k + 1 - 1 - s)) ((leftOpY q X ^ j) ξ), 0)) -
        ∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ (k + 1) * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) ξ))) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
        (xHat q ^ k * yHat q ^ j) (ξ, 0) := by
    have hsplit : ∑ r ∈ Finset.range j, q ^ (j - 1 - r) •
          ((FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r * yHat q) ((leftOpY q X ^ (j - 1 - r)) ξ, 0) -
            q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r)
              (leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ξ), 0)) +
          (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r)
              (0, leftOpX q X ((leftOpY q X ^ (j - 1 - r)) ξ)) -
            q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r * xHat q) (0, (leftOpY q X ^ (j - 1 - r)) ξ))) =
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k * yHat q ^ j) (ξ, 0) -
          q ^ j • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k) ((leftOpY q X ^ j) ξ, 0)) +
        ((∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) (leftOpX q X ξ))) -
          q ^ j • (∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ (k + 1) * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) ξ))) := by
      let h : ℕ → FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) := fun r ↦
        q ^ (j - r) • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (xHat q ^ k * yHat q ^ r) ((leftOpY q X ^ (j - r)) ξ, 0)
      have htele := Finset.sum_range_sub h j
      have h1_sum : ∑ r ∈ Finset.range j, q ^ (j - 1 - r) •
            (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ k * yHat q ^ r * yHat q) ((leftOpY q X ^ (j - 1 - r)) ξ, 0) -
              q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ k * yHat q ^ r)
                (leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ξ), 0)) =
          ∑ r ∈ Finset.range j, (h (r + 1) - h r) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrj : r < j := Finset.mem_range.mp hr
        have hqpow : q ^ (j - 1 - r) * q = q ^ (j - r) := by
          rw [← pow_succ]; congr 1; omega
        have hS : leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ξ) = (leftOpY q X ^ (j - r)) ξ := by
          rw [show j - r = (j - 1 - r) + 1 by omega, pow_succ']; rfl
        have hypow : xHat q ^ k * yHat q ^ r * yHat q = xHat q ^ k * yHat q ^ (r + 1) := by
          rw [mul_assoc, ← pow_succ]
        have hsub : j - 1 - r = j - (r + 1) := by omega
        rw [smul_sub, smul_smul, hqpow, hS, hypow, hsub]
      have h2_sum : ∑ r ∈ Finset.range j, q ^ (j - 1 - r) •
            (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ k * yHat q ^ r)
                (0, leftOpX q X ((leftOpY q X ^ (j - 1 - r)) ξ)) -
              q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (xHat q ^ k * yHat q ^ r * xHat q) (0, (leftOpY q X ^ (j - 1 - r)) ξ)) =
          (∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) (leftOpX q X ξ))) -
          q ^ j • (∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ (k + 1) * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) ξ)) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrj : r < j := Finset.mem_range.mp hr
        rw [smul_sub, smul_smul]
        congr 1
        · rw [leftOpY_pow_leftOpX hq0, show ((0 : X), q ^ (j - 1 - r) •
              leftOpX q X ((leftOpY q X ^ (j - 1 - r)) ξ)) =
              q ^ (j - 1 - r) • (0, leftOpX q X ((leftOpY q X ^ (j - 1 - r)) ξ)) by
              ext <;> simp,
            (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) _).map_smul]
        · have hxy : xHat q ^ k * yHat q ^ r * xHat q =
              q ^ r • (xHat q ^ (k + 1) * yHat q ^ r) := by
            rw [mul_assoc]
            have hm := yHat_pow_mul_xHat_pow hq0 r 1
            simp only [one_mul, pow_one] at hm
            rw [hm, mul_smul_comm, ← mul_assoc, ← pow_succ]
          rw [hxy, (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)).map_smul,
            LinearMap.smul_apply, smul_smul, ← pow_succ, ← pow_add,
            show j - 1 - r + 1 + r = j by omega]
      simp only [smul_add, Finset.sum_add_distrib, h1_sum, h2_sum, htele]
      simp [h]
    have hs_diff :
        q ^ j • (∑ s ∈ Finset.range (k + 1),
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ s) ((leftOpX q X ^ (k + 1 - 1 - s)) ((leftOpY q X ^ j) ξ), 0)) -
        (∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) (leftOpX q X ξ)), 0)) =
        q ^ j • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k) ((leftOpY q X ^ j) ξ, 0) := by
      rw [Finset.sum_range_succ, smul_add, Finset.smul_sum]
      have hmatch : ∑ s ∈ Finset.range k, q ^ j •
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ s) ((leftOpX q X ^ (k + 1 - 1 - s)) ((leftOpY q X ^ j) ξ), 0) =
          ∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) (leftOpX q X ξ)), 0) := by
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsk : s < k := Finset.mem_range.mp hs
        have hT : (leftOpX q X ^ (k - 1 - s)) (leftOpX q X ((leftOpY q X ^ j) ξ)) =
            (leftOpX q X ^ (k + 1 - 1 - s)) ((leftOpY q X ^ j) ξ) := by
          rw [show k + 1 - 1 - s = (k - 1 - s) + 1 by omega, pow_succ]; rfl
        rw [leftOpY_pow_leftOpX hq0, map_smul, hT, show (q ^ j •
            (leftOpX q X ^ (k + 1 - 1 - s)) ((leftOpY q X ^ j) ξ), (0 : X)) =
            q ^ j • ((leftOpX q X ^ (k + 1 - 1 - s)) ((leftOpY q X ^ j) ξ), 0) by
            ext <;> simp,
          (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) _).map_smul]
      rw [hmatch]
      simp [add_sub_cancel_left]
    rw [hsplit]
    simp only [smul_sub, smul_neg]
    calc (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k * yHat q ^ j) (ξ, 0) -
          q ^ j • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k) ((leftOpY q X ^ j) ξ, 0)) +
          ((∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) (leftOpX q X ξ))) -
            q ^ j • ∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ (k + 1) * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) ξ)) +
        ((-(∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ s)
            ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) (leftOpX q X ξ)), 0)) -
          ∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) (leftOpX q X ξ))) -
        (-(q ^ j • ∑ s ∈ Finset.range (k + 1),
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ s) ((leftOpX q X ^ (k + 1 - 1 - s)) ((leftOpY q X ^ j) ξ), 0)) -
          q ^ j • ∑ r ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ (k + 1) * yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) ξ)))
        = FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k * yHat q ^ j) (ξ, 0) +
          (q ^ j • ∑ s ∈ Finset.range (k + 1),
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (xHat q ^ s) ((leftOpX q X ^ (k + 1 - 1 - s)) ((leftOpY q X ^ j) ξ), 0) -
          ∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) ((leftOpY q X ^ j) (leftOpX q X ξ)), 0) -
          q ^ j • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k) ((leftOpY q X ^ j) ξ, 0)) := by abel
      _ = FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (xHat q ^ k * yHat q ^ j) (ξ, 0) := by
          rw [hs_diff, sub_self, add_zero]
  have hpair : FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
        (xHat q ^ k * yHat q ^ j) (ξ, 0) +
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) (xHat q ^ k * yHat q ^ j) (0, η) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) (xHat q ^ k * yHat q ^ j) (ξ, η) := by
    rw [← map_add]; simp
  rw [hkj, ← hpair, ← hξ_part, ← hη_part]
  abel

end HomotopyCase2

end Papers.arxiv_2412_04824
