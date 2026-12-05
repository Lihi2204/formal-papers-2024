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
# Contracting Homotopy for `1 ≤ ‖q‖` (`arXiv:2412.04824`)

Constructs the continuous `ℂ`-linear contracting homotopy maps `resS0Case1` and `resS1Case1`
for the three-term admissible free left `QuantumPlaneAnalytic q`-module resolution
$\mathcal{R}(\mathcal{O}_q(\mathbb{C}^2) \widehat{\otimes} X)$ in the regime $1 \le \|q\|$,
using the ordered basis $y^j x^k$ of `DiscreteQuantumPlane q`, and proves the three homotopy
identities `homotopy0_case1`, `homotopy1_case1`, and `homotopy2_case1`.
-/

public section

open Filter Topology LocallyConvex
open scoped NNReal

namespace Papers.arxiv_2412_04824

universe u

section HomotopyCase1

private noncomputable def s0BilinCase1 (q : ℂ) (X : Type u) [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [Module (QuantumPlaneAnalytic q) X]
    [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    DiscreteQuantumPlane q →ₗ[ℂ] X →ₗ[ℂ] FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
  (yBasis q).constr ℂ fun jk ↦
    { toFun ξ :=
        -(∑ s ∈ Finset.range jk.2,
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ jk.1 * xHat q ^ s) (((leftOpX q X ^ (jk.2 - 1 - s)) ξ), 0)) -
        (∑ r ∈ Finset.range jk.1,
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ r) (0, (leftOpY q X ^ (jk.1 - 1 - r)) ((leftOpX q X ^ jk.2) ξ)))
      map_add' ξ₁ ξ₂ := by
        have hsum1 :
            ∑ s ∈ Finset.range jk.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ jk.1 * xHat q ^ s) (((leftOpX q X ^ (jk.2 - 1 - s)) (ξ₁ + ξ₂)), 0) =
            (∑ s ∈ Finset.range jk.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ jk.1 * xHat q ^ s) (((leftOpX q X ^ (jk.2 - 1 - s)) ξ₁), 0)) +
            (∑ s ∈ Finset.range jk.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ jk.1 * xHat q ^ s) (((leftOpX q X ^ (jk.2 - 1 - s)) ξ₂), 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_add, show (((leftOpX q X ^ (jk.2 - 1 - s)) ξ₁ +
              (leftOpX q X ^ (jk.2 - 1 - s)) ξ₂), (0 : X)) =
              ((leftOpX q X ^ (jk.2 - 1 - s)) ξ₁, 0) +
              ((leftOpX q X ^ (jk.2 - 1 - s)) ξ₂, 0) by ext <;> simp, map_add]
        have hsum2 :
            ∑ r ∈ Finset.range jk.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ r) (0, (leftOpY q X ^ (jk.1 - 1 - r))
                  ((leftOpX q X ^ jk.2) (ξ₁ + ξ₂))) =
            (∑ r ∈ Finset.range jk.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ r) (0, (leftOpY q X ^ (jk.1 - 1 - r)) ((leftOpX q X ^ jk.2) ξ₁))) +
            (∑ r ∈ Finset.range jk.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ r) (0, (leftOpY q X ^ (jk.1 - 1 - r)) ((leftOpX q X ^ jk.2) ξ₂))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_add, map_add, show ((0 : X), (leftOpY q X ^ (jk.1 - 1 - r))
              ((leftOpX q X ^ jk.2) ξ₁) + (leftOpY q X ^ (jk.1 - 1 - r))
              ((leftOpX q X ^ jk.2) ξ₂)) =
              (0, (leftOpY q X ^ (jk.1 - 1 - r)) ((leftOpX q X ^ jk.2) ξ₁)) +
              (0, (leftOpY q X ^ (jk.1 - 1 - r)) ((leftOpX q X ^ jk.2) ξ₂)) by ext <;> simp,
            map_add]
        rw [hsum1, hsum2]
        abel
      map_smul' c ξ := by
        simp only [RingHom.id_apply]
        have hsum1 :
            ∑ s ∈ Finset.range jk.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ jk.1 * xHat q ^ s) (((leftOpX q X ^ (jk.2 - 1 - s)) (c • ξ)), 0) =
            c • ∑ s ∈ Finset.range jk.2,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ jk.1 * xHat q ^ s) (((leftOpX q X ^ (jk.2 - 1 - s)) ξ), 0) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [map_smul, show (c • (leftOpX q X ^ (jk.2 - 1 - s)) ξ, (0 : X)) =
              c • ((leftOpX q X ^ (jk.2 - 1 - s)) ξ, 0) by ext <;> simp, map_smul]
        have hsum2 :
            ∑ r ∈ Finset.range jk.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ r) (0, (leftOpY q X ^ (jk.1 - 1 - r))
                  ((leftOpX q X ^ jk.2) (c • ξ))) =
            c • ∑ r ∈ Finset.range jk.1,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ r) (0, (leftOpY q X ^ (jk.1 - 1 - r)) ((leftOpX q X ^ jk.2) ξ)) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [map_smul, map_smul, show ((0 : X), c • (leftOpY q X ^ (jk.1 - 1 - r))
              ((leftOpX q X ^ jk.2) ξ)) =
              c • (0, (leftOpY q X ^ (jk.1 - 1 - r)) ((leftOpX q X ^ jk.2) ξ)) by ext <;> simp,
            map_smul]
        rw [hsum1, hsum2, smul_sub, smul_neg] }

private noncomputable def s1BilinCase1 (q : ℂ) (X : Type u) [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [Module (QuantumPlaneAnalytic q) X]
    [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    DiscreteQuantumPlane q →ₗ[ℂ] (X × X) →ₗ[ℂ] FreeLeftModule ℂ (QuantumPlaneAnalytic q) X :=
  (yBasis q).constr ℂ fun ab ↦
    { toFun p :=
        -(∑ s ∈ Finset.range ab.2,
            (q⁻¹) ^ (ab.2 - s) •
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
                (yHat q ^ ab.1 * xHat q ^ s) ((leftOpX q X ^ (ab.2 - 1 - s)) p.2))
      map_add' p₁ p₂ := by
        simp only [Prod.snd_add, map_add, smul_add, Finset.sum_add_distrib, neg_add]
      map_smul' c p := by
        simp only [RingHom.id_apply, smul_neg, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        change (q⁻¹) ^ (ab.2 - s) • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
            (yHat q ^ ab.1 * xHat q ^ s) ((leftOpX q X ^ (ab.2 - 1 - s)) (c • p.2)) = _
        rw [map_smul, map_smul, smul_comm] }

variable {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [PolynormableSpace ℂ X]
  [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
  [ContinuousSMul (QuantumPlaneAnalytic q) X]

omit [IsUniformAddGroup X] [PolynormableSpace ℂ X] in
private theorem s0BilinCase1_apply (j k : ℕ) (ξ : X) :
    s0BilinCase1 q X (yBasis q (j, k)) ξ =
      -(∑ s ∈ Finset.range k,
          FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ j * xHat q ^ s) (((leftOpX q X ^ (k - 1 - s)) ξ), 0)) -
      (∑ r ∈ Finset.range j,
          FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ r) (0, (leftOpY q X ^ (j - 1 - r)) ((leftOpX q X ^ k) ξ))) := by
  simp [s0BilinCase1]

private theorem s0BilinCase1_bound (hq : 1 ≤ ‖q‖)
    (r : Seminorm ℂ (FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X))) (hr : Continuous r) :
    ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qX : Seminorm ℂ X) (C : ℝ),
      p.IsSubmultiplicative ∧ Continuous qX ∧ 0 ≤ C ∧
      ∀ a ξ, r (s0BilinCase1 q X a ξ) ≤ C * p a * qX ξ := by
  obtain ⟨C₁, M₁, qX₁, hC₁, hM₁, hqX₁, hb₁, _⟩ :=
    monomial_tmul_bound (q := q) (ContinuousLinearMap.inl ℂ X X) r hr
  obtain ⟨C₂, M₂, qX₂, hC₂, hM₂, hqX₂, hb₂, _⟩ :=
    monomial_tmul_bound (q := q) (ContinuousLinearMap.inr ℂ X X) r hr
  let C := max C₁ C₂
  let M := max M₁ M₂
  let qX := qX₁ + qX₂
  have hC0 : 0 ≤ C := hC₁.trans (le_max_left _ _)
  have hM1 : 1 ≤ M := hM₁.trans (le_max_left _ _)
  have hM0 : 0 ≤ M := by linarith
  have h2M0 : 0 ≤ 2 * M := by linarith
  have hsub : (weightedL1Seminorm (yBasis q) (2 * M) h2M0).IsSubmultiplicative := by
    refine weightedL1Seminorm_isSubmultiplicative (yBasis q) (2 * M) h2M0 fun ⟨j, k⟩ ⟨a, b⟩ ↦ ?_
    refine ⟨(q⁻¹) ^ (k * a), ?_, yBasis_mul q j k a b⟩
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg q)) (inv_le_one_of_one_le₀ hq)
  refine ⟨weightedL1Seminorm (yBasis q) (2 * M) h2M0, qX, C, hsub, hqX₁.add hqX₂, hC0, ?_⟩
  refine bilin_bound_of_basis_bound (yBasis q) (2 * M) h2M0 (s0BilinCase1 q X) r qX C
    fun j k ξ ↦ ?_
  rw [s0BilinCase1_apply]
  let S₁ : FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
    ∑ s ∈ Finset.range k, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
      (yHat q ^ j * xHat q ^ s) (((leftOpX q X ^ (k - 1 - s)) ξ), 0)
  let S₂ : FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
    ∑ t ∈ Finset.range j, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
      (yHat q ^ t) (0, (leftOpY q X ^ (j - 1 - t)) ((leftOpX q X ^ k) ξ))
  have htri : r (-S₁ - S₂) ≤ r S₁ + r S₂ := by
    calc r (-S₁ - S₂) ≤ r (-S₁) + r S₂ := map_sub_le_add r (-S₁) S₂
      _ = r S₁ + r S₂ := by rw [map_neg_eq_map]
  have hsum1 : r S₁ ≤ (k : ℝ) * (C * M ^ (j + k) * qX ξ) := by
    refine (seminorm_sum_le r _ _).trans ?_
    calc ∑ s ∈ Finset.range k,
            r (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ j * xHat q ^ s) (((leftOpX q X ^ (k - 1 - s)) ξ), 0))
        ≤ ∑ _s ∈ Finset.range k, (C * M ^ (j + k) * qX ξ) := by
          refine Finset.sum_le_sum fun s hs ↦ ?_
          have hsk : s < k := Finset.mem_range.mp hs
          have hterm := hb₁ j s 0 (k - 1 - s) ξ
          simp only [pow_zero, one_mul, ContinuousLinearMap.inl_apply,
            ← leftOpX_pow_apply] at hterm
          refine hterm.trans ?_
          have hexp : j + s + 0 + (k - 1 - s) ≤ j + k := by omega
          have hpow : M₁ ^ (j + s + 0 + (k - 1 - s)) ≤ M ^ (j + k) :=
            (pow_le_pow_left₀ (by linarith) (le_max_left M₁ M₂) _).trans
              (pow_le_pow_right₀ hM1 hexp)
          have hqle : qX₁ ξ ≤ qX ξ := le_add_of_nonneg_right (apply_nonneg qX₂ ξ)
          exact mul_le_mul (mul_le_mul (le_max_left C₁ C₂) hpow (pow_nonneg (by linarith) _) hC0)
            hqle (apply_nonneg qX₁ ξ) (mul_nonneg hC0 (pow_nonneg hM0 _))
      _ = (k : ℝ) * (C * M ^ (j + k) * qX ξ) := by simp
  have hsum2 : r S₂ ≤ (j : ℝ) * (C * M ^ (j + k) * qX ξ) := by
    refine (seminorm_sum_le r _ _).trans ?_
    calc ∑ t ∈ Finset.range j,
            r (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ t) (0, (leftOpY q X ^ (j - 1 - t)) ((leftOpX q X ^ k) ξ)))
        ≤ ∑ _t ∈ Finset.range j, (C * M ^ (j + k) * qX ξ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have htj : t < j := Finset.mem_range.mp ht
          have hterm := hb₂ t 0 (j - 1 - t) k ξ
          simp only [pow_zero, mul_one, ContinuousLinearMap.inr_apply, mul_smul,
            ← leftOpX_pow_apply, ← leftOpY_pow_apply] at hterm
          refine hterm.trans ?_
          have hexp : t + 0 + (j - 1 - t) + k ≤ j + k := by omega
          have hpow : M₂ ^ (t + 0 + (j - 1 - t) + k) ≤ M ^ (j + k) :=
            (pow_le_pow_left₀ (by linarith) (le_max_right M₁ M₂) _).trans
              (pow_le_pow_right₀ hM1 hexp)
          have hqle : qX₂ ξ ≤ qX ξ := le_add_of_nonneg_left (apply_nonneg qX₁ ξ)
          exact mul_le_mul (mul_le_mul (le_max_right C₁ C₂) hpow (pow_nonneg (by linarith) _) hC0)
            hqle (apply_nonneg qX₂ ξ) (mul_nonneg hC0 (pow_nonneg hM0 _))
      _ = (j : ℝ) * (C * M ^ (j + k) * qX ξ) := by simp
  calc r (-S₁ - S₂)
      ≤ (k : ℝ) * (C * M ^ (j + k) * qX ξ) + (j : ℝ) * (C * M ^ (j + k) * qX ξ) :=
        htri.trans (add_le_add hsum1 hsum2)
    _ = C * (((j + k : ℕ) : ℝ) * M ^ (j + k)) * qX ξ := by push_cast; ring
    _ ≤ C * (2 * M) ^ (j + k) * qX ξ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (nat_mul_pow_le_two_mul_pow (j + k) hM0) hC0)
          (apply_nonneg qX ξ)

omit [IsUniformAddGroup X] [PolynormableSpace ℂ X] in
private theorem s1BilinCase1_apply (a b : ℕ) (ξ η : X) :
    s1BilinCase1 q X (yBasis q (a, b)) (ξ, η) =
      -(∑ s ∈ Finset.range b,
          (q⁻¹) ^ (b - s) •
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
              (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) η)) := by
  simp [s1BilinCase1]

private theorem s1BilinCase1_bound (hq : 1 ≤ ‖q‖)
    (r : Seminorm ℂ (FreeLeftModule ℂ (QuantumPlaneAnalytic q) X)) (hr : Continuous r) :
    ∃ (p : Seminorm ℂ (DiscreteQuantumPlane q)) (qP : Seminorm ℂ (X × X)) (C : ℝ),
      p.IsSubmultiplicative ∧ Continuous qP ∧ 0 ≤ C ∧
      ∀ u xy, r (s1BilinCase1 q X u xy) ≤ C * p u * qP xy := by
  obtain ⟨C, M, qX, hC, hM1, hqX, hb, _⟩ :=
    monomial_tmul_bound (q := q) (ContinuousLinearMap.id ℂ X) r hr
  have hM0 : 0 ≤ M := by linarith
  have h2M0 : 0 ≤ 2 * M := by linarith
  have hsub : (weightedL1Seminorm (yBasis q) (2 * M) h2M0).IsSubmultiplicative := by
    refine weightedL1Seminorm_isSubmultiplicative (yBasis q) (2 * M) h2M0 fun ⟨j, k⟩ ⟨a, b⟩ ↦ ?_
    refine ⟨(q⁻¹) ^ (k * a), ?_, yBasis_mul q j k a b⟩
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg q)) (inv_le_one_of_one_le₀ hq)
  let qP : Seminorm ℂ (X × X) := qX.comp (LinearMap.snd ℂ X X)
  have hqP : Continuous qP := hqX.comp continuous_snd
  refine ⟨weightedL1Seminorm (yBasis q) (2 * M) h2M0, qP, C, hsub, hqP, hC, ?_⟩
  refine bilin_bound_of_basis_bound (yBasis q) (2 * M) h2M0 (s1BilinCase1 q X) r qP C
    fun a b ⟨ξ, η⟩ ↦ ?_
  rw [s1BilinCase1_apply, map_neg_eq_map]
  refine (seminorm_sum_le r _ _).trans ?_
  calc ∑ s ∈ Finset.range b,
          r ((q⁻¹) ^ (b - s) • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
            (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) η))
      ≤ ∑ _s ∈ Finset.range b, (C * M ^ (a + b) * qX η) := by
        refine Finset.sum_le_sum fun s hs ↦ ?_
        have hsb : s < b := Finset.mem_range.mp hs
        rw [map_smul_eq_mul, norm_pow, norm_inv]
        have hqle : ‖q‖⁻¹ ^ (b - s) ≤ 1 :=
          pow_le_one₀ (inv_nonneg.mpr (norm_nonneg q)) (inv_le_one_of_one_le₀ hq)
        have hterm := hb a s 0 (b - 1 - s) η
        simp only [pow_zero, one_mul, ContinuousLinearMap.id_apply, ← leftOpX_pow_apply] at hterm
        have hexp : a + s + 0 + (b - 1 - s) ≤ a + b := by omega
        have hpow : M ^ (a + s + 0 + (b - 1 - s)) ≤ M ^ (a + b) := pow_le_pow_right₀ hM1 hexp
        calc ‖q‖⁻¹ ^ (b - s) * r _ ≤ 1 * (C * M ^ (a + s + 0 + (b - 1 - s)) * qX η) :=
              mul_le_mul hqle hterm (apply_nonneg r _) zero_le_one
          _ ≤ C * M ^ (a + b) * qX η := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC)
                (apply_nonneg qX η)
    _ = C * ((b : ℝ) * M ^ (a + b)) * qX η := by simp; ring
    _ ≤ C * (((a + b : ℕ) : ℝ) * M ^ (a + b)) * qX η := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (apply_nonneg qX η)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left b a) (pow_nonneg hM0 _)
    _ ≤ C * (2 * M) ^ (a + b) * qP (ξ, η) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (nat_mul_pow_le_two_mul_pow (a + b) hM0) hC)
          (apply_nonneg qX η)

/-- Degree-0 contracting homotopy map in the regime `1 ≤ ‖q‖`. -/
noncomputable def resS0Case1 (hq : 1 ≤ ‖q‖) :
    FreeLeftModule ℂ (QuantumPlaneAnalytic q) X →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) :=
  liftFromDiscrete (s0BilinCase1 q X) (s0BilinCase1_bound hq)

/-- Degree-1 contracting homotopy map in the regime `1 ≤ ‖q‖`. -/
noncomputable def resS1Case1 (hq : 1 ≤ ‖q‖) :
    FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) X :=
  liftFromDiscrete (s1BilinCase1 q X) (s1BilinCase1_bound hq)

/-- Degree-0 homotopy identity `d₀ ∘ s₀' + s₀ ∘ ε = id` for `1 ≤ ‖q‖`. -/
theorem homotopy0_case1 [T2Space X] [CompleteSpace X] (hq : 1 ≤ ‖q‖) :
    (resD0 q X).comp (resS0Case1 (X := X) hq) + (resS0 q X).comp (resEps q X) =
      ContinuousLinearMap.id ℂ _ := by
  refine freeLeftModule_ext_basis (yBasis q) fun j k ξ ↦ ?_
  have hyk : toQuantumPlaneAnalytic q (yBasis q (j, k)) = yHat q ^ j * xHat q ^ k := by
    rw [yBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, resS0Case1,
    liftFromDiscrete_tmul, s0BilinCase1_apply, map_sub, map_neg, map_sum, resD0_tmul, map_zero,
    sub_zero, add_zero, zero_add, resEps_tmul, resS0_apply]
  have h1 : -(∑ s ∈ Finset.range k,
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ j * xHat q ^ s) (leftOpX q X ((leftOpX q X ^ (k - 1 - s)) ξ)) -
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ j * xHat q ^ s * xHat q) ((leftOpX q X ^ (k - 1 - s)) ξ))) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (yHat q ^ j * xHat q ^ k) ξ -
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (yHat q ^ j) ((leftOpX q X ^ k) ξ) := by
    let f : ℕ → FreeLeftModule ℂ (QuantumPlaneAnalytic q) X := fun s ↦
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
        (yHat q ^ j * xHat q ^ s) ((leftOpX q X ^ (k - s)) ξ)
    have htele := Finset.sum_range_sub f k
    have hterm : -(∑ s ∈ Finset.range k,
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ j * xHat q ^ s) (leftOpX q X ((leftOpX q X ^ (k - 1 - s)) ξ)) -
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ j * xHat q ^ s * xHat q) ((leftOpX q X ^ (k - 1 - s)) ξ))) =
        ∑ s ∈ Finset.range k, (f (s + 1) - f s) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s < k := Finset.mem_range.mp hs
      have hpow1 : leftOpX q X ((leftOpX q X ^ (k - 1 - s)) ξ) =
          (leftOpX q X ^ (k - s)) ξ := by
        rw [show k - s = (k - 1 - s) + 1 by omega, pow_succ']; rfl
      have hpow2 : yHat q ^ j * xHat q ^ s * xHat q = yHat q ^ j * xHat q ^ (s + 1) := by
        rw [mul_assoc, ← pow_succ]
      have hsub : k - 1 - s = k - (s + 1) := by omega
      rw [hpow1, hpow2, hsub, neg_sub]
    rw [hterm, htele]
    simp [f]
  have h2 : -(∑ r ∈ Finset.range j,
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ r) (leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ((leftOpX q X ^ k) ξ))) -
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ r * yHat q) ((leftOpY q X ^ (j - 1 - r)) ((leftOpX q X ^ k) ξ)))) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (yHat q ^ j) ((leftOpX q X ^ k) ξ) -
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X 1
        ((leftOpY q X ^ j) ((leftOpX q X ^ k) ξ)) := by
    let g : ℕ → FreeLeftModule ℂ (QuantumPlaneAnalytic q) X := fun r ↦
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
        (yHat q ^ r) ((leftOpY q X ^ (j - r)) ((leftOpX q X ^ k) ξ))
    have htele := Finset.sum_range_sub g j
    have hterm : -(∑ r ∈ Finset.range j,
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ r) (leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ((leftOpX q X ^ k) ξ))) -
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ r * yHat q) ((leftOpY q X ^ (j - 1 - r)) ((leftOpX q X ^ k) ξ)))) =
        ∑ r ∈ Finset.range j, (g (r + 1) - g r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r < j := Finset.mem_range.mp hr
      have hpow1 : leftOpY q X ((leftOpY q X ^ (j - 1 - r)) ((leftOpX q X ^ k) ξ)) =
          (leftOpY q X ^ (j - r)) ((leftOpX q X ^ k) ξ) := by
        rw [show j - r = (j - 1 - r) + 1 by omega, pow_succ']; rfl
      have hsub : j - 1 - r = j - (r + 1) := by omega
      rw [hpow1, hsub, ← pow_succ, neg_sub]
    rw [hterm, htele]
    simp [g]
  have hact : toQuantumPlaneAnalytic q (yBasis q (j, k)) • ξ =
      (leftOpY q X ^ j) ((leftOpX q X ^ k) ξ) := by
    rw [hyk, mul_smul, ← leftOpX_pow_apply, ← leftOpY_pow_apply]
  rw [h1, sub_eq_add_neg _ (∑ r ∈ Finset.range j, _), h2, hact, hyk]
  abel

/-- Degree-2 homotopy identity `s₁' ∘ d₁ = id` for `1 ≤ ‖q‖`. -/
theorem homotopy2_case1 (hq0 : q ≠ 0) (hq : 1 ≤ ‖q‖) :
    (resS1Case1 (X := X) hq).comp (resD1 q X) = ContinuousLinearMap.id ℂ _ := by
  refine freeLeftModule_ext_basis (yBasis q) fun j k ξ ↦ ?_
  have hyk : toQuantumPlaneAnalytic q (yBasis q (j, k)) = yHat q ^ j * xHat q ^ k := by
    rw [yBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def]
  have hyk_x : toQuantumPlaneAnalytic q (yBasis q (j, k)) * xHat q =
      toQuantumPlaneAnalytic q (yBasis q (j, k + 1)) := by
    rw [hyk, yBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def, mul_assoc, pow_succ]
  have hyk_y : toQuantumPlaneAnalytic q (yBasis q (j, k)) * yHat q =
      (q⁻¹) ^ k • toQuantumPlaneAnalytic q (yBasis q (j + 1, k)) := by
    rw [hyk, yBasis_apply, map_mul, map_pow, map_pow, ← xHat_def, ← yHat_def, mul_assoc]
    have h := xHat_pow_mul_yHat_pow q k 1
    simp only [mul_one, pow_one] at h
    rw [h, mul_smul_comm, ← mul_assoc, ← pow_succ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, resD1_tmul, hyk_x,
    hyk_y, map_add, map_sub, map_smul, LinearMap.smul_apply,
    (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)).map_smul,
    resS1Case1, liftFromDiscrete_tmul, s1BilinCase1_apply]
  simp only [map_zero, smul_zero, Finset.sum_const_zero, neg_zero, sub_zero, zero_add,
    smul_neg, sub_neg_eq_add]
  have h1 : q • (∑ s ∈ Finset.range (k + 1),
      (q⁻¹) ^ (k + 1 - s) • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
        (yHat q ^ j * xHat q ^ s) ((leftOpX q X ^ (k + 1 - 1 - s)) ξ)) =
      (∑ s ∈ Finset.range k, (q⁻¹) ^ (k - s) •
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X
          (yHat q ^ j * xHat q ^ s) ((leftOpX q X ^ (k - 1 - s)) (leftOpX q X ξ))) +
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X (yHat q ^ j * xHat q ^ k) ξ := by
    rw [Finset.sum_range_succ, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsk : s < k := Finset.mem_range.mp hs
      have hqpow : q * (q⁻¹) ^ (k + 1 - s) = (q⁻¹) ^ (k - s) := by
        rw [show k + 1 - s = (k - s) + 1 by omega, pow_succ', ← mul_assoc,
          mul_inv_cancel₀ hq0, one_mul]
      have hT : (leftOpX q X ^ (k + 1 - 1 - s)) ξ =
          (leftOpX q X ^ (k - 1 - s)) (leftOpX q X ξ) := by
        rw [show k + 1 - 1 - s = (k - 1 - s) + 1 by omega, pow_succ]; rfl
      rw [smul_smul, hqpow, hT]
    · rw [smul_smul, Nat.add_sub_cancel_left, pow_one, mul_inv_cancel₀ hq0, one_smul]
      simp
  rw [h1, hyk]
  abel

/-- Degree-1 homotopy identity `d₁ ∘ s₁' + s₀' ∘ d₀ = id` for `1 ≤ ‖q‖`. -/
theorem homotopy1_case1 (hq0 : q ≠ 0) (hq : 1 ≤ ‖q‖) :
    (resD1 q X).comp (resS1Case1 (X := X) hq) + (resS0Case1 (X := X) hq).comp (resD0 q X) =
      ContinuousLinearMap.id ℂ _ := by
  refine freeLeftModule_ext_basis (yBasis q) fun a b ⟨ξ, η⟩ ↦ ?_
  have hab : toQuantumPlaneAnalytic q (yBasis q (a, b)) = yHat q ^ a * xHat q ^ b := by
    rw [yBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def]
  have hab_x : toQuantumPlaneAnalytic q (yBasis q (a, b)) * xHat q =
      toQuantumPlaneAnalytic q (yBasis q (a, b + 1)) := by
    rw [hab, yBasis_apply, map_mul, map_pow, map_pow, xHat_def, yHat_def, mul_assoc, pow_succ]
  have hab_y : toQuantumPlaneAnalytic q (yBasis q (a, b)) * yHat q =
      (q⁻¹) ^ b • toQuantumPlaneAnalytic q (yBasis q (a + 1, b)) := by
    rw [hab, yBasis_apply, map_mul, map_pow, map_pow, ← xHat_def, ← yHat_def, mul_assoc]
    have h := xHat_pow_mul_yHat_pow q b 1
    simp only [mul_one, pow_one] at h
    rw [h, mul_smul_comm, ← mul_assoc, ← pow_succ]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, resS1Case1,
    resS0Case1, liftFromDiscrete_tmul, s1BilinCase1_apply, resD0_tmul, hab_x, hab_y, map_add,
    map_sub, map_neg, map_sum, map_smul, LinearMap.smul_apply,
    (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) X).map_smul, s0BilinCase1_apply, resD1_tmul]
  have hξ_part :
      (-(∑ s ∈ Finset.range b, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) (leftOpX q X ξ), 0)) -
        ∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ r) (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ b) (leftOpX q X ξ)))) -
      (-(∑ s ∈ Finset.range (b + 1), FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b + 1 - 1 - s)) ξ, 0)) -
        ∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ r) (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ (b + 1)) ξ))) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
        (yHat q ^ a * xHat q ^ b) (ξ, 0) := by
    have hsum_s : ∑ s ∈ Finset.range (b + 1),
          FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b + 1 - 1 - s)) ξ, 0) =
        (∑ s ∈ Finset.range b, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) (leftOpX q X ξ), 0)) +
        FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ a * xHat q ^ b) (ξ, 0) := by
      rw [Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsb : s < b := Finset.mem_range.mp hs
        have hT : (leftOpX q X ^ (b + 1 - 1 - s)) ξ =
            (leftOpX q X ^ (b - 1 - s)) (leftOpX q X ξ) := by
          rw [show b + 1 - 1 - s = (b - 1 - s) + 1 by omega, pow_succ]; rfl
        rw [hT]
      · simp
    have hsum_r : ∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ r) (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ b) (leftOpX q X ξ))) =
        ∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ r) (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ (b + 1)) ξ)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hT : (leftOpX q X ^ b) (leftOpX q X ξ) = (leftOpX q X ^ (b + 1)) ξ := by
        rw [pow_succ]; rfl
      rw [hT]
    rw [hsum_s, hsum_r]; abel
  have hη_part :
      -(∑ s ∈ Finset.range b, (q⁻¹) ^ (b - s) •
          ((FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s * yHat q) ((leftOpX q X ^ (b - 1 - s)) η, 0) -
            q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s)
              (leftOpY q X ((leftOpX q X ^ (b - 1 - s)) η), 0)) +
          (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s)
              (0, leftOpX q X ((leftOpX q X ^ (b - 1 - s)) η)) -
            q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s * xHat q) (0, (leftOpX q X ^ (b - 1 - s)) η)))) +
      ((-(∑ s ∈ Finset.range b, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) (leftOpY q X η), 0)) -
        ∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ r) (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ b) (leftOpY q X η)))) -
      (q⁻¹) ^ b • (-(∑ s ∈ Finset.range b, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ (a + 1) * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) η, 0)) -
        ∑ r ∈ Finset.range (a + 1), FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ r) (0, (leftOpY q X ^ (a + 1 - 1 - r)) ((leftOpX q X ^ b) η)))) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
        (yHat q ^ a * xHat q ^ b) (0, η) := by
    have hsplit : ∑ s ∈ Finset.range b, (q⁻¹) ^ (b - s) •
          ((FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s * yHat q) ((leftOpX q X ^ (b - 1 - s)) η, 0) -
            q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s)
              (leftOpY q X ((leftOpX q X ^ (b - 1 - s)) η), 0)) +
          (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s)
              (0, leftOpX q X ((leftOpX q X ^ (b - 1 - s)) η)) -
            q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s * xHat q) (0, (leftOpX q X ^ (b - 1 - s)) η))) =
        (q⁻¹) ^ b • (∑ s ∈ Finset.range b,
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ (a + 1) * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) η, 0)) -
        (∑ s ∈ Finset.range b, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) (leftOpY q X η), 0)) +
        ((q⁻¹) ^ b • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a) (0, (leftOpX q X ^ b) η) -
          FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a * xHat q ^ b) (0, η)) := by
      let h : ℕ → FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) := fun s ↦
        (q⁻¹) ^ (b - s) • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
          (yHat q ^ a * xHat q ^ s) (0, (leftOpX q X ^ (b - s)) η)
      have htele := Finset.sum_range_sub h b
      have h2_sum : ∑ s ∈ Finset.range b, (q⁻¹) ^ (b - s) •
            (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ a * xHat q ^ s)
                (0, leftOpX q X ((leftOpX q X ^ (b - 1 - s)) η)) -
              q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ a * xHat q ^ s * xHat q) (0, (leftOpX q X ^ (b - 1 - s)) η)) =
          -(∑ s ∈ Finset.range b, (h (s + 1) - h s)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsb : s < b := Finset.mem_range.mp hs
        have hqpow : (q⁻¹) ^ (b - s) * q = (q⁻¹) ^ (b - (s + 1)) := by
          rw [show b - s = (b - (s + 1)) + 1 by omega, pow_succ, mul_assoc,
            inv_mul_cancel₀ hq0, mul_one]
        have hT : leftOpX q X ((leftOpX q X ^ (b - 1 - s)) η) = (leftOpX q X ^ (b - s)) η := by
          rw [show b - s = (b - 1 - s) + 1 by omega, pow_succ']; rfl
        have hxpow : yHat q ^ a * xHat q ^ s * xHat q = yHat q ^ a * xHat q ^ (s + 1) := by
          rw [mul_assoc, ← pow_succ]
        have hsub : b - 1 - s = b - (s + 1) := by omega
        rw [smul_sub, smul_smul, hqpow, hT, hxpow, hsub, neg_sub]
      have h1_sum : ∑ s ∈ Finset.range b, (q⁻¹) ^ (b - s) •
            (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ a * xHat q ^ s * yHat q) ((leftOpX q X ^ (b - 1 - s)) η, 0) -
              q • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ a * xHat q ^ s)
                (leftOpY q X ((leftOpX q X ^ (b - 1 - s)) η), 0)) =
          (q⁻¹) ^ b • (∑ s ∈ Finset.range b,
              FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
                (yHat q ^ (a + 1) * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) η, 0)) -
          (∑ s ∈ Finset.range b, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) (leftOpY q X η), 0)) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hsb : s < b := Finset.mem_range.mp hs
        rw [smul_sub, smul_smul]
        congr 1
        · have hyx : yHat q ^ a * xHat q ^ s * yHat q =
              (q⁻¹) ^ s • (yHat q ^ (a + 1) * xHat q ^ s) := by
            rw [mul_assoc]
            have hm := xHat_pow_mul_yHat_pow q s 1
            simp only [mul_one, pow_one] at hm
            rw [hm, mul_smul_comm, ← mul_assoc, ← pow_succ]
          rw [hyx, (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)).map_smul,
            LinearMap.smul_apply, smul_smul, ← pow_add, show b - s + s = b by omega]
        · have hqpow : (q⁻¹) ^ (b - s) * q = (q⁻¹) ^ (b - 1 - s) := by
            rw [show b - s = (b - 1 - s) + 1 by omega, pow_succ, mul_assoc,
              inv_mul_cancel₀ hq0, mul_one]
          rw [hqpow, leftOpX_pow_leftOpY, show ((q⁻¹) ^ (b - 1 - s) •
              leftOpY q X ((leftOpX q X ^ (b - 1 - s)) η), (0 : X)) =
              (q⁻¹) ^ (b - 1 - s) • (leftOpY q X ((leftOpX q X ^ (b - 1 - s)) η), 0) by
              ext <;> simp,
            (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) _).map_smul]
      simp only [smul_add, Finset.sum_add_distrib, h1_sum, h2_sum, htele]
      simp [h, neg_sub]
    have hr_diff :
        (q⁻¹) ^ b • (∑ r ∈ Finset.range (a + 1),
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ r) (0, (leftOpY q X ^ (a + 1 - 1 - r)) ((leftOpX q X ^ b) η))) -
        (∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ r) (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ b) (leftOpY q X η)))) =
        (q⁻¹) ^ b • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a) (0, (leftOpX q X ^ b) η) := by
      rw [Finset.sum_range_succ, smul_add, Finset.smul_sum]
      have hmatch : ∑ r ∈ Finset.range a, (q⁻¹) ^ b •
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ r) (0, (leftOpY q X ^ (a + 1 - 1 - r)) ((leftOpX q X ^ b) η)) =
          ∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ r) (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ b) (leftOpY q X η))) := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hra : r < a := Finset.mem_range.mp hr
        have hS : (leftOpY q X ^ (a - 1 - r)) (leftOpY q X ((leftOpX q X ^ b) η)) =
            (leftOpY q X ^ (a + 1 - 1 - r)) ((leftOpX q X ^ b) η) := by
          rw [show a + 1 - 1 - r = (a - 1 - r) + 1 by omega, pow_succ]; rfl
        rw [leftOpX_pow_leftOpY, map_smul, hS, show ((0 : X), (q⁻¹) ^ b •
            (leftOpY q X ^ (a + 1 - 1 - r)) ((leftOpX q X ^ b) η)) =
            (q⁻¹) ^ b • (0, (leftOpY q X ^ (a + 1 - 1 - r)) ((leftOpX q X ^ b) η)) by
            ext <;> simp,
          (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) _).map_smul]
      rw [hmatch]
      simp [add_sub_cancel_left]
    rw [hsplit]
    simp only [smul_sub, smul_neg]
    calc -((q⁻¹) ^ b • ∑ s ∈ Finset.range b,
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ (a + 1) * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) η, 0) -
          ∑ s ∈ Finset.range b,
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) (leftOpY q X η), 0) +
          ((q⁻¹) ^ b • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a) (0, (leftOpX q X ^ b) η) -
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ a * xHat q ^ b) (0, η))) +
        ((-(∑ s ∈ Finset.range b, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) (leftOpY q X η), 0)) -
          ∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ r)
            (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ b) (leftOpY q X η)))) -
        (-((q⁻¹) ^ b • ∑ s ∈ Finset.range b, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ (a + 1) * xHat q ^ s) ((leftOpX q X ^ (b - 1 - s)) η, 0)) -
          (q⁻¹) ^ b • ∑ r ∈ Finset.range (a + 1),
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ r) (0, (leftOpY q X ^ (a + 1 - 1 - r)) ((leftOpX q X ^ b) η))))
        = FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a * xHat q ^ b) (0, η) +
          ((q⁻¹) ^ b • ∑ r ∈ Finset.range (a + 1),
            FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
              (yHat q ^ r) (0, (leftOpY q X ^ (a + 1 - 1 - r)) ((leftOpX q X ^ b) η)) -
          ∑ r ∈ Finset.range a, FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ r) (0, (leftOpY q X ^ (a - 1 - r)) ((leftOpX q X ^ b) (leftOpY q X η))) -
          (q⁻¹) ^ b • FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a) (0, (leftOpX q X ^ b) η)) := by abel
      _ = FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
            (yHat q ^ a * xHat q ^ b) (0, η) := by
          rw [hr_diff, sub_self, add_zero]
  have hpair : FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X)
        (yHat q ^ a * xHat q ^ b) (ξ, 0) +
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) (yHat q ^ a * xHat q ^ b) (0, η) =
      FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (X × X) (yHat q ^ a * xHat q ^ b) (ξ, η) := by
    rw [← map_add]; simp
  rw [hab, ← hpair, ← hξ_part, ← hη_part]
  abel

end HomotopyCase1

end Papers.arxiv_2412_04824
