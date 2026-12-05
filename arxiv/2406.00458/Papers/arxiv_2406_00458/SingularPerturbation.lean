module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Changbing Hu, Junyuan Yang, James D. Johnson, and Jiaxu Li, "Modeling the distribution of insulin
in pancreas", arXiv:2406.00458 (v1), https://arxiv.org/abs/2406.00458v1. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_00458.Defs
public import Papers.arxiv_2406_00458.HomogeneousODE
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Singular Perturbation Analysis for the Elliptic Steady-State System

Formalizes Section 3.3, Lemma 3.5, Lemma 3.6, Theorem 3.3, and Appendices A.4--A.5 of Hu,
Yang, Johnson, and Li (`arXiv:2406.00458v1`): Banach-algebra Riccati splitting `ε D₀² - D₀ + B = 0`,
augmented block fundamental matrix `D₁₁..D₂₂`, inhomogeneous Green's operator `[Sg](x)`, uniform
`O(ε)` comparison estimates, and existence/uniqueness/convergence of elliptic steady states.
-/

@[expose] public section

open Filter MeasureTheory Set Metric
open scoped NNReal Topology

namespace Papers.arxiv_2406_00458

/-! ### Part 1: Neumann Inversion & Operator-Valued Riccati Splitting -/

private lemma norm_inv_one_sub_le {R : Type*} [NormedRing R] [CompleteSpace R] [NormOneClass R]
    {T : R} (hT : ‖T‖ ≤ 1 / 2) : ‖Ring.inverse (1 - T)‖ ≤ 2 := by
  have hlt : ‖T‖ < 1 := by linarith
  rw [NormedRing.inverse_one_sub T hlt]
  have h1 := tsum_geometric_le_of_norm_lt_one T hlt
  rw [norm_one, sub_self, zero_add] at h1
  exact h1.trans (inv_le_of_inv_le₀ (by norm_num) (by linarith))

private lemma norm_inv_one_sub_sub_one_le {R : Type*} [NormedRing R] [CompleteSpace R]
    [NormOneClass R] {T : R} (hT : ‖T‖ ≤ 1 / 2) : ‖Ring.inverse (1 - T) - 1‖ ≤ 2 * ‖T‖ := by
  have hlt : ‖T‖ < 1 := by linarith
  have h1 := NormedRing.inverse_one_sub_nth_order' 1 hlt
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one] at h1
  rw [sub_eq_iff_eq_add'.mpr h1]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left (norm_inv_one_sub_le hT) (norm_nonneg T)).trans_eq (by ring))

private lemma commute_inv_one_sub {R : Type*} [NormedRing R] [CompleteSpace R]
    {A T : R} (hT : ‖T‖ ≤ 1 / 2) (hAT : Commute A T) : Commute A (Ring.inverse (1 - T)) := by
  have hiu : IsUnit (1 - T) := (Units.oneSub T (by linarith)).isUnit
  have hu1 : (1 - T) * Ring.inverse (1 - T) = 1 := Ring.mul_inverse_cancel _ hiu
  have hu2 : Ring.inverse (1 - T) * (1 - T) = 1 := Ring.inverse_mul_cancel _ hiu
  have hc : A * (1 - T) = (1 - T) * A := ((Commute.one_right A).sub_right hAT).eq
  rw [Commute, SemiconjBy]
  calc A * Ring.inverse (1 - T)
      = Ring.inverse (1 - T) * (1 - T) * (A * Ring.inverse (1 - T)) := by rw [hu2, one_mul]
    _ = Ring.inverse (1 - T) * ((A * (1 - T)) * Ring.inverse (1 - T)) := by
        simp only [mul_assoc, hc]
    _ = Ring.inverse (1 - T) * A := by simp only [mul_assoc, hu1, mul_one]

/-- Operator-valued quadratic Riccati contraction map `S ↦ B + ε • (S * S)`. -/
noncomputable def riccatiMap (B : State →L[ℝ] State) (ε : ℝ) (S : State →L[ℝ] State) :
    State →L[ℝ] State := B + ε • (S * S)

lemma riccatiMap_def (B : State →L[ℝ] State) (ε : ℝ) (S : State →L[ℝ] State) :
    riccatiMap B ε S = B + ε • (S * S) := rfl

private lemma riccatiMap_mapsTo (B : State →L[ℝ] State) {ε : ℝ} (hε : 0 ≤ ε)
    (hεB : ε * (‖B‖ + 1) ^ 2 ≤ 1 / 4) :
    MapsTo (riccatiMap B ε) (closedBall B 1) (closedBall B 1) := by
  intro S hS; rw [mem_closedBall, dist_eq_norm] at hS ⊢
  have hSn : ‖S‖ ≤ ‖B‖ + 1 := by linarith [norm_sub_norm_le S B]
  rw [riccatiMap_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε]
  have h1 : ‖S * S‖ ≤ (‖B‖ + 1) ^ 2 :=
    (norm_mul_le S S).trans (by rw [sq]; exact mul_self_le_mul_self (norm_nonneg _) hSn)
  exact (mul_le_mul_of_nonneg_left h1 hε).trans (by linarith)

private lemma riccatiMap_contracting (B : State →L[ℝ] State) {ε : ℝ} (hε : 0 ≤ ε)
    (hεB : ε * (‖B‖ + 1) ^ 2 ≤ 1 / 4) :
    ContractingWith (1 / 2 : ℝ≥0)
      ((riccatiMap_mapsTo B hε hεB).restrict (riccatiMap B ε)
        (closedBall B 1) (closedBall B 1)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun S₁ S₂ ↦ ?_⟩
  simp only [Subtype.dist_eq, dist_eq_norm, MapsTo.val_restrict_apply, riccatiMap_def,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hSn : ∀ S : closedBall B 1, ‖(S : State →L[ℝ] State)‖ ≤ ‖B‖ + 1 := fun S ↦ by
    linarith [norm_sub_norm_le (S : State →L[ℝ] State) B, mem_closedBall.mp S.2,
      dist_eq_norm (S : State →L[ℝ] State) B]
  have hdiff : (B + ε • ((S₁ : State →L[ℝ] State) * S₁)) -
      (B + ε • ((S₂ : State →L[ℝ] State) * S₂)) =
      ε • (((S₁ : State →L[ℝ] State) - S₂) * S₁ + S₂ * ((S₁ : State →L[ℝ] State) - S₂)) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub]; congr 1; noncomm_ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg hε]
  have hlin : ‖((S₁ : State →L[ℝ] State) - S₂) * S₁ + S₂ * ((S₁ : State →L[ℝ] State) - S₂)‖ ≤
      (2 * (‖B‖ + 1)) * ‖(S₁ : State →L[ℝ] State) - S₂‖ :=
    (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hSn S₁) (norm_nonneg _))) ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (hSn S₂) (norm_nonneg _)))).trans (by
        have := norm_nonneg ((S₁ : State →L[ℝ] State) - S₂); linarith))
  have hb : 0 ≤ ‖B‖ := norm_nonneg B
  have hεB1 : ε * (‖B‖ + 1) ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (by nlinarith) hε).trans hεB
  calc ε * ‖((S₁ : State →L[ℝ] State) - S₂) * S₁ + S₂ * ((S₁ : State →L[ℝ] State) - S₂)‖
      ≤ ε * (2 * (‖B‖ + 1) * ‖(S₁ : State →L[ℝ] State) - S₂‖) :=
        mul_le_mul_of_nonneg_left hlin hε
    _ ≤ (1 / 2 : ℝ) * ‖(S₁ : State →L[ℝ] State) - S₂‖ := by
        have : 2 * (ε * (‖B‖ + 1)) ≤ 1 / 2 := by linarith
        nlinarith [norm_nonneg ((S₁ : State →L[ℝ] State) - S₂)]

/-- **Existence and uniqueness of the Banach-algebra Riccati root**. -/
theorem existsUnique_riccatiRoot (B : State →L[ℝ] State) {ε : ℝ} (hε : 0 ≤ ε)
    (hεB : ε * (‖B‖ + 1) ^ 2 ≤ 1 / 4) :
    ∃! S ∈ closedBall B 1, riccatiMap B ε S = S := by
  have hmaps := riccatiMap_mapsTo B hε hεB
  have hcontr := riccatiMap_contracting B hε hεB
  obtain ⟨S, hSm, hSf, _, _⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self zero_le_one) (edist_ne_top _ _)
  refine ⟨S, ⟨hSm, hSf⟩, fun S' ⟨hS'm, hS'f⟩ ↦ ?_⟩
  rcases hcontr.eq_or_edist_eq_top_of_fixedPoints (x := ⟨S', hS'm⟩) (y := ⟨S, hSm⟩)
      (Subtype.ext hS'f) (Subtype.ext hSf) with h | htop
  · exact congrArg Subtype.val h
  · exact absurd htop (edist_ne_top _ _)

/-- Predicate `0 < ε ∧ ε * (‖eqJacobianCLM p‖ + 1)² ≤ 1 / 4` ensuring the Riccati splitting. -/
def IsRiccatiSmall (p : Params) (ε : ℝ) : Prop :=
  0 < ε ∧ ε * (‖eqJacobianCLM p‖ + 1) ^ 2 ≤ 1 / 4

lemma isRiccatiSmall_def (p : Params) (ε : ℝ) :
    IsRiccatiSmall p ε = (0 < ε ∧ ε * (‖eqJacobianCLM p‖ + 1) ^ 2 ≤ 1 / 4) := rfl

@[simp, grind =] lemma isRiccatiSmall_iff {p : Params} {ε : ℝ} :
    IsRiccatiSmall p ε ↔ 0 < ε ∧ ε * (‖eqJacobianCLM p‖ + 1) ^ 2 ≤ 1 / 4 := Iff.rfl

private lemma isRiccatiSmall_mono {p : Params} {ε₁ ε₂ : ℝ} (h1 : IsRiccatiSmall p ε₁)
    (hpos : 0 < ε₂) (hle : ε₂ ≤ ε₁) : IsRiccatiSmall p ε₂ :=
  ⟨hpos, (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans h1.2⟩

/-- Slow Riccati operator `D₀ = S_ε : State →L[ℝ] State` solving `ε D₀² - D₀ + B = 0`. -/
noncomputable def riccatiSlowOp (p : Params) (ε : ℝ) : State →L[ℝ] State := by
  classical
  exact if h : IsRiccatiSmall p ε then
    (existsUnique_riccatiRoot (eqJacobianCLM p) h.1.le h.2).choose
  else eqJacobianCLM p

/-- Fast Riccati operator `D_ε = ε⁻¹ • I - D₀ : State →L[ℝ] State`. -/
noncomputable def riccatiFastOp (p : Params) (ε : ℝ) : State →L[ℝ] State :=
  ε⁻¹ • (1 : State →L[ℝ] State) - riccatiSlowOp p ε

lemma riccatiFastOp_def (p : Params) (ε : ℝ) :
    riccatiFastOp p ε = ε⁻¹ • (1 : State →L[ℝ] State) - riccatiSlowOp p ε := rfl

private lemma riccatiSlowOp_spec_pair {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    riccatiSlowOp p ε ∈ closedBall (eqJacobianCLM p) 1 ∧
    riccatiMap (eqJacobianCLM p) ε (riccatiSlowOp p ε) = riccatiSlowOp p ε := by
  classical
  have heq : riccatiSlowOp p ε =
      (existsUnique_riccatiRoot (eqJacobianCLM p) h.1.le h.2).choose := by
    simp only [riccatiSlowOp, dite_eq_left_of_eq_true (eq_true h)]
  rw [heq]; exact (existsUnique_riccatiRoot (eqJacobianCLM p) h.1.le h.2).choose_spec.1

private lemma riccatiSlowOp_sub_eq {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    riccatiSlowOp p ε - eqJacobianCLM p = ε • (riccatiSlowOp p ε * riccatiSlowOp p ε) :=
  sub_eq_iff_eq_add'.mpr (riccatiSlowOp_spec_pair h).2.symm

/-- Quadratic Riccati identity `ε • (D₀ * D₀) - D₀ + B = 0`. -/
theorem riccatiSlowOp_spec {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ε • (riccatiSlowOp p ε * riccatiSlowOp p ε) - riccatiSlowOp p ε + eqJacobianCLM p = 0 := by
  rw [← riccatiSlowOp_sub_eq h]; abel

lemma norm_riccatiSlowOp_le {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ‖riccatiSlowOp p ε‖ ≤ ‖eqJacobianCLM p‖ + 1 := by
  have hmem := (riccatiSlowOp_spec_pair h).1
  rw [mem_closedBall, dist_eq_norm] at hmem
  linarith [norm_sub_norm_le (riccatiSlowOp p ε) (eqJacobianCLM p)]

/-- First-order asymptotic approximation `‖D₀ - B‖ ≤ 2 * ε * ‖B‖²`. -/
theorem norm_riccatiSlowOp_sub_le {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ‖riccatiSlowOp p ε - eqJacobianCLM p‖ ≤ 2 * ε * ‖eqJacobianCLM p‖ ^ 2 := by
  set B := eqJacobianCLM p; set S := riccatiSlowOp p ε
  have hb : 0 ≤ ‖B‖ := norm_nonneg B
  have hSn : ‖S‖ ≤ ‖B‖ + 1 := norm_riccatiSlowOp_le h
  have hsq : S * S = (S - B) * S + B * (S - B) + B * B := by noncomm_ring
  have hnsq : ‖S * S‖ ≤ (‖S‖ + ‖B‖) * ‖S - B‖ + ‖B‖ ^ 2 := by
    rw [hsq]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _)).trans_eq (by ring))
  have hεB1 : ε * (‖B‖ + 1) ≤ 1 / 4 := (mul_le_mul_of_nonneg_left (by nlinarith) h.1.le).trans h.2
  have hhalf : ε * (‖S‖ + ‖B‖) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith : ‖S‖ + ‖B‖ ≤ 2 * (‖B‖ + 1)) h.1.le).trans
      (by linarith)
  have h0 : ‖S - B‖ = ε * ‖S * S‖ := by
    have he := congrArg norm (riccatiSlowOp_sub_eq h)
    simpa [norm_smul, Real.norm_of_nonneg h.1.le] using he
  have hstep : ‖S - B‖ ≤ (1 / 2 : ℝ) * ‖S - B‖ + ε * ‖B‖ ^ 2 :=
    calc ‖S - B‖ = ε * ‖S * S‖ := h0
      _ ≤ ε * ((‖S‖ + ‖B‖) * ‖S - B‖ + ‖B‖ ^ 2) := mul_le_mul_of_nonneg_left hnsq h.1.le
      _ = (ε * (‖S‖ + ‖B‖)) * ‖S - B‖ + ε * ‖B‖ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ‖S - B‖ + ε * ‖B‖ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_right hhalf (norm_nonneg _)) le_rfl
  linarith

/-- `D₀` commutes with `B = eqJacobianCLM p`. -/
theorem commute_riccatiSlowOp_eqJacobianCLM {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    Commute (riccatiSlowOp p ε) (eqJacobianCLM p) := by
  have hB : eqJacobianCLM p = riccatiSlowOp p ε - ε • (riccatiSlowOp p ε * riccatiSlowOp p ε) :=
    eq_sub_of_add_eq (by rw [← riccatiSlowOp_sub_eq h]; abel)
  rw [Commute, SemiconjBy, hB, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]

/-- `D₀` and `D_ε` commute. -/
theorem commute_riccatiSlowOp_riccatiFastOp (p : Params) (ε : ℝ) :
    Commute (riccatiSlowOp p ε) (riccatiFastOp p ε) :=
  Commute.sub_right (Commute.smul_right (Commute.one_right _) _) (Commute.refl _)

/-- Sum identity `D₀ + D_ε = ε⁻¹ • I`. -/
theorem riccatiSlowOp_add_riccatiFastOp (p : Params) (ε : ℝ) :
    riccatiSlowOp p ε + riccatiFastOp p ε = ε⁻¹ • (1 : State →L[ℝ] State) := by
  rw [riccatiFastOp_def, add_sub_cancel]

/-- Product identity `D₀ * D_ε = ε⁻¹ • B`. -/
theorem riccatiSlowOp_mul_riccatiFastOp {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    riccatiSlowOp p ε * riccatiFastOp p ε = ε⁻¹ • eqJacobianCLM p := by
  have h1 := congrArg (fun T : State →L[ℝ] State ↦ ε⁻¹ • T) (riccatiSlowOp_sub_eq h)
  rw [smul_sub, smul_smul, inv_mul_cancel₀ h.1.ne', one_smul] at h1
  rw [riccatiFastOp_def, mul_sub, mul_smul_comm, mul_one, ← h1]; abel

/-- Inverse `(D_ε - D₀)⁻¹` in `State →L[ℝ] State`. -/
noncomputable def riccatiInvDiff (p : Params) (ε : ℝ) : State →L[ℝ] State :=
  Ring.inverse (riccatiFastOp p ε - riccatiSlowOp p ε)

lemma riccatiInvDiff_def (p : Params) (ε : ℝ) :
    riccatiInvDiff p ε = Ring.inverse (riccatiFastOp p ε - riccatiSlowOp p ε) := rfl

private lemma norm_two_smul_slow_le_half {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ‖(2 * ε) • riccatiSlowOp p ε‖ ≤ 1 / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by linarith [h.1])]
  have hb : 0 ≤ ‖eqJacobianCLM p‖ := norm_nonneg _
  have hsq : ‖eqJacobianCLM p‖ + 1 ≤ (‖eqJacobianCLM p‖ + 1) ^ 2 := by nlinarith
  have hS := norm_riccatiSlowOp_le h; have hεb := h.2
  nlinarith [h.1]

private lemma fast_sub_slow_eq {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    riccatiFastOp p ε - riccatiSlowOp p ε =
      ε⁻¹ • ((1 : State →L[ℝ] State) - (2 * ε) • riccatiSlowOp p ε) := by
  rw [riccatiFastOp_def, smul_sub, smul_smul,
    show ε⁻¹ * (2 * ε) = (2 : ℝ) by field_simp [h.1.ne'], two_smul]; abel

private lemma riccatiInvDiff_eq {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    riccatiInvDiff p ε =
      ε • Ring.inverse ((1 : State →L[ℝ] State) - (2 * ε) • riccatiSlowOp p ε) := by
  rw [riccatiInvDiff_def, fast_sub_slow_eq h]
  have hiu : IsUnit ((1 : State →L[ℝ] State) - (2 * ε) • riccatiSlowOp p ε) :=
    (Units.oneSub _ (by linarith [norm_two_smul_slow_le_half h])).isUnit
  let u : (State →L[ℝ] State)ˣ :=
    ⟨ε⁻¹ • ((1 : State →L[ℝ] State) - (2 * ε) • riccatiSlowOp p ε),
     ε • Ring.inverse ((1 : State →L[ℝ] State) - (2 * ε) • riccatiSlowOp p ε),
     by rw [smul_mul_smul_comm, inv_mul_cancel₀ h.1.ne', one_smul]
        exact Ring.mul_inverse_cancel _ hiu,
     by rw [smul_mul_smul_comm, mul_inv_cancel₀ h.1.ne', one_smul]
        exact Ring.inverse_mul_cancel _ hiu⟩
  change Ring.inverse (u : State →L[ℝ] State) = (↑u⁻¹ : State →L[ℝ] State)
  rw [Ring.inverse_unit]

/-- Left-inverse identity `(D_ε - D₀) * (D_ε - D₀)⁻¹ = 1`. -/
theorem riccatiFastOp_sub_mul_invDiff {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    (riccatiFastOp p ε - riccatiSlowOp p ε) * riccatiInvDiff p ε = 1 := by
  rw [fast_sub_slow_eq h, riccatiInvDiff_eq h, smul_mul_smul_comm,
    inv_mul_cancel₀ h.1.ne', one_smul]
  exact Ring.mul_inverse_cancel _
    (Units.oneSub _ (by linarith [norm_two_smul_slow_le_half h])).isUnit

/-- Right-inverse identity `(D_ε - D₀)⁻¹ * (D_ε - D₀) = 1`. -/
theorem riccatiInvDiff_mul_sub {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    riccatiInvDiff p ε * (riccatiFastOp p ε - riccatiSlowOp p ε) = 1 := by
  rw [fast_sub_slow_eq h, riccatiInvDiff_eq h, smul_mul_smul_comm,
    mul_inv_cancel₀ h.1.ne', one_smul]
  exact Ring.inverse_mul_cancel _
    (Units.oneSub _ (by linarith [norm_two_smul_slow_le_half h])).isUnit

/-- Operator norm bound `‖(D_ε - D₀)⁻¹‖ ≤ 2 * ε`. -/
theorem norm_riccatiInvDiff_le {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ‖riccatiInvDiff p ε‖ ≤ 2 * ε := by
  rw [riccatiInvDiff_eq h, norm_smul, Real.norm_of_nonneg h.1.le]
  exact (mul_le_mul_of_nonneg_left (norm_inv_one_sub_le (norm_two_smul_slow_le_half h))
    h.1.le).trans_eq (by ring)

/-- First-order expansion `‖(D_ε - D₀)⁻¹ - ε • I‖ ≤ 4 * ε² * ‖D₀‖`. -/
theorem norm_riccatiInvDiff_sub_smul_one_le {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ‖riccatiInvDiff p ε - ε • (1 : State →L[ℝ] State)‖ ≤ 4 * ε ^ 2 * ‖riccatiSlowOp p ε‖ := by
  rw [riccatiInvDiff_eq h, ← smul_sub, norm_smul, Real.norm_of_nonneg h.1.le]
  have h1 := norm_inv_one_sub_sub_one_le (norm_two_smul_slow_le_half h)
  rw [norm_smul, Real.norm_of_nonneg (by linarith [h.1])] at h1
  exact (mul_le_mul_of_nonneg_left h1 h.1.le).trans_eq (by ring)

lemma commute_riccatiInvDiff_slowOp {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    Commute (riccatiInvDiff p ε) (riccatiSlowOp p ε) := by
  rw [riccatiInvDiff_eq h]
  exact Commute.smul_left (commute_inv_one_sub (norm_two_smul_slow_le_half h)
    (Commute.smul_right (Commute.refl _) _)).symm _

lemma commute_riccatiInvDiff_fastOp {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    Commute (riccatiInvDiff p ε) (riccatiFastOp p ε) :=
  Commute.sub_right (Commute.smul_right (Commute.one_right _) _) (commute_riccatiInvDiff_slowOp h)

/-! ### Part 2: Augmented Block Fundamental Matrix `D₁₁..D₂₂` & Lemma 3.5 -/

private lemma norm_exp_op_le (X : State →L[ℝ] State) :
    ‖NormedSpace.exp X‖ ≤ Real.exp ‖X‖ := by
  let +nondep : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  exact TauCeti.norm_exp_le_exp_norm ContinuousLinearMap.norm_id_le X

private lemma norm_exp_sub_one_le (X : State →L[ℝ] State) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ * Real.exp ‖X‖ := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ ↦ NormedSpace.exp (s • X))
    (fun s _ ↦ (hasDerivAt_exp_smul_const' X s).hasDerivWithinAt)
    (fun s hs ↦ (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_exp_op_le _).trans
      (Real.exp_le_exp.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg X) hs.2))) (norm_nonneg X)))
    (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  rwa [one_smul, zero_smul, NormedSpace.exp_zero, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at
    hmv

private lemma norm_exp_neg_fast_le {p : Params} {ε s : ℝ}
    (h : IsRiccatiSmall p ε) (hs : 0 ≤ s) :
    ‖NormedSpace.exp (-s • riccatiFastOp p ε)‖ ≤ Real.exp (-s / (2 * ε)) := by
  let +nondep : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  have heq : -s • riccatiFastOp p ε =
      (-s * ε⁻¹) • (1 : State →L[ℝ] State) + s • riccatiSlowOp p ε := by
    rw [riccatiFastOp_def, neg_smul, smul_sub, smul_smul, neg_mul]; module
  rw [heq, NormedSpace.exp_add_of_commute (((Commute.one_left _).smul_left _).smul_right _),
    NormedSpace.exp_real_smul_one, smul_mul_assoc, one_mul, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hb : 0 ≤ ‖eqJacobianCLM p‖ := norm_nonneg _
  have h1 : ε * (‖eqJacobianCLM p‖ + 1) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (by nlinarith) h.1.le).trans h.2
  have hεB1 : ‖eqJacobianCLM p‖ + 1 ≤ (2 * ε)⁻¹ := by
    rw [← one_div, le_div_iff₀ (by linarith [h.1])]; nlinarith
  have hexp2 : ‖NormedSpace.exp (s • riccatiSlowOp p ε)‖ ≤ Real.exp (s * (2 * ε)⁻¹) :=
    (norm_exp_op_le _).trans (Real.exp_le_exp.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left ((norm_riccatiSlowOp_le h).trans hεB1) hs))
  refine (mul_le_mul_of_nonneg_left hexp2 (Real.exp_nonneg _)).trans
    ((Real.exp_add _ _).symm.trans_le (Real.exp_le_exp.mpr (by
      have : -s / (2 * ε) = -s * ε⁻¹ + s * (2 * ε)⁻¹ := by field_simp [h.1.ne']; ring
      linarith)))

private lemma norm_exp_neg_fast_le_one {p : Params} {ε s : ℝ}
    (h : IsRiccatiSmall p ε) (hs : 0 ≤ s) : ‖NormedSpace.exp (-s • riccatiFastOp p ε)‖ ≤ 1 :=
  (norm_exp_neg_fast_le h hs).trans
    (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [h.1])))

private lemma norm_exp_neg_L_fast_le {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ‖NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤ (2 / p.L) * ε := by
  refine (norm_exp_neg_fast_le h p.L_nonneg).trans ?_
  have hexp : 1 + p.L / (2 * ε) ≤ Real.exp (p.L / (2 * ε)) := by
    linarith [Real.add_one_le_exp (p.L / (2 * ε))]
  rw [show -p.L / (2 * ε) = -(p.L / (2 * ε)) by ring, Real.exp_neg,
    inv_le_comm₀ (Real.exp_pos _) (mul_pos (div_pos zero_lt_two p.hL) h.1),
    show ((2 / p.L) * ε)⁻¹ = p.L / (2 * ε) by field_simp [h.1.ne', p.hL.ne']]
  linarith

private lemma exp_slow_factor {p : Params} {ε t : ℝ} (h : IsRiccatiSmall p ε) :
    NormedSpace.exp (t • riccatiSlowOp p ε) =
      NormedSpace.exp (t • eqJacobianCLM p) *
        NormedSpace.exp (t • (riccatiSlowOp p ε - eqJacobianCLM p)) := by
  let +nondep : NormedAlgebra ℚ (State →L[ℝ] State) := .restrictScalars ℚ ℝ (State →L[ℝ] State)
  have heq : t • riccatiSlowOp p ε =
      t • eqJacobianCLM p + t • (riccatiSlowOp p ε - eqJacobianCLM p) := by
    rw [← smul_add, add_sub_cancel]
  rw [heq, NormedSpace.exp_add_of_commute
    ((((commute_riccatiSlowOp_eqJacobianCLM h).symm.sub_right (Commute.refl _)).smul_left
      t).smul_right t)]

private lemma norm_exp_slow_sub_exp_B_le {p : Params} {ε t : ℝ} (h : IsRiccatiSmall p ε)
    (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • riccatiSlowOp p ε) - NormedSpace.exp (t • eqJacobianCLM p)‖ ≤
      ‖NormedSpace.exp (t • eqJacobianCLM p)‖ *
        (2 * ε * ‖eqJacobianCLM p‖ ^ 2 * t * Real.exp (2 * ε * ‖eqJacobianCLM p‖ ^ 2 * t)) := by
  rw [exp_slow_factor h, ← mul_sub_one]
  have hnorm : ‖t • (riccatiSlowOp p ε - eqJacobianCLM p)‖ ≤
      2 * ε * ‖eqJacobianCLM p‖ ^ 2 * t := by
    rw [norm_smul, Real.norm_of_nonneg ht, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_riccatiSlowOp_sub_le h) ht
  have hnn : 0 ≤ 2 * ε * ‖eqJacobianCLM p‖ ^ 2 * t := by have := h.1; positivity
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_exp_sub_one_le _).trans (mul_le_mul hnorm (Real.exp_le_exp.mpr hnorm)
      (Real.exp_nonneg _) hnn)) (norm_nonneg _))

private lemma norm_exp_slow_le {p : Params} {ε t : ℝ} (h : IsRiccatiSmall p ε) (ht : 0 ≤ t) :
    ‖NormedSpace.exp (t • riccatiSlowOp p ε)‖ ≤
      ‖NormedSpace.exp (t • eqJacobianCLM p)‖ * Real.exp (2 * ε * ‖eqJacobianCLM p‖ ^ 2 * t) := by
  rw [exp_slow_factor h]
  refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_exp_op_le _).trans
    (Real.exp_le_exp.mpr ?_)) (norm_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg ht, mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_riccatiSlowOp_sub_le h) ht

/-- `(1, 1)` block of `exp(x • 𝔹)`. -/
noncomputable def blockFundD11 (p : Params) (ε x : ℝ) : State →L[ℝ] State :=
  riccatiInvDiff p ε * (riccatiFastOp p ε * NormedSpace.exp (x • riccatiSlowOp p ε) -
    riccatiSlowOp p ε * NormedSpace.exp (x • riccatiFastOp p ε))

/-- `(1, 2)` block of `exp(x • 𝔹)`. -/
noncomputable def blockFundD12 (p : Params) (ε x : ℝ) : State →L[ℝ] State :=
  riccatiInvDiff p ε *
    (NormedSpace.exp (x • riccatiFastOp p ε) - NormedSpace.exp (x • riccatiSlowOp p ε))

/-- `(2, 1)` block of `exp(x • 𝔹)`. -/
noncomputable def blockFundD21 (p : Params) (ε x : ℝ) : State →L[ℝ] State :=
  riccatiInvDiff p ε * (riccatiFastOp p ε * riccatiSlowOp p ε *
    (NormedSpace.exp (x • riccatiSlowOp p ε) - NormedSpace.exp (x • riccatiFastOp p ε)))

/-- `(2, 2)` block of `exp(x • 𝔹)`. -/
noncomputable def blockFundD22 (p : Params) (ε x : ℝ) : State →L[ℝ] State :=
  riccatiInvDiff p ε * (riccatiFastOp p ε * NormedSpace.exp (x • riccatiFastOp p ε) -
    riccatiSlowOp p ε * NormedSpace.exp (x • riccatiSlowOp p ε))

lemma blockFundD11_def (p : Params) (ε x : ℝ) :
    blockFundD11 p ε x = riccatiInvDiff p ε *
      (riccatiFastOp p ε * NormedSpace.exp (x • riccatiSlowOp p ε) -
        riccatiSlowOp p ε * NormedSpace.exp (x • riccatiFastOp p ε)) := rfl

lemma blockFundD12_def (p : Params) (ε x : ℝ) :
    blockFundD12 p ε x = riccatiInvDiff p ε *
      (NormedSpace.exp (x • riccatiFastOp p ε) - NormedSpace.exp (x • riccatiSlowOp p ε)) := rfl

lemma blockFundD21_def (p : Params) (ε x : ℝ) :
    blockFundD21 p ε x = riccatiInvDiff p ε * (riccatiFastOp p ε * riccatiSlowOp p ε *
      (NormedSpace.exp (x • riccatiSlowOp p ε) - NormedSpace.exp (x • riccatiFastOp p ε))) := rfl

lemma blockFundD22_def (p : Params) (ε x : ℝ) :
    blockFundD22 p ε x = riccatiInvDiff p ε *
      (riccatiFastOp p ε * NormedSpace.exp (x • riccatiFastOp p ε) -
        riccatiSlowOp p ε * NormedSpace.exp (x • riccatiSlowOp p ε)) := rfl

lemma blockFundD11_zero {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    blockFundD11 p ε 0 = 1 := by
  simp only [blockFundD11_def, zero_smul, NormedSpace.exp_zero, mul_one]
  exact riccatiInvDiff_mul_sub h

lemma blockFundD12_zero (p : Params) (ε : ℝ) : blockFundD12 p ε 0 = 0 := by simp [blockFundD12_def]
lemma blockFundD21_zero (p : Params) (ε : ℝ) : blockFundD21 p ε 0 = 0 := by simp [blockFundD21_def]

lemma blockFundD22_zero {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    blockFundD22 p ε 0 = 1 := by
  simp only [blockFundD22_def, zero_smul, NormedSpace.exp_zero, mul_one]
  exact riccatiInvDiff_mul_sub h

private noncomputable def blockFundD21Deriv (p : Params) (ε x : ℝ) : State →L[ℝ] State :=
  riccatiInvDiff p ε * (riccatiFastOp p ε * riccatiSlowOp p ε *
    (riccatiSlowOp p ε * NormedSpace.exp (x • riccatiSlowOp p ε) -
      riccatiFastOp p ε * NormedSpace.exp (x • riccatiFastOp p ε)))

private noncomputable def blockFundD22Deriv (p : Params) (ε x : ℝ) : State →L[ℝ] State :=
  riccatiInvDiff p ε *
    (riccatiFastOp p ε * (riccatiFastOp p ε * NormedSpace.exp (x • riccatiFastOp p ε)) -
      riccatiSlowOp p ε * (riccatiSlowOp p ε * NormedSpace.exp (x • riccatiSlowOp p ε)))

private lemma hasDerivAt_blockFundD11 (p : Params) (ε x : ℝ) :
    HasDerivAt (blockFundD11 p ε) (blockFundD21 p ε x) x := by
  refine (((hasDerivAt_exp_smul_const' (riccatiSlowOp p ε) x).const_mul (riccatiFastOp p ε)).sub
    ((hasDerivAt_exp_smul_const' (riccatiFastOp p ε) x).const_mul (riccatiSlowOp p ε))).const_mul
    (riccatiInvDiff p ε) |>.congr_deriv ?_
  rw [blockFundD21_def]; simp only [← mul_assoc, mul_sub]
  rw [mul_assoc (riccatiInvDiff p ε) (riccatiSlowOp p ε),
    (commute_riccatiSlowOp_riccatiFastOp p ε).eq]
  simp only [← mul_assoc]

private lemma hasDerivAt_blockFundD12 (p : Params) (ε x : ℝ) :
    HasDerivAt (blockFundD12 p ε) (blockFundD22 p ε x) x :=
  ((hasDerivAt_exp_smul_const' (riccatiFastOp p ε) x).sub
    (hasDerivAt_exp_smul_const' (riccatiSlowOp p ε) x)).const_mul (riccatiInvDiff p ε)

private lemma hasDerivAt_blockFundD21 (p : Params) (ε x : ℝ) :
    HasDerivAt (blockFundD21 p ε) (blockFundD21Deriv p ε x) x :=
  (((hasDerivAt_exp_smul_const' (riccatiSlowOp p ε) x).sub
    (hasDerivAt_exp_smul_const' (riccatiFastOp p ε) x)).const_mul
      (riccatiFastOp p ε * riccatiSlowOp p ε)).const_mul (riccatiInvDiff p ε)

private lemma hasDerivAt_blockFundD22 (p : Params) (ε x : ℝ) :
    HasDerivAt (blockFundD22 p ε) (blockFundD22Deriv p ε x) x :=
  (((hasDerivAt_exp_smul_const' (riccatiFastOp p ε) x).const_mul (riccatiFastOp p ε)).sub
    ((hasDerivAt_exp_smul_const' (riccatiSlowOp p ε) x).const_mul (riccatiSlowOp p ε))).const_mul
    (riccatiInvDiff p ε)

private lemma riccati_block_ode_ids {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ε • (riccatiFastOp p ε * riccatiSlowOp p ε) = eqJacobianCLM p ∧
    (1 : State →L[ℝ] State) - ε • riccatiSlowOp p ε = ε • riccatiFastOp p ε ∧
    (1 : State →L[ℝ] State) - ε • riccatiFastOp p ε = ε • riccatiSlowOp p ε ∧
    riccatiInvDiff p ε * eqJacobianCLM p = eqJacobianCLM p * riccatiInvDiff p ε := by
  have hp : ε • (riccatiFastOp p ε * riccatiSlowOp p ε) = eqJacobianCLM p := by
    rw [(commute_riccatiSlowOp_riccatiFastOp p ε).symm.eq, riccatiSlowOp_mul_riccatiFastOp h,
      smul_smul, mul_inv_cancel₀ h.1.ne', one_smul]
  have h1 : (1 : State →L[ℝ] State) - ε • riccatiSlowOp p ε = ε • riccatiFastOp p ε := by
    rw [riccatiFastOp_def, smul_sub, smul_smul, mul_inv_cancel₀ h.1.ne', one_smul]
  refine ⟨hp, h1, sub_eq_iff_eq_add.mpr (by rw [← h1]; abel), ?_⟩
  have hB : eqJacobianCLM p = ε • (riccatiSlowOp p ε * riccatiFastOp p ε) := by
    rw [riccatiSlowOp_mul_riccatiFastOp h, smul_smul, mul_inv_cancel₀ h.1.ne', one_smul]
  rw [hB, mul_smul_comm, smul_mul_assoc, ← mul_assoc, (commute_riccatiInvDiff_slowOp h).eq,
    mul_assoc, (commute_riccatiInvDiff_fastOp h).eq, ← mul_assoc]

private lemma blockFundD21_ode {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) (x : ℝ) :
    -(ε • blockFundD21Deriv p ε x) + blockFundD21 p ε x = eqJacobianCLM p * blockFundD11 p ε x := by
  obtain ⟨hp, h1, h2, hcomm⟩ := riccati_block_ode_ids h
  rw [blockFundD21Deriv, blockFundD21_def, blockFundD11_def]
  set D0 := riccatiSlowOp p ε; set De := riccatiFastOp p ε
  set E0 := NormedSpace.exp (x • D0); set Ee := NormedSpace.exp (x • De)
  set Inv := riccatiInvDiff p ε
  have ha : -(ε • (Inv * (De * D0 * (D0 * E0 - De * Ee)))) + Inv * (De * D0 * (E0 - Ee)) =
      Inv * ((De * D0) * (((1 : State →L[ℝ] State) - ε • D0) * E0 -
        ((1 : State →L[ℝ] State) - ε • De) * Ee)) := by
    simp only [mul_sub, sub_mul, one_mul, mul_smul_comm, smul_mul_assoc]; module
  have hb : Inv * ((De * D0) * ((ε • De) * E0 - (ε • D0) * Ee)) =
      Inv * ((ε • (De * D0)) * (De * E0 - D0 * Ee)) := by
    simp only [smul_mul_assoc, mul_smul_comm, mul_sub, mul_assoc]
  rw [ha, h1, h2, hb, hp, ← mul_assoc, hcomm, mul_assoc]

private lemma blockFundD22_ode {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) (x : ℝ) :
    -(ε • blockFundD22Deriv p ε x) + blockFundD22 p ε x = eqJacobianCLM p * blockFundD12 p ε x := by
  obtain ⟨hp, h1, h2, hcomm⟩ := riccati_block_ode_ids h
  have hcD := (commute_riccatiSlowOp_riccatiFastOp p ε).eq
  rw [blockFundD22Deriv, blockFundD22_def, blockFundD12_def]
  set D0 := riccatiSlowOp p ε; set De := riccatiFastOp p ε
  set E0 := NormedSpace.exp (x • D0); set Ee := NormedSpace.exp (x • De)
  set Inv := riccatiInvDiff p ε
  have ha : -(ε • (Inv * (De * (De * Ee) - D0 * (D0 * E0)))) + Inv * (De * Ee - D0 * E0) =
      Inv * (De * ((1 : State →L[ℝ] State) - ε • De) * Ee -
        D0 * ((1 : State →L[ℝ] State) - ε • D0) * E0) := by
    simp only [mul_sub, sub_mul, mul_one, mul_smul_comm, smul_mul_assoc, mul_assoc]; module
  have hb : Inv * (De * (ε • D0) * Ee - D0 * (ε • De) * E0) =
      Inv * ((ε • (De * D0)) * (Ee - E0)) := by
    simp only [mul_smul_comm, smul_mul_assoc, mul_sub, mul_assoc, hcD]
  rw [ha, h2, h1, hb, hp, ← mul_assoc, hcomm, mul_assoc]

private lemma invDiff_mul_fastOp {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    riccatiInvDiff p ε * riccatiFastOp p ε = 1 + riccatiInvDiff p ε * riccatiSlowOp p ε :=
  eq_add_of_sub_eq (by simpa [mul_sub] using riccatiInvDiff_mul_sub h)

/-- Boundary-layer remainder in `(1 - D₂₂(L)) exp(-L D_ε) = -(1 - boundaryLayerError p ε)`. -/
noncomputable def boundaryLayerError (p : Params) (ε : ℝ) : State →L[ℝ] State :=
  NormedSpace.exp (-p.L • riccatiFastOp p ε) - riccatiInvDiff p ε * riccatiSlowOp p ε +
    riccatiInvDiff p ε * riccatiSlowOp p ε *
      NormedSpace.exp (p.L • riccatiSlowOp p ε) * NormedSpace.exp (-p.L • riccatiFastOp p ε)

lemma boundaryLayerError_def (p : Params) (ε : ℝ) :
    boundaryLayerError p ε =
      NormedSpace.exp (-p.L • riccatiFastOp p ε) - riccatiInvDiff p ε * riccatiSlowOp p ε +
        riccatiInvDiff p ε * riccatiSlowOp p ε *
          NormedSpace.exp (p.L • riccatiSlowOp p ε) *
          NormedSpace.exp (-p.L • riccatiFastOp p ε) := rfl

private lemma one_sub_D22L_mul_Eneg {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    (1 - blockFundD22 p ε p.L) * NormedSpace.exp (-p.L • riccatiFastOp p ε) =
      -(1 - boundaryLayerError p ε) := by
  rw [blockFundD22_def, boundaryLayerError_def]
  have hexp : NormedSpace.exp (p.L • riccatiFastOp p ε) *
      NormedSpace.exp (-p.L • riccatiFastOp p ε) = 1 := by
    rw [← NormedSpace.exp_add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  set E_neg := NormedSpace.exp (-p.L • riccatiFastOp p ε)
  set K := riccatiInvDiff p ε * riccatiSlowOp p ε
  have h1 : (1 - (riccatiInvDiff p ε * (riccatiFastOp p ε *
      NormedSpace.exp (p.L • riccatiFastOp p ε) -
        riccatiSlowOp p ε * NormedSpace.exp (p.L • riccatiSlowOp p ε)))) * E_neg =
      E_neg - ((1 + K) * (NormedSpace.exp (p.L • riccatiFastOp p ε) * E_neg) -
        K * NormedSpace.exp (p.L • riccatiSlowOp p ε) * E_neg) := by
    simp only [sub_mul, one_mul, mul_sub, mul_assoc, K]
    rw [← mul_assoc (riccatiInvDiff p ε) (riccatiFastOp p ε), invDiff_mul_fastOp h]
  rw [h1, hexp]; simp only [mul_one, K]; module

/-- Inverse `(I - D₂₂(L))⁻¹` appearing in `Φ(x)` and `[Sg](x)`. -/
noncomputable def invOneSubD22L (p : Params) (ε : ℝ) : State →L[ℝ] State :=
  Ring.inverse (1 - blockFundD22 p ε p.L)

lemma invOneSubD22L_def (p : Params) (ε : ℝ) :
    invOneSubD22L p ε = Ring.inverse (1 - blockFundD22 p ε p.L) := rfl

private lemma Eneg_comm_err_and_D22L {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    let E_neg := NormedSpace.exp (-p.L • riccatiFastOp p ε)
    Commute E_neg (boundaryLayerError p ε) ∧
    E_neg * (1 - blockFundD22 p ε p.L) = (1 - blockFundD22 p ε p.L) * E_neg := by
  have hc1 : Commute (NormedSpace.exp (-p.L • riccatiFastOp p ε)) (riccatiInvDiff p ε) :=
    ((commute_riccatiInvDiff_fastOp h).smul_right (-p.L)).exp_right.symm
  have hc2 : Commute (NormedSpace.exp (-p.L • riccatiFastOp p ε)) (riccatiFastOp p ε) :=
    ((Commute.refl _).smul_left (-p.L)).exp_left
  have hc3 : Commute (NormedSpace.exp (-p.L • riccatiFastOp p ε)) (riccatiSlowOp p ε) :=
    (((commute_riccatiSlowOp_riccatiFastOp p ε).symm).smul_left (-p.L)).exp_left
  have hc4 : Commute (NormedSpace.exp (-p.L • riccatiFastOp p ε))
      (NormedSpace.exp (p.L • riccatiFastOp p ε)) := (hc2.smul_right p.L).exp_right
  have hc5 : Commute (NormedSpace.exp (-p.L • riccatiFastOp p ε))
      (NormedSpace.exp (p.L • riccatiSlowOp p ε)) := (hc3.smul_right p.L).exp_right
  refine ⟨?_, ?_⟩
  · rw [boundaryLayerError_def]
    exact ((Commute.refl _).sub_right (hc1.mul_right hc3)).add_right
      (((hc1.mul_right hc3).mul_right hc5).mul_right (Commute.refl _))
  · rw [blockFundD22_def]
    exact ((Commute.one_right _).sub_right
      (hc1.mul_right ((hc2.mul_right hc4).sub_right (hc3.mul_right hc5)))).eq

lemma invOneSubD22L_inv_props {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε)
    (herr : ‖boundaryLayerError p ε‖ ≤ 1 / 2) :
    invOneSubD22L p ε =
      -(NormedSpace.exp (-p.L • riccatiFastOp p ε) * Ring.inverse (1 - boundaryLayerError p ε)) ∧
    (1 - blockFundD22 p ε p.L) * invOneSubD22L p ε = 1 ∧
    invOneSubD22L p ε * (1 - blockFundD22 p ε p.L) = 1 := by
  obtain ⟨hc_err, hcomm⟩ := Eneg_comm_err_and_D22L h
  have hiu : IsUnit (1 - boundaryLayerError p ε) := (Units.oneSub _ (by linarith)).isUnit
  have hm1 : (1 - boundaryLayerError p ε) * Ring.inverse (1 - boundaryLayerError p ε) = 1 :=
    Ring.mul_inverse_cancel _ hiu
  have hm2 : Ring.inverse (1 - boundaryLayerError p ε) * (1 - boundaryLayerError p ε) = 1 :=
    Ring.inverse_mul_cancel _ hiu
  have hcw := commute_inv_one_sub herr hc_err
  have hp1 : (1 - blockFundD22 p ε p.L) *
      (-(NormedSpace.exp (-p.L • riccatiFastOp p ε) *
        Ring.inverse (1 - boundaryLayerError p ε))) = 1 := by
    rw [mul_neg, ← mul_assoc, one_sub_D22L_mul_Eneg h, neg_mul, neg_neg]; exact hm1
  have hp2 : (-(NormedSpace.exp (-p.L • riccatiFastOp p ε) *
      Ring.inverse (1 - boundaryLayerError p ε))) * (1 - blockFundD22 p ε p.L) = 1 := by
    rw [hcw.eq, neg_mul, mul_assoc, hcomm, one_sub_D22L_mul_Eneg h, mul_neg, neg_neg]; exact hm2
  let u : (State →L[ℝ] State)ˣ := ⟨1 - blockFundD22 p ε p.L,
    -(NormedSpace.exp (-p.L • riccatiFastOp p ε) * Ring.inverse (1 - boundaryLayerError p ε)),
    hp1, hp2⟩
  have heq : invOneSubD22L p ε =
      -(NormedSpace.exp (-p.L • riccatiFastOp p ε) *
        Ring.inverse (1 - boundaryLayerError p ε)) := by
    rw [invOneSubD22L_def]; change Ring.inverse (u : State →L[ℝ] State) = (↑u⁻¹ : State →L[ℝ] State)
    rw [Ring.inverse_unit]
  exact ⟨heq, heq ▸ hp1, heq ▸ hp2⟩

private lemma exists_small_eps_bounds (p : Params) :
    ∃ ε₁ M₀ K_err : ℝ, 0 < ε₁ ∧ 1 ≤ M₀ ∧ 0 < K_err ∧ IsRiccatiSmall p ε₁ ∧
      (∀ ε, 0 < ε → ε ≤ ε₁ →
        ε ≤ 1 ∧ ‖boundaryLayerError p ε‖ ≤ K_err * ε ∧ ‖boundaryLayerError p ε‖ ≤ 1 / 2 ∧
        ∀ t ∈ Icc (0 : ℝ) p.L,
          ‖NormedSpace.exp (t • riccatiSlowOp p ε)‖ ≤ M₀ ∧
          ‖NormedSpace.exp (t • eqJacobianCLM p)‖ ≤ M₀) := by
  obtain ⟨M, ρ, hM, hρ, hdecay⟩ := eqJacobian_exp_decay p
  set b := ‖eqJacobianCLM p‖
  set M₀ := M * Real.exp (2 * b ^ 2 * p.L) + 1
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hM₀ : 1 ≤ M₀ := by
    have : 0 ≤ M * Real.exp (2 * b ^ 2 * p.L) := mul_nonneg hM.le (Real.exp_nonneg _)
    dsimp only [M₀]; linarith
  set K_err := (4 / p.L) * (1 + 2 * (b + 1) * M₀) + 2 * (b + 1) * (1 + M₀)
  have hK_pos : 0 < K_err := by
    have : 0 < 4 / p.L := div_pos (by norm_num) p.hL
    have : 0 < 1 + 2 * (b + 1) * M₀ := by positivity
    have : 0 < 2 * (b + 1) * (1 + M₀) := by positivity
    dsimp only [K_err]; positivity
  set ε₁ := min (min (1 / (4 * (b + 1) ^ 2)) 1) (1 / (2 * K_err))
  have hε₁_pos : 0 < ε₁ := by
    have : 0 < 1 / (4 * (b + 1) ^ 2) := by positivity
    have : 0 < 1 / (2 * K_err) := by positivity
    dsimp only [ε₁]; positivity
  have hε₁_ric : IsRiccatiSmall p ε₁ := ⟨hε₁_pos, by
    have hle1 : ε₁ ≤ 1 / (4 * (b + 1) ^ 2) := (min_le_left _ _).trans (min_le_left _ _)
    calc ε₁ * (b + 1) ^ 2 ≤ (1 / (4 * (b + 1) ^ 2)) * (b + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hle1 (sq_nonneg _)
      _ = 1 / 4 := by field_simp [(by positivity : b + 1 ≠ 0)]⟩
  refine ⟨ε₁, M₀, K_err, hε₁_pos, hM₀, hK_pos, hε₁_ric, fun ε hε hεle ↦ ?_⟩
  have hric := isRiccatiSmall_mono hε₁_ric hε hεle
  have hε1 : ε ≤ 1 := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hslow_b : ∀ t ∈ Icc (0 : ℝ) p.L,
      ‖NormedSpace.exp (t • riccatiSlowOp p ε)‖ ≤ M₀ ∧
      ‖NormedSpace.exp (t • eqJacobianCLM p)‖ ≤ M₀ := fun t ht ↦ by
    have h2 : ‖NormedSpace.exp (t • eqJacobianCLM p)‖ ≤ M :=
      (hdecay t ht.1).trans (mul_le_of_le_one_right hM.le
        (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))
    have h2' : ‖NormedSpace.exp (t • eqJacobianCLM p)‖ ≤ M₀ := by
      have := le_mul_of_one_le_right hM.le (Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two
        (sq_nonneg b)) p.L_nonneg))
      dsimp only [M₀]; linarith
    have h3 : Real.exp (2 * ε * b ^ 2 * t) ≤ Real.exp (2 * b ^ 2 * p.L) := Real.exp_le_exp.mpr
      (mul_le_mul (by have := mul_le_of_le_one_right (mul_nonneg zero_le_two (sq_nonneg b)) hε1
                      linarith) ht.2 ht.1 (mul_nonneg zero_le_two (sq_nonneg b)))
    exact ⟨(norm_exp_slow_le hric ht.1).trans ((mul_le_mul h2 h3 (Real.exp_nonneg _) hM.le).trans
      (by dsimp only [M₀]; linarith)), h2'⟩
  have hK_norm : ‖riccatiInvDiff p ε * riccatiSlowOp p ε‖ ≤ 2 * (b + 1) * ε :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_riccatiInvDiff_le hric) (norm_riccatiSlowOp_le hric)
      (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have hterm3 : ‖riccatiInvDiff p ε * riccatiSlowOp p ε *
      NormedSpace.exp (p.L • riccatiSlowOp p ε) * NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤
      2 * (b + 1) * M₀ * ε :=
    (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hK_norm
      (hslow_b p.L (right_mem_Icc.mpr p.L_nonneg)).1 (norm_nonneg _) (by positivity)))
      (norm_exp_neg_fast_le_one hric p.L_nonneg) (norm_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hε.le)
        (zero_le_one.trans hM₀))).trans_eq (by ring))
  have htri : ‖boundaryLayerError p ε‖ ≤ K_err * ε := by
    rw [boundaryLayerError_def]
    have h1 := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_exp_neg_L_fast_le hric) hK_norm)) hterm3)
    have h4 : 0 ≤ (4 / p.L) * (2 * (b + 1) * M₀) * ε :=
      mul_nonneg (mul_nonneg (div_pos (by norm_num) p.hL).le (by positivity)) hε.le
    have h24 : (2 / p.L) * ε ≤ (4 / p.L) * ε :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) p.L_nonneg) hε.le
    have hk_eq : K_err * ε =
        (4 / p.L) * ε + (4 / p.L) * (2 * (b + 1) * M₀) * ε +
          (2 * (b + 1) * ε + 2 * (b + 1) * M₀ * ε) := by dsimp only [K_err]; ring
    linarith
  have hεK : K_err * ε ≤ 1 / 2 := by
    calc K_err * ε ≤ K_err * (1 / (2 * K_err)) :=
          mul_le_mul_of_nonneg_left (hεle.trans (min_le_right _ _)) hK_pos.le
      _ = 1 / 2 := by field_simp [hK_pos.ne']
  exact ⟨hε1, htri, htri.trans hεK, hslow_b⟩

/-- Boundary-adjusted homogeneous fundamental matrix
`Φ(x) = D₁₁(x) + D₁₂(x) (I - D₂₂(L))⁻¹ D₂₁(L)`. -/
noncomputable def ellipticHomFundMat (p : Params) (ε x : ℝ) : State →L[ℝ] State :=
  blockFundD11 p ε x + blockFundD12 p ε x * invOneSubD22L p ε * blockFundD21 p ε p.L

lemma ellipticHomFundMat_def (p : Params) (ε x : ℝ) :
    ellipticHomFundMat p ε x =
      blockFundD11 p ε x + blockFundD12 p ε x * invOneSubD22L p ε * blockFundD21 p ε p.L := rfl

lemma ellipticHomFundMat_zero {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) :
    ellipticHomFundMat p ε 0 = 1 := by
  simp [ellipticHomFundMat_def, blockFundD11_zero h, blockFundD12_zero]

private noncomputable def ellipticHomFundMatDeriv (p : Params) (ε x : ℝ) : State →L[ℝ] State :=
  blockFundD21 p ε x + blockFundD22 p ε x * invOneSubD22L p ε * blockFundD21 p ε p.L

private noncomputable def ellipticHomFundMatSecondDeriv (p : Params) (ε x : ℝ) :
    State →L[ℝ] State :=
  blockFundD21Deriv p ε x + blockFundD22Deriv p ε x * invOneSubD22L p ε * blockFundD21 p ε p.L

private lemma hasDerivAt_ellipticHomFundMat (p : Params) (ε x : ℝ) :
    HasDerivAt (ellipticHomFundMat p ε) (ellipticHomFundMatDeriv p ε x) x :=
  (hasDerivAt_blockFundD11 p ε x).add
    (((hasDerivAt_blockFundD12 p ε x).mul_const (invOneSubD22L p ε)).mul_const
      (blockFundD21 p ε p.L))

private lemma hasDerivAt_ellipticHomFundMatDeriv (p : Params) (ε x : ℝ) :
    HasDerivAt (ellipticHomFundMatDeriv p ε) (ellipticHomFundMatSecondDeriv p ε x) x :=
  (hasDerivAt_blockFundD21 p ε x).add
    (((hasDerivAt_blockFundD22 p ε x).mul_const (invOneSubD22L p ε)).mul_const
      (blockFundD21 p ε p.L))

/-- `Φ(x) u₀` solves `-ε u'' + u' = B u` with `u(0) = u₀` and `u'(L) = u'(0)`. -/
theorem ellipticHomFundMat_solves_ode {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε)
    (herr : ‖boundaryLayerError p ε‖ ≤ 1 / 2) (u₀ : State) :
    let u : ℝ → State := fun x ↦ ellipticHomFundMat p ε x u₀
    (∀ x : ℝ, HasDerivAt u (deriv u x) x ∧ HasDerivAt (deriv u) (deriv (deriv u) x) x) ∧
    (∀ x : ℝ, -(ε • deriv (deriv u) x) + deriv u x = eqJacobianCLM p (u x)) ∧
    u 0 = u₀ ∧ deriv u p.L = deriv u 0 := by
  intro u
  have hd1 : ∀ x : ℝ, HasDerivAt u (ellipticHomFundMatDeriv p ε x u₀) x := fun x ↦ by
    simpa using (hasDerivAt_ellipticHomFundMat p ε x).clm_apply (hasDerivAt_const x u₀)
  have hderiv1 : ∀ x : ℝ, deriv u x = ellipticHomFundMatDeriv p ε x u₀ := fun x ↦ (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (deriv u) (ellipticHomFundMatSecondDeriv p ε x u₀) x :=
    fun x ↦ by
      rw [show deriv u = fun y ↦ ellipticHomFundMatDeriv p ε y u₀ from funext hderiv1]
      simpa using (hasDerivAt_ellipticHomFundMatDeriv p ε x).clm_apply (hasDerivAt_const x u₀)
  have hderiv2 : ∀ x : ℝ, deriv (deriv u) x = ellipticHomFundMatSecondDeriv p ε x u₀ :=
    fun x ↦ (hd2 x).deriv
  refine ⟨fun x ↦ ⟨hderiv1 x ▸ hd1 x, hderiv2 x ▸ hd2 x⟩, fun x ↦ ?_, ?_, ?_⟩
  · rw [hderiv1 x, hderiv2 x]
    dsimp only [u, ellipticHomFundMat, ellipticHomFundMatDeriv, ellipticHomFundMatSecondDeriv]
    have h1 := congrArg (fun T : State →L[ℝ] State ↦ T u₀) (blockFundD21_ode h x)
    have h2 := congrArg (fun T : State →L[ℝ] State ↦
      T (invOneSubD22L p ε (blockFundD21 p ε p.L u₀))) (blockFundD22_ode h x)
    change -(ε • blockFundD21Deriv p ε x u₀) + blockFundD21 p ε x u₀ =
      eqJacobianCLM p (blockFundD11 p ε x u₀) at h1
    change -(ε • blockFundD22Deriv p ε x (invOneSubD22L p ε (blockFundD21 p ε p.L u₀))) +
      blockFundD22 p ε x (invOneSubD22L p ε (blockFundD21 p ε p.L u₀)) =
      eqJacobianCLM p (blockFundD12 p ε x (invOneSubD22L p ε (blockFundD21 p ε p.L u₀))) at h2
    change -(ε • (blockFundD21Deriv p ε x u₀ +
        blockFundD22Deriv p ε x (invOneSubD22L p ε (blockFundD21 p ε p.L u₀)))) +
      (blockFundD21 p ε x u₀ + blockFundD22 p ε x (invOneSubD22L p ε (blockFundD21 p ε p.L u₀))) =
      eqJacobianCLM p (blockFundD11 p ε x u₀ +
        blockFundD12 p ε x (invOneSubD22L p ε (blockFundD21 p ε p.L u₀)))
    rw [map_add, ← h1, ← h2]; module
  · dsimp only [u]; rw [ellipticHomFundMat_zero h]; rfl
  · rw [hderiv1 p.L, hderiv1 0]
    dsimp only [ellipticHomFundMatDeriv]; rw [blockFundD21_zero, blockFundD22_zero h]
    have hmul := congrArg (fun T : State →L[ℝ] State ↦ T (blockFundD21 p ε p.L u₀))
      (invOneSubD22L_inv_props h herr).2.1
    change invOneSubD22L p ε (blockFundD21 p ε p.L u₀) -
      blockFundD22 p ε p.L (invOneSubD22L p ε (blockFundD21 p ε p.L u₀)) =
      blockFundD21 p ε p.L u₀ at hmul
    change blockFundD21 p ε p.L u₀ +
      blockFundD22 p ε p.L (invOneSubD22L p ε (blockFundD21 p ε p.L u₀)) =
      0 + invOneSubD22L p ε (blockFundD21 p ε p.L u₀)
    rw [zero_add]; exact (sub_eq_iff_eq_add.mp hmul).symm

private lemma blockFund_slow_comb1 {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) (x : ℝ) :
    blockFundD11 p ε x + blockFundD12 p ε x * riccatiSlowOp p ε =
      NormedSpace.exp (x • riccatiSlowOp p ε) := by
  rw [blockFundD11_def, blockFundD12_def]
  have hcomm : Commute (NormedSpace.exp (x • riccatiFastOp p ε) -
      NormedSpace.exp (x • riccatiSlowOp p ε)) (riccatiSlowOp p ε) :=
    (((commute_riccatiSlowOp_riccatiFastOp p ε).symm.smul_left x).exp_left).sub_left
      (((Commute.refl _).smul_left x).exp_left)
  set Inv := riccatiInvDiff p ε; set D0 := riccatiSlowOp p ε; set De := riccatiFastOp p ε
  set E0 := NormedSpace.exp (x • D0); set Ee := NormedSpace.exp (x • De)
  have h1 : Inv * (De * E0 - D0 * Ee) + Inv * (Ee - E0) * D0 = (Inv * (De - D0)) * E0 := by
    rw [mul_assoc Inv (Ee - E0) D0, hcomm.eq]; simp only [mul_sub, sub_mul, mul_assoc]; module
  rw [h1, riccatiInvDiff_mul_sub h, one_mul]

private lemma blockFund_slow_comb2 {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) (x : ℝ) :
    blockFundD21 p ε x + blockFundD22 p ε x * riccatiSlowOp p ε =
      riccatiSlowOp p ε * NormedSpace.exp (x • riccatiSlowOp p ε) := by
  rw [blockFundD21_def, blockFundD22_def]
  have hcD := (commute_riccatiSlowOp_riccatiFastOp p ε).eq
  have hcE : Commute (NormedSpace.exp (x • riccatiFastOp p ε)) (riccatiSlowOp p ε) :=
    ((commute_riccatiSlowOp_riccatiFastOp p ε).symm.smul_left x).exp_left
  have hcE0 : Commute (NormedSpace.exp (x • riccatiSlowOp p ε)) (riccatiSlowOp p ε) :=
    ((Commute.refl _).smul_left x).exp_left
  set Inv := riccatiInvDiff p ε; set D0 := riccatiSlowOp p ε; set De := riccatiFastOp p ε
  set E0 := NormedSpace.exp (x • D0); set Ee := NormedSpace.exp (x • De)
  have h1 : Inv * (De * D0 * (E0 - Ee)) + Inv * (De * Ee - D0 * E0) * D0 =
      (Inv * (De - D0)) * (D0 * E0) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    rw [hcE.eq, hcE0.eq, ← mul_assoc De D0 Ee, ← hcD, mul_assoc D0 De Ee]; module
  rw [h1, riccatiInvDiff_mul_sub h, one_mul]

private lemma norm_exp_slow_sub_exp_B_Icc {p : Params} {ε t M₀ : ℝ}
    (hric : IsRiccatiSmall p ε) (hε1 : ε ≤ 1) (hM₀ : 1 ≤ M₀)
    (ht : t ∈ Icc (0 : ℝ) p.L) (hexpB : ‖NormedSpace.exp (t • eqJacobianCLM p)‖ ≤ M₀) :
    ‖NormedSpace.exp (t • riccatiSlowOp p ε) - NormedSpace.exp (t • eqJacobianCLM p)‖ ≤
      M₀ * (2 * ‖eqJacobianCLM p‖ ^ 2 * p.L * Real.exp (2 * ‖eqJacobianCLM p‖ ^ 2 * p.L)) * ε := by
  set b := ‖eqJacobianCLM p‖
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hb2_nn : 0 ≤ 2 * b ^ 2 := mul_nonneg zero_le_two (sq_nonneg b)
  have hpos_t : 0 ≤ 2 * ε * b ^ 2 * t := by have := hric.1; have := ht.1; positivity
  have h1 : 2 * ε * b ^ 2 * t ≤ 2 * b ^ 2 * p.L :=
    mul_le_mul (by have := mul_le_of_le_one_right hb2_nn hε1; linarith) ht.2 ht.1 hb2_nn
  have h4 : 2 * ε * b ^ 2 * t ≤ 2 * ε * b ^ 2 * p.L :=
    mul_le_mul_of_nonneg_left ht.2 (mul_nonneg (mul_nonneg zero_le_two hric.1.le) (sq_nonneg b))
  have h3 : 2 * ε * b ^ 2 * t * Real.exp (2 * ε * b ^ 2 * t) ≤
      (2 * b ^ 2 * p.L * Real.exp (2 * b ^ 2 * p.L)) * ε :=
    (mul_le_mul h4 (Real.exp_le_exp.mpr h1) (Real.exp_nonneg _)
      (by have := hric.1; have := p.hL; positivity)).trans_eq (by ring)
  exact (norm_exp_slow_sub_exp_B_le hric ht.1).trans
    ((mul_le_mul hexpB h3 (mul_nonneg hpos_t (Real.exp_nonneg _)) (zero_le_one.trans hM₀)).trans_eq
      (by ring))

private lemma norm_blockFundD12_mul_Eneg_le {p : Params} {ε x M₀ : ℝ}
    (hric : IsRiccatiSmall p ε) (hx : x ∈ Icc (0 : ℝ) p.L)
    (hslow : ‖NormedSpace.exp (x • riccatiSlowOp p ε)‖ ≤ M₀) (hM₀ : 0 ≤ M₀) :
    ‖blockFundD12 p ε x * NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤ 2 * (1 + M₀) * ε := by
  rw [blockFundD12_def, mul_assoc, sub_mul, ← NormedSpace.exp_add_smul,
    show x + -p.L = -(p.L - x) by ring]
  have he1 := norm_exp_neg_fast_le_one hric (sub_nonneg.mpr hx.2)
  have he2 : ‖NormedSpace.exp (x • riccatiSlowOp p ε) *
      NormedSpace.exp (-p.L • riccatiFastOp p ε)‖ ≤ M₀ :=
    (norm_mul_le _ _).trans ((mul_le_mul hslow (norm_exp_neg_fast_le_one hric p.L_nonneg)
      (norm_nonneg _) hM₀).trans_eq (mul_one _))
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_riccatiInvDiff_le hric)
    ((norm_sub_le _ _).trans (add_le_add he1 he2)) (norm_nonneg _)
    (mul_nonneg zero_le_two hric.1.le)).trans_eq (by ring))

/-- **Lemma 3.5**: uniform comparison between `Φ(x)` and `exp(x • B)` on
`[0, p.L]`. -/
theorem ellipticHomFundMat_asymptotics (p : Params) :
    ∃ ε₀ C₁ C₂ : ℝ, 0 < ε₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ x ∈ Icc (0 : ℝ) p.L,
        ‖ellipticHomFundMat p ε x - NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ C₁ * ε ∧
        ‖deriv (ellipticHomFundMat p ε) x -
          eqJacobianCLM p * NormedSpace.exp (x • eqJacobianCLM p)‖ ≤ C₂ := by
  obtain ⟨ε₁, M₀, _, hε₁, hM₀, _, hε₁_ric, hbounds⟩ := exists_small_eps_bounds p
  set b := ‖eqJacobianCLM p‖
  have hb_nn : 0 ≤ b := norm_nonneg _
  have hM₀_pos : 0 < M₀ := zero_lt_one.trans_le hM₀
  set C_slow := M₀ * (2 * b ^ 2 * p.L * Real.exp (2 * b ^ 2 * p.L))
  set C_q := 2 * (b + 1) * (M₀ + 1)
  set C₁ := C_slow + 2 * (1 + M₀) * C_q + 1
  set C₂ := 2 * b ^ 2 * M₀ + b * C_slow + (1 + 2 * (b + 1) + 2 * (b + 1) * M₀) * C_q + 1
  have hCs_nn : 0 ≤ C_slow := by have := p.hL; dsimp only [C_slow]; positivity
  have hCq_pos : 0 < C_q := by dsimp only [C_q]; positivity
  refine ⟨ε₁, C₁, C₂, hε₁, by dsimp only [C₁]; positivity, by dsimp only [C₂]; positivity,
    fun ε hε hεle x hx ↦ ?_⟩
  have hric := isRiccatiSmall_mono hε₁_ric hε hεle
  obtain ⟨hε1, _, herr, hboth_b⟩ := hbounds ε hε hεle
  have hslow_b : ∀ t ∈ Icc (0 : ℝ) p.L, ‖NormedSpace.exp (t • riccatiSlowOp p ε)‖ ≤ M₀ :=
    fun t ht ↦ (hboth_b t ht).1
  set E_neg := NormedSpace.exp (-p.L • riccatiFastOp p ε)
  set W := Ring.inverse (1 - boundaryLayerError p ε)
  set R_L := riccatiSlowOp p ε * (NormedSpace.exp (p.L • riccatiSlowOp p ε) - 1)
  set Q := -(E_neg * W) * R_L
  obtain ⟨hinv_eq, _, hinv_mul⟩ := invOneSubD22L_inv_props hric herr
  have hinv_D21 : invOneSubD22L p ε * blockFundD21 p ε p.L = riccatiSlowOp p ε + Q := by
    have h0 : blockFundD21 p ε p.L - (1 - blockFundD22 p ε p.L) * riccatiSlowOp p ε = R_L := by
      have : blockFundD21 p ε p.L - (1 - blockFundD22 p ε p.L) * riccatiSlowOp p ε =
          (blockFundD21 p ε p.L + blockFundD22 p ε p.L * riccatiSlowOp p ε) -
            riccatiSlowOp p ε := by simp only [sub_mul, one_mul]; module
      rw [this, blockFund_slow_comb2 hric p.L, ← mul_sub_one]
    have h1 := congrArg (fun T ↦ invOneSubD22L p ε * T) h0
    rw [mul_sub, ← mul_assoc, hinv_mul, one_mul, sub_eq_iff_eq_add'] at h1
    rw [h1, hinv_eq, add_comm]
  have hRL_norm : ‖R_L‖ ≤ (b + 1) * (M₀ + 1) := by
    have hsL : ‖NormedSpace.exp (p.L • riccatiSlowOp p ε) - 1‖ ≤ M₀ + 1 :=
      (norm_sub_le _ _).trans (by
        rw [norm_one]; linarith [hslow_b p.L (right_mem_Icc.mpr p.L_nonneg)])
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_riccatiSlowOp_le hric) hsL (norm_nonneg _)
      (by positivity))
  have hWR_norm : ‖W * R_L‖ ≤ C_q :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_inv_one_sub_le herr) hRL_norm
      (norm_nonneg _) zero_le_two).trans_eq (by dsimp only [C_q]; ring))
  have hD12_Eneg := norm_blockFundD12_mul_Eneg_le hric hx (hslow_b x hx) hM₀_pos.le
  have hD22_Eneg : ‖blockFundD22 p ε x * E_neg‖ ≤ 1 + 2 * (b + 1) + 2 * (b + 1) * M₀ := by
    rw [blockFundD22_def, mul_assoc, sub_mul,
      mul_assoc (riccatiFastOp p ε) (NormedSpace.exp (x • riccatiFastOp p ε)),
      ← NormedSpace.exp_add_smul, ← sub_eq_add_neg, show x - p.L = -(p.L - x) by ring, mul_sub]
    simp only [← mul_assoc]; rw [invDiff_mul_fastOp hric]
    have hK_norm : ‖riccatiInvDiff p ε * riccatiSlowOp p ε‖ ≤ 2 * (b + 1) :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_riccatiInvDiff_le hric).trans (by nlinarith))
        (norm_riccatiSlowOp_le hric) (norm_nonneg _) zero_le_two).trans_eq (by ring))
    have ht1 : ‖(1 + riccatiInvDiff p ε * riccatiSlowOp p ε) *
        NormedSpace.exp (-(p.L - x) • riccatiFastOp p ε)‖ ≤ 1 + 2 * (b + 1) :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_add_le _ _).trans (by rw [norm_one]; gcongr))
        (norm_exp_neg_fast_le_one hric (sub_nonneg.mpr hx.2)) (norm_nonneg _)
        (by positivity)).trans_eq (mul_one _))
    have ht2 : ‖riccatiInvDiff p ε * riccatiSlowOp p ε *
        NormedSpace.exp (x • riccatiSlowOp p ε) * E_neg‖ ≤ 2 * (b + 1) * M₀ :=
      (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hK_norm
        (hslow_b x hx) (norm_nonneg _) (by positivity)))
        (norm_exp_neg_fast_le_one hric p.L_nonneg) (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
    exact (norm_sub_le _ _).trans (add_le_add ht1 ht2)
  have hslow_diff := norm_exp_slow_sub_exp_B_Icc hric hε1 hM₀ hx (hboth_b x hx).2
  have hQ : ∀ A : State →L[ℝ] State, A * Q = -(A * E_neg * (W * R_L)) := fun A ↦ by
    dsimp only [Q]; simp only [mul_neg, neg_mul, mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [ellipticHomFundMat_def, mul_assoc, hinv_D21, mul_add, ← add_assoc,
      blockFund_slow_comb1 hric x, add_sub_right_comm, hQ, ← sub_eq_add_neg]
    have htail1 : ‖blockFundD12 p ε x * E_neg * (W * R_L)‖ ≤ 2 * (1 + M₀) * C_q * ε :=
      (norm_mul_le _ _).trans ((mul_le_mul hD12_Eneg hWR_norm (norm_nonneg _)
        (by positivity)).trans_eq (by ring))
    exact (norm_sub_le _ _).trans ((add_le_add hslow_diff htail1).trans
      (by have : 0 ≤ ε := hε.le; dsimp only [C₁]; nlinarith))
  · rw [(hasDerivAt_ellipticHomFundMat p ε x).deriv, ellipticHomFundMatDeriv, mul_assoc, hinv_D21,
      mul_add, ← add_assoc, blockFund_slow_comb2 hric x, add_sub_right_comm, hQ, ← sub_eq_add_neg]
    have hsplit : riccatiSlowOp p ε * NormedSpace.exp (x • riccatiSlowOp p ε) -
        eqJacobianCLM p * NormedSpace.exp (x • eqJacobianCLM p) =
        (riccatiSlowOp p ε - eqJacobianCLM p) * NormedSpace.exp (x • riccatiSlowOp p ε) +
          eqJacobianCLM p * (NormedSpace.exp (x • riccatiSlowOp p ε) -
            NormedSpace.exp (x • eqJacobianCLM p)) := by noncomm_ring
    have hsb : ‖riccatiSlowOp p ε - eqJacobianCLM p‖ ≤ 2 * b ^ 2 :=
      (norm_riccatiSlowOp_sub_le hric).trans (by
        have : 2 * ε * b ^ 2 ≤ 2 * 1 * b ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg b)
        linarith)
    have ht1 : ‖(riccatiSlowOp p ε - eqJacobianCLM p) * NormedSpace.exp (x • riccatiSlowOp p ε)‖ ≤
        2 * b ^ 2 * M₀ :=
      (norm_mul_le _ _).trans (mul_le_mul hsb (hslow_b x hx) (norm_nonneg _) (by positivity))
    have ht2 : ‖eqJacobianCLM p * (NormedSpace.exp (x • riccatiSlowOp p ε) -
        NormedSpace.exp (x • eqJacobianCLM p))‖ ≤ b * C_slow :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
        (hslow_diff.trans (mul_le_of_le_one_right hCs_nn hε1)) (norm_nonneg _))
    have htail2 : ‖blockFundD22 p ε x * E_neg * (W * R_L)‖ ≤
        (1 + 2 * (b + 1) + 2 * (b + 1) * M₀) * C_q :=
      (norm_mul_le _ _).trans (mul_le_mul hD22_Eneg hWR_norm (norm_nonneg _) (by positivity))
    rw [hsplit]
    exact (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ht1 ht2))
      htail2).trans (by dsimp only [C₂]; linarith))

/-- Derivative and second-order ODE identities for `blockFundD12` and `blockFundD22`. -/
theorem blockFundD12_D22_ode {p : Params} {ε : ℝ} (h : IsRiccatiSmall p ε) (x : ℝ) :
    HasDerivAt (blockFundD12 p ε) (blockFundD22 p ε x) x ∧
    ∃ D22' : ℝ → State →L[ℝ] State,
      (∀ y : ℝ, HasDerivAt (blockFundD22 p ε) (D22' y) y) ∧
      -(ε • D22' x) + blockFundD22 p ε x = eqJacobianCLM p * blockFundD12 p ε x :=
  ⟨hasDerivAt_blockFundD12 p ε x, blockFundD22Deriv p ε, hasDerivAt_blockFundD22 p ε,
    blockFundD22_ode h x⟩

/-- Uniform small-`ε` operator bounds for `(I - D₂₂(L))⁻¹`, `exp(-s D_ε)`, `exp(t D₀)`,
and `exp(t B)` on `[0, p.L]`. -/
theorem singularPerturbation_operator_bounds (p : Params) :
    ∃ ε₁ M₀ K_err : ℝ, 0 < ε₁ ∧ 1 ≤ M₀ ∧ 0 < K_err ∧ IsRiccatiSmall p ε₁ ∧
      (∀ ε, 0 < ε → ε ≤ ε₁ →
        ε ≤ 1 ∧
        invOneSubD22L p ε =
          -(NormedSpace.exp (-p.L • riccatiFastOp p ε) *
            Ring.inverse (1 - boundaryLayerError p ε)) ∧
        (1 - blockFundD22 p ε p.L) * invOneSubD22L p ε = 1 ∧
        invOneSubD22L p ε * (1 - blockFundD22 p ε p.L) = 1 ∧
        ‖Ring.inverse (1 - boundaryLayerError p ε)‖ ≤ 2 ∧
        ‖Ring.inverse (1 - boundaryLayerError p ε) - 1‖ ≤ 2 * K_err * ε ∧
        (∀ s : ℝ, 0 ≤ s →
          ‖NormedSpace.exp (-s • riccatiFastOp p ε)‖ ≤ Real.exp (-s / (2 * ε))) ∧
        (∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (-s • riccatiFastOp p ε)‖ ≤ 1) ∧
        (∀ t ∈ Icc (0 : ℝ) p.L,
          ‖NormedSpace.exp (t • riccatiSlowOp p ε)‖ ≤ M₀ ∧
          ‖NormedSpace.exp (t • eqJacobianCLM p)‖ ≤ M₀ ∧
          ‖NormedSpace.exp (t • riccatiSlowOp p ε) - NormedSpace.exp (t • eqJacobianCLM p)‖ ≤
            M₀ * (2 * ‖eqJacobianCLM p‖ ^ 2 * p.L *
              Real.exp (2 * ‖eqJacobianCLM p‖ ^ 2 * p.L)) * ε)) := by
  obtain ⟨ε₁, M₀, K_err, hε₁, hM₀, hK_err, hε₁_ric, hbounds⟩ := exists_small_eps_bounds p
  refine ⟨ε₁, M₀, K_err, hε₁, hM₀, hK_err, hε₁_ric, fun ε hε hεle ↦ ?_⟩
  have hric := isRiccatiSmall_mono hε₁_ric hε hεle
  obtain ⟨hε1, herr_le, herr_half, hboth⟩ := hbounds ε hε hεle
  obtain ⟨hinv1, hinv2, hinv3⟩ := invOneSubD22L_inv_props hric herr_half
  refine ⟨hε1, hinv1, hinv2, hinv3, norm_inv_one_sub_le herr_half, ?_,
    fun s hs ↦ norm_exp_neg_fast_le hric hs, fun s hs ↦ norm_exp_neg_fast_le_one hric hs,
    fun t ht ↦ ⟨(hboth t ht).1, (hboth t ht).2,
      norm_exp_slow_sub_exp_B_Icc hric hε1 hM₀ ht (hboth t ht).2⟩⟩
  exact (norm_inv_one_sub_sub_one_le herr_half).trans
    ((mul_le_mul_of_nonneg_left herr_le zero_le_two).trans_eq (by ring))

end Papers.arxiv_2406_00458
