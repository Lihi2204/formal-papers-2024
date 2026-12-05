/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuanghua Liu, Bryan Kian Hsiang Low,
   "Decentralized Sum-of-Nonconvex Optimization", arXiv:2402.02356v1,
   https://arxiv.org/abs/2402.02356v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02356.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Minibatch Tape and Epoch Sampling Measures for SVRG (`arXiv:2402.02356v1`)

Defines the countable atomic sampling space `EpochSample m b n` and probability measures
`unifBatchMeasure`, `unifTapeMeasure`, and `epochMeasure` for one inner epoch of decentralized
SVRG / PMGT-KatyushaX (`main.tex:544-553`).

## Main declarations

* `EpochSample`: joint sample space `Σ t : ℕ, (Fin (t + 1) → Fin m → Fin b → Fin n)`.
* `unifBatchMeasure`, `isProbabilityMeasure_unifBatchMeasure`, `integral_unifBatchMeasure_eq_avg`,
  `integral_unifBatchMeasure_coord`, `integral_unifBatchMeasure_agent_avg`,
  `integral_unifBatchMeasure_agent_sq_le`, `integral_unifBatchMeasure_sum_norm_sq_eq`:
  uniform minibatch product probability measure on `Fin m → Fin b → Fin n` and moment bounds.
* `unifTapeMeasure`, `isProbabilityMeasure_unifTapeMeasure`, `integral_unifTapeMeasure_eq_avg`,
  `integral_unifTapeMeasure_succ`, `integral_unifTapeMeasure_castSucc`:
  uniform `k`-step minibatch tape probability measure and prefix disintegration.
* `epochMeasure`, `isProbabilityMeasure_epochMeasure`, `integrable_epochMeasure_iff_geometric`,
  `integrable_epochMeasure_iff_summable`, `integral_epochMeasure_eq_geometric`:
  joint `Geom(p)` epoch-length and minibatch-tape measure with tower identity.

## Source correspondence

* `main.tex:544-553`: `EpochSample`, `unifBatchMeasure`, `unifTapeMeasure`, `epochMeasure`.
* `appendix.tex:14-23, 179-189, 439-450`: minibatch moment bounds and geometric tower law.

## Formalization Notes

None in this module (see `InnerSVRGTrace.lean` and `InnerSVRG.lean` for `p = 1`, `σ_f = 0`, and
off-consensus `ℓ₂` repairs).
-/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

public section

namespace Papers.arxiv_2402_02356

section SamplingMeasures

/-- Joint sample space for a single SVRG inner epoch: termination index `t : ℕ` together with
minibatch draws `Fin (t + 1) → Fin m → Fin b → Fin n` across `t + 1` steps and `m` agents. -/
abbrev EpochSample (m b n : ℕ) : Type :=
  Σ t : ℕ, (Fin (t + 1) → Fin m → Fin b → Fin n)

/-- Uniform product probability measure on single-step minibatch draws `Fin m → Fin b → Fin n`. -/
def unifBatchMeasure (m b n : ℕ) : Measure (Fin m → Fin b → Fin n) :=
  ((Fintype.card (Fin m → Fin b → Fin n) : ℝ≥0∞))⁻¹ • Measure.count

/-- Defining formula for `unifBatchMeasure`. -/
theorem unifBatchMeasure_def (m b n : ℕ) :
    unifBatchMeasure m b n =
      ((Fintype.card (Fin m → Fin b → Fin n) : ℝ≥0∞))⁻¹ • Measure.count := by rfl

/-- Whenever `0 < n`, `unifBatchMeasure m b n` is a probability measure. -/
theorem isProbabilityMeasure_unifBatchMeasure (m b : ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (unifBatchMeasure m b n) := by
  have hcard : 0 < Fintype.card (Fin m → Fin b → Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact pow_pos (pow_pos hn b) m
  refine ⟨?_⟩
  rw [unifBatchMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral against `unifBatchMeasure m b n` equals the uniform finite average. -/
theorem integral_unifBatchMeasure_eq_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m b n : ℕ) (φ : (Fin m → Fin b → Fin n) → E) :
    ∫ B, φ B ∂unifBatchMeasure m b n =
      ((Fintype.card (Fin m → Fin b → Fin n) : ℝ))⁻¹ • ∑ B : Fin m → Fin b → Fin n, φ B := by
  rw [unifBatchMeasure_def, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- Uniform product probability measure on `k`-step minibatch tapes
`Fin k → Fin m → Fin b → Fin n`. -/
def unifTapeMeasure (k m b n : ℕ) : Measure (Fin k → Fin m → Fin b → Fin n) :=
  ((Fintype.card (Fin k → Fin m → Fin b → Fin n) : ℝ≥0∞))⁻¹ • Measure.count

/-- Defining formula for `unifTapeMeasure`. -/
theorem unifTapeMeasure_def (k m b n : ℕ) :
    unifTapeMeasure k m b n =
      ((Fintype.card (Fin k → Fin m → Fin b → Fin n) : ℝ≥0∞))⁻¹ • Measure.count := by rfl

/-- Whenever `0 < n`, `unifTapeMeasure k m b n` is a probability measure. -/
theorem isProbabilityMeasure_unifTapeMeasure (k m b : ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (unifTapeMeasure k m b n) := by
  have hcard : 0 < Fintype.card (Fin k → Fin m → Fin b → Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact pow_pos (pow_pos (pow_pos hn b) m) k
  refine ⟨?_⟩
  rw [unifTapeMeasure_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.natCast_ne_top _)

/-- Bochner integral against `unifTapeMeasure k m b n` equals the uniform finite average. -/
theorem integral_unifTapeMeasure_eq_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k m b n : ℕ) (φ : (Fin k → Fin m → Fin b → Fin n) → E) :
    ∫ ξ, φ ξ ∂unifTapeMeasure k m b n =
      ((Fintype.card (Fin k → Fin m → Fin b → Fin n) : ℝ))⁻¹ •
        ∑ ξ : Fin k → Fin m → Fin b → Fin n, φ ξ := by
  rw [unifTapeMeasure_def, integral_smul_measure, integral_count, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

/-- One-step disintegration of `unifTapeMeasure (k + 1) m b n` into prefix tape `ξ` and final
step minibatch `B`. -/
theorem integral_unifTapeMeasure_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k m b : ℕ) {n : ℕ} (hn : 0 < n)
    (φ : (Fin (k + 1) → Fin m → Fin b → Fin n) → E) :
    ∫ ξ, φ ξ ∂unifTapeMeasure (k + 1) m b n =
      ∫ ξ₀, (∫ B, φ (Fin.snoc ξ₀ B) ∂unifBatchMeasure m b n) ∂unifTapeMeasure k m b n := by
  have hcard_batch : (0 : ℝ) < Fintype.card (Fin m → Fin b → Fin n) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast pow_pos (pow_pos hn b) m
  let e : (Fin k → Fin m → Fin b → Fin n) × (Fin m → Fin b → Fin n) ≃
      (Fin (k + 1) → Fin m → Fin b → Fin n) :=
    { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) p.1 p.2
      invFun := fun ξ ↦ (fun s ↦ ξ s.castSucc, ξ (Fin.last k))
      left_inv := fun ⟨ξ₀, B⟩ ↦ Prod.ext
        (funext fun s ↦ by simp [Fin.snoc_castSucc])
        (funext fun i ↦ funext fun r ↦ by
          have h : Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B (Fin.last k) = B :=
            Fin.snoc_last _ _
          simp [h])
      right_inv := fun ξ ↦ by
        ext s i r
        exact Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) s }
  rw [integral_unifTapeMeasure_eq_avg, integral_unifTapeMeasure_eq_avg]
  simp_rw [integral_unifBatchMeasure_eq_avg]
  have hsum : ∑ ξ : Fin (k + 1) → Fin m → Fin b → Fin n, φ ξ =
      ∑ ξ₀ : Fin k → Fin m → Fin b → Fin n,
        ∑ B : Fin m → Fin b → Fin n,
          φ (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B) := by
    rw [← Fintype.sum_equiv e (fun p ↦ φ (e p)) φ (fun _ ↦ rfl), Fintype.sum_prod_type]
    rfl
  rw [hsum, ← Finset.smul_sum, smul_smul]
  congr 1
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ]
  push_cast
  field_simp [hcard_batch.ne']

/-- Marginal invariance of `unifTapeMeasure` when a function only depends on the prefix
`s ↦ ξ s.castSucc`. -/
theorem integral_unifTapeMeasure_castSucc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (k m b : ℕ) {n : ℕ} (hn : 0 < n)
    (φ : (Fin k → Fin m → Fin b → Fin n) → E) :
    ∫ ξ : Fin (k + 1) → Fin m → Fin b → Fin n, φ (fun s ↦ ξ s.castSucc)
        ∂unifTapeMeasure (k + 1) m b n =
      ∫ ξ, φ ξ ∂unifTapeMeasure k m b n := by
  rw [integral_unifTapeMeasure_succ k m b hn]
  have := isProbabilityMeasure_unifBatchMeasure m b hn
  refine integral_congr_ae (ae_of_all _ fun ξ₀ ↦ ?_)
  have heq : ∀ B : Fin m → Fin b → Fin n,
      φ (fun s ↦ (Fin.snoc (α := fun _ ↦ Fin m → Fin b → Fin n) ξ₀ B) s.castSucc) = φ ξ₀ :=
    fun B ↦ by
      congr 1
      ext s i r
      simp [Fin.snoc_castSucc]
  simp_rw [heq, integral_const, probReal_univ, one_smul]

private def batchSplitEquiv {m b n : ℕ} (p : Fin m × Fin b) :
    (Fin m → Fin b → Fin n) ≃
      Fin n × ({ q : Fin m × Fin b // q ≠ p } → Fin n) where
  toFun B := (B p.1 p.2, fun q ↦ B q.1.1 q.1.2)
  invFun x i r :=
    if h : (i, r) = p then x.1 else x.2 ⟨(i, r), h⟩
  left_inv B := by
    ext i r
    by_cases h : (i, r) = p
    · subst h; simp
    · simp [h]
  right_inv x := by
    ext1
    · simp
    · ext q
      simp [q.2]

private lemma sum_unifBatch_eval {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {m b n : ℕ} (B_fn : Fin n → E) (i : Fin m) (r : Fin b) :
    ∑ B : Fin m → Fin b → Fin n, B_fn (B i r) =
      (Fintype.card ({ q : Fin m × Fin b // q ≠ (i, r) } → Fin n) : ℝ) •
        ∑ j : Fin n, B_fn j := by
  let e := batchSplitEquiv (m := m) (b := b) (n := n) (i, r)
  have heq : ∑ B : Fin m → Fin b → Fin n, B_fn (B i r) =
      ∑ x : Fin n × ({ q : Fin m × Fin b // q ≠ (i, r) } → Fin n), B_fn x.1 :=
    Fintype.sum_equiv e (fun B ↦ B_fn (B i r)) (fun x ↦ B_fn x.1) fun _ ↦ rfl
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]

/-- Expectation of a single sampled gradient evaluation `(i, r) ↦ h i (B i r)` under
`unifBatchMeasure m b n`. -/
theorem integral_unifBatchMeasure_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m b n : ℕ} (hn : 0 < n) (h : Fin m → Fin n → E) (i : Fin m) (r : Fin b) :
    ∫ B, h i (B i r) ∂unifBatchMeasure m b n = (n : ℝ)⁻¹ • ∑ j : Fin n, h i j := by
  have hcard : (Fintype.card (Fin m → Fin b → Fin n) : ℝ) =
      (n : ℝ) * Fintype.card ({ q : Fin m × Fin b // q ≠ (i, r) } → Fin n) := by
    have hce := Fintype.card_congr (batchSplitEquiv (m := m) (b := b) (n := n) (i, r))
    rw [Fintype.card_prod, Fintype.card_fin] at hce
    exact_mod_cast hce
  have hrest_pos : (0 : ℝ) < Fintype.card ({ q : Fin m × Fin b // q ≠ (i, r) } → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact_mod_cast pow_pos hn _
  rw [integral_unifBatchMeasure_eq_avg, sum_unifBatch_eval (h i) i r, smul_smul, hcard,
    mul_inv, mul_assoc, inv_mul_cancel₀ hrest_pos.ne', mul_one]

/-- Expectation of agent `i`'s minibatch average `b⁻¹ • ∑ r, h i (B i r)` under
`unifBatchMeasure m b n`. -/
theorem integral_unifBatchMeasure_agent_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m b n : ℕ} (hb : 0 < b) (hn : 0 < n) (h : Fin m → Fin n → E) (i : Fin m) :
    ∫ B, (b : ℝ)⁻¹ • ∑ r : Fin b, h i (B i r) ∂unifBatchMeasure m b n =
      (n : ℝ)⁻¹ • ∑ j : Fin n, h i j := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have := isProbabilityMeasure_unifBatchMeasure m b hn
  rw [integral_smul, integral_finsetSum Finset.univ (fun r _ ↦ Integrable.of_finite)]
  simp_rw [integral_unifBatchMeasure_coord hn h i]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    smul_smul, inv_mul_cancel₀ hb_pos.ne', one_mul]

/-- Minibatch second-moment bound across agents:
`𝔼_B[ ∑ i, ‖b⁻¹ • ∑ r, z i (B i r)‖² ] ≤ ∑ i, n⁻¹ * ∑ j, ‖z i j‖²`. -/
theorem integral_unifBatchMeasure_agent_sq_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m b n : ℕ} (hb : 0 < b) (hn : 0 < n) (z : Fin m → Fin n → E) :
    ∫ B, ∑ i : Fin m, ‖(b : ℝ)⁻¹ • ∑ r : Fin b, z i (B i r)‖ ^ 2 ∂unifBatchMeasure m b n ≤
      ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, ‖z i j‖ ^ 2 := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have := isProbabilityMeasure_unifBatchMeasure m b hn
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hpt : ∀ B : Fin m → Fin b → Fin n,
      ‖(b : ℝ)⁻¹ • ∑ r : Fin b, z i (B i r)‖ ^ 2 ≤
        (b : ℝ)⁻¹ * ∑ r : Fin b, ‖z i (B i r)‖ ^ 2 := fun B ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le), mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun r : Fin b ↦ ‖z i (B i r)‖)
    have hnorm := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ fun r ↦ z i (B i r)) 2
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have h1 := hnorm.trans hcs
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg ((b : ℝ)⁻¹))
    refine h2.trans_eq ?_
    field_simp [hb_pos.ne']
  calc ∫ B, ‖(b : ℝ)⁻¹ • ∑ r : Fin b, z i (B i r)‖ ^ 2 ∂unifBatchMeasure m b n
      ≤ ∫ B, ((b : ℝ)⁻¹ * ∑ r : Fin b, ‖z i (B i r)‖ ^ 2) ∂unifBatchMeasure m b n :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = (b : ℝ)⁻¹ * ∑ r : Fin b,
          ∫ B, ‖z i (B i r)‖ ^ 2 ∂unifBatchMeasure m b n := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    _ = (b : ℝ)⁻¹ * ∑ _r : Fin b, ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖z i j‖ ^ 2) := by
        refine congrArg ((b : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ ?_)
        simpa [smul_eq_mul] using
          integral_unifBatchMeasure_coord hn (fun a j ↦ ‖z a j‖ ^ 2) i r
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ‖z i j‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hb_pos.ne', one_mul]

private lemma sum_unifBatch_cross_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m b n : ℕ} (d : Fin m → Fin n → H)
    (hd : ∀ i, ∑ j : Fin n, d i j = 0) {p q : Fin m × Fin b} (hpq : p ≠ q) :
    ∑ B : Fin m → Fin b → Fin n, ⟪d p.1 (B p.1 p.2), d q.1 (B q.1 q.2)⟫ = 0 := by
  let e := batchSplitEquiv (m := m) (b := b) (n := n) p
  have hqp : q ≠ p := hpq.symm
  have heq : ∑ B : Fin m → Fin b → Fin n, ⟪d p.1 (B p.1 p.2), d q.1 (B q.1 q.2)⟫ =
      ∑ x : Fin n × ({ k : Fin m × Fin b // k ≠ p } → Fin n),
        ⟪d p.1 x.1, d q.1 (x.2 ⟨q, hqp⟩)⟫ :=
    Fintype.sum_equiv e (fun B ↦ ⟪d p.1 (B p.1 p.2), d q.1 (B q.1 q.2)⟫)
      (fun x ↦ ⟪d p.1 x.1, d q.1 (x.2 ⟨q, hqp⟩)⟫) fun _ ↦ rfl
  rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun B' _ ↦ ?_
  dsimp only
  rw [← sum_inner, hd p.1, inner_zero_left]

/-- Exact variance identity for centered minibatch sums across `m` independent agents and `b`
independent draws with replacement: if `∑ j, d i j = 0` for all `i`, then
`𝔼_B[ ‖(m * b)⁻¹ • ∑ i, ∑ r, d i (B i r)‖² ] = (m² * b)⁻¹ * ∑ i, n⁻¹ * ∑ j, ‖d i j‖²`. -/
theorem integral_unifBatchMeasure_sum_norm_sq_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {m b n : ℕ} (hm : 0 < m) (hb : 0 < b) (hn : 0 < n)
    (d : Fin m → Fin n → H) (hd : ∀ i, ∑ j : Fin n, d i j = 0) :
    ∫ B, ‖((m : ℝ) * b)⁻¹ • ∑ i : Fin m, ∑ r : Fin b, d i (B i r)‖ ^ 2
        ∂unifBatchMeasure m b n =
      ((m : ℝ) ^ 2 * b)⁻¹ * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d i j‖ ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hmb_pos : (0 : ℝ) < m * b := mul_pos hm_pos hb_pos
  have := isProbabilityMeasure_unifBatchMeasure m b hn
  have hnorm : ∀ B : Fin m → Fin b → Fin n,
      ‖((m : ℝ) * b)⁻¹ • ∑ i : Fin m, ∑ r : Fin b, d i (B i r)‖ ^ 2 =
        ((m : ℝ) * b)⁻¹ ^ 2 *
          ∑ p : Fin m × Fin b, ∑ q : Fin m × Fin b,
            ⟪d p.1 (B p.1 p.2), d q.1 (B q.1 q.2)⟫ := fun B ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hmb_pos.le), mul_pow,
      ← real_inner_self_eq_norm_sq, ← Fintype.sum_prod_type', sum_inner]
    simp_rw [inner_sum]
  simp_rw [hnorm]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hdiag : ∀ p : Fin m × Fin b,
      ∫ B, ∑ q : Fin m × Fin b, ⟪d p.1 (B p.1 p.2), d q.1 (B q.1 q.2)⟫
          ∂unifBatchMeasure m b n =
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d p.1 j‖ ^ 2 := fun p ↦ by
    rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite,
      Finset.sum_eq_single p]
    · have hid : (fun B : Fin m → Fin b → Fin n ↦
          ⟪d p.1 (B p.1 p.2), d p.1 (B p.1 p.2)⟫) =
          fun B ↦ ‖d p.1 (B p.1 p.2)‖ ^ 2 := by
        ext B; exact real_inner_self_eq_norm_sq _
      rw [hid]
      simpa [smul_eq_mul] using
        integral_unifBatchMeasure_coord hn (fun a j ↦ ‖d a j‖ ^ 2) p.1 p.2
    · intro q _ hqp
      rw [integral_unifBatchMeasure_eq_avg, smul_eq_mul,
        sum_unifBatch_cross_zero d hd hqp.symm, mul_zero]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  simp_rw [hdiag]
  rw [Fintype.sum_prod_type]
  have hsum_r : ∑ i : Fin m, ∑ _r : Fin b, ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖d i j‖ ^ 2) =
      (b : ℝ) * ∑ i : Fin m, (n : ℝ)⁻¹ * ∑ j : Fin n, ‖d i j‖ ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
  rw [hsum_r, ← mul_assoc]
  congr 1
  field_simp [hm_pos.ne', hb_pos.ne']

/-- Countable atomic probability measure for one SVRG inner epoch: `t ~ geometricMeasure p` and
conditional on `t`, uniform minibatch tape `Fin (t + 1) → Fin m → Fin b → Fin n`. -/
def epochMeasure (m b n : ℕ) (p : unitInterval) : Measure (EpochSample m b n) :=
  Measure.sum fun e : EpochSample m b n ↦
    (geometricMeasure p {e.1} /
      (Fintype.card (Fin (e.1 + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞)) • Measure.dirac e

/-- Defining formula for `epochMeasure`. -/
theorem epochMeasure_def (m b n : ℕ) (p : unitInterval) :
    epochMeasure m b n p =
      Measure.sum fun e : EpochSample m b n ↦
        (geometricMeasure p {e.1} /
          (Fintype.card (Fin (e.1 + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞)) •
            Measure.dirac e := by rfl

private lemma measurableSingletonClass_epochSample (m b n : ℕ) :
    MeasurableSingletonClass (EpochSample m b n) :=
  ⟨fun ⟨t, ξ⟩ ↦ by
    change MeasurableSet[⨅ a, MeasurableSpace.map (Sigma.mk a) inferInstance] _
    rw [MeasurableSpace.measurableSet_iInf]
    intro s
    change MeasurableSet (Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)))
    by_cases h : s = t
    · subst h
      have heq : Sigma.mk s ⁻¹' ({⟨s, ξ⟩} : Set (EpochSample m b n)) = {ξ} := by
        ext x; simp
      rw [heq]
      exact measurableSet_singleton ξ
    · have heq : Sigma.mk s ⁻¹' ({⟨t, ξ⟩} : Set (EpochSample m b n)) = ∅ := by
        ext x; simp [h]
      rw [heq]
      exact MeasurableSet.empty⟩

private lemma epochMeasure_weight_ne_top (m b n : ℕ) (p : unitInterval) (e : EpochSample m b n) :
    geometricMeasure p {e.1} /
        (Fintype.card (Fin (e.1 + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞) ≠ ⊤ := by
  by_cases hn : n = 0
  · subst hn
    by_cases hm : m = 0
    · subst hm
      have hpos : 0 < Fintype.card (Fin (e.1 + 1) → Fin 0 → Fin b → Fin 0) := by
        simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
      exact ENNReal.div_ne_top (measure_ne_top _ _) (Nat.cast_ne_zero.mpr hpos.ne')
    · by_cases hb : b = 0
      · subst hb
        have hpos : 0 < Fintype.card (Fin (e.1 + 1) → Fin m → Fin 0 → Fin 0) := by
          simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
        exact ENNReal.div_ne_top (measure_ne_top _ _) (Nat.cast_ne_zero.mpr hpos.ne')
      · exact (e.2 ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.pos_of_ne_zero hm⟩
          ⟨0, Nat.pos_of_ne_zero hb⟩).elim0
  · have hpos : 0 < Fintype.card (Fin (e.1 + 1) → Fin m → Fin b → Fin n) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos (pow_pos (pow_pos (Nat.pos_of_ne_zero hn) b) m) (e.1 + 1)
    exact ENNReal.div_ne_top (measure_ne_top _ _) (Nat.cast_ne_zero.mpr hpos.ne')

private lemma isProbabilityMeasure_epochMeasure_weight_sum (m b : ℕ) {n : ℕ} (hn : 0 < n)
    (p : unitInterval) :
    (∑' e : EpochSample m b n,
      geometricMeasure p {e.1} /
        (Fintype.card (Fin (e.1 + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞)) = 1 := by
  rw [tsum_sigma']
  have hfiber : ∀ t : ℕ,
      (∑' _ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
        geometricMeasure p {t} /
          (Fintype.card (Fin (t + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞)) =
        geometricMeasure p {t} := fun t ↦ by
    have hcard : 0 < Fintype.card (Fin (t + 1) → Fin m → Fin b → Fin n) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos (pow_pos (pow_pos hn b) m) (t + 1)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv,
      mul_left_comm,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.natCast_ne_top _),
      mul_one]
  simp_rw [hfiber]
  rw [← measure_iUnion (fun i j hij ↦ by simp [hij]) (fun _ ↦ MeasurableSet.singleton _),
    Set.iUnion_of_singleton, measure_univ]

/-- Whenever `0 < n`, `epochMeasure m b n p` is a probability measure. -/
theorem isProbabilityMeasure_epochMeasure (m b : ℕ) {n : ℕ} (hn : 0 < n) (p : unitInterval) :
    IsProbabilityMeasure (epochMeasure m b n p) := by
  refine ⟨?_⟩
  rw [epochMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simpa using isProbabilityMeasure_epochMeasure_weight_sum m b hn p

private lemma epochMeasure_singleton_real {m b n : ℕ} (p : unitInterval)
    (e : EpochSample m b n) :
    (epochMeasure m b n p).real {e} =
      (geometricMeasure p).real {e.1} /
        (Fintype.card (Fin (e.1 + 1) → Fin m → Fin b → Fin n) : ℝ) := by
  have := measurableSingletonClass_epochSample m b n
  have he : epochMeasure m b n p {e} =
      geometricMeasure p {e.1} /
        (Fintype.card (Fin (e.1 + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞) := by
    rw [epochMeasure_def, Measure.sum_apply _ (MeasurableSet.singleton e)]
    have hsing : ∀ e' : EpochSample m b n,
        ((geometricMeasure p {e'.1} /
          (Fintype.card (Fin (e'.1 + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞)) •
            Measure.dirac e') {e} =
          if e' = e then geometricMeasure p {e.1} /
            (Fintype.card (Fin (e.1 + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞) else 0 := fun e' ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (MeasurableSet.singleton e)]
      by_cases h : e' = e
      · subst h; simp
      · simp [h]
    simp_rw [hsing]
    exact tsum_ite_eq e _
  rw [measureReal_def, he, ENNReal.toReal_div, ENNReal.toReal_natCast, measureReal_def]

/-- Integrability with respect to `epochMeasure m b n p` is equivalent to integrability of the
stepwise uniform tape average of `‖g ⟨t, ξ⟩‖` with respect to `geometricMeasure p`. -/
theorem integrable_epochMeasure_iff_geometric {E : Type*} [NormedAddCommGroup E]
    {m b n : ℕ} (_hn : 0 < n) (p : unitInterval) (g : EpochSample m b n → E) :
    Integrable g (epochMeasure m b n p) ↔
      Integrable (fun t : ℕ ↦
        ∫ ξ, ‖g ⟨t, ξ⟩‖ ∂unifTapeMeasure (t + 1) m b n) (geometricMeasure p) := by
  have := measurableSingletonClass_epochSample m b n
  have hw : ∀ t : ℕ, ∀ ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
      (geometricMeasure p {t} /
        (Fintype.card (Fin (t + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞)).toReal * ‖g ⟨t, ξ⟩‖ =
        (geometricMeasure p).real {t} *
          (((Fintype.card (Fin (t + 1) → Fin m → Fin b → Fin n) : ℝ))⁻¹ * ‖g ⟨t, ξ⟩‖) :=
    fun t ξ ↦ by
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, measureReal_def, div_eq_mul_inv, mul_assoc]
  rw [epochMeasure_def, integrable_sum_dirac_iff (fun e ↦ epochMeasure_weight_ne_top m b n p e)]
  have hmu : geometricMeasure p =
      Measure.sum fun t : ℕ ↦ geometricMeasure p {t} • Measure.dirac t :=
    (Measure.sum_smul_dirac (geometricMeasure p)).symm
  conv_rhs => rw [hmu, integrable_sum_dirac_iff (fun t ↦ measure_ne_top _ _)]
  have hnorm_eq : ∀ t : ℕ,
      (geometricMeasure p {t}).toReal *
          ‖∫ ξ, ‖g ⟨t, ξ⟩‖ ∂unifTapeMeasure (t + 1) m b n‖ =
        ∑' ξ : Fin (t + 1) → Fin m → Fin b → Fin n,
          (geometricMeasure p {t} /
            (Fintype.card (Fin (t + 1) → Fin m → Fin b → Fin n) : ℝ≥0∞)).toReal *
            ‖g ⟨t, ξ⟩‖ := fun t ↦ by
    rw [tsum_fintype, integral_unifTapeMeasure_eq_avg, smul_eq_mul]
    have hnn : 0 ≤ ((Fintype.card (Fin (t + 1) → Fin m → Fin b → Fin n) : ℝ))⁻¹ *
        ∑ ξ : Fin (t + 1) → Fin m → Fin b → Fin n, ‖g ⟨t, ξ⟩‖ :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    rw [Real.norm_of_nonneg hnn, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [hw t ξ, measureReal_def]
  simp_rw [hnorm_eq]
  constructor
  · intro h
    exact (summable_sigma_of_nonneg
      (fun e ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mp h |>.2
  · intro h
    exact (summable_sigma_of_nonneg
      (fun e ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, h⟩

/-- Integrability of `g` under `epochMeasure m b n p` when `0 < n` and `p ≠ 0`, expressed via
summability of `(1 - p) ^ t * p * E_ξ[‖g ⟨t, ξ⟩‖]`. -/
theorem integrable_epochMeasure_iff_summable {E : Type*} [NormedAddCommGroup E]
    {m b n : ℕ} (hn : 0 < n) {p : unitInterval} (hp : p ≠ 0) (g : EpochSample m b n → E) :
    Integrable g (epochMeasure m b n p) ↔
      Summable fun t : ℕ ↦
        (1 - (p : ℝ)) ^ t * (p : ℝ) *
          (∫ ξ, ‖g ⟨t, ξ⟩‖ ∂unifTapeMeasure (t + 1) m b n) := by
  rw [integrable_epochMeasure_iff_geometric hn p g]
  have hmu : geometricMeasure p =
      Measure.sum fun t : ℕ ↦ geometricMeasure p {t} • Measure.dirac t :=
    (Measure.sum_smul_dirac (geometricMeasure p)).symm
  rw [hmu, integrable_sum_dirac_iff (fun t ↦ measure_ne_top _ _)]
  refine summable_congr fun t ↦ ?_
  have hnn_p : 0 ≤ (1 - (p : ℝ)) ^ t * (p : ℝ) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr p.2.2) _) p.2.1
  have hnn_i : 0 ≤ ∫ ξ, ‖g ⟨t, ξ⟩‖ ∂unifTapeMeasure (t + 1) m b n :=
    integral_nonneg fun _ ↦ norm_nonneg _
  rw [geometricMeasure_singleton hp t, ENNReal.toReal_ofReal hnn_p, Real.norm_of_nonneg hnn_i]

/-- Tower identity for `epochMeasure m b n p`: for any integrable `g : EpochSample m b n → E`,
`∫ ω, g ω ∂epochMeasure m b n p` equals
`∫ t, (∫ ξ, g ⟨t, ξ⟩ ∂unifTapeMeasure (t + 1) m b n) ∂geometricMeasure p`. -/
theorem integral_epochMeasure_eq_geometric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m b n : ℕ} (hn : 0 < n) (p : unitInterval)
    {g : EpochSample m b n → E} (hg : Integrable g (epochMeasure m b n p)) :
    ∫ ω, g ω ∂epochMeasure m b n p =
      ∫ t, (∫ ξ, g ⟨t, ξ⟩ ∂unifTapeMeasure (t + 1) m b n) ∂geometricMeasure p := by
  have := measurableSingletonClass_epochSample m b n
  have hg_geom : Integrable (fun t : ℕ ↦
      ∫ ξ, g ⟨t, ξ⟩ ∂unifTapeMeasure (t + 1) m b n) (geometricMeasure p) := by
    have hnorm := (integrable_epochMeasure_iff_geometric hn p g).mp hg
    refine hnorm.mono' MeasureTheory.AEStronglyMeasurable.of_discrete (ae_of_all _ fun t ↦ ?_)
    exact norm_integral_le_integral_norm _
  rw [integral_countable hg, integral_countable hg_geom]
  have hsum_norm : Summable fun e : EpochSample m b n ↦
      (epochMeasure m b n p).real {e} * ‖g e‖ := by
    have h := (integrable_sum_dirac_iff (fun e ↦ epochMeasure_weight_ne_top m b n p e)).mp
      (by simpa [epochMeasure_def] using hg)
    refine h.congr fun e ↦ ?_
    rw [epochMeasure_singleton_real p e, measureReal_def, ENNReal.toReal_div,
      ENNReal.toReal_natCast]
  have hsum_e : Summable fun e : EpochSample m b n ↦ (epochMeasure m b n p).real {e} • g e :=
    Summable.of_norm_bounded hsum_norm fun e ↦ by
      rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
  rw [hsum_e.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  refine tsum_congr fun t ↦ ?_
  rw [tsum_fintype, integral_unifTapeMeasure_eq_avg, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [epochMeasure_singleton_real p ⟨t, ξ⟩, div_eq_mul_inv]

end SamplingMeasures

end Papers.arxiv_2402_02356

end
