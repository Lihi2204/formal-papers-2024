module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Precup and Andrei Stan, "A mutual control
   problem for semilinear systems via fixed point approach", arXiv:2407.21131,
   https://arxiv.org/abs/2407.21131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_21131.BieleckiSpaces

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Operator Estimates, Continuity, and Compactness for Mutual Control

Formalization under standard Lean axioms of the Lipschitz estimates, linear-growth bounds,
continuity, and Arzelà–Ascoli relative compactness for the fixed-point operators `(N₁, N₂)`
supporting Sections 2.3–2.5 of Radu Precup and Andrei Stan, *A mutual control problem for
semilinear systems via fixed point approach* (`arXiv:2407.21131`,
`main.tex`, lines 750–1096).

## Main declarations

* **Mutual-control matrix coefficients and affine bounds**: `Papers.«arxiv-2407.21131».mcA11`,
  `Papers.«arxiv-2407.21131».mcA12`, `Papers.«arxiv-2407.21131».mcA21`,
  `Papers.«arxiv-2407.21131».mcA22`, `Papers.«arxiv-2407.21131».mcMatrix`,
  `Papers.«arxiv-2407.21131».mcEta1`, `Papers.«arxiv-2407.21131».mcEta2`.
* **Lipschitz estimates (`\S 2.3`, `\S 2.5`)**: `Papers.«arxiv-2407.21131».opN₁_lipschitz_le`,
  `Papers.«arxiv-2407.21131».opN₂_lipschitz_bielecki_le`,
  `Papers.«arxiv-2407.21131».opN₂_bielecki_sub_left_fixed_le`.
* **Linear-growth bounds (`\S 2.4`, `\S 2.5`)**: `Papers.«arxiv-2407.21131».opN₁_growth_le`,
  `Papers.«arxiv-2407.21131».opN₂_growth_bielecki_le`.
* **Complete continuity (`\S 2.4`, `\S 2.5`)**: `Papers.«arxiv-2407.21131».continuous_opN₁`,
  `Papers.«arxiv-2407.21131».continuous_opN₂`,
  `Papers.«arxiv-2407.21131».isCompact_closure_opN₁_image_closedBall`,
  `Papers.«arxiv-2407.21131».isCompact_closure_opN₂_image_closedBall`,
  `Papers.«arxiv-2407.21131».isCompact_closure_opN₁_image`,
  `Papers.«arxiv-2407.21131».isCompact_closure_opN₂_image`.

## Paper correspondence

* `main.tex` lines 771–779 (`\eqref{Matrice Mc}`): `mcA11`, `mcA12`, `mcA21`, `mcA22`, `mcMatrix`.
* `main.tex` lines 797–858 (Perov contraction estimates): `opN₁_lipschitz_le`,
  `opN₂_lipschitz_bielecki_le`.
* `main.tex` lines 912–966 (Schauder complete continuity and growth estimates):
  `mcEta1`, `mcEta2`, `opN₁_growth_le`, `opN₂_growth_bielecki_le`, `continuous_opN₁`,
  `continuous_opN₂`, `isCompact_closure_opN₁_image`, `isCompact_closure_opN₂_image`.
* `main.tex` lines 1066–1086 (Avramescu compactness and second-component contraction):
  `isCompact_closure_opN₁_image`, `opN₂_bielecki_sub_left_fixed_le`.
-/

@[expose] public section

namespace Papers.arxiv_2407_21131

open Filter MeasureTheory ProbabilityTheory Real Set Topology

section Coefficients

/-- Top-left coefficient `a₁₁ = T C_A (a + k c C_B)` of the parameterized mutual-control matrix.
-/
def mcA11 (T k C_A C_B a c : ℝ) : ℝ :=
  T * C_A * (a + k * c * C_B)

/-- Definitional equation for `Papers.«arxiv-2407.21131».mcA11`. -/
lemma mcA11_def (T k C_A C_B a c : ℝ) :
    mcA11 T k C_A C_B a c = T * C_A * (a + k * c * C_B) := rfl

/-- Nonnegativity of `mcA11`. -/
theorem mcA11_nonneg {T k C_A C_B a c : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k) (hCA : 0 ≤ C_A)
    (hCB : 0 ≤ C_B) (ha : 0 ≤ a) (hc : 0 ≤ c) : 0 ≤ mcA11 T k C_A C_B a c :=
  mul_nonneg (mul_nonneg hT hCA) (add_nonneg ha (mul_nonneg (mul_nonneg hk hc) hCB))

/-- Top-right base factor `a₁₂ = C_A (b + k d C_B)` of the parameterized mutual-control matrix. -/
def mcA12 (k C_A C_B b d : ℝ) : ℝ :=
  C_A * (b + k * d * C_B)

/-- Definitional equation for `Papers.«arxiv-2407.21131».mcA12`. -/
lemma mcA12_def (k C_A C_B b d : ℝ) :
    mcA12 k C_A C_B b d = C_A * (b + k * d * C_B) := rfl

/-- Nonnegativity of `mcA12`. -/
theorem mcA12_nonneg {k C_A C_B b d : ℝ} (hk : 0 ≤ k) (hCA : 0 ≤ C_A) (hCB : 0 ≤ C_B)
    (hb : 0 ≤ b) (hd : 0 ≤ d) : 0 ≤ mcA12 k C_A C_B b d :=
  mul_nonneg hCA (add_nonneg hb (mul_nonneg (mul_nonneg hk hd) hCB))

/-- Bottom-left coefficient `a₂₁ = c T C_B` of the parameterized mutual-control matrix. -/
def mcA21 (T C_B c : ℝ) : ℝ :=
  c * T * C_B

/-- Definitional equation for `Papers.«arxiv-2407.21131».mcA21`. -/
lemma mcA21_def (T C_B c : ℝ) :
    mcA21 T C_B c = c * T * C_B := rfl

/-- Nonnegativity of `mcA21`. -/
theorem mcA21_nonneg {T C_B c : ℝ} (hT : 0 ≤ T) (hCB : 0 ≤ C_B) (hc : 0 ≤ c) :
    0 ≤ mcA21 T C_B c :=
  mul_nonneg (mul_nonneg hc hT) hCB

/-- Bottom-right base factor `a₂₂ = d C_B` of the parameterized mutual-control matrix. -/
def mcA22 (C_B d : ℝ) : ℝ :=
  d * C_B

/-- Definitional equation for `Papers.«arxiv-2407.21131».mcA22`. -/
lemma mcA22_def (C_B d : ℝ) :
    mcA22 C_B d = d * C_B := rfl

/-- Nonnegativity of `mcA22`. -/
theorem mcA22_nonneg {C_B d : ℝ} (hCB : 0 ≤ C_B) (hd : 0 ≤ d) :
    0 ≤ mcA22 C_B d :=
  mul_nonneg hd hCB

/-- Parameterized `2 × 2` contraction and growth matrix `M(θ)` associated with `(opN₁, opN₂)`. -/
noncomputable def mcMatrix (T k C_A C_B a b c d θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  paramMatrix T (mcA11 T k C_A C_B a c) (mcA12 k C_A C_B b d) (mcA21 T C_B c) (mcA22 C_B d) θ

/-- Definitional equation for `Papers.«arxiv-2407.21131».mcMatrix`. -/
lemma mcMatrix_def (T k C_A C_B a b c d θ : ℝ) :
    mcMatrix T k C_A C_B a b c d θ =
      paramMatrix T (mcA11 T k C_A C_B a c) (mcA12 k C_A C_B b d)
        (mcA21 T C_B c) (mcA22 C_B d) θ := rfl

@[simp, grind =] lemma mcMatrix_zero_zero (T k C_A C_B a b c d θ : ℝ) :
    mcMatrix T k C_A C_B a b c d θ 0 0 = mcA11 T k C_A C_B a c := rfl

@[simp, grind =] lemma mcMatrix_zero_one (T k C_A C_B a b c d θ : ℝ) :
    mcMatrix T k C_A C_B a b c d θ 0 1 = mcA12 k C_A C_B b d * expDiffDiv T θ := rfl

@[simp, grind =] lemma mcMatrix_one_zero (T k C_A C_B a b c d θ : ℝ) :
    mcMatrix T k C_A C_B a b c d θ 1 0 = mcA21 T C_B c := rfl

@[simp, grind =] lemma mcMatrix_one_one (T k C_A C_B a b c d θ : ℝ) :
    mcMatrix T k C_A C_B a b c d θ 1 1 = mcA22 C_B d * oneSubExpNegDiv T θ := rfl

/-- Entrywise nonnegativity of `mcMatrix`. -/
theorem mcMatrix_nonneg {T k C_A C_B a b c d : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k) (hCA : 0 ≤ C_A)
    (hCB : 0 ≤ C_B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (θ : ℝ)
    (i j : Fin 2) : 0 ≤ mcMatrix T k C_A C_B a b c d θ i j :=
  paramMatrix_nonneg hT (mcA11_nonneg hT hk hCA hCB ha hc) (mcA12_nonneg hk hCA hCB hb hd)
    (mcA21_nonneg hT hCB hc) (mcA22_nonneg hCB hd) θ i j

/-- First affine growth offset `η₁ = C_A (k C_B r + k T C_B δ + T γ)` for `opN₁`. -/
def mcEta1 (T k C_A C_B γ δ r : ℝ) : ℝ :=
  C_A * (k * C_B * r + k * T * C_B * δ + T * γ)

/-- Definitional equation for `Papers.«arxiv-2407.21131».mcEta1`. -/
lemma mcEta1_def (T k C_A C_B γ δ r : ℝ) :
    mcEta1 T k C_A C_B γ δ r = C_A * (k * C_B * r + k * T * C_B * δ + T * γ) := rfl

/-- Nonnegativity of `mcEta1`. -/
theorem mcEta1_nonneg {T k C_A C_B γ δ r : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k) (hCA : 0 ≤ C_A)
    (hCB : 0 ≤ C_B) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    0 ≤ mcEta1 T k C_A C_B γ δ r :=
  mul_nonneg hCA (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hk hCB) hr)
    (mul_nonneg (mul_nonneg (mul_nonneg hk hT) hCB) hδ)) (mul_nonneg hT hγ))

/-- Second affine growth offset `η₂ = C_B r + T C_B δ` for `opN₂`. -/
def mcEta2 (T C_B δ r : ℝ) : ℝ :=
  C_B * r + T * C_B * δ

/-- Definitional equation for `Papers.«arxiv-2407.21131».mcEta2`. -/
lemma mcEta2_def (T C_B δ r : ℝ) :
    mcEta2 T C_B δ r = C_B * r + T * C_B * δ := rfl

/-- Nonnegativity of `mcEta2`. -/
theorem mcEta2_nonneg {T C_B δ r : ℝ} (hT : 0 ≤ T) (hCB : 0 ≤ C_B) (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    0 ≤ mcEta2 T C_B δ r :=
  add_nonneg (mul_nonneg hCB hr) (mul_nonneg (mul_nonneg hT hCB) hδ)

end Coefficients

section IntegralHelpers

private lemma integral_const_add_exp (α₁ α₂ θ t : ℝ) :
    ∫ s in (0 : ℝ)..t, (α₁ + α₂ * Real.exp (θ * s)) = α₁ * t + α₂ * expDiffDiv t θ := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ α₁) volume 0 t := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun s : ℝ ↦ α₂ * Real.exp (θ * s)) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_comm t α₁, intervalIntegral.integral_const_mul, ← expDiffDiv_eq_integral]

private lemma exp_neg_mul_integral_const_add_exp_le {α₁ α₂ θ t T : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hθ : 0 ≤ θ) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Real.exp (-θ * t) * ∫ s in (0 : ℝ)..t, (α₁ + α₂ * Real.exp (θ * s)) ≤
      α₁ * T + α₂ * oneSubExpNegDiv T θ := by
  rw [integral_const_add_exp, mul_add]
  have hexp1 : Real.exp (-θ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have ht_le : Real.exp (-θ * t) * (α₁ * t) ≤ α₁ * T :=
    calc Real.exp (-θ * t) * (α₁ * t)
        ≤ 1 * (α₁ * t) := mul_le_mul_of_nonneg_right hexp1 (mul_nonneg hα₁ ht0)
      _ = α₁ * t := one_mul _
      _ ≤ α₁ * T := mul_le_mul_of_nonneg_left htT hα₁
  have he_le : Real.exp (-θ * t) * (α₂ * expDiffDiv t θ) ≤ α₂ * oneSubExpNegDiv T θ := by
    rw [show Real.exp (-θ * t) * (α₂ * expDiffDiv t θ) =
        α₂ * (Real.exp (-θ * t) * expDiffDiv t θ) by ring, exp_neg_mul_expDiffDiv_eq]
    exact mul_le_mul_of_nonneg_left (oneSubExpNegDiv_mono_horizon ht0 htT) hα₂
  exact add_le_add ht_le he_le

private lemma integral_subinterval_const_add_exp_le {α₁ α₂ θ t T : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ∫ s in t..T, (α₁ + α₂ * Real.exp (θ * s)) ≤ α₁ * T + α₂ * expDiffDiv T θ := by
  have hint : IntervalIntegrable (fun s : ℝ ↦ α₁ + α₂ * Real.exp (θ * s)) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have h0t : IntervalIntegrable (fun s : ℝ ↦ α₁ + α₂ * Real.exp (θ * s)) volume 0 t :=
    hint.mono_set (by
      rw [uIcc_of_le (ht0.trans htT), uIcc_of_le ht0]; exact Icc_subset_Icc_right htT)
  have htT_int : IntervalIntegrable (fun s : ℝ ↦ α₁ + α₂ * Real.exp (θ * s)) volume t T :=
    hint.mono_set (by
      rw [uIcc_of_le (ht0.trans htT), uIcc_of_le htT]; exact Icc_subset_Icc_left ht0)
  have h0t_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (α₁ + α₂ * Real.exp (θ * s)) :=
    intervalIntegral.integral_nonneg ht0 fun s _ ↦
      add_nonneg hα₁ (mul_nonneg hα₂ (Real.exp_pos _).le)
  calc ∫ s in t..T, (α₁ + α₂ * Real.exp (θ * s))
      ≤ ∫ s in (0 : ℝ)..T, (α₁ + α₂ * Real.exp (θ * s)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals h0t htT_int]; linarith
    _ = α₁ * T + α₂ * expDiffDiv T θ := integral_const_add_exp α₁ α₂ θ T

private lemma norm_integral_semigroupCLM_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {T C_M a b r : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T) (hr0 : 0 ≤ r) (hrT : r ≤ T)
    (hCM : ∀ t ∈ Icc (-T) T, ‖semigroupCLM M t‖ ≤ C_M)
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : Continuous φ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hbound : ∀ s ∈ Icc a b, ‖φ s‖ ≤ ψ s) :
    ‖∫ s in a..b, semigroupCLM M (r - s) (φ s)‖ ≤ C_M * ∫ s in a..b, ψ s := by
  have hint_norm : IntervalIntegrable (fun s ↦ ‖semigroupCLM M (r - s) (φ s)‖) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hint_ψ : IntervalIntegrable (fun s ↦ C_M * ψ s) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) a b
  have hmono : ∫ s in a..b, ‖semigroupCLM M (r - s) (φ s)‖ ≤ ∫ s in a..b, C_M * ψ s := by
    refine intervalIntegral.integral_mono_on hab hint_norm hint_ψ fun s hs ↦ ?_
    have hT0 : 0 ≤ T := (ha0.trans hab).trans hbT
    have hCM0 : 0 ≤ C_M := nonneg_of_semigroupCLM_bound hT0 hCM
    have hrs : r - s ∈ Icc (-T) T :=
      ⟨by linarith [hs.2.trans hbT], by linarith [ha0.trans hs.1]⟩
    exact (norm_semigroupCLM_apply_le hCM hrs (φ s)).trans
      (mul_le_mul_of_nonneg_left (hbound s hs) hCM0)
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.norm_integral_le_integral_norm hab).trans hmono

private lemma norm_integral_semigroupCLM_comp_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {T C_A C_B r : ℝ} (hT : 0 ≤ T) (hr0 : 0 ≤ r) (hrT : r ≤ T)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : Continuous φ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hbound : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ ψ s) :
    ‖∫ s in (0 : ℝ)..T, semigroupCLM A (r - T) (semigroupCLM B (T - s) (φ s))‖ ≤
      (C_A * C_B) * ∫ s in (0 : ℝ)..T, ψ s := by
  have hint : IntervalIntegrable (fun s ↦ semigroupCLM B (T - s) (φ s)) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hcomm : (∫ s in (0 : ℝ)..T, semigroupCLM A (r - T) (semigroupCLM B (T - s) (φ s))) =
      semigroupCLM A (r - T) (∫ s in (0 : ℝ)..T, semigroupCLM B (T - s) (φ s)) :=
    (semigroupCLM A (r - T)).intervalIntegral_comp_comm hint
  rw [hcomm]
  have hrT_mem : r - T ∈ Icc (-T) T := ⟨by linarith, by linarith⟩
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT hCA
  have hB := norm_integral_semigroupCLM_le B le_rfl hT le_rfl hT le_rfl hCB hφ hψ hbound
  exact (norm_semigroupCLM_apply_le hCA hrT_mem _).trans
    ((mul_le_mul_of_nonneg_left hB hCA0).trans_eq (by ring))

private lemma norm_opN₁_integrand_bound {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {T k C_A C_B : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    {φ₁ φ₂ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    {α₁ α₂ γ₁ β₁ β₂ δ₁ θ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hγ₁ : 0 ≤ γ₁)
    (hbd₁ : ∀ s ∈ Icc 0 T, ‖φ₁ s‖ ≤ α₁ + α₂ * Real.exp (θ * s) + γ₁)
    (hbd₂ : ∀ s ∈ Icc 0 T, ‖φ₂ s‖ ≤ β₁ + β₂ * Real.exp (θ * s) + δ₁)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖k • (∫ s in (0 : ℝ)..T, semigroupCLM A (t - T) (semigroupCLM B (T - s) (φ₂ s))) -
        (∫ s in t..T, semigroupCLM A (t - s) (φ₁ s))‖ ≤
      k * (C_A * C_B) * ((β₁ + δ₁) * T + β₂ * expDiffDiv T θ) +
        C_A * ((α₁ + γ₁) * T + α₂ * expDiffDiv T θ) := by
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT hCA
  have hpsi₁_bd : ∀ s ∈ Icc t T, ‖φ₁ s‖ ≤ (α₁ + γ₁) + α₂ * Real.exp (θ * s) := fun s hs ↦
    (hbd₁ s ⟨ht0.trans hs.1, hs.2⟩).trans_eq (by ring)
  have hpsi₂_bd : ∀ s ∈ Icc 0 T, ‖φ₂ s‖ ≤ (β₁ + δ₁) + β₂ * Real.exp (θ * s) := fun s hs ↦
    (hbd₂ s hs).trans_eq (by ring)
  have hI₂ := norm_integral_semigroupCLM_comp_le A B hT ht0 htT hCA hCB hφ₂ (by fun_prop) hpsi₂_bd
  rw [integral_const_add_exp] at hI₂
  have hI₁ := norm_integral_semigroupCLM_le A ht0 htT le_rfl ht0 htT hCA hφ₁ (by fun_prop) hpsi₁_bd
  have hsub := integral_subinterval_const_add_exp_le (add_nonneg hα₁ hγ₁) hα₂ (θ := θ) ht0 htT
  have hI₁' : ‖∫ s in t..T, semigroupCLM A (t - s) (φ₁ s)‖ ≤
      C_A * ((α₁ + γ₁) * T + α₂ * expDiffDiv T θ) :=
    hI₁.trans (mul_le_mul_of_nonneg_left hsub hCA0)
  have hsmul : ‖k • ∫ s in (0 : ℝ)..T, semigroupCLM A (t - T) (semigroupCLM B (T - s) (φ₂ s))‖ ≤
      k * ((C_A * C_B) * ((β₁ + δ₁) * T + β₂ * expDiffDiv T θ)) := by
    rw [norm_smul, Real.norm_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hI₂ hk
  exact (norm_sub_le _ _).trans (add_le_add (hsmul.trans_eq (by ring)) hI₁')

private lemma bieleckiNorm_integral_semigroupCLM_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {T C_B θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ) (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (v : EuclideanSpace ℝ (Fin n)) (r₀ : ℝ) (hr₀ : 0 ≤ r₀)
    {φ : ℝ → EuclideanSpace ℝ (Fin n)} (hφ : Continuous φ)
    {β₁ β₂ δ₁ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hδ₁ : 0 ≤ δ₁)
    (hbd : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ β₁ + β₂ * Real.exp (θ * s) + δ₁)
    (F : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
    (hF : ∀ t : Icc (0 : ℝ) T,
      ‖F t‖ ≤ r₀ * C_B * ‖v‖ + ‖∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM B ((t : ℝ) - s) (φ s)‖) :
    bieleckiNorm θ T F ≤ C_B * (r₀ * ‖v‖) + C_B * ((β₁ + δ₁) * T + β₂ * oneSubExpNegDiv T θ) := by
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT hCB
  have hrhs0 : 0 ≤ C_B * (r₀ * ‖v‖) + C_B * ((β₁ + δ₁) * T + β₂ * oneSubExpNegDiv T θ) :=
    add_nonneg (mul_nonneg hCB0 (mul_nonneg hr₀ (norm_nonneg v)))
      (mul_nonneg hCB0 (add_nonneg (mul_nonneg (add_nonneg hβ₁ hδ₁) hT)
        (mul_nonneg hβ₂ (oneSubExpNegDiv_nonneg hT θ))))
  rw [bieleckiNorm_le_iff hrhs0]
  intro t
  have hpsi_bd : ∀ s ∈ Icc 0 (t : ℝ), ‖φ s‖ ≤ (β₁ + δ₁) + β₂ * Real.exp (θ * s) := fun s hs ↦
    (hbd s ⟨hs.1, hs.2.trans t.2.2⟩).trans_eq (by ring)
  have hI := norm_integral_semigroupCLM_le B le_rfl t.2.1 t.2.2 t.2.1 t.2.2 hCB hφ
    (by fun_prop) hpsi_bd
  have hexp1 : Real.exp (-θ * (t : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [t.2.1])
  have h1 : Real.exp (-θ * (t : ℝ)) * (r₀ * C_B * ‖v‖) ≤ C_B * (r₀ * ‖v‖) := by
    calc Real.exp (-θ * (t : ℝ)) * (r₀ * C_B * ‖v‖)
        ≤ 1 * (r₀ * C_B * ‖v‖) :=
          mul_le_mul_of_nonneg_right hexp1 (mul_nonneg (mul_nonneg hr₀ hCB0) (norm_nonneg v))
      _ = C_B * (r₀ * ‖v‖) := by ring
  have h2 := exp_neg_mul_integral_const_add_exp_le (add_nonneg hβ₁ hδ₁) hβ₂ hθ t.2.1 t.2.2
  have hF_le := mul_le_mul_of_nonneg_left ((hF t).trans (add_le_add le_rfl hI))
    (Real.exp_pos (-θ * (t : ℝ))).le
  rw [mul_add, mul_left_comm (Real.exp (-θ * (t : ℝ))) C_B] at hF_le
  exact hF_le.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hCB0))

end IntegralHelpers

section OperatorBounds

/-- Pointwise bound on `x` and `y` differences inside `Icc 0 T`. -/
private lemma sub_norm_at_proj_le {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (u u' : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖u (projIcc 0 T hT s) - u' (projIcc 0 T hT s)‖ ≤ ‖u - u'‖ := by
  rw [projIcc_of_mem hT hs]
  exact (u - u').norm_coe_le_norm ⟨s, hs⟩

/-- Pointwise Bielecki bound on `y` differences inside `Icc 0 T`. -/
private lemma sub_norm_at_proj_le_exp {n : ℕ} {T θ : ℝ} (hT : 0 ≤ T)
    (y y' : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ‖y (projIcc 0 T hT s) - y' (projIcc 0 T hT s)‖ ≤
      Real.exp (θ * s) * bieleckiNorm θ T (y - y') := by
  rw [projIcc_of_mem hT hs]
  exact norm_apply_le_exp_mul_bieleckiNorm θ T (y - y') ⟨s, hs⟩

/-- Lipschitz estimate for `opN₁`:
`‖N₁(x, y) - N₁(x', y')‖ ≤ a₁₁ ‖x - x'‖ + a₁₂ * expDiffDiv T θ * bieleckiNorm θ T (y - y')`. -/
theorem opN₁_lipschitz_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_A C_B a b c d θ : ℝ}
    (hT : 0 ≤ T) (hk : 0 ≤ k)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hf_lip : ∀ u u' v v', ‖f (u, v) - f (u', v')‖ ≤ a * ‖u - u'‖ + b * ‖v - v'‖)
    (hg_lip : ∀ u u' v v', ‖g (u, v) - g (u', v')‖ ≤ c * ‖u - u'‖ + d * ‖v - v'‖)
    (β : EuclideanSpace ℝ (Fin n)) (x x' y y' : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    ‖opN₁ A B hf hg T k hT β (x, y) - opN₁ A B hf hg T k hT β (x', y')‖ ≤
      mcA11 T k C_A C_B a c * ‖x - x'‖ +
        (mcA12 k C_A C_B b d * expDiffDiv T θ) * bieleckiNorm θ T (y - y') := by
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT hCB
  have hrhs0 : 0 ≤ mcA11 T k C_A C_B a c * ‖x - x'‖ +
      (mcA12 k C_A C_B b d * expDiffDiv T θ) * bieleckiNorm θ T (y - y') :=
    add_nonneg (mul_nonneg (mcA11_nonneg hT hk hCA0 hCB0 ha hc) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (mcA12_nonneg hk hCA0 hCB0 hb hd) (expDiffDiv_nonneg hT θ))
        (bieleckiNorm_nonneg _ _ _))
  refine (ContinuousMap.norm_le _ hrhs0).mpr fun t ↦ ?_
  let φ₁ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)) -
      f (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s))
  let φ₂ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)) -
      g (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s))
  have hint_g : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - T)
      (semigroupCLM B (T - s) (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s))))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hint_g' : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - T)
      (semigroupCLM B (T - s) (g (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s))))) volume 0 T :=
    Continuous.intervalIntegrable (by fun_prop) 0 T
  have hint_f : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - s)
      (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) volume (t : ℝ) T :=
    Continuous.intervalIntegrable (by fun_prop) (t : ℝ) T
  have hint_f' : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - s)
      (f (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s)))) volume (t : ℝ) T :=
    Continuous.intervalIntegrable (by fun_prop) (t : ℝ) T
  have hdiff_eq : (opN₁ A B hf hg T k hT β (x, y) - opN₁ A B hf hg T k hT β (x', y')) t =
      k • (∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s))) -
        ∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s) := by
    change opN₁Value A B f g T k hT β x y (t : ℝ) -
      opN₁Value A B f g T k hT β x' y' (t : ℝ) = _
    rw [opN₁Value_def, opN₁Value_def]
    have hsub_g : (∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T)
          (semigroupCLM B (T - s) (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s))))) -
        (∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T)
          (semigroupCLM B (T - s) (g (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s))))) =
        ∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s)) := by
      rw [← intervalIntegral.integral_sub hint_g hint_g']
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_sub, ← map_sub]
    have hsub_f : (∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s)
          (f (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) -
        (∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s)
          (f (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s)))) =
        ∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s) := by
      rw [← intervalIntegral.integral_sub hint_f hint_f']
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_sub]
    rw [← hsub_g, ← hsub_f, smul_sub]
    abel
  rw [ContinuousMap.coe_sub, Pi.sub_apply] at hdiff_eq ⊢
  rw [hdiff_eq]
  have hbd₁ : ∀ s ∈ Icc 0 T, ‖φ₁ s‖ ≤
      a * ‖x - x'‖ + (b * bieleckiNorm θ T (y - y')) * Real.exp (θ * s) + 0 := fun s hs ↦ by
    have hl := hf_lip (x (projIcc 0 T hT s)) (x' (projIcc 0 T hT s))
      (y (projIcc 0 T hT s)) (y' (projIcc 0 T hT s))
    have hx_le := sub_norm_at_proj_le hT x x' hs
    have hy_le := sub_norm_at_proj_le_exp (θ := θ) hT y y' hs
    nlinarith [add_zero (a * ‖x - x'‖ + b * (Real.exp (θ * s) * bieleckiNorm θ T (y - y')))]
  have hbd₂ : ∀ s ∈ Icc 0 T, ‖φ₂ s‖ ≤
      c * ‖x - x'‖ + (d * bieleckiNorm θ T (y - y')) * Real.exp (θ * s) + 0 := fun s hs ↦ by
    have hl := hg_lip (x (projIcc 0 T hT s)) (x' (projIcc 0 T hT s))
      (y (projIcc 0 T hT s)) (y' (projIcc 0 T hT s))
    have hx_le := sub_norm_at_proj_le hT x x' hs
    have hy_le := sub_norm_at_proj_le_exp (θ := θ) hT y y' hs
    nlinarith [add_zero (c * ‖x - x'‖ + d * (Real.exp (θ * s) * bieleckiNorm θ T (y - y')))]
  have hmain := norm_opN₁_integrand_bound A B hT hk hCA hCB (by fun_prop) (by fun_prop)
    (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (bieleckiNorm_nonneg _ _ _)) le_rfl
    hbd₁ hbd₂ t.2.1 t.2.2
  refine hmain.trans_eq ?_
  rw [mcA11_def, mcA12_def]
  ring

/-- Helper for Lipschitz estimates of `opN₂` in the Bielecki norm. -/
private theorem opN₂_bielecki_sub_le_of {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) {T C_B c d θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (β : EuclideanSpace ℝ (Fin n)) (x x' y y' : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
    (hg_diff : ∀ s ∈ Icc 0 T,
      ‖g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)) -
          g (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s))‖ ≤
        c * ‖x - x'‖ + d * (Real.exp (θ * s) * bieleckiNorm θ T (y - y'))) :
    bieleckiNorm θ T (opN₂ B hg T hT β (x, y) - opN₂ B hg T hT β (x', y')) ≤
      mcA21 T C_B c * ‖x - x'‖ +
        (mcA22 C_B d * oneSubExpNegDiv T θ) * bieleckiNorm θ T (y - y') := by
  let φ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)) -
      g (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s))
  have hbd : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤
      c * ‖x - x'‖ + (d * bieleckiNorm θ T (y - y')) * Real.exp (θ * s) + 0 := fun s hs ↦
    (hg_diff s hs).trans_eq (by ring)
  have hF : ∀ t : Icc (0 : ℝ) T,
      ‖(opN₂ B hg T hT β (x, y) - opN₂ B hg T hT β (x', y')) t‖ ≤
        0 * C_B * ‖β‖ + ‖∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM B ((t : ℝ) - s) (φ s)‖ := fun t ↦ by
    have hint1 : IntervalIntegrable (fun s ↦ semigroupCLM B ((t : ℝ) - s)
        (g (x (projIcc 0 T hT s), y (projIcc 0 T hT s)))) volume 0 (t : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)
    have hint2 : IntervalIntegrable (fun s ↦ semigroupCLM B ((t : ℝ) - s)
        (g (x' (projIcc 0 T hT s), y' (projIcc 0 T hT s)))) volume 0 (t : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)
    have heq : (opN₂ B hg T hT β (x, y) - opN₂ B hg T hT β (x', y')) t =
        ∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM B ((t : ℝ) - s) (φ s) := by
      rw [ContinuousMap.coe_sub, Pi.sub_apply, opN₂_apply, opN₂_apply, opN₂Value_def,
        opN₂Value_def, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint2]
      exact intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm
    rw [heq, zero_mul, zero_mul, zero_add]
  have hres := bieleckiNorm_integral_semigroupCLM_le B hT hθ hCB β 0 le_rfl (by fun_prop)
    (mul_nonneg hc (norm_nonneg _)) (mul_nonneg hd (bieleckiNorm_nonneg _ _ _)) le_rfl hbd
    (opN₂ B hg T hT β (x, y) - opN₂ B hg T hT β (x', y')) hF
  refine hres.trans_eq ?_
  rw [mcA21_def, mcA22_def]
  ring

/-- Bielecki-norm Lipschitz estimate for `opN₂`:
`bieleckiNorm θ T (N₂(x, y) - N₂(x', y')) ≤ a₂₁ ‖x - x'‖ + a₂₂ * oneSubExpNegDiv T θ *
bieleckiNorm θ T (y - y')`. -/
theorem opN₂_lipschitz_bielecki_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) {T C_B c d θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hg_lip : ∀ u u' v v', ‖g (u, v) - g (u', v')‖ ≤ c * ‖u - u'‖ + d * ‖v - v'‖)
    (β : EuclideanSpace ℝ (Fin n)) (x x' y y' : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    bieleckiNorm θ T (opN₂ B hg T hT β (x, y) - opN₂ B hg T hT β (x', y')) ≤
      mcA21 T C_B c * ‖x - x'‖ +
        (mcA22 C_B d * oneSubExpNegDiv T θ) * bieleckiNorm θ T (y - y') :=
  opN₂_bielecki_sub_le_of B hg hT hθ hCB hc hd β x x' y y' fun s hs ↦ by
    have hl := hg_lip (x (projIcc 0 T hT s)) (x' (projIcc 0 T hT s))
      (y (projIcc 0 T hT s)) (y' (projIcc 0 T hT s))
    have hx_le := sub_norm_at_proj_le hT x x' hs
    have hy_le := sub_norm_at_proj_le_exp (θ := θ) hT y y' hs
    nlinarith

/-- Second-component Bielecki-norm contraction estimate for `opN₂` with fixed first argument. -/
theorem opN₂_bielecki_sub_left_fixed_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) {T C_B d θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B) (hd : 0 ≤ d)
    (hg_lip₂ : ∀ u v v', ‖g (u, v) - g (u, v')‖ ≤ d * ‖v - v'‖)
    (β : EuclideanSpace ℝ (Fin n)) (x y y' : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    bieleckiNorm θ T (opN₂ B hg T hT β (x, y) - opN₂ B hg T hT β (x, y')) ≤
      (d * C_B * oneSubExpNegDiv T θ) * bieleckiNorm θ T (y - y') := by
  have h := opN₂_bielecki_sub_le_of B hg hT hθ hCB le_rfl hd β x x y y' fun s hs ↦ by
    have hl := hg_lip₂ (x (projIcc 0 T hT s)) (y (projIcc 0 T hT s)) (y' (projIcc 0 T hT s))
    have hy_le := sub_norm_at_proj_le_exp (θ := θ) hT y y' hs
    nlinarith
  simpa only [mcA21_def, mcA22_def, zero_mul, zero_add] using h

/-- Linear-growth estimate for `opN₁` combining the uniform norm on `x` and Bielecki norm on `y`.
-/
theorem opN₁_growth_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) {T k C_A C_B a b γ c d δ θ : ℝ}
    (hT : 0 ≤ T) (hk : 0 ≤ k)
    (hCA : ∀ t ∈ Icc (-T) T, ‖semigroupCLM A t‖ ≤ C_A)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : 0 ≤ γ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hf_gr : ∀ u v, ‖f (u, v)‖ ≤ a * ‖u‖ + b * ‖v‖ + γ)
    (hg_gr : ∀ u v, ‖g (u, v)‖ ≤ c * ‖u‖ + d * ‖v‖ + δ)
    (β : EuclideanSpace ℝ (Fin n)) (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    ‖opN₁ A B hf hg T k hT β (x, y)‖ ≤
      mcA11 T k C_A C_B a c * ‖x‖ +
        (mcA12 k C_A C_B b d * expDiffDiv T θ) * bieleckiNorm θ T y +
        mcEta1 T k C_A C_B γ δ ‖β‖ := by
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT hCB
  have hrhs0 : 0 ≤ mcA11 T k C_A C_B a c * ‖x‖ +
      (mcA12 k C_A C_B b d * expDiffDiv T θ) * bieleckiNorm θ T y +
      mcEta1 T k C_A C_B γ δ ‖β‖ :=
    add_nonneg (add_nonneg (mul_nonneg (mcA11_nonneg hT hk hCA0 hCB0 ha hc) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (mcA12_nonneg hk hCA0 hCB0 hb hd) (expDiffDiv_nonneg hT θ))
        (bieleckiNorm_nonneg _ _ _)))
      (mcEta1_nonneg hT hk hCA0 hCB0 hγ hδ (norm_nonneg _))
  refine (ContinuousMap.norm_le _ hrhs0).mpr fun t ↦ ?_
  rw [opN₁_apply, opN₁Value_def, add_sub_assoc]
  have hhom : ‖k • semigroupCLM A ((t : ℝ) - T) (semigroupCLM B T β)‖ ≤
      k * C_A * C_B * ‖β‖ := by
    rw [norm_smul, Real.norm_of_nonneg hk]
    have htT_mem : (t : ℝ) - T ∈ Icc (-T) T := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hT_mem : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
    calc k * ‖semigroupCLM A ((t : ℝ) - T) (semigroupCLM B T β)‖
        ≤ k * (C_A * ‖semigroupCLM B T β‖) :=
          mul_le_mul_of_nonneg_left (norm_semigroupCLM_apply_le hCA htT_mem _) hk
      _ ≤ k * (C_A * (C_B * ‖β‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_semigroupCLM_apply_le hCB hT_mem β) hCA0) hk
      _ = k * C_A * C_B * ‖β‖ := by ring
  let φ₁ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ f (x (projIcc 0 T hT s), y (projIcc 0 T hT s))
  let φ₂ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ g (x (projIcc 0 T hT s), y (projIcc 0 T hT s))
  have hbd₁ : ∀ s ∈ Icc 0 T, ‖φ₁ s‖ ≤ a * ‖x‖ + (b * bieleckiNorm θ T y) * Real.exp (θ * s) + γ :=
    fun s hs ↦ by
      have hl := hf_gr (x (projIcc 0 T hT s)) (y (projIcc 0 T hT s))
      have hx_le : ‖x (projIcc 0 T hT s)‖ ≤ ‖x‖ := by
        rw [projIcc_of_mem hT hs]; exact x.norm_coe_le_norm ⟨s, hs⟩
      have hy_le : ‖y (projIcc 0 T hT s)‖ ≤ Real.exp (θ * s) * bieleckiNorm θ T y := by
        rw [projIcc_of_mem hT hs]; exact norm_apply_le_exp_mul_bieleckiNorm θ T y ⟨s, hs⟩
      nlinarith
  have hbd₂ : ∀ s ∈ Icc 0 T, ‖φ₂ s‖ ≤ c * ‖x‖ + (d * bieleckiNorm θ T y) * Real.exp (θ * s) + δ :=
    fun s hs ↦ by
      have hl := hg_gr (x (projIcc 0 T hT s)) (y (projIcc 0 T hT s))
      have hx_le : ‖x (projIcc 0 T hT s)‖ ≤ ‖x‖ := by
        rw [projIcc_of_mem hT hs]; exact x.norm_coe_le_norm ⟨s, hs⟩
      have hy_le : ‖y (projIcc 0 T hT s)‖ ≤ Real.exp (θ * s) * bieleckiNorm θ T y := by
        rw [projIcc_of_mem hT hs]; exact norm_apply_le_exp_mul_bieleckiNorm θ T y ⟨s, hs⟩
      nlinarith
  have hint := norm_opN₁_integrand_bound A B hT hk hCA hCB (by fun_prop) (by fun_prop)
    (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (bieleckiNorm_nonneg _ _ _)) hγ
    hbd₁ hbd₂ t.2.1 t.2.2
  refine (norm_add_le _ _).trans ((add_le_add hhom hint).trans_eq ?_)
  rw [mcA11_def, mcA12_def, mcEta1_def]
  ring

/-- Linear-growth estimate for `opN₂` in the Bielecki norm combining the uniform norm on `x` and
Bielecki norm on `y`. -/
theorem opN₂_growth_bielecki_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) {T C_B c d δ θ : ℝ} (hT : 0 ≤ T) (hθ : 0 ≤ θ)
    (hCB : ∀ t ∈ Icc (-T) T, ‖semigroupCLM B t‖ ≤ C_B)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hδ : 0 ≤ δ)
    (hg_gr : ∀ u v, ‖g (u, v)‖ ≤ c * ‖u‖ + d * ‖v‖ + δ)
    (β : EuclideanSpace ℝ (Fin n)) (x y : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))) :
    bieleckiNorm θ T (opN₂ B hg T hT β (x, y)) ≤
      mcA21 T C_B c * ‖x‖ +
        (mcA22 C_B d * oneSubExpNegDiv T θ) * bieleckiNorm θ T y +
        mcEta2 T C_B δ ‖β‖ := by
  let φ : ℝ → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ g (x (projIcc 0 T hT s), y (projIcc 0 T hT s))
  have hbd : ∀ s ∈ Icc 0 T, ‖φ s‖ ≤ c * ‖x‖ + (d * bieleckiNorm θ T y) * Real.exp (θ * s) + δ :=
    fun s hs ↦ by
      have hl := hg_gr (x (projIcc 0 T hT s)) (y (projIcc 0 T hT s))
      have hx_le : ‖x (projIcc 0 T hT s)‖ ≤ ‖x‖ := by
        rw [projIcc_of_mem hT hs]; exact x.norm_coe_le_norm ⟨s, hs⟩
      have hy_le : ‖y (projIcc 0 T hT s)‖ ≤ Real.exp (θ * s) * bieleckiNorm θ T y := by
        rw [projIcc_of_mem hT hs]; exact norm_apply_le_exp_mul_bieleckiNorm θ T y ⟨s, hs⟩
      nlinarith
  have hF : ∀ t : Icc (0 : ℝ) T,
      ‖opN₂ B hg T hT β (x, y) t‖ ≤
        1 * C_B * ‖β‖ + ‖∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM B ((t : ℝ) - s) (φ s)‖ := fun t ↦ by
    rw [opN₂_apply, opN₂Value_def, one_mul]
    have ht_mem : (t : ℝ) ∈ Icc (-T) T := ⟨by linarith [t.2.1, hT], t.2.2⟩
    exact (norm_add_le _ _).trans (add_le_add (norm_semigroupCLM_apply_le hCB ht_mem β) le_rfl)
  have hres := bieleckiNorm_integral_semigroupCLM_le B hT hθ hCB β 1 zero_le_one (by fun_prop)
    (mul_nonneg hc (norm_nonneg _)) (mul_nonneg hd (bieleckiNorm_nonneg _ _ _)) hδ hbd
    (opN₂ B hg T hT β (x, y)) hF
  refine hres.trans_eq ?_
  rw [mcA21_def, mcA22_def, mcEta2_def]
  ring

end OperatorBounds

section ContinuityAndCompactness

private lemma prod_eval_mem_closedBall_of_dist_lt {n : ℕ} {T : ℝ}
    {p p₀ : C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)) ×
      C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    (hp : dist p p₀ < min 1 δ) {s : ℝ} (hs : s ∈ Icc 0 T) :
    (p.1 ⟨s, hs⟩, p.2 ⟨s, hs⟩) ∈
        Metric.closedBall 0 (‖p₀.1‖ + 1) ×ˢ Metric.closedBall 0 (‖p₀.2‖ + 1) ∧
      (p₀.1 ⟨s, hs⟩, p₀.2 ⟨s, hs⟩) ∈
        Metric.closedBall 0 (‖p₀.1‖ + 1) ×ˢ Metric.closedBall 0 (‖p₀.2‖ + 1) ∧
      dist (p.1 ⟨s, hs⟩, p.2 ⟨s, hs⟩) (p₀.1 ⟨s, hs⟩, p₀.2 ⟨s, hs⟩) < δ := by
  have h1 : dist p.1 p₀.1 < 1 := (le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have h2 : dist p.2 p₀.2 < 1 := (le_max_right _ _).trans_lt (hp.trans_le (min_le_left _ _))
  have hm1 : ‖p.1 ⟨s, hs⟩‖ ≤ ‖p₀.1‖ + 1 := by
    have hd : dist (p.1 ⟨s, hs⟩) (p₀.1 ⟨s, hs⟩) < 1 :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt h1
    rw [dist_eq_norm] at hd
    calc ‖p.1 ⟨s, hs⟩‖
        = ‖(p.1 ⟨s, hs⟩ - p₀.1 ⟨s, hs⟩) + p₀.1 ⟨s, hs⟩‖ := by rw [sub_add_cancel]
      _ ≤ ‖p.1 ⟨s, hs⟩ - p₀.1 ⟨s, hs⟩‖ + ‖p₀.1 ⟨s, hs⟩‖ := norm_add_le _ _
      _ ≤ 1 + ‖p₀.1‖ := add_le_add hd.le (p₀.1.norm_coe_le_norm _)
      _ = ‖p₀.1‖ + 1 := add_comm _ _
  have hm2 : ‖p.2 ⟨s, hs⟩‖ ≤ ‖p₀.2‖ + 1 := by
    have hd : dist (p.2 ⟨s, hs⟩) (p₀.2 ⟨s, hs⟩) < 1 :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt h2
    rw [dist_eq_norm] at hd
    calc ‖p.2 ⟨s, hs⟩‖
        = ‖(p.2 ⟨s, hs⟩ - p₀.2 ⟨s, hs⟩) + p₀.2 ⟨s, hs⟩‖ := by rw [sub_add_cancel]
      _ ≤ ‖p.2 ⟨s, hs⟩ - p₀.2 ⟨s, hs⟩‖ + ‖p₀.2 ⟨s, hs⟩‖ := norm_add_le _ _
      _ ≤ 1 + ‖p₀.2‖ := add_le_add hd.le (p₀.2.norm_coe_le_norm _)
      _ = ‖p₀.2‖ + 1 := add_comm _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hm1
  · rw [Metric.mem_closedBall, dist_zero_right]; exact hm2
  · rw [Metric.mem_closedBall, dist_zero_right]; exact (p₀.1.norm_coe_le_norm _).trans (by linarith)
  · rw [Metric.mem_closedBall, dist_zero_right]; exact (p₀.2.norm_coe_le_norm _).trans (by linarith)
  · rw [Prod.dist_eq]
    have hd1 : dist (p.1 ⟨s, hs⟩) (p₀.1 ⟨s, hs⟩) < δ :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt
        ((le_max_left _ _).trans_lt (hp.trans_le (min_le_right _ _)))
    have hd2 : dist (p.2 ⟨s, hs⟩) (p₀.2 ⟨s, hs⟩) < δ :=
      (ContinuousMap.dist_apply_le_dist _).trans_lt
        ((le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _)))
    exact max_lt hd1 hd2

/-- Continuity of `opN₁` on `C([0, T]; ℝⁿ) × C([0, T]; ℝⁿ)` when `f` and `g` are continuous. -/
theorem continuous_opN₁ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n)) :
    Continuous (opN₁ A B hf hg T k hT β) := by
  obtain ⟨C_A, hCA⟩ := exists_semigroupCLM_bound A T
  obtain ⟨C_B, hCB⟩ := exists_semigroupCLM_bound B T
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT hCB
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall 0 (‖p₀.1‖ + 1) ×ˢ Metric.closedBall 0 (‖p₀.2‖ + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have huc_f := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hf.continuousOn)
  have huc_g := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hg.continuousOn)
  let denom : ℝ := (|k| * C_A * C_B + C_A + 1) * (T + 1)
  have hdenom : 0 < denom := by positivity
  let η : ℝ := ε / (2 * denom)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ₁, hδ₁, hf_uc⟩ := huc_f η hη
  obtain ⟨δ₂, hδ₂, hg_uc⟩ := huc_g η hη
  refine ⟨min 1 (min δ₁ δ₂), lt_min zero_lt_one (lt_min hδ₁ hδ₂), fun p hp ↦ ?_⟩
  have hbd_f : ∀ s ∈ Icc 0 T,
      ‖f (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)) -
          f (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s))‖ ≤ η := fun s hs ↦ by
    rw [projIcc_of_mem hT hs]
    obtain ⟨hpK, hp0K, hdist⟩ := prod_eval_mem_closedBall_of_dist_lt hp hs
    have hl := hf_uc _ hpK _ hp0K (hdist.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hl
    exact hl.le
  have hbd_g : ∀ s ∈ Icc 0 T,
      ‖g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)) -
          g (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s))‖ ≤ η := fun s hs ↦ by
    rw [projIcc_of_mem hT hs]
    obtain ⟨hpK, hp0K, hdist⟩ := prod_eval_mem_closedBall_of_dist_lt hp hs
    have hl := hg_uc _ hpK _ hp0K (hdist.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at hl
    exact hl.le
  have hdist_le : dist (opN₁ A B hf hg T k hT β p) (opN₁ A B hf hg T k hT β p₀) ≤ ε / 2 := by
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    let φ₁ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ f (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)) -
        f (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s))
    let φ₂ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)) -
        g (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s))
    have hint_g1 : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - T)
        (semigroupCLM B (T - s) (g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)))))
        volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
    have hint_g0 : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - T)
        (semigroupCLM B (T - s) (g (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s)))))
        volume 0 T := Continuous.intervalIntegrable (by fun_prop) 0 T
    have hint_f1 : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - s)
        (f (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)))) volume (t : ℝ) T :=
      Continuous.intervalIntegrable (by fun_prop) (t : ℝ) T
    have hint_f0 : IntervalIntegrable (fun s ↦ semigroupCLM A ((t : ℝ) - s)
        (f (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s)))) volume (t : ℝ) T :=
      Continuous.intervalIntegrable (by fun_prop) (t : ℝ) T
    have heq : (opN₁ A B hf hg T k hT β p - opN₁ A B hf hg T k hT β p₀) t =
        k • (∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s))) -
          ∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s) := by
      rw [ContinuousMap.coe_sub, Pi.sub_apply, opN₁_apply, opN₁_apply, opN₁Value_def,
        opN₁Value_def]
      have hsub_g : (∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T)
            (semigroupCLM B (T - s) (g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s))))) -
          (∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T)
            (semigroupCLM B (T - s) (g (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s))))) =
          ∫ s in (0 : ℝ)..T, semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s)) := by
        rw [← intervalIntegral.integral_sub hint_g1 hint_g0]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [← map_sub, ← map_sub]
      have hsub_f : (∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s)
            (f (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)))) -
          (∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s)
            (f (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s)))) =
          ∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s) := by
        rw [← intervalIntegral.integral_sub hint_f1 hint_f0]
        exact intervalIntegral.integral_congr fun s _ ↦ by rw [← map_sub]
      rw [← hsub_g, ← hsub_f, smul_sub]
      abel
    rw [heq]
    have hsmul_abs :
        ‖k • (∫ s in (0 : ℝ)..T,
            semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s)))‖ =
        ‖|k| • (∫ s in (0 : ℝ)..T,
            semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s)))‖ := by
      simp [norm_smul, abs_abs]
    have hle1 : ‖k • (∫ s in (0 : ℝ)..T,
            semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s))) -
          ∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s)‖ ≤
        (|k| * (C_A * C_B) + C_A) * (η * T) := by
      have h1 : ‖k • (∫ s in (0 : ℝ)..T,
            semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s)))‖ ≤
          |k| * (C_A * C_B) * (η * T) := by
        rw [hsmul_abs, norm_smul, Real.norm_of_nonneg (abs_nonneg k)]
        have hcomp := norm_integral_semigroupCLM_comp_le A B hT t.2.1 t.2.2 hCA hCB
          (φ := φ₂) (by fun_prop) (ψ := fun _ ↦ η) (by fun_prop) fun s hs ↦ hbd_g s hs
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T η] at hcomp
        calc |k| * ‖∫ s in (0 : ℝ)..T,
                semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s))‖
            ≤ |k| * (C_A * C_B * (η * T)) := mul_le_mul_of_nonneg_left hcomp (abs_nonneg k)
          _ = |k| * (C_A * C_B) * (η * T) := by ring
      have h2 : ‖∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s)‖ ≤
          C_A * (η * T) := by
        have hI₁ := norm_integral_semigroupCLM_le A t.2.1 t.2.2 le_rfl t.2.1 t.2.2 hCA
          (φ := φ₁) (by fun_prop) (ψ := fun _ ↦ η) (by fun_prop)
          fun s hs ↦ hbd_f s ⟨t.2.1.trans hs.1, hs.2⟩
        have hsub := integral_subinterval_const_add_exp_le hη.le le_rfl (θ := 0) t.2.1 t.2.2
        simp only [zero_mul, add_zero] at hsub
        exact hI₁.trans (mul_le_mul_of_nonneg_left hsub hCA0)
      calc ‖k • (∫ s in (0 : ℝ)..T,
                semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s))) -
              ∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s)‖
          ≤ ‖k • (∫ s in (0 : ℝ)..T,
                semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s)))‖ +
              ‖∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s)‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add h1 h2
        _ = (|k| * (C_A * C_B) + C_A) * (η * T) := by ring
    have hle2 : (|k| * (C_A * C_B) + C_A) * (η * T) ≤ denom * η := by
      have hfactor : |k| * (C_A * C_B) + C_A ≤ |k| * C_A * C_B + C_A + 1 := by linarith
      have hmul := mul_le_mul hfactor (le_add_of_nonneg_right zero_le_one : T ≤ T + 1) hT
        (by positivity)
      calc (|k| * (C_A * C_B) + C_A) * (η * T)
          = (|k| * (C_A * C_B) + C_A) * T * η := by ring
        _ ≤ (|k| * C_A * C_B + C_A + 1) * (T + 1) * η :=
            mul_le_mul_of_nonneg_right hmul hη.le
        _ = denom * η := rfl
    have hη_eq : denom * η = ε / 2 := by
      dsimp [η]
      field_simp [hdenom.ne']
    exact hle1.trans (hle2.trans_eq hη_eq)
  exact hdist_le.trans_lt (half_lt_self hε)

/-- Continuity of `opN₂` on `C([0, T]; ℝⁿ) × C([0, T]; ℝⁿ)` when `g` is continuous. -/
theorem continuous_opN₂ {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n)) :
    Continuous (opN₂ B hg T hT β) := by
  obtain ⟨C_B, hCB⟩ := exists_semigroupCLM_bound B T
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT hCB
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall 0 (‖p₀.1‖ + 1) ×ˢ Metric.closedBall 0 (‖p₀.2‖ + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have huc_g := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hg.continuousOn)
  let denom : ℝ := (C_B + 1) * (T + 1)
  have hdenom : 0 < denom := by positivity
  let η : ℝ := ε / (2 * denom)
  have hη : 0 < η := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hg_uc⟩ := huc_g η hη
  refine ⟨min 1 δ, lt_min zero_lt_one hδ, fun p hp ↦ ?_⟩
  have hbd_g : ∀ s ∈ Icc 0 T,
      ‖g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)) -
          g (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s))‖ ≤ η := fun s hs ↦ by
    rw [projIcc_of_mem hT hs]
    obtain ⟨hpK, hp0K, hdist⟩ := prod_eval_mem_closedBall_of_dist_lt hp hs
    have hl := hg_uc _ hpK _ hp0K hdist
    rw [dist_eq_norm] at hl
    exact hl.le
  have hdist_le : dist (opN₂ B hg T hT β p) (opN₂ B hg T hT β p₀) ≤ ε / 2 := by
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    let φ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)) -
        g (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s))
    have hint1 : IntervalIntegrable (fun s ↦ semigroupCLM B ((t : ℝ) - s)
        (g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s)))) volume 0 (t : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)
    have hint0 : IntervalIntegrable (fun s ↦ semigroupCLM B ((t : ℝ) - s)
        (g (p₀.1 (projIcc 0 T hT s), p₀.2 (projIcc 0 T hT s)))) volume 0 (t : ℝ) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (t : ℝ)
    have heq : (opN₂ B hg T hT β p - opN₂ B hg T hT β p₀) t =
        ∫ s in (0 : ℝ)..(t : ℝ), semigroupCLM B ((t : ℝ) - s) (φ s) := by
      rw [ContinuousMap.coe_sub, Pi.sub_apply, opN₂_apply, opN₂_apply, opN₂Value_def,
        opN₂Value_def, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hint1 hint0]
      exact intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm
    rw [heq]
    have hI := norm_integral_semigroupCLM_le B le_rfl t.2.1 t.2.2 t.2.1 t.2.2 hCB
      (φ := φ) (by fun_prop) (ψ := fun _ ↦ η) (by fun_prop)
      fun s hs ↦ hbd_g s ⟨hs.1, hs.2.trans t.2.2⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (t : ℝ) η] at hI
    have hmul : C_B * (η * (t : ℝ)) ≤ denom * η := by
      calc C_B * (η * (t : ℝ)) = (C_B * (t : ℝ)) * η := by ring
        _ ≤ ((C_B + 1) * (T + 1)) * η := by
            refine mul_le_mul_of_nonneg_right ?_ hη.le
            exact mul_le_mul (by linarith) (t.2.2.trans (by linarith)) t.2.1 (by positivity)
        _ = denom * η := rfl
    have hη_eq : denom * η = ε / 2 := by dsimp [η]; field_simp [hdenom.ne']
    exact hI.trans (hmul.trans_eq hη_eq)
  exact hdist_le.trans_lt (half_lt_self hε)

private lemma isCompact_closure_of_uniform_bound_and_deriv_bound {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {α : Type*} (S : Set α) (F : α → C(Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin n)))
    {R_out L_out : ℝ}
    (hval : ∀ p ∈ S, ∀ t : Icc (0 : ℝ) T, ‖F p t‖ ≤ R_out)
    (hderiv : ∀ p ∈ S, ∀ t : Icc (0 : ℝ) T, ∃ d : EuclideanSpace ℝ (Fin n),
      HasDerivWithinAt (fun s ↦ F p (projIcc 0 T hT s)) d (Icc 0 T) (t : ℝ) ∧ ‖d‖ ≤ L_out) :
    IsCompact (closure (F '' S)) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin n))
  let A : Set (BoundedContinuousFunction (Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin n))) :=
    e '' (F '' S)
  have h_in_s : ∀ (u : BoundedContinuousFunction (Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin n)))
      (t : Icc (0 : ℝ) T),
      u ∈ A → u t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_out := by
    rintro _ t ⟨g, ⟨p, hp, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hval p hp t
  have h_equi : Equicontinuous (fun u : A ↦ (u : Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin n))) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ L_out * r) ?_ _ ?_
    · have hlim : Tendsto (fun r : ℝ ↦ L_out * r) (𝓝 0) (𝓝 (L_out * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      simpa only [mul_zero] using hlim
    · rintro t₁ t₂ ⟨_, g, ⟨p, hp, rfl⟩, rfl⟩
      choose d hd_deriv hd_norm using fun t : Icc (0 : ℝ) T ↦ hderiv p hp t
      let d' : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ d (projIcc 0 T hT r)
      have hdw : ∀ s ∈ Icc 0 T,
          HasDerivWithinAt (fun r ↦ F p (projIcc 0 T hT r)) (d' s) (Icc 0 T) s := fun s hs ↦ by
        have h := hd_deriv ⟨s, hs⟩
        dsimp only [d']
        rwa [projIcc_of_mem hT hs]
      have hdb : ∀ s ∈ Icc 0 T, ‖d' s‖ ≤ L_out := fun s hs ↦ by
        dsimp only [d']; exact hd_norm (projIcc 0 T hT s)
      have hmvt := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
        hdw hdb t₂.2 t₁.2
      rw [projIcc_of_mem hT t₁.2, projIcc_of_mem hT t₂.2] at hmvt
      change dist (F p t₁) (F p t₂) ≤ L_out * dist t₁ t₂
      rw [dist_eq_norm, Subtype.dist_eq, Real.dist_eq]
      exact hmvt
  have hA_comp : IsCompact (closure A) :=
    BoundedContinuousFunction.arzela_ascoli (Metric.closedBall 0 R_out)
      (isCompact_closedBall 0 R_out) A h_in_s h_equi
  have he_img_base : e.symm '' A = F '' S := by
    ext u
    simp only [A, Set.mem_image]
    constructor
    · rintro ⟨w, ⟨g, hg, rfl⟩, rfl⟩
      rwa [e.symm_apply_apply]
    · intro hu
      exact ⟨e u, ⟨u, hu, rfl⟩, e.symm_apply_apply u⟩
  have he_img : e.symm.toHomeomorph '' closure A = closure (F '' S) := by
    rw [e.symm.toHomeomorph.image_closure A]
    change closure (e.symm '' A) = closure (F '' S)
    rw [he_img_base]
  rw [← he_img]
  exact hA_comp.image e.symm.toHomeomorph.continuous

private lemma continuousOn_bounded_on_closedBall_prod {n : ℕ}
    {h : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hh : Continuous h) (M₁ M₂ : ℝ) :
    ∃ M ≥ 0, ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖u‖ ≤ M₁ → ‖v‖ ≤ M₂ → ‖h (u, v)‖ ≤ M := by
  let K : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    Metric.closedBall 0 (max M₁ 0) ×ˢ Metric.closedBall 0 (max M₂ 0)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun u v hu hv ↦ ?_⟩
  have hmem : (u, v) ∈ K := by
    refine ⟨?_, ?_⟩ <;> rw [Metric.mem_closedBall, dist_zero_right]
    · exact hu.trans (le_max_left _ _)
    · exact hv.trans (le_max_left _ _)
  exact (hM (u, v) hmem).trans (le_max_left _ _)

/-- Relative compactness of the closure of the image of
`closedBall 0 M₁ ×ˢ closedBall 0 M₂` under `opN₁`. -/
theorem isCompact_closure_opN₁_image_closedBall {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T)
    (β : EuclideanSpace ℝ (Fin n)) (M₁ M₂ : ℝ) :
    IsCompact (closure (opN₁ A B hf hg T k hT β ''
      (Metric.closedBall 0 M₁ ×ˢ Metric.closedBall 0 M₂))) := by
  obtain ⟨C_A, hCA⟩ := exists_semigroupCLM_bound A T
  obtain ⟨C_B, hCB⟩ := exists_semigroupCLM_bound B T
  have hCA0 : 0 ≤ C_A := nonneg_of_semigroupCLM_bound hT hCA
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT hCB
  obtain ⟨Mf, hMf, hbd_f⟩ := continuousOn_bounded_on_closedBall_prod hf M₁ M₂
  obtain ⟨Mg, hMg, hbd_g⟩ := continuousOn_bounded_on_closedBall_prod hg M₁ M₂
  let R_out : ℝ := |k| * C_A * C_B * ‖β‖ + |k| * (C_A * C_B) * (Mg * T) + C_A * (Mf * T)
  let L_out : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * R_out + Mf
  have hval : ∀ p ∈ Metric.closedBall 0 M₁ ×ˢ Metric.closedBall 0 M₂, ∀ t : Icc (0 : ℝ) T,
      ‖opN₁ A B hf hg T k hT β p t‖ ≤ R_out := fun p hp t ↦ by
    rcases hp with ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have hhom : ‖k • semigroupCLM A ((t : ℝ) - T) (semigroupCLM B T β)‖ ≤
        |k| * C_A * C_B * ‖β‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have htT_mem : (t : ℝ) - T ∈ Icc (-T) T := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      have hT_mem : T ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
      calc |k| * ‖semigroupCLM A ((t : ℝ) - T) (semigroupCLM B T β)‖
          ≤ |k| * (C_A * (C_B * ‖β‖)) := mul_le_mul_of_nonneg_left
            ((norm_semigroupCLM_apply_le hCA htT_mem _).trans
              (mul_le_mul_of_nonneg_left (norm_semigroupCLM_apply_le hCB hT_mem β) hCA0))
            (abs_nonneg k)
        _ = |k| * C_A * C_B * ‖β‖ := by ring
    let φ₁ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ f (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s))
    let φ₂ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s))
    have hI₂ := norm_integral_semigroupCLM_comp_le A B hT t.2.1 t.2.2 hCA hCB (φ := φ₂)
      (by fun_prop) (ψ := fun _ ↦ Mg) (by fun_prop) fun s hs ↦ by
        dsimp [φ₂]
        rw [projIcc_of_mem hT hs]
        exact hbd_g _ _ ((p.1.norm_coe_le_norm ⟨s, hs⟩).trans hx)
          ((p.2.norm_coe_le_norm ⟨s, hs⟩).trans hy)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm T Mg] at hI₂
    have hI₁ := norm_integral_semigroupCLM_le A t.2.1 t.2.2 le_rfl t.2.1 t.2.2 hCA (φ := φ₁)
      (by fun_prop) (ψ := fun _ ↦ Mf) (by fun_prop) fun s hs ↦ by
        dsimp [φ₁]
        have hs0T : s ∈ Icc 0 T := ⟨t.2.1.trans hs.1, hs.2⟩
        rw [projIcc_of_mem hT hs0T]
        exact hbd_f _ _ ((p.1.norm_coe_le_norm ⟨s, hs0T⟩).trans hx)
          ((p.2.norm_coe_le_norm ⟨s, hs0T⟩).trans hy)
    have hsub := integral_subinterval_const_add_exp_le hMf le_rfl (θ := 0) t.2.1 t.2.2
    simp only [zero_mul, add_zero] at hsub
    have hI₁' : ‖∫ s in (t : ℝ)..T, semigroupCLM A ((t : ℝ) - s) (φ₁ s)‖ ≤ C_A * (Mf * T) :=
      hI₁.trans (mul_le_mul_of_nonneg_left hsub hCA0)
    rw [opN₁_apply, opN₁Value_def, add_sub_assoc]
    have hsmul : ‖k • ∫ s in (0 : ℝ)..T,
          semigroupCLM A ((t : ℝ) - T) (semigroupCLM B (T - s) (φ₂ s))‖ ≤
        |k| * (C_A * C_B) * (Mg * T) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left hI₂ (abs_nonneg k)).trans_eq (by ring)
    exact (norm_add_le _ _).trans
      ((add_le_add hhom ((norm_sub_le _ _).trans (add_le_add hsmul hI₁'))).trans_eq (by ring))
  refine isCompact_closure_of_uniform_bound_and_deriv_bound hT
    (Metric.closedBall 0 M₁ ×ˢ Metric.closedBall 0 M₂) (opN₁ A B hf hg T k hT β)
    (L_out := L_out) hval ?_
  intro p hp t
  have hval_t : ‖opN₁Value A B f g T k hT β p.1 p.2 (t : ℝ)‖ ≤ R_out := by
    change ‖opN₁ A B hf hg T k hT β p t‖ ≤ R_out
    exact hval p hp t
  rcases hp with ⟨hx, hy⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  have hd := (hasDerivAt_opN₁Value A B hf hg T k hT β p.1 p.2 (t : ℝ)).hasDerivWithinAt
    (s := Icc 0 T)
  have hcongr : EqOn (opN₁Value A B f g T k hT β p.1 p.2)
      (fun s ↦ opN₁ A B hf hg T k hT β p (projIcc 0 T hT s)) (Icc 0 T) := fun s hs ↦ by
    dsimp only
    rw [projIcc_of_mem hT hs, opN₁_apply]
  have hdw := hd.congr (fun s hs ↦ (hcongr hs).symm) (hcongr t.2).symm
  refine ⟨_, hdw, ?_⟩
  have hf_t : ‖f (p.1 (projIcc 0 T hT (t : ℝ)), p.2 (projIcc 0 T hT (t : ℝ)))‖ ≤ Mf := by
    rw [projIcc_of_mem hT t.2]
    exact hbd_f _ _ ((p.1.norm_coe_le_norm t).trans hx) ((p.2.norm_coe_le_norm t).trans hy)
  have hA_t : ‖-(Matrix.toEuclideanCLM (𝕜 := ℝ) A
      (opN₁Value A B f g T k hT β p.1 p.2 (t : ℝ)))‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * R_out := by
    rw [norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hval_t (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add hA_t hf_t)

/-- Relative compactness of the closure of the image of `closedBall 0 M₁ ×ˢ closedBall 0 M₂`
under `opN₂`. -/
theorem isCompact_closure_opN₂_image_closedBall {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) (β : EuclideanSpace ℝ (Fin n)) (M₁ M₂ : ℝ) :
    IsCompact (closure (opN₂ B hg T hT β ''
      (Metric.closedBall 0 M₁ ×ˢ Metric.closedBall 0 M₂))) := by
  obtain ⟨C_B, hCB⟩ := exists_semigroupCLM_bound B T
  have hCB0 : 0 ≤ C_B := nonneg_of_semigroupCLM_bound hT hCB
  obtain ⟨Mg, hMg, hbd_g⟩ := continuousOn_bounded_on_closedBall_prod hg M₁ M₂
  let R_out : ℝ := C_B * ‖β‖ + C_B * (Mg * T)
  let L_out : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * R_out + Mg
  have hval : ∀ p ∈ Metric.closedBall 0 M₁ ×ˢ Metric.closedBall 0 M₂, ∀ t : Icc (0 : ℝ) T,
      ‖opN₂ B hg T hT β p t‖ ≤ R_out := fun p hp t ↦ by
    rcases hp with ⟨hx, hy⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    have ht_mem : (t : ℝ) ∈ Icc (-T) T := ⟨by linarith [t.2.1, hT], t.2.2⟩
    let φ : ℝ → EuclideanSpace ℝ (Fin n) :=
      fun s ↦ g (p.1 (projIcc 0 T hT s), p.2 (projIcc 0 T hT s))
    have hI := norm_integral_semigroupCLM_le B le_rfl t.2.1 t.2.2 t.2.1 t.2.2 hCB (φ := φ)
      (by fun_prop) (ψ := fun _ ↦ Mg) (by fun_prop) fun s hs ↦ by
        dsimp [φ]
        have hs0T : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
        rw [projIcc_of_mem hT hs0T]
        exact hbd_g _ _ ((p.1.norm_coe_le_norm ⟨s, hs0T⟩).trans hx)
          ((p.2.norm_coe_le_norm ⟨s, hs0T⟩).trans hy)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (t : ℝ) Mg] at hI
    have hI' : C_B * (Mg * (t : ℝ)) ≤ C_B * (Mg * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.2.2 hMg) hCB0
    rw [opN₂_apply, opN₂Value_def]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_semigroupCLM_apply_le hCB ht_mem β) (hI.trans hI'))
  refine isCompact_closure_of_uniform_bound_and_deriv_bound hT
    (Metric.closedBall 0 M₁ ×ˢ Metric.closedBall 0 M₂) (opN₂ B hg T hT β)
    (L_out := L_out) hval ?_
  intro p hp t
  have hval_t : ‖opN₂Value B g T hT β p.1 p.2 (t : ℝ)‖ ≤ R_out := by
    change ‖opN₂ B hg T hT β p t‖ ≤ R_out
    exact hval p hp t
  rcases hp with ⟨hx, hy⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx hy
  have hd := (hasDerivAt_opN₂Value B hg T hT β p.1 p.2 (t : ℝ)).hasDerivWithinAt (s := Icc 0 T)
  have hcongr : EqOn (opN₂Value B g T hT β p.1 p.2)
      (fun s ↦ opN₂ B hg T hT β p (projIcc 0 T hT s)) (Icc 0 T) := fun s hs ↦ by
    dsimp only; rw [projIcc_of_mem hT hs, opN₂_apply]
  refine ⟨_, hd.congr (fun s hs ↦ (hcongr hs).symm) (hcongr t.2).symm, ?_⟩
  have hg_t : ‖g (p.1 (projIcc 0 T hT (t : ℝ)), p.2 (projIcc 0 T hT (t : ℝ)))‖ ≤ Mg := by
    rw [projIcc_of_mem hT t.2]
    exact hbd_g _ _ ((p.1.norm_coe_le_norm t).trans hx) ((p.2.norm_coe_le_norm t).trans hy)
  have hB_t : ‖-(Matrix.toEuclideanCLM (𝕜 := ℝ) B
      (opN₂Value B g T hT β p.1 p.2 (t : ℝ)))‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * R_out := by
    rw [norm_neg]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left hval_t (norm_nonneg _))
  exact (norm_add_le _ _).trans (add_le_add hB_t hg_t)

/-- Relative compactness of `opN₁` on `closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂` when `0 ≤ θ`. -/
theorem isCompact_closure_opN₁_image {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {f g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : Continuous f) (hg : Continuous g) (T k : ℝ) (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 ≤ θ)
    (β : EuclideanSpace ℝ (Fin n)) (R₁ R₂ : ℝ) :
    IsCompact (closure (opN₁ A B hf hg T k hT β ''
      (Metric.closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂))) := by
  let M₂ : ℝ := Real.exp (θ * T) * max R₂ 0
  have hsub : bieleckiBall (E := EuclideanSpace ℝ (Fin n)) θ T R₂ ⊆ Metric.closedBall 0 M₂ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_exp_mul_of_mem_bieleckiBall hθ (le_max_right R₂ 0)
      ((mem_bieleckiBall_iff θ T (max R₂ 0) y).mpr
        (((mem_bieleckiBall_iff θ T R₂ y).mp hy).trans (le_max_left R₂ 0)))
  have hcomp := isCompact_closure_opN₁_image_closedBall A B hf hg T k hT β R₁ M₂
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_mono (image_mono (prod_mono Subset.rfl hsub)))

/-- Relative compactness of `opN₂` on `closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂` when `0 ≤ θ`. -/
theorem isCompact_closure_opN₂_image {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    {g : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous g) (T : ℝ) (hT : 0 ≤ T) {θ : ℝ} (hθ : 0 ≤ θ)
    (β : EuclideanSpace ℝ (Fin n)) (R₁ R₂ : ℝ) :
    IsCompact (closure (opN₂ B hg T hT β ''
      (Metric.closedBall 0 R₁ ×ˢ bieleckiBall θ T R₂))) := by
  let M₂ : ℝ := Real.exp (θ * T) * max R₂ 0
  have hsub : bieleckiBall (E := EuclideanSpace ℝ (Fin n)) θ T R₂ ⊆ Metric.closedBall 0 M₂ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_le_exp_mul_of_mem_bieleckiBall hθ (le_max_right R₂ 0)
      ((mem_bieleckiBall_iff θ T (max R₂ 0) y).mpr
        (((mem_bieleckiBall_iff θ T R₂ y).mp hy).trans (le_max_left R₂ 0)))
  have hcomp := isCompact_closure_opN₂_image_closedBall B hg T hT β R₁ M₂
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_mono (image_mono (prod_mono Subset.rfl hsub)))

end ContinuityAndCompactness

end Papers.arxiv_2407_21131
