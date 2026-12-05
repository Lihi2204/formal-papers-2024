module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić,
"Robust Control Barrier Function Design for High Relative Degree Systems:
Application to Unknown Moving Obstacle Collision Avoidance", arXiv:2412.03678
(2024-12-04), https://arxiv.org/abs/2412.03678. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_03678.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Nominal and Smooth Robust CBF Backstepping Chains and QP-KKT Controllers

Formalization of the nominal CBF backstepping design and quadratic program (QP) safety filter in
Section 4 (`\label{qp-backstep}`), together with the smooth Robust CBF (sRCBF) backstepping
chain, initial gain conditions, robust QP, and explicit Karush–Kuhn–Tucker (KKT) control law in
Section 5 (`\label{extention}`) of Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić,
*Robust Control Barrier Function Design for High Relative Degree Systems: Application to Unknown
Moving Obstacle Collision Avoidance* (`arXiv:2412.03678`).

## Main declarations

* **Nominal CBF backstepping chain & QP (`\label{qp-backstep}`)**:
  `ODE.nominalBackstepStep`, `ODE.nominalBackstepChain`, `ODE.contDiff_nominalBackstepChain`,
  `ODE.contDiff_one_nominalBackstepChain`, `ODE.differentiable_nominalBackstepChain`,
  `ODE.neg_mul_le_lieDeriv_add_lieDerivMap_of_nonneg_nominalBackstepChain_one`,
  `ODE.isControlBarrier_of_nonneg_nominalBackstepChain_one`, `ODE.IsNominalInitialGain`,
  `ODE.IsNominalInitialGain.pos_of_lt`, `ODE.IsNominalInitialGain.gain_pos`,
  `ODE.nominalQPFeasibleSet`, `ODE.nominalEtaTerm`, `ODE.nominalCBFControlLaw`,
  `ODE.nominalCBFControlLaw_mem_nominalQPFeasibleSet`, `ODE.isMinOn_nominalCBFControlLaw`,
  `ODE.eq_nominalCBFControlLaw_of_isMinOn`,
  `ODE.nominalQPFeasibleSet_eq_empty_of_lieDerivMap_eq_zero`.
* **Robust sRCBF backstepping chain & QP-KKT law (`\label{extention}`)**:
  `ODE.robustBackstepStep`, `ODE.robustBackstepChain`, `ODE.robustBackstepChain_zero_dist`,
  `ODE.contDiff_robustBackstepChain`, `ODE.contDiff_one_robustBackstepChain`,
  `ODE.differentiable_robustBackstepChain`, `ODE.IsRobustInitialGain`,
  `ODE.IsRobustInitialGain.pos_of_lt`, `ODE.IsRobustInitialGain.gain_pos`,
  `ODE.isRobustInitialGain_zero_dist_iff`, `ODE.etaTerm`, `ODE.robustQPFeasibleSet`,
  `ODE.sRCBFControlLaw`, `ODE.sRCBFControlLaw_of_nonneg`, `ODE.sRCBFControlLaw_of_neg`,
  `ODE.sRCBFControlLaw_eq_min`, `ODE.sRCBFControlLaw_mem_robustQPFeasibleSet`,
  `ODE.isMinOn_sRCBFControlLaw`, `ODE.eq_sRCBFControlLaw_of_isMinOn`,
  `ODE.robustQPFeasibleSet_eq_empty_of_lieDerivMap_eq_zero`,
  `ODE.lieDeriv_disturbed_sRCBFControlLaw_ge`, `ODE.continuousOn_sRCBFControlLaw`.
* **Concrete `EuclideanSpace ℝ (Fin 2)` witnesses**:
  `ODE.exists_robustBackstep_active_witness_fin_two`,
  `ODE.exists_robustQP_infeasible_witness_fin_two`.

## Source correspondence

* Specification file: `root.tex` (`arXiv:2412.03678`),
  Section 4 (`\label{qp-backstep}`, lines 185–243) and Section 5 (`\label{extention}`,
  lines 245–296).
* Nominal backstepping step and chain (`\eqref{h2}`, lines 200–226):
  `ODE.nominalBackstepStep`, `ODE.nominalBackstepChain`,
  `ODE.neg_mul_le_lieDeriv_add_lieDerivMap_of_nonneg_nominalBackstepChain_one`,
  `ODE.isControlBarrier_of_nonneg_nominalBackstepChain_one`.
* Nominal initial positivity & gain condition (`\label{assume_pos_init}`, lines 210–230):
  `ODE.IsNominalInitialGain`, `ODE.IsNominalInitialGain.pos_of_lt`,
  `ODE.IsNominalInitialGain.gain_pos`.
* Nominal QP (`\eqref{qp_og}`, lines 236–243):
  `ODE.nominalQPFeasibleSet`, `ODE.nominalEtaTerm`, `ODE.nominalCBFControlLaw`.
* Robust sRCBF backstepping chain and initial gain (`\eqref{chain_1}`, `\eqref{chain_2}`,
  `\eqref{initial_gain}`, lines 269–275): `ODE.robustBackstepStep`, `ODE.robustBackstepChain`,
  `ODE.contDiff_robustBackstepChain`, `ODE.IsRobustInitialGain`.
* Robust QP and explicit KKT control law (`\eqref{qp}`, `\eqref{qp1}`, `\eqref{control}`,
  lines 277–295): `ODE.etaTerm`, `ODE.robustQPFeasibleSet`, `ODE.sRCBFControlLaw`,
  `ODE.sRCBFControlLaw_mem_robustQPFeasibleSet`, `ODE.isMinOn_sRCBFControlLaw`,
  `ODE.eq_sRCBFControlLaw_of_isMinOn`, `ODE.lieDeriv_disturbed_sRCBFControlLaw_ge`,
  `ODE.continuousOn_sRCBFControlLaw`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology ODE
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_03678

/-! ## 1. Halfspace Minimum-Norm Projection -/

section HalfspaceProjection

private def halfspaceProj {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a u₀ : U) (b : ℝ) : U :=
  if 0 ≤ ⟪a, u₀⟫ + b then u₀ else u₀ - ((⟪a, u₀⟫ + b) / ‖a‖ ^ 2) • a

private lemma mem_halfspaceProj {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a u₀ : U} {b : ℝ} (ha : a ≠ 0) :
    0 ≤ ⟪a, halfspaceProj a u₀ b⟫ + b := by
  by_cases hη : 0 ≤ ⟪a, u₀⟫ + b
  · simp [halfspaceProj, hη]
  · have hnorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    simp only [halfspaceProj, hη, ↓reduceIte, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm]
    linarith

private lemma inner_halfspaceProj_sub_nonneg {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {a u₀ u : U} {b : ℝ} (ha : a ≠ 0) (hu : 0 ≤ ⟪a, u⟫ + b) :
    0 ≤ ⟪halfspaceProj a u₀ b - u₀, u - halfspaceProj a u₀ b⟫ := by
  by_cases hη : 0 ≤ ⟪a, u₀⟫ + b
  · simp [halfspaceProj, hη]
  · have hηlt : ⟪a, u₀⟫ + b < 0 := lt_of_not_ge hη
    have hnorm : ‖a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
    have heq0 : ⟪a, halfspaceProj a u₀ b⟫ + b = 0 := by
      simp only [halfspaceProj, hη, ↓reduceIte, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hnorm]
      ring
    have hainner : 0 ≤ ⟪a, u - halfspaceProj a u₀ b⟫ := by
      rw [inner_sub_right]
      linarith [hu, heq0]
    have hdiff : halfspaceProj a u₀ b - u₀ = (-((⟪a, u₀⟫ + b) / ‖a‖ ^ 2)) • a := by
      simp only [halfspaceProj, hη, ↓reduceIte, sub_sub_cancel_left, neg_smul]
    have hcoeff : 0 ≤ -((⟪a, u₀⟫ + b) / ‖a‖ ^ 2) :=
      neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hηlt.le (sq_nonneg _))
    rw [hdiff, inner_smul_left]
    exact mul_nonneg hcoeff hainner

private lemma halfspace_ne_zero_of_mem {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {a u₀ u : U} {b : ℝ} (hu : 0 ≤ ⟪a, u⟫ + b) (hη : ⟪a, u₀⟫ + b < 0) :
    a ≠ 0 := by
  intro ha
  subst ha
  simp only [inner_zero_left, zero_add] at hu hη
  linarith

private lemma isMinOn_halfspaceProj {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (a u₀ : U) (b : ℝ) :
    IsMinOn (fun u ↦ ‖u - u₀‖ ^ 2) {u : U | 0 ≤ ⟪a, u⟫ + b} (halfspaceProj a u₀ b) := by
  intro u hu
  change 0 ≤ ⟪a, u⟫ + b at hu
  by_cases hη : 0 ≤ ⟪a, u₀⟫ + b
  · simp [halfspaceProj, hη]
  · have ha : a ≠ 0 := halfspace_ne_zero_of_mem hu (lt_of_not_ge hη)
    have hinner := inner_halfspaceProj_sub_nonneg (u₀ := u₀) ha hu
    have hsplit : u - u₀ = (u - halfspaceProj a u₀ b) + (halfspaceProj a u₀ b - u₀) := by
      abel
    have hsq : ‖u - u₀‖ ^ 2 =
        ‖u - halfspaceProj a u₀ b‖ ^ 2 +
          2 * ⟪u - halfspaceProj a u₀ b, halfspaceProj a u₀ b - u₀⟫ +
          ‖halfspaceProj a u₀ b - u₀‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]
    rw [real_inner_comm] at hinner
    change ‖halfspaceProj a u₀ b - u₀‖ ^ 2 ≤ ‖u - u₀‖ ^ 2
    rw [hsq]
    linarith [sq_nonneg ‖u - halfspaceProj a u₀ b‖, hinner]

private lemma eq_halfspaceProj_of_isMinOn {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {a u₀ u : U} {b : ℝ} (hu : 0 ≤ ⟪a, u⟫ + b)
    (hmin : IsMinOn (fun v ↦ ‖v - u₀‖ ^ 2) {v : U | 0 ≤ ⟪a, v⟫ + b} u) :
    u = halfspaceProj a u₀ b := by
  by_cases hη : 0 ≤ ⟪a, u₀⟫ + b
  · have hle : ‖u - u₀‖ ^ 2 ≤ ‖u₀ - u₀‖ ^ 2 := hmin hη
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hle
    have hnorm0 : ‖u - u₀‖ = 0 := by nlinarith [norm_nonneg (u - u₀)]
    rw [halfspaceProj, ite_eq_left_iff.mpr (fun h ↦ (h hη).elim), ← sub_eq_zero, ← norm_eq_zero]
    exact hnorm0
  · have ha : a ≠ 0 := halfspace_ne_zero_of_mem hu (lt_of_not_ge hη)
    have hmem : halfspaceProj a u₀ b ∈ {v : U | 0 ≤ ⟪a, v⟫ + b} := mem_halfspaceProj ha
    have hle : ‖u - u₀‖ ^ 2 ≤ ‖halfspaceProj a u₀ b - u₀‖ ^ 2 := hmin hmem
    have hinner := inner_halfspaceProj_sub_nonneg (u₀ := u₀) ha hu
    have hsplit : u - u₀ = (u - halfspaceProj a u₀ b) + (halfspaceProj a u₀ b - u₀) := by
      abel
    have hsq : ‖u - u₀‖ ^ 2 =
        ‖u - halfspaceProj a u₀ b‖ ^ 2 +
          2 * ⟪u - halfspaceProj a u₀ b, halfspaceProj a u₀ b - u₀⟫ +
          ‖halfspaceProj a u₀ b - u₀‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]
    rw [real_inner_comm] at hinner
    have hsq0 : ‖u - halfspaceProj a u₀ b‖ ^ 2 ≤ 0 := by
      rw [hsq] at hle
      linarith
    have hnorm0 : ‖u - halfspaceProj a u₀ b‖ = 0 := by
      nlinarith [norm_nonneg (u - halfspaceProj a u₀ b)]
    rwa [← sub_eq_zero, ← norm_eq_zero]

private lemma halfspace_eq_empty_of_eq_zero {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] {a u₀ : U} {b : ℝ} (ha : a = 0) (hη : ⟪a, u₀⟫ + b < 0) :
    {u : U | 0 ≤ ⟪a, u⟫ + b} = ∅ := by
  ext u
  simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
  rw [ha, inner_zero_left, zero_add] at hη ⊢
  exact hη

end HalfspaceProjection

/-! ## 2. Nominal CBF Backstepping Chain and Quadratic Program -/

section NominalBackstepping

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Single nominal CBF backstepping step `c * h(x) + L_f h(x)`. -/
def nominalBackstepStep (f : E → E) (c : ℝ) (h : E → ℝ) (x : E) : ℝ :=
  c * h x + lieDeriv f h x

theorem nominalBackstepStep_def (f : E → E) (c : ℝ) (h : E → ℝ) (x : E) :
    nominalBackstepStep f c h x = c * h x + lieDeriv f h x := rfl

@[simp, grind =] theorem nominalBackstepStep_apply (f : E → E) (c : ℝ) (h : E → ℝ) (x : E) :
    nominalBackstepStep f c h x = c * h x + lieDeriv f h x := rfl

/-- Nominal CBF backstepping chain indexed from `0`: index `0` is `h₁`, and index `k + 1` is
`c k * h_k(x) + L_f h_k(x)`. -/
def nominalBackstepChain (f : E → E) (c : ℕ → ℝ) (h₁ : E → ℝ) : ℕ → E → ℝ
  | 0 => h₁
  | k + 1 => nominalBackstepStep f (c k) (nominalBackstepChain f c h₁ k)

theorem nominalBackstepChain_def (f : E → E) (c : ℕ → ℝ) (h₁ : E → ℝ) :
    nominalBackstepChain f c h₁ = fun
      | 0 => h₁
      | k + 1 => nominalBackstepStep f (c k) (nominalBackstepChain f c h₁ k) := by
  ext k x
  cases k <;> rfl

@[simp, grind =] theorem nominalBackstepChain_zero (f : E → E) (c : ℕ → ℝ) (h₁ : E → ℝ) :
    nominalBackstepChain f c h₁ 0 = h₁ := rfl

@[simp, grind =] theorem nominalBackstepChain_succ (f : E → E) (c : ℕ → ℝ) (h₁ : E → ℝ)
    (k : ℕ) :
    nominalBackstepChain f c h₁ (k + 1) =
      nominalBackstepStep f (c k) (nominalBackstepChain f c h₁ k) := rfl

private lemma coe_le_cast_sub_one {m n : ℕ} (h : m + 1 ≤ n) :
    (m : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) - 1 := by
  have h1 : m ≤ n - 1 := by omega
  change ((m : ℕ∞) : WithTop ℕ∞) ≤ ((n : ℕ∞) : WithTop ℕ∞) - ((1 : ℕ∞) : WithTop ℕ∞)
  rw [← WithTop.coe_sub, ← Nat.cast_one, ← ENat.natCast_sub]
  exact Nat.cast_le.mpr h1

/-- Smoothness propagation along `ODE.nominalBackstepChain`: if `k + m ≤ n`, `h₁` is `C^n`, and
`f` is `C^{n-1}`, then the `k`-th nominal backstepping barrier is `C^m`. -/
theorem contDiff_nominalBackstepChain {f : E → E} {c : ℕ → ℝ} {h₁ : E → ℝ} {n k m : ℕ}
    (hkm : k + m ≤ n) (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) :
    ContDiff ℝ m (nominalBackstepChain f c h₁ k) := by
  induction k generalizing m with
  | zero =>
    exact hh₁.of_le (Nat.cast_le.mpr (by omega : m ≤ n))
  | succ k ih =>
    have hih : ContDiff ℝ (m + 1 : ℕ) (nominalBackstepChain f c h₁ k) := ih (m := m + 1) (by omega)
    rw [Nat.cast_succ] at hih
    have hcm : ContDiff ℝ m (fun x ↦ c k * nominalBackstepChain f c h₁ k x) :=
      contDiff_const.mul (hih.of_le (by simp))
    have hfm : ContDiff ℝ m f := hf.of_le (coe_le_cast_sub_one (by omega : m + 1 ≤ n))
    have hlie : ContDiff ℝ m (lieDeriv f (nominalBackstepChain f c h₁ k)) :=
      ContDiff.lieDeriv hih hfm
    have hstep : nominalBackstepChain f c h₁ (k + 1) =
        fun x ↦ c k * nominalBackstepChain f c h₁ k x +
          lieDeriv f (nominalBackstepChain f c h₁ k) x := by
      ext x
      simp only [nominalBackstepChain_succ, nominalBackstepStep_apply]
    rw [hstep]
    exact hcm.add hlie

/-- `C^1` regularity of each `k`-th nominal backstepping barrier for `k < n`. -/
theorem contDiff_one_nominalBackstepChain {f : E → E} {c : ℕ → ℝ} {h₁ : E → ℝ} {n k : ℕ}
    (hk : k < n) (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) :
    ContDiff ℝ 1 (nominalBackstepChain f c h₁ k) :=
  contDiff_nominalBackstepChain (Nat.succ_le_of_lt hk) hh₁ hf

/-- Differentiability of each `k`-th nominal backstepping barrier for `k < n`. -/
theorem differentiable_nominalBackstepChain {f : E → E} {c : ℕ → ℝ} {h₁ : E → ℝ} {n k : ℕ}
    (hk : k < n) (hh₁ : ContDiff ℝ n h₁) (hf : ContDiff ℝ (n - 1) f) :
    Differentiable ℝ (nominalBackstepChain f c h₁ k) :=
  (contDiff_one_nominalBackstepChain hk hh₁ hf).differentiable one_ne_zero

/-- Pointwise backstepping implication: if `0 ≤ h₂ x` and `L_g h₁(x) = 0`, then
`-(c 0 * h₁ x) ≤ L_f h₁(x) + L_g h₁(x) u` for every `u : U`. -/
theorem neg_mul_le_lieDeriv_add_lieDerivMap_of_nonneg_nominalBackstepChain_one
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {c : ℕ → ℝ} {h₁ : E → ℝ} {x : E} (u : U)
    (h2 : 0 ≤ nominalBackstepChain f c h₁ 1 x) (hg : lieDerivMap g h₁ x = 0) :
    -(c 0 * h₁ x) ≤ lieDeriv f h₁ x + lieDerivMap g h₁ x u := by
  simp only [nominalBackstepChain_succ, nominalBackstepChain_zero,
    nominalBackstepStep_apply] at h2
  rw [hg, zero_apply, add_zero]
  linarith

/-- Global CBF implication for the first nominal backstepping step: if `0 < c 0`, `h₁` is `C^1`,
and `0 ≤ h₂ x` everywhere, then `h₁` is a `ODE.IsControlBarrier`. -/
theorem isControlBarrier_of_nonneg_nominalBackstepChain_one
    {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : E → E} {g : E → U →L[ℝ] E} {c : ℕ → ℝ} {h₁ : E → ℝ}
    (hc₀ : 0 < c 0) (hh₁ : ContDiff ℝ 1 h₁)
    (h2 : ∀ x, 0 ≤ nominalBackstepChain f c h₁ 1 x) :
    IsControlBarrier f g h₁ := by
  rw [isControlBarrier_iff_exists]
  refine ⟨hh₁, fun r ↦ c 0 * r, isExtendedClassKInf_mul_left hc₀, fun x ↦ ?_⟩
  by_cases hg : lieDerivMap g h₁ x = 0
  · exact ⟨0, neg_mul_le_lieDeriv_add_lieDerivMap_of_nonneg_nominalBackstepChain_one 0 (h2 x) hg⟩
  · obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hg
    refine ⟨((-(c 0 * h₁ x) - lieDeriv f h₁ x) / lieDerivMap g h₁ x v) • v, ?_⟩
    simp only [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
    linarith

/-- Nominal backstepping initial positivity and gain condition up to order `n`: `0 < h₁ x₀` and
`max 0 (-L_f h_k(x₀) / h_k(x₀)) < c k` for all `k < n - 1`. -/
def IsNominalInitialGain (f : E → E) (c : ℕ → ℝ) (h₁ : E → ℝ) (n : ℕ) (x₀ : E) : Prop :=
  0 < h₁ x₀ ∧
    ∀ k < n - 1,
      max 0 (-lieDeriv f (nominalBackstepChain f c h₁ k) x₀ /
        nominalBackstepChain f c h₁ k x₀) < c k

theorem isNominalInitialGain_def (f : E → E) (c : ℕ → ℝ) (h₁ : E → ℝ) (n : ℕ) (x₀ : E) :
    IsNominalInitialGain f c h₁ n x₀ =
      (0 < h₁ x₀ ∧
        ∀ k < n - 1,
          max 0 (-lieDeriv f (nominalBackstepChain f c h₁ k) x₀ /
            nominalBackstepChain f c h₁ k x₀) < c k) := rfl

@[simp, grind =] theorem isNominalInitialGain_iff {f : E → E} {c : ℕ → ℝ} {h₁ : E → ℝ}
    {n : ℕ} {x₀ : E} :
    IsNominalInitialGain f c h₁ n x₀ ↔
      0 < h₁ x₀ ∧
        ∀ k < n - 1,
          max 0 (-lieDeriv f (nominalBackstepChain f c h₁ k) x₀ /
            nominalBackstepChain f c h₁ k x₀) < c k := Iff.rfl

namespace IsNominalInitialGain

/-- Every barrier `h_k` (`k < n`) in the nominal chain is strictly positive at `x₀`. -/
theorem pos_of_lt {f : E → E} {c : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {x₀ : E}
    (hg : IsNominalInitialGain f c h₁ n x₀) {k : ℕ} (hk : k < n) :
    0 < nominalBackstepChain f c h₁ k x₀ := by
  induction k with
  | zero => exact hg.1
  | succ k ih =>
    have hk1 : k < n - 1 := Nat.lt_sub_of_add_lt hk
    have hpos : 0 < nominalBackstepChain f c h₁ k x₀ := ih (Nat.lt_of_succ_lt hk)
    have hgain : -lieDeriv f (nominalBackstepChain f c h₁ k) x₀ /
        nominalBackstepChain f c h₁ k x₀ < c k :=
      (le_max_right _ _).trans_lt (hg.2 k hk1)
    rw [div_lt_iff₀ hpos] at hgain
    simp only [nominalBackstepChain_succ, nominalBackstepStep_apply]
    linarith

/-- Every nominal backstepping gain `c k` (`k < n - 1`) is strictly positive. -/
theorem gain_pos {f : E → E} {c : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {x₀ : E}
    (hg : IsNominalInitialGain f c h₁ n x₀) {k : ℕ} (hk : k < n - 1) :
    0 < c k :=
  (le_max_left 0 _).trans_lt (hg.2 k hk)

end IsNominalInitialGain

section NominalQP

/-- Feasible control set `{u | -cₙ * hₙ x ≤ L_f hₙ(x) + L_g hₙ(x) u}` for the nominal CBF-QP. -/
def nominalQPFeasibleSet {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ) (x : E) : Set U :=
  {u : U | -cₙ * hₙ x ≤ lieDeriv f hₙ x + lieDerivMap g hₙ x u}

theorem nominalQPFeasibleSet_def {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ) (x : E) :
    nominalQPFeasibleSet f g cₙ hₙ x =
      {u : U | -cₙ * hₙ x ≤ lieDeriv f hₙ x + lieDerivMap g hₙ x u} := rfl

@[simp, grind =] theorem mem_nominalQPFeasibleSet_iff {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] {f : E → E} {g : E → U →L[ℝ] E} {cₙ : ℝ} {hₙ : E → ℝ} {x : E} {u : U} :
    u ∈ nominalQPFeasibleSet f g cₙ hₙ x ↔
      -cₙ * hₙ x ≤ lieDeriv f hₙ x + lieDerivMap g hₙ x u := Iff.rfl

/-- Nominal QP safety margin `L_f hₙ(x) + L_g hₙ(x) u₀ + cₙ * hₙ x` evaluated at `u₀`. -/
def nominalEtaTerm {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) : ℝ :=
  lieDeriv f hₙ x + lieDerivMap g hₙ x u₀ + cₙ * hₙ x

theorem nominalEtaTerm_def {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    nominalEtaTerm f g cₙ hₙ x u₀ =
      lieDeriv f hₙ x + lieDerivMap g hₙ x u₀ + cₙ * hₙ x := rfl

@[simp, grind =] theorem nominalEtaTerm_apply {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    nominalEtaTerm f g cₙ hₙ x u₀ =
      lieDeriv f hₙ x + lieDerivMap g hₙ x u₀ + cₙ * hₙ x := rfl

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Explicit KKT solution of the nominal CBF-QP minimizing `‖u - u₀‖²` subject to
`ODE.nominalQPFeasibleSet`. -/
def nominalCBFControlLaw (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ) (x : E)
    (u₀ : U) : U :=
  if 0 ≤ nominalEtaTerm f g cₙ hₙ x u₀ then u₀
  else u₀ - (nominalEtaTerm f g cₙ hₙ x u₀ / ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x

theorem nominalCBFControlLaw_def (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ) (x : E)
    (u₀ : U) :
    nominalCBFControlLaw f g cₙ hₙ x u₀ =
      if 0 ≤ nominalEtaTerm f g cₙ hₙ x u₀ then u₀
      else
        u₀ - (nominalEtaTerm f g cₙ hₙ x u₀ / ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x :=
  rfl

@[simp, grind =] theorem nominalCBFControlLaw_apply (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ)
    (hₙ : E → ℝ) (x : E) (u₀ : U) :
    nominalCBFControlLaw f g cₙ hₙ x u₀ =
      if 0 ≤ nominalEtaTerm f g cₙ hₙ x u₀ then u₀
      else
        u₀ - (nominalEtaTerm f g cₙ hₙ x u₀ / ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x :=
  rfl

private lemma nominalQPFeasibleSet_eq_halfspace (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ)
    (hₙ : E → ℝ) (x : E) :
    nominalQPFeasibleSet f g cₙ hₙ x =
      {u : U | 0 ≤ ⟪lieDerivDual g hₙ x, u⟫ + (lieDeriv f hₙ x + cₙ * hₙ x)} := by
  ext u
  rw [mem_nominalQPFeasibleSet_iff, Set.mem_ofPred_eq, inner_lieDerivDual]
  constructor <;> intro h <;> linarith

private lemma nominalEtaTerm_eq_inner (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ)
    (x : E) (u₀ : U) :
    nominalEtaTerm f g cₙ hₙ x u₀ =
      ⟪lieDerivDual g hₙ x, u₀⟫ + (lieDeriv f hₙ x + cₙ * hₙ x) := by
  rw [nominalEtaTerm_apply, inner_lieDerivDual]
  ring

private lemma nominalCBFControlLaw_eq_halfspaceProj (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ)
    (hₙ : E → ℝ) (x : E) (u₀ : U) :
    nominalCBFControlLaw f g cₙ hₙ x u₀ =
      halfspaceProj (lieDerivDual g hₙ x) u₀ (lieDeriv f hₙ x + cₙ * hₙ x) := by
  rw [nominalCBFControlLaw_apply, halfspaceProj, ← nominalEtaTerm_eq_inner, norm_lieDerivDual]

/-- When `ODE.nominalEtaTerm ≥ 0`, `ODE.nominalCBFControlLaw` keeps the nominal input `u₀`. -/
theorem nominalCBFControlLaw_of_nonneg {f : E → E} {g : E → U →L[ℝ] E} {cₙ : ℝ} {hₙ : E → ℝ}
    {x : E} {u₀ : U} (hη : 0 ≤ nominalEtaTerm f g cₙ hₙ x u₀) :
    nominalCBFControlLaw f g cₙ hₙ x u₀ = u₀ := by
  simp only [nominalCBFControlLaw_apply, hη, ↓reduceIte]

/-- When `ODE.nominalEtaTerm < 0`, `ODE.nominalCBFControlLaw` applies the minimal-norm override. -/
theorem nominalCBFControlLaw_of_neg {f : E → E} {g : E → U →L[ℝ] E} {cₙ : ℝ} {hₙ : E → ℝ}
    {x : E} {u₀ : U} (hη : nominalEtaTerm f g cₙ hₙ x u₀ < 0) :
    nominalCBFControlLaw f g cₙ hₙ x u₀ =
      u₀ - (nominalEtaTerm f g cₙ hₙ x u₀ / ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x := by
  simp only [nominalCBFControlLaw_apply, not_le_of_gt hη, ↓reduceIte]

/-- Whenever `L_g hₙ(x) ≠ 0`, `ODE.nominalCBFControlLaw` belongs to `ODE.nominalQPFeasibleSet`. -/
theorem nominalCBFControlLaw_mem_nominalQPFeasibleSet (f : E → E) (g : E → U →L[ℝ] E)
    (cₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) (hg : lieDerivMap g hₙ x ≠ 0) :
    nominalCBFControlLaw f g cₙ hₙ x u₀ ∈ nominalQPFeasibleSet f g cₙ hₙ x := by
  rw [nominalQPFeasibleSet_eq_halfspace, nominalCBFControlLaw_eq_halfspaceProj]
  exact mem_halfspaceProj ((lieDerivDual_eq_zero_iff g hₙ x).not.mpr hg)

/-- `ODE.nominalCBFControlLaw` minimizes `u ↦ ‖u - u₀‖²` over `ODE.nominalQPFeasibleSet`. -/
theorem isMinOn_nominalCBFControlLaw (f : E → E) (g : E → U →L[ℝ] E) (cₙ : ℝ) (hₙ : E → ℝ)
    (x : E) (u₀ : U) :
    IsMinOn (fun u ↦ ‖u - u₀‖ ^ 2) (nominalQPFeasibleSet f g cₙ hₙ x)
      (nominalCBFControlLaw f g cₙ hₙ x u₀) := by
  rw [nominalQPFeasibleSet_eq_halfspace, nominalCBFControlLaw_eq_halfspaceProj]
  exact isMinOn_halfspaceProj (lieDerivDual g hₙ x) u₀ (lieDeriv f hₙ x + cₙ * hₙ x)

/-- Uniqueness of the nominal QP minimizer: every feasible minimizer of `‖v - u₀‖²` equals
`ODE.nominalCBFControlLaw`. -/
theorem eq_nominalCBFControlLaw_of_isMinOn {f : E → E} {g : E → U →L[ℝ] E} {cₙ : ℝ} {hₙ : E → ℝ}
    {x : E} {u₀ u : U} (hu : u ∈ nominalQPFeasibleSet f g cₙ hₙ x)
    (hmin : IsMinOn (fun v ↦ ‖v - u₀‖ ^ 2) (nominalQPFeasibleSet f g cₙ hₙ x) u) :
    u = nominalCBFControlLaw f g cₙ hₙ x u₀ := by
  rw [nominalQPFeasibleSet_eq_halfspace] at hu hmin
  rw [nominalCBFControlLaw_eq_halfspaceProj]
  exact eq_halfspaceProj_of_isMinOn hu hmin

/-- If `L_g hₙ(x) = 0` and `ODE.nominalEtaTerm < 0`, the nominal QP feasible set is empty. -/
theorem nominalQPFeasibleSet_eq_empty_of_lieDerivMap_eq_zero {f : E → E} {g : E → U →L[ℝ] E}
    {cₙ : ℝ} {hₙ : E → ℝ} {x : E} {u₀ : U} (hg : lieDerivMap g hₙ x = 0)
    (hη : nominalEtaTerm f g cₙ hₙ x u₀ < 0) :
    nominalQPFeasibleSet f g cₙ hₙ x = ∅ := by
  rw [nominalQPFeasibleSet_eq_halfspace]
  rw [nominalEtaTerm_eq_inner] at hη
  exact halfspace_eq_empty_of_eq_zero ((lieDerivDual_eq_zero_iff g hₙ x).mpr hg) hη

end NominalQP

end NominalBackstepping

/-! ## 3. Robust sRCBF Backstepping Chain and QP-KKT Control Law -/

section RobustBackstepping

section Chain

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Single smooth Robust CBF (sRCBF) backstepping step
`c * h(x) + L_f h(x) - M * √(ε + ‖L_p h(x)‖²)`. -/
def robustBackstepStep (f : E → E) (p : E → W →L[ℝ] E) (M c ε : ℝ) (h : E → ℝ) (x : E) : ℝ :=
  c * h x + lieDeriv f h x - M * smoothRegNorm p h ε x

theorem robustBackstepStep_def (f : E → E) (p : E → W →L[ℝ] E) (M c ε : ℝ) (h : E → ℝ)
    (x : E) :
    robustBackstepStep f p M c ε h x = c * h x + lieDeriv f h x - M * smoothRegNorm p h ε x :=
  rfl

@[simp, grind =] theorem robustBackstepStep_apply (f : E → E) (p : E → W →L[ℝ] E) (M c ε : ℝ)
    (h : E → ℝ) (x : E) :
    robustBackstepStep f p M c ε h x = c * h x + lieDeriv f h x - M * smoothRegNorm p h ε x :=
  rfl

/-- Smooth Robust CBF backstepping chain indexed from `0`: index `0` is `h₁`, and index `k + 1`
is `c k * h_k(x) + L_f h_k(x) - M * smoothRegNorm p h_k (ε k) x`. -/
def robustBackstepChain (f : E → E) (p : E → W →L[ℝ] E) (M : ℝ) (c ε : ℕ → ℝ)
    (h₁ : E → ℝ) : ℕ → E → ℝ
  | 0 => h₁
  | k + 1 => robustBackstepStep f p M (c k) (ε k) (robustBackstepChain f p M c ε h₁ k)

theorem robustBackstepChain_def (f : E → E) (p : E → W →L[ℝ] E) (M : ℝ) (c ε : ℕ → ℝ)
    (h₁ : E → ℝ) :
    robustBackstepChain f p M c ε h₁ = fun
      | 0 => h₁
      | k + 1 => robustBackstepStep f p M (c k) (ε k) (robustBackstepChain f p M c ε h₁ k) := by
  ext k x
  cases k <;> rfl

@[simp, grind =] theorem robustBackstepChain_zero (f : E → E) (p : E → W →L[ℝ] E) (M : ℝ)
    (c ε : ℕ → ℝ) (h₁ : E → ℝ) :
    robustBackstepChain f p M c ε h₁ 0 = h₁ := rfl

@[simp, grind =] theorem robustBackstepChain_succ (f : E → E) (p : E → W →L[ℝ] E) (M : ℝ)
    (c ε : ℕ → ℝ) (h₁ : E → ℝ) (k : ℕ) :
    robustBackstepChain f p M c ε h₁ (k + 1) =
      robustBackstepStep f p M (c k) (ε k) (robustBackstepChain f p M c ε h₁ k) := rfl

/-- At zero disturbance bound `M = 0`, `ODE.robustBackstepChain` reduces to
`ODE.nominalBackstepChain`. -/
theorem robustBackstepChain_zero_dist (f : E → E) (p : E → W →L[ℝ] E) (c ε : ℕ → ℝ)
    (h₁ : E → ℝ) (k : ℕ) :
    robustBackstepChain f p 0 c ε h₁ k = nominalBackstepChain f c h₁ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    simp [ih]

/-- Smooth Robust CBF initial positivity and gain condition up to order `n`: `0 < h₁ x₀` and
`max 0 ((-L_f h_k(x₀) + M * δ_k(x₀)) / h_k(x₀)) < c k` for all `k < n - 1`. -/
def IsRobustInitialGain (f : E → E) (p : E → W →L[ℝ] E) (M : ℝ) (c ε : ℕ → ℝ)
    (h₁ : E → ℝ) (n : ℕ) (x₀ : E) : Prop :=
  0 < h₁ x₀ ∧
    ∀ k < n - 1,
      max 0 ((-lieDeriv f (robustBackstepChain f p M c ε h₁ k) x₀ +
          M * smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) x₀) /
        robustBackstepChain f p M c ε h₁ k x₀) < c k

theorem isRobustInitialGain_def (f : E → E) (p : E → W →L[ℝ] E) (M : ℝ) (c ε : ℕ → ℝ)
    (h₁ : E → ℝ) (n : ℕ) (x₀ : E) :
    IsRobustInitialGain f p M c ε h₁ n x₀ =
      (0 < h₁ x₀ ∧
        ∀ k < n - 1,
          max 0 ((-lieDeriv f (robustBackstepChain f p M c ε h₁ k) x₀ +
              M * smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) x₀) /
            robustBackstepChain f p M c ε h₁ k x₀) < c k) := rfl

@[simp, grind =] theorem isRobustInitialGain_iff {f : E → E} {p : E → W →L[ℝ] E} {M : ℝ}
    {c ε : ℕ → ℝ} {h₁ : E → ℝ} {n : ℕ} {x₀ : E} :
    IsRobustInitialGain f p M c ε h₁ n x₀ ↔
      0 < h₁ x₀ ∧
        ∀ k < n - 1,
          max 0 ((-lieDeriv f (robustBackstepChain f p M c ε h₁ k) x₀ +
              M * smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) x₀) /
            robustBackstepChain f p M c ε h₁ k x₀) < c k := Iff.rfl

namespace IsRobustInitialGain

/-- Every barrier `h_k` (`k < n`) in the robust backstepping chain is strictly positive at `x₀`. -/
theorem pos_of_lt {f : E → E} {p : E → W →L[ℝ] E} {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ}
    {n : ℕ} {x₀ : E} (hg : IsRobustInitialGain f p M c ε h₁ n x₀) {k : ℕ} (hk : k < n) :
    0 < robustBackstepChain f p M c ε h₁ k x₀ := by
  induction k with
  | zero => exact hg.1
  | succ k ih =>
    have hk1 : k < n - 1 := Nat.lt_sub_of_add_lt hk
    have hpos : 0 < robustBackstepChain f p M c ε h₁ k x₀ := ih (Nat.lt_of_succ_lt hk)
    have hgain : (-lieDeriv f (robustBackstepChain f p M c ε h₁ k) x₀ +
          M * smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) x₀) /
        robustBackstepChain f p M c ε h₁ k x₀ < c k :=
      (le_max_right _ _).trans_lt (hg.2 k hk1)
    rw [div_lt_iff₀ hpos] at hgain
    simp only [robustBackstepChain_succ, robustBackstepStep_apply]
    linarith

/-- Every robust backstepping gain `c k` (`k < n - 1`) is strictly positive. -/
theorem gain_pos {f : E → E} {p : E → W →L[ℝ] E} {M : ℝ} {c ε : ℕ → ℝ} {h₁ : E → ℝ}
    {n : ℕ} {x₀ : E} (hg : IsRobustInitialGain f p M c ε h₁ n x₀) {k : ℕ} (hk : k < n - 1) :
    0 < c k :=
  (le_max_left 0 _).trans_lt (hg.2 k hk)

end IsRobustInitialGain

/-- At zero disturbance bound `M = 0`, `ODE.IsRobustInitialGain` reduces to
`ODE.IsNominalInitialGain`. -/
theorem isRobustInitialGain_zero_dist_iff {f : E → E} {p : E → W →L[ℝ] E} {c ε : ℕ → ℝ}
    {h₁ : E → ℝ} {n : ℕ} {x₀ : E} :
    IsRobustInitialGain f p 0 c ε h₁ n x₀ ↔ IsNominalInitialGain f c h₁ n x₀ := by
  simp only [isRobustInitialGain_iff, isNominalInitialGain_iff, robustBackstepChain_zero_dist,
    zero_mul, add_zero]

end Chain

section ChainContDiff

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Smoothness propagation along `ODE.robustBackstepChain` on a real Hilbert disturbance space `W`:
if `0 < ε j` for `j < n - 1`, `h₁` is `C^n`, `f` and `p` are `C^{n-1}`, and `k + m ≤ n`, then the
`k`-th robust backstepping barrier is `C^m`. -/
theorem contDiff_robustBackstepChain {f : E → E} {p : E → W →L[ℝ] E} {M : ℝ} {c ε : ℕ → ℝ}
    {h₁ : E → ℝ} {n k m : ℕ} (hε : ∀ j < n - 1, 0 < ε j) (hh₁ : ContDiff ℝ n h₁)
    (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p) (hkm : k + m ≤ n) :
    ContDiff ℝ m (robustBackstepChain f p M c ε h₁ k) := by
  induction k generalizing m with
  | zero =>
    exact hh₁.of_le (Nat.cast_le.mpr (by omega : m ≤ n))
  | succ k ih =>
    have hih : ContDiff ℝ (m + 1 : ℕ) (robustBackstepChain f p M c ε h₁ k) :=
      ih (m := m + 1) (by omega)
    rw [Nat.cast_succ] at hih
    have hcm : ContDiff ℝ m (fun x ↦ c k * robustBackstepChain f p M c ε h₁ k x) :=
      contDiff_const.mul (hih.of_le (by simp))
    have hfm : ContDiff ℝ m f := hf.of_le (coe_le_cast_sub_one (by omega : m + 1 ≤ n))
    have hpm : ContDiff ℝ m p := hp.of_le (coe_le_cast_sub_one (by omega : m + 1 ≤ n))
    have hlie : ContDiff ℝ m (lieDeriv f (robustBackstepChain f p M c ε h₁ k)) :=
      ContDiff.lieDeriv hih hfm
    have hreg : ContDiff ℝ m
        (fun x ↦ M * smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) x) := by
      refine contDiff_const.mul ?_
      cases m with
      | zero =>
        rw [Nat.cast_zero, contDiff_zero]
        have hmap : Continuous (lieDerivMap p (robustBackstepChain f p M c ε h₁ k)) :=
          contDiff_zero.mp (ContDiff.lieDerivMap hih hpm)
        have hsqrt : Continuous (fun x ↦
            Real.sqrt (ε k + ‖lieDerivMap p (robustBackstepChain f p M c ε h₁ k) x‖ ^ 2)) :=
          (continuous_const.add (hmap.norm.pow 2)).sqrt
        have hfun : smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) =
            fun x ↦ Real.sqrt (ε k +
              ‖lieDerivMap p (robustBackstepChain f p M c ε h₁ k) x‖ ^ 2) := by
          ext x
          rw [smoothRegNorm_apply]
        rw [hfun]
        exact hsqrt
      | succ m' =>
        exact ContDiff.smoothRegNorm (hε k (by omega)) hih hpm
    have hstep : robustBackstepChain f p M c ε h₁ (k + 1) = fun x ↦
        c k * robustBackstepChain f p M c ε h₁ k x +
          lieDeriv f (robustBackstepChain f p M c ε h₁ k) x -
          M * smoothRegNorm p (robustBackstepChain f p M c ε h₁ k) (ε k) x := by
      ext x
      simp only [robustBackstepChain_succ, robustBackstepStep_apply]
    rw [hstep]
    exact (hcm.add hlie).sub hreg

/-- `C^1` regularity of each `k`-th robust backstepping barrier for `k < n`. -/
theorem contDiff_one_robustBackstepChain {f : E → E} {p : E → W →L[ℝ] E} {M : ℝ} {c ε : ℕ → ℝ}
    {h₁ : E → ℝ} {n k : ℕ} (hε : ∀ j < n - 1, 0 < ε j) (hh₁ : ContDiff ℝ n h₁)
    (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p) (hk : k < n) :
    ContDiff ℝ 1 (robustBackstepChain f p M c ε h₁ k) :=
  contDiff_robustBackstepChain hε hh₁ hf hp (Nat.succ_le_of_lt hk)

/-- Differentiability of each `k`-th robust backstepping barrier for `k < n`. -/
theorem differentiable_robustBackstepChain {f : E → E} {p : E → W →L[ℝ] E} {M : ℝ} {c ε : ℕ → ℝ}
    {h₁ : E → ℝ} {n k : ℕ} (hε : ∀ j < n - 1, 0 < ε j) (hh₁ : ContDiff ℝ n h₁)
    (hf : ContDiff ℝ (n - 1) f) (hp : ContDiff ℝ (n - 1) p) (hk : k < n) :
    Differentiable ℝ (robustBackstepChain f p M c ε h₁ k) :=
  (contDiff_one_robustBackstepChain hε hh₁ hf hp hk).differentiable one_ne_zero

end ChainContDiff

section RobustQP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Robust QP safety margin `L_f hₙ(x) + L_g hₙ(x) u₀ - M * δₙ(x) + cₙ * hₙ x` evaluated at
nominal input `u₀`. -/
def etaTerm {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) : ℝ :=
  lieDeriv f hₙ x + lieDerivMap g hₙ x u₀ - M * smoothRegNorm p hₙ εₙ x + cₙ * hₙ x

theorem etaTerm_def {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    etaTerm f g p M cₙ εₙ hₙ x u₀ =
      lieDeriv f hₙ x + lieDerivMap g hₙ x u₀ - M * smoothRegNorm p hₙ εₙ x + cₙ * hₙ x := rfl

@[simp, grind =] theorem etaTerm_apply {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    etaTerm f g p M cₙ εₙ hₙ x u₀ =
      lieDeriv f hₙ x + lieDerivMap g hₙ x u₀ - M * smoothRegNorm p hₙ εₙ x + cₙ * hₙ x := rfl

/-- Feasible control set `{u | -cₙ * hₙ x ≤ L_f hₙ(x) + L_g hₙ(x) u - M * δₙ(x)}` for the
robust sRCBF-QP. -/
def robustQPFeasibleSet {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) : Set U :=
  {u : U | -cₙ * hₙ x ≤ lieDeriv f hₙ x + lieDerivMap g hₙ x u - M * smoothRegNorm p hₙ εₙ x}

theorem robustQPFeasibleSet_def {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) :
    robustQPFeasibleSet f g p M cₙ εₙ hₙ x =
      {u : U | -cₙ * hₙ x ≤ lieDeriv f hₙ x + lieDerivMap g hₙ x u - M * smoothRegNorm p hₙ εₙ x} :=
  rfl

@[simp, grind =] theorem mem_robustQPFeasibleSet_iff {U W : Type*} [NormedAddCommGroup U]
    [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M cₙ εₙ : ℝ} {hₙ : E → ℝ} {x : E} {u : U} :
    u ∈ robustQPFeasibleSet f g p M cₙ εₙ hₙ x ↔
      -cₙ * hₙ x ≤ lieDeriv f hₙ x + lieDerivMap g hₙ x u - M * smoothRegNorm p hₙ εₙ x := Iff.rfl

/-- At `M = 0`, `ODE.etaTerm` reduces to `ODE.nominalEtaTerm`. -/
theorem etaTerm_zero_dist {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    etaTerm f g p 0 cₙ εₙ hₙ x u₀ = nominalEtaTerm f g cₙ hₙ x u₀ := by
  simp [etaTerm_apply, nominalEtaTerm_apply]

/-- At `M = 0`, `ODE.robustQPFeasibleSet` reduces to `ODE.nominalQPFeasibleSet`. -/
theorem robustQPFeasibleSet_zero_dist {U W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) :
    robustQPFeasibleSet f g p 0 cₙ εₙ hₙ x = nominalQPFeasibleSet f g cₙ hₙ x := by
  ext u
  simp

variable {U W : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Explicit KKT solution of the robust sRCBF-QP minimizing `‖u - u₀‖²` subject to
`ODE.robustQPFeasibleSet`. -/
def sRCBFControlLaw (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) : U :=
  if 0 ≤ etaTerm f g p M cₙ εₙ hₙ x u₀ then u₀
  else u₀ - (etaTerm f g p M cₙ εₙ hₙ x u₀ / ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x

theorem sRCBFControlLaw_def (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀ =
      if 0 ≤ etaTerm f g p M cₙ εₙ hₙ x u₀ then u₀
      else
        u₀ - (etaTerm f g p M cₙ εₙ hₙ x u₀ / ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x :=
  rfl

@[simp, grind =] theorem sRCBFControlLaw_apply (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀ =
      if 0 ≤ etaTerm f g p M cₙ εₙ hₙ x u₀ then u₀
      else
        u₀ - (etaTerm f g p M cₙ εₙ hₙ x u₀ / ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x :=
  rfl

/-- At `M = 0`, `ODE.sRCBFControlLaw` reduces to `ODE.nominalCBFControlLaw`. -/
theorem sRCBFControlLaw_zero_dist (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    sRCBFControlLaw f g p 0 cₙ εₙ hₙ x u₀ = nominalCBFControlLaw f g cₙ hₙ x u₀ := by
  rw [sRCBFControlLaw_apply, nominalCBFControlLaw_apply, etaTerm_zero_dist]

private lemma robustQPFeasibleSet_eq_halfspace (f : E → E) (g : E → U →L[ℝ] E)
    (p : E → W →L[ℝ] E) (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) :
    robustQPFeasibleSet f g p M cₙ εₙ hₙ x =
      {u : U |
        0 ≤ ⟪lieDerivDual g hₙ x, u⟫ +
          (lieDeriv f hₙ x - M * smoothRegNorm p hₙ εₙ x + cₙ * hₙ x)} := by
  ext u
  rw [mem_robustQPFeasibleSet_iff, Set.mem_ofPred_eq, inner_lieDerivDual]
  constructor <;> intro h <;> linarith

private lemma etaTerm_eq_inner (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    etaTerm f g p M cₙ εₙ hₙ x u₀ =
      ⟪lieDerivDual g hₙ x, u₀⟫ +
        (lieDeriv f hₙ x - M * smoothRegNorm p hₙ εₙ x + cₙ * hₙ x) := by
  rw [etaTerm_apply, inner_lieDerivDual]
  ring

private lemma sRCBFControlLaw_eq_halfspaceProj (f : E → E) (g : E → U →L[ℝ] E)
    (p : E → W →L[ℝ] E) (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀ =
      halfspaceProj (lieDerivDual g hₙ x) u₀
        (lieDeriv f hₙ x - M * smoothRegNorm p hₙ εₙ x + cₙ * hₙ x) := by
  rw [sRCBFControlLaw_apply, halfspaceProj, ← etaTerm_eq_inner, norm_lieDerivDual]

/-- When `ODE.etaTerm ≥ 0`, `ODE.sRCBFControlLaw` equals the nominal control `u₀`. -/
theorem sRCBFControlLaw_of_nonneg {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M cₙ εₙ : ℝ} {hₙ : E → ℝ} {x : E} {u₀ : U} (hη : 0 ≤ etaTerm f g p M cₙ εₙ hₙ x u₀) :
    sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀ = u₀ := by
  simp only [sRCBFControlLaw_apply, hη, ↓reduceIte]

/-- When `ODE.etaTerm < 0`, `ODE.sRCBFControlLaw` applies the KKT safety override. -/
theorem sRCBFControlLaw_of_neg {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M cₙ εₙ : ℝ} {hₙ : E → ℝ} {x : E} {u₀ : U} (hη : etaTerm f g p M cₙ εₙ hₙ x u₀ < 0) :
    sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀ =
      u₀ - (etaTerm f g p M cₙ εₙ hₙ x u₀ / ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x := by
  simp only [sRCBFControlLaw_apply, not_le_of_gt hη, ↓reduceIte]

/-- Unified single-expression formula for `ODE.sRCBFControlLaw` via `min 0 (etaTerm ...)`,
demonstrating agreement of the two branches at `etaTerm = 0`. -/
theorem sRCBFControlLaw_eq_min (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀ =
      u₀ - (min 0 (etaTerm f g p M cₙ εₙ hₙ x u₀) / ‖lieDerivMap g hₙ x‖ ^ 2) •
        lieDerivDual g hₙ x := by
  by_cases hη : 0 ≤ etaTerm f g p M cₙ εₙ hₙ x u₀
  · rw [sRCBFControlLaw_of_nonneg hη, min_eq_left hη, zero_div, zero_smul, sub_zero]
  · have hlt : etaTerm f g p M cₙ εₙ hₙ x u₀ < 0 := lt_of_not_ge hη
    rw [sRCBFControlLaw_of_neg hlt, min_eq_right hlt.le]

/-- Whenever `L_g hₙ(x) ≠ 0`, `ODE.sRCBFControlLaw` belongs to `ODE.robustQPFeasibleSet`. -/
theorem sRCBFControlLaw_mem_robustQPFeasibleSet (f : E → E) (g : E → U →L[ℝ] E)
    (p : E → W →L[ℝ] E) (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U)
    (hg : lieDerivMap g hₙ x ≠ 0) :
    sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀ ∈ robustQPFeasibleSet f g p M cₙ εₙ hₙ x := by
  rw [robustQPFeasibleSet_eq_halfspace, sRCBFControlLaw_eq_halfspaceProj]
  exact mem_halfspaceProj ((lieDerivDual_eq_zero_iff g hₙ x).not.mpr hg)

/-- `ODE.sRCBFControlLaw` minimizes `u ↦ ‖u - u₀‖²` over `ODE.robustQPFeasibleSet`. -/
theorem isMinOn_sRCBFControlLaw (f : E → E) (g : E → U →L[ℝ] E) (p : E → W →L[ℝ] E)
    (M cₙ εₙ : ℝ) (hₙ : E → ℝ) (x : E) (u₀ : U) :
    IsMinOn (fun u ↦ ‖u - u₀‖ ^ 2) (robustQPFeasibleSet f g p M cₙ εₙ hₙ x)
      (sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀) := by
  rw [robustQPFeasibleSet_eq_halfspace, sRCBFControlLaw_eq_halfspaceProj]
  exact isMinOn_halfspaceProj (lieDerivDual g hₙ x) u₀
    (lieDeriv f hₙ x - M * smoothRegNorm p hₙ εₙ x + cₙ * hₙ x)

/-- Uniqueness of the robust sRCBF-QP minimizer: every feasible minimizer of `‖v - u₀‖²` equals
`ODE.sRCBFControlLaw`. -/
theorem eq_sRCBFControlLaw_of_isMinOn {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M cₙ εₙ : ℝ} {hₙ : E → ℝ} {x : E} {u₀ u : U}
    (hu : u ∈ robustQPFeasibleSet f g p M cₙ εₙ hₙ x)
    (hmin : IsMinOn (fun v ↦ ‖v - u₀‖ ^ 2) (robustQPFeasibleSet f g p M cₙ εₙ hₙ x) u) :
    u = sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀ := by
  rw [robustQPFeasibleSet_eq_halfspace] at hu hmin
  rw [sRCBFControlLaw_eq_halfspaceProj]
  exact eq_halfspaceProj_of_isMinOn hu hmin

/-- If `L_g hₙ(x) = 0` and `ODE.etaTerm < 0`, the robust sRCBF-QP feasible set is empty. -/
theorem robustQPFeasibleSet_eq_empty_of_lieDerivMap_eq_zero {f : E → E} {g : E → U →L[ℝ] E}
    {p : E → W →L[ℝ] E} {M cₙ εₙ : ℝ} {hₙ : E → ℝ} {x : E} {u₀ : U}
    (hg : lieDerivMap g hₙ x = 0) (hη : etaTerm f g p M cₙ εₙ hₙ x u₀ < 0) :
    robustQPFeasibleSet f g p M cₙ εₙ hₙ x = ∅ := by
  rw [robustQPFeasibleSet_eq_halfspace]
  rw [etaTerm_eq_inner] at hη
  exact halfspace_eq_empty_of_eq_zero ((lieDerivDual_eq_zero_iff g hₙ x).mpr hg) hη

/-- Closed-loop disturbed Lie-derivative inequality: when `L_g hₙ(x) ≠ 0`, `0 ≤ εₙ`, `0 ≤ M`, and
`‖d‖ ≤ M`, the KKT control `ODE.sRCBFControlLaw` enforces
`-cₙ * hₙ x ≤ L_{f + g u + p d} hₙ(x)`. -/
theorem lieDeriv_disturbed_sRCBFControlLaw_ge {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M cₙ εₙ : ℝ} {hₙ : E → ℝ} {x : E} {u₀ : U} {d : W}
    (hg : lieDerivMap g hₙ x ≠ 0) (hεₙ : 0 ≤ εₙ) (hM : 0 ≤ M) (hd : ‖d‖ ≤ M) :
    -cₙ * hₙ x ≤
      lieDeriv (disturbedControlAffineRHS f g p (sRCBFControlLaw f g p M cₙ εₙ hₙ x u₀) d)
        hₙ x := by
  have hfeas := mem_robustQPFeasibleSet_iff.mp
    (sRCBFControlLaw_mem_robustQPFeasibleSet f g p M cₙ εₙ hₙ x u₀ hg)
  have hreg : ‖lieDerivMap p hₙ x‖ * M ≤ M * smoothRegNorm p hₙ εₙ x := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_lieDerivMap_le_smoothRegNorm p hₙ hεₙ x) hM
  have hdist := neg_norm_lieDerivMap_mul_le (p := p) (h := hₙ) hd x
  rw [lieDeriv_disturbedControlAffineRHS]
  linarith [hfeas, hreg, hdist]

/-- Continuity of `x ↦ ODE.sRCBFControlLaw f g p M cₙ εₙ hₙ x (u₀ x)` on the regular locus
`{x | L_g hₙ(x) ≠ 0}` when `f`, `g`, `p`, `hₙ`, `fderiv ℝ hₙ`, and `u₀` are continuous there. -/
theorem continuousOn_sRCBFControlLaw {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M cₙ εₙ : ℝ} {hₙ : E → ℝ} {u₀ : E → U}
    (hf : ContinuousOn f {x | lieDerivMap g hₙ x ≠ 0})
    (hg : ContinuousOn g {x | lieDerivMap g hₙ x ≠ 0})
    (hp : ContinuousOn p {x | lieDerivMap g hₙ x ≠ 0})
    (hhₙ : ContinuousOn hₙ {x | lieDerivMap g hₙ x ≠ 0})
    (hhₙ' : ContinuousOn (fderiv ℝ hₙ) {x | lieDerivMap g hₙ x ≠ 0})
    (hu₀ : ContinuousOn u₀ {x | lieDerivMap g hₙ x ≠ 0}) :
    ContinuousOn (fun x ↦ sRCBFControlLaw f g p M cₙ εₙ hₙ x (u₀ x))
      {x | lieDerivMap g hₙ x ≠ 0} := by
  have heq : (fun x ↦ sRCBFControlLaw f g p M cₙ εₙ hₙ x (u₀ x)) =
      (fun x ↦ u₀ x - (min 0 (etaTerm f g p M cₙ εₙ hₙ x (u₀ x)) /
        ‖lieDerivMap g hₙ x‖ ^ 2) • lieDerivDual g hₙ x) := by
    ext x
    exact sRCBFControlLaw_eq_min f g p M cₙ εₙ hₙ x (u₀ x)
  rw [heq]
  have hlief : ContinuousOn (fun x ↦ lieDeriv f hₙ x) {x | lieDerivMap g hₙ x ≠ 0} := by
    have hfun : (fun x ↦ lieDeriv f hₙ x) = fun x ↦ fderiv ℝ hₙ x (f x) := by
      ext x
      rw [lieDeriv_apply]
    rw [hfun]
    exact hhₙ'.clm_apply hf
  have hlieg : ContinuousOn (fun x ↦ lieDerivMap g hₙ x) {x | lieDerivMap g hₙ x ≠ 0} := by
    have hfun : (fun x ↦ lieDerivMap g hₙ x) = fun x ↦ (fderiv ℝ hₙ x).comp (g x) := by
      ext x v
      rw [lieDerivMap_apply]
      rfl
    rw [hfun]
    exact hhₙ'.clm_comp hg
  have hliep : ContinuousOn (fun x ↦ lieDerivMap p hₙ x) {x | lieDerivMap g hₙ x ≠ 0} := by
    have hfun : (fun x ↦ lieDerivMap p hₙ x) = fun x ↦ (fderiv ℝ hₙ x).comp (p x) := by
      ext x v
      rw [lieDerivMap_apply]
      rfl
    rw [hfun]
    exact hhₙ'.clm_comp hp
  have hliegu₀ : ContinuousOn (fun x ↦ lieDerivMap g hₙ x (u₀ x))
      {x | lieDerivMap g hₙ x ≠ 0} :=
    hlieg.clm_apply hu₀
  have hreg : ContinuousOn (fun x ↦ smoothRegNorm p hₙ εₙ x) {x | lieDerivMap g hₙ x ≠ 0} := by
    have hfun : (fun x ↦ smoothRegNorm p hₙ εₙ x) =
        fun x ↦ Real.sqrt (εₙ + ‖lieDerivMap p hₙ x‖ ^ 2) := by
      ext x
      rw [smoothRegNorm_apply]
    rw [hfun]
    exact ContinuousOn.sqrt (ContinuousOn.add continuousOn_const (hliep.norm.pow 2))
  have heta : ContinuousOn (fun x ↦ etaTerm f g p M cₙ εₙ hₙ x (u₀ x))
      {x | lieDerivMap g hₙ x ≠ 0} := by
    have hfun : (fun x ↦ etaTerm f g p M cₙ εₙ hₙ x (u₀ x)) = fun x ↦
        lieDeriv f hₙ x + lieDerivMap g hₙ x (u₀ x) - M * smoothRegNorm p hₙ εₙ x + cₙ * hₙ x := by
      ext x
      rw [etaTerm_apply]
    rw [hfun]
    exact ((hlief.add hliegu₀).sub (ContinuousOn.mul continuousOn_const hreg)).add
      (ContinuousOn.mul continuousOn_const hhₙ)
  have hnum : ContinuousOn (fun x ↦ min 0 (etaTerm f g p M cₙ εₙ hₙ x (u₀ x)))
      {x | lieDerivMap g hₙ x ≠ 0} :=
    continuousOn_const.inf heta
  have hden : ContinuousOn (fun x ↦ ‖lieDerivMap g hₙ x‖ ^ 2) {x | lieDerivMap g hₙ x ≠ 0} :=
    hlieg.norm.pow 2
  have hden_ne : ∀ x ∈ {x | lieDerivMap g hₙ x ≠ 0}, ‖lieDerivMap g hₙ x‖ ^ 2 ≠ 0 :=
    fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  have hdual : ContinuousOn (fun x ↦ lieDerivDual g hₙ x) {x | lieDerivMap g hₙ x ≠ 0} := by
    have hfun : (fun x ↦ lieDerivDual g hₙ x) =
        fun x ↦ (InnerProductSpace.toDual ℝ U).symm (lieDerivMap g hₙ x) := by
      ext x
      rw [lieDerivDual_def]
    rw [hfun]
    exact (InnerProductSpace.toDual ℝ U).symm.continuous.comp_continuousOn hlieg
  exact hu₀.sub ((hnum.div hden hden_ne).smul hdual)

end RobustQP

end RobustBackstepping

/-! ## 4. Concrete `EuclideanSpace ℝ (Fin 2)` Active and Infeasibility Witnesses -/

section Witnesses

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def e0 : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e1 : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private noncomputable def proj0 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
private noncomputable def proj1 : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

private lemma proj0_e0 : proj0 e0 = 1 := by simp [proj0, e0]
private lemma proj0_e1 : proj0 e1 = 0 := by simp [proj0, e1]
private lemma proj1_e0 : proj1 e0 = 0 := by simp [proj1, e0]
private lemma proj1_e1 : proj1 e1 = 1 := by simp [proj1, e1]

private lemma norm_e0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
private lemma norm_e1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]

private lemma inner_e0_e1 : ⟪e0, e1⟫ = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]

private lemma toDual_e0 : InnerProductSpace.toDual ℝ E2 e0 = proj0 := by
  ext v
  change ⟪e0, v⟫ = v.ofLp 0
  simp [e0, EuclideanSpace.inner_single_left]

private lemma toDual_e1 : InnerProductSpace.toDual ℝ E2 e1 = proj1 := by
  ext v
  change ⟪e1, v⟫ = v.ofLp 1
  simp [e1, EuclideanSpace.inner_single_left]

private lemma norm_proj0_eq_one : ‖proj0‖ = 1 := by
  rw [← toDual_e0, (InnerProductSpace.toDual ℝ E2).norm_map, norm_e0]

/-- Active 2-step robust CBF backstepping witness on `EuclideanSpace ℝ (Fin 2)`:
a relative-degree-2 double-integrator barrier `h₁ x = x 0` with `f x = (x 1) • e₀`,
`g x u = (u 1) • e₁`, `p = id`, `M = 1`, `c = (2, 1)`, `ε = (3, 4)` satisfies
`ODE.IsRobustInitialGain` at `x₀ = 2 • e₀` (`0 < h₁ x₀` and `0 < h₂ x₀`), and at `xₐ = e₀` with
nominal input `u₀ = 0` satisfies `ODE.etaTerm < 0`, so `ODE.sRCBFControlLaw ≠ u₀` actively
overrides `u₀`, belongs to `ODE.robustQPFeasibleSet`, minimizes `‖u - u₀‖²`, and satisfies the
disturbed decay bound `-c 1 * h₂ xₐ ≤ L_{f + g u + p d} h₂(xₐ)` for every `‖d‖ ≤ 1`. -/
theorem exists_robustBackstep_active_witness_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (c ε : ℕ → ℝ) (h₁ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x₀ xₐ u₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ x, lieDerivMap g h₁ x = 0) ∧
      IsRobustInitialGain f p 1 c ε h₁ 2 x₀ ∧
      0 < robustBackstepChain f p 1 c ε h₁ 1 x₀ ∧
      let h₂ := robustBackstepChain f p 1 c ε h₁ 1
      etaTerm f g p 1 (c 1) (ε 1) h₂ xₐ u₀ < 0 ∧
      sRCBFControlLaw f g p 1 (c 1) (ε 1) h₂ xₐ u₀ ≠ u₀ ∧
      sRCBFControlLaw f g p 1 (c 1) (ε 1) h₂ xₐ u₀ ∈
        robustQPFeasibleSet f g p 1 (c 1) (ε 1) h₂ xₐ ∧
      IsMinOn (fun u ↦ ‖u - u₀‖ ^ 2) (robustQPFeasibleSet f g p 1 (c 1) (ε 1) h₂ xₐ)
        (sRCBFControlLaw f g p 1 (c 1) (ε 1) h₂ xₐ u₀) ∧
      ∀ d : EuclideanSpace ℝ (Fin 2), ‖d‖ ≤ 1 →
        -(c 1 * h₂ xₐ) ≤
          lieDeriv (disturbedControlAffineRHS f g p
            (sRCBFControlLaw f g p 1 (c 1) (ε 1) h₂ xₐ u₀) d) h₂ xₐ := by
  let f : E2 → E2 := fun x ↦ proj1 x • e0
  let g : E2 → E2 →L[ℝ] E2 := fun _ ↦ proj1.smulRight e1
  let p : E2 → E2 →L[ℝ] E2 := fun _ ↦ ContinuousLinearMap.id ℝ E2
  let c : ℕ → ℝ := fun | 0 => 2 | _ => 1
  let ε : ℕ → ℝ := fun | 0 => 3 | _ => 4
  let h₁ : E2 → ℝ := fun x ↦ proj0 x
  let x₀ : E2 := (2 : ℝ) • e0
  let xₐ : E2 := e0
  let u₀ : E2 := 0
  have hfderiv₁ : ∀ x : E2, fderiv ℝ h₁ x = proj0 := fun x ↦ proj0.hasFDerivAt.fderiv
  have hlie_g1 : ∀ x : E2, lieDerivMap g h₁ x = 0 := fun x ↦ by
    ext v
    simp [lieDerivMap_apply, hfderiv₁, g, proj0_e1]
  have hlie_f1 : ∀ x : E2, lieDeriv f h₁ x = proj1 x := fun x ↦ by
    simp [lieDeriv_apply, hfderiv₁, f, proj0_e0]
  have hnorm_p1 : ∀ x : E2, ‖lieDerivMap p h₁ x‖ = 1 := fun x ↦ by
    have heq : lieDerivMap p h₁ x = proj0 := by
      ext v
      simp [lieDerivMap_apply, hfderiv₁, p]
    rw [heq, norm_proj0_eq_one]
  have hreg1 : ∀ x : E2, smoothRegNorm p h₁ (ε 0) x = 2 := fun x ↦ by
    rw [smoothRegNorm_apply, hnorm_p1]
    have h4 : ε 0 + 1 ^ 2 = (2 : ℝ) ^ 2 := by norm_num [ε]
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hgain : IsRobustInitialGain f p 1 c ε h₁ 2 x₀ := by
    rw [isRobustInitialGain_iff]
    refine ⟨?_, fun k hk ↦ ?_⟩
    · simp [h₁, x₀, proj0_e0]
    · have hk0 : k = 0 := by omega
      subst hk0
      simp only [robustBackstepChain_zero, hlie_f1, hreg1]
      have hx₀1 : proj1 x₀ = 0 := by simp [x₀, proj1_e0]
      have hx₀0 : h₁ x₀ = 2 := by simp [h₁, x₀, proj0_e0]
      rw [hx₀1, hx₀0]
      norm_num [c]
  have hh₂_pos : 0 < robustBackstepChain f p 1 c ε h₁ 1 x₀ := hgain.pos_of_lt (by norm_num)
  have hh₂_eq : robustBackstepChain f p 1 c ε h₁ 1 = fun x ↦ 2 * proj0 x + proj1 x - 2 := by
    ext x
    simp only [robustBackstepChain_succ, robustBackstepChain_zero, robustBackstepStep_apply,
      hlie_f1, hreg1, c, h₁]
    ring
  have hfderiv₂ : ∀ x : E2,
      fderiv ℝ (robustBackstepChain f p 1 c ε h₁ 1) x = (2 : ℝ) • proj0 + proj1 :=
    fun x ↦ by
      rw [hh₂_eq]
      exact ((((2 : ℝ) • proj0) + proj1).hasFDerivAt.sub_const 2).fderiv
  have hlie_g2 : ∀ x : E2, lieDerivMap g (robustBackstepChain f p 1 c ε h₁ 1) x = proj1 :=
    fun x ↦ by
      ext v
      rw [lieDerivMap_apply, hfderiv₂]
      simp [g, proj0_e1, proj1_e1]
  have hlie_f2 : ∀ x : E2, lieDeriv f (robustBackstepChain f p 1 c ε h₁ 1) x = 2 * proj1 x :=
    fun x ↦ by
      rw [lieDeriv_apply, hfderiv₂]
      simp [f, proj0_e0, proj1_e0]
      ring
  have hnorm_p2 : ‖lieDerivMap p (robustBackstepChain f p 1 c ε h₁ 1) xₐ‖ ^ 2 = 5 := by
    have heq : lieDerivMap p (robustBackstepChain f p 1 c ε h₁ 1) xₐ =
        InnerProductSpace.toDual ℝ E2 ((2 : ℝ) • e0 + e1) := by
      ext v
      rw [lieDerivMap_apply, hfderiv₂]
      simp only [p, ContinuousLinearMap.id_apply, add_apply, smul_apply, smul_eq_mul]
      rw [← toDual_e0, ← toDual_e1]
      simp
    rw [heq, (InnerProductSpace.toDual ℝ E2).norm_map, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg (by norm_num), norm_e0, norm_e1, inner_smul_left, inner_e0_e1]
    norm_num
  have hreg2 : smoothRegNorm p (robustBackstepChain f p 1 c ε h₁ 1) (ε 1) xₐ = 3 := by
    rw [smoothRegNorm_apply, hnorm_p2]
    have h9 : ε 1 + 5 = (3 : ℝ) ^ 2 := by norm_num [ε]
    rw [h9, Real.sqrt_sq (by norm_num)]
  have hh₂_xₐ : robustBackstepChain f p 1 c ε h₁ 1 xₐ = 0 := by
    rw [hh₂_eq]
    simp [xₐ, proj0_e0, proj1_e0]
  have heta : etaTerm f g p 1 (c 1) (ε 1) (robustBackstepChain f p 1 c ε h₁ 1) xₐ u₀ < 0 := by
    rw [etaTerm_apply, hlie_f2, hlie_g2, hreg2, hh₂_xₐ]
    simp [xₐ, u₀, proj1_e0]
  have hg_ne : lieDerivMap g (robustBackstepChain f p 1 c ε h₁ 1) xₐ ≠ 0 := by
    rw [hlie_g2]
    intro hzero
    have hev : proj1 e1 = 0 := by rw [hzero]; rfl
    rw [proj1_e1] at hev
    norm_num at hev
  have hlaw_ne : sRCBFControlLaw f g p 1 (c 1) (ε 1) (robustBackstepChain f p 1 c ε h₁ 1) xₐ u₀ ≠
      u₀ := by
    rw [sRCBFControlLaw_of_neg heta]
    intro heq
    have hsub := sub_eq_self.mp heq
    rcases smul_eq_zero.mp hsub with hcoeff | hdual
    · have hnorm_ne : ‖lieDerivMap g (robustBackstepChain f p 1 c ε h₁ 1) xₐ‖ ^ 2 ≠ 0 :=
        pow_ne_zero 2 (norm_ne_zero_iff.mpr hg_ne)
      exact heta.ne ((div_eq_zero_iff.mp hcoeff).resolve_right hnorm_ne)
    · exact hg_ne ((lieDerivDual_eq_zero_iff _ _ _).mp hdual)
  refine ⟨f, g, p, c, ε, h₁, x₀, xₐ, u₀, hlie_g1, hgain, hh₂_pos, heta, hlaw_ne,
    sRCBFControlLaw_mem_robustQPFeasibleSet f g p 1 (c 1) (ε 1) _ xₐ u₀ hg_ne,
    isMinOn_sRCBFControlLaw f g p 1 (c 1) (ε 1) _ xₐ u₀, fun d hd ↦ ?_⟩
  have hge := lieDeriv_disturbed_sRCBFControlLaw_ge (f := f) (g := g) (p := p) (M := 1)
    (cₙ := c 1) (εₙ := ε 1) (hₙ := robustBackstepChain f p 1 c ε h₁ 1) (x := xₐ) (u₀ := u₀)
    (d := d) hg_ne (by norm_num [ε]) zero_le_one hd
  simpa only [neg_mul] using hge

/-- Infeasibility witness on `EuclideanSpace ℝ (Fin 2)`: when `L_g hₙ(x) = 0` and
`ODE.etaTerm < 0`, `ODE.robustQPFeasibleSet` is empty. -/
theorem exists_robustQP_infeasible_witness_fin_two :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (p : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (hₙ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (x u₀ : EuclideanSpace ℝ (Fin 2)),
      lieDerivMap g hₙ x = 0 ∧
      etaTerm f g p 1 1 3 hₙ x u₀ < 0 ∧
      robustQPFeasibleSet f g p 1 1 3 hₙ x = ∅ := by
  let f : E2 → E2 := 0
  let g : E2 → E2 →L[ℝ] E2 := 0
  let p : E2 → E2 →L[ℝ] E2 := fun _ ↦ ContinuousLinearMap.id ℝ E2
  let hₙ : E2 → ℝ := fun x ↦ proj0 x
  have hlie_g : lieDerivMap g hₙ 0 = 0 := by
    ext v
    simp [lieDerivMap_apply, g]
  have hlie_f : lieDeriv f hₙ 0 = 0 := by
    simp [lieDeriv_apply, f]
  have hnorm_p : ‖lieDerivMap p hₙ 0‖ = 1 := by
    have heq : lieDerivMap p hₙ 0 = proj0 := by
      ext v
      rw [lieDerivMap_apply, proj0.hasFDerivAt.fderiv]
      rfl
    rw [heq, norm_proj0_eq_one]
  have hreg : smoothRegNorm p hₙ 3 0 = 2 := by
    rw [smoothRegNorm_apply, hnorm_p]
    have h4 : (3 : ℝ) + 1 ^ 2 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have heta : etaTerm f g p 1 1 3 hₙ 0 0 < 0 := by
    rw [etaTerm_apply, hlie_f, hlie_g, hreg]
    simp [hₙ, proj0]
  exact ⟨f, g, p, hₙ, 0, 0, hlie_g, heta,
    robustQPFeasibleSet_eq_empty_of_lieDerivMap_eq_zero hlie_g heta⟩

end Witnesses

end Papers.arxiv_2412_03678
