module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "A computationally efficient
   arc-search interior-point algorithm for nonlinear constrained optimization", arXiv:2406.00436
   (v2), https://arxiv.org/abs/2406.00436. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00436.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.Sequences

/-!
# Boundedness of Iterates for the Arc-Search Interior-Point Algorithm (`arxiv-2406.00436`)

This module formalizes Assumptions `(B1)`–`(B2)` (including Remark 4.1) and Lemmas 4.1–4.5 of
Section 4 of Yaguang Yang's paper on arc-search interior-point algorithms for nonlinear constrained
optimization, establishing uniform upper and strictly positive lower bounds on primal-dual
iterates in `Ω(ε)`. All proofs use only standard Lean axioms.

## Main declarations

- `AssumptionB1`, `AssumptionB2LimitLICQ`: boundedness of primal iterates `(B1)` and standard
  accumulation-point LICQ with uniform equality-constraint Gram matrix coercivity `(B2)`.
- `isUnit_eqJac_gram_and_inv_bound`, `exists_eqJac_gram_lower_bound_of_compact`,
  `assumptionB2LimitLICQ_of_compact_licq`: Gram matrix invertibility, uniform inverse bounds, and
  compact-domain LICQ sufficiency.
- `merit_and_kktMap_bounded`: boundedness of `φ(v^k)`, `k(v^k)`, and its named blocks (Lemma 4.1).
- `slack_bounded`: boundedness and positivity of `{s^k}` (Lemma 4.2).
- `multiplier_wz_bounded`: boundedness and positivity of `{w^k} = {z^k}` via compactness and
  accumulation-point LICQ (Lemma 4.3).
- `eqMultiplier_normal_eq`, `slack_z_bounded_below_and_y_bounded`: explicit normal-equation
  representation of `y^k`, uniform positive lower bounds on `{s^k}` and `{z^k}`, and boundedness of
  `{y^k}` (Lemma 4.4).
- `iterates_bounded_and_bounded_below`: combined upper bound on `{v^k}` and positive lower bound on
  `{(w^k, s^k, z^k)}` (Lemma 4.5).
-/

public section

namespace Papers.arxiv_2406_00436

open scoped BigOperators Matrix Gradient Topology
open Filter Matrix Optimization

/-! ### 1. Assumptions `(B1)` and `(B2)` and Equality-Constraint Gram Matrix Bounds -/

/-- Assumption `(B1)`: the primal iterate sequence `{x^k} ⊂ ℝⁿ` is bounded. -/
def AssumptionB1 {n m p : ℕ} (v : ℕ → State n m p) : Prop :=
  ∃ M_x : ℝ, ∀ k, ‖(v k).x‖ ≤ M_x

theorem assumptionB1_def {n m p : ℕ} (v : ℕ → State n m p) :
    AssumptionB1 v = ∃ M_x : ℝ, ∀ k, ‖(v k).x‖ ≤ M_x := by rfl

@[simp] theorem assumptionB1_iff {n m p : ℕ} (v : ℕ → State n m p) :
    AssumptionB1 v ↔ ∃ M_x : ℝ, ∀ k, ‖(v k).x‖ ≤ M_x := by rfl

/-- Standard accumulation-point LICQ (the sharp form of Assumption `(B2)` and Remark 4.1):
1. At every accumulation point `(x̄, s̄)` of `k ↦ ((v k).x, (v k).s)`, the equality gradients
   `{∇h_j(x̄)}` together with the active inequality gradients `{∇g_i(x̄) : s̄_i = 0}` are linearly
   independent.
2. The equality-constraint Gram matrices `(∇h(x^k))ᵀ ∇h(x^k)` satisfy a uniform positive lower
   bound `c_h ‖y‖₂² ≤ ‖∇h(x^k) y‖₂²` along the sequence. -/
def AssumptionB2LimitLICQ {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p) : Prop :=
  (∀ (φ : ℕ → ℕ) (xBar : EuclideanSpace ℝ (Fin n)) (sBar : Fin p → ℝ),
    StrictMono φ →
    Tendsto (fun k ↦ (v (φ k)).x) atTop (𝓝 xBar) →
    Tendsto (fun k ↦ (v (φ k)).s) atTop (𝓝 sBar) →
    ∀ (y : Fin m → ℝ) (w : Fin p → ℝ),
      (∀ i, sBar i ≠ 0 → w i = 0) →
      eqJac P xBar *ᵥ y + ineqJac P xBar *ᵥ w = 0 →
      y = 0 ∧ w = 0) ∧
  (∃ c_h > 0, ∀ (k : ℕ) (y : Fin m → ℝ),
    c_h * (y ⬝ᵥ y) ≤ (eqJac P (v k).x *ᵥ y) ⬝ᵥ (eqJac P (v k).x *ᵥ y))

theorem assumptionB2LimitLICQ_def {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p) :
    AssumptionB2LimitLICQ P v =
      ((∀ (φ : ℕ → ℕ) (xBar : EuclideanSpace ℝ (Fin n)) (sBar : Fin p → ℝ),
        StrictMono φ →
        Tendsto (fun k ↦ (v (φ k)).x) atTop (𝓝 xBar) →
        Tendsto (fun k ↦ (v (φ k)).s) atTop (𝓝 sBar) →
        ∀ (y : Fin m → ℝ) (w : Fin p → ℝ),
          (∀ i, sBar i ≠ 0 → w i = 0) →
          eqJac P xBar *ᵥ y + ineqJac P xBar *ᵥ w = 0 →
          y = 0 ∧ w = 0) ∧
      (∃ c_h > 0, ∀ (k : ℕ) (y : Fin m → ℝ),
        c_h * (y ⬝ᵥ y) ≤ (eqJac P (v k).x *ᵥ y) ⬝ᵥ (eqJac P (v k).x *ᵥ y))) := by rfl

@[simp] theorem assumptionB2LimitLICQ_iff {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p) :
    AssumptionB2LimitLICQ P v ↔
      (∀ (φ : ℕ → ℕ) (xBar : EuclideanSpace ℝ (Fin n)) (sBar : Fin p → ℝ),
        StrictMono φ →
        Tendsto (fun k ↦ (v (φ k)).x) atTop (𝓝 xBar) →
        Tendsto (fun k ↦ (v (φ k)).s) atTop (𝓝 sBar) →
        ∀ (y : Fin m → ℝ) (w : Fin p → ℝ),
          (∀ i, sBar i ≠ 0 → w i = 0) →
          eqJac P xBar *ᵥ y + ineqJac P xBar *ᵥ w = 0 →
          y = 0 ∧ w = 0) ∧
      (∃ c_h > 0, ∀ (k : ℕ) (y : Fin m → ℝ),
        c_h * (y ⬝ᵥ y) ≤ (eqJac P (v k).x *ᵥ y) ⬝ᵥ (eqJac P (v k).x *ᵥ y)) := by rfl

private lemma dotProduct_self_nonneg {k : ℕ} (u : Fin k → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

private lemma dotProduct_self_eq_zero {k : ℕ} {u : Fin k → ℝ} (h : u ⬝ᵥ u = 0) : u = 0 := by
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (u i)).mp h
  ext i
  exact mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))

private lemma sq_le_dotProduct_self {k : ℕ} (u : Fin k → ℝ) (i : Fin k) :
    (u i) ^ 2 ≤ u ⬝ᵥ u := by
  have hmem : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
  simpa [dotProduct, sq] using
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) hmem

private lemma dotProduct_cauchy_schwarz {k : ℕ} (u w : Fin k → ℝ) :
    (u ⬝ᵥ w) ^ 2 ≤ (u ⬝ᵥ u) * (w ⬝ᵥ w) := by
  simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u w

private lemma dotProduct_gram_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ) (y : Fin m → ℝ) :
    y ⬝ᵥ ((Aᵀ * A) *ᵥ y) = (A *ᵥ y) ⬝ᵥ (A *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma isUnit_of_mulVec_injective {m : ℕ} (G : Matrix (Fin m) (Fin m) ℝ)
    (hinj : Function.Injective G.mulVec) : IsUnit G := by
  have hlin : Function.Injective (Matrix.toLin' G) := hinj
  have hbij : Function.Bijective (Matrix.toLin' G) :=
    ⟨hlin, LinearMap.injective_iff_surjective.mp hlin⟩
  let e : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' G) hbij
  let H : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ))
  have hH : Matrix.toLin' H = (e.symm : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :=
    Matrix.toLin'_toMatrix' _
  refine isUnit_iff_exists.mpr ⟨H, ?_, ?_⟩
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun y ↦ ?_
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply, hH]
    exact e.apply_symm_apply y
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun y ↦ ?_
    rw [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_one, LinearMap.id_apply, hH]
    exact e.symm_apply_apply y

private lemma abs_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg x)]
  exact Real.sqrt_le_sqrt hsq

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α] (s : Finset β)
    {f : β → α → ℝ} (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous fun a ↦ ∑ b ∈ s, f b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert b s hb ih =>
    have h1 : Continuous (f b) := hf b (Finset.mem_insert_self b s)
    have h2 : Continuous fun a ↦ ∑ c ∈ s, f c a :=
      ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    have hfun : (fun a ↦ ∑ c ∈ insert b s, f c a) = fun a ↦ f b a + ∑ c ∈ s, f c a :=
      funext fun a ↦ Finset.sum_insert hb
    rw [hfun]
    exact Continuous.add h1 h2

private lemma tendsto_sum_finset {ι β : Type*} {l : Filter ι} (s : Finset β)
    {f : β → ι → ℝ} {a : β → ℝ} (hf : ∀ b ∈ s, Tendsto (f b) l (𝓝 (a b))) :
    Tendsto (fun i ↦ ∑ b ∈ s, f b i) l (𝓝 (∑ b ∈ s, a b)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    have h1 := hf b (Finset.mem_insert_self b s)
    have h2 := ih fun c hc ↦ hf c (Finset.mem_insert_of_mem hc)
    simpa [Finset.sum_insert hb] using h1.add h2

/-- If the equality-constraint Gram matrix `G = (∇h(x))ᵀ ∇h(x)` satisfies the coercive lower bound
`c_h (yᵀ y) ≤ ‖∇h(x) y‖₂²` with `c_h > 0`, then `G` is invertible, its inverse satisfies the
quadratic bound `yᵀ G⁻¹ y ≤ c_h⁻¹ (yᵀ y)`, and every entry of `G⁻¹` is bounded by `c_h⁻¹`. -/
theorem isUnit_eqJac_gram_and_inv_bound {n m p : ℕ} (P : NLP n m p)
    (x : EuclideanSpace ℝ (Fin n)) {c_h : ℝ} (hc : 0 < c_h)
    (hgram : ∀ y : Fin m → ℝ, c_h * (y ⬝ᵥ y) ≤ (eqJac P x *ᵥ y) ⬝ᵥ (eqJac P x *ᵥ y)) :
    let G := (eqJac P x)ᵀ * eqJac P x
    IsUnit G ∧
    (∀ y : Fin m → ℝ, y ⬝ᵥ (G⁻¹ *ᵥ y) ≤ c_h⁻¹ * (y ⬝ᵥ y)) ∧
    (∀ i j : Fin m, |G⁻¹ i j| ≤ c_h⁻¹) := by
  intro G
  have hG_symm : Gᵀ = G := by
    simp [G, Matrix.transpose_mul]
  have hG_inj : Function.Injective G.mulVec := by
    intro y₁ y₂ hEq
    have hsub : G *ᵥ (y₁ - y₂) = 0 := by
      rw [Matrix.mulVec_sub, hEq, sub_self]
    have h0 : (y₁ - y₂) ⬝ᵥ (G *ᵥ (y₁ - y₂)) = 0 := by
      rw [hsub, dotProduct_zero]
    rw [dotProduct_gram_mulVec] at h0
    have hle : c_h * ((y₁ - y₂) ⬝ᵥ (y₁ - y₂)) ≤ 0 := h0 ▸ hgram (y₁ - y₂)
    have hge : 0 ≤ c_h * ((y₁ - y₂) ⬝ᵥ (y₁ - y₂)) :=
      mul_nonneg (le_of_lt hc) (dotProduct_self_nonneg _)
    have hdot0 : (y₁ - y₂) ⬝ᵥ (y₁ - y₂) = 0 :=
      (mul_eq_zero.mp (le_antisymm hle hge)).resolve_left (ne_of_gt hc)
    exact sub_eq_zero.mp (dotProduct_self_eq_zero hdot0)
  have hunit : IsUnit G := isUnit_of_mulVec_injective G hG_inj
  have hmul : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G (Matrix.isUnit_iff_isUnit_det G |>.mp hunit)
  have hinv_symm : (G⁻¹)ᵀ = G⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hG_symm]
  have hpsd : ∀ y : Fin m → ℝ, 0 ≤ y ⬝ᵥ (G⁻¹ *ᵥ y) := by
    intro y
    let u := G⁻¹ *ᵥ y
    have hGu : G *ᵥ u = y := by
      simp [u, Matrix.mulVec_mulVec, hmul]
    have hcomm : y ⬝ᵥ u = u ⬝ᵥ (G *ᵥ u) := by
      rw [hGu, dotProduct_comm]
    rw [hcomm, dotProduct_gram_mulVec]
    exact dotProduct_self_nonneg _
  have hquad : ∀ y : Fin m → ℝ, y ⬝ᵥ (G⁻¹ *ᵥ y) ≤ c_h⁻¹ * (y ⬝ᵥ y) := by
    intro y
    let u := G⁻¹ *ᵥ y
    have hGu : G *ᵥ u = y := by
      simp [u, Matrix.mulVec_mulVec, hmul]
    have ha_eq : y ⬝ᵥ u = u ⬝ᵥ (G *ᵥ u) := by
      rw [hGu, dotProduct_comm]
    have ha_nonneg : 0 ≤ y ⬝ᵥ u := hpsd y
    have ha_ge : c_h * (u ⬝ᵥ u) ≤ y ⬝ᵥ u := by
      rw [ha_eq, dotProduct_gram_mulVec]
      exact hgram u
    by_cases ha0 : y ⬝ᵥ u = 0
    · rw [ha0]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hc)) (dotProduct_self_nonneg y)
    · have ha_pos : 0 < y ⬝ᵥ u := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
      have hcs : (y ⬝ᵥ u) ^ 2 ≤ (u ⬝ᵥ u) * (y ⬝ᵥ y) := by
        rw [dotProduct_comm]
        exact dotProduct_cauchy_schwarz u y
      have h1 : c_h * (y ⬝ᵥ u) ^ 2 ≤ (y ⬝ᵥ u) * (y ⬝ᵥ y) := calc
        c_h * (y ⬝ᵥ u) ^ 2 ≤ c_h * ((u ⬝ᵥ u) * (y ⬝ᵥ y)) :=
          mul_le_mul_of_nonneg_left hcs (le_of_lt hc)
        _ = (c_h * (u ⬝ᵥ u)) * (y ⬝ᵥ y) := by ring
        _ ≤ (y ⬝ᵥ u) * (y ⬝ᵥ y) :=
          mul_le_mul_of_nonneg_right ha_ge (dotProduct_self_nonneg y)
      have h2 : c_h * (y ⬝ᵥ u) ≤ y ⬝ᵥ y := by
        nlinarith
      rw [inv_mul_eq_div, le_div_iff₀ hc]
      linarith
  have hentry : ∀ i j : Fin m, |G⁻¹ i j| ≤ c_h⁻¹ := by
    intro i j
    have he_quad : ∀ r : Fin m,
        Pi.single r (1 : ℝ) ⬝ᵥ (G⁻¹ *ᵥ Pi.single r (1 : ℝ)) = G⁻¹ r r := by
      intro r
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have he_norm : ∀ r : Fin m,
        Pi.single r (1 : ℝ) ⬝ᵥ Pi.single r (1 : ℝ) = (1 : ℝ) := by
      intro r
      simp [dotProduct, Pi.single_apply]
    have hdiag_nonneg : ∀ r : Fin m, 0 ≤ G⁻¹ r r := fun r ↦ by
      rw [← he_quad r]; exact hpsd _
    have hdiag_le : ∀ r : Fin m, G⁻¹ r r ≤ c_h⁻¹ := fun r ↦ by
      have h := hquad (Pi.single r (1 : ℝ))
      rwa [he_quad r, he_norm r, mul_one] at h
    by_cases hij : i = j
    · subst hij
      rw [abs_of_nonneg (hdiag_nonneg i)]
      exact hdiag_le i
    · have hji : j ≠ i := Ne.symm hij
      have hsymm_ij : G⁻¹ j i = G⁻¹ i j := by
        simpa [Matrix.transpose_apply] using congr_fun (congr_fun hinv_symm i) j
      have hcross_ij : Pi.single i (1 : ℝ) ⬝ᵥ Pi.single j (1 : ℝ) = 0 := by
        simp [dotProduct, Pi.single_apply, hji]
      have hcross_ji : Pi.single j (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) = 0 := by
        simp [dotProduct, Pi.single_apply, hij]
      let ePlus : Fin m → ℝ := Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)
      let eMinus : Fin m → ℝ := Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)
      have hPlus_dot : ePlus ⬝ᵥ ePlus = 2 := by
        simp only [ePlus, add_dotProduct, dotProduct_add, he_norm, hcross_ij, hcross_ji]
        norm_num
      have hMinus_dot : eMinus ⬝ᵥ eMinus = 2 := by
        simp only [eMinus, sub_dotProduct, dotProduct_sub, he_norm, hcross_ij, hcross_ji]
        norm_num
      have hPlus_quad : ePlus ⬝ᵥ (G⁻¹ *ᵥ ePlus) = G⁻¹ i i + 2 * G⁻¹ i j + G⁻¹ j j := by
        simp only [ePlus, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
        have h1 : Pi.single i (1 : ℝ) ⬝ᵥ (G⁻¹ *ᵥ Pi.single j (1 : ℝ)) = G⁻¹ i j := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        have h2 : Pi.single j (1 : ℝ) ⬝ᵥ (G⁻¹ *ᵥ Pi.single i (1 : ℝ)) = G⁻¹ j i := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [he_quad i, he_quad j, h1, h2, hsymm_ij]
        ring
      have hMinus_quad : eMinus ⬝ᵥ (G⁻¹ *ᵥ eMinus) = G⁻¹ i i - 2 * G⁻¹ i j + G⁻¹ j j := by
        simp only [eMinus, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]
        have h1 : Pi.single i (1 : ℝ) ⬝ᵥ (G⁻¹ *ᵥ Pi.single j (1 : ℝ)) = G⁻¹ i j := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        have h2 : Pi.single j (1 : ℝ) ⬝ᵥ (G⁻¹ *ᵥ Pi.single i (1 : ℝ)) = G⁻¹ j i := by
          simp [dotProduct, Matrix.mulVec, Pi.single_apply]
        rw [he_quad i, he_quad j, h1, h2, hsymm_ij]
        ring
      have hP := hquad ePlus
      rw [hPlus_quad, hPlus_dot] at hP
      have hM := hquad eMinus
      rw [hMinus_quad, hMinus_dot] at hM
      rw [abs_le]
      constructor <;> linarith [hdiag_nonneg i, hdiag_nonneg j]
  exact ⟨hunit, hquad, hentry⟩

/-- If `K ⊂ ℝⁿ` is compact, the equality-constraint gradients `∇h_j` are continuous, and the
columns of `∇h(x)` are linearly independent at every `x ∈ K`, then the Gram matrices
`(∇h(x))ᵀ ∇h(x)` admit a uniform positive lower bound `c_h > 0` on `K`. -/
theorem exists_eqJac_gram_lower_bound_of_compact {n m p : ℕ} (P : NLP n m p)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hContH : ∀ j, Continuous (∇ (P.eqCon j)))
    (hIndep : ∀ x ∈ K, ∀ y : Fin m → ℝ, eqJac P x *ᵥ y = 0 → y = 0) :
    ∃ c_h > 0, ∀ x ∈ K, ∀ y : Fin m → ℝ,
      c_h * (y ⬝ᵥ y) ≤ (eqJac P x *ᵥ y) ⬝ᵥ (eqJac P x *ᵥ y) := by
  by_cases hKne : K.Nonempty
  · by_cases hm : m = 0
    · refine ⟨1, zero_lt_one, fun x _ y ↦ ?_⟩
      subst hm
      simp [dotProduct]
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let S : Set (EuclideanSpace ℝ (Fin m)) := Metric.sphere 0 1
      have hS_comp : IsCompact S := isCompact_sphere 0 1
      have hS_ne : S.Nonempty := by
        let e₀ : EuclideanSpace ℝ (Fin m) :=
          EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hm⟩ (1 : ℝ)
        refine ⟨e₀, ?_⟩
        rw [Metric.mem_sphere, dist_zero_right]
        have hsq : ‖e₀‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [e₀]
        nlinarith [norm_nonneg e₀]
      let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ :=
        fun q ↦ (eqJac P q.1 *ᵥ q.2.ofLp) ⬝ᵥ (eqJac P q.1 *ᵥ q.2.ofLp)
      have hf_cont : Continuous f := by
        have hmul : Continuous fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
            eqJac P q.1 *ᵥ q.2.ofLp := by
          refine continuous_pi fun i ↦ ?_
          simp only [Matrix.mulVec, dotProduct, eqJac_apply]
          refine continuous_sum_finset _ fun j _ ↦ Continuous.mul ?_ ?_
          · exact (EuclideanSpace.proj i).continuous.comp ((hContH j).comp continuous_fst)
          · exact (EuclideanSpace.proj j).continuous.comp continuous_snd
        exact continuous_sum_finset _ fun i _ ↦
          ((continuous_apply i).comp hmul).mul ((continuous_apply i).comp hmul)
      obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, hmin⟩ :=
        (hK.prod hS_comp).exists_isMinOn (hKne.prod hS_ne) hf_cont.continuousOn
      have hpos : 0 < f (x₀, y₀) := by
        have hnonneg : 0 ≤ f (x₀, y₀) := dotProduct_self_nonneg _
        refine lt_of_le_of_ne hnonneg ?_
        intro hEq
        have hmul0 : eqJac P x₀ *ᵥ y₀.ofLp = 0 := dotProduct_self_eq_zero hEq.symm
        have hy0 : y₀.ofLp = 0 := hIndep x₀ hx₀ y₀.ofLp hmul0
        have hy_norm : ‖y₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hy₀
        have hy_zero : y₀ = 0 := by ext j; exact congr_fun hy0 j
        rw [hy_zero, norm_zero] at hy_norm
        norm_num at hy_norm
      refine ⟨f (x₀, y₀), hpos, fun x hx y ↦ ?_⟩
      by_cases hy : y = 0
      · simp [hy]
      · let yE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 y
        have hyE_ne : yE ≠ 0 := by
          intro h0
          apply hy
          ext j
          exact congr_arg (fun z : EuclideanSpace ℝ (Fin m) ↦ z.ofLp j) h0
        have hnorm_pos : 0 < ‖yE‖ := norm_pos_iff.mpr hyE_ne
        have hnorm_sq : ‖yE‖ ^ 2 = y ⬝ᵥ y := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [yE, dotProduct, sq]
        let u : EuclideanSpace ℝ (Fin m) := (‖yE‖⁻¹) • yE
        have huS : u ∈ S := by
          simp [S, u, norm_smul, inv_mul_cancel₀ (ne_of_gt hnorm_pos)]
        have hle : f (x₀, y₀) ≤ f (x, u) := hmin ⟨hx, huS⟩
        have hscale : eqJac P x *ᵥ u.ofLp = ‖yE‖⁻¹ • (eqJac P x *ᵥ y) := by
          have hu_ofLp : u.ofLp = ‖yE‖⁻¹ • y := by ext j; rfl
          rw [hu_ofLp, Matrix.mulVec_smul]
        have hfu : f (x, u) = (‖yE‖⁻¹) ^ 2 * ((eqJac P x *ᵥ y) ⬝ᵥ (eqJac P x *ᵥ y)) := by
          change (eqJac P x *ᵥ u.ofLp) ⬝ᵥ (eqJac P x *ᵥ u.ofLp) = _
          rw [hscale, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
          ring
        rw [hfu] at hle
        rw [← hnorm_sq]
        have hmul_le := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖yE‖)
        have hcancel : (‖yE‖⁻¹) ^ 2 * ((eqJac P x *ᵥ y) ⬝ᵥ (eqJac P x *ᵥ y)) * ‖yE‖ ^ 2 =
            (eqJac P x *ᵥ y) ⬝ᵥ (eqJac P x *ᵥ y) := by
          field_simp [ne_of_gt hnorm_pos]
        linarith
  · refine ⟨1, zero_lt_one, fun x hx _ ↦ (hKne ⟨x, hx⟩).elim⟩

/-- If `{x^k}` lies in a compact set `K` on which all constraint gradients are linearly independent
and `∇h_j` are continuous, then `AssumptionB2LimitLICQ` holds. -/
theorem assumptionB2LimitLICQ_of_compact_licq {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (hxK : ∀ k, (v k).x ∈ K)
    (hContH : ∀ j, Continuous (∇ (P.eqCon j)))
    (hLICQ : ∀ x ∈ K, ∀ (y : Fin m → ℝ) (w : Fin p → ℝ),
      eqJac P x *ᵥ y + ineqJac P x *ᵥ w = 0 → y = 0 ∧ w = 0) :
    AssumptionB2LimitLICQ P v := by
  constructor
  · intro φ xBar _ _ hTendX _ y w _ hLin
    have hxBar : xBar ∈ K :=
      hK.isClosed.mem_of_tendsto hTendX (Eventually.of_forall fun k ↦ hxK (φ k))
    exact hLICQ xBar hxBar y w hLin
  · obtain ⟨c_h, hc_pos, hgram⟩ := exists_eqJac_gram_lower_bound_of_compact P hK hContH
      (fun x hx y hy ↦ (hLICQ x hx y 0 (by simpa using hy)).1)
    exact ⟨c_h, hc_pos, fun k y ↦ hgram (v k).x (hxK k) y⟩

/-! ### 2. Lemma 4.1: Boundedness of the Merit Function and KKT Residual Blocks -/

/-- Monotone non-increase of `φ(v^k)` implies `φ(v^k) ≤ φ(v^0)` for all `k`. -/
theorem merit_le_initial_of_antitone {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p)
    (hmono : ∀ k, merit P (v (k + 1)) ≤ merit P (v k)) :
    ∀ k, merit P (v k) ≤ merit P (v 0) := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact le_trans (hmono k) ih

/-- Every coordinate of `k(v)` is bounded in magnitude by `√φ(v)`. -/
theorem abs_kktMap_le_sqrt_merit {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (idx : BlockIdx n m p) :
    |kktMap P v idx| ≤ Real.sqrt (merit P v) := by
  have hsq : (kktMap P v idx) ^ 2 ≤ merit P v := by
    rw [merit_def]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (kktMap P v j)) (Finset.mem_univ idx)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- **Lemma 4.1 (`kvBound`)**: if `{φ(v^k)}` is monotonically non-increasing, then `{φ(v^k)}`,
`{k(v^k)}`, and each named residual block `∇_x L(v^k)`, `h(x^k)`, `g(x^k) - s^k`, and `Z^k s^k`
are uniformly bounded by `φ(v^0)` and `√φ(v^0)`. -/
theorem merit_and_kktMap_bounded {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p)
    (hmono : ∀ k, merit P (v (k + 1)) ≤ merit P (v k)) :
    (∀ k, merit P (v k) ≤ merit P (v 0)) ∧
    (∀ k idx, |kktMap P (v k) idx| ≤ Real.sqrt (merit P (v 0))) ∧
    (∀ k i, |lagGradX P (v k) i| ≤ Real.sqrt (merit P (v 0))) ∧
    (∀ k j, |P.eqCon j (v k).x| ≤ Real.sqrt (merit P (v 0))) ∧
    (∀ k i, |P.ineqCon i (v k).x - (v k).s i| ≤ Real.sqrt (merit P (v 0))) ∧
    (∀ k i, |(v k).z i * (v k).s i| ≤ Real.sqrt (merit P (v 0))) := by
  have hle := merit_le_initial_of_antitone P v hmono
  have hkkt : ∀ k idx, |kktMap P (v k) idx| ≤ Real.sqrt (merit P (v 0)) := fun k idx ↦
    le_trans (abs_kktMap_le_sqrt_merit P (v k) idx) (Real.sqrt_le_sqrt (hle k))
  refine ⟨hle, hkkt, ?_, ?_, ?_, ?_⟩
  · intro k i; simpa [kktMap_x] using hkkt k (Sum.inl (Sum.inl i))
  · intro k j; simpa [kktMap_y] using hkkt k (Sum.inl (Sum.inr j))
  · intro k i; simpa [kktMap_w] using hkkt k (Sum.inr (Sum.inl i))
  · intro k i; simpa [kktMap_z] using hkkt k (Sum.inr (Sum.inr (Sum.inr i)))

/-! ### 3. Lemma 4.2: Boundedness of the Slack Sequence `{s^k}` -/

private lemma exists_bound_on_closedBall {n : ℕ} {α : Type*} [SeminormedAddCommGroup α]
    {g : EuclideanSpace ℝ (Fin n) → α} (hg : Continuous g) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_bound_of_continuousOn
      hg.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx ↦ le_trans (hC x hx) (le_max_left _ _)⟩

private lemma slack_bounded_of_merit_le {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p)
    {M_φ : ℝ}
    (hB1 : AssumptionB1 v)
    (hContG : ∀ i, Continuous (P.ineqCon i))
    (hMerit : ∀ k, merit P (v k) ≤ M_φ)
    (hPos : ∀ k, IsStrictlyPositive (v k)) :
    ∃ M_s > 0, ∀ k i, 0 < (v k).s i ∧ (v k).s i ≤ M_s := by
  obtain ⟨M_x, hMx⟩ := hB1
  have hC : ∀ i : Fin p, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M_x, |P.ineqCon i x| ≤ C := by
    intro i
    obtain ⟨C, hC0, hCb⟩ := exists_bound_on_closedBall (hContG i) M_x
    exact ⟨C, hC0, fun x hx ↦ by simpa [Real.norm_eq_abs] using hCb x hx⟩
  choose C hC0 hCb using hC
  let C_g : ℝ := ∑ i : Fin p, C i
  have hCg0 : 0 ≤ C_g := Finset.sum_nonneg fun i _ ↦ hC0 i
  let M_s : ℝ := C_g + Real.sqrt M_φ + 1
  have hMs_pos : 0 < M_s := by
    have : 0 ≤ Real.sqrt M_φ := Real.sqrt_nonneg M_φ
    linarith
  refine ⟨M_s, hMs_pos, fun k i ↦ ⟨((isStrictlyPositive_iff _).mp (hPos k)).2.1 i, ?_⟩⟩
  have hxmem : (v k).x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) M_x := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hMx k
  have hgi : |P.ineqCon i (v k).x| ≤ C_g :=
    le_trans (hCb i (v k).x hxmem)
      (Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i))
  have hdiff : |P.ineqCon i (v k).x - (v k).s i| ≤ Real.sqrt M_φ := by
    have h1 := abs_kktMap_le_sqrt_merit P (v k) (Sum.inr (Sum.inl i))
    simp only [kktMap_w] at h1
    exact le_trans h1 (Real.sqrt_le_sqrt (hMerit k))
  have hs_le : (v k).s i ≤ |P.ineqCon i (v k).x| + |P.ineqCon i (v k).x - (v k).s i| := by
    linarith [le_abs_self (P.ineqCon i (v k).x), neg_abs_le (P.ineqCon i (v k).x - (v k).s i)]
  linarith

/-- **Lemma 4.2 (`sBound`)**: under Assumption `(B1)`, continuity of `g`, boundedness of the merit
function, and strict positivity of iterates, the slack sequence `{s^k}` is strictly positive and
uniformly bounded above. -/
theorem slack_bounded {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p)
    (hB1 : AssumptionB1 v)
    (hContG : ∀ i, Continuous (P.ineqCon i))
    (hMerit : ∀ k, merit P (v k) ≤ merit P (v 0))
    (hPos : ∀ k, IsStrictlyPositive (v k)) :
    ∃ M_s > 0, ∀ k i, 0 < (v k).s i ∧ (v k).s i ≤ M_s :=
  slack_bounded_of_merit_le P v hB1 hContG hMerit hPos

/-! ### 4. Lemma 4.3: Boundedness of the Multipliers `{w^k} = {z^k}` -/

private lemma exists_subseq_tendsto_atTop {r : ℕ → ℝ} (hnonneg : ∀ k, 0 ≤ r k)
    (hunb : ∀ M : ℝ, ∃ k, M < r k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 0 < r (φ k)) ∧
      Tendsto (fun k ↦ r (φ k)) atTop atTop := by
  have hstep : ∀ (N n₀ : ℕ), ∃ k, n₀ < k ∧ (N + 1 : ℝ) < r k := by
    intro N n₀
    let B : ℝ := max (N + 1 : ℝ) (∑ j ∈ Finset.range (n₀ + 1), r j)
    obtain ⟨k, hk⟩ := hunb B
    have hk_gt : n₀ < k := by
      by_contra hle
      have hmem : k ∈ Finset.range (n₀ + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))
      have hrk_le : r k ≤ ∑ j ∈ Finset.range (n₀ + 1), r j :=
        Finset.single_le_sum (fun j _ ↦ hnonneg j) hmem
      linarith [le_max_right (N + 1 : ℝ) (∑ j ∈ Finset.range (n₀ + 1), r j)]
    exact ⟨k, hk_gt, lt_of_le_of_lt (le_max_left _ _) hk⟩
  choose next hnext_gt hnext_val using hstep
  let φ : ℕ → ℕ := Nat.rec (next 0 0) (fun k prev ↦ next (k + 1) prev)
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ hnext_gt (k + 1) (φ k)
  have hφ_lb : ∀ k : ℕ, (k : ℝ) + 1 < r (φ k) := by
    intro k
    cases k with
    | zero => simpa [φ] using hnext_val 0 0
    | succ k =>
      have h := hnext_val (k + 1) (φ k)
      push_cast at h ⊢
      simpa [φ] using h
  have hφ_pos : ∀ k : ℕ, 0 < r (φ k) := fun k ↦ lt_trans (by positivity) (hφ_lb k)
  have hφ_tend : Tendsto (fun k ↦ r (φ k)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    linarith [hφ_lb k]
  exact ⟨φ, hφ_mono, hφ_pos, hφ_tend⟩

private lemma tendsto_zero_of_abs_le_inv_mul {r : ℕ → ℝ} {a : ℕ → ℝ} {C : ℝ}
    (hr_top : Tendsto r atTop atTop)
    (hbound : ∀ k, |a k| ≤ (r k)⁻¹ * C) :
    Tendsto a atTop (𝓝 0) := by
  have hinv : Tendsto (fun k ↦ (r k)⁻¹ * C) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hr_top).mul_const C
  have hneg : Tendsto (fun k ↦ -((r k)⁻¹ * C)) atTop (𝓝 0) := by
    simpa using hinv.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hneg hinv ?_ ?_
  · intro k; linarith [(abs_le.mp (hbound k)).1]
  · intro k; linarith [(abs_le.mp (hbound k)).2]

private lemma multiplier_wz_bounded_of_merit_le {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p)
    {M_φ : ℝ}
    (hB1 : AssumptionB1 v)
    (hB2 : AssumptionB2LimitLICQ P v)
    (hContF : Continuous (∇ P.obj))
    (hContH : ∀ j, Continuous (∇ (P.eqCon j)))
    (hContG : ∀ i, Continuous (∇ (P.ineqCon i)))
    (hContGVal : ∀ i, Continuous (P.ineqCon i))
    (hMerit : ∀ k, merit P (v k) ≤ M_φ)
    (hPos : ∀ k, IsStrictlyPositive (v k))
    (hwz : ∀ k, (v k).w = (v k).z) :
    ∃ M_z > 0, ∀ k i, 0 < (v k).z i ∧ (v k).w i = (v k).z i ∧ (v k).z i ≤ M_z := by
  obtain ⟨M_s, hMs_pos, hMs⟩ := slack_bounded_of_merit_le P v hB1 hContGVal hMerit hPos
  obtain ⟨M_x, hMx⟩ := hB1
  let R_x : ℝ := max M_x 0
  have hxBall : ∀ k, (v k).x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans (hMx k) (le_max_left M_x 0)
  obtain ⟨C_f, hCf0, hCf⟩ := exists_bound_on_closedBall hContF R_x
  let C_rhs : ℝ := C_f + Real.sqrt M_φ
  have hRHS_bound : ∀ k (idx : Fin n),
      |(eqJac P (v k).x *ᵥ (v k).y + ineqJac P (v k).x *ᵥ (v k).w) idx| ≤ C_rhs := by
    intro k idx
    have heq : (eqJac P (v k).x *ᵥ (v k).y + ineqJac P (v k).x *ᵥ (v k).w) idx =
        (∇ P.obj (v k).x).ofLp idx - lagGradX P (v k) idx := by
      have hlag := congr_fun (lagGradX_def P (v k)) idx
      simp only [Pi.sub_apply, Pi.add_apply] at hlag ⊢
      linarith
    rw [heq]
    have h1 : |(∇ P.obj (v k).x).ofLp idx| ≤ C_f :=
      le_trans (abs_ofLp_le_norm (∇ P.obj (v k).x) idx) (hCf (v k).x (hxBall k))
    have h2 : |lagGradX P (v k) idx| ≤ Real.sqrt M_φ := by
      have h := abs_kktMap_le_sqrt_merit P (v k) (Sum.inl (Sum.inl idx))
      simp only [kktMap_x] at h
      exact le_trans h (Real.sqrt_le_sqrt (hMerit k))
    calc |(∇ P.obj (v k).x).ofLp idx - lagGradX P (v k) idx|
        ≤ |(∇ P.obj (v k).x).ofLp idx| + |lagGradX P (v k) idx| := abs_sub _ _
      _ ≤ C_f + Real.sqrt M_φ := add_le_add h1 h2
  by_contra hUnb
  let r : ℕ → ℝ := fun k ↦ Real.sqrt ((v k).y ⬝ᵥ (v k).y + (v k).w ⬝ᵥ (v k).w)
  have hr_nonneg : ∀ k, 0 ≤ r k := fun k ↦ Real.sqrt_nonneg _
  have hr_unb : ∀ M : ℝ, ∃ k, M < r k := by
    intro M
    let M' : ℝ := max M 1
    have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hnot : ¬ ∀ k i, 0 < (v k).z i ∧ (v k).w i = (v k).z i ∧ (v k).z i ≤ M' := by
      intro h
      exact hUnb ⟨M', hM'_pos, h⟩
    push Not at hnot
    obtain ⟨k, i, hki⟩ := hnot
    have hzk_pos : 0 < (v k).z i := ((isStrictlyPositive_iff _).mp (hPos k)).2.2 i
    have hgt : M' < (v k).z i := hki hzk_pos (congr_fun (hwz k) i)
    have hwi_eq : (v k).w i = (v k).z i := congr_fun (hwz k) i
    have hsq : ((v k).z i) ^ 2 ≤ (v k).y ⬝ᵥ (v k).y + (v k).w ⬝ᵥ (v k).w := by
      rw [← hwi_eq]
      linarith [dotProduct_self_nonneg (v k).y, sq_le_dotProduct_self (v k).w i]
    have hle_r : (v k).z i ≤ r k := by
      rw [← Real.sqrt_sq (le_of_lt hzk_pos)]
      exact Real.sqrt_le_sqrt hsq
    exact ⟨k, lt_of_le_of_lt (le_max_left M 1) (lt_of_lt_of_le hgt hle_r)⟩
  obtain ⟨φ, hφ_mono, hφ_pos, hφ_top⟩ := exists_subseq_tendsto_atTop hr_nonneg hr_unb
  let yHat : ℕ → Fin m → ℝ := fun k ↦ (r (φ k))⁻¹ • (v (φ k)).y
  let wHat : ℕ → Fin p → ℝ := fun k ↦ (r (φ k))⁻¹ • (v (φ k)).w
  have hnorm_one : ∀ k, yHat k ⬝ᵥ yHat k + wHat k ⬝ᵥ wHat k = 1 := by
    intro k
    have hrk_pos : 0 < r (φ k) := hφ_pos k
    have hsum_nonneg : 0 ≤ (v (φ k)).y ⬝ᵥ (v (φ k)).y + (v (φ k)).w ⬝ᵥ (v (φ k)).w :=
      add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _)
    have hrk_sq : (r (φ k)) ^ 2 = (v (φ k)).y ⬝ᵥ (v (φ k)).y + (v (φ k)).w ⬝ᵥ (v (φ k)).w :=
      Real.sq_sqrt hsum_nonneg
    simp only [yHat, wHat, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hne : r (φ k) ≠ 0 := ne_of_gt hrk_pos
    calc (r (φ k))⁻¹ * ((r (φ k))⁻¹ * ((v (φ k)).y ⬝ᵥ (v (φ k)).y)) +
          (r (φ k))⁻¹ * ((r (φ k))⁻¹ * ((v (φ k)).w ⬝ᵥ (v (φ k)).w))
        = (r (φ k))⁻¹ ^ 2 * ((v (φ k)).y ⬝ᵥ (v (φ k)).y + (v (φ k)).w ⬝ᵥ (v (φ k)).w) := by ring
      _ = (r (φ k))⁻¹ ^ 2 * (r (φ k)) ^ 2 := by rw [hrk_sq]
      _ = 1 := by field_simp [hne]
  let Kx : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R_x
  let Ks : Set (Fin p → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) M_s
  let Ky : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  let Kw : Set (Fin p → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hComp : IsCompact (Kx ×ˢ (Ks ×ˢ (Ky ×ˢ Kw))) :=
    (isCompact_closedBall 0 R_x).prod
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
        ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
          (isCompact_univ_pi fun _ ↦ isCompact_Icc)))
  let seq : ℕ → EuclideanSpace ℝ (Fin n) × (Fin p → ℝ) × (Fin m → ℝ) × (Fin p → ℝ) :=
    fun k ↦ ((v (φ k)).x, (v (φ k)).s, yHat k, wHat k)
  have hseq_mem : ∀ k, seq k ∈ Kx ×ˢ (Ks ×ˢ (Ky ×ˢ Kw)) := by
    intro k
    refine ⟨hxBall (φ k), ?_, ?_, ?_⟩
    · intro i _
      exact ⟨le_of_lt (hMs (φ k) i).1, (hMs (φ k) i).2⟩
    · intro j _
      have hsq : (yHat k j) ^ 2 ≤ 1 := by
        linarith [sq_le_dotProduct_self (yHat k) j, dotProduct_self_nonneg (wHat k), hnorm_one k]
      have habs : |yHat k j| ≤ 1 := by
        nlinarith [sq_abs (yHat k j), abs_nonneg (yHat k j)]
      exact abs_le.mp habs
    · intro i _
      have hsq : (wHat k i) ^ 2 ≤ 1 := by
        linarith [sq_le_dotProduct_self (wHat k) i, dotProduct_self_nonneg (yHat k), hnorm_one k]
      have habs : |wHat k i| ≤ 1 := by
        nlinarith [sq_abs (wHat k i), abs_nonneg (wHat k i)]
      exact abs_le.mp habs
  obtain ⟨⟨xBar, sBar, yBar, wBar⟩, _, ψ, hψ_mono, hTend⟩ := hComp.tendsto_subseq hseq_mem
  let η : ℕ → ℕ := φ ∘ ψ
  have hη_mono : StrictMono η := hφ_mono.comp hψ_mono
  have hTendX : Tendsto (fun k ↦ (v (η k)).x) atTop (𝓝 xBar) :=
    continuous_fst.continuousAt.tendsto.comp hTend
  have hTendS : Tendsto (fun k ↦ (v (η k)).s) atTop (𝓝 sBar) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hTend
  have hTendY : Tendsto (fun k ↦ yHat (ψ k)) atTop (𝓝 yBar) :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hTend
  have hTendW : Tendsto (fun k ↦ wHat (ψ k)) atTop (𝓝 wBar) :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hTend
  have hrη_top : Tendsto (fun k ↦ r (η k)) atTop atTop :=
    hφ_top.comp hψ_mono.tendsto_atTop
  have hBar_norm : yBar ⬝ᵥ yBar + wBar ⬝ᵥ wBar = 1 := by
    have hdot_cont : Continuous fun q : (Fin m → ℝ) × (Fin p → ℝ) ↦ q.1 ⬝ᵥ q.1 + q.2 ⬝ᵥ q.2 := by
      refine Continuous.add ?_ ?_
      · exact continuous_sum_finset _ fun j _ ↦
          ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp continuous_fst)
      · exact continuous_sum_finset _ fun i _ ↦
          ((continuous_apply i).comp continuous_snd).mul ((continuous_apply i).comp continuous_snd)
    have hT1 : Tendsto (fun k ↦ yHat (ψ k) ⬝ᵥ yHat (ψ k) + wHat (ψ k) ⬝ᵥ wHat (ψ k))
        atTop (𝓝 (yBar ⬝ᵥ yBar + wBar ⬝ᵥ wBar)) :=
      hdot_cont.continuousAt.tendsto.comp (hTendY.prodMk_nhds hTendW)
    have hT2 : Tendsto (fun k ↦ yHat (ψ k) ⬝ᵥ yHat (ψ k) + wHat (ψ k) ⬝ᵥ wHat (ψ k))
        atTop (𝓝 1) := by
      simp [hnorm_one]
    exact tendsto_nhds_unique hT1 hT2
  have hActive : ∀ i, sBar i ≠ 0 → wBar i = 0 := by
    intro i hsi
    have hprod_tend : Tendsto (fun k ↦ wHat (ψ k) i * (v (η k)).s i) atTop (𝓝 (wBar i * sBar i)) :=
      ((continuous_apply i).continuousAt.tendsto.comp hTendW).mul
        ((continuous_apply i).continuousAt.tendsto.comp hTendS)
    have hprod_zero : Tendsto (fun k ↦ wHat (ψ k) i * (v (η k)).s i) atTop (𝓝 0) := by
      refine tendsto_zero_of_abs_le_inv_mul (C := Real.sqrt M_φ) hrη_top fun k ↦ ?_
      have heq : wHat (ψ k) i * (v (η k)).s i = (r (η k))⁻¹ * ((v (η k)).z i * (v (η k)).s i) := by
        simp only [wHat, Pi.smul_apply, smul_eq_mul, η, Function.comp_apply, congr_fun (hwz _) i]
        ring
      have hrη_pos : 0 < r (η k) := hφ_pos (ψ k)
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hrη_pos)]
      have hzs : |(v (η k)).z i * (v (η k)).s i| ≤ Real.sqrt M_φ := by
        have h := abs_kktMap_le_sqrt_merit P (v (η k)) (Sum.inr (Sum.inr (Sum.inr i)))
        simp only [kktMap_z] at h
        exact le_trans h (Real.sqrt_le_sqrt (hMerit (η k)))
      exact mul_le_mul_of_nonneg_left hzs (le_of_lt (inv_pos.mpr hrη_pos))
    have hmul0 : wBar i * sBar i = 0 := tendsto_nhds_unique hprod_tend hprod_zero
    exact (mul_eq_zero.mp hmul0).resolve_right hsi
  have hLin : eqJac P xBar *ᵥ yBar + ineqJac P xBar *ᵥ wBar = 0 := by
    ext idx
    have hTend_lhs : Tendsto
        (fun k ↦ (eqJac P (v (η k)).x *ᵥ yHat (ψ k) + ineqJac P (v (η k)).x *ᵥ wHat (ψ k)) idx)
        atTop (𝓝 ((eqJac P xBar *ᵥ yBar + ineqJac P xBar *ᵥ wBar) idx)) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, eqJac_apply, ineqJac_apply]
      refine Tendsto.add (tendsto_sum_finset _ fun j _ ↦ ?_) (tendsto_sum_finset _ fun i _ ↦ ?_)
      · exact (((EuclideanSpace.proj idx).continuous.comp (hContH j)).continuousAt.tendsto.comp
          hTendX).mul ((continuous_apply j).continuousAt.tendsto.comp hTendY)
      · exact (((EuclideanSpace.proj idx).continuous.comp (hContG i)).continuousAt.tendsto.comp
          hTendX).mul ((continuous_apply i).continuousAt.tendsto.comp hTendW)
    have hTend_zero : Tendsto
        (fun k ↦ (eqJac P (v (η k)).x *ᵥ yHat (ψ k) + ineqJac P (v (η k)).x *ᵥ wHat (ψ k)) idx)
        atTop (𝓝 0) := by
      refine tendsto_zero_of_abs_le_inv_mul (C := C_rhs) hrη_top fun k ↦ ?_
      have heq : (eqJac P (v (η k)).x *ᵥ yHat (ψ k) + ineqJac P (v (η k)).x *ᵥ wHat (ψ k)) idx =
          (r (η k))⁻¹ * (eqJac P (v (η k)).x *ᵥ (v (η k)).y +
            ineqJac P (v (η k)).x *ᵥ (v (η k)).w) idx := by
        simp only [yHat, wHat, η, Function.comp_apply, Matrix.mulVec_smul, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      have hrη_pos : 0 < r (η k) := hφ_pos (ψ k)
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hrη_pos)]
      exact mul_le_mul_of_nonneg_left (hRHS_bound (η k) idx)
        (le_of_lt (inv_pos.mpr hrη_pos))
    exact tendsto_nhds_unique hTend_lhs hTend_zero
  obtain ⟨hyBar0, hwBar0⟩ := hB2.1 η xBar sBar hη_mono hTendX hTendS yBar wBar hActive hLin
  rw [hyBar0, hwBar0] at hBar_norm
  simp at hBar_norm

/-- **Lemma 4.3 (`zBound`)**: under Assumptions `(B1)` and `(B2)`, continuity of the problem
gradients and inequality constraints, boundedness of the merit function, strict positivity, and
`w^k = z^k`, the multiplier sequence `{w^k} = {z^k}` is strictly positive and uniformly bounded. -/
theorem multiplier_wz_bounded {n m p : ℕ} (P : NLP n m p) (v : ℕ → State n m p)
    (hB1 : AssumptionB1 v)
    (hB2 : AssumptionB2LimitLICQ P v)
    (hContF : Continuous (∇ P.obj))
    (hContH : ∀ j, Continuous (∇ (P.eqCon j)))
    (hContG : ∀ i, Continuous (∇ (P.ineqCon i)))
    (hContGVal : ∀ i, Continuous (P.ineqCon i))
    (hMerit : ∀ k, merit P (v k) ≤ merit P (v 0))
    (hPos : ∀ k, IsStrictlyPositive (v k))
    (hwz : ∀ k, (v k).w = (v k).z) :
    ∃ M_z > 0, ∀ k i, 0 < (v k).z i ∧ (v k).w i = (v k).z i ∧ (v k).z i ≤ M_z :=
  multiplier_wz_bounded_of_merit_le P v hB1 hB2 hContF hContH hContG hContGVal hMerit hPos hwz

/-! ### 5. Lemma 4.4: Lower Bounds on `{s^k}, {z^k}` and Boundedness of `{y^k}` -/

/-- Explicit normal-equation representation of the equality multiplier vector:
`y = -((∇h(x))ᵀ ∇h(x))⁻¹ (∇h(x))ᵀ [∇_x L(v) - ∇f(x) + ∇g(x) w]`. -/
theorem eqMultiplier_normal_eq {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hunit : IsUnit ((eqJac P v.x)ᵀ * eqJac P v.x)) :
    v.y = -(((eqJac P v.x)ᵀ * eqJac P v.x)⁻¹ * (eqJac P v.x)ᵀ) *ᵥ
      (lagGradX P v - (∇ P.obj v.x).ofLp + ineqJac P v.x *ᵥ v.w) := by
  have hres : lagGradX P v - (∇ P.obj v.x).ofLp + ineqJac P v.x *ᵥ v.w =
      -(eqJac P v.x *ᵥ v.y) := by
    ext i
    have hlag := congr_fun (lagGradX_def P v) i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hlag ⊢
    linarith
  have hinv : ((eqJac P v.x)ᵀ * eqJac P v.x)⁻¹ * ((eqJac P v.x)ᵀ * eqJac P v.x) = 1 :=
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp hunit)
  rw [hres, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    hinv, Matrix.one_mulVec]

/-- **Lemma 4.4 (`yBound`)**: if `{v^k} ⊂ Ω(ε)` for `ε > 0` under Assumptions `(B1)`–`(B2)` and
`w^k = z^k`, then `{s^k}` and `{z^k}` are uniformly bounded below away from zero and `{y^k}` is
uniformly bounded. -/
theorem slack_z_bounded_below_and_y_bounded {n m p : ℕ} [NeZero p]
    (P : NLP n m p) (v : ℕ → State n m p) (v₀ : State n m p) (ε : ℝ)
    (hε : 0 < ε) (hφ₀ : 0 < merit P v₀) (hv₀ : IsStrictlyPositive v₀)
    (hΩ : ∀ k, v k ∈ omegaSet P v₀ ε)
    (hB1 : AssumptionB1 v)
    (hB2 : AssumptionB2LimitLICQ P v)
    (hContF : Continuous (∇ P.obj))
    (hContH : ∀ j, Continuous (∇ (P.eqCon j)))
    (hContG : ∀ i, Continuous (∇ (P.ineqCon i)))
    (hContGVal : ∀ i, Continuous (P.ineqCon i))
    (hwz : ∀ k, (v k).w = (v k).z) :
    (∃ c_s > 0, ∀ k i, c_s ≤ (v k).s i) ∧
    (∃ c_z > 0, ∀ k i, c_z ≤ (v k).z i) ∧
    (∃ M_y > 0, ∀ k j, |(v k).y j| ≤ M_y) := by
  have hΩ' : ∀ k, IsStrictlyPositive (v k) ∧ ε ≤ merit P (v k) ∧ merit P (v k) ≤ merit P v₀ ∧
      (1 / 2 : ℝ) * minCompl v₀ * (merit P (v k) / merit P v₀) ≤ minCompl (v k) :=
    fun k ↦ (mem_omegaSet_iff P v₀ ε (v k)).mp (hΩ k)
  have hPos : ∀ k, IsStrictlyPositive (v k) := fun k ↦ (hΩ' k).1
  have hMerit : ∀ k, merit P (v k) ≤ merit P v₀ := fun k ↦ (hΩ' k).2.2.1
  obtain ⟨M_s, hMs_pos, hMs⟩ := slack_bounded_of_merit_le P v hB1 hContGVal hMerit hPos
  obtain ⟨M_z, hMz_pos, hMz⟩ :=
    multiplier_wz_bounded_of_merit_le P v hB1 hB2 hContF hContH hContG hContGVal hMerit hPos hwz
  let c_zs : ℝ := (1 / 2 : ℝ) * minCompl v₀ * (ε / merit P v₀)
  have hc_zs_pos : 0 < c_zs := by
    have hmin0 : 0 < minCompl v₀ := minCompl_pos hv₀
    positivity
  have hzs_lb : ∀ k i, c_zs ≤ (v k).z i * (v k).s i := by
    intro k i
    have hmin0 : 0 < minCompl v₀ := minCompl_pos hv₀
    have h1 : ε / merit P v₀ ≤ merit P (v k) / merit P v₀ :=
      div_le_div_of_nonneg_right (hΩ' k).2.1 (le_of_lt hφ₀)
    have h2 : c_zs ≤ (1 / 2 : ℝ) * minCompl v₀ * (merit P (v k) / merit P v₀) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    exact le_trans h2 (le_trans (hΩ' k).2.2.2 (minCompl_le (v k) i))
  have hs_lb : ∃ c_s > 0, ∀ k i, c_s ≤ (v k).s i := by
    refine ⟨c_zs / M_z, div_pos hc_zs_pos hMz_pos, fun k i ↦ ?_⟩
    rw [div_le_iff₀ hMz_pos]
    have hle : (v k).z i * (v k).s i ≤ (v k).s i * M_z := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hMz k i).2.2 (le_of_lt (hMs k i).1)
    exact le_trans (hzs_lb k i) hle
  have hz_lb : ∃ c_z > 0, ∀ k i, c_z ≤ (v k).z i := by
    refine ⟨c_zs / M_s, div_pos hc_zs_pos hMs_pos, fun k i ↦ ?_⟩
    rw [div_le_iff₀ hMs_pos]
    exact le_trans (hzs_lb k i)
      (mul_le_mul_of_nonneg_left (hMs k i).2 (le_of_lt (hMz k i).1))
  have hy_ub : ∃ M_y > 0, ∀ k j, |(v k).y j| ≤ M_y := by
    obtain ⟨M_x, hMx⟩ := hB1
    let R_x : ℝ := max M_x 0
    have hxBall : ∀ k, (v k).x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x := fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact le_trans (hMx k) (le_max_left M_x 0)
    obtain ⟨C_f, hCf0, hCf⟩ := exists_bound_on_closedBall hContF R_x
    have hCG : ∀ i : Fin p, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R_x, ‖∇ (P.ineqCon i) x‖ ≤ C :=
      fun i ↦ exists_bound_on_closedBall (hContG i) R_x
    choose CG hCG0 hCGb using hCG
    let B : ℝ := C_f + Real.sqrt (merit P v₀) + (∑ i : Fin p, CG i) * M_z
    have hB0 : 0 ≤ B := by
      have h1 : 0 ≤ ∑ i : Fin p, CG i := Finset.sum_nonneg fun i _ ↦ hCG0 i
      have h2 : 0 ≤ Real.sqrt (merit P v₀) := Real.sqrt_nonneg _
      nlinarith
    have hEqJac_bound : ∀ k (l : Fin n), |(eqJac P (v k).x *ᵥ (v k).y) l| ≤ B := by
      intro k l
      have heq : (eqJac P (v k).x *ᵥ (v k).y) l =
          (∇ P.obj (v k).x).ofLp l - lagGradX P (v k) l - (ineqJac P (v k).x *ᵥ (v k).w) l := by
        have hlag := congr_fun (lagGradX_def P (v k)) l
        simp only [Pi.sub_apply] at hlag ⊢
        linarith
      rw [heq]
      have h1 : |(∇ P.obj (v k).x).ofLp l| ≤ C_f :=
        le_trans (abs_ofLp_le_norm (∇ P.obj (v k).x) l) (hCf (v k).x (hxBall k))
      have h2 : |lagGradX P (v k) l| ≤ Real.sqrt (merit P v₀) := by
        have h := abs_kktMap_le_sqrt_merit P (v k) (Sum.inl (Sum.inl l))
        simp only [kktMap_x] at h
        exact le_trans h (Real.sqrt_le_sqrt (hMerit k))
      have h3 : |(ineqJac P (v k).x *ᵥ (v k).w) l| ≤ (∑ i : Fin p, CG i) * M_z := by
        simp only [Matrix.mulVec, dotProduct, ineqJac_apply]
        calc |∑ i : Fin p, (∇ (P.ineqCon i) (v k).x).ofLp l * (v k).w i|
            ≤ ∑ i : Fin p, |(∇ (P.ineqCon i) (v k).x).ofLp l * (v k).w i| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin p, CG i * M_z := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul]
              have hg : |(∇ (P.ineqCon i) (v k).x).ofLp l| ≤ CG i :=
                le_trans (abs_ofLp_le_norm (∇ (P.ineqCon i) (v k).x) l)
                  (hCGb i (v k).x (hxBall k))
              have hw : |(v k).w i| ≤ M_z := by
                rw [(hMz k i).2.1, abs_of_pos (hMz k i).1]
                exact (hMz k i).2.2
              exact mul_le_mul hg hw (abs_nonneg _) (hCG0 i)
          _ = (∑ i : Fin p, CG i) * M_z := by rw [Finset.sum_mul]
      calc |(∇ P.obj (v k).x).ofLp l - lagGradX P (v k) l - (ineqJac P (v k).x *ᵥ (v k).w) l|
          ≤ |(∇ P.obj (v k).x).ofLp l - lagGradX P (v k) l| +
              |(ineqJac P (v k).x *ᵥ (v k).w) l| := abs_sub _ _
        _ ≤ |(∇ P.obj (v k).x).ofLp l| + |lagGradX P (v k) l| +
              |(ineqJac P (v k).x *ᵥ (v k).w) l| := by
            linarith [abs_sub ((∇ P.obj (v k).x).ofLp l) (lagGradX P (v k) l)]
        _ ≤ B := by linarith
    obtain ⟨c_h, hc_h_pos, hgram⟩ := hB2.2
    let M_y : ℝ := Real.sqrt (((n : ℝ) * B ^ 2) / c_h) + 1
    have hMy_pos : 0 < M_y := by
      have : 0 ≤ Real.sqrt (((n : ℝ) * B ^ 2) / c_h) := Real.sqrt_nonneg _
      linarith
    refine ⟨M_y, hMy_pos, fun k j ↦ ?_⟩
    have hdot_ub : (eqJac P (v k).x *ᵥ (v k).y) ⬝ᵥ (eqJac P (v k).x *ᵥ (v k).y) ≤
        (n : ℝ) * B ^ 2 := by
      calc (eqJac P (v k).x *ᵥ (v k).y) ⬝ᵥ (eqJac P (v k).x *ᵥ (v k).y)
          = ∑ l : Fin n, ((eqJac P (v k).x *ᵥ (v k).y) l) ^ 2 := by
            simp [dotProduct, sq]
        _ ≤ ∑ _l : Fin n, B ^ 2 := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [← sq_abs]
            exact sq_le_sq'
              (by linarith [abs_nonneg ((eqJac P (v k).x *ᵥ (v k).y) l), hEqJac_bound k l])
              (hEqJac_bound k l)
        _ = (n : ℝ) * B ^ 2 := by simp
    have hy_sq : ((v k).y j) ^ 2 ≤ ((n : ℝ) * B ^ 2) / c_h := by
      rw [le_div_iff₀ hc_h_pos]
      have h1 : c_h * ((v k).y j) ^ 2 ≤ c_h * ((v k).y ⬝ᵥ (v k).y) :=
        mul_le_mul_of_nonneg_left (sq_le_dotProduct_self (v k).y j) (le_of_lt hc_h_pos)
      linarith [hgram k (v k).y]
    have habs : |(v k).y j| ≤ Real.sqrt (((n : ℝ) * B ^ 2) / c_h) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hy_sq
    linarith
  exact ⟨hs_lb, hz_lb, hy_ub⟩

/-! ### 6. Lemma 4.5: Combined Upper and Lower Bounds on the Primal-Dual Sequence -/

/-- **Lemma 4.5 (`boundAboveBelow` / `boundedness`)**: combining Lemmas 4.1–4.4, any sequence
`{v^k} ⊂ Ω(ε)` satisfying Assumptions `(B1)`–`(B2)` and `w^k = z^k` is uniformly bounded above in
all coordinates and uniformly bounded below away from zero in `(w^k, s^k, z^k)`. -/
theorem iterates_bounded_and_bounded_below {n m p : ℕ} [NeZero p]
    (P : NLP n m p) (v : ℕ → State n m p) (v₀ : State n m p) (ε : ℝ)
    (hε : 0 < ε) (hφ₀ : 0 < merit P v₀) (hv₀ : IsStrictlyPositive v₀)
    (hΩ : ∀ k, v k ∈ omegaSet P v₀ ε)
    (hB1 : AssumptionB1 v)
    (hB2 : AssumptionB2LimitLICQ P v)
    (hContF : Continuous (∇ P.obj))
    (hContH : ∀ j, Continuous (∇ (P.eqCon j)))
    (hContG : ∀ i, Continuous (∇ (P.ineqCon i)))
    (hContGVal : ∀ i, Continuous (P.ineqCon i))
    (hwz : ∀ k, (v k).w = (v k).z) :
    ∃ M_v > 0, ∃ ζ₀ > 0,
      (∀ k idx, |stateToVec (v k) idx| ≤ M_v) ∧
      (∀ k i, ζ₀ ≤ (v k).w i ∧ ζ₀ ≤ (v k).s i ∧ ζ₀ ≤ (v k).z i) := by
  have hΩ' : ∀ k, IsStrictlyPositive (v k) ∧ ε ≤ merit P (v k) ∧ merit P (v k) ≤ merit P v₀ ∧
      (1 / 2 : ℝ) * minCompl v₀ * (merit P (v k) / merit P v₀) ≤ minCompl (v k) :=
    fun k ↦ (mem_omegaSet_iff P v₀ ε (v k)).mp (hΩ k)
  have hPos : ∀ k, IsStrictlyPositive (v k) := fun k ↦ (hΩ' k).1
  have hMerit : ∀ k, merit P (v k) ≤ merit P v₀ := fun k ↦ (hΩ' k).2.2.1
  obtain ⟨M_x, hMx⟩ := hB1
  obtain ⟨M_s, hMs_pos, hMs⟩ := slack_bounded_of_merit_le P v ⟨M_x, hMx⟩ hContGVal hMerit hPos
  obtain ⟨M_z, hMz_pos, hMz⟩ :=
    multiplier_wz_bounded_of_merit_le P v ⟨M_x, hMx⟩ hB2 hContF hContH hContG hContGVal
      hMerit hPos hwz
  obtain ⟨⟨c_s, hc_s_pos, hc_s⟩, ⟨c_z, hc_z_pos, hc_z⟩, ⟨M_y, hMy_pos, hMy⟩⟩ :=
    slack_z_bounded_below_and_y_bounded P v v₀ ε hε hφ₀ hv₀ hΩ ⟨M_x, hMx⟩ hB2
      hContF hContH hContG hContGVal hwz
  let M_v : ℝ := max (max M_x M_y) (max M_s M_z)
  let ζ₀ : ℝ := min c_s c_z
  have hMv_pos : 0 < M_v :=
    lt_of_lt_of_le hMs_pos (le_trans (le_max_left M_s M_z) (le_max_right _ _))
  have hζ₀_pos : 0 < ζ₀ := lt_min hc_s_pos hc_z_pos
  refine ⟨M_v, hMv_pos, ζ₀, hζ₀_pos, ?_, ?_⟩
  · intro k idx
    rcases idx with (i | j) | (i | (i | i))
    · simp only [stateToVec_x]
      exact le_trans (le_trans (abs_ofLp_le_norm (v k).x i) (hMx k))
        (le_trans (le_max_left M_x M_y) (le_max_left _ _))
    · simp only [stateToVec_y]
      exact le_trans (hMy k j) (le_trans (le_max_right M_x M_y) (le_max_left _ _))
    · simp only [stateToVec_w]
      rw [(hMz k i).2.1, abs_of_pos (hMz k i).1]
      exact le_trans (hMz k i).2.2 (le_trans (le_max_right M_s M_z) (le_max_right _ _))
    · simp only [stateToVec_s]
      rw [abs_of_pos (hMs k i).1]
      exact le_trans (hMs k i).2 (le_trans (le_max_left M_s M_z) (le_max_right _ _))
    · simp only [stateToVec_z]
      rw [abs_of_pos (hMz k i).1]
      exact le_trans (hMz k i).2.2 (le_trans (le_max_right M_s M_z) (le_max_right _ _))
  · intro k i
    refine ⟨?_, le_trans (min_le_left c_s c_z) (hc_s k i),
      le_trans (min_le_right c_s c_z) (hc_z k i)⟩
    rw [(hMz k i).2.1]
    exact le_trans (min_le_right c_s c_z) (hc_z k i)

end Papers.arxiv_2406_00436
