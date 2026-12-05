module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v1), https://arxiv.org/abs/2411.08798v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2411_08798.Reparameterization

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Spherical Fixed Points and Orthonormal Tensor Eigenvectors

Formalizes the tensor-eigenvector characterization and complete fixed-point count for orthonormal
multi-index models in Section 2.2 (`\label{prop:fixed-points}`, lines 312–336) of
Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v1`):

* `dualSphereLoss_normHermite_apply`, `hasGradientAt_dualSphereLoss_normHermite`,
  `gradient_dualSphereLoss_normHermite`: closed-form loss and gradient for $\sigma^* = h_p$.
* `prop_fixed_points`: spherical fixed points coincide with unit eigenvectors of
  $T = \sum_{j=1}^k v_j^{\otimes p^*}$ (`prop:fixed-points`).
* `orth_tensor_eigenvectors_complete`, `orth_tensor_pos_eigenvectors_iff`,
  `prop_fixed_points_orthonormal_iff`: complete classification of eigenvectors and fixed points.
* `ncard_pos_orth_tensor_eigenvectors_odd`, `ncard_sphericalFixedPoints_span_odd`,
  `ncard_sphericalFixedPoints_span_even`: cardinality $2^k - 1$ ($\lambda > 0$), $2(2^k - 1)$
  (unit sphere, odd $p^* \ge 3$), and $3^k - 1$ (unit sphere, even $p^* \ge 4$).
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Filter ContinuousLinearMap
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Fixed Points and Orthonormal Tensor Eigenvectors (`prop:fixed-points`) -/

section FixedPointsAndTensors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product of `v i` with a finite linear combination over an orthonormal family `v`. -/
theorem inner_sum_smul_orthonormal {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    (s : Finset (Fin k)) (a : Fin k → ℝ) (i : Fin k) :
    ⟪v i, ∑ j ∈ s, a j • v j⟫_ℝ = if i ∈ s then a i else 0 := by
  rw [inner_sum, Finset.sum_congr rfl fun j _ ↦ show ⟪v i, a j • v j⟫_ℝ =
      if i = j then a j else 0 by
    rw [real_inner_smul_right]; by_cases h : i = j <;> [simp [h, hv.1]; simp [h, hv.2 h]],
    Finset.sum_ite_eq]

/-- Parseval identity for finite linear combinations of an orthonormal family `v`. -/
theorem norm_sq_sum_smul_orthonormal {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    (s : Finset (Fin k)) (a : Fin k → ℝ) : ‖∑ j ∈ s, a j • v j‖ ^ 2 = ∑ j ∈ s, a j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [real_inner_smul_left, inner_sum_smul_orthonormal hv s a i,
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h), sq]

private lemma eq_zero_of_mem_span_of_inner_eq_zero {k : ℕ} {v : Fin k → E} {w : E}
    (hw : w ∈ Submodule.span ℝ (Set.range v)) (horth : ∀ j : Fin k, ⟪v j, w⟫_ℝ = 0) : w = 0 :=
  inner_self_eq_zero.mp <| Submodule.span_induction (p := fun x _ ↦ ⟪x, w⟫_ℝ = 0)
    (by rintro _ ⟨j, rfl⟩; exact horth j) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hw

private lemma smul_sum_smul_mem_span {k : ℕ} {v : Fin k → E} (r : ℝ) (I : Finset (Fin k))
    (ξ : Fin k → ℝ) : r • ∑ j ∈ I, ξ j • v j ∈ Submodule.span ℝ (Set.range v) :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))

private lemma ncard_eq_card_of_bij_finset {α β : Type*} (S : Finset α) (f : α → β) {T : Set β}
    (hmem : ∀ a ∈ S, f a ∈ T) (hsurj : ∀ x ∈ T, ∃ a ∈ S, f a = x) (hinj : Set.InjOn f ↑S) :
    T.ncard = S.card := by
  classical
  have hset : (↑(S.image f) : Set β) = T := Set.ext fun x ↦ by
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨a, ha, hfa⟩ ↦ hfa ▸ hmem a ha, hsurj x⟩
  rw [← hset, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

/-- Single-Hermite expansion of `dualSphereLoss` for $\sigma^* = h_p$. -/
theorem dualSphereLoss_normHermite_apply {k : ℕ} (σ : ℝ → ℝ) (p : ℕ) (v : Fin k → E) (C : ℝ)
    (w : E) : dualSphereLoss σ (normHermite p) v C w =
      C - corrCoeff σ (normHermite p) p * ∑ j : Fin k, ⟪v j, w⟫_ℝ ^ p := by
  simp only [dualSphereLoss_apply, corrCoeff_apply, normHermiteCoeff_normHermite, ↓reduceIte,
    mul_one, Finset.mul_sum, dualActivation_normHermite_right]

/-- `HasGradientAt` for `dualSphereLoss σ (normHermite p) v C` on any real Hilbert space. -/
theorem hasGradientAt_dualSphereLoss_normHermite [CompleteSpace E] {k : ℕ} (σ : ℝ → ℝ) (p : ℕ)
    (v : Fin k → E) (C : ℝ) (w : E) :
    HasGradientAt (dualSphereLoss σ (normHermite p) v C)
      (-(corrCoeff σ (normHermite p) p * (p : ℝ)) •
        ∑ j : Fin k, ⟪v j, w⟫_ℝ ^ (p - 1) • v j) w := by
  rw [hasGradientAt_iff_hasFDerivAt]; let c := corrCoeff σ (normHermite p) p
  have hterm : ∀ j : Fin k, HasFDerivAt (fun x : E ↦ ⟪v j, x⟫_ℝ ^ p)
      (((p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1)) • innerSL ℝ (v j)) w := fun j ↦
    ((hasDerivAt_pow p ⟪v j, w⟫_ℝ).hasFDerivAt.comp w
      (innerSL ℝ (v j)).hasFDerivAt).congr_fderiv (by ext dx; simp [smul_eq_mul, mul_comm])
  have hsum : HasFDerivAt (fun x : E ↦ ∑ j : Fin k, ⟪v j, x⟫_ℝ ^ p)
      (∑ j : Fin k, ((p : ℝ) * ⟪v j, w⟫_ℝ ^ (p - 1)) • innerSL ℝ (v j)) w :=
    (HasFDerivAt.sum fun j _ ↦ hterm j).congr_of_eventuallyEq (Eventually.of_forall fun x ↦
      (Finset.sum_apply x Finset.univ (fun j (y : E) ↦ ⟪v j, y⟫_ℝ ^ p)).symm)
  rw [funext (dualSphereLoss_normHermite_apply σ p v C)]
  refine (((hasFDerivAt_const C w).sub (hsum.const_smul c)).congr_fderiv
    (zero_sub _)).congr_fderiv ?_
  ext dx; simp only [neg_apply, smul_apply, sum_apply, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_left, sum_inner, innerSL_apply_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [c]; ring

/-- Explicit Euclidean gradient of `dualSphereLoss σ (normHermite p) v C`. -/
theorem gradient_dualSphereLoss_normHermite [CompleteSpace E] {k : ℕ} (σ : ℝ → ℝ) (p : ℕ)
    (v : Fin k → E) (C : ℝ) (w : E) :
    gradient (dualSphereLoss σ (normHermite p) v C) w =
      (-(corrCoeff σ (normHermite p) p * (p : ℝ))) • ∑ j : Fin k, ⟪v j, w⟫_ℝ ^ (p - 1) • v j :=
  (hasGradientAt_dualSphereLoss_normHermite σ p v C w).gradient

/-- **Proposition (`prop:fixed-points`)**: for $\sigma^* = h_{p^*}$ ($p^* \ge 3$, $c_{p^*} \neq 0$),
$w$ is a spherical fixed point of `dualSphereLoss` iff $\|w\| = 1$ and $w$ is an eigenvector of
$T = \sum_{j=1}^k v_j^{\otimes p^*}$. -/
theorem prop_fixed_points [CompleteSpace E] {k p_star : ℕ} {σ : ℝ → ℝ} (hp : 3 ≤ p_star)
    (hc : corrCoeff σ (normHermite p_star) p_star ≠ 0) (v : Fin k → E) (C : ℝ) (w : E) :
    IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) w ↔
      ‖w‖ = 1 ∧ ∃ lam : ℝ, ∑ j : Fin k, ⟪v j, w⟫_ℝ ^ (p_star - 1) • v j = lam • w := by
  rw [isSphericalFixedPoint_iff, gradient_dualSphereLoss_normHermite]
  set a : ℝ := -(corrCoeff σ (normHermite p_star) p_star * (p_star : ℝ))
  have ha : a ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega)))
  refine and_congr_right fun hw ↦ ⟨fun hproj ↦ ?_, fun ⟨lam, hlam⟩ ↦ ?_⟩
  · rw [sphereProj_apply, sub_eq_zero] at hproj
    exact ⟨a⁻¹ * ⟪w, _⟫_ℝ, by rw [← smul_smul, ← hproj, inv_smul_smul₀ ha]⟩
  · rw [sphereProj_apply, hlam, smul_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, hw,
      one_pow, mul_one, sub_self]

/-- Complete algebraic classification of all unit eigenvectors of the orthonormal symmetric tensor
$T = \sum_{j=1}^k v_j^{\otimes p^*}$ ($p^* \ge 3$). -/
theorem orth_tensor_eigenvectors_complete {k p_star : ℕ} (hp : 3 ≤ p_star) {v : Fin k → E}
    (hv : Orthonormal ℝ v) {w : E} (hw : ‖w‖ = 1) {lam : ℝ} :
    (∑ j : Fin k, ⟪v j, w⟫_ℝ ^ (p_star - 1) • v j = lam • w) ↔
      (lam = 0 ∧ ∀ j : Fin k, ⟪v j, w⟫_ℝ = 0) ∨
      (∃ (I : Finset (Fin k)) (ξ : Fin k → ℝ), I.Nonempty ∧ (∀ j ∈ I, ξ j = 1 ∨ ξ j = -1) ∧
        (∀ j ∈ I, ∀ j' ∈ I, ξ j ^ (p_star - 2) = ξ j' ^ (p_star - 2)) ∧
        w = (Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, ξ j • v j ∧
        ∀ j ∈ I, lam = ξ j ^ (p_star - 2) * (Real.sqrt (I.card : ℝ))⁻¹ ^ (p_star - 2)) := by
  refine ⟨fun heig ↦ ?_, ?_⟩
  · by_cases hlam0 : lam = 0
    · refine Or.inl ⟨hlam0, fun i ↦ eq_zero_of_pow_eq_zero (n := p_star - 1) ?_⟩
      simpa [hlam0, inner_sum_smul_orthonormal hv Finset.univ _ i] using
        congrArg (fun x ↦ ⟪v i, x⟫_ℝ) heig
    · right; let u : Fin k → ℝ := fun j ↦ ⟪v j, w⟫_ℝ
      have hu_eq : ∀ i : Fin k, u i ^ (p_star - 1) = lam * u i := fun i ↦ by
        simpa [u, inner_sum_smul_orthonormal hv Finset.univ _ i, real_inner_smul_right] using
          congrArg (fun x ↦ ⟪v i, x⟫_ℝ) heig
      let I : Finset (Fin k) := Finset.univ.filter (fun j : Fin k ↦ u j ≠ 0)
      have hI : I.Nonempty := by
        by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hu0 : ∀ j, ⟪v j, w⟫_ℝ = 0 := fun j ↦ by
          by_contra hj; exact Finset.notMem_empty j (hempty ▸ Finset.mem_filter.mpr ⟨by simp, hj⟩)
        rw [Finset.sum_eq_zero fun j _ ↦ by rw [hu0 j, zero_pow (by omega), zero_smul]] at heig
        rw [(smul_eq_zero.mp heig.symm).resolve_left hlam0, norm_zero] at hw; norm_num at hw
      have hu_pow : ∀ j ∈ I, u j ^ (p_star - 2) = lam := fun j hj ↦ by
        have h1 := hu_eq j; rw [show p_star - 1 = (p_star - 2) + 1 by omega, pow_succ] at h1
        exact mul_right_cancel₀ (Finset.mem_filter.mp hj).2 (by linarith)
      have hu_sq_eq : ∀ j ∈ I, ∀ j' ∈ I, u j ^ 2 = u j' ^ 2 := fun j hj j' hj' ↦
        (pow_left_inj₀ (sq_nonneg _) (sq_nonneg _) (by omega : p_star - 2 ≠ 0)).mp (by
          rw [← pow_mul, mul_comm 2, pow_mul, hu_pow j hj,
            ← pow_mul, mul_comm 2, pow_mul, hu_pow j' hj'])
      have hw_span : w = ∑ j ∈ I, u j • v j := by
        rw [show w = lam⁻¹ • ∑ j : Fin k, u j ^ (p_star - 1) • v j by
          rw [heig, inv_smul_smul₀ hlam0], Finset.smul_sum]
        simp_rw [smul_smul, hu_eq, inv_mul_cancel_left₀ hlam0]
        rw [← Finset.sum_subset (Finset.subset_univ I)]; intro j _ hjI
        rw [Classical.not_not.mp (fun hne ↦ hjI (Finset.mem_filter.mpr ⟨by simp, hne⟩)), zero_smul]
      have ⟨j₀, hj₀⟩ := hI
      have hcard_pos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩)
      have hsqrt_pos : 0 < Real.sqrt (I.card : ℝ) := Real.sqrt_pos.mpr hcard_pos
      have hu_sq_card : ∀ j ∈ I, u j ^ 2 = (I.card : ℝ)⁻¹ := fun j hj ↦ by
        have hnorm1 : ∑ i ∈ I, u i ^ 2 = 1 := by
          rw [← norm_sq_sum_smul_orthonormal hv I u, ← hw_span, hw, one_pow]
        have hconst : (∑ i ∈ I, u i ^ 2) = (I.card : ℝ) * u j ^ 2 := by
          rw [Finset.sum_congr rfl fun i hi ↦ hu_sq_eq i hi j hj]; simp
        exact eq_inv_of_mul_eq_one_right (hconst ▸ hnorm1)
      let ξ : Fin k → ℝ := fun j ↦ Real.sqrt (I.card : ℝ) * u j
      have hξ_pm : ∀ j ∈ I, ξ j = 1 ∨ ξ j = -1 := fun j hj ↦ sq_eq_one_iff.mp (by
        dsimp only [ξ]; rw [mul_pow, Real.sq_sqrt hcard_pos.le, hu_sq_card j hj,
          mul_inv_cancel₀ hcard_pos.ne'])
      have hu_ξ : ∀ j ∈ I, u j = (Real.sqrt (I.card : ℝ))⁻¹ * ξ j := fun j _ ↦ by
        dsimp only [ξ]; rw [inv_mul_cancel_left₀ hsqrt_pos.ne']
      have hlam_ξ : ∀ j ∈ I,
          lam = ξ j ^ (p_star - 2) * (Real.sqrt (I.card : ℝ))⁻¹ ^ (p_star - 2) :=
        fun j hj ↦ by rw [← hu_pow j hj, hu_ξ j hj, mul_pow, mul_comm]
      refine ⟨I, ξ, hI, hξ_pm, fun j hj j' hj' ↦ mul_right_cancel₀
        (pow_ne_zero _ (inv_ne_zero hsqrt_pos.ne')) ((hlam_ξ j hj).symm.trans (hlam_ξ j' hj')),
        ?_, hlam_ξ⟩
      rw [hw_span, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [smul_smul, ← hu_ξ j hj]
  · rintro (⟨rfl, horth⟩ | ⟨I, ξ, hI, _, _, rfl, hlam_eq⟩)
    · rw [zero_smul]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [horth j, zero_pow (by omega), zero_smul]
    · have ⟨j₀, hj₀⟩ := hI
      set r : ℝ := (Real.sqrt (I.card : ℝ))⁻¹; rw [hlam_eq j₀ hj₀]
      have hinner : ∀ j : Fin k,
          ⟪v j, r • ∑ i ∈ I, ξ i • v i⟫_ℝ = if j ∈ I then r * ξ j else 0 := fun j ↦ by
        rw [real_inner_smul_right, inner_sum_smul_orthonormal hv I ξ j]; split_ifs <;> ring
      simp_rw [hinner]; rw [← Finset.sum_subset (Finset.subset_univ I)]
      · rw [smul_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), smul_smul, mul_pow]; congr 1
        have hcard_pos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j₀, hj₀⟩)
        have hξ_eq : ξ j ^ (p_star - 2) = ξ j₀ ^ (p_star - 2) :=
          mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero (Real.sqrt_pos.mpr hcard_pos).ne'))
            ((hlam_eq j hj).symm.trans (hlam_eq j₀ hj₀))
        rw [show p_star - 1 = (p_star - 2) + 1 by omega, pow_succ, pow_succ, hξ_eq]; ring
      · intro j _ hjI
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjI), zero_pow (by omega), zero_smul]

/-- Classification of positive-eigenvalue ($\lambda > 0$) unit eigenvectors of
$T = \sum_{j=1}^k v_j^{\otimes p^*}$. -/
theorem orth_tensor_pos_eigenvectors_iff {k p_star : ℕ} (hp : 3 ≤ p_star) {v : Fin k → E}
    (hv : Orthonormal ℝ v) {w : E} (hw : ‖w‖ = 1) {lam : ℝ} (hlam : 0 < lam) :
    (∑ j : Fin k, ⟪v j, w⟫_ℝ ^ (p_star - 1) • v j = lam • w) ↔
      ∃ (I : Finset (Fin k)) (ξ : Fin k → ℝ), I.Nonempty ∧
        (∀ j ∈ I, ξ j = 1 ∨ (Even p_star ∧ ξ j = -1)) ∧
        w = (Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, ξ j • v j ∧
        lam = (Real.sqrt (I.card : ℝ))⁻¹ ^ (p_star - 2) := by
  rw [orth_tensor_eigenvectors_complete hp hv hw]; refine ⟨?_, ?_⟩
  · rintro (⟨rfl, _⟩ | ⟨I, ξ, hI, hξ_pm, _, hw_eq, hlam_eq⟩)
    · exact absurd hlam (lt_irrefl 0)
    · have ⟨j₀, hj₀⟩ := hI
      have hr_pos : 0 < (Real.sqrt (I.card : ℝ))⁻¹ ^ (p_star - 2) :=
        pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hI)))) _
      have hξ_pow_one : ∀ j ∈ I, ξ j ^ (p_star - 2) = 1 := fun j hj ↦ by
        have hpos : 0 < ξ j ^ (p_star - 2) := by have h1 := hlam_eq j hj; nlinarith
        rcases hξ_pm j hj with h1 | hm1
        · rw [h1, one_pow]
        · rw [hm1] at hpos ⊢; rcases Nat.even_or_odd (p_star - 2) with hev | hodd
          · exact hev.neg_one_pow
          · rw [hodd.neg_one_pow] at hpos; linarith
      refine ⟨I, ξ, hI, fun j hj ↦ (hξ_pm j hj).imp id fun hm1 ↦ ⟨?_, hm1⟩,
        hw_eq, by rw [hlam_eq j₀ hj₀, hξ_pow_one j₀ hj₀, one_mul]⟩
      rcases Nat.even_or_odd p_star with hev | ⟨m, rfl⟩
      · exact hev
      · have h1 := hξ_pow_one j hj
        rw [hm1, Odd.neg_one_pow ⟨m - 1, by omega⟩] at h1; norm_num at h1
  · rintro ⟨I, ξ, hI, hξ, hw_eq, hlam_eq⟩
    have hξ_pow : ∀ j ∈ I, ξ j ^ (p_star - 2) = 1 := fun j hj ↦ by
      rcases hξ j hj with h1 | ⟨⟨m, rfl⟩, hm1⟩ <;>
        [rw [h1, one_pow]; rw [hm1, Even.neg_one_pow ⟨m - 1, by omega⟩]]
    exact Or.inr ⟨I, ξ, hI, fun j hj ↦ (hξ j hj).imp id And.right,
      fun j hj j' hj' ↦ by rw [hξ_pow j hj, hξ_pow j' hj'], hw_eq,
      fun j hj ↦ by rw [hξ_pow j hj, one_mul, hlam_eq]⟩

/-- Unit norm of a normalized signed subset average of an orthonormal family `v`. -/
theorem norm_signed_subset_eq_one {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    {I : Finset (Fin k)} (hI : I.Nonempty) {ξ : Fin k → ℝ} (hξ : ∀ j ∈ I, ξ j = 1 ∨ ξ j = -1) :
    ‖(Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, ξ j • v j‖ = 1 := by
  have hpos : 0 < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI)
  have hsq : ‖(Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, ξ j • v j‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)),
      mul_pow, inv_pow, Real.sq_sqrt hpos.le, norm_sq_sum_smul_orthonormal hv I ξ,
      Finset.sum_congr rfl (fun j hj ↦ sq_eq_one_iff.mpr (hξ j hj))]
    simp [inv_mul_cancel₀ hpos.ne']
  nlinarith [norm_nonneg ((Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, ξ j • v j)]

/-- Complete classification of spherical fixed points of `dualSphereLoss` for $\sigma^* = h_{p^*}$
($p^* \ge 3$, $c_{p^*} \neq 0$) and orthonormal index vectors (`prop:fixed-points`). -/
theorem prop_fixed_points_orthonormal_iff [CompleteSpace E] {k p_star : ℕ} {σ : ℝ → ℝ}
    (hp : 3 ≤ p_star) (hc : corrCoeff σ (normHermite p_star) p_star ≠ 0) {v : Fin k → E}
    (hv : Orthonormal ℝ v) (C : ℝ) (w : E) :
    IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) w ↔
      (‖w‖ = 1 ∧ ∀ j : Fin k, ⟪v j, w⟫_ℝ = 0) ∨
      (∃ (I : Finset (Fin k)) (ξ : Fin k → ℝ), I.Nonempty ∧ (∀ j ∈ I, ξ j = 1 ∨ ξ j = -1) ∧
        (∀ j ∈ I, ∀ j' ∈ I, ξ j ^ (p_star - 2) = ξ j' ^ (p_star - 2)) ∧
        w = (Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, ξ j • v j) := by
  rw [prop_fixed_points hp hc v C w]
  refine ⟨fun ⟨hw, _, hlam⟩ ↦ ((orth_tensor_eigenvectors_complete hp hv hw).mp hlam).imp
    (fun h ↦ ⟨hw, h.2⟩) (fun ⟨I, ξ, hI, h1, h2, hw_eq, _⟩ ↦ ⟨I, ξ, hI, h1, h2, hw_eq⟩), ?_⟩
  rintro (⟨hw, horth⟩ | ⟨I, ξ, hI, hξ_pm, hξ_eq, rfl⟩)
  · exact ⟨hw, 0, (orth_tensor_eigenvectors_complete hp hv hw).mpr (Or.inl ⟨rfl, horth⟩)⟩
  · have hw := norm_signed_subset_eq_one hv hI hξ_pm; have ⟨j₀, hj₀⟩ := hI
    exact ⟨hw, _, (orth_tensor_eigenvectors_complete hp hv hw).mpr
      (Or.inr ⟨I, ξ, hI, hξ_pm, hξ_eq, rfl, fun j hj ↦ by rw [hξ_eq j hj j₀ hj₀]⟩)⟩

private lemma signed_subset_vec_inj {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    {I₁ I₂ : Finset (Fin k)} (hI₁ : I₁.Nonempty) (hI₂ : I₂.Nonempty) {ξ₁ ξ₂ : Fin k → ℝ}
    (hξ₁ : ∀ j ∈ I₁, ξ₁ j = 1 ∨ ξ₁ j = -1) (hξ₂ : ∀ j ∈ I₂, ξ₂ j = 1 ∨ ξ₂ j = -1)
    (heq : (Real.sqrt (I₁.card : ℝ))⁻¹ • ∑ j ∈ I₁, ξ₁ j • v j =
      (Real.sqrt (I₂.card : ℝ))⁻¹ • ∑ j ∈ I₂, ξ₂ j • v j) :
    I₁ = I₂ ∧ ∀ j ∈ I₁, ξ₁ j = ξ₂ j := by
  have hpos₁ : 0 < (Real.sqrt (I₁.card : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hI₁)))
  have hpos₂ : 0 < (Real.sqrt (I₂.card : ℝ))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hI₂)))
  have eval_in : ∀ (I : Finset (Fin k)) (ξ : Fin k → ℝ) (j : Fin k),
      ⟪v j, (Real.sqrt (I.card : ℝ))⁻¹ • ∑ i ∈ I, ξ i • v i⟫_ℝ =
        if j ∈ I then (Real.sqrt (I.card : ℝ))⁻¹ * ξ j else 0 := fun I ξ j ↦ by
    rw [real_inner_smul_right, inner_sum_smul_orthonormal hv I ξ j]; split_ifs <;> ring
  have hI : I₁ = I₂ := by
    ext j; have hj := congrArg (fun x ↦ ⟪v j, x⟫_ℝ) heq
    rw [eval_in I₁ ξ₁ j, eval_in I₂ ξ₂ j] at hj
    by_cases hm₁ : j ∈ I₁ <;> by_cases hm₂ : j ∈ I₂
    · exact iff_of_true hm₁ hm₂
    · simp only [hm₁, hm₂, ↓reduceIte] at hj
      rcases hξ₁ j hm₁ with h1 | h1 <;> [linarith [h1 ▸ hj]; linarith [h1 ▸ hj]]
    · simp only [hm₁, hm₂, ↓reduceIte] at hj
      rcases hξ₂ j hm₂ with h2 | h2 <;> [linarith [h2 ▸ hj]; linarith [h2 ▸ hj]]
    · exact iff_of_false hm₁ hm₂
  subst hI; refine ⟨rfl, fun j hj ↦ mul_left_cancel₀ hpos₁.ne' ?_⟩
  simpa only [eval_in, hj, ↓reduceIte] using congrArg (fun x ↦ ⟪v j, x⟫_ℝ) heq

/-- For odd $p^* \ge 3$ and orthonormal $v$, $T = \sum_{j=1}^k v_j^{\otimes p^*}$ has $2^k - 1$
unit eigenvectors with positive eigenvalue $\lambda > 0$. -/
theorem ncard_pos_orth_tensor_eigenvectors_odd {k p_star : ℕ} (hp : 3 ≤ p_star) (hodd : Odd p_star)
    {v : Fin k → E} (hv : Orthonormal ℝ v) :
    {w : E | ‖w‖ = 1 ∧ ∃ lam : ℝ, 0 < lam ∧
      ∑ j : Fin k, ⟪v j, w⟫_ℝ ^ (p_star - 1) • v j = lam • w}.ncard = 2 ^ k - 1 := by
  classical
  let S_ne : Finset (Finset (Fin k)) := Finset.univ.erase ∅
  let Φ : Finset (Fin k) → E := fun I ↦ (Real.sqrt (I.card : ℝ))⁻¹ • ∑ j ∈ I, v j
  refine (ncard_eq_card_of_bij_finset S_ne Φ ?_ ?_ ?_).trans (by simp [S_ne])
  · intro I hI_mem; have hI := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI_mem).1
    have hw : ‖Φ I‖ = 1 := by
      simpa [Φ] using norm_signed_subset_eq_one hv hI (ξ := fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl)
    have hlam_pos : 0 < (Real.sqrt (I.card : ℝ))⁻¹ ^ (p_star - 2) :=
      pow_pos (inv_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Finset.card_pos.mpr hI)))) _
    exact ⟨hw, _, hlam_pos, (orth_tensor_pos_eigenvectors_iff hp hv hw hlam_pos).mpr
      ⟨I, fun _ ↦ 1, hI, fun _ _ ↦ Or.inl rfl, by simp [Φ], rfl⟩⟩
  · rintro w ⟨hw, lam, hpos, heig⟩
    obtain ⟨I, ξ, hI, hξ, rfl, _⟩ := (orth_tensor_pos_eigenvectors_iff hp hv hw hpos).mp heig
    refine ⟨I, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hI, Finset.mem_univ _⟩,
      congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)⟩
    rcases hξ j hj with h1 | ⟨hev, _⟩ <;>
      [rw [h1, one_smul]; exact absurd hev (Nat.not_even_iff_odd.mpr hodd)]
  · intro I₁ hI₁ I₂ hI₂ hΦ
    exact (signed_subset_vec_inj hv (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI₁).1)
      (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI₂).1) (ξ₁ := fun _ ↦ 1)
      (ξ₂ := fun _ ↦ 1) (fun _ _ ↦ Or.inl rfl) (fun _ _ ↦ Or.inl rfl) (by simpa [Φ] using hΦ)).1

/-- For odd $p^* \ge 3$, $c_{p^*} \neq 0$, and orthonormal $v$, there are $2 (2^k - 1)$ unit
spherical fixed points of `dualSphereLoss` in $\mathrm{span}(v_1, \dots, v_k)$ (each projective
eigenvector yields two antipodal unit vectors $\pm w$ on the unit sphere). -/
theorem ncard_sphericalFixedPoints_span_odd [CompleteSpace E] {k p_star : ℕ} {σ : ℝ → ℝ}
    (hp : 3 ≤ p_star) (hodd : Odd p_star) (hc : corrCoeff σ (normHermite p_star) p_star ≠ 0)
    {v : Fin k → E} (hv : Orthonormal ℝ v) (C : ℝ) :
    {w : E | w ∈ Submodule.span ℝ (Set.range v) ∧
      IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) w}.ncard =
        2 * (2 ^ k - 1) := by
  classical
  let S_ne : Finset (Finset (Fin k)) := Finset.univ.erase ∅
  let P : Finset (Bool × Finset (Fin k)) := Finset.univ ×ˢ S_ne
  let Ψ : Bool × Finset (Fin k) → E := fun q ↦
    (Real.sqrt (q.2.card : ℝ))⁻¹ • ∑ j ∈ q.2, (if q.1 then (1 : ℝ) else -1) • v j
  have hodd_sub : Odd (p_star - 2) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m - 1, by omega⟩
  refine (ncard_eq_card_of_bij_finset P Ψ ?_ ?_ ?_).trans (by simp [P, S_ne])
  · rintro ⟨b, I⟩ hq
    exact ⟨smul_sum_smul_mem_span _ _ _, (prop_fixed_points_orthonormal_iff hp hc hv C _).mpr
      (Or.inr ⟨I, fun _ ↦ if b then 1 else -1,
        Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp (Finset.mem_product.mp hq).2).1,
        fun _ _ ↦ by cases b <;> simp, fun _ _ _ _ ↦ rfl, rfl⟩)⟩
  · rintro w ⟨hw_span, hfp⟩
    rcases (prop_fixed_points_orthonormal_iff hp hc hv C w).mp hfp with
      ⟨hw1, horth⟩ | ⟨I, ξ, hI, hξ_pm, hξ_eq, rfl⟩
    · rw [eq_zero_of_mem_span_of_inner_eq_zero hw_span horth, norm_zero] at hw1; norm_num at hw1
    · have ⟨j₀, hj₀⟩ := hI
      have hI_S := Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp hI, Finset.mem_univ _⟩
      have hconst : ∀ j ∈ I, ξ j = ξ j₀ := fun j hj ↦ by
        have heq := hξ_eq j hj j₀ hj₀
        rcases hξ_pm j hj with h1 | hm1 <;> rcases hξ_pm j₀ hj₀ with h2 | hm2
        · rw [h1, h2]
        · rw [h1, hm2, one_pow, hodd_sub.neg_one_pow] at heq; norm_num at heq
        · rw [hm1, h2, hodd_sub.neg_one_pow, one_pow] at heq; norm_num at heq
        · rw [hm1, hm2]
      rcases hξ_pm j₀ hj₀ with h1 | hm1
      · exact ⟨⟨true, I⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, hI_S⟩,
          congrArg _ (Finset.sum_congr rfl fun j hj ↦ by simp [hconst j hj, h1])⟩
      · exact ⟨⟨false, I⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, hI_S⟩,
          congrArg _ (Finset.sum_congr rfl fun j hj ↦ by simp [hconst j hj, hm1])⟩
  · rintro ⟨b₁, I₁⟩ h₁ ⟨b₂, I₂⟩ h₂ hΨ
    have hne₁ := Finset.nonempty_iff_ne_empty.mpr
      (Finset.mem_erase.mp (Finset.mem_product.mp h₁).2).1
    have hne₂ := Finset.nonempty_iff_ne_empty.mpr
      (Finset.mem_erase.mp (Finset.mem_product.mp h₂).2).1
    obtain ⟨rfl, hξ⟩ := signed_subset_vec_inj hv hne₁ hne₂
      (fun _ _ ↦ by cases b₁ <;> simp) (fun _ _ ↦ by cases b₂ <;> simp) hΨ
    obtain ⟨j₀, hj₀⟩ := hne₁; have hb := hξ j₀ hj₀
    cases b₁ <;> cases b₂ <;> first | rfl | norm_num at hb

/-- For even $p^* \ge 4$, $c_{p^*} \neq 0$, and orthonormal $v$, there are $3^k - 1$ unit
spherical fixed points of `dualSphereLoss` in $\mathrm{span}(v_1, \dots, v_k)$. -/
theorem ncard_sphericalFixedPoints_span_even [CompleteSpace E] {k p_star : ℕ} {σ : ℝ → ℝ}
    (hp : 3 ≤ p_star) (heven : Even p_star) (hc : corrCoeff σ (normHermite p_star) p_star ≠ 0)
    {v : Fin k → E} (hv : Orthonormal ℝ v) (C : ℝ) :
    {w : E | w ∈ Submodule.span ℝ (Set.range v) ∧
      IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) w}.ncard = 3 ^ k - 1 := by
  classical
  let T_ne : Finset (Fin k → Fin 3) := Finset.univ.erase (fun _ ↦ 0)
  let supp : (Fin k → Fin 3) → Finset (Fin k) := fun f ↦ Finset.univ.filter (fun j ↦ f j ≠ 0)
  let sgn : Fin 3 → ℝ := fun a ↦ if a.val = 1 then 1 else if a.val = 2 then -1 else 0
  let Θ : (Fin k → Fin 3) → E := fun f ↦
    (Real.sqrt ((supp f).card : ℝ))⁻¹ • ∑ j ∈ supp f, sgn (f j) • v j
  have heven_sub : Even (p_star - 2) := by obtain ⟨m, rfl⟩ := heven; exact ⟨m - 1, by omega⟩
  have hsgn_mem : ∀ (f : Fin k → Fin 3), ∀ j ∈ supp f, sgn (f j) = 1 ∨ sgn (f j) = -1 :=
    fun f j hj ↦ by
      have hj_ne : (f j).val ≠ 0 := fun h ↦ (Finset.mem_filter.mp hj).2 (Fin.ext h)
      have hlt := (f j).isLt; dsimp only [sgn]
      split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
  refine (ncard_eq_card_of_bij_finset T_ne Θ ?_ ?_ ?_).trans (by simp [T_ne])
  · intro f hf; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hf).1
    refine ⟨smul_sum_smul_mem_span _ _ _, (prop_fixed_points_orthonormal_iff hp hc hv C _).mpr
      (Or.inr ⟨supp f, fun j ↦ sgn (f j), ⟨j₀, Finset.mem_filter.mpr ⟨by simp, hj₀⟩⟩,
        hsgn_mem f, fun j hj j' hj' ↦ ?_, rfl⟩)⟩
    rcases hsgn_mem f j hj with h1 | h1 <;> rcases hsgn_mem f j' hj' with h2 | h2 <;>
      simp [h1, h2, heven_sub.neg_one_pow]
  · rintro w ⟨hw_span, hfp⟩
    rcases (prop_fixed_points_orthonormal_iff hp hc hv C w).mp hfp with
      ⟨hw1, horth⟩ | ⟨I, ξ, hI, hξ_pm, _, rfl⟩
    · rw [eq_zero_of_mem_span_of_inner_eq_zero hw_span horth, norm_zero] at hw1; norm_num at hw1
    · let f : Fin k → Fin 3 := fun j ↦ if j ∈ I then (if ξ j = 1 then 1 else 2) else 0
      have ⟨j₀, hj₀⟩ := hI
      have hf_ne : f ≠ fun _ ↦ 0 := fun h0 ↦ by
        have hj := congrArg Fin.val (congrFun h0 j₀)
        simp only [f, hj₀, ↓reduceIte] at hj; split_ifs at hj <;> norm_num at hj
      have hsupp_eq : supp f = I := by
        ext j; simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases hj : j ∈ I <;>
          [(simp only [hj, ↓reduceIte, iff_true]; split_ifs <;> decide); simp [hj]]
      refine ⟨f, Finset.mem_erase.mpr ⟨hf_ne, Finset.mem_univ _⟩, ?_⟩
      dsimp only [Θ]; rw [hsupp_eq]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases hξ_pm j hj with h1 | hm1 <;>
        [simp [f, hj, h1, sgn]; simp [f, hj, hm1, show (-1 : ℝ) ≠ 1 by norm_num, sgn]]
  · intro f₁ hf₁ f₂ hf₂ hΘ
    obtain ⟨j₁, hj₁⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hf₁).1
    obtain ⟨j₂, hj₂⟩ := Function.ne_iff.mp (Finset.mem_erase.mp hf₂).1
    have hvec := signed_subset_vec_inj hv (I₁ := supp f₁) (I₂ := supp f₂)
      ⟨j₁, Finset.mem_filter.mpr ⟨by simp, hj₁⟩⟩
      ⟨j₂, Finset.mem_filter.mpr ⟨by simp, hj₂⟩⟩ (hsgn_mem f₁) (hsgn_mem f₂) hΘ
    ext j; by_cases hj : j ∈ supp f₁
    · have hs := hvec.2 j hj
      have hj₂_mem : j ∈ supp f₂ := hvec.1 ▸ hj
      have hnz₁ : (f₁ j).val ≠ 0 := fun h ↦ (Finset.mem_filter.mp hj).2 (Fin.ext h)
      have hnz₂ : (f₂ j).val ≠ 0 := fun h ↦ (Finset.mem_filter.mp hj₂_mem).2 (Fin.ext h)
      have hlt₁ := (f₁ j).isLt; have hlt₂ := (f₂ j).isLt
      dsimp only [sgn] at hs; split_ifs at hs <;> first | omega | linarith
    · have hj₂ : j ∉ supp f₂ := fun h ↦ hj (hvec.1.symm ▸ h)
      rw [Classical.not_not.mp (fun h ↦ hj (Finset.mem_filter.mpr ⟨by simp, h⟩)),
        Classical.not_not.mp (fun h ↦ hj₂ (Finset.mem_filter.mpr ⟨by simp, h⟩))]

end FixedPointsAndTensors

end Papers.arxiv_2411_08798
