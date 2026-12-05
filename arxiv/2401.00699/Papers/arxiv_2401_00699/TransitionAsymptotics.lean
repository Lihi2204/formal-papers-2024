module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Euijun Song, "Quantum walk on simplicial
   complexes for simplicial community detection", arXiv:2401.00699 (v1),
   https://arxiv.org/abs/2401.00699v1, DOI: https://doi.org/10.1007/s11128-024-04415-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00699.Community
public import Papers.arxiv_2401_00699.FourierQuantumWalk
public import PaperLib.Analysis.Matrix.SchurTriangular
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Tactic

/-!
# Transition Probability Asymptotics and Community Detection Criterion

This module formalizes Sections 4.2-4.3 and Appendices A-B of Euijun Song (arXiv:2401.00699v1):
Cesaro averages of unitary eigenphases, normalized transition probabilities `p`, finite- and
long-time averages `\tilde{q}_T` and `q`, spectral limits with and without non-degeneracy, the
Cauchy-Schwarz lower bound via uniform simplex superpositions, the `O(1 / T)` finite-time error
bound, and vanishing of transition probabilities between disconnected lower communities.

## Main declarations

* `cesaroExpAvg_eq_one_of_eq`, `cesaroExpAvg_bound_of_ne`, `tendsto_cesaroExpAvg`: Appendix A.
* `exists_unitary_eigenphase_decomp`: unitary spectral decomposition in `[0, 2π)`.
* `transitionProbOf`, `finiteTimeAvgTransitionProbOf`, `longTimeAvgTransitionProbOf` (and
  canonical variants): normalized transition probabilities and averages.
* `tendsto_finiteTimeAvgTransitionProbOf`, `tendsto_finiteTimeAvg_nondegenerate`: limits of `q`.
* `uniformSimplexState`, `longTimeAvg_ge_uniformSimplexState`: Cauchy-Schwarz lower bound.
* `finiteTimeAvg_sub_longTimeAvg_isBigO`: Appendix B `O(1 / T)` finite-time error bound.
* `inQuantumWalkCommunityOf`, `transitionProbOf_eq_zero_of_not_lowerConnected`,
  `not_inQuantumWalkCommunity_of_not_lowerConnected`: community criterion and vanishing.

## Source correspondence

* `Manuscript_QW.tex` (arXiv:2401.00699v1), Sections 4.2-4.3 (`secqw`, lines 208-272) and
  Appendices A-B (`appendix1`, `appendix2`, lines 333-369).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_00699

open AbstractSimplicialComplex Finset
open scoped InnerProductSpace Matrix

section CesaroAppendixA

/-- When `θ₁ = θ₂` and `T ≥ 1`, the Cesaro average of `exp (I * (θ₁ - θ₂) * t)` over `1 ≤ t ≤ T`
equals `1`. -/
theorem cesaroExpAvg_eq_one_of_eq {θ₁ θ₂ : ℝ} (hθ : θ₁ = θ₂) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * (θ₁ - θ₂) * t) = 1 := by
  subst hθ; simp only [sub_self, mul_zero, zero_mul, Complex.exp_zero, Finset.sum_const,
    Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))

/-- Distinct eigenphases `θ₁ ≠ θ₂` in `[0, 2π)` satisfy `exp (I * (θ₁ - θ₂)) ≠ 1`. -/
theorem exp_I_sub_ne_one {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (h₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi)) (hne : θ₁ ≠ θ₂) :
    Complex.exp (Complex.I * (θ₁ - θ₂)) ≠ 1 := by
  intro hexp; obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hreal : θ₁ - θ₂ = (k : ℝ) * (2 * Real.pi) := Complex.ofReal_injective <| by
    apply mul_left_cancel₀ Complex.I_ne_zero
    calc Complex.I * ((θ₁ - θ₂ : ℝ) : ℂ) = Complex.I * (θ₁ - θ₂) := by push_cast; rfl
      _ = k * (2 * Real.pi * Complex.I) := hk
      _ = Complex.I * ((k : ℝ) * (2 * Real.pi) : ℝ) := by push_cast; ring
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by
      exact_mod_cast (by nlinarith [h₁.1, h₂.2, Real.pi_pos] : (-1 : ℝ) < k)
    have : k < (1 : ℤ) := by
      exact_mod_cast (by nlinarith [h₁.2, h₂.1, Real.pi_pos] : (k : ℝ) < 1)
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hreal; exact hne (sub_eq_zero.mp hreal)

/-- Quantitative `O(1 / T)` bound for the Cesaro average of `exp (I * (θ₁ - θ₂) * t)` when
`θ₁ ≠ θ₂` in `[0, 2π)`. -/
theorem cesaroExpAvg_bound_of_ne {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (h₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi)) (hne : θ₁ ≠ θ₂) {T : ℕ} (hT : 1 ≤ T) :
    ‖(T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * (θ₁ - θ₂) * t)‖ ≤
      (2 / ‖1 - Complex.exp (Complex.I * (θ₁ - θ₂))‖) / (T : ℝ) := by
  set z : ℂ := Complex.exp (Complex.I * (θ₁ - θ₂))
  have hz_norm : ‖z‖ = 1 := by
    rw [show z = Complex.exp (((θ₁ - θ₂ : ℝ) : ℂ) * Complex.I) from by
      dsimp [z]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hshift : ∑ t ∈ Finset.Icc 1 T, z ^ t = z * ∑ k ∈ Finset.range T, z ^ k := by
    rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hk⟩)
      (fun _ _ _ _ h ↦ by omega) (fun t ht ↦ ⟨t - 1, Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp ht; omega), by have := Finset.mem_Icc.mp ht; omega⟩)
      (fun k _ ↦ by rw [pow_succ'])).symm
  rw [Finset.sum_congr rfl (fun (t : ℕ) _ ↦ show Complex.exp (Complex.I * (θ₁ - θ₂) * t) = z ^ t
      from by rw [← Complex.exp_nat_mul]; congr 1; ring),
    hshift, geom_sum_eq (exp_I_sub_ne_one h₁ h₂ hne), norm_mul, norm_inv, Complex.norm_natCast,
    show z * ((z ^ T - 1) / (z - 1)) = z * (1 - z ^ T) / (1 - z) from by
      rw [mul_div_assoc, ← neg_div_neg_eq, neg_sub, neg_sub],
    norm_div, norm_mul, hz_norm, one_mul]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq <| by
    rw [norm_one, norm_pow, hz_norm, one_pow]) (norm_nonneg _))
    (inv_nonneg.mpr (Nat.cast_pos.mpr hT).le)).trans_eq (by ring)

/-- For `θ₁, θ₂ ∈ [0, 2π)`, the Cesaro average of `exp (I * (θ₁ - θ₂) * t)` converges to `1` if
`θ₁ = θ₂` and to `0` otherwise. -/
theorem tendsto_cesaroExpAvg {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (h₂ : θ₂ ∈ Set.Ico 0 (2 * Real.pi)) :
    Filter.Tendsto
      (fun T : ℕ ↦ (T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * (θ₁ - θ₂) * t))
      Filter.atTop (nhds (if θ₁ = θ₂ then 1 else 0)) := by
  by_cases hθ : θ₁ = θ₂
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hθ).elim)]
    exact tendsto_const_nhds.congr' <|
      Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ (cesaroExpAvg_eq_one_of_eq hθ hT).symm⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hθ h).elim), tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ cesaroExpAvg_bound_of_ne h₁ h₂ hθ hT⟩)
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

end CesaroAppendixA

section UnitaryEigenphase

private lemma diagonal_toEuclideanCLM_basisFun {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (k : α) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal d) (EuclideanSpace.basisFun α ℂ k) =
      d k • EuclideanSpace.basisFun α ℂ k := by
  ext j
  rw [Matrix.toEuclideanCLM_apply_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  simp only [EuclideanSpace.basisFun_apply, Matrix.diagonal_apply, PiLp.single_apply]
  rw [Finset.sum_eq_single k (fun _ _ hm ↦ by simp [hm])
    (fun hm ↦ (hm (Finset.mem_univ k)).elim)]
  by_cases hkj : j = k <;> simp [hkj]

/-- Expansion of matrix elements `⟪φ, (U ^ t) ψ⟫_ℂ` in an orthonormal eigenbasis `(Φ, θ)` of
`U` with eigenvalues `exp (I * θ k)`. -/
theorem inner_pow_eq_sum_eigenphase {α : Type*} [Fintype α]
    (U : EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α)
    (Φ : OrthonormalBasis α ℂ (EuclideanSpace ℂ α)) (θ : α → ℝ)
    (heig : ∀ k, U (Φ k) = Complex.exp (Complex.I * θ k) • Φ k)
    (t : ℕ) (φ ψ : EuclideanSpace ℂ α) :
    ⟪φ, (U ^ t) ψ⟫_ℂ = ∑ k, Complex.exp (Complex.I * θ k * t) * ⟪φ, Φ k⟫_ℂ * ⟪Φ k, ψ⟫_ℂ := by
  have hpow_eig (m : ℕ) (k : α) : (U ^ m) (Φ k) = Complex.exp (Complex.I * θ k * m) • Φ k := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, heig k, smul_smul, ← Complex.exp_add]
      congr 2; push_cast; ring
  have hUψ : (U ^ t) ψ = ∑ k, (Complex.exp (Complex.I * θ k * t) * ⟪Φ k, ψ⟫_ℂ) • Φ k := by
    conv_lhs => rw [(Φ.sum_repr' ψ).symm]
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hpow_eig t k, smul_smul, mul_comm]
  rw [hUψ, inner_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]; ring

/-- Spectral decomposition of a finite unitary matrix `U` with eigenphases `θ k ∈ [0, 2π)` and
corresponding orthonormal eigenbasis `Φ`. -/
theorem exists_unitary_eigenphase_decomp {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    ∃ (V : Matrix α α ℂ) (_ : V ∈ Matrix.unitaryGroup α ℂ)
      (Φ : OrthonormalBasis α ℂ (EuclideanSpace ℂ α)) (θ : α → ℝ),
      (∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi)) ∧
      U = V * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * θ k)) * star V ∧
      (∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) U (Φ k) = Complex.exp (Complex.I * θ k) • Φ k) ∧
      (∀ (t : ℕ) (φ ψ : EuclideanSpace ℂ α),
        ⟪φ, (Matrix.toEuclideanCLM (𝕜 := ℂ) U ^ t) ψ⟫_ℂ =
          ∑ k, Complex.exp (Complex.I * θ k * t) * ⟪φ, Φ k⟫_ℂ * ⟪Φ k, ψ⟫_ℂ) := by
  obtain ⟨V, hV, d, hd⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star U).mp (by
      rw [isStarNormal_iff, commute_iff_eq, Matrix.mem_unitaryGroup_iff'.mp hU,
        Matrix.mem_unitaryGroup_iff.mp hU])
  have hdiag_mem : Matrix.diagonal d ∈ Matrix.unitaryGroup α ℂ := by
    rw [show Matrix.diagonal d = star V * U * V from by
      rw [hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hV,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hV, Matrix.mul_one]]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hV) hU) hV
  have hd_norm (k : α) : ‖d k‖ = 1 := by
    have hkk := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp hdiag_mem) k) k
    simp only [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
      Pi.star_apply] at hkk
    nlinarith [norm_nonneg (d k), Complex.ofReal_injective (by
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, mul_comm, hkk,
        Complex.ofReal_one] : ((‖d k‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ))]
  let θ : α → ℝ := fun k ↦
    if 0 ≤ Complex.arg (d k) then Complex.arg (d k) else Complex.arg (d k) + 2 * Real.pi
  have hθ_mem (k : α) : θ k ∈ Set.Ico 0 (2 * Real.pi) := by
    dsimp [θ]; split_ifs with harg
    · exact ⟨harg, (Complex.arg_le_pi (d k)).trans_lt (by linarith [Real.pi_pos])⟩
    · have := Complex.neg_pi_lt_arg (d k); exact ⟨by linarith [Real.pi_pos], by linarith⟩
  have hexp (k : α) : Complex.exp (Complex.I * θ k) = d k := by
    have hpolar : Complex.exp ((Complex.arg (d k) : ℂ) * Complex.I) = d k := by
      simpa [hd_norm k] using Complex.norm_mul_exp_arg_mul_I (d k)
    dsimp [θ]; split_ifs
    · rw [mul_comm, hpolar]
    · push_cast; rw [mul_add, Complex.exp_add, show Complex.I * (2 * Real.pi) =
        2 * Real.pi * Complex.I by ring, Complex.exp_two_pi_mul_I, mul_one, mul_comm, hpolar]
  have hU_eq : U = V * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * θ k)) * star V := by
    rw [hd, show Matrix.diagonal d = Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * θ k)) from
      by congr 1; ext k; exact (hexp k).symm]
  let Φ := (EuclideanSpace.basisFun α ℂ).map (Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩)
  have heig (k : α) :
      Matrix.toEuclideanCLM (𝕜 := ℂ) U (Φ k) = Complex.exp (Complex.I * θ k) • Φ k := by
    have hΦk : Φ k = Matrix.toEuclideanCLM (𝕜 := ℂ) V (EuclideanSpace.basisFun α ℂ k) := by
      change Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨V, hV⟩ _ = _
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toEuclideanCLM_apply]; rfl
    rw [hU_eq, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, show
      Matrix.toEuclideanCLM (𝕜 := ℂ) (star V) (Φ k) = EuclideanSpace.basisFun α ℂ k from by
        rw [hΦk, ← mul_apply_eq_comp, ← map_mul, Matrix.mem_unitaryGroup_iff'.mp hV, map_one,
          one_apply_eq_self], diagonal_toEuclideanCLM_basisFun, map_smul, hΦk]
  exact ⟨V, hV, Φ, θ, hθ_mem, hU_eq, heig,
    fun t φ ψ ↦ inner_pow_eq_sum_eigenphase (Matrix.toEuclideanCLM (𝕜 := ℂ) U) Φ θ heig t φ ψ⟩

end UnitaryEigenphase

section TransitionProbabilities

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ)
variable [Finite (TauCeti.SetLike.Face K)] [Fintype (TransState K n)]
variable [DecidableEq (TransState K n)]

/-- Normalized transition probability `p(σ_x → σ_y; t)` from simplex `σ_x` to `σ_y` at step `t`. -/
def transitionProbOf
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (t : ℕ) : ℝ :=
  ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
    ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
      ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach,
        ‖⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2),
          (walkOpOf K n enum ^ t) (ket K n σ_x σ_v.1
            ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2))⟫_ℂ‖ ^ 2

theorem transitionProbOf_def
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (t : ℕ) :
    transitionProbOf K n enum σ_x σ_y t =
      ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
        ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
          ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach,
            ‖⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2),
              (walkOpOf K n enum ^ t) (ket K n σ_x σ_v.1
                ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2))⟫_ℂ‖ ^ 2 := by rfl

/-- Canonical normalized transition probability `p(σ_x → σ_y; t)` using
`canonicalLowerNeighborEquiv`. -/
def transitionProb [LinearOrder ι] (σ_x σ_y : K.RealizationCell n) (t : ℕ) : ℝ :=
  transitionProbOf K n (canonicalLowerNeighborEquiv K n) σ_x σ_y t

theorem transitionProb_def [LinearOrder ι] (σ_x σ_y : K.RealizationCell n) (t : ℕ) :
    transitionProb K n σ_x σ_y t =
      transitionProbOf K n (canonicalLowerNeighborEquiv K n) σ_x σ_y t := by rfl

/-- Normalized transition probabilities are non-negative. -/
theorem transitionProbOf_nonneg
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (t : ℕ) : 0 ≤ transitionProbOf K n enum σ_x σ_y t := by
  rw [transitionProbOf_def]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For nonempty lower neighborhoods, the normalized transition probability is at most `1`. -/
theorem transitionProbOf_le_one
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (hx : (lowerNeighborhood K n σ_x).Nonempty)
    (hy : (lowerNeighborhood K n σ_y).Nonempty) (t : ℕ) :
    transitionProbOf K n enum σ_x σ_y t ≤ 1 := by
  rw [transitionProbOf_def]
  have hinner (σ_v : { x // x ∈ lowerNeighborhood K n σ_x }) :
      ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
        ‖⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2),
          (walkOpOf K n enum ^ t) (ket K n σ_x σ_v.1
            ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2))⟫_ℂ‖ ^ 2 ≤ 1 := by
    let ψ := (walkOpOf K n enum ^ t)
      (ket K n σ_x σ_v.1 ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2))
    simp_rw [inner_ket_left]
    rw [← Finset.sum_image (f := fun e : TransState K n ↦ ‖ψ e‖ ^ 2)
      (g := fun σ_w : { x // x ∈ lowerNeighborhood K n σ_y } ↦
        (⟨(σ_y, σ_w.1), (mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2⟩ : TransState K n))
      (fun _ _ _ _ hab ↦ Subtype.ext (congrArg (fun x ↦ x.1.2) hab))]
    exact (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)).trans_eq
      (walkOpOf_prob_sum_eq_one K n enum t _ (norm_ket K n σ_x σ_v.1 _))
  have hprod_pos :
      (0 : ℝ) < ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ) := by
    exact_mod_cast Nat.mul_pos hx.card_pos hy.card_pos
  refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hprod_pos.le)).trans_eq
    (inv_mul_cancel₀ hprod_pos.ne')
  rw [Finset.sum_comm]; refine (Finset.sum_le_sum fun σ_v _ ↦ hinner σ_v).trans ?_
  simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.le_mul_of_pos_right _ hy.card_pos

/-- Finite-time average transition probability `\tilde{q}_T(σ_x → σ_y)` over steps `1 ≤ t ≤ T`. -/
def finiteTimeAvgTransitionProbOf
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, transitionProbOf K n enum σ_x σ_y t

theorem finiteTimeAvgTransitionProbOf_def
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (T : ℕ) :
    finiteTimeAvgTransitionProbOf K n enum σ_x σ_y T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, transitionProbOf K n enum σ_x σ_y t := by rfl

/-- Canonical finite-time average transition probability `\tilde{q}_T(σ_x → σ_y)`. -/
def finiteTimeAvgTransitionProb [LinearOrder ι] (σ_x σ_y : K.RealizationCell n) (T : ℕ) : ℝ :=
  finiteTimeAvgTransitionProbOf K n (canonicalLowerNeighborEquiv K n) σ_x σ_y T

theorem finiteTimeAvgTransitionProb_def [LinearOrder ι]
    (σ_x σ_y : K.RealizationCell n) (T : ℕ) :
    finiteTimeAvgTransitionProb K n σ_x σ_y T =
      finiteTimeAvgTransitionProbOf K n (canonicalLowerNeighborEquiv K n) σ_x σ_y T := by rfl

/-- Finite-time average transition probabilities are non-negative. -/
theorem finiteTimeAvgTransitionProbOf_nonneg
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (T : ℕ) :
    0 ≤ finiteTimeAvgTransitionProbOf K n enum σ_x σ_y T := by
  rw [finiteTimeAvgTransitionProbOf_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ transitionProbOf_nonneg K n enum σ_x σ_y _)

/-- For nonempty lower neighborhoods and `1 ≤ T`, the finite-time average is at most `1`. -/
theorem finiteTimeAvgTransitionProbOf_le_one
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (hx : (lowerNeighborhood K n σ_x).Nonempty)
    (hy : (lowerNeighborhood K n σ_y).Nonempty) {T : ℕ} (hT : 1 ≤ T) :
    finiteTimeAvgTransitionProbOf K n enum σ_x σ_y T ≤ 1 := by
  rw [finiteTimeAvgTransitionProbOf_def]
  have hsum : ∑ t ∈ Finset.Icc 1 T, transitionProbOf K n enum σ_x σ_y t ≤ (T : ℝ) :=
    (Finset.sum_le_sum fun t _ ↦ transitionProbOf_le_one K n enum σ_x σ_y hx hy t).trans_eq <| by
      simp [Nat.card_Icc, show T + 1 - 1 = T by omega]
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hTpos.le)).trans_eq
    (inv_mul_cancel₀ hTpos.ne')

/-- Long-time average transition probability `q(σ_x → σ_y)`. -/
def longTimeAvgTransitionProbOf
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) : ℝ :=
  Filter.limUnder Filter.atTop (finiteTimeAvgTransitionProbOf K n enum σ_x σ_y)

theorem longTimeAvgTransitionProbOf_def
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) :
    longTimeAvgTransitionProbOf K n enum σ_x σ_y =
      Filter.limUnder Filter.atTop (finiteTimeAvgTransitionProbOf K n enum σ_x σ_y) := by rfl

/-- Canonical long-time average transition probability `q(σ_x → σ_y)`. -/
def longTimeAvgTransitionProb [LinearOrder ι] (σ_x σ_y : K.RealizationCell n) : ℝ :=
  longTimeAvgTransitionProbOf K n (canonicalLowerNeighborEquiv K n) σ_x σ_y

theorem longTimeAvgTransitionProb_def [LinearOrder ι] (σ_x σ_y : K.RealizationCell n) :
    longTimeAvgTransitionProb K n σ_x σ_y =
      longTimeAvgTransitionProbOf K n (canonicalLowerNeighborEquiv K n) σ_x σ_y := by rfl

end TransitionProbabilities

section LongTimeAsymptotics

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ)
variable [Finite (TauCeti.SetLike.Face K)] [Fintype (TransState K n)]

/-- General spectral formula for the long-time limit of `transitionProbOf` relative to any
orthonormal eigenbasis `(Φ, θ)` of `walkMatrixOf K n enum`, grouping possibly degenerate
eigenphases. -/
def spectralTransitionProbOf (σ_x σ_y : K.RealizationCell n)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) : ℝ :=
  ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
    ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
      ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach,
        ∑ μ ∈ Finset.univ.image θ,
          ‖∑ k ∈ Finset.univ.filter (fun k ↦ θ k = μ),
            ⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2), Φ k⟫_ℂ *
              ⟪Φ k, ket K n σ_x σ_v.1
                ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2)⟫_ℂ‖ ^ 2

theorem spectralTransitionProbOf_def (σ_x σ_y : K.RealizationCell n)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) :
    spectralTransitionProbOf K n σ_x σ_y Φ θ =
      ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
        ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
          ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach,
            ∑ μ ∈ Finset.univ.image θ,
              ‖∑ k ∈ Finset.univ.filter (fun k ↦ θ k = μ),
                ⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2), Φ k⟫_ℂ *
                  ⟪Φ k, ket K n σ_x σ_v.1
                    ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2)⟫_ℂ‖ ^ 2 := by rfl

/-- Under non-degeneracy (`Function.Injective θ`), the general spectral formula simplifies to
the incoherent spectral sum over individual eigenphases. -/
theorem spectralTransitionProbOf_eq_nondegenerate (σ_x σ_y : K.RealizationCell n)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) (hθ_inj : Function.Injective θ) :
    spectralTransitionProbOf K n σ_x σ_y Φ θ =
      ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
        ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
          ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach, ∑ k : TransState K n,
            ‖⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2), Φ k⟫_ℂ *
              ⟪Φ k, ket K n σ_x σ_v.1
                ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2)⟫_ℂ‖ ^ 2 := by
  rw [spectralTransitionProbOf_def]; congr 1
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_image (fun _ _ _ _ hab ↦ hθ_inj hab)]
  exact Finset.sum_congr rfl fun k₀ _ ↦ by
    rw [show Finset.univ.filter (fun k ↦ θ k = θ k₀) = {k₀} by ext k; simp [hθ_inj.eq_iff],
      Finset.sum_singleton]

/-- Unnormalized uniform superposition state `|σ⟩` over all translation states starting at `σ`. -/
def uniformSimplexState (σ : K.RealizationCell n) : WalkHilbertSpace K n :=
  ((lowerNeighborhood K n σ).card : ℂ)⁻¹ •
    ∑ σ_v ∈ (lowerNeighborhood K n σ).attach,
      ket K n σ σ_v.1 ((mem_lowerNeighborhood_iff K n σ σ_v.1).mp σ_v.2)

theorem uniformSimplexState_def (σ : K.RealizationCell n) :
    uniformSimplexState K n σ = ((lowerNeighborhood K n σ).card : ℂ)⁻¹ •
      ∑ σ_v ∈ (lowerNeighborhood K n σ).attach,
        ket K n σ σ_v.1 ((mem_lowerNeighborhood_iff K n σ σ_v.1).mp σ_v.2) := by rfl

theorem inner_uniformSimplexState_left (σ : K.RealizationCell n) (ψ : WalkHilbertSpace K n) :
    ⟪uniformSimplexState K n σ, ψ⟫_ℂ = ((lowerNeighborhood K n σ).card : ℂ)⁻¹ *
      ∑ σ_v ∈ (lowerNeighborhood K n σ).attach,
        ⟪ket K n σ σ_v.1 ((mem_lowerNeighborhood_iff K n σ σ_v.1).mp σ_v.2), ψ⟫_ℂ := by
  rw [uniformSimplexState_def, inner_smul_left, sum_inner]; congr 1; simp [map_inv₀]

theorem inner_uniformSimplexState_right (σ : K.RealizationCell n) (φ : WalkHilbertSpace K n) :
    ⟪φ, uniformSimplexState K n σ⟫_ℂ = ((lowerNeighborhood K n σ).card : ℂ)⁻¹ *
      ∑ σ_v ∈ (lowerNeighborhood K n σ).attach,
        ⟪φ, ket K n σ σ_v.1 ((mem_lowerNeighborhood_iff K n σ σ_v.1).mp σ_v.2)⟫_ℂ := by
  rw [uniformSimplexState_def, inner_smul_right, inner_sum]

section WalkSpectral

variable [DecidableEq (TransState K n)]

private lemma walkOpOf_pow_apply_eq_clm
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (t : ℕ) (ψ : WalkHilbertSpace K n) :
    (walkOpOf K n enum ^ t) ψ =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) ^ t) ψ := by
  rw [walkMatrixOf_pow_toEuclideanLin_eq, ← map_pow, Matrix.toEuclideanCLM_apply]

private lemma sum_ite_eq_mul_conj_eq_sum_image {α : Type*} [Fintype α]
    (θ : α → ℝ) (a : α → ℂ) :
    ∑ k₁ : α, ∑ k₂ : α, (if θ k₁ = θ k₂ then (1 : ℂ) else 0) * (a k₁ * star (a k₂)) =
      ((∑ μ ∈ Finset.univ.image θ,
        ‖∑ k ∈ Finset.univ.filter (fun k ↦ θ k = μ), a k‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  have hterm (μ : ℝ) : ((‖∑ k ∈ Finset.univ.filter (fun k ↦ θ k = μ), a k‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ ∈ Finset.univ.filter (fun k ↦ θ k = μ),
        ∑ k₂ : α, (if θ k₁ = θ k₂ then (1 : ℂ) else 0) * (a k₁ * star (a k₂)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.mul_sum]; simp_rw [ite_mul, one_mul, zero_mul]; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext k₂; simp [(Finset.mem_filter.mp hk₁).2, eq_comm])
      fun _ _ ↦ rfl
  simp_rw [hterm]
  exact (Finset.sum_fiberwise_of_maps_to
    (fun k _ ↦ Finset.mem_image_of_mem θ (Finset.mem_univ k)) _).symm

private lemma finiteTimeAvg_inner_sq_eq_complex
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ)
    (heig : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) (Φ k) =
      Complex.exp (Complex.I * θ k) • Φ k)
    (φ ψ : WalkHilbertSpace K n) (T : ℕ) :
    (((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖⟪φ, (walkOpOf K n enum ^ t) ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ : TransState K n, ∑ k₂ : TransState K n,
        ((T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * (θ k₁ - θ k₂) * t)) *
          ((⟪φ, Φ k₁⟫_ℂ * ⟪Φ k₁, ψ⟫_ℂ) * star (⟪φ, Φ k₂⟫_ℂ * ⟪Φ k₂, ψ⟫_ℂ)) := by
  have hsingle (t : ℕ) : ((‖⟪φ, (walkOpOf K n enum ^ t) ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ : TransState K n, ∑ k₂ : TransState K n, Complex.exp (Complex.I * (θ k₁ - θ k₂) * t) *
        ((⟪φ, Φ k₁⟫_ℂ * ⟪Φ k₁, ψ⟫_ℂ) * star (⟪φ, Φ k₂⟫_ℂ * ⟪Φ k₂, ψ⟫_ℂ)) := by
    rw [walkOpOf_pow_apply_eq_clm,
      inner_pow_eq_sum_eigenphase (Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum))
        Φ θ heig t φ ψ,
      Complex.ofReal_pow, ← Complex.mul_conj', ← RCLike.star_def, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    have hconj_exp : star (Complex.exp (Complex.I * θ k₂ * t)) =
        Complex.exp (-(Complex.I * θ k₂ * t)) := by
      rw [RCLike.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]; ring
    simp only [star_mul, hconj_exp]
    rw [← show Complex.exp (Complex.I * θ k₁ * t) * Complex.exp (-(Complex.I * θ k₂ * t)) =
        Complex.exp (Complex.I * (θ k₁ - θ k₂) * t) by rw [← Complex.exp_add]; congr 2; ring]
    ring
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [hsingle]; rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.Icc 1 T)]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, ← mul_assoc]

private lemma finiteTimeAvgTransitionProbOf_eq_sum_pairs
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (T : ℕ) :
    finiteTimeAvgTransitionProbOf K n enum σ_x σ_y T =
      ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
        ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
          ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach, (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
            ‖⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2),
              (walkOpOf K n enum ^ t) (ket K n σ_x σ_v.1
                ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2))⟫_ℂ‖ ^ 2 := by
  rw [finiteTimeAvgTransitionProbOf_def]; simp_rw [transitionProbOf_def, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := Finset.Icc 1 T)]
  rw [mul_left_comm (T : ℝ)⁻¹, Finset.mul_sum]

private lemma tendsto_cesaro_inner_sq
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) (hθ : ∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi))
    (heig : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) (Φ k) =
      Complex.exp (Complex.I * θ k) • Φ k)
    (φ ψ : WalkHilbertSpace K n) :
    Filter.Tendsto
      (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖⟪φ, (walkOpOf K n enum ^ t) ψ⟫_ℂ‖ ^ 2)
      Filter.atTop (nhds (∑ μ ∈ Finset.univ.image θ,
        ‖∑ k ∈ Finset.univ.filter (fun k ↦ θ k = μ), ⟪φ, Φ k⟫_ℂ * ⟪Φ k, ψ⟫_ℂ‖ ^ 2)) := by
  let a : TransState K n → ℂ := fun k ↦ ⟪φ, Φ k⟫_ℂ * ⟪Φ k, ψ⟫_ℂ
  have htend_c := tendsto_finsetSum Finset.univ fun k₁ _ ↦
    tendsto_finsetSum Finset.univ fun k₂ _ ↦
      (tendsto_cesaroExpAvg (hθ k₁) (hθ k₂)).mul_const (a k₁ * star (a k₂))
  refine ((Complex.continuous_re.continuousAt.tendsto.comp htend_c).congr'
    (Filter.Eventually.of_forall fun T ↦ ?_)).trans_eq ?_
  · change Complex.re (∑ k₁, ∑ k₂, _) = _
    rw [← finiteTimeAvg_inner_sq_eq_complex K n enum Φ θ heig φ ψ T, Complex.ofReal_re]
  · rw [sum_ite_eq_mul_conj_eq_sum_image, Complex.ofReal_re]

/-- Convergence of the finite-time average transition probability to the exact spectral limit
`spectralTransitionProbOf`, without requiring non-degeneracy. -/
theorem tendsto_finiteTimeAvgTransitionProbOf
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) (hθ : ∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi))
    (heig : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) (Φ k) =
      Complex.exp (Complex.I * θ k) • Φ k) :
    Filter.Tendsto (finiteTimeAvgTransitionProbOf K n enum σ_x σ_y) Filter.atTop
      (nhds (spectralTransitionProbOf K n σ_x σ_y Φ θ)) := by
  rw [funext (finiteTimeAvgTransitionProbOf_eq_sum_pairs K n enum σ_x σ_y),
    spectralTransitionProbOf_def]
  exact Filter.Tendsto.const_mul _ <| tendsto_finsetSum _ fun _ _ ↦
    tendsto_finsetSum _ fun _ _ ↦ tendsto_cesaro_inner_sq K n enum Φ θ hθ heig _ _

/-- The long-time average transition probability equals `spectralTransitionProbOf` for any
spectral decomposition `(Φ, θ)` of `walkMatrixOf K n enum`. -/
theorem longTimeAvgTransitionProbOf_eq_spectral
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) (hθ : ∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi))
    (heig : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) (Φ k) =
      Complex.exp (Complex.I * θ k) • Φ k) :
    longTimeAvgTransitionProbOf K n enum σ_x σ_y =
      spectralTransitionProbOf K n σ_x σ_y Φ θ :=
  (tendsto_finiteTimeAvgTransitionProbOf K n enum σ_x σ_y Φ θ hθ heig).limUnder_eq

/-- Unconditional convergence of `finiteTimeAvgTransitionProbOf` to
`longTimeAvgTransitionProbOf`. -/
theorem tendsto_finiteTimeAvgTransitionProbOf_limUnder
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) :
    Filter.Tendsto (finiteTimeAvgTransitionProbOf K n enum σ_x σ_y) Filter.atTop
      (nhds (longTimeAvgTransitionProbOf K n enum σ_x σ_y)) := by
  obtain ⟨_, _, Φ, θ, hθ, _, heig, _⟩ := exists_unitary_eigenphase_decomp
    (walkMatrixOf K n enum) (walkMatrixOf_mem_unitaryGroup K n enum)
  rw [longTimeAvgTransitionProbOf_eq_spectral K n enum σ_x σ_y Φ θ hθ heig]
  exact tendsto_finiteTimeAvgTransitionProbOf K n enum σ_x σ_y Φ θ hθ heig

/-- The long-time average transition probability is non-negative. -/
theorem longTimeAvgTransitionProbOf_nonneg
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) : 0 ≤ longTimeAvgTransitionProbOf K n enum σ_x σ_y :=
  ge_of_tendsto (tendsto_finiteTimeAvgTransitionProbOf_limUnder K n enum σ_x σ_y)
    (Filter.Eventually.of_forall fun T ↦ finiteTimeAvgTransitionProbOf_nonneg K n enum σ_x σ_y T)

/-- For nonempty lower neighborhoods, the long-time average transition probability is at most
`1`. -/
theorem longTimeAvgTransitionProbOf_le_one
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (hx : (lowerNeighborhood K n σ_x).Nonempty)
    (hy : (lowerNeighborhood K n σ_y).Nonempty) :
    longTimeAvgTransitionProbOf K n enum σ_x σ_y ≤ 1 :=
  le_of_tendsto (tendsto_finiteTimeAvgTransitionProbOf_limUnder K n enum σ_x σ_y)
    (Filter.eventually_atTop.mpr ⟨1, fun _ hT ↦
      finiteTimeAvgTransitionProbOf_le_one K n enum σ_x σ_y hx hy hT⟩)

/-- Under non-degenerate eigenvalues (`Function.Injective θ`), the finite-time average converges
to the incoherent spectral sum. -/
theorem tendsto_finiteTimeAvg_nondegenerate
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) (hθ : ∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi))
    (hθ_inj : Function.Injective θ)
    (heig : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) (Φ k) =
      Complex.exp (Complex.I * θ k) • Φ k) :
    Filter.Tendsto (finiteTimeAvgTransitionProbOf K n enum σ_x σ_y) Filter.atTop
      (nhds (((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
        ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
          ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach, ∑ k : TransState K n,
            ‖⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2), Φ k⟫_ℂ *
              ⟪Φ k, ket K n σ_x σ_v.1
                ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2)⟫_ℂ‖ ^ 2)) := by
  rw [← spectralTransitionProbOf_eq_nondegenerate K n σ_x σ_y Φ θ hθ_inj]
  exact tendsto_finiteTimeAvgTransitionProbOf K n enum σ_x σ_y Φ θ hθ heig

/-- Under non-degenerate eigenvalues (`Function.Injective θ`), `longTimeAvgTransitionProbOf`
equals the incoherent spectral sum. -/
theorem longTimeAvgTransitionProbOf_eq_nondegenerate
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) (hθ : ∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi))
    (hθ_inj : Function.Injective θ)
    (heig : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) (Φ k) =
      Complex.exp (Complex.I * θ k) • Φ k) :
    longTimeAvgTransitionProbOf K n enum σ_x σ_y =
      ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
        ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
          ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach, ∑ k : TransState K n,
            ‖⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2), Φ k⟫_ℂ *
              ⟪Φ k, ket K n σ_x σ_v.1
                ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2)⟫_ℂ‖ ^ 2 :=
  (tendsto_finiteTimeAvg_nondegenerate K n enum σ_x σ_y Φ θ hθ hθ_inj heig).limUnder_eq

/-- Under nonempty neighborhoods and non-degenerate eigenvalues, the long-time average transition
probability is bounded below by the squared amplitude between uniform simplex superpositions
`|σ_x⟩` and `|σ_y⟩`. -/
theorem longTimeAvg_ge_uniformSimplexState
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) (hx : (lowerNeighborhood K n σ_x).Nonempty)
    (hy : (lowerNeighborhood K n σ_y).Nonempty)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) (hθ : ∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi))
    (hθ_inj : Function.Injective θ)
    (heig : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) (Φ k) =
      Complex.exp (Complex.I * θ k) • Φ k) :
    ∑ k : TransState K n,
        ‖⟪uniformSimplexState K n σ_y, Φ k⟫_ℂ * ⟪Φ k, uniformSimplexState K n σ_x⟫_ℂ‖ ^ 2 ≤
      longTimeAvgTransitionProbOf K n enum σ_x σ_y := by
  rw [longTimeAvgTransitionProbOf_eq_nondegenerate K n enum σ_x σ_y Φ θ hθ hθ_inj heig]
  simp_rw [Finset.sum_comm (s := (lowerNeighborhood K n σ_x).attach)]
  rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
  let nx := ((lowerNeighborhood K n σ_x).card : ℝ)
  let ny := ((lowerNeighborhood K n σ_y).card : ℝ)
  have hprod_pos : 0 < nx * ny :=
    mul_pos (Nat.cast_pos.mpr hx.card_pos) (Nat.cast_pos.mpr hy.card_pos)
  let c (σ_w : { x // x ∈ lowerNeighborhood K n σ_y })
      (σ_v : { x // x ∈ lowerNeighborhood K n σ_x }) : ℂ :=
    ⟪ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2), Φ k⟫_ℂ *
      ⟪Φ k, ket K n σ_x σ_v.1 ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2)⟫_ℂ
  have hinner_eq : ⟪uniformSimplexState K n σ_y, Φ k⟫_ℂ * ⟪Φ k, uniformSimplexState K n σ_x⟫_ℂ =
      (((nx * ny)⁻¹ : ℝ) : ℂ) * ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
        ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach, c σ_w σ_v := by
    rw [inner_uniformSimplexState_left, inner_uniformSimplexState_right, mul_mul_mul_comm,
      Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [show (((lowerNeighborhood K n σ_y).card : ℂ)⁻¹ *
        ((lowerNeighborhood K n σ_x).card : ℂ)⁻¹) = (((nx * ny)⁻¹ : ℝ) : ℂ) by
      dsimp [nx, ny]; push_cast; ring]
  rw [hinner_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hprod_pos.le),
    mul_pow]
  let s := (lowerNeighborhood K n σ_y).attach ×ˢ (lowerNeighborhood K n σ_x).attach
  have hcs : ‖∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
        ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach, c σ_w σ_v‖ ^ 2 ≤ (nx * ny) *
      ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
        ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach, ‖c σ_w σ_v‖ ^ 2 := by
    rw [← Finset.sum_product' (f := c), ← Finset.sum_product' (f := fun x y ↦ ‖c x y‖ ^ 2),
      ← show (s.card : ℝ) = nx * ny by
        dsimp [s, nx, ny]; simp only [Finset.card_product, Finset.card_attach]; push_cast; ring]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
      (by simpa using Finset.sum_mul_sq_le_sq_mul_sq s 1 fun p ↦ ‖c p.1 p.2‖)
  exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq
    (by rw [← mul_assoc, sq, mul_assoc (_⁻¹), inv_mul_cancel₀ hprod_pos.ne', mul_one])

end WalkSpectral

end LongTimeAsymptotics

section ErrorBoundAndCommunityDetection

variable {ι : Type*} (K : AbstractSimplicialComplex ι) (n : ℕ)

private lemma shiftMatrix_eq_zero_of_not_lowerConnected
    {e₁ e₂ : TransState K n} (h : ¬ LowerConnected K n e₁.1.1 e₂.1.1) :
    shiftMatrix K n e₁ e₂ = 0 :=
  shiftMatrix_apply_of_ne K n fun ⟨_, hb⟩ ↦ h <| (lowerConnected_iff).mpr
    (SimpleGraph.Adj.reachable ((lowerAdjGraph_adj K n _ _).mpr (hb ▸ e₁.2)))

variable [Finite (TauCeti.SetLike.Face K)]

private lemma coinMatrixOf_eq_zero_of_not_lowerConnected
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    {e₁ e₂ : TransState K n} (h : ¬ LowerConnected K n e₁.1.1 e₂.1.1) :
    coinMatrixOf K n enum e₁ e₂ = 0 :=
  coinMatrixOf_apply_of_ne K n enum (fun heq ↦ h (heq ▸ lowerConnected_refl K n e₁.1.1))

private lemma walkMatrixOf_eq_zero_of_not_lowerConnected
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    {e₁ e₂ : TransState K n} (h : ¬ LowerConnected K n e₁.1.1 e₂.1.1) :
    walkMatrixOf K n enum e₁ e₂ = 0 := by
  let _ := Fintype.ofFinite (TransState K n)
  rw [walkMatrixOf_def, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : LowerConnected K n k.1.1 e₂.1.1
  · rw [shiftMatrix_eq_zero_of_not_lowerConnected K n (fun h1 ↦ h (lowerConnected_trans h1 hk)),
      zero_mul]
  · rw [coinMatrixOf_eq_zero_of_not_lowerConnected K n enum hk, mul_zero]

section WalkMatrixBound

variable [Fintype (TransState K n)] [DecidableEq (TransState K n)]

private lemma inner_sq_sub_spectral_bound
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (Φ : OrthonormalBasis (TransState K n) ℂ (WalkHilbertSpace K n))
    (θ : TransState K n → ℝ) (hθ : ∀ k, θ k ∈ Set.Ico 0 (2 * Real.pi))
    (heig : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℂ) (walkMatrixOf K n enum) (Φ k) =
      Complex.exp (Complex.I * θ k) • Φ k)
    (φ ψ : WalkHilbertSpace K n) {T : ℕ} (hT : 1 ≤ T) :
    |(T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖⟪φ, (walkOpOf K n enum ^ t) ψ⟫_ℂ‖ ^ 2 -
        ∑ μ ∈ Finset.univ.image θ,
          ‖∑ k ∈ Finset.univ.filter (fun k ↦ θ k = μ), ⟪φ, Φ k⟫_ℂ * ⟪Φ k, ψ⟫_ℂ‖ ^ 2| ≤
      (∑ k₁ : TransState K n, ∑ k₂ : TransState K n,
        (if θ k₁ = θ k₂ then (0 : ℝ) else 2 / ‖1 - Complex.exp (Complex.I * (θ k₁ - θ k₂))‖) *
          ‖(⟪φ, Φ k₁⟫_ℂ * ⟪Φ k₁, ψ⟫_ℂ) * star (⟪φ, Φ k₂⟫_ℂ * ⟪Φ k₂, ψ⟫_ℂ)‖) / (T : ℝ) := by
  let a : TransState K n → ℂ := fun k ↦ ⟪φ, Φ k⟫_ℂ * ⟪Φ k, ψ⟫_ℂ
  rw [← Real.norm_eq_abs, ← Complex.norm_real, show
    (((T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, ‖⟪φ, (walkOpOf K n enum ^ t) ψ⟫_ℂ‖ ^ 2 -
        ∑ μ ∈ Finset.univ.image θ,
          ‖∑ k ∈ Finset.univ.filter (fun k ↦ θ k = μ), a k‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ : TransState K n, ∑ k₂ : TransState K n,
        ((T : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, Complex.exp (Complex.I * (θ k₁ - θ k₂) * t) -
          (if θ k₁ = θ k₂ then (1 : ℂ) else 0)) * (a k₁ * star (a k₂)) from by
    rw [Complex.ofReal_sub, finiteTimeAvg_inner_sq_eq_complex K n enum Φ θ heig φ ψ T,
      ← sum_ite_eq_mul_conj_eq_sum_image θ a]
    dsimp only [a]; simp_rw [← Finset.sum_sub_distrib, ← sub_mul]]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _).trans ?_
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun k₁ _ ↦ ?_
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun k₂ _ ↦ ?_; rw [norm_mul]
  by_cases hkk : θ k₁ = θ k₂
  · simp [ite_eq_left_iff.mpr (fun h ↦ (h hkk).elim), cesaroExpAvg_eq_one_of_eq hkk hT]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hkk h).elim), sub_zero,
      ite_eq_right_iff.mpr (fun h ↦ (hkk h).elim)]
    exact (mul_le_mul_of_nonneg_right (cesaroExpAvg_bound_of_ne (hθ k₁) (hθ k₂) hkk hT)
      (norm_nonneg _)).trans_eq (by ring)

/-- Explicit `O(1 / T)` finite-time approximation error bound for
`|\tilde{q}_T(σ_x → σ_y) - q(σ_x → σ_y)|`. -/
theorem finiteTimeAvg_sub_longTimeAvg_bound
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℕ, 1 ≤ T →
      |finiteTimeAvgTransitionProbOf K n enum σ_x σ_y T -
        longTimeAvgTransitionProbOf K n enum σ_x σ_y| ≤ C / (T : ℝ) := by
  obtain ⟨_, _, Φ, θ, hθ, _, heig, _⟩ := exists_unitary_eigenphase_decomp
    (walkMatrixOf K n enum) (walkMatrixOf_mem_unitaryGroup K n enum)
  rw [longTimeAvgTransitionProbOf_eq_spectral K n enum σ_x σ_y Φ θ hθ heig]
  let termBound (σ_w : { x // x ∈ lowerNeighborhood K n σ_y })
      (σ_v : { x // x ∈ lowerNeighborhood K n σ_x }) : ℝ :=
    let φ := ket K n σ_y σ_w.1 ((mem_lowerNeighborhood_iff K n σ_y σ_w.1).mp σ_w.2)
    let ψ := ket K n σ_x σ_v.1 ((mem_lowerNeighborhood_iff K n σ_x σ_v.1).mp σ_v.2)
    ∑ k₁ : TransState K n, ∑ k₂ : TransState K n,
      (if θ k₁ = θ k₂ then (0 : ℝ) else 2 / ‖1 - Complex.exp (Complex.I * (θ k₁ - θ k₂))‖) *
        ‖(⟪φ, Φ k₁⟫_ℂ * ⟪Φ k₁, ψ⟫_ℂ) * star (⟪φ, Φ k₂⟫_ℂ * ⟪Φ k₂, ψ⟫_ℂ)‖
  let C : ℝ := ((lowerNeighborhood K n σ_x).card * (lowerNeighborhood K n σ_y).card : ℝ)⁻¹ *
    ∑ σ_w ∈ (lowerNeighborhood K n σ_y).attach,
      ∑ σ_v ∈ (lowerNeighborhood K n σ_x).attach, termBound σ_w σ_v
  refine ⟨C, mul_nonneg (inv_nonneg.mpr (by positivity)) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by split_ifs <;> positivity) (norm_nonneg _)), fun T hT ↦ ?_⟩
  rw [finiteTimeAvgTransitionProbOf_eq_sum_pairs, spectralTransitionProbOf_def, ← mul_sub,
    abs_mul, abs_of_nonneg (inv_nonneg.mpr (by positivity)), ← Finset.sum_sub_distrib]
  simp_rw [show ∀ f g : { x // x ∈ lowerNeighborhood K n σ_x } → ℝ,
    ∑ v ∈ (lowerNeighborhood K n σ_x).attach, f v -
      ∑ v ∈ (lowerNeighborhood K n σ_x).attach, g v =
    ∑ v ∈ (lowerNeighborhood K n σ_x).attach, (f v - g v) from
    fun f g ↦ by rw [Finset.sum_sub_distrib]]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans <|
    Finset.sum_le_sum fun _ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      Finset.sum_le_sum fun _ _ ↦ inner_sq_sub_spectral_bound K n enum Φ θ hθ heig _ _ hT)
    (inv_nonneg.mpr (by positivity))).trans_eq ?_
  simp_rw [← Finset.sum_div]; dsimp only [C, termBound]; ring

/-- The finite-time approximation error satisfies
`|\tilde{q}_T(σ_x → σ_y) - q(σ_x → σ_y)| = O(1 / T)`. -/
theorem finiteTimeAvg_sub_longTimeAvg_isBigO
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) :
    Asymptotics.IsBigO Filter.atTop
      (fun T : ℕ ↦ finiteTimeAvgTransitionProbOf K n enum σ_x σ_y T -
        longTimeAvgTransitionProbOf K n enum σ_x σ_y)
      (fun T : ℕ ↦ (1 : ℝ) / (T : ℝ)) := by
  obtain ⟨C, _, hC⟩ := finiteTimeAvg_sub_longTimeAvg_bound K n enum σ_x σ_y
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.eventually_atTop.mpr ⟨1, fun T hT ↦ ?_⟩⟩
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]; exact (hC T hT).trans_eq (by ring)

/-- Quantum walk community assignment criterion `q(σ_x → σ_y) > m_n⁻¹`. -/
def inQuantumWalkCommunityOf
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) : Prop :=
  ((totalLowerDegree K n : ℝ))⁻¹ < longTimeAvgTransitionProbOf K n enum σ_x σ_y

theorem inQuantumWalkCommunityOf_def
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (σ_x σ_y : K.RealizationCell n) :
    inQuantumWalkCommunityOf K n enum σ_x σ_y ↔
      ((totalLowerDegree K n : ℝ))⁻¹ < longTimeAvgTransitionProbOf K n enum σ_x σ_y := Iff.rfl

/-- Canonical quantum walk community assignment criterion `q(σ_x → σ_y) > m_n⁻¹`. -/
def inQuantumWalkCommunity [LinearOrder ι] (σ_x σ_y : K.RealizationCell n) : Prop :=
  inQuantumWalkCommunityOf K n (canonicalLowerNeighborEquiv K n) σ_x σ_y

theorem inQuantumWalkCommunity_def [LinearOrder ι] (σ_x σ_y : K.RealizationCell n) :
    inQuantumWalkCommunity K n σ_x σ_y ↔
      inQuantumWalkCommunityOf K n (canonicalLowerNeighborEquiv K n) σ_x σ_y := Iff.rfl

/-- Powers of `walkMatrixOf` vanish between translation states whose base simplices lie in
distinct `n`-down communities. -/
theorem walkMatrixOf_pow_eq_zero_of_not_lowerConnected
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (t : ℕ) {e₂ e₁ : TransState K n} (h : ¬ LowerConnected K n e₂.1.1 e₁.1.1) :
    (walkMatrixOf K n enum ^ t) e₂ e₁ = 0 := by
  induction t generalizing e₂ e₁ with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    exact ite_eq_right_iff.mpr fun hc ↦ (h (hc ▸ lowerConnected_refl K n e₂.1.1)).elim
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : LowerConnected K n k.1.1 e₁.1.1
    · rw [ih (fun h2 ↦ h (lowerConnected_trans h2 hk)), zero_mul]
    · rw [walkMatrixOf_eq_zero_of_not_lowerConnected K n enum hk, mul_zero]

/-- If `σ_x` and `σ_y` are not `n`-lower-connected, then `p(σ_x → σ_y; t) = 0` for all `t`. -/
theorem transitionProbOf_eq_zero_of_not_lowerConnected
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    {σ_x σ_y : K.RealizationCell n} (h : ¬ LowerConnected K n σ_x σ_y) (t : ℕ) :
    transitionProbOf K n enum σ_x σ_y t = 0 := by
  rw [transitionProbOf_def]
  have hyx : ¬ LowerConnected K n σ_y σ_x := fun hc ↦ h (lowerConnected_symm hc)
  have hzero : ∀ σ_w σ_v hw hv, ⟪ket K n σ_y σ_w hw,
      (walkOpOf K n enum ^ t) (ket K n σ_x σ_v hv)⟫_ℂ = 0 := fun σ_w σ_v hw hv ↦ by
    let e₂ : TransState K n := ⟨(σ_y, σ_w), hw⟩; let e₁ : TransState K n := ⟨(σ_x, σ_v), hv⟩
    rw [walkMatrixOf_pow_toEuclideanLin_eq, ket_def, inner_transKet_left, ket_def]
    change ((walkMatrixOf K n enum ^ t).toEuclideanLin (transKet K n e₁)) e₂ = 0
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℂ), Matrix.toEuclideanCLM_apply_apply,
      Finset.sum_eq_single e₁ (fun _ _ hj ↦ by rw [transKet_apply_of_ne K n hj, mul_zero])
        (fun hm ↦ (hm (Finset.mem_univ e₁)).elim), transKet_apply_self, mul_one]
    exact walkMatrixOf_pow_eq_zero_of_not_lowerConnected K n enum t hyx
  simp [hzero]

/-- If `σ_x` and `σ_y` are not `n`-lower-connected, then `\tilde{q}_T(σ_x → σ_y) = 0` for all
`T`. -/
theorem finiteTimeAvgTransitionProbOf_eq_zero_of_not_lowerConnected
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    {σ_x σ_y : K.RealizationCell n} (h : ¬ LowerConnected K n σ_x σ_y) (T : ℕ) :
    finiteTimeAvgTransitionProbOf K n enum σ_x σ_y T = 0 := by
  rw [finiteTimeAvgTransitionProbOf_def]
  simp [transitionProbOf_eq_zero_of_not_lowerConnected K n enum h]

/-- If `σ_x` and `σ_y` are not `n`-lower-connected, then `q(σ_x → σ_y) = 0`. -/
theorem longTimeAvgTransitionProbOf_eq_zero_of_not_lowerConnected
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    {σ_x σ_y : K.RealizationCell n} (h : ¬ LowerConnected K n σ_x σ_y) :
    longTimeAvgTransitionProbOf K n enum σ_x σ_y = 0 := by
  rw [longTimeAvgTransitionProbOf_def,
    show finiteTimeAvgTransitionProbOf K n enum σ_x σ_y = fun _ ↦ 0 from
      funext (finiteTimeAvgTransitionProbOf_eq_zero_of_not_lowerConnected K n enum h)]
  exact tendsto_const_nhds.limUnder_eq

/-- If `m_n > 0` and `σ_x, σ_y` are not `n`-lower-connected, then the quantum walk community
criterion rejects `σ_y` from the community of `σ_x`. -/
theorem not_inQuantumWalkCommunity_of_not_lowerConnected
    (enum : ∀ σ : K.RealizationCell n, Fin (lowerNeighborhood K n σ).card ≃ LowerNeighbor K n σ)
    (hm : 0 < totalLowerDegree K n) {σ_x σ_y : K.RealizationCell n}
    (h : ¬ LowerConnected K n σ_x σ_y) : ¬ inQuantumWalkCommunityOf K n enum σ_x σ_y := by
  have hpos : 0 < ((totalLowerDegree K n : ℝ))⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hm)
  rw [inQuantumWalkCommunityOf_def,
    longTimeAvgTransitionProbOf_eq_zero_of_not_lowerConnected K n enum h]
  exact not_lt.mpr hpos.le

end WalkMatrixBound

end ErrorBoundAndCommunityDetection

end Papers.arxiv_2401_00699
