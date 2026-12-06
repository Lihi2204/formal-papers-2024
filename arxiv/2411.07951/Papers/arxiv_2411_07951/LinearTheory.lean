module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.LinearWeakLimit

import PaperLib.Analysis.Sobolev.SharpStability.D1p0Compactness

/-!
# Linear Invertibility Theory for `L_*^⊥` (Proposition `P.linear`)

Unconditional linear lower bound `‖φ‖ + ‖ψ‖ ≤ C ‖L_*^⊥(φ, ψ)‖` and continuous linear equivalence
`L_*^⊥ : X_k × \mathcal{K}_{k,t}^⊥ ≃L[ℝ] X_k × \mathcal{K}_{k,t}^⊥` with uniform inverse bound for
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.exists_norm_le_mul_L1Star`, `L1StarEquiv`, `coeFn_L1StarEquiv`,
  `norm_L1StarEquiv_symm_apply_le`, `opNorm_L1StarEquiv_symm_le`:
  invertibility and inverse norm bound for `L₁* : X_k →L[ℝ] X_k`.
* `exists_beta_norm_le_mul_L2PerpStar`, `L2PerpStarEquivOfBound`, `L2PerpStarEquiv`,
  `coeFn_L2PerpStarEquiv`, `norm_L2PerpStarEquiv_symm_apply_le`, `opNorm_L2PerpStarEquiv_symm_le`:
  uniform lower bound and continuous linear equivalence for `L₂^{⊥,*}`.
* `prop_linear_bound`, `prop_linear_prod_bound`, `LPerpStarEquivOfBound`, `LPerpStarEquiv`,
  `coeFn_LPerpStarEquiv`, `norm_LPerpStarEquiv_symm_apply_le`, `opNorm_LPerpStarEquiv_symm_le`:
  Proposition `\ref{P.linear}` (`‖(φ, ψ)‖ ≤ C ‖L_*^⊥(φ, ψ)‖` and continuous invertibility).

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * Proposition `\ref{P.linear}` (L928–1139): `exists_norm_le_mul_L1Star`,
    `exists_beta_norm_le_mul_L2PerpStar`, `prop_linear_bound`, `prop_linear_prod_bound`,
    `LPerpStarEquiv`, `opNorm_LPerpStarEquiv_symm_le`.

## Formalization Notes

None in this module (uses the repaired projection `\mathcal{K}_{k,t}^⊥` via
`norm_sq_starProjection_Xk_ZktD1p0_ge`; see `SymmetryAndProjections.lean` and `Errata.lean`).
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set TopologicalSpace
open Topology
open scoped ENNReal NNReal RealInnerProductSpace
open scoped Papers.arxiv_2411_07951

namespace Papers.arxiv_2411_07951

/-! ### 1. Step 1 and Invertibility of `L₁* : X_k →L[ℝ] X_k` -/

private lemma eq_zero_of_isLinearizedTalentiKernel_of_mem_Xk {k : ℕ} (hk : 2 ≤ k) {φ : DotH1}
    (hker : Sobolev.IsLinearizedTalentiKernel (by omega : 3 ≤ 3) φ)
    (hXk : φ ∈ Xk k) : φ = 0 := by
  obtain ⟨h2, h3, hrot, hkel⟩ := mem_Xk_iff.mp hXk
  have ht1 := inner_Ztrans_one_eq_zero_of_reflX2 h2
  have ht2 := inner_Ztrans_two_eq_zero_of_reflX3 h3
  have ht0 : ⟪φ, Ztrans_D1p0 0⟫_ℝ = 0 := by
    let θ : ℝ := 2 * Real.pi / (k : ℝ)
    let L := Sobolev.d1p0CompLinearIsometryEquiv (rot θ)
    have hLφ : L φ = φ := hrot
    have hcos_eq : ⟪φ, Ztrans_D1p0 0⟫_ℝ = Real.cos θ * ⟪φ, Ztrans_D1p0 0⟫_ℝ := by
      calc ⟪φ, Ztrans_D1p0 0⟫_ℝ
          = ⟪L φ, L (Ztrans_D1p0 0)⟫_ℝ := (L.inner_map_map φ (Ztrans_D1p0 0)).symm
        _ = ⟪φ, Real.cos θ • Ztrans_D1p0 0 - Real.sin θ • Ztrans_D1p0 1⟫_ℝ := by
            rw [hLφ, d1p0Comp_rot_Ztrans_zero]
        _ = Real.cos θ * ⟪φ, Ztrans_D1p0 0⟫_ℝ - Real.sin θ * ⟪φ, Ztrans_D1p0 1⟫_ℝ := by
            rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right]
        _ = Real.cos θ * ⟪φ, Ztrans_D1p0 0⟫_ℝ := by rw [ht1, mul_zero, sub_zero]
    have hk_real : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
    have hθ_le : θ ≤ Real.pi := by
      dsimp only [θ]
      rw [div_le_iff₀ (by positivity)]
      nlinarith only [hk_real, Real.pi_pos]
    have hcos_lt : Real.cos θ < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le⟩ hθ_pos
    have h1 : (1 - Real.cos θ) * ⟪φ, Ztrans_D1p0 0⟫_ℝ = 0 := by linarith only [hcos_eq]
    exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hcos_lt.ne')
  have h0 : ⟪φ, Z0_D1p0⟫_ℝ = 0 := by
    have hsym : ⟪φ, Z0_D1p0⟫_ℝ = -⟪φ, Z0_D1p0⟫_ℝ := by
      calc ⟪φ, Z0_D1p0⟫_ℝ
          = ⟪Sobolev.kelvinD1p0Equiv 3 (by omega) φ, Z0_D1p0⟫_ℝ := by rw [hkel]
        _ = ⟪φ, Sobolev.kelvinD1p0Equiv 3 (by omega) Z0_D1p0⟫_ℝ :=
            Sobolev.inner_kelvinD1p0Equiv_left 3 (by omega) φ Z0_D1p0
        _ = ⟪φ, -Z0_D1p0⟫_ℝ := by rw [kelvin_Z0_D1p0]
        _ = -⟪φ, Z0_D1p0⟫_ℝ := inner_neg_right φ Z0_D1p0
    linarith only [hsym]
  exact eq_zero_of_isLinearizedTalentiKernel_of_orth hker h0 ht0 ht1 ht2

private lemma exists_unit_seq_L1Star {k : ℕ}
    (hneg : ∀ C > 0, ∃ φ : Xk k, C * ‖L1Star k φ‖ < ‖φ‖) :
    ∃ u : ℕ → Xk k, (∀ n, ‖u n‖ = 1) ∧ Tendsto (fun n ↦ ‖L1Star k (u n)‖) atTop (𝓝 0) := by
  have hunit : ∀ n : ℕ, ∃ u : Xk k, ‖u‖ = 1 ∧ ‖L1Star k u‖ < ((n : ℝ) + 1)⁻¹ := by
    intro n
    obtain ⟨φ, hφ⟩ := hneg ((n : ℝ) + 1) (by positivity)
    have hφ_pos : 0 < ‖φ‖ := lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hφ
    refine ⟨‖φ‖⁻¹ • φ, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le), inv_mul_cancel₀ hφ_pos.ne']
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hφ_pos.le),
        ← div_eq_inv_mul, div_lt_iff₀ hφ_pos, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
      linarith
  obtain ⟨u, hu_norm, hLu_lt⟩ :
      ∃ u : ℕ → Xk k, (∀ n, ‖u n‖ = 1) ∧ (∀ n, ‖L1Star k (u n)‖ < ((n : ℝ) + 1)⁻¹) :=
    ⟨fun n ↦ (hunit n).choose, fun n ↦ (hunit n).choose_spec.1,
      fun n ↦ (hunit n).choose_spec.2⟩
  refine ⟨u, hu_norm, squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ (hLu_lt n).le) ?_⟩
  simpa only [← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat

private lemma isLinearizedTalentiKernel_of_L1Star_tendsto_zero {u : ℕ → DotH1} {φ₀ : DotH1}
    (hL : Tendsto (fun n ↦ ‖L1StarDotH1 (u n)‖) atTop (𝓝 0))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ DotH1 (u n)) atTop (𝓝 (toWeakSpace ℝ DotH1 φ₀))) :
    Sobolev.IsLinearizedTalentiKernel (by omega : 3 ≤ 3) φ₀ := by
  rw [isLinearizedTalentiKernel_iff_forall_inner_eq]
  intro v
  have hlim_v : Tendsto (fun n ↦ ⟪L1StarDotH1 (u n), v⟫_ℝ) atTop (𝓝 0) := by
    have hbd : Tendsto (fun n ↦ ‖L1StarDotH1 (u n)‖ * ‖v‖) atTop (𝓝 0) := by
      simpa only [zero_mul] using hL.mul_const ‖v‖
    refine squeeze_zero_norm (fun n ↦ ?_) hbd
    exact (Real.norm_eq_abs _).trans_le (abs_real_inner_le_norm _ v)
  have h1 : Tendsto (fun n ↦ ⟪L1StarDotH1 (u n), v⟫_ℝ) atTop (𝓝 ⟪L1StarDotH1 φ₀, v⟫_ℝ) := by
    have heq (n : ℕ) : ⟪L1StarDotH1 (u n), v⟫_ℝ = ⟪u n, L1StarDotH1 v⟫_ℝ :=
      L1StarDotH1_isSymmetric (u n) v
    have hsym0 : ⟪L1StarDotH1 φ₀, v⟫_ℝ = ⟪φ₀, L1StarDotH1 v⟫_ℝ := L1StarDotH1_isSymmetric φ₀ v
    simp_rw [heq]; rw [hsym0]
    exact tendsto_inner_of_tendsto_toWeakSpace hweak (L1StarDotH1 v)
  have h0 : ⟪L1StarDotH1 φ₀, v⟫_ℝ = 0 := tendsto_nhds_unique h1 hlim_v
  rw [inner_L1StarDotH1] at h0
  linarith

private lemma contradiction_of_L1Star_weak_zero {u : ℕ → DotH1}
    (hu_norm : ∀ n, ‖u n‖ = 1)
    (hL : Tendsto (fun n ↦ ‖L1StarDotH1 (u n)‖) atTop (𝓝 0))
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ DotH1 (u n)) atTop (𝓝 (toWeakSpace ℝ DotH1 0))) :
    False := by
  have h_pair_lim : Tendsto (fun n ↦ ⟪L1StarDotH1 (u n), u n⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hL
    calc ‖⟪L1StarDotH1 (u n), u n⟫_ℝ‖
        = |⟪L1StarDotH1 (u n), u n⟫_ℝ| := Real.norm_eq_abs _
      _ ≤ ‖L1StarDotH1 (u n)‖ * ‖u n‖ := abs_real_inner_le_norm _ _
      _ = ‖L1StarDotH1 (u n)‖ * 1 := by rw [hu_norm n]
      _ = ‖L1StarDotH1 (u n)‖ := mul_one _
  have h_int_lim : Tendsto
      (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * embVal (u n) x ^ 2) atTop (𝓝 0) :=
    tendsto_integral_U_pow_four_mul_sq_zero (fun n ↦ (hu_norm n).le) hweak
  have h_one_eq (n : ℕ) : (1 : ℝ) =
      ⟪L1StarDotH1 (u n), u n⟫_ℝ +
        5 * ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * embVal (u n) x ^ 2 := by
    have hnorm1 : ‖u n‖ ^ 2 = 1 := by rw [hu_norm n, one_pow]
    rw [← hnorm1, ← real_inner_self_eq_norm_sq, inner_L1StarDotH1]
    have hcongr : ∫ x : EuclideanSpace ℝ (Fin 3),
          U x ^ 4 * embVal (u n) x * embVal (u n) x =
        ∫ x : EuclideanSpace ℝ (Fin 3), U x ^ 4 * embVal (u n) x ^ 2 :=
      integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hcongr]; ring
  have h_lim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have hsum := h_pair_lim.add (h_int_lim.const_mul 5)
    rw [mul_zero, add_zero] at hsum
    exact hsum.congr (fun n ↦ (h_one_eq n).symm)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h_lim1)

/-- Unconditional lower bound `‖φ‖ ≤ C * ‖L₁* φ‖` on `X_k` for all `k ≥ 2`. -/
theorem exists_norm_le_mul_L1Star (k : ℕ) (hk : 2 ≤ k) :
    ∃ C > 0, ∀ φ : Xk k, ‖φ‖ ≤ C * ‖L1Star k φ‖ := by
  by_contra hneg
  push Not at hneg
  obtain ⟨u, hu_norm, hLu_lim⟩ := exists_unit_seq_L1Star hneg
  obtain ⟨φ₀, σ, hσ, hweak⟩ := TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Metric.isBounded_iff_subset_closedBall (0 : DotH1) |>.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff, Submodule.norm_coe (u n), hu_norm n]⟩)
  have hφ₀_Xk : φ₀ ∈ Xk k := mem_Xk_of_tendsto_toWeakSpace hweak fun n ↦ (u (σ n)).prop
  have hLu_sub : Tendsto (fun n ↦ ‖L1StarDotH1 (u (σ n) : DotH1)‖) atTop (𝓝 0) := by
    have heq (n : ℕ) : ‖L1StarDotH1 (u (σ n) : DotH1)‖ = ‖L1Star k (u (σ n))‖ :=
      (congrArg norm (L1Star_apply k (u (σ n)))).symm.trans (Submodule.norm_coe _)
    simp_rw [heq]
    exact hLu_lim.comp hσ.tendsto_atTop
  have hφ₀_ker : Sobolev.IsLinearizedTalentiKernel (by omega : 3 ≤ 3) φ₀ :=
    isLinearizedTalentiKernel_of_L1Star_tendsto_zero hLu_sub hweak
  rw [eq_zero_of_isLinearizedTalentiKernel_of_mem_Xk hk hφ₀_ker hφ₀_Xk] at hweak
  exact contradiction_of_L1Star_weak_zero (fun n ↦ by rw [Submodule.norm_coe, hu_norm (σ n)])
    hLu_sub hweak

/-- Continuous linear equivalence `L₁* : X_k ≃L[ℝ] X_k` for `k ≥ 2`. -/
def L1StarEquiv (k : ℕ) (hk : 2 ≤ k) : Xk k ≃L[ℝ] Xk k :=
  continuousLinearEquiv_of_isSymmetric_of_bound (L1Star k) (L1Star_isSymmetric k)
    (exists_norm_le_mul_L1Star k hk).choose_spec.1
    (exists_norm_le_mul_L1Star k hk).choose_spec.2

/-- Coercion of `L1StarEquiv k hk` agrees with `L1Star k`. -/
@[simp]
theorem coeFn_L1StarEquiv (k : ℕ) (hk : 2 ≤ k) :
    ⇑(L1StarEquiv k hk) = L1Star k := by
  rw [L1StarEquiv, coeFn_continuousLinearEquiv_of_isSymmetric_of_bound]

/-- Inverse norm bound `‖(L1StarEquiv k hk).symm y‖ ≤ C * ‖y‖`. -/
theorem norm_L1StarEquiv_symm_apply_le (k : ℕ) (hk : 2 ≤ k) (y : Xk k) :
    ‖(L1StarEquiv k hk).symm y‖ ≤ (exists_norm_le_mul_L1Star k hk).choose * ‖y‖ :=
  norm_symm_apply_le_of_isSymmetric_of_bound (L1Star k) (L1Star_isSymmetric k)
    (exists_norm_le_mul_L1Star k hk).choose_spec.1
    (exists_norm_le_mul_L1Star k hk).choose_spec.2 y

/-- Operator-norm inverse bound `‖(L1StarEquiv k hk).symm‖ ≤ C`. -/
theorem opNorm_L1StarEquiv_symm_le (k : ℕ) (hk : 2 ≤ k) :
    ‖((L1StarEquiv k hk).symm : Xk k →L[ℝ] Xk k)‖ ≤ (exists_norm_le_mul_L1Star k hk).choose :=
  opNorm_symm_le_of_isSymmetric_of_bound (L1Star k) (L1Star_isSymmetric k)
    (exists_norm_le_mul_L1Star k hk).choose_spec.1
    (exists_norm_le_mul_L1Star k hk).choose_spec.2

/-! ### 2. Step 4 and Invertibility of `L₂^{⊥,*} : \mathcal{K}_{k,t}^⊥ →L[ℝ] \mathcal{K}_{k,t}^⊥` -/

private lemma step4_omega1_V4_tendsto_zero {k : ℕ} (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {β t : ℕ → ℝ} (hβ_lim : Tendsto β atTop atBot)
    (ht_mem : ∀ n, t n ∈ Icc a b) (hβ_lt : ∀ n, β n < -Real.sqrt 2)
    (htδ : ∀ n, t n * deltaBeta (β n) ≤ 1 / 2) {ψ : ℕ → DotH1}
    (hψ_xk : ∀ n, ψ n ∈ Xk k) (hψ_bd : ∀ n, ‖ψ n‖ ≤ 1)
    (hres : ∀ (hd : ∀ n, 0 < t n * deltaBeta (β n)),
      Tendsto (fun n ↦ ∫ y : EuclideanSpace ℝ (Fin 3),
          U y ^ 4 * embVal (rescaleD1p0 (t n * deltaBeta (β n)) (hd n)
            (xi k (t n) (β n) ⟨0, by omega⟩) (ψ n)) y ^ 2)
        atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
        V k (t n) (β n) x ^ 4 * embVal (ψ n) x ^ 2)
      atTop (𝓝 0) := by
  let _ : NeZero k := ⟨by omega⟩
  have h0_fin : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod k).symm
  simp only [h0_fin] at hres
  have hb : 0 < b := ha.trans hab
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let d (n : ℕ) : ℝ := t n * deltaBeta (β n)
  let hd (n : ℕ) : 0 < d n := mul_pos (ha.trans_le (ht_mem n).1) (deltaBeta_pos (hβ_lt n))
  let L (n : ℕ) := rescaleD1p0 (d n) (hd n) (xi k (t n) (β n) 0)
  let ψ_tilde (n : ℕ) : DotH1 := L n (ψ n)
  have hU0_lim : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
      Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x ^ 2) atTop (𝓝 0) := by
    refine (hres hd).congr fun n ↦ ?_
    let ξ₀ := xi k (t n) (β n) 0
    have hψ_ae : embVal (ψ n) =ᵐ[volume]
        fun x ↦ d n ^ (-(1 / 2 : ℝ)) * embVal (ψ_tilde n) ((d n)⁻¹ • (x - ξ₀)) := by
      have h := embVal_rescaleD1p0_symm_ae (hd n) (xi k (t n) (β n) 0) (ψ_tilde n)
      dsimp only [ψ_tilde, L] at h
      rwa [LinearIsometryEquiv.symm_apply_apply] at h
    have hd_pow : (d n ^ (-(1 / 2 : ℝ))) ^ 4 * (d n ^ (-(1 / 2 : ℝ))) ^ 2 = d n ^ (-3 : ℝ) := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hd n).le,
        ← Real.rpow_mul (hd n).le, ← Real.rpow_add (hd n)]
      congr 1; norm_num
    have hcongr : ∫ x, Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x ^ 2 =
        ∫ x, d n ^ (-3 : ℝ) *
          (U ((d n)⁻¹ • (x - ξ₀)) ^ 4 * embVal (ψ_tilde n) ((d n)⁻¹ • (x - ξ₀)) ^ 2) := by
      refine integral_congr_ae (hψ_ae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, Utj_def, bubble_def, mul_pow, mul_pow]
      calc (d n ^ (-(1 / 2 : ℝ))) ^ 4 * U ((d n)⁻¹ • (x - ξ₀)) ^ 4 *
            ((d n ^ (-(1 / 2 : ℝ))) ^ 2 * embVal (ψ_tilde n) ((d n)⁻¹ • (x - ξ₀)) ^ 2)
          = ((d n ^ (-(1 / 2 : ℝ))) ^ 4 * (d n ^ (-(1 / 2 : ℝ))) ^ 2) *
              (U ((d n)⁻¹ • (x - ξ₀)) ^ 4 * embVal (ψ_tilde n) ((d n)⁻¹ • (x - ξ₀)) ^ 2) := by ring
        _ = _ := by rw [hd_pow]
    rw [hcongr, integral_const_mul, TauCeti.integral_comp_inv_smul_sub (hd n) ξ₀
      (fun y ↦ U y ^ 4 * embVal (ψ_tilde n) y ^ 2), ← mul_assoc, ← Real.rpow_add (hd n)]
    norm_num
    rfl
  let S (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
    ∑ j ∈ Finset.univ.erase 0, Utj k (t n) (β n) j x
  obtain ⟨C_pv, hCpv, hpv⟩ := lemma_PremoselliVetois_fixed_k k hk (ν := 0) (γ := 6)
    le_rfl (by norm_num) (by norm_num) ha hab
  let C_S : ℝ := C_pv * (1 + (k : ℝ) ^ (-3 : ℝ))
  have hCS : 0 < C_S := by positivity
  have hS : 0 ≤ TauCeti.sharpSobolevConst 3 2 :=
    (TauCeti.sharpSobolevConst_pos (by norm_num) (by norm_num)).le
  let M_ψ2 : ℝ := TauCeti.sharpSobolevConst 3 2 ^ 2 + 1
  have hMψ2 : 0 < M_ψ2 := by positivity
  have hS_lim : Tendsto (fun n ↦ ∫ x in Omega1 k (t n) (β n),
      S n x ^ 4 * embVal (ψ n) x ^ 2) atTop (𝓝 0) := by
    have hδ_lim : Tendsto (fun n ↦ C_S ^ (2 / 3 : ℝ) * M_ψ2 * deltaBeta (β n) ^ 2)
        atTop (𝓝 0) := by
      have h1 := ((tendsto_deltaBeta_atBot.comp hβ_lim).pow 2).const_mul (C_S ^ (2 / 3 : ℝ) * M_ψ2)
      simpa only [Function.comp_apply, zero_pow (by norm_num : 2 ≠ 0), mul_zero] using h1
    refine squeeze_zero (fun n ↦ setIntegral_nonneg (measurableSet_Omega1 k (t n) (β n))
      fun _ _ ↦ by positivity) (fun n ↦ ?_) hδ_lim
    have ht0 : 0 < t n := ha.trans_le (ht_mem n).1
    have hδ_pos := deltaBeta_pos (hβ_lt n)
    have hS_nn (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ S n x :=
      Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le (hβ_lt n) j x
    have hS_le_V (x : EuclideanSpace ℝ (Fin 3)) : S n x ≤ V k (t n) (β n) x := by
      rw [V_eq_Utj_zero_add_sum]
      exact le_add_of_nonneg_left (Utj_nonneg ht0.le (hβ_lt n) 0 x)
    have hS_meas : Measurable (S n) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_Utj k (t n) (β n) j
    have hS4_int : Integrable (fun x ↦ S n x ^ 4 * embVal (ψ n) x ^ 2) volume := by
      have hV_int : Integrable (fun x ↦ V k (t n) (β n) x ^ 4 * embVal (ψ n) x ^ 2) volume :=
        (integrable_V_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (ψ n)).congr
          (ae_of_all _ fun _ ↦ by dsimp only; ring)
      refine hV_int.mono' (((hS_meas.pow_const 4).aestronglyMeasurable).mul
        ((aestronglyMeasurable_embVal (ψ n)).pow 2)) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hS_nn x) 4) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hS_nn x) (hS_le_V x) 4) (sq_nonneg _)
    have hS6_int : Integrable (fun x ↦ S n x ^ (6 : ℝ)) volume := by
      have hV6_int : Integrable (fun x ↦ V k (t n) (β n) x ^ (6 : ℝ)) volume := by
        have heq : (fun x ↦ V k (t n) (β n) x ^ (6 : ℝ)) =
            fun x ↦ ‖V k (t n) (β n) x‖ ^ ENNReal.toReal 6 :=
          funext fun x ↦ by
            rw [Real.norm_of_nonneg (V_nonneg ht0.le (hβ_lt n) x), ENNReal.toReal_ofNat]
        rw [heq]
        exact (memLp_V (k := k) ht0 (hβ_lt n)).integrable_norm_rpow (by norm_num) (by norm_num)
      refine hV6_int.mono' ((hS_meas.pow_const _).aestronglyMeasurable)
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hS_nn x) _)]
      exact Real.rpow_le_rpow (hS_nn x) (hS_le_V x) (by norm_num)
    have hS6_le : ∫ x in Omega1 k (t n) (β n), S n x ^ (6 : ℝ) ≤
        C_S * deltaBeta (β n) ^ (3 : ℝ) := by
      have h1 := hpv (hβ_lt n) (ht_mem n)
      have heq : ∫ x in Omega1 k (t n) (β n),
            U x ^ ((6 : ℝ) - 0 - 6) * Utj k (t n) (β n) 0 x ^ (0 : ℝ) *
              (∑ j ∈ Finset.univ.erase 0, Utj k (t n) (β n) j x) ^ (6 : ℝ) =
          ∫ x in Omega1 k (t n) (β n), S n x ^ (6 : ℝ) := by
        refine setIntegral_congr_fun (measurableSet_Omega1 k (t n) (β n)) fun x _ ↦ ?_
        simp only [sub_zero, sub_self, Real.rpow_zero, one_mul, S]
      have hf2 : f2 (deltaBeta (β n)) k 0 6 = deltaBeta (β n) ^ (3 : ℝ) * (k : ℝ) ^ (-3 : ℝ) := by
        simp only [f2_def, show (0 : ℝ) < 3 by norm_num, ↓reduceIte]
        norm_num
      rw [heq] at h1
      refine h1.trans_eq ?_
      rw [hf2, show ((0 : ℝ) + 6) / 2 = 3 by norm_num]
      dsimp only [C_S]; ring
    have hS6_enn : (∫⁻ x in Omega1 k (t n) (β n),
          ENNReal.ofReal ((S n x ^ 4) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) ≤
        ENNReal.ofReal (C_S ^ (2 / 3 : ℝ) * deltaBeta (β n) ^ 2) := by
      have hS6_nn : 0 ≤ ∫ x in Omega1 k (t n) (β n), S n x ^ (6 : ℝ) :=
        setIntegral_nonneg (measurableSet_Omega1 k (t n) (β n))
          fun x _ ↦ Real.rpow_nonneg (hS_nn x) _
      have heq_pow : (fun x ↦ ENNReal.ofReal ((S n x ^ 4) ^ (3 / 2 : ℝ))) =
          fun x ↦ ENNReal.ofReal (S n x ^ (6 : ℝ)) := by
        funext x; congr 1
        rw [← Real.rpow_natCast (S n x) 4, ← Real.rpow_mul (hS_nn x)]
        norm_num
      have hreal : (∫ x in Omega1 k (t n) (β n), S n x ^ (6 : ℝ)) ^ (2 / 3 : ℝ) ≤
          C_S ^ (2 / 3 : ℝ) * deltaBeta (β n) ^ 2 := by
        have h1 := Real.rpow_le_rpow hS6_nn hS6_le (by norm_num : (0 : ℝ) ≤ 2 / 3)
        refine h1.trans_eq ?_
        rw [Real.mul_rpow hCS.le (Real.rpow_nonneg hδ_pos.le _), ← Real.rpow_mul hδ_pos.le,
          show (3 : ℝ) * (2 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [heq_pow, ← ofReal_integral_eq_lintegral_ofReal hS6_int.integrableOn
          (ae_of_all _ fun x ↦ Real.rpow_nonneg (hS_nn x) _),
        ENNReal.ofReal_rpow_of_nonneg hS6_nn (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hψ_enn : (∫⁻ x in Omega1 k (t n) (β n),
          ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ) ≤
        ENNReal.ofReal M_ψ2 := by
      have hψ_nn : 0 ≤ ∫ x, |embVal (ψ n) x| ^ (6 : ℝ) :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hreal : (∫ x, |embVal (ψ n) x| ^ (6 : ℝ)) ^ (1 / 3 : ℝ) ≤ M_ψ2 := by
        have h1 := integral_abs_embVal_pow_six_le (ψ n)
        have h2 : ∫ x, |embVal (ψ n) x| ^ (6 : ℝ) ≤ TauCeti.sharpSobolevConst 3 2 ^ (6 : ℝ) :=
          h1.trans (Real.rpow_le_rpow (mul_nonneg hS (norm_nonneg _))
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hψ_bd n) hS) (by norm_num))
        have h3 := Real.rpow_le_rpow hψ_nn h2 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_mul hS, show (6 : ℝ) * (1 / 3 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast] at h3
        exact h3.trans (by dsimp only [M_ψ2]; linarith)
      calc (∫⁻ x in Omega1 k (t n) (β n),
            ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ)
          ≤ (∫⁻ x, ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ) :=
            ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)
        _ = ENNReal.ofReal ((∫ x, |embVal (ψ n) x| ^ (6 : ℝ)) ^ (1 / 3 : ℝ)) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (integrable_embVal_rpow_six (ψ n))
              (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
              ENNReal.ofReal_rpow_of_nonneg hψ_nn (by norm_num)]
        _ ≤ ENNReal.ofReal M_ψ2 := ENNReal.ofReal_le_ofReal hreal
    have hhol := lintegral_ofReal_mul_le_two_thirds_one_third (s := Omega1 k (t n) (β n))
      ((hS_meas.pow_const 4).aemeasurable)
      (continuous_abs.measurable.comp_aemeasurable
        (aestronglyMeasurable_embVal (ψ n)).aemeasurable).restrict
      (fun x ↦ pow_nonneg (hS_nn x) 4) (fun _ ↦ abs_nonneg _)
    have hrhs_nn : 0 ≤ C_S ^ (2 / 3 : ℝ) * M_ψ2 * deltaBeta (β n) ^ 2 := by positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn,
      ofReal_integral_eq_lintegral_ofReal hS4_int.integrableOn (ae_of_all _ fun _ ↦ by positivity)]
    calc ∫⁻ x in Omega1 k (t n) (β n), ENNReal.ofReal (S n x ^ 4 * embVal (ψ n) x ^ 2)
        = ∫⁻ x in Omega1 k (t n) (β n), ENNReal.ofReal (S n x ^ 4 * |embVal (ψ n) x| ^ 2) :=
          lintegral_congr fun x ↦ by rw [sq_abs]
      _ ≤ (∫⁻ x in Omega1 k (t n) (β n),
            ENNReal.ofReal ((S n x ^ 4) ^ (3 / 2 : ℝ))) ^ (2 / 3 : ℝ) *
            (∫⁻ x in Omega1 k (t n) (β n),
              ENNReal.ofReal (|embVal (ψ n) x| ^ (6 : ℝ))) ^ (1 / 3 : ℝ) := hhol
      _ ≤ ENNReal.ofReal (C_S ^ (2 / 3 : ℝ) * deltaBeta (β n) ^ 2) * ENNReal.ofReal M_ψ2 := by
          gcongr
      _ = ENNReal.ofReal (C_S ^ (2 / 3 : ℝ) * M_ψ2 * deltaBeta (β n) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hcomb_lim : Tendsto (fun n ↦ (k : ℝ) * (8 *
      ((∫ x, Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x ^ 2) +
        (∫ x in Omega1 k (t n) (β n), S n x ^ 4 * embVal (ψ n) x ^ 2)))) atTop (𝓝 0) := by
    have h1 := ((hU0_lim.add hS_lim).const_mul 8).const_mul (k : ℝ)
    simpa only [add_zero, mul_zero] using h1
  refine squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ by positivity) (fun n ↦ ?_) hcomb_lim
  have ht0 : 0 < t n := ha.trans_le (ht_mem n).1
  have htδ_lt1 : t n * deltaBeta (β n) < 1 := lt_of_le_of_lt (htδ n) (by norm_num)
  have hrot_ae : ∀ᵐ x ∂volume, embVal (ψ n) (rot (2 * Real.pi / k) x) = embVal (ψ n) x := by
    have he : embVal (Sobolev.d1p0CompLinearIsometryEquiv (rot (2 * Real.pi / k)) (ψ n)) =ᵐ[volume]
        fun x ↦ embVal (ψ n) (rot (2 * Real.pi / k) x) := by
      simpa only [embVal_def, emb6_def] using
        Sobolev.sobolevEmbeddingL_d1p0CompLinearIsometryEquiv_ae (n := 3) (by omega)
          (rot (2 * Real.pi / k)) (ψ n)
    rw [(mem_Xk_iff.mp (hψ_xk n)).2.2.1] at he
    exact he.symm
  rw [integral_V_pow_four_mul_sq_Omega1_symm hk ht0 (hβ_lt n) htδ_lt1
    (aestronglyMeasurable_embVal (ψ n)) hrot_ae]
  refine mul_le_mul_of_nonneg_left ?_ hk0.le
  have hV_int : Integrable (fun x ↦ V k (t n) (β n) x ^ 4 * embVal (ψ n) x ^ 2) volume :=
    (integrable_V_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (ψ n)).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hU0_int : Integrable (fun x ↦ Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x ^ 2) volume :=
    (integrable_Utj0_pow_four_mul_mul (k := k) ht0 (hβ_lt n) (ψ n) (ψ n)).congr
      (ae_of_all _ fun _ ↦ by dsimp only; ring)
  have hS_nn (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ S n x :=
    Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le (hβ_lt n) j x
  have hS_meas : Measurable (S n) :=
    Finset.measurable_sum _ fun j _ ↦ measurable_Utj k (t n) (β n) j
  have hS4_int : Integrable (fun x ↦ S n x ^ 4 * embVal (ψ n) x ^ 2) volume := by
    refine hV_int.mono' (((hS_meas.pow_const 4).aestronglyMeasurable).mul
      ((aestronglyMeasurable_embVal (ψ n)).pow 2)) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hS_nn x) 4) (sq_nonneg _))]
    have hle : S n x ≤ V k (t n) (β n) x := by
      rw [V_eq_Utj_zero_add_sum]
      exact le_add_of_nonneg_left (Utj_nonneg ht0.le (hβ_lt n) 0 x)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hS_nn x) hle 4) (sq_nonneg _)
  have hpt (x : EuclideanSpace ℝ (Fin 3)) :
      V k (t n) (β n) x ^ 4 * embVal (ψ n) x ^ 2 ≤
        8 * (Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x ^ 2 + S n x ^ 4 * embVal (ψ n) x ^ 2) := by
    let u := Utj k (t n) (β n) 0 x
    let s := S n x
    have hid : 8 * (u ^ 4 + s ^ 4) - (u + s) ^ 4 =
        ((u - s) ^ 2) ^ 2 + 6 * (u ^ 2 - s ^ 2) ^ 2 := by ring
    have h4 : (u + s) ^ 4 ≤ 8 * (u ^ 4 + s ^ 4) := by
      linarith [pow_nonneg (sq_nonneg (u - s)) 2, sq_nonneg (u ^ 2 - s ^ 2)]
    rw [V_eq_Utj_zero_add_sum]
    have hmul := mul_le_mul_of_nonneg_right h4 (sq_nonneg (embVal (ψ n) x))
    linarith
  have hmono : ∫ x in Omega1 k (t n) (β n), V k (t n) (β n) x ^ 4 * embVal (ψ n) x ^ 2 ≤
      ∫ x in Omega1 k (t n) (β n),
        8 * (Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x ^ 2 +
          S n x ^ 4 * embVal (ψ n) x ^ 2) :=
    setIntegral_mono_on hV_int.integrableOn ((hU0_int.add hS4_int).const_mul 8).integrableOn
      (measurableSet_Omega1 k (t n) (β n)) fun x _ ↦ hpt x
  have hU0_le : ∫ x in Omega1 k (t n) (β n), Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x ^ 2 ≤
      ∫ x, Utj k (t n) (β n) 0 x ^ 4 * embVal (ψ n) x ^ 2 :=
    setIntegral_le_integral hU0_int (ae_of_all _ fun _ ↦ by positivity)
  rw [integral_const_mul, integral_add hU0_int.integrableOn hS4_int.integrableOn] at hmono
  linarith

private lemma exists_unit_seq_L2PerpStar (k : ℕ) (hk : 2 ≤ k) {a b : ℝ}
    (hneg : ∀ βstar < -Real.sqrt 2, ∀ C > 0, ∃ β ≤ βstar, ∃ t ∈ Icc a b,
      ∃ (ht : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1),
        ∃ ψ : KktPerp k t β, C * ‖L2PerpStar k hk ht hβ htδ ψ‖ < ‖ψ‖) :
    ∃ (β t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (hβ : ∀ n, β n < -Real.sqrt 2)
      (htδ : ∀ n, t n * deltaBeta (β n) ≤ 1) (ψ : (n : ℕ) → KktPerp k (t n) (β n)),
      Tendsto β atTop atBot ∧
      (∀ n, t n ∈ Icc a b) ∧
      (∀ n, ‖ψ n‖ = 1) ∧
      Tendsto (fun n ↦ ‖L2PerpStar k hk (ht n) (hβ n) (htδ n) (ψ n)‖) atTop (𝓝 0) := by
  have hunit : ∀ n : ℕ, ∃ β ≤ -Real.sqrt 2 - ((n : ℝ) + 1), ∃ t ∈ Icc a b,
      ∃ (ht : 0 < t) (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1),
        ∃ ψ : KktPerp k t β, ‖ψ‖ = 1 ∧ ‖L2PerpStar k hk ht hβ htδ ψ‖ < ((n : ℝ) + 1)⁻¹ := by
    intro n
    obtain ⟨β, hβ_le, t, ht_mem, ht, hβ, htδ, ψ_raw, hlt⟩ :=
      hneg (-Real.sqrt 2 - ((n : ℝ) + 1)) (by linarith) ((n : ℝ) + 1) (by positivity)
    have hraw_pos : 0 < ‖ψ_raw‖ :=
      lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) hlt
    refine ⟨β, hβ_le, t, ht_mem, ht, hβ, htδ, ‖ψ_raw‖⁻¹ • ψ_raw, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hraw_pos.le), inv_mul_cancel₀ hraw_pos.ne']
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hraw_pos.le),
        ← div_eq_inv_mul, div_lt_iff₀ hraw_pos, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
      linarith
  let β : ℕ → ℝ := fun n ↦ (hunit n).choose
  let s1 (n : ℕ) := (hunit n).choose_spec
  let t : ℕ → ℝ := fun n ↦ (s1 n).2.choose
  let s2 (n : ℕ) := (s1 n).2.choose_spec
  let ht_pos : ∀ n, 0 < t n := fun n ↦ (s2 n).2.choose
  let s3 (n : ℕ) := (s2 n).2.choose_spec
  let hβ_lt : ∀ n, β n < -Real.sqrt 2 := fun n ↦ (s3 n).choose
  let s4 (n : ℕ) := (s3 n).choose_spec
  let htδ : ∀ n, t n * deltaBeta (β n) ≤ 1 := fun n ↦ (s4 n).choose
  let s5 (n : ℕ) := (s4 n).choose_spec
  let ψ : (n : ℕ) → KktPerp k (t n) (β n) := fun n ↦ (s5 n).choose
  refine ⟨β, t, ht_pos, hβ_lt, htδ, ψ, ?_, fun n ↦ (s2 n).1,
    fun n ↦ (s5 n).choose_spec.1, ?_⟩
  · rw [Filter.tendsto_atBot]
    intro B
    rw [eventually_atTop]
    obtain ⟨N, hN⟩ := exists_nat_gt (-Real.sqrt 2 - B)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith [(s1 n).1]
  · refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (s5 n).choose_spec.2.le) ?_
    simpa only [← one_div] using tendsto_one_div_add_atTop_nhds_zero_nat

/-- Uniform lower bound `‖ψ‖ ≤ C * ‖L₂^{⊥,*} ψ‖` on `\mathcal{K}_{k,t}^⊥` for `t ∈ [a, b]` and
`β ≤ β_*` (`k ≥ 2`). -/
theorem exists_beta_norm_le_mul_L2PerpStar (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∀ {β : ℝ}, β ≤ βstar → ∀ {t : ℝ}, t ∈ Icc a b →
        (ht : 0 < t) → (hβ : β < -Real.sqrt 2) → (htδ : t * deltaBeta β ≤ 1) →
        ∀ ψ : KktPerp k t β, ‖ψ‖ ≤ C * ‖L2PerpStar k hk ht hβ htδ ψ‖ := by
  by_contra hneg
  push Not at hneg
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  obtain ⟨β, t, ht_pos, hβ_lt, htδ, ψ, hβ_lim, ht_mem, hψ_norm, hL2perp_lim⟩ :=
    exists_unit_seq_L2PerpStar k hk hneg
  obtain ⟨β₂, _, C₂, _, hstep2⟩ := step2_L2StarDotH1_norm_le k hk ha hab
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Filter.tendsto_atBot.mp hβ_lim β₂)
  have hL2_lim : Tendsto (fun n ↦ ‖L2StarDotH1 k (t n) (β n) (ψ n : DotH1)‖) atTop (𝓝 0) := by
    have hrhs_lim : Tendsto (fun n ↦
        ‖L2PerpStar k hk (ht_pos n) (hβ_lt n) (htδ n) (ψ n)‖ +
          C₂ * Real.sqrt (deltaBeta (β n))) atTop (𝓝 0) := by
      have h1 := ((tendsto_deltaBeta_atBot.comp hβ_lim).sqrt).const_mul C₂
      simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero, add_zero] using hL2perp_lim.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_atTop.mpr ⟨N₁, fun n hn ↦ ?_⟩)
    have h2 := hstep2 (hN₁ n hn) (ht_mem n) (ht_pos n) (hβ_lt n) (htδ n) (ψ n)
    rwa [hψ_norm n, mul_one] at h2
  let d (n : ℕ) : ℝ := t n * deltaBeta (β n)
  let hd (n : ℕ) : 0 < d n := mul_pos (ht_pos n) (deltaBeta_pos (hβ_lt n))
  let ψ_tilde (n : ℕ) : DotH1 := rescaleD1p0 (d n) (hd n) (xi k (t n) (β n) 0) (ψ n : DotH1)
  have hψt_norm (n : ℕ) : ‖ψ_tilde n‖ = 1 := by
    dsimp only [ψ_tilde]
    rw [LinearIsometryEquiv.norm_map, Submodule.norm_coe, hψ_norm n]
  obtain ⟨ψ₀, σ, hσ, hweak⟩ := TauCeti.D1p0.exists_subseq_tendsto_toWeakSpace
    (by norm_num : (1 : ℝ≥0∞) < 2) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Metric.isBounded_iff_subset_closedBall (0 : DotH1) |>.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩
      rw [mem_closedBall_zero_iff, hψt_norm n]⟩)
  have hd_sub_lim : Tendsto (fun m ↦ t (σ m) * deltaBeta (β (σ m))) atTop (𝓝 0) := by
    have hδ_lim : Tendsto (fun m ↦ b * deltaBeta (β (σ m))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using
        ((tendsto_deltaBeta_atBot.comp hβ_lim).comp hσ.tendsto_atTop).const_mul b
    refine squeeze_zero (fun m ↦ (hd (σ m)).le) (fun m ↦ ?_) hδ_lim
    exact mul_le_mul_of_nonneg_right (ht_mem (σ m)).2 (deltaBeta_pos (hβ_lt (σ m))).le
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hd_sub_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let τ : ℕ → ℕ := fun n ↦ σ (n + N₂)
  have hτ_mono : StrictMono τ := fun i j hij ↦ hσ (by omega)
  have hτ_top : Tendsto τ atTop atTop := hτ_mono.tendsto_atTop
  have hβ_τ : Tendsto (fun n ↦ β (τ n)) atTop atBot := hβ_lim.comp hτ_top
  have htδ_τ : ∀ n, t (τ n) * deltaBeta (β (τ n)) ≤ 1 / 2 := fun n ↦ hN₂ (n + N₂) (by omega)
  have hL2_τ : Tendsto (fun n ↦ ‖L2StarDotH1 k (t (τ n)) (β (τ n)) (ψ (τ n) : DotH1)‖)
      atTop (𝓝 0) := hL2_lim.comp hτ_top
  have hweak_τ : ∀ (hd' : ∀ n, 0 < t (τ n) * deltaBeta (β (τ n))),
      Tendsto (fun n ↦ toWeakSpace ℝ DotH1
        (rescaleD1p0 (t (τ n) * deltaBeta (β (τ n))) (hd' n)
          (xi k (t (τ n)) (β (τ n)) ⟨0, by omega⟩) (ψ (τ n) : DotH1)))
        atTop (𝓝 (toWeakSpace ℝ DotH1 ψ₀)) := fun _ ↦ by
    have h0_fin : (⟨0, by omega⟩ : Fin k) = 0 := Fin.ext (Nat.zero_mod k).symm
    simp only [h0_fin]
    exact hweak.comp (tendsto_add_atTop_nat N₂)
  have hψ₀ : ψ₀ = 0 :=
    step3_rescaled_tendsto_toWeakSpace_zero hk ha hab hβ_τ (fun n ↦ ht_mem (τ n))
      (fun n ↦ hβ_lt (τ n)) htδ_τ (fun n ↦ (ψ (τ n)).prop)
      (fun n ↦ by rw [Submodule.norm_coe, hψ_norm (τ n)]) hL2_τ hweak_τ
  have hU4_τ : Tendsto (fun n ↦ ∫ y : EuclideanSpace ℝ (Fin 3),
      U y ^ 4 * embVal (ψ_tilde (τ n)) y ^ 2) atTop (𝓝 0) := by
    have hw0 := hweak.comp (tendsto_add_atTop_nat N₂)
    rw [hψ₀] at hw0
    exact tendsto_integral_U_pow_four_mul_sq_zero (fun n ↦ (hψt_norm (τ n)).le) hw0
  have hV4_τ : Tendsto (fun n ↦ ∫ x : EuclideanSpace ℝ (Fin 3),
      V k (t (τ n)) (β (τ n)) x ^ 4 * embVal (ψ (τ n) : DotH1) x ^ 2) atTop (𝓝 0) :=
    step4_omega1_V4_tendsto_zero hk ha hab hβ_τ (fun n ↦ ht_mem (τ n))
      (fun n ↦ hβ_lt (τ n)) htδ_τ
      (fun n ↦ KktPerp_le_Xk k (t (τ n)) (β (τ n)) (ψ (τ n)).prop)
      (fun n ↦ by rw [Submodule.norm_coe, hψ_norm (τ n)]) (fun _ ↦ hU4_τ)
  have hpair_τ : Tendsto (fun n ↦
      ⟪L2StarDotH1 k (t (τ n)) (β (τ n)) (ψ (τ n) : DotH1), (ψ (τ n) : DotH1)⟫_ℝ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_) hL2_τ
    calc ‖⟪L2StarDotH1 k (t (τ n)) (β (τ n)) (ψ (τ n) : DotH1), (ψ (τ n) : DotH1)⟫_ℝ‖
        = |⟪L2StarDotH1 k (t (τ n)) (β (τ n)) (ψ (τ n) : DotH1), (ψ (τ n) : DotH1)⟫_ℝ| :=
          Real.norm_eq_abs _
      _ ≤ ‖L2StarDotH1 k (t (τ n)) (β (τ n)) (ψ (τ n) : DotH1)‖ * ‖(ψ (τ n) : DotH1)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖L2StarDotH1 k (t (τ n)) (β (τ n)) (ψ (τ n) : DotH1)‖ := by
          rw [Submodule.norm_coe, hψ_norm (τ n), mul_one]
  have hone_eq (n : ℕ) : (1 : ℝ) =
      ⟪L2StarDotH1 k (t (τ n)) (β (τ n)) (ψ (τ n) : DotH1), (ψ (τ n) : DotH1)⟫_ℝ +
        5 * ∫ x : EuclideanSpace ℝ (Fin 3),
          V k (t (τ n)) (β (τ n)) x ^ 4 * embVal (ψ (τ n) : DotH1) x ^ 2 := by
    have hL2 := inner_L2StarDotH1 (k := k) (t := t (τ n)) (β := β (τ n))
      (ht_pos (τ n)) (hβ_lt (τ n)) (ψ (τ n) : DotH1) (ψ (τ n) : DotH1)
    have hn1 : ⟪(ψ (τ n) : DotH1), (ψ (τ n) : DotH1)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, Submodule.norm_coe, hψ_norm (τ n), one_pow]
    have hcongr : ∫ x, V k (t (τ n)) (β (τ n)) x ^ 4 *
          embVal (ψ (τ n) : DotH1) x * embVal (ψ (τ n) : DotH1) x =
        ∫ x, V k (t (τ n)) (β (τ n)) x ^ 4 * embVal (ψ (τ n) : DotH1) x ^ 2 :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    linarith [hL2, hn1, hcongr]
  have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
    have hsum := hpair_τ.add (hV4_τ.const_mul 5)
    rw [mul_zero, add_zero] at hsum
    exact hsum.congr fun n ↦ (hone_eq n).symm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim1)

/-- Continuous linear equivalence `L₂^{⊥,*} : \mathcal{K}_{k,t}^⊥ ≃L[ℝ] \mathcal{K}_{k,t}^⊥`
from a symmetric bounded-below estimate. -/
def L2PerpStarEquivOfBound {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ ψ : KktPerp k t β, ‖ψ‖ ≤ C * ‖L2PerpStar k hk ht hβ htδ ψ‖) :
    KktPerp k t β ≃L[ℝ] KktPerp k t β :=
  continuousLinearEquiv_of_isSymmetric_of_bound (L2PerpStar k hk ht hβ htδ)
    (L2PerpStar_isSymmetric hk ht hβ htδ) hC hbd

/-- Coercion of `L2PerpStarEquivOfBound` agrees with `L2PerpStar`. -/
@[simp]
theorem coeFn_L2PerpStarEquivOfBound {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ ψ : KktPerp k t β, ‖ψ‖ ≤ C * ‖L2PerpStar k hk ht hβ htδ ψ‖) :
    ⇑(L2PerpStarEquivOfBound hk ht hβ htδ hC hbd) = L2PerpStar k hk ht hβ htδ :=
  coeFn_continuousLinearEquiv_of_isSymmetric_of_bound (L2PerpStar k hk ht hβ htδ)
    (L2PerpStar_isSymmetric hk ht hβ htδ) hC hbd

/-- Continuous linear equivalence `L₂^{⊥,*} : \mathcal{K}_{k,t}^⊥ ≃L[ℝ] \mathcal{K}_{k,t}^⊥`
for `k ≥ 2`, `t ∈ [a, b]`, and `β ≤ β_*`. -/
def L2PerpStarEquiv (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {β : ℝ} (hβ_le : β ≤ (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    KktPerp k t β ≃L[ℝ] KktPerp k t β :=
  L2PerpStarEquivOfBound hk ht hβ htδ
    (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose_spec.1
    ((exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose_spec.2
      hβ_le ht_mem ht hβ htδ)

/-- Coercion of `L2PerpStarEquiv` agrees with `L2PerpStar`. -/
@[simp]
theorem coeFn_L2PerpStarEquiv (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {β : ℝ} (hβ_le : β ≤ (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    ⇑(L2PerpStarEquiv k hk ha hab hβ_le ht_mem ht hβ htδ) = L2PerpStar k hk ht hβ htδ :=
  coeFn_L2PerpStarEquivOfBound hk ht hβ htδ
    (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose_spec.1
    ((exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose_spec.2
      hβ_le ht_mem ht hβ htδ)

/-- Inverse norm bound `‖(L2PerpStarEquiv ...).symm y‖ ≤ C * ‖y‖`. -/
theorem norm_L2PerpStarEquiv_symm_apply_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {β : ℝ} (hβ_le : β ≤ (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) (y : KktPerp k t β) :
    ‖(L2PerpStarEquiv k hk ha hab hβ_le ht_mem ht hβ htδ).symm y‖ ≤
      (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose * ‖y‖ :=
  norm_symm_apply_le_of_isSymmetric_of_bound (L2PerpStar k hk ht hβ htδ)
    (L2PerpStar_isSymmetric hk ht hβ htδ)
    (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose_spec.1
    ((exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose_spec.2
      hβ_le ht_mem ht hβ htδ) y

/-- Operator-norm inverse bound `‖(L2PerpStarEquiv ...).symm‖ ≤ C`. -/
theorem opNorm_L2PerpStarEquiv_symm_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {β : ℝ} (hβ_le : β ≤ (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    ‖((L2PerpStarEquiv k hk ha hab hβ_le ht_mem ht hβ htδ).symm :
        KktPerp k t β →L[ℝ] KktPerp k t β)‖ ≤
      (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose :=
  opNorm_symm_le_of_isSymmetric_of_bound (L2PerpStar k hk ht hβ htδ)
    (L2PerpStar_isSymmetric hk ht hβ htδ)
    (exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose_spec.1
    ((exists_beta_norm_le_mul_L2PerpStar k hk ha hab).choose_spec.2.choose_spec.2
      hβ_le ht_mem ht hβ htδ)

/-! ### 3. Proposition `\ref{P.linear}`: Invertibility of `L_*^⊥` on `X_k × \mathcal{K}_{k,t}^⊥` -/

/-- Proposition `\ref{P.linear}` (`arXiv:2411.07951` L928–934): uniform linear coercivity
`‖φ‖ + ‖ψ‖ ≤ C * (‖L₁* φ‖ + ‖L₂^{⊥,*} ψ‖)` on `X_k × \mathcal{K}_{k,t}^⊥` for `k ≥ 2`,
`t ∈ [a, b]`, and `β ≤ β_*`. -/
theorem prop_linear_bound (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∀ {β : ℝ}, β ≤ βstar → ∀ {t : ℝ}, t ∈ Icc a b →
        (ht : 0 < t) → (hβ : β < -Real.sqrt 2) → (htδ : t * deltaBeta β ≤ 1) →
        ∀ (φ : Xk k) (ψ : KktPerp k t β),
          ‖φ‖ + ‖ψ‖ ≤ C * (‖L1Star k φ‖ + ‖L2PerpStar k hk ht hβ htδ ψ‖) := by
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_norm_le_mul_L1Star k hk
  obtain ⟨βstar, hβstar, C₂, hC₂, hbd₂⟩ := exists_beta_norm_le_mul_L2PerpStar k hk ha hab
  refine ⟨βstar, hβstar, max C₁ C₂, lt_max_of_lt_left hC₁,
    fun {β} hβ_le {t} ht_mem ht hβ htδ φ ψ ↦ ?_⟩
  have h1 : ‖φ‖ ≤ max C₁ C₂ * ‖L1Star k φ‖ :=
    (hbd₁ φ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have h2 : ‖ψ‖ ≤ max C₁ C₂ * ‖L2PerpStar k hk ht hβ htδ ψ‖ :=
    (hbd₂ hβ_le ht_mem ht hβ htδ ψ).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  linarith

private lemma prod_norm_le_of_component_bounds {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {C : ℝ} (hC : 0 ≤ C)
    {x : E × F} {y : E × F} (h1 : ‖x.1‖ ≤ C * ‖y.1‖) (h2 : ‖x.2‖ ≤ C * ‖y.2‖) :
    ‖x‖ ≤ C * ‖y‖ :=
  norm_prod_le_iff.mpr
    ⟨h1.trans (mul_le_mul_of_nonneg_left (norm_fst_le y) hC),
      h2.trans (mul_le_mul_of_nonneg_left (norm_snd_le y) hC)⟩

/-- Product-norm form of Proposition `\ref{P.linear}`: `‖p‖ ≤ C * ‖L_*^⊥ p‖` for
`p : X_k × \mathcal{K}_{k,t}^⊥`. -/
theorem prop_linear_prod_bound (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ βstar < -Real.sqrt 2, ∃ C > 0,
      ∀ {β : ℝ}, β ≤ βstar → ∀ {t : ℝ}, t ∈ Icc a b →
        (ht : 0 < t) → (hβ : β < -Real.sqrt 2) → (htδ : t * deltaBeta β ≤ 1) →
        ∀ p : Xk k × KktPerp k t β, ‖p‖ ≤ C * ‖LPerpStar k hk ht hβ htδ p‖ := by
  obtain ⟨βstar, hβstar, C, hC, hbd⟩ := prop_linear_bound k hk ha hab
  refine ⟨βstar, hβstar, C, hC, fun {β} hβ_le {t} ht_mem ht hβ htδ p ↦ ?_⟩
  have h1 : ‖p.1‖ ≤ C * ‖(LPerpStar k hk ht hβ htδ p).1‖ := by
    have h := hbd hβ_le ht_mem ht hβ htδ p.1 0
    rw [LPerpStar_apply]
    simpa only [norm_zero, add_zero, map_zero] using h
  have h2 : ‖p.2‖ ≤ C * ‖(LPerpStar k hk ht hβ htδ p).2‖ := by
    have h := hbd hβ_le ht_mem ht hβ htδ 0 p.2
    rw [LPerpStar_apply]
    simpa only [norm_zero, zero_add, map_zero] using h
  exact prod_norm_le_of_component_bounds hC.le h1 h2

/-- Continuous linear equivalence
`L_*^⊥ : X_k × \mathcal{K}_{k,t}^⊥ ≃L[ℝ] X_k × \mathcal{K}_{k,t}^⊥` from a coercivity bound. -/
def LPerpStarEquivOfBound {k : ℕ} (hk : 2 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (htδ : t * deltaBeta β ≤ 1) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ (φ : Xk k) (ψ : KktPerp k t β),
      ‖φ‖ + ‖ψ‖ ≤ C * (‖L1Star k φ‖ + ‖L2PerpStar k hk ht hβ htδ ψ‖)) :
    (Xk k × KktPerp k t β) ≃L[ℝ] (Xk k × KktPerp k t β) :=
  (continuousLinearEquiv_of_isSymmetric_of_bound (L1Star k) (L1Star_isSymmetric k) hC
    (fun φ ↦ by simpa only [norm_zero, add_zero, map_zero] using hbd φ 0)).prodCongr
  (L2PerpStarEquivOfBound hk ht hβ htδ hC
    (fun ψ ↦ by simpa only [norm_zero, zero_add, map_zero] using hbd 0 ψ))

/-- Continuous linear equivalence
`L_*^⊥ : X_k × \mathcal{K}_{k,t}^⊥ ≃L[ℝ] X_k × \mathcal{K}_{k,t}^⊥` for `k ≥ 2`, `t ∈ [a, b]`,
and `β ≤ β_*` (Proposition `\ref{P.linear}`). -/
def LPerpStarEquiv (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {β : ℝ} (hβ_le : β ≤ (prop_linear_bound k hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    (Xk k × KktPerp k t β) ≃L[ℝ] (Xk k × KktPerp k t β) :=
  LPerpStarEquivOfBound hk ht hβ htδ
    (prop_linear_bound k hk ha hab).choose_spec.2.choose_spec.1
    ((prop_linear_bound k hk ha hab).choose_spec.2.choose_spec.2 hβ_le ht_mem ht hβ htδ)

/-- Coercion of `LPerpStarEquiv` agrees with `LPerpStar`. -/
@[simp]
theorem coeFn_LPerpStarEquiv (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {β : ℝ} (hβ_le : β ≤ (prop_linear_bound k hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    ⇑(LPerpStarEquiv k hk ha hab hβ_le ht_mem ht hβ htδ) = LPerpStar k hk ht hβ htδ := by
  ext p : 1
  simp only [LPerpStarEquiv, LPerpStarEquivOfBound, L2PerpStarEquivOfBound,
    ContinuousLinearEquiv.prodCongr_apply, coeFn_continuousLinearEquiv_of_isSymmetric_of_bound,
    LPerpStar_apply]

private lemma norm_symm_apply_le_of_prod_bound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T₁ : E →L[ℝ] E) (T₂ : F →L[ℝ] F) (e : (E × F) ≃L[ℝ] (E × F))
    (he : ∀ p : E × F, e p = (T₁ p.1, T₂ p.2)) {C : ℝ} (hC : 0 < C)
    (hbd : ∀ (φ : E) (ψ : F), ‖φ‖ + ‖ψ‖ ≤ C * (‖T₁ φ‖ + ‖T₂ ψ‖)) (q : E × F) :
    ‖e.symm q‖ ≤ C * ‖q‖ := by
  have heq : (T₁ (e.symm q).1, T₂ (e.symm q).2) = q :=
    (he (e.symm q)).symm.trans (e.apply_symm_apply q)
  have hq1 : T₁ (e.symm q).1 = q.1 := congrArg Prod.fst heq
  have hq2 : T₂ (e.symm q).2 = q.2 := congrArg Prod.snd heq
  have h1 : ‖(e.symm q).1‖ ≤ C * ‖q.1‖ := by
    have h := hbd (e.symm q).1 0
    rw [hq1, map_zero, norm_zero, add_zero, add_zero] at h
    exact h
  have h2 : ‖(e.symm q).2‖ ≤ C * ‖q.2‖ := by
    have h := hbd 0 (e.symm q).2
    rw [hq2, map_zero, norm_zero, zero_add, zero_add] at h
    exact h
  exact prod_norm_le_of_component_bounds hC.le h1 h2

/-- Inverse norm bound `‖(LPerpStarEquiv ...).symm q‖ ≤ C * ‖q‖` on `X_k × \mathcal{K}_{k,t}^⊥`. -/
theorem norm_LPerpStarEquiv_symm_apply_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {β : ℝ} (hβ_le : β ≤ (prop_linear_bound k hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) (q : Xk k × KktPerp k t β) :
    ‖(LPerpStarEquiv k hk ha hab hβ_le ht_mem ht hβ htδ).symm q‖ ≤
      (prop_linear_bound k hk ha hab).choose_spec.2.choose * ‖q‖ :=
  norm_symm_apply_le_of_prod_bound (L1Star k) (L2PerpStar k hk ht hβ htδ)
    (LPerpStarEquiv k hk ha hab hβ_le ht_mem ht hβ htδ)
    (fun p ↦ (congrFun (coeFn_LPerpStarEquiv k hk ha hab hβ_le ht_mem ht hβ htδ) p).trans
      (LPerpStar_apply hk ht hβ htδ p))
    (prop_linear_bound k hk ha hab).choose_spec.2.choose_spec.1
    ((prop_linear_bound k hk ha hab).choose_spec.2.choose_spec.2 hβ_le ht_mem ht hβ htδ) q

/-- Operator-norm inverse bound `‖(LPerpStarEquiv ...).symm‖ ≤ C`. -/
theorem opNorm_LPerpStarEquiv_symm_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) {β : ℝ} (hβ_le : β ≤ (prop_linear_bound k hk ha hab).choose)
    {t : ℝ} (ht_mem : t ∈ Icc a b) (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (htδ : t * deltaBeta β ≤ 1) :
    ‖((LPerpStarEquiv k hk ha hab hβ_le ht_mem ht hβ htδ).symm :
        (Xk k × KktPerp k t β) →L[ℝ] (Xk k × KktPerp k t β))‖ ≤
      (prop_linear_bound k hk ha hab).choose_spec.2.choose :=
  ContinuousLinearMap.opNorm_le_bound _
    (prop_linear_bound k hk ha hab).choose_spec.2.choose_spec.1.le
    (norm_LPerpStarEquiv_symm_apply_le k hk ha hab hβ_le ht_mem ht hβ htδ)

end Papers.arxiv_2411_07951
