module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.ExistenceCompactness

import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Reparametrized PDE Limit System for the Rothe Scheme (`arXiv:2406.18793`)

Uniform convergence of the third spatial derivative interpolant `linInterp S N (∂_x³ U_k)` and
existence of the continuous limit tuple `(w₀, w₁, w₂, w₃, w_t)` solving the integral and pointwise
reparametrized three-BC HNLS system on `[0, 1] × [0, S]`, verified under standard Lean axioms.

## Main declarations

* `rothe_reparam_limit_system`: subsequence convergence of the semi-implicit Rothe interpolants to
  a continuous limit tuple satisfying the integral derivative identities, boundary and initial
  conditions, uniform `C_U * B₀` bounds, and the pointwise reparametrized HNLS equation.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section LimitSystem

private lemma rothe_limit_w3_tendsto {α₀ β₀ γ χ T Mγ ML Mη C_U C_D C_W B₀ Mγ_L Mη_L ML_L : ℝ}
    {α β : ℝ → ℝ} {u₀ : ℝ → ℂ} {N₀ : ℕ} {φ : ℕ → ℕ} {w₀ w₁ w₂ w_t : ℝ → ℝ → ℂ}
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α)
    (hβ : ContDiff ℝ 3 β) (hMγ0 : 0 ≤ Mγ) (hML0 : 0 ≤ ML) (hMη0 : 0 ≤ Mη)
    (hCU0 : 0 ≤ C_U) (hCD0 : 0 ≤ C_D) (hB₀ : 0 ≤ B₀) (hN₀ : 0 < N₀)
    (hMγL0 : 0 ≤ Mγ_L) (hMηL0 : 0 ≤ Mη_L) (hMLL0 : 0 ≤ ML_L) (hφ : StrictMono φ)
    (hu₀ : ContDiff ℝ 6 u₀)
    (hbd_all : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |reparamGamma α β γ T s| ≤ Mγ ∧ |reparamEta α β T s| ≤ Mη ∧
        ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML)
    (hγ_L : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamGamma α β γ T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mγ_L)
    (hη_L : ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamEta α β T) (Icc 0 (reparamHorizon α β T)) s| ≤ Mη_L)
    (hL_L : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 (reparamHorizon α β T),
      |derivWithin (reparamL α β T x) (Icc 0 (reparamHorizon α β T)) s| ≤ ML_L)
    (hsmall : ∀ n, (reparamHorizon α β T / (n + N₀ : ℕ)) * rotheThreshold χ Mγ ML ≤ 1 / 2)
    (hU_bd : ∀ n k, k ≤ n + N₀ →
      (∀ x ∈ Icc 0 1, ‖rotheU α β γ χ T u₀ (n + N₀) k x‖ ≤ C_U * B₀) ∧
      (∀ x ∈ Icc 0 1, ‖deriv (rotheU α β γ χ T u₀ (n + N₀) k) x‖ ≤ C_U * B₀) ∧
      (∀ x ∈ Icc 0 1, ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ (n + N₀) k) x‖ ≤ C_U * B₀))
    (hU_grid : ∀ n k₁ k₂, k₁ ≤ k₂ → k₂ ≤ n + N₀ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖rotheU α β γ χ T u₀ (n + N₀) k₂ x - rotheU α β γ χ T u₀ (n + N₀) k₁ x‖ ≤
        (C_D * B₀ * √(reparamHorizon α β T)) *
          √(((k₂ - k₁ : ℕ) : ℝ) * (reparamHorizon α β T / (n + N₀ : ℕ))) ∧
      ‖deriv (rotheU α β γ χ T u₀ (n + N₀) k₂) x -
          deriv (rotheU α β γ χ T u₀ (n + N₀) k₁) x‖ ≤
        (C_D * B₀ * √(reparamHorizon α β T)) *
          √(((k₂ - k₁ : ℕ) : ℝ) * (reparamHorizon α β T / (n + N₀ : ℕ))) ∧
      ‖iteratedDeriv 2 (rotheU α β γ χ T u₀ (n + N₀) k₂) x -
          iteratedDeriv 2 (rotheU α β γ χ T u₀ (n + N₀) k₁) x‖ ≤
        (C_D * B₀ * √(reparamHorizon α β T)) *
          √(((k₂ - k₁ : ℕ) : ℝ) * (reparamHorizon α β T / (n + N₀ : ℕ))))
    (hD_grid : ∀ n k₁ k₂, k₁ ≤ k₂ → k₂ ≤ n + N₀ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖rotheD α β γ χ T u₀ (n + N₀) k₂ x - rotheD α β γ χ T u₀ (n + N₀) k₁ x‖ ≤
        (√(C_W ^ 2 * reparamHorizon α β T + 4 * C_W * C_D) * B₀) *
          √(((k₂ - k₁ : ℕ) : ℝ) * (reparamHorizon α β T / (n + N₀ : ℕ))))
    (hw0c : ContinuousOn (Function.uncurry w₀) (Icc 0 1 ×ˢ Icc 0 (reparamHorizon α β T)))
    (hw1c : ContinuousOn (Function.uncurry w₁) (Icc 0 1 ×ˢ Icc 0 (reparamHorizon α β T)))
    (hw2c : ContinuousOn (Function.uncurry w₂) (Icc 0 1 ×ˢ Icc 0 (reparamHorizon α β T)))
    (hwtc : ContinuousOn (Function.uncurry w_t) (Icc 0 1 ×ˢ Icc 0 (reparamHorizon α β T)))
    (hw_bd : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 (reparamHorizon α β T),
      ‖w₀ x s‖ ≤ C_U * B₀ ∧ ‖w₁ x s‖ ≤ C_U * B₀ ∧ ‖w₂ x s‖ ≤ C_U * B₀)
    (hlim : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 (reparamHorizon α β T),
      ‖linInterp (reparamHorizon α β T) (φ m + N₀)
          (rotheU α β γ χ T u₀ (φ m + N₀)) x s - w₀ x s‖ < ε ∧
      ‖linInterp (reparamHorizon α β T) (φ m + N₀)
          (fun k ↦ deriv (rotheU α β γ χ T u₀ (φ m + N₀) k)) x s - w₁ x s‖ < ε ∧
      ‖linInterp (reparamHorizon α β T) (φ m + N₀)
          (fun k ↦ iteratedDeriv 2 (rotheU α β γ χ T u₀ (φ m + N₀) k)) x s - w₂ x s‖ < ε ∧
      ‖linInterp (reparamHorizon α β T) (φ m + N₀)
          (rotheD α β γ χ T u₀ (φ m + N₀)) x s - w_t x s‖ < ε) :
    let S := reparamHorizon α β T
    let w₃ : ℝ → ℝ → ℂ := fun x s ↦ -(Complex.I * (χ : ℂ))⁻¹ *
      (Complex.I * w_t x s + (reparamGamma α β γ T s : ℂ) * w₂ x s +
        Complex.I * (reparamL α β T x s : ℂ) * w₁ x s -
        (reparamEta α β T s : ℂ) * ((‖w₀ x s‖ ^ 2 : ℝ) : ℂ) * w₀ x s)
    ContinuousOn (Function.uncurry w₃) (Icc 0 1 ×ˢ Icc 0 S) ∧
    ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc 0 S,
      ‖linInterp S (φ m + N₀) (fun k ↦ iteratedDeriv 3 (rotheU α β γ χ T u₀ (φ m + N₀) k))
        x s - w₃ x s‖ < ε := by
  intro S w₃
  have hS := reparamHorizon_pos hT hw hα hβ
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦
    ⟨(hbd_all s hs).1, (hbd_all s hs).2.2⟩
  have hrect : MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Icc 0 1 ×ˢ Icc 0 S) (Icc 0 S) := fun _ p ↦ p.2
  have hγc : ContinuousOn (fun p : ℝ × ℝ ↦ (reparamGamma α β γ T p.2 : ℂ))
      (Icc 0 1 ×ˢ Icc 0 S) := Complex.continuous_ofReal.comp_continuousOn
    (((contDiffOn_reparamGamma hT.le hw hα hβ γ).continuousOn).comp continuousOn_snd hrect)
  have hηc : ContinuousOn (fun p : ℝ × ℝ ↦ (reparamEta α β T p.2 : ℂ)) (Icc 0 1 ×ˢ Icc 0 S) :=
    Complex.continuous_ofReal.comp_continuousOn
      (((contDiffOn_reparamEta hT.le hw hα hβ).continuousOn).comp continuousOn_snd hrect)
  have hLc : ContinuousOn (fun p : ℝ × ℝ ↦ (reparamL α β T p.1 p.2 : ℂ))
      (Icc 0 1 ×ˢ Icc 0 S) := by
    have hA := ((contDiffOn_invReparamTime hT.le hw hα hβ).continuousOn).comp continuousOn_snd hrect
    have hw3 := ((hβ.continuous.continuousOn.comp hA (fun p hp ↦
      mapsTo_invReparamTime_Icc hT.le hw hα hβ hp.2)).sub (hα.continuous.continuousOn.comp hA
        (fun p hp ↦ mapsTo_invReparamTime_Icc hT.le hw hα hβ hp.2))).pow 3
    have hα' : ContDiff ℝ 2 (deriv α) := (hα : ContDiff ℝ (2 + 1) α).deriv'
    have hβ' : ContDiff ℝ 2 (deriv β) := (hβ : ContDiff ℝ (2 + 1) β).deriv'
    have hL1 := continuousOn_coeffL (s := Icc 0 T) hα.continuous.continuousOn
      hβ.continuous.continuousOn hα'.continuous.continuousOn hβ'.continuous.continuousOn
      fun τ hτ ↦ hw.sub_ne_zero hτ.1
    have hmap : MapsTo (fun p : ℝ × ℝ ↦ (p.1, invReparamTime α β T p.2))
        (Icc 0 1 ×ˢ Icc 0 S) (univ ×ˢ Icc 0 T) := fun p hp ↦
      ⟨trivial, mapsTo_invReparamTime_Icc hT.le hw hα hβ hp.2⟩
    exact Complex.continuous_ofReal.comp_continuousOn
      ((hw3.mul (hL1.comp (continuousOn_fst.prodMk hA) hmap)).congr fun p _ ↦ by
        simp only [reparamL_apply, Function.comp_apply, Function.uncurry_apply_pair,
          Pi.sub_apply, Pi.pow_apply, Pi.mul_apply])
  have hw3c : ContinuousOn (Function.uncurry w₃) (Icc 0 1 ×ˢ Icc 0 S) :=
    continuousOn_const.mul ((((continuousOn_const.mul hwtc).add (hγc.mul hw2c)).add
      ((continuousOn_const.mul hLc).mul hw1c)).sub
      ((hηc.mul (Complex.continuous_ofReal.comp_continuousOn (hw0c.norm.pow 2))).mul hw0c))
  refine ⟨hw3c, fun ε hε ↦ ?_⟩
  let M_Ut := C_D * B₀ * √S; let M_Dt := √(C_W ^ 2 * S + 4 * C_W * C_D) * B₀
  have hMt_U : 0 ≤ M_Ut := by positivity
  have hMt_D : 0 ≤ M_Dt := by positivity
  let cinv := ‖-(Complex.I * (χ : ℂ))⁻¹‖
  let C_τ := (Mγ_L + ML_L) * (C_U * B₀) + Mη_L * (C_U * B₀) ^ 3
  let C_sq := 3 * M_Dt + (Mγ + ML + 3 * Mη * (C_U * B₀) ^ 2) * (3 * M_Ut) +
    2 * Mη * (C_U * B₀) ^ 2 * M_Ut
  let C_δ := 1 + Mγ + ML + 3 * Mη * (C_U * B₀) ^ 2
  let δ := ε / (2 * (cinv * C_δ + 1))
  obtain ⟨M₁, hM₁⟩ := hlim δ (by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_subseq_inv_sqrt_lt hφ hN₀ hS
    (show 0 ≤ cinv * C_τ by positivity) (show 0 ≤ cinv * C_sq by positivity) (half_pos hε)
  refine ⟨max M₁ M₂, fun m hm x hx s hs ↦ ?_⟩
  let n := φ m; let N := n + N₀; let τ := S / N
  have hN : 0 < N := by omega
  have hτ : 0 < τ := div_pos hS (Nat.cast_pos.2 hN)
  obtain ⟨j, hjN, hmem⟩ := exists_grid_interval_mem hS hN hs
  obtain ⟨hθ0, hθ1, hw3_eq⟩ := linInterp_interval hS hN hjN
    (fun k ↦ iteratedDeriv 3 (rotheU α β γ χ T u₀ N k)) x hmem
  let θ := s / τ - j
  obtain ⟨hw0_bd, hw1_bd, hw2_bd⟩ := hw_bd x hx s hs
  obtain ⟨hγs_bd, hηs_bd, hLs_bd⟩ := hbd_all s hs
  have hδ_lim := hM₁ m (le_trans (le_max_left _ _) hm) x hx s hs
  have hk_diff : ∀ k ∈ ({j, j + 1} : Finset ℕ),
      ‖iteratedDeriv 3 (rotheU α β γ χ T u₀ N k) x - w₃ x s‖ ≤
        cinv * C_τ * τ + cinv * C_sq * √τ + cinv * C_δ * δ := fun k hk_mem ↦ by
    have hkN : k ≤ N := by
      rcases Finset.mem_insert.1 hk_mem with rfl | hk1
      · exact hjN.le
      · rw [Finset.mem_singleton.1 hk1]; exact hjN
    let sk := gridTime S N k
    have hsk_mem : sk ∈ Icc 0 S := gridTime_mem hS.le N k
    have hsk_s : |sk - s| ≤ τ := by
      have hsk_eq : sk = (k : ℝ) * τ := gridTime_eq_mul hS.le hN hkN
      have hk_int : sk ∈ Icc ((j : ℝ) * τ) (((j + 1 : ℕ) : ℝ) * τ) := by
        rw [hsk_eq]
        rcases Finset.mem_insert.1 hk_mem with rfl | hk1
        · exact left_mem_Icc.2 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ.le)
        · rw [Finset.mem_singleton.1 hk1]
          exact right_mem_Icc.2 (mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ.le)
      rw [abs_le]; constructor <;>
        linarith [hk_int.1, hk_int.2, hmem.1, hmem.2,
          show ((j + 1 : ℕ) : ℝ) * τ = (j : ℝ) * τ + τ by push_cast; ring]
    have hpde := rotheD_eq_pde hT hχ hN hw hα hβ hu₀ hMγ0 hML0 hbd_UL (hsmall n) k hx
    have hχ0 : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hχ.ne'
    have hχc : Complex.I * (χ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hχ0
    have hk_eq : iteratedDeriv 3 (rotheU α β γ χ T u₀ N k) x = -(Complex.I * (χ : ℂ))⁻¹ *
        (Complex.I * rotheD α β γ χ T u₀ N k x +
          (reparamGamma α β γ T sk : ℂ) * iteratedDeriv 2 (rotheU α β γ χ T u₀ N k) x +
          Complex.I * (reparamL α β T x sk : ℂ) * deriv (rotheU α β γ χ T u₀ N k) x -
          (reparamEta α β T sk : ℂ) * ((‖rotheV α β γ χ T u₀ N k x‖ ^ 2 : ℝ) : ℂ) *
            rotheU α β γ χ T u₀ N k x) := by
      dsimp only at hpde ⊢; apply mul_left_cancel₀ hχc
      calc Complex.I * (χ : ℂ) * iteratedDeriv 3 (rotheU α β γ χ T u₀ N k) x
          = -(Complex.I * rotheD α β γ χ T u₀ N k x +
              (reparamGamma α β γ T sk : ℂ) * iteratedDeriv 2 (rotheU α β γ χ T u₀ N k) x +
              Complex.I * (reparamL α β T x sk : ℂ) * deriv (rotheU α β γ χ T u₀ N k) x -
              (reparamEta α β T sk : ℂ) * ((‖rotheV α β γ χ T u₀ N k x‖ ^ 2 : ℝ) : ℂ) *
                rotheU α β γ χ T u₀ N k x) := by linear_combination hpde
        _ = Complex.I * (χ : ℂ) * (-(Complex.I * (χ : ℂ))⁻¹ * _) := by
              field_simp [Complex.I_ne_zero, hχ0]
    have hpt_diff : ∀ (fn : ℕ → ℝ → ℂ) (g : ℝ → ℝ → ℂ) (M_t : ℝ), 0 ≤ M_t →
        (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ N → ‖fn k₂ x - fn k₁ x‖ ≤
          M_t * √(((k₂ - k₁ : ℕ) : ℝ) * (S / N))) →
        ‖linInterp S N fn x s - g x s‖ < δ → ‖fn k x - g x s‖ ≤ 3 * M_t * √τ + δ :=
      fun fn g M_t hMt hfn_h hgn ↦ by
        have h1 : ‖fn k x - linInterp S N fn x s‖ ≤ 3 * M_t * √τ := by
          rw [← linInterp_grid hS hN hkN fn x]
          exact (linInterp_sub_norm_s hS hMt hN hs hsk_mem hfn_h).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsk_s) (by positivity))
        have htri := norm_add_le (fn k x - linInterp S N fn x s) (linInterp S N fn x s - g x s)
        rw [sub_add_sub_cancel] at htri; exact htri.trans (add_le_add h1 hgn.le)
    have hD_df := hpt_diff (rotheD α β γ χ T u₀ N) w_t M_Dt hMt_D
      (fun k₁ k₂ h12 h2N ↦ hD_grid n k₁ k₂ h12 h2N x hx) hδ_lim.2.2.2
    have hU0_df := hpt_diff (rotheU α β γ χ T u₀ N) w₀ M_Ut hMt_U
      (fun k₁ k₂ h12 h2N ↦ (hU_grid n k₁ k₂ h12 h2N x hx).1) hδ_lim.1
    have hU1_df := hpt_diff (fun k ↦ deriv (rotheU α β γ χ T u₀ N k)) w₁ M_Ut hMt_U
      (fun k₁ k₂ h12 h2N ↦ (hU_grid n k₁ k₂ h12 h2N x hx).2.1) hδ_lim.2.1
    have hU2_df := hpt_diff (fun k ↦ iteratedDeriv 2 (rotheU α β γ χ T u₀ N k)) w₂ M_Ut hMt_U
      (fun k₁ k₂ h12 h2N ↦ (hU_grid n k₁ k₂ h12 h2N x hx).2.2) hδ_lim.2.2.1
    have hV_bd : ‖rotheV α β γ χ T u₀ N k x‖ ≤ C_U * B₀ ∧
        ‖rotheV α β γ χ T u₀ N k x - rotheU α β γ χ T u₀ N k x‖ ≤ M_Ut * √τ := by
      cases k with
      | zero =>
        have hbd0 : ‖u₀ x‖ ≤ C_U * B₀ := by
          simpa only [rotheU_zero] using (hU_bd n 0 (Nat.zero_le N)).1 x hx
        rw [rotheV_zero, rotheU_zero, sub_self, norm_zero]; exact ⟨hbd0, by positivity⟩
      | succ k' =>
        rw [rotheV_succ]
        have h1 := (hU_grid n k' (k' + 1) (Nat.le_succ k') hkN x hx).1
        rw [Nat.add_sub_cancel_left, Nat.cast_one, one_mul, norm_sub_rev] at h1
        exact ⟨(hU_bd n k' (by omega)).1 x hx, h1⟩
    have hγ_df : |reparamGamma α β γ T sk - reparamGamma α β γ T s| ≤ Mγ_L * τ :=
      (abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamGamma hT.le hw hα hβ γ).of_le
        (by norm_num)) hγ_L hs hsk_mem).trans (mul_le_mul_of_nonneg_left hsk_s hMγL0)
    have hL_df : |reparamL α β T x sk - reparamL α β T x s| ≤ ML_L * τ :=
      (abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamL_s hT.le hw hα hβ x).of_le
        (by norm_num)) (hL_L x hx) hs hsk_mem).trans (mul_le_mul_of_nonneg_left hsk_s hMLL0)
    have hη_df : |reparamEta α β T sk - reparamEta α β T s| ≤ Mη_L * τ :=
      (abs_sub_le_of_contDiffOn hS ((contDiffOn_reparamEta hT.le hw hα hβ).of_le
        (by norm_num)) hη_L hs hsk_mem).trans (mul_le_mul_of_nonneg_left hsk_s hMηL0)
    have hUk_bd := hU_bd n k hkN
    have hV_w0 : ‖rotheV α β γ χ T u₀ N k x - w₀ x s‖ ≤ M_Ut * √τ + (3 * M_Ut * √τ + δ) := by
      have htri := norm_add_le (rotheV α β γ χ T u₀ N k x - rotheU α β γ χ T u₀ N k x)
        (rotheU α β γ χ T u₀ N k x - w₀ x s)
      rw [sub_add_sub_cancel] at htri; exact htri.trans (add_le_add hV_bd.2 hU0_df)
    have hsq_df : |‖rotheV α β γ χ T u₀ N k x‖ ^ 2 - ‖w₀ x s‖ ^ 2| ≤
        2 * (C_U * B₀) * (M_Ut * √τ + (3 * M_Ut * √τ + δ)) := by
      rw [sq_sub_sq, abs_mul]
      refine mul_le_mul ?_ ((abs_norm_sub_norm_le _ _).trans hV_w0) (abs_nonneg _)
        (by positivity)
      rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      linarith [hV_bd.1, hw0_bd]
    let U0 := rotheU α β γ χ T u₀ N k x; let U1 := deriv (rotheU α β γ χ T u₀ N k) x
    let U2 := iteratedDeriv 2 (rotheU α β γ χ T u₀ N k) x
    let tD := Complex.I * (rotheD α β γ χ T u₀ N k x - w_t x s)
    let tγ := (reparamGamma α β γ T sk : ℂ) * U2 - (reparamGamma α β γ T s : ℂ) * w₂ x s
    let tL := Complex.I * ((reparamL α β T x sk : ℂ) * U1 - (reparamL α β T x s : ℂ) * w₁ x s)
    let tη := (reparamEta α β T sk : ℂ) * ((‖rotheV α β γ χ T u₀ N k x‖ ^ 2 : ℝ) : ℂ) * U0 -
      (reparamEta α β T s : ℂ) * ((‖w₀ x s‖ ^ 2 : ℝ) : ℂ) * w₀ x s
    have htermD : ‖tD‖ ≤ 3 * M_Dt * √τ + δ := by
      dsimp [tD]; rw [norm_mul, Complex.norm_I, one_mul]; exact hD_df
    have htermγ : ‖tγ‖ ≤ Mγ_L * τ * (C_U * B₀) + Mγ * (3 * M_Ut * √τ + δ) := by
      have hre : tγ = ((reparamGamma α β γ T sk - reparamGamma α β γ T s : ℝ) : ℂ) * U2 +
          (reparamGamma α β γ T s : ℂ) * (U2 - w₂ x s) := by dsimp [tγ]; push_cast; ring
      rw [hre]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hγ_df (hUk_bd.2.2 x hx) (norm_nonneg _) (by positivity)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hγs_bd hU2_df (norm_nonneg _) hMγ0
    have htermL : ‖tL‖ ≤ ML_L * τ * (C_U * B₀) + ML * (3 * M_Ut * √τ + δ) := by
      dsimp [tL]; rw [norm_mul, Complex.norm_I, one_mul]
      have hre : (reparamL α β T x sk : ℂ) * U1 - (reparamL α β T x s : ℂ) * w₁ x s =
          ((reparamL α β T x sk - reparamL α β T x s : ℝ) : ℂ) * U1 +
          (reparamL α β T x s : ℂ) * (U1 - w₁ x s) := by push_cast; ring
      rw [hre]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hL_df (hUk_bd.2.1 x hx) (norm_nonneg _) (by positivity)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hLs_bd x hx) hU1_df (norm_nonneg _) hML0
    have htermη : ‖tη‖ ≤ Mη_L * τ * (C_U * B₀) ^ 3 +
        Mη * (2 * (C_U * B₀) ^ 2 * (M_Ut * √τ + (3 * M_Ut * √τ + δ)) +
          (C_U * B₀) ^ 2 * (3 * M_Ut * √τ + δ)) := by
      have hre : tη = ((reparamEta α β T sk - reparamEta α β T s : ℝ) : ℂ) *
            ((‖rotheV α β γ χ T u₀ N k x‖ ^ 2 : ℝ) : ℂ) * U0 +
          (reparamEta α β T s : ℂ) *
            (((‖rotheV α β γ χ T u₀ N k x‖ ^ 2 - ‖w₀ x s‖ ^ 2 : ℝ) : ℂ) * U0 +
              ((‖w₀ x s‖ ^ 2 : ℝ) : ℂ) * (U0 - w₀ x s)) := by dsimp [tη]; push_cast; ring
      rw [hre]; refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖rotheV α β γ χ T u₀ N k x‖)]
        have h1 := mul_le_mul hη_df (pow_le_pow_left₀ (norm_nonneg _) hV_bd.1 2)
          (sq_nonneg _) (by positivity)
        exact (mul_le_mul h1 (hUk_bd.1 x hx) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul hηs_bd ((norm_add_le _ _).trans (add_le_add ?_ ?_))
          (norm_nonneg _) hMη0
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul hsq_df (hUk_bd.1 x hx) (norm_nonneg _) (by positivity)).trans_eq
            (by ring)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hw0_bd 2) hU0_df (norm_nonneg _)
            (sq_nonneg _)
    dsimp only [w₃]; rw [hk_eq, ← mul_sub]
    have hrw : (Complex.I * rotheD α β γ χ T u₀ N k x +
          (reparamGamma α β γ T sk : ℂ) * U2 + Complex.I * (reparamL α β T x sk : ℂ) * U1 -
          (reparamEta α β T sk : ℂ) * ((‖rotheV α β γ χ T u₀ N k x‖ ^ 2 : ℝ) : ℂ) * U0) -
        (Complex.I * w_t x s + (reparamGamma α β γ T s : ℂ) * w₂ x s +
          Complex.I * (reparamL α β T x s : ℂ) * w₁ x s -
          (reparamEta α β T s : ℂ) * ((‖w₀ x s‖ ^ 2 : ℝ) : ℂ) * w₀ x s) = tD + tγ + tL - tη := by
      dsimp [tD, tγ, tL, tη]; ring
    rw [hrw, norm_mul]
    have hdiff_sub : ‖tD + tγ + tL - tη‖ ≤ C_τ * τ + C_sq * √τ + C_δ * δ :=
      ((norm_sub_le (tD + tγ + tL) tη).trans (add_le_add ((norm_add_le (tD + tγ) tL).trans
        (add_le_add ((norm_add_le tD tγ).trans (add_le_add htermD htermγ)) htermL))
        htermη)).trans_eq (by dsimp [C_τ, C_sq, C_δ]; ring)
    exact (mul_le_mul_of_nonneg_left hdiff_sub (norm_nonneg _)).trans_eq (by dsimp [cinv]; ring)
  have hre_interp : linInterp S N (fun k ↦ iteratedDeriv 3 (rotheU α β γ χ T u₀ N k)) x s -
      w₃ x s = ((1 - θ : ℝ) : ℂ) * (iteratedDeriv 3 (rotheU α β γ χ T u₀ N j) x - w₃ x s) +
      (θ : ℂ) * (iteratedDeriv 3 (rotheU α β γ χ T u₀ N (j + 1)) x - w₃ x s) := by
    rw [hw3_eq]; dsimp only [θ, τ]; push_cast; ring
  have h1 := hk_diff j (Finset.mem_insert_self j {j + 1})
  have h2 := hk_diff (j + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self (j + 1)))
  have hle_comb : ‖linInterp S N (fun k ↦ iteratedDeriv 3 (rotheU α β γ χ T u₀ N k)) x s -
      w₃ x s‖ ≤ cinv * C_τ * τ + cinv * C_sq * √τ + cinv * C_δ * δ := by
    rw [hre_interp]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hθ1), abs_of_nonneg hθ0]
    nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ1), mul_le_mul_of_nonneg_left h2 hθ0]
  have hm2 := hM₂ m (le_trans (le_max_right _ _) hm)
  have hδ_lt : cinv * C_δ * δ < ε / 2 := by
    dsimp only [δ]; have hpos : 0 < cinv * C_δ + 1 := by dsimp [cinv, C_δ]; positivity
    calc cinv * C_δ * (ε / (2 * (cinv * C_δ + 1)))
        < (cinv * C_δ + 1) * (ε / (2 * (cinv * C_δ + 1))) :=
          mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = ε / 2 := by field_simp [hpos.ne']
  dsimp only [τ, N, n] at hle_comb; linarith [hle_comb, hm2, hδ_lt]

/-- Subsequence convergence of the semi-implicit Rothe interpolants on `[0, 1] × [0, S]` to a
continuous limit tuple `(w₀, w₁, w₂, w₃, w_t)` satisfying the integral derivative relations,
boundary and initial conditions, uniform `C_U * B₀` bounds, and the pointwise reparametrized
HNLS PDE. -/
theorem rothe_reparam_limit_system {α₀ β₀ γ χ T M₀ : ℝ} {α β : ℝ → ℝ}
    (hT : 0 < T) (hχ : 0 < χ) (hw : IsBoundedMovingWidth α β α₀ β₀)
    (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β) (hM₀ : 0 ≤ M₀) :
    ∃ C_U ≥ 0, ∀ (u₀ : ℝ → ℂ) (B₀ : ℝ),
      ContDiff ℝ 6 u₀ → IsThreeBCCompatible u₀ →
      IsThreeBCCompatible (rotheInitVel α β γ χ u₀) → 0 ≤ B₀ → B₀ ≤ M₀ →
      (∀ j ≤ 6, ∀ x ∈ Icc 0 1, ‖iteratedDeriv j u₀ x‖ ≤ B₀) →
      let S := reparamHorizon α β T
      ∃ w₀ w₁ w₂ w₃ w_t : ℝ → ℝ → ℂ,
        ContinuousOn (Function.uncurry w₀) (Icc 0 1 ×ˢ Icc 0 S) ∧
        ContinuousOn (Function.uncurry w₁) (Icc 0 1 ×ˢ Icc 0 S) ∧
        ContinuousOn (Function.uncurry w₂) (Icc 0 1 ×ˢ Icc 0 S) ∧
        ContinuousOn (Function.uncurry w₃) (Icc 0 1 ×ˢ Icc 0 S) ∧
        ContinuousOn (Function.uncurry w_t) (Icc 0 1 ×ˢ Icc 0 S) ∧
        (∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
          ‖w₀ x s‖ ≤ C_U * B₀ ∧ ‖w₁ x s‖ ≤ C_U * B₀ ∧ ‖w₂ x s‖ ≤ C_U * B₀) ∧
        (∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
          w₀ x s - w₀ 0 s = ∫ y in (0 : ℝ)..x, w₁ y s ∧
          w₁ x s - w₁ 0 s = ∫ y in (0 : ℝ)..x, w₂ y s ∧
          w₂ x s - w₂ 0 s = ∫ y in (0 : ℝ)..x, w₃ y s ∧
          w₀ x s - u₀ x = ∫ u in (0 : ℝ)..s, w_t x u) ∧
        (∀ s ∈ Icc 0 S, w₀ 0 s = 0 ∧ w₀ 1 s = 0 ∧ w₁ 1 s = 0) ∧
        (∀ x ∈ Icc 0 1, w₀ x 0 = u₀ x) ∧
        ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
          Complex.I * w_t x s + Complex.I * (χ : ℂ) * w₃ x s +
            (reparamGamma α β γ T s : ℂ) * w₂ x s +
            Complex.I * (reparamL α β T x s : ℂ) * w₁ x s -
            (reparamEta α β T s : ℂ) * ((‖w₀ x s‖ ^ 2 : ℝ) : ℂ) * w₀ x s = 0 := by
  obtain ⟨N₀, Mγ, ML, Mη, C_U, C_D, C_W, hN₀2, hMγ0, hML0, hMη0, hCU1, hCD1, hCW0,
    hbd_all, hunif⟩ := exists_rotheScheme_uniform_bounds hT hχ hw hα hβ γ M₀ hM₀
  obtain ⟨Mγ_L, hMγL0, hγ_L⟩ := exists_c2_bounds_reparamGamma hT hw hα hβ γ
  obtain ⟨Mη_L, hMηL0, hη_L⟩ := exists_c2_bounds_reparamEta hT hw hα hβ
  obtain ⟨ML_L, hMLL0, hL_L⟩ := exists_c2_bounds_reparamL hT hw hα hβ
  refine ⟨C_U, zero_le_one.trans hCU1, fun u₀ B₀ hu₀ hc0 hc1 hB₀ hBM hbd_u ↦ ?_⟩
  let S := reparamHorizon α β T
  have hS := reparamHorizon_pos hT hw hα hβ
  have hbd_UL : ∀ s ∈ Icc 0 S, |reparamGamma α β γ T s| ≤ Mγ ∧
      ∀ x ∈ Icc 0 1, |reparamL α β T x s| ≤ ML := fun s hs ↦ ⟨(hbd_all s hs).1, (hbd_all s hs).2.2⟩
  have hN_ge : ∀ n, N₀ ≤ n + N₀ := fun n ↦ Nat.le_add_left N₀ n
  have hN_pos : ∀ n, 0 < n + N₀ := fun n ↦ by omega
  let U0fn : ℕ → ℕ → ℝ → ℂ := fun n k x ↦ rotheU α β γ χ T u₀ (n + N₀) k x
  let U1fn : ℕ → ℕ → ℝ → ℂ := fun n k x ↦ deriv (rotheU α β γ χ T u₀ (n + N₀) k) x
  let U2fn : ℕ → ℕ → ℝ → ℂ := fun n k x ↦ iteratedDeriv 2 (rotheU α β γ χ T u₀ (n + N₀) k) x
  let U3fn : ℕ → ℕ → ℝ → ℂ := fun n k x ↦ iteratedDeriv 3 (rotheU α β γ χ T u₀ (n + N₀) k) x
  let D0fn : ℕ → ℕ → ℝ → ℂ := fun n k x ↦ rotheD α β γ χ T u₀ (n + N₀) k x
  let w0n : ℕ → ℝ → ℝ → ℂ := fun n ↦ linInterp S (n + N₀) (U0fn n)
  let w1n : ℕ → ℝ → ℝ → ℂ := fun n ↦ linInterp S (n + N₀) (U1fn n)
  let w2n : ℕ → ℝ → ℝ → ℂ := fun n ↦ linInterp S (n + N₀) (U2fn n)
  let d0n : ℕ → ℝ → ℝ → ℂ := fun n ↦ linInterp S (n + N₀) (D0fn n)
  have hU_reg : ∀ n k,
      ContinuousOn (U0fn n k) (Icc 0 1) ∧ ContinuousOn (U1fn n k) (Icc 0 1) ∧
      ContinuousOn (U2fn n k) (Icc 0 1) ∧ ContinuousOn (U3fn n k) (Icc 0 1) ∧
      ∀ x ∈ Icc 0 1, HasDerivAt (U0fn n k) (U1fn n k x) x ∧
        HasDerivAt (U1fn n k) (U2fn n k x) x ∧ HasDerivAt (U2fn n k) (U3fn n k x) x :=
    fun n k ↦ c3_reg_of_contDiffOn_Ioo (rotheU_contDiffOn hT hχ (hN_pos n) hw hα hβ hu₀
      hMγ0 hML0 hbd_UL (hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).1 k)
  have hD_reg : ∀ n k, ContinuousOn (D0fn n k) (Icc 0 1) := fun n k ↦
    (c3_reg_of_contDiffOn_Ioo (rotheD_contDiffOn hT hχ (hN_pos n) hw hα hβ hu₀ hMγ0 hML0
      hbd_UL (hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).1 k)).1
  let M_Ut := C_D * B₀ * √S; let M_Dt := √(C_W ^ 2 * S + 4 * C_W * C_D) * B₀
  have hMt_U : 0 ≤ M_Ut := by positivity
  have hMt_D : 0 ≤ M_Dt := by positivity
  have hgrid : ∀ n,
      (∀ k ≤ n + N₀, ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1,
        ‖U0fn n k x₂ - U0fn n k x₁‖ ≤ C_U * B₀ * √|x₂ - x₁| ∧
        ‖U1fn n k x₂ - U1fn n k x₁‖ ≤ C_U * B₀ * √|x₂ - x₁| ∧
        ‖U2fn n k x₂ - U2fn n k x₁‖ ≤ C_U * B₀ * √|x₂ - x₁| ∧
        ‖D0fn n k x₂ - D0fn n k x₁‖ ≤ C_D * B₀ * √|x₂ - x₁|) ∧
      (∀ k₁ k₂, k₁ ≤ k₂ → k₂ ≤ n + N₀ → ∀ x ∈ Icc (0 : ℝ) 1,
        ‖U0fn n k₂ x - U0fn n k₁ x‖ ≤ M_Ut * √(((k₂ - k₁ : ℕ) : ℝ) * (S / (n + N₀ : ℕ))) ∧
        ‖U1fn n k₂ x - U1fn n k₁ x‖ ≤ M_Ut * √(((k₂ - k₁ : ℕ) : ℝ) * (S / (n + N₀ : ℕ))) ∧
        ‖U2fn n k₂ x - U2fn n k₁ x‖ ≤ M_Ut * √(((k₂ - k₁ : ℕ) : ℝ) * (S / (n + N₀ : ℕ)))) := fun n ↦
    have hu := hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u
    rotheU_grid_sub_holder hT hχ (hN_pos n) hw hα hβ hMγ0 hML0 (zero_le_one.trans hCU1)
      (zero_le_one.trans hCD1) hB₀ hu₀ hbd_all hu.1 hu.2.1 hu.2.2.1
  have hD_grid : ∀ n k₁ k₂, k₁ ≤ k₂ → k₂ ≤ n + N₀ → ∀ x ∈ Icc (0 : ℝ) 1,
      ‖D0fn n k₂ x - D0fn n k₁ x‖ ≤ M_Dt * √(((k₂ - k₁ : ℕ) : ℝ) * (S / (n + N₀ : ℕ))) :=
    fun n k₁ k₂ h12 h2N x hx ↦
      have hu := hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u
      rotheD_grid_sub_holder hT hχ (hN_pos n) hw hα hβ hMγ0 hML0 (zero_le_one.trans hCD1) hCW0
        hB₀ hu₀ hbd_UL hu.1 (fun k hk ↦ (hu.2.2.1 k hk).2.2.2.2.1) hu.2.2.2 h12 h2N hx
  have hmod : ∀ (f : ℕ → ℕ → ℝ → ℂ) (M_x M_t : ℝ), 0 ≤ M_x → 0 ≤ M_t →
      (∀ n k, k ≤ n + N₀ → ∀ x₁ ∈ Icc (0 : ℝ) 1, ∀ x₂ ∈ Icc (0 : ℝ) 1,
        ‖f n k x₂ - f n k x₁‖ ≤ M_x * √|x₂ - x₁|) →
      (∀ n k₁ k₂, k₁ ≤ k₂ → k₂ ≤ n + N₀ → ∀ x ∈ Icc (0 : ℝ) 1,
        ‖f n k₂ x - f n k₁ x‖ ≤ M_t * √(((k₂ - k₁ : ℕ) : ℝ) * (S / (n + N₀ : ℕ)))) →
      ∀ n x₁ s₁ x₂ s₂, x₁ ∈ Icc 0 1 → s₁ ∈ Icc 0 S → x₂ ∈ Icc 0 1 → s₂ ∈ Icc 0 S →
        ‖linInterp S (n + N₀) (f n) x₁ s₁ - linInterp S (n + N₀) (f n) x₂ s₂‖ ≤
          (M_x + 3 * M_t) * √(dist (x₁, s₁) (x₂, s₂)) :=
    fun f M_x M_t hMx hMt hx_h hs_h n x₁ s₁ x₂ s₂ hx₁ hs₁ hx₂ hs₂ ↦ by
      have h1 := linInterp_sub_norm_x hS (hN_pos n) hs₁
        fun k hk ↦ hx_h n k hk x₂ hx₂ x₁ hx₁
      have h2 := linInterp_sub_norm_s hS hMt (hN_pos n) hs₂ hs₁ (hs_h n · · · · x₂ hx₂)
      have hd1 : |x₁ - x₂| ≤ dist (x₁, s₁) (x₂, s₂) :=
        (Real.dist_eq x₁ x₂).symm.trans_le (le_max_left _ _)
      have hd2 : |s₁ - s₂| ≤ dist (x₁, s₁) (x₂, s₂) :=
        (Real.dist_eq s₁ s₂).symm.trans_le (le_max_right _ _)
      calc ‖linInterp S (n + N₀) (f n) x₁ s₁ - linInterp S (n + N₀) (f n) x₂ s₂‖
          ≤ ‖linInterp S (n + N₀) (f n) x₁ s₁ - linInterp S (n + N₀) (f n) x₂ s₁‖ +
              ‖linInterp S (n + N₀) (f n) x₂ s₁ - linInterp S (n + N₀) (f n) x₂ s₂‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ M_x * √|x₁ - x₂| + 3 * M_t * √|s₁ - s₂| := add_le_add h1 h2
        _ ≤ M_x * √(dist (x₁, s₁) (x₂, s₂)) + 3 * M_t * √(dist (x₁, s₁) (x₂, s₂)) :=
            add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd1) hMx)
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd2) (by positivity))
        _ = (M_x + 3 * M_t) * √(dist (x₁, s₁) (x₂, s₂)) := by ring
  have hb0 : ∀ n x s, x ∈ Icc (0 : ℝ) 1 → s ∈ Icc 0 S → ‖w0n n x s‖ ≤ C_U * B₀ := fun n x s hx hs ↦
    linInterp_norm_le hS (hN_pos n) hs fun k hk ↦
      ((hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).2.1 k hk).1 x hx
  have hb1 : ∀ n x s, x ∈ Icc (0 : ℝ) 1 → s ∈ Icc 0 S → ‖w1n n x s‖ ≤ C_U * B₀ := fun n x s hx hs ↦
    linInterp_norm_le hS (hN_pos n) hs fun k hk ↦
      ((hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).2.1 k hk).2.1 x hx
  have hb2 : ∀ n x s, x ∈ Icc (0 : ℝ) 1 → s ∈ Icc 0 S → ‖w2n n x s‖ ≤ C_U * B₀ := fun n x s hx hs ↦
    linInterp_norm_le hS (hN_pos n) hs fun k hk ↦
      ((hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).2.1 k hk).2.2.1 x hx
  have hbD : ∀ n x s, x ∈ Icc (0 : ℝ) 1 → s ∈ Icc 0 S → ‖d0n n x s‖ ≤ C_D * B₀ := fun n x s hx hs ↦
    linInterp_norm_le hS (hN_pos n) hs fun k hk ↦
      ((hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).2.2.1 k hk).2.1 x hx
  obtain ⟨φ, w₀, w₁, w₂, w_t, hφ, hw0c, hw1c, hw2c, hwtc, hlim⟩ := extract_subseq_four hS
    (fun n ↦ continuousOn_linInterp S (n + N₀) _ fun k _ ↦ (hU_reg n k).1)
    (fun n ↦ continuousOn_linInterp S (n + N₀) _ fun k _ ↦ (hU_reg n k).2.1)
    (fun n ↦ continuousOn_linInterp S (n + N₀) _ fun k _ ↦ (hU_reg n k).2.2.1)
    (fun n ↦ continuousOn_linInterp S (n + N₀) _ fun k _ ↦ hD_reg n k)
    hb0 hb1 hb2 hbD
    (hmod U0fn (C_U * B₀) M_Ut (by positivity) hMt_U
      (fun n k hk x₁ hx₁ x₂ hx₂ ↦ ((hgrid n).1 k hk x₁ hx₁ x₂ hx₂).1)
      (fun n k₁ k₂ h12 h2N x hx ↦ ((hgrid n).2 k₁ k₂ h12 h2N x hx).1))
    (hmod U1fn (C_U * B₀) M_Ut (by positivity) hMt_U
      (fun n k hk x₁ hx₁ x₂ hx₂ ↦ ((hgrid n).1 k hk x₁ hx₁ x₂ hx₂).2.1)
      (fun n k₁ k₂ h12 h2N x hx ↦ ((hgrid n).2 k₁ k₂ h12 h2N x hx).2.1))
    (hmod U2fn (C_U * B₀) M_Ut (by positivity) hMt_U
      (fun n k hk x₁ hx₁ x₂ hx₂ ↦ ((hgrid n).1 k hk x₁ hx₁ x₂ hx₂).2.2.1)
      (fun n k₁ k₂ h12 h2N x hx ↦ ((hgrid n).2 k₁ k₂ h12 h2N x hx).2.2))
    (hmod D0fn (C_D * B₀) M_Dt (by positivity) hMt_D
      (fun n k hk x₁ hx₁ x₂ hx₂ ↦ ((hgrid n).1 k hk x₁ hx₁ x₂ hx₂).2.2.2) hD_grid)
  have hlim_bd : ∀ (fn : ℕ → ℝ → ℝ → ℂ) (g : ℝ → ℝ → ℂ) (R : ℝ),
      (∀ n x s, x ∈ Icc 0 1 → s ∈ Icc 0 S → ‖fn n x s‖ ≤ R) →
      (∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S, ‖fn (φ m) x s - g x s‖ < ε) →
      ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S, ‖g x s‖ ≤ R := fun fn g R hb ht x hx s hs ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      obtain ⟨M, hM⟩ := ht ε hε
      have h1 := norm_sub_le (fn (φ M) x s) (fn (φ M) x s - g x s)
      rw [sub_sub_cancel] at h1
      exact h1.trans (add_le_add (hb (φ M) x s hx hs) (hM M le_rfl x hx s hs).le)
  have hw_bd : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
      ‖w₀ x s‖ ≤ C_U * B₀ ∧ ‖w₁ x s‖ ≤ C_U * B₀ ∧ ‖w₂ x s‖ ≤ C_U * B₀ := fun x hx s hs ↦
    ⟨hlim_bd w0n w₀ (C_U * B₀) hb0 (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε
        ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).1⟩) x hx s hs,
      hlim_bd w1n w₁ (C_U * B₀) hb1 (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε
        ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).2.1⟩) x hx s hs,
      hlim_bd w2n w₂ (C_U * B₀) hb2 (fun ε hε ↦ let ⟨M, hM⟩ := hlim ε hε
        ⟨M, fun m hm y hy r hr ↦ (hM m hm y hy r hr).2.2.1⟩) x hx s hs⟩
  obtain ⟨hw3c, hlim_w3⟩ := rothe_limit_w3_tendsto hT hχ hw hα hβ hMγ0 hML0 hMη0
    (zero_le_one.trans hCU1) (zero_le_one.trans hCD1) hB₀ (by omega : 0 < N₀) hMγL0 hMηL0
    hMLL0 hφ hu₀ hbd_all (fun r hr ↦ (hγ_L r hr).2.1) (fun r hr ↦ (hη_L r hr).2.1)
    (fun x hx r hr ↦ (hL_L x hx r hr).2.1)
    (fun n ↦ (hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).1)
    (fun n k hk ↦ let hu := (hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).2.1 k hk
      ⟨hu.1, hu.2.1, hu.2.2.1⟩)
    (fun n k₁ k₂ h12 h2N x hx ↦ (hgrid n).2 k₁ k₂ h12 h2N x hx) hD_grid hw0c hw1c hw2c hwtc hw_bd
    hlim
  let w₃ : ℝ → ℝ → ℂ := fun x s ↦ -(Complex.I * (χ : ℂ))⁻¹ *
    (Complex.I * w_t x s + (reparamGamma α β γ T s : ℂ) * w₂ x s +
      Complex.I * (reparamL α β T x s : ℂ) * w₁ x s -
      (reparamEta α β T s : ℂ) * ((‖w₀ x s‖ ^ 2 : ℝ) : ℂ) * w₀ x s)
  have hU_bc : ∀ n k, U0fn n k 0 = 0 ∧ U0fn n k 1 = 0 ∧ U1fn n k 1 = 0 := fun n k ↦ by
    cases k with
    | zero => simpa only [U0fn, U1fn, rotheU_zero] using isThreeBCCompatible_iff.1 hc0
    | succ j =>
      have hr := isRotheStepSol_iff.1 (rotheU_isRotheStepSol hT hχ (hN_pos n) hw hα hβ
        hu₀.continuous.continuousOn hMγ0 hML0 hbd_UL
        (hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).1 j)
      exact ⟨hr.2.2.2.2.2.1, hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1⟩
  have hstep_D : ∀ n x, x ∈ Icc 0 1 → ∀ k < n + N₀,
      U0fn n (k + 1) x - U0fn n k x = ((S / (n + N₀ : ℕ) : ℝ) : ℂ) * D0fn n (k + 1) x :=
    fun n x _ k _ ↦ by
      have hτc : ((S / (n + N₀ : ℕ) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (div_pos hS (Nat.cast_pos.2 (hN_pos n))).ne'
      dsimp only [D0fn, U0fn]; rw [rotheD_succ, mul_div_cancel₀ _ hτc]
  obtain ⟨hw_int, hbc_w, hic_w⟩ := rothe_limit_int_bc hS (zero_le_one.trans hCD1) hMt_D hB₀
    (by omega : 0 < N₀) hφ hw1c hw2c hw3c hwtc hU_reg hD_reg
    (fun n x ↦ congrFun (rotheU_zero α β γ χ T u₀ (n + N₀)) x) hU_bc hstep_D
    (fun n k hk x hx ↦ ((hunif (n + N₀) u₀ B₀ (hN_ge n) hu₀ hc0 hc1 hB₀ hBM hbd_u).2.2.1
      k hk).2.1 x hx) hD_grid hlim hlim_w3
  have hpde_w : ∀ x ∈ Icc 0 1, ∀ s ∈ Icc 0 S,
      Complex.I * w_t x s + Complex.I * (χ : ℂ) * w₃ x s +
        (reparamGamma α β γ T s : ℂ) * w₂ x s +
        Complex.I * (reparamL α β T x s : ℂ) * w₁ x s -
        (reparamEta α β T s : ℂ) * ((‖w₀ x s‖ ^ 2 : ℝ) : ℂ) * w₀ x s = 0 := fun x _ s _ ↦ by
    have hχ0 : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hχ.ne'
    dsimp only [w₃]; field_simp [Complex.I_ne_zero, hχ0]; ring
  exact ⟨w₀, w₁, w₂, w₃, w_t, hw0c, hw1c, hw2c, hw3c, hwtc, hw_bd, hw_int, hbc_w, hic_w, hpde_w⟩

end LimitSystem
end Papers.arxiv_2406_18793
