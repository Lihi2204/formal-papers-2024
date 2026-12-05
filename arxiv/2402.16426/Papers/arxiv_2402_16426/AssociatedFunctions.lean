module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nenad Teofanov, Filip Tomić, Stefan Tutić,
   "Band-limited wavelets beyond Gevrey regularity", arXiv:2402.16426v1,
   https://arxiv.org/abs/2402.16426v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertW
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2402_16426.LambertAndSequences

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Associated Functions $T_{\tau,\sigma}$ and Lambert $W$ Asymptotics (Subsection 2.4)

This module formalizes Subsection 2.4 of Teofanov, Tomić, and Tutić,
*Band-limited wavelets beyond Gevrey regularity* (`arXiv:2402.16426v1`):

1. **Associated function**
   $T_{\tau,\sigma}(k) = \sup_{p \in \mathbb{N}_0} \ln_+ (k^p / M_p^{\tau,\sigma})$
   (eq. (5), `assocFunc`) along with its finiteness (`assocFunc_bddAbove`), monotonicity
   (`assocFunc_monoOn`), and attainment (`exists_eq_exp_assocFunc`, `div_le_exp_assocFunc`,
   `le_mul_exp_neg_assocFunc`).
2. **Lambert $W$ asymptotic comparison profile**
   $T_\sigma(k) = \ln^{\sigma/(\sigma-1)} k / W^{1/(\sigma-1)}(\ln k)$ (eq. (6),
   `lambertAssocFunc`), its monotonicity (`lambertAssocFunc_monoOn`), Proposition 2.2
   (`assocFunc_asymptotic_bounds`), and eq. (8) (`lambertAssocFunc_almost_increasing`).

## Main declarations

* `Papers.arxiv_2402_16426.assocFunc`,
  `Papers.arxiv_2402_16426.assocFunc_bddAbove`,
  `Papers.arxiv_2402_16426.assocFunc_nonneg`,
  `Papers.arxiv_2402_16426.assocFunc_monoOn`,
  `Papers.arxiv_2402_16426.div_le_exp_assocFunc`,
  `Papers.arxiv_2402_16426.le_mul_exp_neg_assocFunc`.
* `Papers.arxiv_2402_16426.lambertAssocFunc`,
  `Papers.arxiv_2402_16426.lambertAssocFunc_monoOn`,
  `Papers.arxiv_2402_16426.assocFunc_asymptotic_bounds`,
  `Papers.arxiv_2402_16426.lambertAssocFunc_almost_increasing`.
-/

public section

noncomputable section

open Real Filter Set
open scoped Topology

namespace Papers.arxiv_2402_16426

/-- The associated function
$T_{\tau,\sigma}(k) = \sup_{p \in \mathbb{N}_0} \ln_+(k^p / M_p^{\tau,\sigma})$
for $k > 0$ (Subsection 2.4, eq. (5)). -/
@[expose] def assocFunc (τ σ k : ℝ) : ℝ :=
  ⨆ p : ℕ, max 0 (Real.log (k ^ p / extendedGevreyM τ σ p))

/-- Definitional unfolding of `assocFunc`. -/
theorem assocFunc_def (τ σ k : ℝ) :
    assocFunc τ σ k = ⨆ p : ℕ, max 0 (Real.log (k ^ p / extendedGevreyM τ σ p)) := rfl

theorem assocFunc_nonneg (τ σ k : ℝ) : 0 ≤ assocFunc τ σ k :=
  Real.iSup_nonneg fun _ ↦ le_max_left 0 _

private lemma assocFunc_term_eq {τ σ k : ℝ} (hk : 0 < k) (p : ℕ) :
    Real.log (k ^ p / extendedGevreyM τ σ p) =
      (p : ℝ) * Real.log k - τ * (p : ℝ) ^ σ * Real.log (p : ℝ) := by
  rw [Real.log_div (pow_pos hk p).ne' (extendedGevreyM_pos τ σ p).ne',
    Real.log_pow, log_extendedGevreyM]

private lemma exists_nat_assocFunc_term_nonpos {τ σ k : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ)
    (hk : 0 < k) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ p : ℕ, N ≤ p → Real.log (k ^ p / extendedGevreyM τ σ p) ≤ 0 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (Real.exp (Real.log k / τ)))
  refine ⟨N, by exact_mod_cast (le_max_left (1 : ℝ) _).trans hN, fun p hp ↦ ?_⟩
  have hp_pos_nat : 1 ≤ p := le_trans (by exact_mod_cast (le_max_left (1 : ℝ) _).trans hN) hp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pos_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp1
  rw [assocFunc_term_eq hk p]
  have hlog_ge : Real.log k / τ ≤ Real.log (p : ℝ) := by
    have h1 : Real.exp (Real.log k / τ) ≤ (p : ℝ) :=
      ((le_max_right (1 : ℝ) _).trans hN).trans (by exact_mod_cast hp)
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h1
  have htau_log : Real.log k ≤ τ * Real.log (p : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_ge hτ.le
    rwa [mul_div_cancel₀ _ hτ.ne'] at h1
  have hp_le_rpow : (p : ℝ) ≤ (p : ℝ) ^ σ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp1 hσ
  have hp_log_nn : 0 ≤ τ * Real.log (p : ℝ) := mul_nonneg hτ.le (Real.log_nonneg hp1)
  have h1 : (p : ℝ) * Real.log k ≤ (p : ℝ) * (τ * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_left htau_log hp_pos.le
  have h2 : (p : ℝ) * (τ * Real.log (p : ℝ)) ≤ (p : ℝ) ^ σ * (τ * Real.log (p : ℝ)) :=
    mul_le_mul_of_nonneg_right hp_le_rpow hp_log_nn
  linarith

theorem assocFunc_bddAbove {τ σ k : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) (hk : 0 < k) :
    BddAbove (range fun p : ℕ ↦ max 0 (Real.log (k ^ p / extendedGevreyM τ σ p))) := by
  obtain ⟨N, _, hN⟩ := exists_nat_assocFunc_term_nonpos hτ hσ hk
  let S : Finset ℝ := (Finset.range (N + 1)).image
    fun p ↦ max 0 (Real.log (k ^ p / extendedGevreyM τ σ p))
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩⟩
  refine ⟨S.max' hS_ne, ?_⟩
  rintro _ ⟨p, rfl⟩
  by_cases hp : p ≤ N
  · exact Finset.le_max' S _ (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr (by omega), rfl⟩)
  · have hzero : max 0 (Real.log (k ^ p / extendedGevreyM τ σ p)) = 0 :=
      max_eq_left (hN p (by omega))
    have h0_mem : (0 : ℝ) ∈ S :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩
    simpa [hzero] using Finset.le_max' S 0 h0_mem

theorem div_le_exp_assocFunc {τ σ k : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) (hk : 0 < k) (p : ℕ) :
    k ^ p / extendedGevreyM τ σ p ≤ Real.exp (assocFunc τ σ k) := by
  have hle : Real.log (k ^ p / extendedGevreyM τ σ p) ≤ assocFunc τ σ k :=
    (le_max_right 0 _).trans (le_ciSup (assocFunc_bddAbove hτ hσ hk) p)
  have hpos : 0 < k ^ p / extendedGevreyM τ σ p :=
    div_pos (pow_pos hk p) (extendedGevreyM_pos τ σ p)
  calc
    k ^ p / extendedGevreyM τ σ p = Real.exp (Real.log (k ^ p / extendedGevreyM τ σ p)) :=
      (Real.exp_log hpos).symm
    _ ≤ Real.exp (assocFunc τ σ k) := Real.exp_le_exp.mpr hle

theorem exp_neg_assocFunc_le {τ σ k : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) (hk : 0 < k) (p : ℕ) :
    Real.exp (-assocFunc τ σ k) ≤ extendedGevreyM τ σ p / k ^ p := by
  rw [Real.exp_neg, ← one_div, ← inv_div (k ^ p) (extendedGevreyM τ σ p), one_div]
  exact inv_anti₀ (div_pos (pow_pos hk p) (extendedGevreyM_pos τ σ p))
    (div_le_exp_assocFunc hτ hσ hk p)

theorem exists_eq_exp_assocFunc {τ σ k : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) (hk : 0 < k) :
    ∃ p : ℕ, Real.exp (assocFunc τ σ k) = k ^ p / extendedGevreyM τ σ p := by
  obtain ⟨N, _, hN⟩ := exists_nat_assocFunc_term_nonpos hτ hσ hk
  let f : ℕ → ℝ := fun p ↦ max 0 (Real.log (k ^ p / extendedGevreyM τ σ p))
  have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨p, hp_mem, hp_max⟩ := Finset.exists_max_image (Finset.range (N + 1)) f hne
  have hassoc_eq : assocFunc τ σ k = f p := by
    refine le_antisymm (ciSup_le fun q ↦ ?_) (le_ciSup (assocFunc_bddAbove hτ hσ hk) p)
    by_cases hq : q ≤ N
    · exact hp_max q (Finset.mem_range.mpr (by omega))
    · have hfq : f q = 0 := max_eq_left (hN q (by omega))
      have hf0 : f 0 = 0 := by simp [f]
      calc
        f q = f 0 := by rw [hfq, hf0]
        _ ≤ f p := hp_max 0 (Finset.mem_range.mpr (by omega))
  by_cases hfp0 : f p = 0
  · refine ⟨0, ?_⟩
    simp [hassoc_eq, hfp0]
  · have hfp_pos : 0 < f p := lt_of_le_of_ne (le_max_left 0 _) (Ne.symm hfp0)
    have hlog_eq : Real.log (k ^ p / extendedGevreyM τ σ p) = f p := by
      rcases max_choice (0 : ℝ) (Real.log (k ^ p / extendedGevreyM τ σ p)) with h0 | h1
      · exfalso; linarith
      · exact h1.symm
    refine ⟨p, ?_⟩
    rw [hassoc_eq, ← hlog_eq, Real.exp_log (div_pos (pow_pos hk p) (extendedGevreyM_pos τ σ p))]

theorem le_mul_exp_neg_assocFunc {τ σ k C x : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) (hk : 0 < k)
    (hx : ∀ p : ℕ, k ^ p * x ≤ C * extendedGevreyM τ σ p) :
    x ≤ C * Real.exp (-assocFunc τ σ k) := by
  obtain ⟨p, hp⟩ := exists_eq_exp_assocFunc hτ hσ hk
  have hk_pos : 0 < k ^ p := pow_pos hk p
  have hM_pos : 0 < extendedGevreyM τ σ p := extendedGevreyM_pos τ σ p
  have hexp : Real.exp (-assocFunc τ σ k) = extendedGevreyM τ σ p / k ^ p := by
    rw [Real.exp_neg, hp, inv_div]
  have h1 : x ≤ C * (extendedGevreyM τ σ p / k ^ p) := by
    have hp_ineq := hx p
    rw [mul_div_assoc', le_div_iff₀ hk_pos]
    linarith
  rwa [← hexp] at h1

theorem assocFunc_monoOn {τ σ : ℝ} (hτ : 0 < τ) (hσ : 1 ≤ σ) :
    MonotoneOn (assocFunc τ σ) (Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hle
  refine ciSup_mono (assocFunc_bddAbove hτ hσ hk₂) fun p ↦ ?_
  refine max_le_max (le_refl 0) ?_
  refine Real.log_le_log (div_pos (pow_pos hk₁ p) (extendedGevreyM_pos τ σ p)) ?_
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hk₁.le hle p)
    (extendedGevreyM_pos τ σ p).le

/-- The Lambert $W$ asymptotic comparison profile
$T_\sigma(k) = \ln^{\sigma/(\sigma-1)} k / W^{1/(\sigma-1)}(\ln k)$ (Proposition 2.2, eq. (6)). -/
@[expose] def lambertAssocFunc (σ k : ℝ) : ℝ :=
  (Real.log k) ^ (σ / (σ - 1)) / (Real.lambertW (Real.log k)) ^ (1 / (σ - 1))

/-- Definitional unfolding of `lambertAssocFunc`. -/
theorem lambertAssocFunc_def (σ k : ℝ) :
    lambertAssocFunc σ k =
      (Real.log k) ^ (σ / (σ - 1)) / (Real.lambertW (Real.log k)) ^ (1 / (σ - 1)) := rfl

theorem lambertAssocFunc_pos {σ k : ℝ} (hk : 1 < k) : 0 < lambertAssocFunc σ k := by
  have hlog : 0 < Real.log k := Real.log_pos hk
  have hW : 0 < Real.lambertW (Real.log k) := Real.lambertW_pos hlog
  rw [lambertAssocFunc_def]
  exact div_pos (Real.rpow_pos_of_pos hlog _) (Real.rpow_pos_of_pos hW _)

private lemma lambert_pivot_formula {τ σ L α : ℝ} (hτ : 0 < τ) (hσ : 1 < σ)
    (hL : 0 < L) (hα : 0 < α) :
    let W := Real.lambertW L
    let u := ((α / τ) * (L / W)) ^ (1 / (σ - 1))
    τ * u ^ (σ - 1) * Real.log u =
      L * (α / (σ - 1)) * (1 + Real.log (α / τ) / W) := by
  intro W u
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hW : 0 < W := Real.lambertW_pos hL
  have hbase : 0 < (α / τ) * (L / W) := by positivity
  have hu_pow : u ^ (σ - 1) = (α / τ) * (L / W) := by
    dsimp only [u]
    rw [← Real.rpow_mul hbase.le, one_div_mul_cancel hσ1.ne', Real.rpow_one]
  have hlog_u : Real.log u = (1 / (σ - 1)) * (Real.log (α / τ) + W) := by
    dsimp only [u]
    rw [Real.log_rpow hbase, Real.log_mul (div_pos hα hτ).ne' (div_pos hL hW).ne',
      Real.log_div hL.ne' hW.ne']
    have hWL : Real.log L - Real.log W = W := by
      linarith [Real.lambertW_add_log_eq_log hL]
    rw [hWL]
  rw [hu_pow, hlog_u]
  field_simp [hτ.ne', hW.ne', hσ1.ne']
  ring

private lemma lambertAssocFunc_eq_mul_pivot {σ k : ℝ} (hσ : 1 < σ) (hk : 1 < k) :
    let L := Real.log k
    let W := Real.lambertW L
    lambertAssocFunc σ k = (L / W) ^ (1 / (σ - 1)) * L := by
  intro L W
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hL : 0 < L := Real.log_pos hk
  have hW : 0 < W := Real.lambertW_pos hL
  rw [lambertAssocFunc_def, Real.div_rpow hL.le hW.le]
  dsimp only [L, W]
  rw [div_mul_eq_mul_div]
  congr 1
  rw [← Real.rpow_add_one hL.ne']
  congr 1
  field_simp [hσ1.ne']
  ring

theorem lambertAssocFunc_monoOn {σ : ℝ} (hσ : 1 < σ) :
    MonotoneOn (lambertAssocFunc σ) (Ioi 1) := by
  intro k₁ hk₁ k₂ hk₂ hle
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  have hk₁_pos : 0 < k₁ := zero_lt_one.trans hk₁
  rw [lambertAssocFunc_eq_mul_pivot hσ hk₁, lambertAssocFunc_eq_mul_pivot hσ hk₂]
  have hL₁_pos : 0 < Real.log k₁ := Real.log_pos hk₁
  have hL₂_pos : 0 < Real.log k₂ := Real.log_pos hk₂
  have hL_le : Real.log k₁ ≤ Real.log k₂ := Real.log_le_log hk₁_pos hle
  have hratio_le : Real.log k₁ / Real.lambertW (Real.log k₁) ≤
      Real.log k₂ / Real.lambertW (Real.log k₂) := by
    have hmono := Real.strictMonoOn_invMulLog.monotoneOn hL₁_pos hL₂_pos hL_le
    simpa only [Real.invMulLog_apply] using hmono
  have hpow_le : (Real.log k₁ / Real.lambertW (Real.log k₁)) ^ (1 / (σ - 1)) ≤
      (Real.log k₂ / Real.lambertW (Real.log k₂)) ^ (1 / (σ - 1)) :=
    Real.rpow_le_rpow (div_nonneg hL₁_pos.le (Real.lambertW_pos hL₁_pos).le) hratio_le
      (one_div_nonneg.mpr hσ1.le)
  exact mul_le_mul hpow_le hL_le hL₁_pos.le
    (Real.rpow_nonneg (div_nonneg hL₂_pos.le (Real.lambertW_pos hL₂_pos).le) _)

/-- Proposition 2.2 (`TeoremaAsocirana`, eq. (7), Subsection 2.4): for $\tau > 0$ and $\sigma > 1$,
there exist constants $A_\sigma, B_\sigma > 0$ (depending only on $\sigma$) and
$\widetilde{A}_{\tau,\sigma}, \widetilde{B}_{\tau,\sigma} > 0$ such that for all sufficiently
large $k > 0$,
$$B_\sigma \tau^{-\frac{1}{\sigma-1}} T_\sigma(k) + \widetilde{B}_{\tau,\sigma}
  \le T_{\tau,\sigma}(k)
  \le A_\sigma \tau^{-\frac{1}{\sigma-1}} T_\sigma(k) + \widetilde{A}_{\tau,\sigma}.$$ -/
theorem assocFunc_asymptotic_bounds {σ : ℝ} (hσ : 1 < σ) :
    ∃ A_σ > 0, ∃ B_σ > 0, ∀ {τ : ℝ}, 0 < τ →
      ∃ A_tilde > 0, ∃ B_tilde > 0, ∃ k₀ > 1, ∀ k : ℝ, k₀ ≤ k →
        B_σ * τ ^ (-(1 / (σ - 1))) * lambertAssocFunc σ k + B_tilde ≤ assocFunc τ σ k ∧
          assocFunc τ σ k ≤ A_σ * τ ^ (-(1 / (σ - 1))) * lambertAssocFunc σ k + A_tilde := by
  have hσ1 : 0 < σ - 1 := sub_pos.mpr hσ
  set α_hi : ℝ := 2 * (σ - 1)
  set α_lo : ℝ := (σ - 1) / 2
  have hα_hi : 0 < α_hi := by positivity
  have hα_lo : 0 < α_lo := by positivity
  set A_σ : ℝ := α_hi ^ (1 / (σ - 1))
  set B_σ : ℝ := (1 / 16 : ℝ) * α_lo ^ (1 / (σ - 1))
  have hA_σ : 0 < A_σ := Real.rpow_pos_of_pos hα_hi _
  have hB_σ : 0 < B_σ := by positivity
  refine ⟨A_σ, hA_σ, B_σ, hB_σ, fun {τ} hτ ↦ ?_⟩
  refine ⟨1, zero_lt_one, 1, zero_lt_one, ?_⟩
  have htend_W : Tendsto (fun k : ℝ ↦ Real.lambertW (Real.log k)) atTop atTop :=
    Real.tendsto_lambertW_atTop.comp Real.tendsto_log_atTop
  have htend_loglog : Tendsto (fun k : ℝ ↦ Real.log (Real.log k)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have htend_ratio : Tendsto (fun k : ℝ ↦ Real.log k / Real.lambertW (Real.log k)) atTop atTop := by
    have hev : ∀ᶠ k : ℝ in atTop,
        Real.log (Real.log k) ≤ Real.log k / Real.lambertW (Real.log k) := by
      filter_upwards [Real.tendsto_log_atTop.eventually (Ici_mem_atTop (Real.exp 1)),
        htend_loglog.eventually (Ici_mem_atTop (6 : ℝ))] with k hk hk6
      have hL : 0 < Real.log k := (Real.exp_pos 1).trans_le hk
      have hW_pos : 0 < Real.lambertW (Real.log k) := Real.lambertW_pos hL
      have hlogL0 : 0 < Real.log (Real.log k) := by linarith
      set t : ℝ := Real.log (Real.log k)
      have hsum := Real.sum_le_exp_of_nonneg hlogL0.le 4
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero, Real.exp_log hL] at hsum
      norm_num [Nat.factorial] at hsum
      have hsq_le : t * t ≤ Real.log k := by nlinarith
      have hW_le : Real.lambertW (Real.log k) ≤ Real.log k / t := by
        rw [le_div_iff₀ hlogL0]
        calc
          Real.lambertW (Real.log k) * t ≤ t * t :=
            mul_le_mul_of_nonneg_right (Real.lambertW_le_log hk) hlogL0.le
          _ ≤ Real.log k := hsq_le
      rw [le_div_iff₀ hW_pos, ← le_div_iff₀' hlogL0]
      exact hW_le
    exact tendsto_atTop_mono' atTop hev htend_loglog
  have hev_all : ∀ᶠ k : ℝ in atTop,
      Real.exp 1 ≤ k ∧
      1 ≤ ((α_lo / τ) * (Real.log k / Real.lambertW (Real.log k))) ^ (1 / (σ - 1)) / 2 ∧
      1 ≤ ((α_hi / τ) * (Real.log k / Real.lambertW (Real.log k))) ^ (1 / (σ - 1)) ∧
      1 / 2 ≤ 1 + Real.log (α_hi / τ) / Real.lambertW (Real.log k) ∧
      1 + Real.log (α_lo / τ) / Real.lambertW (Real.log k) ≤ 3 / 2 ∧
      1 ≤ B_σ * τ ^ (-(1 / (σ - 1))) * lambertAssocFunc σ k := by
    have h1 : ∀ᶠ k : ℝ in atTop, Real.exp 1 ≤ k := eventually_ge_atTop (Real.exp 1)
    have h2 : ∀ᶠ k : ℝ in atTop,
        (2 : ℝ) ^ (σ - 1) * (τ / α_lo) ≤ Real.log k / Real.lambertW (Real.log k) :=
      htend_ratio.eventually (Ici_mem_atTop _)
    have h3 : ∀ᶠ k : ℝ in atTop,
        τ / α_hi ≤ Real.log k / Real.lambertW (Real.log k) :=
      htend_ratio.eventually (Ici_mem_atTop _)
    have h4 : ∀ᶠ k : ℝ in atTop,
        2 * |Real.log (α_hi / τ)| ≤ Real.lambertW (Real.log k) :=
      htend_W.eventually (Ici_mem_atTop _)
    have h5 : ∀ᶠ k : ℝ in atTop,
        2 * |Real.log (α_lo / τ)| ≤ Real.lambertW (Real.log k) :=
      htend_W.eventually (Ici_mem_atTop _)
    have h6 : ∀ᶠ k : ℝ in atTop,
        1 ≤ B_σ * τ ^ (-(1 / (σ - 1))) * lambertAssocFunc σ k := by
      have htend_T : Tendsto (fun k : ℝ ↦ B_σ * τ ^ (-(1 / (σ - 1))) * lambertAssocFunc σ k)
          atTop atTop := by
        refine Tendsto.const_mul_atTop (mul_pos hB_σ (Real.rpow_pos_of_pos hτ _)) ?_
        have heq : ∀ᶠ k : ℝ in atTop,
            (Real.log k / Real.lambertW (Real.log k)) ^ (1 / (σ - 1)) * Real.log k =
              lambertAssocFunc σ k := by
          filter_upwards [eventually_gt_atTop (1 : ℝ)] with k hk
          exact (lambertAssocFunc_eq_mul_pivot hσ hk).symm
        refine ((tendsto_rpow_atTop (one_div_pos.mpr hσ1) |>.comp htend_ratio).atTop_mul_atTop₀
          Real.tendsto_log_atTop).congr' heq
      exact htend_T.eventually (Ici_mem_atTop 1)
    filter_upwards [h1, h2, h3, h4, h5, h6] with k hk1 hk2 hk3 hk4 hk5 hk6
    have hk_gt1 : 1 < k := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hk1
    have hW : 0 < Real.lambertW (Real.log k) := Real.lambertW_pos (Real.log_pos hk_gt1)
    refine ⟨hk1, ?_, ?_, ?_, ?_, hk6⟩
    · have hge2 : (2 : ℝ) ^ (σ - 1) ≤ (α_lo / τ) * (Real.log k / Real.lambertW (Real.log k)) := by
        have h := mul_le_mul_of_nonneg_left hk2 (show 0 ≤ α_lo / τ by positivity)
        have hcancel : (α_lo / τ) * ((2 : ℝ) ^ (σ - 1) * (τ / α_lo)) = (2 : ℝ) ^ (σ - 1) := by
          field_simp [hτ.ne', hα_lo.ne']
        linarith
      have hge2' : (2 : ℝ) ≤ ((α_lo / τ) * (Real.log k / Real.lambertW (Real.log k))) ^
          (1 / (σ - 1)) := by
        calc
          (2 : ℝ) = ((2 : ℝ) ^ (σ - 1)) ^ (1 / (σ - 1)) := by
            rw [← Real.rpow_mul zero_le_two, mul_one_div_cancel hσ1.ne', Real.rpow_one]
          _ ≤ ((α_lo / τ) * (Real.log k / Real.lambertW (Real.log k))) ^ (1 / (σ - 1)) :=
            Real.rpow_le_rpow (by positivity) hge2 (by positivity)
      linarith
    · have hge1 : 1 ≤ (α_hi / τ) * (Real.log k / Real.lambertW (Real.log k)) := by
        have h := mul_le_mul_of_nonneg_left hk3 (show 0 ≤ α_hi / τ by positivity)
        have hcancel : (α_hi / τ) * (τ / α_hi) = 1 := by field_simp [hτ.ne', hα_hi.ne']
        linarith
      exact Real.one_le_rpow hge1 (by positivity)
    · have habs : -Real.lambertW (Real.log k) ≤ 2 * Real.log (α_hi / τ) := by
        linarith [neg_abs_le (Real.log (α_hi / τ))]
      have hdiv : (-1 : ℝ) / 2 ≤ Real.log (α_hi / τ) / Real.lambertW (Real.log k) := by
        rw [div_le_div_iff₀ (by positivity) hW]; linarith
      linarith
    · have habs : 2 * Real.log (α_lo / τ) ≤ Real.lambertW (Real.log k) := by
        linarith [le_abs_self (Real.log (α_lo / τ))]
      have hdiv : Real.log (α_lo / τ) / Real.lambertW (Real.log k) ≤ 1 / 2 := by
        rw [div_le_iff₀ hW]; linarith
      linarith
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_all
  refine ⟨max K₀ (Real.exp 1), lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one)
    (le_max_right K₀ _), fun k hk ↦ ?_⟩
  obtain ⟨hk_e, hu_lo_ge, hu_hi_ge, h_hi_eps, h_lo_eps, h_B_ge1⟩ :=
    hK₀ k ((le_max_left K₀ _).trans hk)
  have hk_gt1 : 1 < k := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hk_e
  have hk_pos : 0 < k := zero_lt_one.trans hk_gt1
  set L : ℝ := Real.log k
  have hL : 0 < L := Real.log_pos hk_gt1
  set W : ℝ := Real.lambertW L
  have hW : 0 < W := Real.lambertW_pos hL
  set u_hi : ℝ := ((α_hi / τ) * (L / W)) ^ (1 / (σ - 1))
  set u_lo : ℝ := ((α_lo / τ) * (L / W)) ^ (1 / (σ - 1))
  have hbnd_above :
      BddAbove (range fun p : ℕ ↦ max 0 (Real.log (k ^ p / extendedGevreyM τ σ p))) :=
    assocFunc_bddAbove hτ hσ.le hk_pos
  constructor
  · -- Lower bound
    set p : ℕ := Nat.floor u_lo
    have hp_ge2 : (2 : ℝ) ≤ u_lo := by linarith
    have hp_pos_nat : 1 ≤ p := Nat.le_floor (by norm_num; linarith)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos_nat
    have hp_le_u : (p : ℝ) ≤ u_lo := Nat.floor_le (by positivity)
    have hu_half_le_p : u_lo / 2 ≤ (p : ℝ) := by
      have hlt : u_lo - 1 < (p : ℝ) := Nat.sub_one_lt_floor u_lo
      linarith
    have hpiv := lambert_pivot_formula hτ hσ hL hα_lo
    dsimp only at hpiv
    have h_u_bound : τ * u_lo ^ (σ - 1) * Real.log u_lo ≤ (3 / 4 : ℝ) * L := by
      rw [hpiv]
      have hα_eq : α_lo / (σ - 1) = 1 / 2 := by dsimp only [α_lo]; field_simp [hσ1.ne']
      rw [hα_eq]
      nlinarith
    have h_p_bound : τ * (p : ℝ) ^ (σ - 1) * Real.log (p : ℝ) ≤ (3 / 4 : ℝ) * L := by
      have h1 : (p : ℝ) ^ (σ - 1) ≤ u_lo ^ (σ - 1) :=
        Real.rpow_le_rpow hp_pos.le hp_le_u hσ1.le
      have h2 : Real.log (p : ℝ) ≤ Real.log u_lo := Real.log_le_log hp_pos hp_le_u
      have h3 : τ * (p : ℝ) ^ (σ - 1) * Real.log (p : ℝ) ≤
          τ * u_lo ^ (σ - 1) * Real.log u_lo :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 hτ.le) h2
          (Real.log_nonneg (by exact_mod_cast hp_pos_nat)) (by positivity)
      exact h3.trans h_u_bound
    have hp_pow : (p : ℝ) ^ σ = (p : ℝ) * (p : ℝ) ^ (σ - 1) := by
      conv_lhs => rw [show σ = 1 + (σ - 1) by ring]
      rw [Real.rpow_add hp_pos, Real.rpow_one]
    have hterm_ge : (1 / 8 : ℝ) * (u_lo * L) ≤
        Real.log (k ^ p / extendedGevreyM τ σ p) := by
      rw [assocFunc_term_eq hk_pos p, hp_pow]
      have hsub : (1 / 4 : ℝ) * L ≤ L - τ * (p : ℝ) ^ (σ - 1) * Real.log (p : ℝ) := by linarith
      calc
        (1 / 8 : ℝ) * (u_lo * L) = (u_lo / 2) * ((1 / 4 : ℝ) * L) := by ring
        _ ≤ (p : ℝ) * (L - τ * (p : ℝ) ^ (σ - 1) * Real.log (p : ℝ)) :=
            mul_le_mul hu_half_le_p hsub (by positivity) hp_pos.le
        _ = (p : ℝ) * L - τ * ((p : ℝ) * (p : ℝ) ^ (σ - 1)) * Real.log (p : ℝ) := by ring
    have hu_lo_expand : (1 / 8 : ℝ) * (u_lo * L) =
        2 * (B_σ * τ ^ (-(1 / (σ - 1))) * lambertAssocFunc σ k) := by
      rw [lambertAssocFunc_eq_mul_pivot hσ hk_gt1]
      dsimp only [u_lo, B_σ, L, W]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow hα_lo.le hτ.le, Real.rpow_neg hτ.le]
      field_simp [hτ.ne']
      ring
    have hle_sup : max 0 (Real.log (k ^ p / extendedGevreyM τ σ p)) ≤ assocFunc τ σ k :=
      le_ciSup hbnd_above p
    linarith [le_max_right (0 : ℝ) (Real.log (k ^ p / extendedGevreyM τ σ p))]
  · -- Upper bound
    have hsup_le : assocFunc τ σ k ≤ u_hi * L := by
      refine ciSup_le fun p ↦ max_le (by positivity) ?_
      rw [assocFunc_term_eq hk_pos p]
      by_cases hpu : (p : ℝ) ≤ u_hi
      · have hsub : 0 ≤ τ * (p : ℝ) ^ σ * Real.log (p : ℝ) := by
          rcases Nat.eq_zero_or_pos p with rfl | hp
          · simp
          · exact mul_nonneg (mul_nonneg hτ.le (Real.rpow_nonneg (Nat.cast_nonneg p) σ))
              (Real.log_nonneg (by exact_mod_cast hp))
        have hmul : (p : ℝ) * L ≤ u_hi * L := mul_le_mul_of_nonneg_right hpu hL.le
        linarith
      · push Not at hpu
        have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := hu_hi_ge.trans hpu.le
        have hp_pos : (0 : ℝ) < (p : ℝ) := zero_lt_one.trans_le hp_ge1
        have hp_pow : (p : ℝ) ^ σ = (p : ℝ) * (p : ℝ) ^ (σ - 1) := by
          conv_lhs => rw [show σ = 1 + (σ - 1) by ring]
          rw [Real.rpow_add hp_pos, Real.rpow_one]
        have hmono_fac : τ * u_hi ^ (σ - 1) * Real.log u_hi ≤
            τ * (p : ℝ) ^ (σ - 1) * Real.log (p : ℝ) := by
          have h1 : u_hi ^ (σ - 1) ≤ (p : ℝ) ^ (σ - 1) :=
            Real.rpow_le_rpow (by positivity) hpu.le hσ1.le
          have h2 : Real.log u_hi ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hpu.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hτ.le) h2 (Real.log_nonneg hu_hi_ge)
            (by positivity)
        have hpiv := lambert_pivot_formula hτ hσ hL hα_hi
        dsimp only at hpiv
        have hL_le : L ≤ τ * u_hi ^ (σ - 1) * Real.log u_hi := by
          rw [hpiv]
          have hα_eq : α_hi / (σ - 1) = 2 := by dsimp only [α_hi]; field_simp [hσ1.ne']
          rw [hα_eq]
          nlinarith
        rw [hp_pow]
        nlinarith
    have hu_hi_expand : u_hi * L =
        A_σ * τ ^ (-(1 / (σ - 1))) * lambertAssocFunc σ k := by
      rw [lambertAssocFunc_eq_mul_pivot hσ hk_gt1]
      dsimp only [u_hi, A_σ, L, W]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow hα_hi.le hτ.le, Real.rpow_neg hτ.le]
      field_simp [hτ.ne']
    linarith

/-- Almost-increasing property of $T_\sigma$ (`AlmostIncreasing`, eq. (8), Subsection 2.4):
for $\sigma > 1$ and $a > 0$, there exist $A > 0$ and $k_0 > 1$ such that
$T_\sigma(k) \le A \, T_\sigma(k + a)$ for all $k \ge k_0$. -/
theorem lambertAssocFunc_almost_increasing {σ a : ℝ} (hσ : 1 < σ) (ha : 0 < a) :
    ∃ A > 0, ∃ k₀ > 1, ∀ k : ℝ, k₀ ≤ k → lambertAssocFunc σ k ≤ A * lambertAssocFunc σ (k + a) := by
  refine ⟨1, zero_lt_one, Real.exp 1, Real.one_lt_exp_iff.mpr zero_lt_one, fun k hk ↦ ?_⟩
  rw [one_mul]
  have hk_gt1 : 1 < k := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr zero_lt_one) hk
  exact lambertAssocFunc_monoOn hσ (Set.mem_Ioi.mpr hk_gt1)
    (Set.mem_Ioi.mpr (by linarith)) (by linarith)

end Papers.arxiv_2402_16426
