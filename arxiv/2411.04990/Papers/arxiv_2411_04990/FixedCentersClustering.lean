module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.FixedCentersRegime

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fixed-Center Causal Attention Dynamics: Clustering and Hyperbolic Dichotomy

Establishes the causal cluster radius bounds and prefix-equilibrium hyperbolic dichotomy for
`Theorem \ref{thm:fixed_centers}` of Karagodin, Polyanskiy, and Rigollet (`arXiv:2411.04990v1`,
`main_arxiv.tex:721-746, 1681-1752`).

## Main declarations

- `Papers.«arxiv-2411.04990».fixedCenters_critPt_clustered_and_stable`: any prefix equilibrium
  with nonpositive diagonal Jacobian entries is $\varepsilon \beta^{-1/2}$-clustered around
  $\{\theta_j\}$ and strictly strongly stable (handling both $m = 1$ and $m \ge 2$).
- `Papers.«arxiv-2411.04990».fixedCenters_prefix_dichotomy`: hyperbolic dichotomy for all prefix
  truncations `seqGradPrefixField (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i) p hp`.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology
open scoped BigOperators ContDiff NNReal

/-! ### Equilibrium Clustering and Hyperbolic Dichotomy -/

section DichotomyProof

private lemma fixedCenters_critPt_m_eq_one {p_len : ℕ} {β : ℝ} (_hβ : 0 < β) (θ a : Fin 1 → ℝ)
    (ha : 1 ≤ a 0) {φ : Fin p_len → ℝ} (hcrit : fixedCentersField β θ a φ = 0)
    (hnonpos : ∀ k : Fin p_len,
      deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k) (φ k) ≤ 0) :
    (∀ k : Fin p_len, wrapAngle (φ k - θ 0) = 0) ∧
      (∀ k : Fin p_len,
        deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k) (φ k) < 0) := by
  have hha : ∀ j : Fin 1, 0 ≤ a j := fun j ↦ by
    have := Fin.eq_zero j; subst this; linarith
  have hwrap_nat : ∀ (m_idx : ℕ) (hm_lt : m_idx < p_len),
      wrapAngle (φ ⟨m_idx, hm_lt⟩ - θ 0) = 0 := by
    intro m_idx
    induction m_idx using Nat.strong_induction_on with
    | ind m_idx ih_nat =>
      intro hm_lt
      let k : Fin p_len := ⟨m_idx, hm_lt⟩
      have ih : ∀ j : Fin p_len, j < k → wrapAngle (φ j - θ 0) = 0 :=
        fun j hj ↦ ih_nat j.val hj j.isLt
      have hk0 := congrFun hcrit k
      rw [fixedCentersField_eq_sum_Iio, Fin.sum_univ_one] at hk0
      have hZpos : 0 < fixedCentersZ β θ a φ k := fixedCentersZ_pos β θ hha φ k
      have hsum0 : ∑ j ∈ Finset.Iio k, interactionH β (φ j - φ k) +
          a 0 * interactionH β (θ 0 - φ k) = 0 :=
        (mul_eq_zero.mp hk0).resolve_left (inv_ne_zero hZpos.ne')
      have h_prev : ∀ j ∈ Finset.Iio k, interactionH β (φ j - φ k) =
          interactionH β (θ 0 - φ k) := fun j hj ↦ by
        have hwj : wrapAngle (φ j - θ 0) = 0 := ih j (Finset.mem_Iio.mp hj)
        rw [show φ j - φ k = (φ j - θ 0) + (θ 0 - φ k) by ring,
          show (φ j - θ 0) + (θ 0 - φ k) =
            (θ 0 - φ k) + wrapAngle (φ j - θ 0) +
              (⌊(φ j - θ 0 + Real.pi) / (2 * Real.pi)⌋ : ℤ) • (2 * Real.pi) by
            rw [wrapAngle_def, zsmul_eq_mul]; ring,
          (interactionH_periodic β).zsmul _, hwj, add_zero]
      have hfac : (((Finset.Iio k).card : ℝ) + a 0) * interactionH β (θ 0 - φ k) = 0 := by
        rw [Finset.sum_congr rfl h_prev, Finset.sum_const, nsmul_eq_mul] at hsum0
        linarith
      have hcpos : 0 < ((Finset.Iio k).card : ℝ) + a 0 := by positivity
      have hh0 : interactionH β (θ 0 - φ k) = 0 := (mul_eq_zero.mp hfac).resolve_left hcpos.ne'
      have hw_sin : Real.sin (wrapAngle (φ k - θ 0)) = 0 := by
        rw [← interactionH_wrapAngle β (θ 0 - φ k), interactionH_apply] at hh0
        have hsin0 : Real.sin (θ 0 - φ k) = 0 := by
          have := (mul_eq_zero.mp hh0).resolve_left (Real.exp_pos _).ne'
          simpa [sin_wrapAngle] using this
        have hsin1 : Real.sin (φ k - θ 0) = 0 := by
          rw [show φ k - θ 0 = -(θ 0 - φ k) by ring, Real.sin_neg, hsin0, neg_zero]
        rwa [sin_wrapAngle]
      set w := wrapAngle (φ k - θ 0)
      have hw_mem := wrapAngle_mem_Ico (φ k - θ 0)
      obtain ⟨m_int, hm_int⟩ := Real.sin_eq_zero_iff.mp hw_sin
      have hm_ge : (-1 : ℤ) ≤ m_int := by
        have h1 : (-1 : ℝ) * Real.pi ≤ (m_int : ℝ) * Real.pi := by linarith [hw_mem.1]
        exact_mod_cast le_of_mul_le_mul_right h1 Real.pi_pos
      have hm_lt : m_int < 1 := by
        have h1 : (m_int : ℝ) * Real.pi < (1 : ℝ) * Real.pi := by linarith [hw_mem.2]
        exact_mod_cast lt_of_mul_lt_mul_right h1 Real.pi_pos.le
      have hm_cases : m_int = -1 ∨ m_int = 0 := by omega
      rcases hm_cases with rfl | rfl
      · exfalso
        have hw_neg_pi : w = -Real.pi := by simpa using hm_int.symm
        have hcos_neg1 : Real.cos (φ k - θ 0) = -1 := by
          rw [← cos_wrapAngle (φ k - θ 0), show wrapAngle (φ k - θ 0) = -Real.pi from hw_neg_pi]
          simp
        have hd :=
          (deriv_fixedCentersField_diag_of_zero β θ a φ k hZpos.ne' (congrFun hcrit k)).deriv
        have hdg : 0 < deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k)
            (φ k) := by
          rw [hd, Fin.sum_univ_one]
          have hg_prev : ∀ j ∈ Finset.Iio k, interactionG β (φ k - φ j) =
              -Real.exp (-2 * β) := fun j hj ↦ by
            have hwj : wrapAngle (φ j - θ 0) = 0 := ih j (Finset.mem_Iio.mp hj)
            have hcos_j : Real.cos (φ k - φ j) = -1 := by
              rw [show φ k - φ j = (φ k - θ 0) - (φ j - θ 0) by ring, Real.cos_sub]
              have hcj : Real.cos (φ j - θ 0) = 1 := by
                rw [← cos_wrapAngle, hwj, Real.cos_zero]
              have hsj : Real.sin (φ j - θ 0) = 0 := by
                rw [← sin_wrapAngle, hwj, Real.sin_zero]
              rw [hcos_neg1, hcj, hsj]; ring
            rw [interactionG_eq_cos, hcos_j]; ring_nf
          have hgk : interactionG β (φ k - θ 0) = -Real.exp (-2 * β) := by
            rw [interactionG_eq_cos, hcos_neg1]; ring_nf
          rw [Finset.sum_congr rfl hg_prev, Finset.sum_const, nsmul_eq_mul, hgk]
          have hval : -(fixedCentersZ β θ a φ k)⁻¹ *
              ((Finset.Iio k).card * -Real.exp (-2 * β) + a 0 * -Real.exp (-2 * β)) =
              (fixedCentersZ β θ a φ k)⁻¹ * (((Finset.Iio k).card : ℝ) + a 0) *
                Real.exp (-2 * β) := by ring
          rw [hval]
          exact mul_pos (mul_pos (inv_pos.mpr hZpos) hcpos) (Real.exp_pos _)
        linarith [hnonpos k]
      · simpa using hm_int.symm
  have hwrap : ∀ k : Fin p_len, wrapAngle (φ k - θ 0) = 0 :=
    fun k ↦ hwrap_nat k.val k.isLt
  refine ⟨hwrap, fun k ↦ ?_⟩
  have hZpos : 0 < fixedCentersZ β θ a φ k := fixedCentersZ_pos β θ hha φ k
  rw [(deriv_fixedCentersField_diag_of_zero β θ a φ k hZpos.ne' (congrFun hcrit k)).deriv,
    Fin.sum_univ_one]
  have hcos_eq1 : ∀ x : ℝ, wrapAngle x = 0 → Real.cos x = 1 := fun x hx ↦ by
    rw [← cos_wrapAngle, hx, Real.cos_zero]
  have hgk : interactionG β (φ k - θ 0) = 1 := by
    rw [interactionG_eq_cos, hcos_eq1 _ (hwrap k)]; ring_nf; simp
  have hgj : ∀ j ∈ Finset.Iio k, interactionG β (φ k - φ j) = 1 := fun j _ ↦ by
    have hcos_j : Real.cos (φ k - φ j) = 1 := by
      rw [show φ k - φ j = (φ k - θ 0) - (φ j - θ 0) by ring, Real.cos_sub,
        hcos_eq1 _ (hwrap k), hcos_eq1 _ (hwrap j)]
      have hsin_k : Real.sin (φ k - θ 0) = 0 := by rw [← sin_wrapAngle, hwrap k, Real.sin_zero]
      rw [hsin_k]; ring
    rw [interactionG_eq_cos, hcos_j]; ring_nf; simp
  rw [Finset.sum_congr rfl hgj, Finset.sum_const, nsmul_eq_mul, hgk]
  have hval : -(fixedCentersZ β θ a φ k)⁻¹ * ((Finset.Iio k).card * 1 + a 0 * 1) =
      -(fixedCentersZ β θ a φ k)⁻¹ * (((Finset.Iio k).card : ℝ) + a 0) := by ring
  rw [hval]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hZpos)) (by positivity)

private lemma abs_wrapAngle_sub_comm (u v : ℝ) : |wrapAngle (u - v)| = |wrapAngle (v - u)| := by
  rw [show u - v = -(v - u) by ring, abs_wrapAngle_neg]

private lemma fixedCenters_critPt_m_ge_two {m p_len : ℕ} (hm : 2 ≤ m) {β ε c N : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (hc : 2 + 2 * ε < c)
    (hpN : (p_len : ℝ) + ∑ j : Fin m, a j ≤ N)
    (h_ineq_h : N * interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -N * interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)))
    {φ : Fin p_len → ℝ} (hcrit : fixedCentersField β θ a φ = 0)
    (hnonpos : ∀ k : Fin p_len,
      deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k) (φ k) ≤ 0) :
    (∀ k : Fin p_len, ∃ j : Fin m, |wrapAngle (φ k - θ j)| < ε * β ^ (-1 / 2 : ℝ)) ∧
      (∀ k : Fin p_len,
        deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k) (φ k) < 0) := by
  rcases Nat.eq_zero_or_pos p_len with rfl | hp_pos
  · exact ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩
  have h01_ne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hN_ge3 : 3 ≤ N := by
    have hsum_ge2 : 2 ≤ ∑ j : Fin m, a j := by
      have h01 : (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) ≤ ∑ j : Fin m, a j := by
        have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hle : ∑ j ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)), a j ≤
            ∑ j : Fin m, a j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by linarith only [ha j]
        rwa [Finset.sum_pair h01_ne] at hle
      linarith [ha ⟨0, by omega⟩, ha ⟨1, by omega⟩]
    have hp1 : (1 : ℝ) ≤ p_len := by exact_mod_cast hp_pos
    linarith
  have hc_pi : c * β ^ (-1 / 2 : ℝ) < Real.pi :=
    (hsep ⟨0, by omega⟩ ⟨1, by omega⟩ h01_ne).trans_le (abs_wrapAngle_le_pi _)
  obtain ⟨hβ16, hs_lt_pi4, hx_eps_lt_tau, hsum_lt_pi2⟩ :=
    sixteen_div_pi_sq_lt_beta_of_three_le hβ hε hc hc_pi hN_ge3 h_ineq_h h_ineq_g
  have htight := cluster_tightening_bound hβ16 hε hc hc_pi (by linarith) hx_eps_lt_tau.le h_ineq_h
  set s := β ^ (-1 / 2 : ℝ)
  set x_eps := ε * s
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hβ _
  have hx_eps_pos : 0 < x_eps := mul_pos hε hs_pos
  have hβ_gt4 : 4 / Real.pi ^ 2 < β :=
    (div_lt_div_of_pos_right (by norm_num) (sq_pos_of_pos Real.pi_pos)).trans hβ16
  have htau_lt_s : tauStar β < s := tauStar_lt_rpow_neg_half_of_four_div_pi_sq hβ_gt4
  have h_low_tau : tauStar β < (c - 1 - 2 * ε) * s := by nlinarith
  have hha : ∀ j : Fin m, 0 ≤ a j := fun j ↦ by linarith [ha j]
  have h_N_h_bd : ((p_len : ℝ) + ∑ j : Fin m, a j) *
      interactionH β ((c - 1 - 2 * ε) * s) < interactionH β x_eps := by
    have hpos : 0 ≤ interactionH β ((c - 1 - 2 * ε) * s) :=
      (interactionH_pos_of_mem_Ioo β _ ⟨by nlinarith, by nlinarith⟩).le
    exact (mul_le_mul_of_nonneg_right hpN hpos).trans_lt h_ineq_h
  have h_N_g_bd : -((p_len : ℝ) + ∑ j : Fin m, a j) *
      interactionG β ((c - 2 * ε) * s) < interactionG β x_eps := by
    have hg_neg : interactionG β ((c - 2 * ε) * s) < 0 :=
      interactionG_neg_of_Ioo_tauStar_pi ⟨by nlinarith, by nlinarith⟩
    nlinarith
  have h_tight_p : ((p_len : ℝ) + ∑ j : Fin m, a j) *
      interactionH β ((c - 2 * ε) * s) < interactionH β (tauStar β / 2) := by
    have hpos : 0 ≤ interactionH β ((c - 2 * ε) * s) :=
      (interactionH_pos_of_mem_Ioo β _ ⟨by nlinarith, by nlinarith⟩).le
    exact (mul_le_mul_of_nonneg_right hpN hpos).trans_lt htight
  have h_clust_and_half : ∀ k : Fin p_len,
      ∃ l : Fin m, |wrapAngle (φ k - θ l)| < tauStar β / 2 ∧
        |wrapAngle (φ k - θ l)| < x_eps := by
    suffices h : ∀ (k_val : ℕ) (k : Fin p_len), k.val = k_val →
        ∃ l : Fin m, |wrapAngle (φ k - θ l)| < tauStar β / 2 ∧
          |wrapAngle (φ k - θ l)| < x_eps from fun k ↦ h k.val k rfl
    intro k_val
    induction k_val using Nat.strong_induction_on with
    | ind k_val ih_nat =>
      intro k hk_val
      have ih : ∀ j < k, ∃ l : Fin m, |wrapAngle (φ j - θ l)| < tauStar β / 2 ∧
          |wrapAngle (φ j - θ l)| < x_eps :=
        fun j hj ↦ ih_nat j.val (hk_val ▸ hj) j rfl
      have h_prev_clust : ∀ j < k, ∃ l : Fin m, |wrapAngle (φ j - θ l)| < x_eps := fun j hj ↦
        let ⟨l, _, hl₂⟩ := ih j hj
        ⟨l, hl₂⟩
      have hk0 := congrFun hcrit k
      have hZpos := fixedCentersZ_pos β θ hha φ k
      rw [fixedCentersField_eq_sum_Iio] at hk0
      have hsum_h0 : ∑ j ∈ Finset.Iio k, interactionH β (φ j - φ k) +
          ∑ j : Fin m, a j * interactionH β (θ j - φ k) = 0 :=
        (mul_eq_zero.mp hk0).resolve_left (inv_ne_zero hZpos.ne')
      have hd := (deriv_fixedCentersField_diag_of_zero β θ a φ k hZpos.ne' (congrFun hcrit k)).deriv
      have hsum_g_nn : 0 ≤ ∑ j ∈ Finset.Iio k, interactionG β (φ k - φ j) +
          ∑ j : Fin m, a j * interactionG β (φ k - θ j) := by
        have hnp := hnonpos k; rw [hd] at hnp
        have hzi : 0 < (fixedCentersZ β θ a φ k)⁻¹ := inv_pos.mpr hZpos
        nlinarith
      have h_exists_g_nn : (∃ j ∈ Finset.Iio k, 0 ≤ interactionG β (φ k - φ j)) ∨
          (∃ l : Fin m, 0 ≤ interactionG β (φ k - θ l)) := by
        by_contra hnot; push Not at hnot
        have hs1 : ∑ j ∈ Finset.Iio k, interactionG β (φ k - φ j) ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ (hnot.1 j hj).le
        have hs2 : ∑ l : Fin m, a l * interactionG β (φ k - θ l) < 0 :=
          Finset.sum_neg (fun l _ ↦ mul_neg_of_pos_of_neg (by linarith only [ha l]) (hnot.2 l))
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        linarith
      have hg_nonneg_le_tau : ∀ u : ℝ, 0 ≤ interactionG β u → |wrapAngle u| ≤ tauStar β :=
        fun u hu ↦ by
        by_contra hgt; push Not at hgt
        rw [← interactionG_abs_wrapAngle_eq] at hu
        exact absurd hu (not_le_of_gt (interactionG_neg_of_Ioc_tauStar_pi ⟨hgt,
          abs_wrapAngle_le_pi u⟩))
      have h_near : ∃ l₁ : Fin m, |wrapAngle (φ k - θ l₁)| < tauStar β + x_eps := by
        rcases h_exists_g_nn with ⟨j, hj, hgj⟩ | ⟨l₁, hgl⟩
        · obtain ⟨l₁, hl₁⟩ := h_prev_clust j (Finset.mem_Iio.mp hj)
          refine ⟨l₁, ?_⟩
          have htri := abs_wrapAngle_add_le (φ k - φ j) (φ j - θ l₁)
          rw [show (φ k - φ j) + (φ j - θ l₁) = φ k - θ l₁ by ring] at htri
          exact htri.trans_lt (by linarith [hg_nonneg_le_tau _ hgj])
        · exact ⟨l₁, (hg_nonneg_le_tau _ hgl).trans_lt (by linarith)⟩
      obtain ⟨l₁, hl₁_bd⟩ := h_near
      have h_k_eps : |wrapAngle (φ k - θ l₁)| < x_eps := by
        by_contra h_far; push Not at h_far
        let lOf : ∀ j ∈ Finset.Iio k, Fin m :=
          fun j hj ↦ (h_prev_clust j (Finset.mem_Iio.mp hj)).choose
        have hlOf_bd : ∀ j (hj : j ∈ Finset.Iio k),
            |wrapAngle (φ j - θ (lOf j hj))| < x_eps := fun j hj ↦
          (h_prev_clust j (Finset.mem_Iio.mp hj)).choose_spec
        let S : Finset (Fin p_len) := (Finset.Iio k).attach.filter
          (fun j ↦ lOf j.1 j.2 = l₁) |>.map
          ⟨Subtype.val, Subtype.val_injective⟩
        have hS_sub : S ⊆ Finset.Iio k := fun j hj ↦ by
          rcases Finset.mem_map.mp hj with ⟨⟨j', hj'⟩, _, rfl⟩; exact hj'
        have hS_mem : ∀ j ∈ S, |wrapAngle (φ j - θ l₁)| < x_eps := fun j hj ↦ by
          rcases Finset.mem_map.mp hj with ⟨⟨j', hj'⟩, hmem, rfl⟩
          rw [Finset.mem_filter] at hmem
          have hbd := hlOf_bd j' hj'; rwa [hmem.2] at hbd
        have h_notS_sep : ∀ j (hj : j ∈ Finset.Iio k), j ∉ S →
            (c - 2 * ε) * s - tauStar β < |wrapAngle (φ k - φ j)| := fun j hj hjnS ↦ by
          have hlne : lOf j hj ≠ l₁ := by
            intro heq; apply hjnS
            refine Finset.mem_map.mpr ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, heq⟩,
              rfl⟩
          have h1 := hsep l₁ (lOf j hj) hlne.symm
          have h2 : |wrapAngle (θ l₁ - θ (lOf j hj))| ≤
              |wrapAngle (φ k - θ l₁)| + |wrapAngle (φ k - φ j)| +
                |wrapAngle (φ j - θ (lOf j hj))| := by
            have htri1 := abs_wrapAngle_sub_le (θ l₁ - φ k) (θ (lOf j hj) - φ k)
            have htri2 := abs_wrapAngle_sub_le (φ k - φ j) (θ (lOf j hj) - φ j)
            rw [abs_wrapAngle_sub_comm (θ l₁) (φ k),
              abs_wrapAngle_sub_comm (θ (lOf j hj)) (φ k),
              show (θ l₁ - φ k) - (θ (lOf j hj) - φ k) = θ l₁ - θ (lOf j hj) by ring] at htri1
            rw [abs_wrapAngle_sub_comm (θ (lOf j hj)) (φ j),
              show (φ k - φ j) - (θ (lOf j hj) - φ j) = φ k - θ (lOf j hj) by ring] at htri2
            linarith only [htri1, htri2]
          have hj_bd := hlOf_bd j hj
          have h2x_eq : (c - 2 * ε) * s = c * s - 2 * x_eps := by dsimp [x_eps]; ring
          linarith only [h1, h2, hl₁_bd, hj_bd, h2x_eq]
        have h_other_center_sep : ∀ l : Fin m, l ≠ l₁ →
            (c - 2 * ε) * s - tauStar β < |wrapAngle (φ k - θ l)| := fun l hlne ↦ by
          have h1 := hsep l₁ l hlne.symm
          have htri := abs_wrapAngle_sub_le (φ k - θ l) (φ k - θ l₁)
          rw [show (φ k - θ l) - (φ k - θ l₁) = θ l₁ - θ l by ring] at htri
          have h2x_eq : (c - 2 * ε) * s = c * s - 2 * x_eps := by dsimp [x_eps]; ring
          linarith only [h1, htri, hl₁_bd, h2x_eq, hx_eps_pos]
        have h_mid_gt : (c - 1 - 2 * ε) * s < (c - 2 * ε) * s - tauStar β := by nlinarith
        have hg_cluster : 0 ≤ a l₁ * interactionG β (φ k - θ l₁) +
            ∑ j ∈ S, interactionG β (φ k - φ j) := by
          have hsplit1 : ∑ j ∈ Finset.Iio k, interactionG β (φ k - φ j) =
              ∑ j ∈ S, interactionG β (φ k - φ j) +
                ∑ j ∈ (Finset.Iio k) \ S, interactionG β (φ k - φ j) := by
            rw [← Finset.sum_sdiff hS_sub, add_comm]
          have hsplit2 : ∑ l : Fin m, a l * interactionG β (φ k - θ l) =
              a l₁ * interactionG β (φ k - θ l₁) +
                ∑ l ∈ Finset.univ.erase l₁, a l * interactionG β (φ k - θ l) := by
            rw [← Finset.add_sum_erase Finset.univ (fun l ↦ a l * interactionG β (φ k - θ l))
              (Finset.mem_univ l₁)]
          have hneg1 : ∑ j ∈ (Finset.Iio k) \ S, interactionG β (φ k - φ j) ≤ 0 :=
            Finset.sum_nonpos fun j hj ↦ by
              rw [Finset.mem_sdiff] at hj
              rw [← interactionG_abs_wrapAngle_eq]
              exact (interactionG_neg_of_Ioc_tauStar_pi ⟨(h_low_tau.trans h_mid_gt).trans
                (h_notS_sep j hj.1 hj.2), abs_wrapAngle_le_pi _⟩).le
          have hneg2 : ∑ l ∈ Finset.univ.erase l₁, a l * interactionG β (φ k - θ l) ≤ 0 :=
            Finset.sum_nonpos fun l hl ↦ by
              rw [← interactionG_abs_wrapAngle_eq]
              exact mul_nonpos_of_nonneg_of_nonpos (hha l)
                (interactionG_neg_of_Ioc_tauStar_pi ⟨(h_low_tau.trans h_mid_gt).trans
                  (h_other_center_sep l (Finset.mem_erase.mp hl).1), abs_wrapAngle_le_pi _⟩).le
          linarith
        set wk := wrapAngle (φ k - θ l₁)
        set sig : ℝ := if 0 ≤ wk then 1 else -1
        have hsig_sq : sig ^ 2 = 1 := by dsimp [sig]; split_ifs <;> norm_num
        set b : ℝ := |wk|
        have hb_eq : b = sig * wk := by
          dsimp [b, sig]; split_ifs with h0
          · rw [abs_of_nonneg h0, one_mul]
          · rw [abs_of_neg (not_le.mp h0), neg_one_mul]
        let δ : Fin p_len → ℝ := fun j ↦ sig * wrapAngle (φ j - θ l₁)
        have hδ_bd : ∀ j ∈ S, |δ j| < x_eps := fun j hj ↦ by
          dsimp [δ]; rw [abs_mul, show |sig| = 1 by dsimp [sig]; split_ifs <;> norm_num, one_mul]
          exact hS_mem j hj
        have hg_b_eq : interactionG β b = interactionG β (φ k - θ l₁) :=
          interactionG_abs_wrapAngle_eq
        have hg_bj_eq : ∀ j ∈ S, interactionG β (b - δ j) = interactionG β (φ k - φ j) :=
          fun j hj ↦ by
          have hlin : b - δ j = sig * (wk - wrapAngle (φ j - θ l₁)) := by
            dsimp [δ]; rw [hb_eq]; ring
          have hwrap_sub : wrapAngle (φ k - φ j) = wk - wrapAngle (φ j - θ l₁) := by
            have h1 : |wk| < Real.pi / 2 := hl₁_bd.trans hsum_lt_pi2
            have h2 : |wrapAngle (φ j - θ l₁)| < Real.pi / 2 :=
              (hS_mem j hj).trans (hx_eps_lt_tau.trans (htau_lt_s.trans (by linarith)))
            simpa [wk, sub_sub_sub_cancel_right] using wrapAngle_sub_eq_diff h1 h2
          rw [hlin, ← interactionG_wrapAngle β (φ k - φ j), hwrap_sub]
          dsimp [sig]; split_ifs
          · simp
          · rw [neg_one_mul, interactionG_neg]
        have hg_cluster_b : 0 ≤ a l₁ * interactionG β b + ∑ j ∈ S, interactionG β (b - δ j) := by
          rw [hg_b_eq, Finset.sum_congr rfl fun j hj ↦ hg_bj_eq j hj]; exact hg_cluster
        have h_clb := interactionH_cluster_lower_bound hβ hx_eps_pos hx_eps_lt_tau h_far
          (hl₁_bd.trans hsum_lt_pi2) hl₁_bd (ha l₁) S δ hδ_bd hg_cluster_b
        have hh_lhs : |a l₁ * interactionH β (θ l₁ - φ k) + ∑ j ∈ S, interactionH β (φ j - φ k)| =
            a l₁ * interactionH β b + ∑ j ∈ S, interactionH β (b - δ j) := by
          have hh_k : interactionH β (θ l₁ - φ k) = -sig * interactionH β b := by
            rw [interactionH_apply, show θ l₁ - φ k = -(φ k - θ l₁) by ring,
              Real.cos_neg, Real.sin_neg, ← cos_wrapAngle (φ k - θ l₁),
              ← sin_wrapAngle (φ k - θ l₁)]
            change Real.exp (β * (Real.cos wk - 1)) * -Real.sin wk =
              -sig * interactionH β b
            rw [hb_eq, interactionH_apply]; dsimp [sig]; split_ifs
            · simp only [one_mul]; ring
            · rw [neg_one_mul, Real.cos_neg, Real.sin_neg]; ring
          have hh_j : ∀ j ∈ S, interactionH β (φ j - φ k) = -sig * interactionH β (b - δ j) :=
            fun j hj ↦ by
              have hlin : b - δ j = sig * (wk - wrapAngle (φ j - θ l₁)) := by
                dsimp [δ]; rw [hb_eq]; ring
              have hwrap_sub : wrapAngle (φ k - φ j) = wk - wrapAngle (φ j - θ l₁) := by
                have h1 : |wk| < Real.pi / 2 := hl₁_bd.trans hsum_lt_pi2
                have h2 : |wrapAngle (φ j - θ l₁)| < Real.pi / 2 :=
                  (hS_mem j hj).trans (hx_eps_lt_tau.trans (htau_lt_s.trans (by linarith)))
                simpa [wk, sub_sub_sub_cancel_right] using wrapAngle_sub_eq_diff h1 h2
              rw [interactionH_apply, show φ j - φ k = -(φ k - φ j) by ring,
                Real.cos_neg, Real.sin_neg, ← cos_wrapAngle (φ k - φ j),
                ← sin_wrapAngle (φ k - φ j), hwrap_sub, hlin, interactionH_apply]
              dsimp [sig]; split_ifs
              · simp only [one_mul]; ring
              · rw [neg_one_mul, Real.cos_neg, Real.sin_neg]; ring
          have hfactor : a l₁ * interactionH β (θ l₁ - φ k) + ∑ j ∈ S, interactionH β (φ j - φ k) =
              (-sig) * (a l₁ * interactionH β b + ∑ j ∈ S, interactionH β (b - δ j)) := by
            rw [hh_k, Finset.sum_congr rfl hh_j, ← Finset.mul_sum]; ring
          rw [hfactor, abs_mul, show |-sig| = 1 by dsimp [sig]; split_ifs <;> norm_num, one_mul]
          have hnn : 0 ≤ a l₁ * interactionH β b + ∑ j ∈ S, interactionH β (b - δ j) :=
            (interactionH_pos_of_mem_Ioo β x_eps ⟨hx_eps_pos,
              hx_eps_lt_tau.trans (by linarith [Real.pi_pos])⟩).le.trans h_clb
          exact abs_of_nonneg hnn
        have hh_eq_out : a l₁ * interactionH β (θ l₁ - φ k) + ∑ j ∈ S, interactionH β (φ j - φ k) =
            -(∑ j ∈ (Finset.Iio k) \ S, interactionH β (φ j - φ k) +
              ∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ k)) := by
          have h1 : ∑ j ∈ Finset.Iio k, interactionH β (φ j - φ k) =
              ∑ j ∈ S, interactionH β (φ j - φ k) +
                ∑ j ∈ (Finset.Iio k) \ S, interactionH β (φ j - φ k) := by
            rw [← Finset.sum_sdiff hS_sub, add_comm]
          have h2 : ∑ l : Fin m, a l * interactionH β (θ l - φ k) =
              a l₁ * interactionH β (θ l₁ - φ k) +
                ∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ k) := by
            rw [← Finset.add_sum_erase Finset.univ (fun l ↦ a l * interactionH β (θ l - φ k))
              (Finset.mem_univ l₁)]
          linarith only [hsum_h0, h1, h2]
        have h_out_bd : |a l₁ * interactionH β (θ l₁ - φ k) + ∑ j ∈ S, interactionH β (φ j - φ k)| ≤
            ((p_len : ℝ) + ∑ l : Fin m, a l) * interactionH β ((c - 1 - 2 * ε) * s) := by
          rw [hh_eq_out, abs_neg]
          have htri := abs_add_le (∑ j ∈ (Finset.Iio k) \ S, interactionH β (φ j - φ k))
            (∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ k))
          have hx1_lt_pi : (c - 1 - 2 * ε) * s < Real.pi := by
            have : (c - 1 - 2 * ε) * s = c * s - s - 2 * (ε * s) := by ring
            linarith only [this, hc_pi, hs_pos, hx_eps_pos]
          have h_j_bd : |∑ j ∈ (Finset.Iio k) \ S, interactionH β (φ j - φ k)| ≤
              (((Finset.Iio k) \ S).card : ℝ) * interactionH β ((c - 1 - 2 * ε) * s) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_sdiff] at hj
            rw [interactionH_abs_wrapAngle_eq,
              show φ j - φ k = -(φ k - φ j) by ring, abs_wrapAngle_neg]
            exact (strictAntiOn_interactionH_Icc_tauStar_pi β).antitoneOn
              (a := (c - 1 - 2 * ε) * s) (b := |wrapAngle (φ k - φ j)|)
              ⟨h_low_tau.le, hx1_lt_pi.le⟩
              ⟨((h_low_tau.trans h_mid_gt).trans (h_notS_sep j hj.1 hj.2)).le,
                abs_wrapAngle_le_pi _⟩
              (h_mid_gt.trans (h_notS_sep j hj.1 hj.2)).le
          have h_l_bd : |∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ k)| ≤
              (∑ l ∈ Finset.univ.erase l₁, a l) * interactionH β ((c - 1 - 2 * ε) * s) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [abs_mul, abs_of_nonneg (hha l), interactionH_abs_wrapAngle_eq,
              show θ l - φ k = -(φ k - θ l) by ring, abs_wrapAngle_neg]
            exact mul_le_mul_of_nonneg_left ((strictAntiOn_interactionH_Icc_tauStar_pi β).antitoneOn
              (a := (c - 1 - 2 * ε) * s) (b := |wrapAngle (φ k - θ l)|)
              ⟨h_low_tau.le, hx1_lt_pi.le⟩
              ⟨((h_low_tau.trans h_mid_gt).trans
                (h_other_center_sep l (Finset.mem_erase.mp hl).1)).le, abs_wrapAngle_le_pi _⟩
              (h_mid_gt.trans (h_other_center_sep l (Finset.mem_erase.mp hl).1)).le) (hha l)
          have hcard_le : (((Finset.Iio k) \ S).card : ℝ) ≤ p_len := by
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p_len)
          have hsum_a_le : ∑ l ∈ Finset.univ.erase l₁, a l ≤ ∑ l : Fin m, a l :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun l _ _ ↦ hha l
          have hpos_h : 0 ≤ interactionH β ((c - 1 - 2 * ε) * s) :=
            (interactionH_pos_of_mem_Ioo β _ ⟨(tauStar_mem_Ioo hβ).1.trans h_low_tau,
              hx1_lt_pi⟩).le
          nlinarith only [htri, h_j_bd, h_l_bd, hcard_le, hsum_a_le, hpos_h]
        rw [hh_lhs] at h_out_bd
        linarith only [h_clb, h_out_bd, h_N_h_bd]
      refine ⟨l₁, ?_, h_k_eps⟩
      have h_prev_eps : ∀ j ≤ k, ∃ l : Fin m, |wrapAngle (φ j - θ l)| < x_eps := fun j hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact ⟨l₁, h_k_eps⟩
        · exact h_prev_clust j hlt
      obtain ⟨lOf, hlOf_bd⟩ : ∃ lOf : (j : Fin p_len) → j ≤ k → Fin m,
          ∀ j (hj : j ≤ k), |wrapAngle (φ j - θ (lOf j hj))| < x_eps :=
        ⟨fun j hj ↦ (h_prev_eps j hj).choose, fun j hj ↦ (h_prev_eps j hj).choose_spec⟩
      have hlOf_k : lOf k le_rfl = l₁ := by
        by_contra hne
        have h1 := hsep l₁ (lOf k le_rfl) (Ne.symm hne)
        have htri := abs_wrapAngle_sub_le (φ k - θ (lOf k le_rfl)) (φ k - θ l₁)
        rw [show (φ k - θ (lOf k le_rfl)) - (φ k - θ l₁) =
          θ l₁ - θ (lOf k le_rfl) by ring] at htri
        have hbd2 := hlOf_bd k le_rfl
        have h2x_lt : 2 * x_eps < c * s := by dsimp [x_eps]; nlinarith only [hc, hs_pos]
        linarith only [h1, htri, hbd2, h_k_eps, h2x_lt]
      obtain ⟨S₁, hS₁_iff⟩ : ∃ S₁ : Finset (Fin p_len),
          ∀ j : Fin p_len, j ∈ S₁ ↔ ∃ hj : j ≤ k, lOf j hj = l₁ := by
        refine ⟨((Finset.Iic k).attach.filter
          (fun j ↦ lOf j.1 (Finset.mem_Iic.mp j.2) = l₁)).map
          ⟨Subtype.val, Subtype.val_injective⟩, fun j ↦ ?_⟩
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk, Subtype.exists, Finset.mem_Iic]
        constructor
        · rintro ⟨j', hj', heq, rfl⟩; exact ⟨hj', heq⟩
        · rintro ⟨hj, heq⟩; exact ⟨j, hj, heq, rfl⟩
      have hS₁_ne : S₁.Nonempty := ⟨k, (hS₁_iff k).mpr ⟨le_rfl, hlOf_k⟩⟩
      let w : Fin p_len → ℝ := fun j ↦ wrapAngle (φ j - θ l₁)
      have hS₁_bd : ∀ j ∈ S₁, |w j| < x_eps := fun j hj ↦ by
        obtain ⟨hj', heq⟩ := (hS₁_iff j).mp hj
        have hbd := hlOf_bd j hj'; rwa [heq] at hbd
      obtain ⟨jp, hjp_mem, hjp_max⟩ := Finset.exists_max_image S₁ w hS₁_ne
      obtain ⟨jm, hjm_mem, hjm_min⟩ := Finset.exists_min_image S₁ w hS₁_ne
      have hS₁_le : ∀ j ∈ S₁, j ≤ k := fun j hj ↦ ((hS₁_iff j).mp hj).1
      have h_extremal_aux : ∀ j₀ ∈ S₁,
          |∑ j ∈ (Finset.Iio j₀) \ S₁, interactionH β (φ j - φ j₀) +
            ∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ j₀)| ≤
            ((p_len : ℝ) + ∑ l : Fin m, a l) * interactionH β ((c - 2 * ε) * s) ∧
          a l₁ * interactionH β (φ j₀ - θ l₁) +
            ∑ j ∈ (Finset.Iio j₀) ∩ S₁, interactionH β (φ j₀ - φ j) =
            ∑ j ∈ (Finset.Iio j₀) \ S₁, interactionH β (φ j - φ j₀) +
              ∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ j₀) := fun j₀ hj₀ ↦ by
        have hj₀_eq : (fixedCentersZ β θ a φ j₀)⁻¹ *
            (∑ j ∈ Finset.Iio j₀, interactionH β (φ j - φ j₀) +
              ∑ l : Fin m, a l * interactionH β (θ l - φ j₀)) = 0 := by
          have h := congrFun hcrit j₀
          rwa [fixedCentersField_eq_sum_Iio] at h
        have hZ₀ := fixedCentersZ_pos β θ hha φ j₀
        have hsum₀ : ∑ j ∈ Finset.Iio j₀, interactionH β (φ j - φ j₀) +
            ∑ l : Fin m, a l * interactionH β (θ l - φ j₀) = 0 :=
          (mul_eq_zero.mp hj₀_eq).resolve_left (inv_ne_zero hZ₀.ne')
        have h_nonS_bd : ∀ j (hj : j ∈ Finset.Iio j₀), j ∉ S₁ →
            (c - 2 * ε) * s < |wrapAngle (φ j₀ - φ j)| := fun j hj hjn ↦ by
          have hj_le : j ≤ k := (Finset.mem_Iio.mp hj).le.trans (hS₁_le j₀ hj₀)
          have hlne : lOf j hj_le ≠ l₁ := fun heq ↦ hjn ((hS₁_iff j).mpr ⟨hj_le, heq⟩)
          have h1 := hsep l₁ (lOf j hj_le) (Ne.symm hlne)
          have h2 : |wrapAngle (θ l₁ - θ (lOf j hj_le))| ≤
              |wrapAngle (φ j₀ - θ l₁)| + |wrapAngle (φ j₀ - φ j)| +
                |wrapAngle (φ j - θ (lOf j hj_le))| := by
            have htri1 := abs_wrapAngle_sub_le (θ l₁ - φ j₀) (θ (lOf j hj_le) - φ j₀)
            have htri2 := abs_wrapAngle_sub_le (φ j₀ - φ j) (θ (lOf j hj_le) - φ j)
            rw [abs_wrapAngle_sub_comm (θ l₁) (φ j₀),
              abs_wrapAngle_sub_comm (θ (lOf j hj_le)) (φ j₀),
              show (θ l₁ - φ j₀) - (θ (lOf j hj_le) - φ j₀) =
                θ l₁ - θ (lOf j hj_le) by ring] at htri1
            rw [abs_wrapAngle_sub_comm (θ (lOf j hj_le)) (φ j),
              show (φ j₀ - φ j) - (θ (lOf j hj_le) - φ j) =
                φ j₀ - θ (lOf j hj_le) by ring] at htri2
            linarith only [htri1, htri2]
          have hj₀_bd : |wrapAngle (φ j₀ - θ l₁)| < x_eps := hS₁_bd j₀ hj₀
          have hj_bd := hlOf_bd j hj_le
          have h2x_eq : (c - 2 * ε) * s = c * s - 2 * x_eps := by dsimp [x_eps]; ring
          linarith only [h1, h2, hj₀_bd, hj_bd, h2x_eq]
        have h_other_bd : ∀ l : Fin m, l ≠ l₁ →
            (c - 2 * ε) * s < |wrapAngle (φ j₀ - θ l)| := fun l hlne ↦ by
          have h1 := hsep l₁ l (Ne.symm hlne)
          have htri := abs_wrapAngle_sub_le (φ j₀ - θ l) (φ j₀ - θ l₁)
          rw [show (φ j₀ - θ l) - (φ j₀ - θ l₁) = θ l₁ - θ l by ring] at htri
          have hj₀_bd : |wrapAngle (φ j₀ - θ l₁)| < x_eps := hS₁_bd j₀ hj₀
          have h2x_eq : (c - 2 * ε) * s = c * s - 2 * x_eps := by dsimp [x_eps]; ring
          linarith only [h1, htri, hj₀_bd, h2x_eq, hx_eps_pos]
        have hx2_gt_tau : tauStar β < (c - 2 * ε) * s := by
          have : (c - 2 * ε) * s = (c - 1 - 2 * ε) * s + s := by ring
          linarith only [this, h_low_tau, hs_pos]
        have hx2_lt_pi : (c - 2 * ε) * s < Real.pi := by
          have : (c - 2 * ε) * s = c * s - 2 * (ε * s) := by ring
          linarith only [this, hc_pi, hx_eps_pos]
        refine ⟨?_, ?_⟩
        · have htri := abs_add_le (∑ j ∈ (Finset.Iio j₀) \ S₁, interactionH β (φ j - φ j₀))
            (∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ j₀))
          have hj_bd : |∑ j ∈ (Finset.Iio j₀) \ S₁, interactionH β (φ j - φ j₀)| ≤
              (((Finset.Iio j₀) \ S₁).card : ℝ) * interactionH β ((c - 2 * ε) * s) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_sdiff] at hj
            rw [interactionH_abs_wrapAngle_eq, abs_wrapAngle_sub_comm (φ j) (φ j₀)]
            exact (strictAntiOn_interactionH_Icc_tauStar_pi β).antitoneOn
              (a := (c - 2 * ε) * s) (b := |wrapAngle (φ j₀ - φ j)|)
              ⟨hx2_gt_tau.le, hx2_lt_pi.le⟩
              ⟨hx2_gt_tau.le.trans (h_nonS_bd j hj.1 hj.2).le, abs_wrapAngle_le_pi _⟩
              (h_nonS_bd j hj.1 hj.2).le
          have hl_bd : |∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ j₀)| ≤
              (∑ l ∈ Finset.univ.erase l₁, a l) * interactionH β ((c - 2 * ε) * s) := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun l hl ↦ ?_
            rw [abs_mul, abs_of_nonneg (hha l), interactionH_abs_wrapAngle_eq,
              abs_wrapAngle_sub_comm (θ l) (φ j₀)]
            exact mul_le_mul_of_nonneg_left ((strictAntiOn_interactionH_Icc_tauStar_pi β).antitoneOn
              (a := (c - 2 * ε) * s) (b := |wrapAngle (φ j₀ - θ l)|)
              ⟨hx2_gt_tau.le, hx2_lt_pi.le⟩
              ⟨hx2_gt_tau.le.trans (h_other_bd l (Finset.mem_erase.mp hl).1).le,
                abs_wrapAngle_le_pi _⟩
              (h_other_bd l (Finset.mem_erase.mp hl).1).le) (hha l)
          have hcard : (((Finset.Iio j₀) \ S₁).card : ℝ) ≤ p_len := by
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p_len)
          have hsum_a : ∑ l ∈ Finset.univ.erase l₁, a l ≤ ∑ l : Fin m, a l :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun l _ _ ↦ hha l
          have hpos_h : 0 ≤ interactionH β ((c - 2 * ε) * s) :=
            (interactionH_pos_of_mem_Ioo β _ ⟨(tauStar_mem_Ioo hβ).1.trans hx2_gt_tau,
              hx2_lt_pi⟩).le
          nlinarith only [htri, hj_bd, hl_bd, hcard, hsum_a, hpos_h]
        · have h1 : ∑ j ∈ Finset.Iio j₀, interactionH β (φ j - φ j₀) =
              ∑ j ∈ (Finset.Iio j₀) ∩ S₁, interactionH β (φ j - φ j₀) +
                ∑ j ∈ (Finset.Iio j₀) \ S₁, interactionH β (φ j - φ j₀) := by
            convert (Finset.sum_inter_add_sum_sdiff (Finset.Iio j₀) S₁
              (fun j ↦ interactionH β (φ j - φ j₀))).symm
          have h2 : ∑ l : Fin m, a l * interactionH β (θ l - φ j₀) =
              a l₁ * interactionH β (θ l₁ - φ j₀) +
                ∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ j₀) := by
            rw [← Finset.add_sum_erase Finset.univ (fun l ↦ a l * interactionH β (θ l - φ j₀))
              (Finset.mem_univ l₁)]
          have hneg1 : interactionH β (θ l₁ - φ j₀) = -interactionH β (φ j₀ - θ l₁) := by
            rw [show θ l₁ - φ j₀ = -(φ j₀ - θ l₁) by ring, interactionH_neg]
          have hneg2 : ∑ j ∈ (Finset.Iio j₀) ∩ S₁, interactionH β (φ j - φ j₀) =
              -∑ j ∈ (Finset.Iio j₀) ∩ S₁, interactionH β (φ j₀ - φ j) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show φ j - φ j₀ = -(φ j₀ - φ j) by ring, interactionH_neg]
          rw [h1, h2, hneg1, mul_neg, hneg2] at hsum₀
          have hsub : (∑ j ∈ (Finset.Iio j₀) \ S₁, interactionH β (φ j - φ j₀) +
              ∑ l ∈ Finset.univ.erase l₁, a l * interactionH β (θ l - φ j₀)) -
              (a l₁ * interactionH β (φ j₀ - θ l₁) +
                ∑ j ∈ (Finset.Iio j₀) ∩ S₁, interactionH β (φ j₀ - φ j)) = 0 := by
            convert hsum₀ using 1
            abel
          exact (sub_eq_zero.mp hsub).symm
      have h_mono_recover : ∀ {u : ℝ}, 0 < u → u < x_eps →
          interactionH β u < interactionH β (tauStar β / 2) → u < tauStar β / 2 := by
        intro u hu0 hu_eps hu_h
        by_contra hge; push Not at hge
        have htau0 := (tauStar_mem_Ioo hβ).1
        have hle := (strictMonoOn_interactionH_Icc_tauStar β).monotoneOn
          ⟨by linarith only [htau0], by linarith only [htau0]⟩
          ⟨hu0.le, (hu_eps.trans hx_eps_lt_tau).le⟩ hge
        linarith only [hge, hle, hu_h]
      have h_jp_lt : 0 < w jp → w jp < tauStar β / 2 := fun hw0 ↦ by
        obtain ⟨h_outside_sum, h_eq_split⟩ := h_extremal_aux jp hjp_mem
        have hh_terms : ∀ j ∈ (Finset.Iio jp) ∩ S₁, 0 ≤ interactionH β (φ jp - φ j) := by
          intro j hj
          have h_sub : wrapAngle (φ jp - φ j) = w jp - w j := by
            have h1 : |w jp| < Real.pi / 2 := (hS₁_bd jp hjp_mem).trans
              (hx_eps_lt_tau.trans (htau_lt_s.trans (by linarith only [hs_lt_pi4, Real.pi_pos])))
            have h2 : |w j| < Real.pi / 2 := (hS₁_bd j (Finset.mem_inter.mp hj).2).trans
              (hx_eps_lt_tau.trans (htau_lt_s.trans (by linarith only [hs_lt_pi4, Real.pi_pos])))
            simpa [w, sub_sub_sub_cancel_right] using wrapAngle_sub_eq_diff h1 h2
          rw [← interactionH_wrapAngle β (φ jp - φ j), h_sub]
          refine interactionH_nonneg_of_mem_Icc β _ ⟨sub_nonneg.mpr
            (hjp_max j (Finset.mem_inter.mp hj).2), ?_⟩
          have hbdj := abs_lt.mp (hS₁_bd j (Finset.mem_inter.mp hj).2)
          have hbdp := abs_lt.mp (hS₁_bd jp hjp_mem)
          have h2x_lt : 2 * x_eps < Real.pi := by
            linarith only [hx_eps_lt_tau, hsum_lt_pi2, Real.pi_pos]
          linarith only [hbdj.1, hbdp.2, h2x_lt]
        have hhh : interactionH β (w jp) ≤
            ((p_len : ℝ) + ∑ l : Fin m, a l) * interactionH β ((c - 2 * ε) * s) := by
          have h1 : interactionH β (w jp) ≤ a l₁ * interactionH β (φ jp - θ l₁) := by
            rw [interactionH_wrapAngle]
            have hp : 0 ≤ interactionH β (φ jp - θ l₁) := by
              rw [← interactionH_wrapAngle]
              have hwmem := wrapAngle_mem_Ico (φ jp - θ l₁)
              exact interactionH_nonneg_of_mem_Icc β _ ⟨hw0.le, hwmem.2.le⟩
            exact le_mul_of_one_le_left hp (ha l₁)
          have h2 : 0 ≤ ∑ j ∈ (Finset.Iio jp) ∩ S₁, interactionH β (φ jp - φ j) :=
            Finset.sum_nonneg hh_terms
          have h3 := (abs_le.mp h_outside_sum).2
          linarith only [h1, h2, h3, h_eq_split]
        have hbdp := abs_lt.mp (hS₁_bd jp hjp_mem)
        exact h_mono_recover hw0 hbdp.2 (hhh.trans_lt h_tight_p)
      have h_jm_lt : w jm < 0 → -w jm < tauStar β / 2 := fun hw0 ↦ by
        obtain ⟨h_outside_sum, h_eq_split⟩ := h_extremal_aux jm hjm_mem
        have hh_terms : ∀ j ∈ (Finset.Iio jm) ∩ S₁, interactionH β (φ jm - φ j) ≤ 0 := by
          intro j hj
          have h_sub : wrapAngle (φ jm - φ j) = w jm - w j := by
            have h1 : |w jm| < Real.pi / 2 := (hS₁_bd jm hjm_mem).trans
              (hx_eps_lt_tau.trans (htau_lt_s.trans (by linarith only [hs_lt_pi4, Real.pi_pos])))
            have h2 : |w j| < Real.pi / 2 := (hS₁_bd j (Finset.mem_inter.mp hj).2).trans
              (hx_eps_lt_tau.trans (htau_lt_s.trans (by linarith only [hs_lt_pi4, Real.pi_pos])))
            simpa [w, sub_sub_sub_cancel_right] using wrapAngle_sub_eq_diff h1 h2
          rw [← interactionH_wrapAngle β (φ jm - φ j), h_sub,
            show w jm - w j = -(w j - w jm) by ring, interactionH_neg]
          have hnn := interactionH_nonneg_of_mem_Icc β (w j - w jm)
            ⟨sub_nonneg.mpr (hjm_min j (Finset.mem_inter.mp hj).2), by
              have hbdj := abs_lt.mp (hS₁_bd j (Finset.mem_inter.mp hj).2)
              have hbdm := abs_lt.mp (hS₁_bd jm hjm_mem)
              have h2x_lt : 2 * x_eps < Real.pi := by
                linarith only [hx_eps_lt_tau, hsum_lt_pi2, Real.pi_pos]
              linarith only [hbdj.2, hbdm.1, h2x_lt]⟩
          linarith only [hnn]
        have hhh : interactionH β (-w jm) ≤
            ((p_len : ℝ) + ∑ l : Fin m, a l) * interactionH β ((c - 2 * ε) * s) := by
          have h1 : interactionH β (-w jm) ≤ -(a l₁ * interactionH β (φ jm - θ l₁)) := by
            rw [interactionH_neg β (w jm), interactionH_wrapAngle]
            have hnp : 0 ≤ -interactionH β (φ jm - θ l₁) := by
              rw [← interactionH_wrapAngle, ← interactionH_neg]
              have hwmem := wrapAngle_mem_Ico (φ jm - θ l₁)
              exact interactionH_nonneg_of_mem_Icc β _ ⟨by linarith only [hw0],
                by linarith only [hwmem.1]⟩
            have hmul := le_mul_of_one_le_left hnp (ha l₁)
            linarith only [hmul]
          have h2 : ∑ j ∈ (Finset.Iio jm) ∩ S₁, interactionH β (φ jm - φ j) ≤ 0 :=
            Finset.sum_nonpos hh_terms
          have h3 := (abs_le.mp h_outside_sum).1
          linarith only [h1, h2, h3, h_eq_split]
        have hbdm := abs_lt.mp (hS₁_bd jm hjm_mem)
        exact h_mono_recover (neg_pos.mpr hw0) (by linarith only [hbdm.1])
          (hhh.trans_lt h_tight_p)
      have hk_mem_S₁ : k ∈ S₁ := (hS₁_iff k).mpr ⟨le_rfl, hlOf_k⟩
      have htau0 := (tauStar_mem_Ioo hβ).1
      have hwk_eq : w k = wrapAngle (φ k - θ l₁) := rfl
      rw [← hwk_eq]
      rcases lt_trichotomy (w k) 0 with hk_neg | hk_0 | hk_pos
      · have hjm_le := hjm_min k hk_mem_S₁
        have hbd_jm := h_jm_lt (hjm_le.trans_lt hk_neg)
        exact abs_lt.mpr ⟨by linarith only [hbd_jm, hjm_le], by linarith only [htau0, hk_neg]⟩
      · rw [hk_0, abs_zero]; linarith only [htau0]
      · have hjp_le := hjp_max k hk_mem_S₁
        have hbd_jp := h_jp_lt (hk_pos.trans_le hjp_le)
        exact abs_lt.mpr ⟨by linarith only [htau0, hk_pos], by linarith only [hbd_jp, hjp_le]⟩
  have hclust : ∀ k : Fin p_len, ∃ l : Fin m, |wrapAngle (φ k - θ l)| < x_eps := fun k ↦
    let ⟨l, _, hl₂⟩ := h_clust_and_half k; ⟨l, hl₂⟩
  have hneg_diag : ∀ k : Fin p_len,
      deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k) (φ k) < 0 := by
    intro k
    have hZpos := fixedCentersZ_pos β θ hha φ k
    rw [(deriv_fixedCentersField_diag_of_zero β θ a φ k hZpos.ne' (congrFun hcrit k)).deriv]
    obtain ⟨lOf, hlOf_spec⟩ : ∃ lOf : Fin p_len → Fin m,
        ∀ j : Fin p_len, |wrapAngle (φ j - θ (lOf j))| < tauStar β / 2 ∧
          |wrapAngle (φ j - θ (lOf j))| < x_eps :=
      ⟨fun j ↦ (h_clust_and_half j).choose, fun j ↦ (h_clust_and_half j).choose_spec⟩
    have hlOf_half : ∀ j : Fin p_len, |wrapAngle (φ j - θ (lOf j))| < tauStar β / 2 := fun j ↦
      (hlOf_spec j).1
    have hlOf_eps : ∀ j : Fin p_len, |wrapAngle (φ j - θ (lOf j))| < x_eps := fun j ↦
      (hlOf_spec j).2
    let l₁ := lOf k
    obtain ⟨S, hS_sub, hS_iff⟩ : ∃ S : Finset (Fin p_len),
        S ⊆ Finset.Iio k ∧ ∀ j : Fin p_len, j ∈ S ↔ j ∈ Finset.Iio k ∧ lOf j = l₁ :=
      ⟨(Finset.Iio k).filter (fun j ↦ lOf j = l₁), Finset.filter_subset _ _,
        fun j ↦ Finset.mem_filter⟩
    have h_same_g : ∀ j ∈ S, 0 < interactionG β (φ k - φ j) := fun j hj ↦ by
      obtain ⟨_, hj_eq⟩ := (hS_iff j).mp hj
      have h1 : |wrapAngle (φ k - θ l₁)| < tauStar β / 2 := hlOf_half k
      have h2 : |wrapAngle (φ j - θ l₁)| < tauStar β / 2 := by rw [← hj_eq]; exact hlOf_half j
      have h3 : |wrapAngle (φ k - φ j)| < tauStar β := by
        have htri := abs_wrapAngle_sub_le (φ k - θ l₁) (φ j - θ l₁)
        have heq : |wrapAngle (φ k - φ j)| =
            |wrapAngle ((φ k - θ l₁) - (φ j - θ l₁))| := by
          simp [sub_sub_sub_cancel_right]
        linarith only [htri, heq, h1, h2]
      rw [← interactionG_abs_wrapAngle_eq]
      exact interactionG_pos_of_Ico_tauStar ⟨abs_nonneg _, h3⟩
    have hx2_lo : 2 * s < (c - 2 * ε) * s := by
      have : 2 < c - 2 * ε := by linarith only [hc]
      exact mul_lt_mul_of_pos_right this hs_pos
    have hx2_hi : (c - 2 * ε) * s < Real.pi := by
      have : (c - 2 * ε) * s = c * s - 2 * (ε * s) := by ring
      linarith only [this, hc_pi, hx_eps_pos]
    have h_out_j : ∀ j ∈ (Finset.Iio k) \ S,
        interactionG β ((c - 2 * ε) * s) ≤ interactionG β (φ k - φ j) := fun j hj ↦ by
      rw [Finset.mem_sdiff] at hj
      have hlne : lOf j ≠ l₁ := fun heq ↦ hj.2 ((hS_iff j).mpr ⟨hj.1, heq⟩)
      have hsep1 := hsep l₁ (lOf j) (Ne.symm hlne)
      have htri1 := abs_wrapAngle_sub_le (θ l₁ - φ k) (θ (lOf j) - φ k)
      have htri2 := abs_wrapAngle_sub_le (φ k - φ j) (θ (lOf j) - φ j)
      rw [abs_wrapAngle_sub_comm (θ l₁) (φ k),
        abs_wrapAngle_sub_comm (θ (lOf j)) (φ k),
        show (θ l₁ - φ k) - (θ (lOf j) - φ k) = θ l₁ - θ (lOf j) by ring] at htri1
      rw [abs_wrapAngle_sub_comm (θ (lOf j)) (φ j),
        show (φ k - φ j) - (θ (lOf j) - φ j) = φ k - θ (lOf j) by ring] at htri2
      have hk_bd := hlOf_eps k
      have hj_bd := hlOf_eps j
      have h2x_eq : (c - 2 * ε) * s = c * s - 2 * x_eps := by dsimp [x_eps]; ring
      have h_dist_gt : (c - 2 * ε) * s < |wrapAngle (φ k - φ j)| := by
        linarith only [hsep1, htri1, htri2, hk_bd, hj_bd, h2x_eq]
      rw [← interactionG_abs_wrapAngle_eq (u := φ k - φ j)]
      exact (strictMonoOn_interactionG_two_inv_sqrt_pi hβ_gt4).monotoneOn
        (a := (c - 2 * ε) * s) (b := |wrapAngle (φ k - φ j)|)
        ⟨hx2_lo.le, hx2_hi.le⟩ ⟨(hx2_lo.trans h_dist_gt).le, abs_wrapAngle_le_pi _⟩ h_dist_gt.le
    have h_out_l : ∀ l ∈ Finset.univ.erase l₁,
        interactionG β ((c - 2 * ε) * s) ≤ interactionG β (φ k - θ l) := fun l hl ↦ by
      have hsep1 := hsep l₁ l (Ne.symm (Finset.mem_erase.mp hl).1)
      have htri := abs_wrapAngle_sub_le (φ k - θ l) (φ k - θ l₁)
      rw [show (φ k - θ l) - (φ k - θ l₁) = θ l₁ - θ l by ring] at htri
      have hk_bd := hlOf_eps k
      have h2x_eq : (c - 2 * ε) * s = c * s - 2 * x_eps := by dsimp [x_eps]; ring
      have h_dist_gt : (c - 2 * ε) * s < |wrapAngle (φ k - θ l)| := by
        linarith only [hsep1, htri, hk_bd, h2x_eq, hx_eps_pos]
      rw [← interactionG_abs_wrapAngle_eq (u := φ k - θ l)]
      exact (strictMonoOn_interactionG_two_inv_sqrt_pi hβ_gt4).monotoneOn
        (a := (c - 2 * ε) * s) (b := |wrapAngle (φ k - θ l)|)
        ⟨hx2_lo.le, hx2_hi.le⟩ ⟨(hx2_lo.trans h_dist_gt).le, abs_wrapAngle_le_pi _⟩ h_dist_gt.le
    have h_l1_lb : interactionG β x_eps < a l₁ * interactionG β (φ k - θ l₁) := by
      have hg_lt := (strictAntiOn_interactionG_Icc_tauStar hβ)
        (a := |wrapAngle (φ k - θ l₁)|) (b := x_eps)
        ⟨abs_nonneg _, (hlOf_eps k).le.trans hx_eps_lt_tau.le⟩
        ⟨hx_eps_pos.le, hx_eps_lt_tau.le⟩ (hlOf_eps k)
      rw [interactionG_abs_wrapAngle_eq] at hg_lt
      have hg_pos : 0 < interactionG β x_eps :=
        interactionG_pos_of_Ioo_tauStar ⟨hx_eps_pos, hx_eps_lt_tau⟩
      exact hg_lt.trans_le (le_mul_of_one_le_left (hg_pos.trans hg_lt).le (ha l₁))
    have hsum_pos : 0 < ∑ j ∈ Finset.Iio k, interactionG β (φ k - φ j) +
        ∑ l : Fin m, a l * interactionG β (φ k - θ l) := by
      have h1 : ∑ j ∈ Finset.Iio k, interactionG β (φ k - φ j) =
          ∑ j ∈ S, interactionG β (φ k - φ j) +
            ∑ j ∈ (Finset.Iio k) \ S, interactionG β (φ k - φ j) := by
        rw [← Finset.sum_sdiff hS_sub, add_comm]
      have h2 : ∑ l : Fin m, a l * interactionG β (φ k - θ l) =
          a l₁ * interactionG β (φ k - θ l₁) +
            ∑ l ∈ Finset.univ.erase l₁, a l * interactionG β (φ k - θ l) := by
        rw [← Finset.add_sum_erase Finset.univ (fun l ↦ a l * interactionG β (φ k - θ l))
          (Finset.mem_univ l₁)]
      have hs1 : 0 ≤ ∑ j ∈ S, interactionG β (φ k - φ j) :=
        Finset.sum_nonneg fun j hj ↦ (h_same_g j hj).le
      have hs2 : (((Finset.Iio k) \ S).card : ℝ) * interactionG β ((c - 2 * ε) * s) ≤
          ∑ j ∈ (Finset.Iio k) \ S, interactionG β (φ k - φ j) := by
        have hcard_mul : (((Finset.Iio k) \ S).card : ℝ) * interactionG β ((c - 2 * ε) * s) =
            ∑ _j ∈ (Finset.Iio k) \ S, interactionG β ((c - 2 * ε) * s) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcard_mul]
        exact Finset.sum_le_sum fun j hj ↦ h_out_j j hj
      have hs3 : (∑ l ∈ Finset.univ.erase l₁, a l) * interactionG β ((c - 2 * ε) * s) ≤
          ∑ l ∈ Finset.univ.erase l₁, a l * interactionG β (φ k - θ l) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun l hl ↦ mul_le_mul_of_nonneg_left (h_out_l l hl) (hha l)
      have htau_lt_x2 : tauStar β < (c - 2 * ε) * s := by nlinarith only [h_low_tau, hs_pos]
      have hg_neg : interactionG β ((c - 2 * ε) * s) < 0 :=
        interactionG_neg_of_Ioo_tauStar_pi ⟨htau_lt_x2, hx2_hi⟩
      have hcard_le : (((Finset.Iio k) \ S).card : ℝ) ≤ p_len := by
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p_len)
      have hsum_a_le : ∑ l ∈ Finset.univ.erase l₁, a l ≤ ∑ l : Fin m, a l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun l _ _ ↦ hha l
      have h_sum_le : (((Finset.Iio k) \ S).card : ℝ) + ∑ l ∈ Finset.univ.erase l₁, a l ≤
          (p_len : ℝ) + ∑ l : Fin m, a l := by
        linarith only [hcard_le, hsum_a_le]
      have hg_neg_le : interactionG β ((c - 2 * ε) * s) ≤ 0 := hg_neg.le
      have h_mul_ge : ((p_len : ℝ) + ∑ l : Fin m, a l) * interactionG β ((c - 2 * ε) * s) ≤
          (((Finset.Iio k) \ S).card : ℝ) * interactionG β ((c - 2 * ε) * s) +
            (∑ l ∈ Finset.univ.erase l₁, a l) * interactionG β ((c - 2 * ε) * s) := by
        nlinarith only [h_sum_le, hg_neg_le]
      linarith only [h1, h2, hs1, hs2, hs3, h_mul_ge, h_l1_lb, h_N_g_bd]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (inv_pos.mpr hZpos)) hsum_pos
  exact ⟨hclust, hneg_diag⟩

/-- **Main equilibrium dichotomy & clustering lemma**: for any prefix length `p_len ≤ n`, every
critical point `u` of the fixed-centers system with nonpositive diagonal derivatives is clustered
within `ε * β ^ (-1 / 2 : ℝ)` of `θ` and strictly strongly stable. -/
theorem fixedCenters_critPt_clustered_and_stable {m n p_len : ℕ} (hm : 0 < m) {β ε c : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (hc : 2 + 2 * ε < c)
    (hp : p_len ≤ n)
    (h_ineq_h : ((n : ℝ) + ∑ j : Fin m, a j) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -((n : ℝ) + ∑ j : Fin m, a j) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ)))
    {φ : Fin p_len → ℝ} (hcrit : fixedCentersField β θ a φ = 0)
    (hnonpos : ∀ k : Fin p_len,
      deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k) (φ k) ≤ 0) :
    (∀ k : Fin p_len, ∃ j : Fin m, |wrapAngle (φ k - θ j)| < ε * β ^ (-1 / 2 : ℝ)) ∧
      (∀ k : Fin p_len,
        deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update φ k s) k) (φ k) < 0) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with hm1 | hm2
  · have hm_eq1 : m = 1 := hm1.symm
    subst hm_eq1
    obtain ⟨hw, hneg⟩ := fixedCenters_critPt_m_eq_one hβ θ a (ha 0) hcrit hnonpos
    refine ⟨fun k ↦ ⟨0, ?_⟩, hneg⟩
    rw [hw k, abs_zero]
    exact mul_pos hε (Real.rpow_pos_of_pos hβ _)
  · exact fixedCenters_critPt_m_ge_two hm2 hβ hε θ a ha hsep hc
      (by linarith [show (p_len : ℝ) ≤ n from by exact_mod_cast hp])
      h_ineq_h h_ineq_g hcrit hnonpos

/-- **Hyperbolic dichotomy for all prefix truncations** of the fixed-centers sequential flow. -/
theorem fixedCenters_prefix_dichotomy {m n : ℕ} (hm : 0 < m) {β ε c : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (θ a : Fin m → ℝ) (ha : ∀ j : Fin m, 1 ≤ a j)
    (hsep : ∀ i j : Fin m, i ≠ j → c * β ^ (-1 / 2 : ℝ) < |wrapAngle (θ i - θ j)|)
    (hc : 2 + 2 * ε < c)
    (h_ineq_h : ((n : ℝ) + ∑ j : Fin m, a j) *
        interactionH β ((c - 1 - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionH β (ε * β ^ (-1 / 2 : ℝ)))
    (h_ineq_g : -((n : ℝ) + ∑ j : Fin m, a j) *
        interactionG β ((c - 2 * ε) * β ^ (-1 / 2 : ℝ)) <
      interactionG β (ε * β ^ (-1 / 2 : ℝ))) :
    ∀ (p_len : ℕ) (hp : p_len ≤ n) (p : Fin p_len → ℝ),
      seqGradPrefixField (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i)
        p_len hp p = 0 →
      IsStronglyStableCritPt
          (seqGradPrefixField (fixedCentersE β θ a)
            (fun i φ ↦ fixedCentersZ β θ a φ i) p_len hp) p ∨
        IsStronglyUnstableCritPt
          (seqGradPrefixField (fixedCentersE β θ a)
            (fun i φ ↦ fixedCentersZ β θ a φ i) p_len hp) p := by
  intro p_len hp p hp0
  have hha : ∀ j : Fin m, 0 ≤ a j := fun j ↦ by linarith [ha j]
  have hZ_bds : ∀ (k : Fin n) (φ : Fin n → ℝ),
      (1 / 2 : ℝ) < fixedCentersZ β θ a φ k ∧
        fixedCentersZ β θ a φ k < (n : ℝ) + ∑ j : Fin m, a j + 1 := fun k φ ↦
    ⟨by linarith [one_le_fixedCentersZ β θ hha φ k],
      by linarith [fixedCentersZ_le_total hβ.le θ hha φ k]⟩
  have hcd := contDiff_one_seqGradPrefixField (fun k ↦ (fixedCentersE_contDiff β θ a k).of_le
      (by norm_cast)) (fun k ↦ (fixedCentersZ_contDiff β θ a k).of_le (by norm_cast))
    (by norm_num : (0 : ℝ) < 1 / 2) hZ_bds p_len hp
  have hdiff : DifferentiableAt ℝ
      (seqGradPrefixField (fixedCentersE β θ a)
        (fun i φ ↦ fixedCentersZ β θ a φ i) p_len hp) p :=
    (hcd.differentiable one_ne_zero p)
  have h_causal := causal_seqGradPrefixField (fixedCentersE_causal β θ a)
    (fixedCentersZ_causal β θ a) p_len hp
  by_cases hpos : ∃ k : Fin p_len,
      0 < deriv (fun s : ℝ ↦
        seqGradPrefixField (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i) p_len hp
          (Function.update p k s) k) (p k)
  · right
    exact (isStronglyUnstableCritPt_causal_iff hdiff h_causal).mpr ⟨hp0, hpos⟩
  · left
    push Not at hpos
    have hcrit_fc : fixedCentersField β θ a p = 0 := by
      ext k; rw [← seqGradPrefixField_fixedCenters_eq hβ.ne' θ a p_len hp p k, hp0]
    have hnonpos_fc : ∀ k : Fin p_len,
        deriv (fun s : ℝ ↦ fixedCentersField β θ a (Function.update p k s) k) (p k) ≤ 0 := by
      intro k
      have heq : (fun s : ℝ ↦ fixedCentersField β θ a (Function.update p k s) k) =
          fun s : ℝ ↦
            seqGradPrefixField (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i)
              p_len hp (Function.update p k s) k :=
        funext fun s ↦ (seqGradPrefixField_fixedCenters_eq hβ.ne' θ a p_len hp _ k).symm
      rw [heq]; exact hpos k
    have hneg_fc := (fixedCenters_critPt_clustered_and_stable hm hβ hε θ a ha hsep hc hp
      h_ineq_h h_ineq_g hcrit_fc hnonpos_fc).2
    refine (isStronglyStableCritPt_causal_iff hdiff h_causal).mpr ⟨hp0, fun k ↦ ?_⟩
    have heq : (fun s : ℝ ↦
        seqGradPrefixField (fixedCentersE β θ a) (fun i φ ↦ fixedCentersZ β θ a φ i)
          p_len hp (Function.update p k s) k) =
        fun s : ℝ ↦ fixedCentersField β θ a (Function.update p k s) k :=
      funext fun s ↦ seqGradPrefixField_fixedCenters_eq hβ.ne' θ a p_len hp _ k
    rw [heq]; exact hneg_fc k

end DichotomyProof

end Papers.arxiv_2411_04990
