module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Nugent, Susana N. Gomes,
   Marie-Therese Wolfram, "Steering opinion dynamics through control of social networks",
   arXiv:2404.09849 (v1), https://arxiv.org/abs/2404.09849. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_09849.NonEmptyBandMarch

/-!
# Controllability from a Non-Empty Initial Network (`arXiv:2404.09849v1`)

Formalizes Theorem 3.1 (`\label{Theorem: Controllability from non-empty intial network}`,
`main.tex` lines 309–370) of Andrew Nugent, Susana N. Gomes, and Marie-Therese Wolfram, *"Steering
opinion dynamics through control of social networks"* (`arXiv:2404.09849v1`), proved under
standard Lean axioms.

## Source correspondence

- `main.tex` lines 309–370:
  `exists_control_reachesConsensusAt_of_nonEmpty`, `controllability_nonEmpty_intended_witness`.

## Formalization Notes

None in this module.
-/

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2404_09849

section Helpers
variable {N : ℕ} {φ : ℝ → ℝ} {L_φ : ℝ≥0} {m : MCtrl}

private lemma abs_tri3 (a b c d : ℝ) : |a - d| ≤ |a - b| + |b - c| + |c - d| := by
  linarith [abs_sub_le a b d, abs_sub_le b c d]
private lemma memF {N : ℕ} {p : Fin N → Prop} [DecidablePred p] {i : Fin N} (h : p i) :
    i ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

private def Step1Inv {R : ℝ} (cfg : BandCfg φ m R N) (m_ab m_mid x_star : ℝ)
    (a b : Fin N) (hab : a.val < b.val) (x₂ : Fin N → ℝ) (w₂ : Fin N → Fin N → ℝ) : Prop :=
  IsBoundedOpinion x₂ ∧ IsNetworkWeight w₂ ∧ vecDiameter x₂ ≤ cfg.D_cap ∧
  ChainL m a w₂ ∧ ChainR m b w₂ ∧ OffEdgeLe a b cfg.δ₀ w₂ ∧
  (∀ i : Fin N, i.val ≤ a.val → |x₂ i - x₂ a| ≤ cfg.η) ∧
  (∀ i : Fin N, b.val ≤ i.val → |x₂ i - x₂ b| ≤ cfg.η) ∧
  x₂ a ≤ x_star - (3 / 4 : ℝ) * m_ab ∧ x_star + (3 / 4 : ℝ) * m_ab ≤ x₂ b ∧
  (∀ i : Fin N, a.val < i.val → i.val < b.val → |x₂ i - x_star| ≤ R / 4 - m_mid / 2) ∧
  x₂ ⟨a.val + 1, by omega⟩ - x₂ a ≤ rStar φ - 3 * cfg.δ_buf ∧
  x₂ b - x₂ ⟨b.val - 1, by omega⟩ ≤ rStar φ - 3 * cfg.δ_buf

private lemma phase0_and_step1 {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R)
    (cfg : BandCfg φ m R N) {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ} {x_star : ℝ}
    (hx₀ : IsAdmissibleInitial φ x₀ x_star) (hw₀ : IsNetworkWeight w₀) (a b : Fin N)
    (hab : a.val < b.val) (hmid_eq : ∀ i : Fin N, a.val < i.val → i.val < b.val → x₀ i = x_star)
    {m_mid m_ab m_chain m_end : ℝ} (hD_eq : cfg.D_cap = vecDiameter x₀) (hD_pos : 0 < cfg.D_cap)
    (hm_mid_eq : m_mid = R / 4 - cfg.D_cap * ((N : ℝ) - 1) / m.S)
    (hm_ab_eq : m_ab = min (x_star - x₀ a - cfg.D_cap * (inDegree w₀ a - 1) / m.S)
      (x₀ b - x_star - cfg.D_cap * (inDegree w₀ b - 1) / m.S))
    (hm_chain_bd : ∀ j : ℕ, (hj : j + 1 < N) → m_chain ≤ rStar φ -
      |x₀ ⟨j + 1, hj⟩ - x₀ ⟨j, by omega⟩| -
      cfg.D_cap * (inDegree w₀ ⟨j, by omega⟩ + inDegree w₀ ⟨j + 1, hj⟩ - 2) / m.S)
    (hbuf_ch : 4 * cfg.δ_buf ≤ m_chain) (hm_end_ab : 4 * m_end ≤ m_ab)
    (hΔ_eta1 : errD N cfg.δ₀ m.S / (m.wP * cfg.c₀ / N) ^ N + errD N cfg.δ₀ m.S ≤ cfg.η / 12)
    (hΔ_etaN : N * errD N cfg.δ₀ m.S ≤ cfg.η / 12)
    (hΔ_buf : 16 * N * errD N cfg.δ₀ m.S ≤ cfg.δ_buf)
    (hΔ_end : 8 * N * errD N cfg.δ₀ m.S ≤ m_end)
    (hΔ_mid : 8 * N * errD N cfg.δ₀ m.S ≤ m_mid) :
    CanSteer φ m x₀ w₀ (fun x₂ w₂ ↦ Step1Inv cfg m_ab m_mid x_star a b hab x₂ w₂) := by
  classical
  have hS := m.hS; obtain ⟨hx_bdd, _, _, _⟩ := isAdmissibleInitial_iff.mp hx₀
  have hδ₀_pos := cfg.hδ₀_pos; have hη_pos := cfg.hη_pos
  have hr_pos := rStar_pos hφ.isInteractionFunction
  have hDc_nn : 0 ≤ cfg.D_c := by linarith [cfg.hDc_ge2]
  let Δ := errD N cfg.δ₀ m.S; have hΔ_nn : 0 ≤ Δ := by positivity
  have hNΔ : 0 ≤ (N : ℝ) * Δ := by positivity
  obtain ⟨x₁, w₁, hsteer0, hx₁, hw₁, hD₁_le, _, hw₁_le, hdisp0_raw, _, _⟩ :=
    erase_freeze_step hφ.isInteractionFunction hx_bdd hw₀ (fun _ _ ↦ False) hδ₀_pos cfg.hδ₀_le
  have hD₁ : vecDiameter x₁ ≤ cfg.D_cap := hD_eq ▸ hD₁_le
  have hdisp0 (i : Fin N) : |x₁ i - x₀ i| ≤ cfg.D_cap * (inDegree w₀ i - 1) / m.S := by
    simpa [hD_eq] using hdisp0_raw i (fun _ ↦ not_false)
  have hx₁_a : x₁ a ≤ x_star - m_ab := by
    rw [hm_ab_eq]; linarith only [(abs_le.mp (hdisp0 a)).2, min_le_left
      (x_star - x₀ a - cfg.D_cap * (inDegree w₀ a - 1) / m.S)
      (x₀ b - x_star - cfg.D_cap * (inDegree w₀ b - 1) / m.S)]
  have hx₁_b : x_star + m_ab ≤ x₁ b := by
    rw [hm_ab_eq]; linarith only [(abs_le.mp (hdisp0 b)).1, min_le_right
      (x_star - x₀ a - cfg.D_cap * (inDegree w₀ a - 1) / m.S)
      (x₀ b - x_star - cfg.D_cap * (inDegree w₀ b - 1) / m.S)]
  have hx₁_mid (i : Fin N) (hai : a.val < i.val) (hib : i.val < b.val) :
      |x₁ i - x_star| ≤ R / 4 - m_mid := by
    have h1 := hdisp0 i; rw [hmid_eq i hai hib] at h1; rw [hm_mid_eq]
    exact (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hw₀.inDegree_sub_one_le i) hD_pos.le) hS.le)).trans_eq (by ring)
  have hx₁_ch (j : ℕ) (hj : j + 1 < N) :
      |x₁ ⟨j + 1, hj⟩ - x₁ ⟨j, by omega⟩| ≤ rStar φ - m_chain := by
    let j0 : Fin N := ⟨j, by omega⟩; let j1 : Fin N := ⟨j + 1, hj⟩
    have htri := abs_tri3 (x₁ j1) (x₀ j1) (x₀ j0) (x₁ j0); rw [abs_sub_comm (x₀ j0)] at htri
    linarith only [htri, hdisp0 j0, hdisp0 j1, hm_chain_bd j hj,
      show cfg.D_cap * (inDegree w₀ j0 - 1) / m.S + cfg.D_cap * (inDegree w₀ j1 - 1) / m.S =
        cfg.D_cap * (inDegree w₀ j0 + inDegree w₀ j1 - 2) / m.S by ring]
  have h4N : 4 * (N : ℝ) ^ 2 * cfg.δ₀ / m.S = 2 * N * Δ := by dsimp [Δ]; ring
  have hstep1a := gather_prefix_nonEmpty (m := m) hφ.isInteractionFunction hx₁ hw₁ a.val a.isLt
    (fun _ _ ↦ False) (fun _ _ h ↦ h.elim) ∅ (fun _ hi ↦ absurd hi (Finset.notMem_empty _))
    (fun _ hi _ _ h ↦ h) (L_box := 0) (U_box := 0) hδ₀_pos (by positivity : 0 < cfg.η / 3)
    hDc_nn cfg.hc₀_pos cfg.hc₀_lb (fun i j hij _ ↦ hw₁_le i j hij not_false)
    (fun _ hi ↦ absurd hi (Finset.notMem_empty _))
    (fun j hj ↦ by
      linarith only [hx₁_ch j (by omega), hbuf_ch, cfg.hη_buf, h4N, hΔ_buf, hNΔ, cfg.hDc_ge])
    (by linarith only [hΔ_eta1, hη_pos])
  refine canSteer_trans hφ.isInteractionFunction (canSteer_trans hφ.isInteractionFunction
    (canSteer_with_diam hφ.isInteractionFunction hsteer0) (by
      rintro _ _ ⟨⟨rfl, rfl⟩, _⟩; exact canSteer_with_diam hφ.isInteractionFunction hstep1a)) ?_
  rintro x_a w_a ⟨⟨hxa_b, hwa_b, hwa_ch, _, hwa_le, hxa_eta, hxa_stat, _⟩, hDa⟩
  have haN : (a.val : ℝ) * Δ ≤ N * Δ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr a.isLt.le) hΔ_nn
  have hstep1b := gather_suffix_nonEmpty (m := m) hφ.isInteractionFunction hxa_b hwa_b b
    (fun i j ↦ i.val < a.val ∧ j.val = i.val + 1)
    (fun i j ⟨h1, _⟩ ↦ ⟨by omega, Fin.ne_of_val_ne (by omega)⟩)
    (Finset.univ.filter fun i : Fin N ↦ i.val ≤ a.val)
    (fun i hi ↦ by have := (Finset.mem_filter.mp hi).2; omega)
    (fun i hi q hq ⟨h1, _⟩ ↦ hq (memF (by have := (Finset.mem_filter.mp hi).2; omega)))
    (L_box := x_a a - cfg.η / 3) (U_box := x_a a + cfg.η / 3) hδ₀_pos
    (by positivity : 0 < cfg.η / 2) hDc_nn cfg.hc₀_pos cfg.hc₀_lb
    (fun i j hij hnf ↦ hwa_le i j hij not_false hnf)
    (fun i hi ↦ mem_Icc_of_abs_sub_le (hxa_eta i (Finset.mem_filter.mp hi).2))
    (fun j _ hj2 ↦ by
      have htri := abs_tri3 (x_a ⟨j + 1, hj2⟩) (x₁ ⟨j + 1, hj2⟩) (x₁ ⟨j, by omega⟩)
        (x_a ⟨j, by omega⟩)
      rw [abs_sub_comm (x₁ ⟨j, by omega⟩)] at htri
      linarith only [hxa_stat ⟨j + 1, hj2⟩ (by dsimp; omega) (fun _ ↦ not_false),
        hxa_stat ⟨j, by omega⟩ (by dsimp; omega) (fun _ ↦ not_false), hx₁_ch j hj2, htri, haN,
        h4N, hΔ_buf, hbuf_ch, cfg.hη_buf, hNΔ, cfg.hDc_ge]) (by linarith only [hΔ_eta1, hη_pos])
  refine canSteer_trans hφ.isInteractionFunction
    (canSteer_with_diam hφ.isInteractionFunction hstep1b) ?_
  rintro x₂ w₂ ⟨⟨hx₂, hw₂, hw2_chR, hw2_frz, hw2_le, hx2_etaB, hx2_stat, hx2_box⟩, hD₂⟩
  have hN_ab : 2 * (N : ℝ) * Δ ≤ m_ab / 4 := by linarith only [hΔ_end, hm_end_ab, hNΔ]
  refine canSteer_refl hφ.isInteractionFunction hx₂ hw₂ ⟨hx₂, hw₂, hD₂.trans (hDa.trans hD₁),
    fun j hj ↦ by rw [hw2_frz _ _ ⟨hj, rfl⟩]; exact hwa_ch j hj, hw2_chR, hw2_le, fun i hi ↦ by
      have hbi := hx2_box i (memF hi); have hba := hx2_box a (memF le_rfl)
      exact (abs_sub_le_of_Icc hbi hba).trans (by linarith only [hΔ_etaN, hη_pos]),
    fun i hi ↦ (hx2_etaB i hi).trans (by linarith only [hη_pos]),
    by linarith only [(abs_le.mp (hxa_stat a le_rfl (fun _ ↦ not_false))).2,
        (abs_le.mp (hx2_stat a hab.le (fun q ⟨h1, _⟩ ↦ by omega))).2, haN, hN_ab, hx₁_a],
    by linarith only [(abs_le.mp (hxa_stat b hab.le (fun _ ↦ not_false))).1,
        (abs_le.mp (hx2_stat b le_rfl (fun q ⟨h1, _⟩ ↦ by omega))).1, haN, hN_ab, hx₁_b],
    fun i hai hib ↦ by
      have h1 := abs_le.mp (hx₁_mid i hai hib)
      have h2 := abs_le.mp (hxa_stat i hai.le (fun _ ↦ not_false))
      have h3 := abs_le.mp (hx2_stat i hib.le (fun q ⟨h1, _⟩ ↦ by omega))
      exact abs_le.mpr ⟨by linarith only [h1.1, h2.1, h3.1, haN, hΔ_mid, hNΔ],
        by linarith only [h1.2, h2.2, h3.2, haN, hΔ_mid, hNΔ]⟩,
    by linarith only [(abs_le.mp (hxa_stat ⟨a.val + 1, by omega⟩ (by dsimp; omega)
          (fun _ ↦ not_false))).2, (abs_le.mp (hxa_stat a le_rfl (fun _ ↦ not_false))).1,
        (abs_le.mp (hx2_stat ⟨a.val + 1, by omega⟩ (by dsimp; omega)
          (fun q ⟨hq1, _⟩ ↦ by dsimp at hq1; omega))).2,
        (abs_le.mp (hx2_stat a hab.le (fun q ⟨hq1, _⟩ ↦ by omega))).1,
        (abs_le.mp (hx₁_ch a.val (by omega))).2, haN, hΔ_buf, hbuf_ch, cfg.hη_buf, hNΔ],
    by have hgap := (abs_le.mp (hx₁_ch (b.val - 1) (by have := b.isLt; omega))).2
       rw [show (⟨b.val - 1 + 1, by have := b.isLt; omega⟩ : Fin N) = b from
         Fin.ext (by dsimp; omega)] at hgap
       linarith only [(abs_le.mp (hxa_stat b hab.le (fun _ ↦ not_false))).2,
         (abs_le.mp (hxa_stat ⟨b.val - 1, by omega⟩ (by dsimp; omega) (fun _ ↦ not_false))).1,
         (abs_le.mp (hx2_stat b le_rfl (fun q ⟨hq1, _⟩ ↦ by omega))).2,
         (abs_le.mp (hx2_stat ⟨b.val - 1, by omega⟩ (by dsimp; omega)
           (fun q ⟨hq1, _⟩ ↦ by dsimp at hq1; omega))).1,
         hgap, haN, hΔ_buf, hbuf_ch, cfg.hη_buf, hNΔ]⟩

private lemma step2_two_marches {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R)
    (cfg : BandCfg φ m R N) (a b : Fin N) (hab : a.val < b.val)
    {x₂ : Fin N → ℝ} {w₂ : Fin N → Fin N → ℝ} {x_star m_tgt m_mid m_end m_ab : ℝ} (K : ℕ)
    (hstep1 : Step1Inv cfg m_ab m_mid x_star a b hab x₂ w₂)
    (hΔ_bds : 32 * N * errD N cfg.δ₀ m.S ≤ rStar φ ∧ 16 * N * errD N cfg.δ₀ m.S ≤ cfg.δ_buf ∧
      8 * N * errD N cfg.δ₀ m.S ≤ m_mid ∧ 8 * N * errD N cfg.δ₀ m.S ≤ m_end)
    (hK : 2 / (rStar φ / 16) < (K : ℝ)) (hK_delta : K * ((N + 2) * errD N cfg.δ₀ m.S) ≤ m_tgt)
    (hm_tgt : m_tgt ≤ R / 128 ∧ m_tgt ≤ cfg.δ_buf / 8 ∧ m_tgt ≤ m_mid / 8 ∧ m_tgt ≤ m_end / 4)
    (hm_end : 2 * m_end ≤ R / 16 ∧ 4 * m_end ≤ m_ab) (hm_ab_pos : 0 < m_ab)
    (hm_mid_lt : m_mid < R / 4) (hN_ge2 : 2 ≤ N) (hxs_bd : x_star ∈ Icc (-1 : ℝ) 1) :
    CanSteer φ m x₂ w₂ fun x_R w_R ↦ FinalInv R x_star cfg.δ₀ m_end a b x_R w_R := by
  rcases hstep1 with ⟨hx₂, hw₂, hD₂, hw2_ch, _, hw2_le, hx2_etaA, hx2_etaB, hx2_a, hx2_b,
    hx2_mid, hx2_gapL, hx2_gapR⟩
  have hS := m.hS; have hδ₀_pos := cfg.hδ₀_pos; have hη_pos := cfg.hη_pos
  have ⟨hΔ_r32, hΔ_buf, hΔ_mid, hΔ_end⟩ := hΔ_bds; have : NeZero N := ⟨by omega⟩
  let Δ := errD N cfg.δ₀ m.S; have hΔ_pos : 0 < Δ := by positivity
  have hΔ_nn := hΔ_pos.le
  have hN_ge2_R : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
  have hR_pos := hφ.radius_pos; have hR_le_r := radius_le_rStar hφ; have hw_plus_pos := m.wP_pos
  have h2K : 2 < (K : ℝ) * (rStar φ / 16) :=
    (div_lt_iff₀ (div_pos (rStar_pos hφ.isInteractionFunction) (by norm_num))).mp hK
  have hη_R : cfg.η ≤ R / 64 := cfg.hη_le.trans (min_le_left _ _)
  have hm_r : m_tgt ≤ rStar φ / 128 := hm_tgt.1.trans (by linarith only [hR_le_r, hR_pos])
  have hN2_R : (N + 2 : ℝ) * Δ ≤ R / 64 :=
    cfg.hΔ_min.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hN1_le : (N + 1 : ℝ) * Δ ≤ (N + 2) * Δ := mul_le_mul_of_nonneg_right (by linarith) hΔ_nn
  have hN1_mid : (N + 1 : ℝ) * Δ ≤ m_mid / 4 := by
    nlinarith only [show (N + 1 : ℝ) ≤ 2 * N by linarith only [hN_ge2_R], hΔ_nn, hΔ_mid]
  have hN2_end : (N + 2 : ℝ) * Δ ≤ m_end / 4 := by
    nlinarith only [show (N + 2 : ℝ) ≤ 2 * N by linarith only [hN_ge2_R], hΔ_nn, hΔ_end]
  have h2N1_buf : 2 * ((N + 1 : ℝ) * Δ) ≤ cfg.δ_buf / 4 := by
    nlinarith only [show (N + 1 : ℝ) ≤ 2 * N by linarith only [hN_ge2_R], hΔ_nn, hΔ_buf]
  have hΔ_end4 : Δ ≤ m_end / 4 :=
    (le_mul_of_one_le_left hΔ_nn (by linarith only [hN_ge2_R])).trans hN2_end
  have hm_mid_pos : 0 < m_mid := lt_of_lt_of_le (by positivity) hΔ_mid
  have hbuf_pos : 0 < cfg.δ_buf := by linarith only [hη_pos, cfg.hη_buf]
  let mL : Fin N := ⟨a.val + 1, by omega⟩; let mR : Fin N := ⟨b.val - 1, by omega⟩
  have hK_a : x_star - (7 / 16 : ℝ) * R - K * (rStar φ / 16) ≤ x₂ a := by
    linarith only [((isBoundedOpinion_iff.mp hx₂) a).1, hxs_bd.2, h2K, hR_pos]
  have hx2_L_ge : x_star - R / 4 + m_tgt ≤ x₂ mL :=
    (eq_or_lt_of_le (Nat.succ_le_of_lt hab)).elim
      (fun h1 ↦ by
        rw [show mL = b from Fin.ext h1]; linarith only [hx2_b, hm_ab_pos, hm_tgt.1, hR_pos])
      (fun h2 ↦ by
        linarith only [(abs_le.mp (hx2_mid mL (by dsimp [mL]; omega) h2)).1,
          hm_tgt.2.2.1, hm_mid_pos])
  have hx2_R_le : x₂ mR ≤ x_star + R / 4 - m_mid / 2 :=
    (eq_or_lt_of_le (Nat.succ_le_of_lt hab)).elim
      (fun h1 ↦ by rw [show mR = a from Fin.ext (by dsimp [mR]; omega)]
                   linarith only [hx2_a, hm_ab_pos, hm_mid_lt, hR_pos])
      (fun h2 ↦ by
        linarith only [(abs_le.mp (hx2_mid mR (by dsimp [mR]; omega) (by dsimp [mR]; omega))).2])
  refine canSteer_trans hφ.isInteractionFunction (march_left_to_band hφ cfg a b mL hab
    (by dsimp [mL]; omega) (fun _ _ _ ↦ by dsimp [mL]; omega) hx₂ hw₂ K hD₂ hK_a hK_delta
    hw2_ch hw2_le hx2_etaA (L_box := x₂ b - cfg.η) (U_box := x₂ b + cfg.η)
    (fun i hi ↦ mem_Icc_of_abs_sub_le (hx2_etaB i hi))
    hx2_L_ge (by dsimp [mL]; linarith only [hx2_gapL, hbuf_pos])) ?_
  rintro x₃ w₃ ⟨⟨hx₃, hw₃, hD₃, hw3_ch, _, hw3_le, hx3_etaA, hx3_stat, hx3_boxB⟩,
    hx3_a_band, hx3_a_ge⟩
  refine canSteer_trans hφ.isInteractionFunction (regather_suffix_after_march_left
    hφ.isInteractionFunction cfg a b hab hx₃ hw₃ hD₃ hΔ_r32 hm_r hN_ge2 hw3_ch hw3_le hx3_etaA
    (c_B := x₂ b) (fun i hi ↦ let h := hx3_boxB i hi; ⟨by linarith [h.1], by linarith [h.2]⟩)) ?_
  rintro x₃' w₃' ⟨hx3', hw3', hD3', hw3'_ch, hw3'_chR, hw3'_le, hx3'_etaB, hx3'_boxA, hx3'_stat⟩
  have hK_b' : x₃' b ≤ x_star + (7 / 16 : ℝ) * R + K * (rStar φ / 16) := by
    linarith only [((isBoundedOpinion_iff.mp hx3') b).2, hxs_bd.1, h2K, hR_pos]
  have ha_le_R : a.val ≤ mR.val := by dsimp [mR]; omega
  have hm_tgt_nn : 0 ≤ m_tgt :=
    (mul_nonneg (Nat.cast_nonneg K) (mul_nonneg (by positivity) hΔ_nn)).trans hK_delta
  have hR_ub_mid : x₃ mR ≤ x_star + R / 4 - m_tgt - (N + 1) * Δ ∧ x₂ mR ≤ x₃ mR + m_tgt := by
    rcases eq_or_lt_of_le ha_le_R with hRa | hRa
    · rw [Fin.ext hRa.symm]
      have hmax : max (x_star - R / 16) (x₂ a) ≤ x_star :=
        max_le (by linarith only [hR_pos]) (by linarith only [hx2_a, hm_end.2, hΔ_end4, hΔ_nn])
      exact ⟨by linarith only [hx3_a_band.2, hmax, hN1_le, hN2_R, hm_tgt.1, hR_pos],
        by linarith only [hx3_a_ge, hm_tgt_nn]⟩
    · have h3 := abs_le.mp (hx3_stat mR hRa (fun q ⟨hq1, _⟩ ↦ by dsimp [mR] at hq1; omega))
      exact ⟨by linarith only [h3.2, hK_delta, hx2_R_le, hm_tgt.2.2.1, hN1_mid],
        by linarith only [h3.1, hK_delta]⟩
  have hR_ub' : x₃' mR ≤ x_star + R / 4 - m_tgt := by
    linarith only [(abs_le.mp (hx3'_stat mR ha_le_R (by dsimp [mR]; omega))).2, hR_ub_mid.1]
  have hR_gap' : x₃' b - x₃' mR ≤ rStar φ - cfg.δ_buf := by
    linarith only [(abs_le.mp (hx3'_stat b hab.le le_rfl)).2,
      (abs_le.mp (hx3'_stat mR ha_le_R (by dsimp [mR]; omega))).1,
      (abs_le.mp (hx3_stat b hab (fun q ⟨h1, _⟩ ↦ by omega))).2,
      hK_delta, hR_ub_mid.2, hx2_gapR, hm_tgt.2.1, h2N1_buf, hbuf_pos]
  refine canSteer_trans hφ.isInteractionFunction (march_right_to_band hφ cfg a b mR hab
    (by dsimp [mR]; omega) (fun _ _ ↦ by dsimp [mR]; omega) hx3' hw3' K hD3' hK_b' hK_delta
    hw3'_chR hw3'_le hx3'_etaB (L_box := x₃ a - cfg.η - (N + 1) * Δ)
    (U_box := x₃ a + cfg.η + (N + 1) * Δ) hx3'_boxA hR_ub' hR_gap') ?_
  rintro x₄ w₄ ⟨⟨hx₄, hw₄, _, hw4_chR, hw4_ch, hw4_le, hx4_etaB, hx4_stat, hx4_boxA⟩, hx4_b_band, _⟩
  have hm_end_pos : 0 < m_end := by linarith only [hΔ_end4, hΔ_pos]
  have hxa4_ub : x₄ a ≤ x_star - m_end - Δ := by
    have hmax : max (x_star - R / 16) (x₂ a) ≤ x_star - 2 * m_end :=
      max_le (by linarith only [hm_end.1]) (by linarith only [hx2_a, hm_end.2, hm_end_pos])
    linarith only [(abs_le.mp (hx4_stat a hab (fun q ⟨h1, _⟩ ↦ by omega))).2,
      (abs_le.mp (hx3'_stat a le_rfl hab.le)).2, hx3_a_band.2, hmax, hK_delta, hm_tgt.2.2.2,
      hN1_le, hN2_end, hΔ_end4]
  have hxb4_lb : x_star + m_end + Δ ≤ x₄ b := by
    have hmin : x_star + 2 * m_end ≤ min (x_star + R / 16) (x₃' b) :=
      le_min (by linarith only [hm_end.1]) (by
        linarith only [hx2_b, hm_end.2, hm_end_pos,
          (abs_le.mp (hx3_stat b hab (fun q ⟨_, _⟩ ↦ by omega))).1,
          (abs_le.mp (hx3'_stat b hab.le le_rfl)).1, hK_delta, hm_tgt.2.2.2,
          hN1_le, hN2_end, hΔ_end4])
    linarith only [hx4_b_band.1, hmin, hΔ_end4, hm_end_pos]
  have hD4_lt : vecDiameter x₄ < R := by
    have hlo : x_star - (7 / 16 : ℝ) * R - m_tgt - (N + 1) * Δ - cfg.η ≤ vecMin x₄ :=
      le_vecMin_iff.mpr fun i ↦ by
        rcases le_or_gt i.val a.val with hia | hai
        · linarith only [(hx4_boxA i hia).1, hx3_a_band.1, hK_delta]
        · by_cases hib : i.val < b.val
          · linarith only [(abs_le.mp (hx2_mid i hai hib)).1,
              (abs_le.mp (hx3_stat i hai (fun q ⟨h1, _⟩ ↦ by omega))).1,
              (abs_le.mp (hx3'_stat i hai.le hib.le)).1,
              (abs_le.mp (hx4_stat i hib (fun q ⟨h1, _⟩ ↦ by omega))).1,
              hK_delta, hm_tgt.2.2.1, hN1_mid, hR_pos, hm_tgt_nn, hN1_le, hΔ_nn, hη_pos]
          · have hN1_nn : 0 ≤ (N + 1 : ℝ) * Δ := by positivity
            linarith only [(abs_le.mp (hx4_etaB i (not_lt.mp hib))).1, hxb4_lb, hm_end_pos,
              hΔ_nn, hR_pos, hm_tgt_nn, hN1_nn]
    have hhi : vecMax x₄ ≤ x_star + (7 / 16 : ℝ) * R + cfg.η := vecMax_le_iff.mpr fun i ↦ by
      rcases lt_or_ge i.val b.val with hib | hbi
      · by_cases hia : i.val ≤ a.val
        · have h2 : max (x_star - R / 16) (x₂ a) ≤ x_star :=
            max_le (by linarith only [hR_pos]) (by linarith only [hx2_a, hm_end.2, hm_end_pos])
          linarith only [(hx4_boxA i hia).2, hx3_a_band.2, h2, hK_delta, hm_tgt.1,
            hN1_le, hN2_R, hR_pos]
        · linarith only [(abs_le.mp (hx2_mid i (not_le.mp hia) hib)).2,
            (abs_le.mp (hx3_stat i (not_le.mp hia) (fun q ⟨h1, _⟩ ↦ by omega))).2,
            (abs_le.mp (hx3'_stat i (not_lt.mp (fun h ↦ hia h.le)) hib.le)).2,
            (abs_le.mp (hx4_stat i hib (fun q ⟨h1, _⟩ ↦ by omega))).2,
            hK_delta, hm_tgt.2.2.1, hN1_mid, hR_pos, hη_pos]
      · linarith only [(abs_le.mp (hx4_etaB i hbi)).2, hx4_b_band.2]
    rw [vecDiameter_apply]; linarith only [hlo, hhi, hm_tgt.1, hN1_le, hN2_R, hη_R, hR_pos]
  refine canSteer_trans hφ.isInteractionFunction (connect_middle_to_a hφ.isInteractionFunction
    a b hab hx₄ hw₄ hδ₀_pos hw4_le) ?_
  rintro x₅ w₅ ⟨hx₅, hw₅, hD₅, hw5_ch, hw5_chR, hw5_mid, hw5_a, hw5_b, hxa5, hxb5⟩
  exact canSteer_refl hφ.isInteractionFunction hx₅ hw₅ ⟨hx₅, hw₅, hD₅.trans_lt hD4_lt,
    fun j hj ↦ hw_plus_pos.trans_le (by rw [hw5_ch j hj, hw4_ch j hj]; exact hw3'_ch j hj),
    fun i j hbi hji ↦ hw_plus_pos.trans_le
      (by rw [hw5_chR i j hbi hji]; exact hw4_chR i j hbi hji),
    fun i hai hib ↦ hw_plus_pos.trans_le (hw5_mid i hai hib), hw5_a, hw5_b,
    by linarith only [(abs_le.mp hxa5).2, hxa4_ub], by linarith only [(abs_le.mp hxb5).1, hxb4_lb]⟩

end Helpers

public section

/-- **Theorem 3.1**:
for every `N : ℕ`, smoothed bounded-confidence interaction function `φ` of radius `R`, memory
control `(s, ℓ)` with `s 0 = 0`, `0 < s u_plus`, `ℓ u_plus ∈ (0, 1]`, `0 < S`, `s u_minus = S`,
and `ℓ u_minus = 0`, admissible `(x₀, x_star)` with `x_star ≠ vecMin x₀` and
`x_star ≠ vecMax x₀`, network weight `w₀`, and `S > D(0) max {d₁, d₂, 4(N-1)/R}`, there exists a
`{0, u_plus, u_minus}`-valued control steering `(x₀, w₀)` to consensus at `x_star`. -/
theorem exists_control_reachesConsensusAt_of_nonEmpty {N : ℕ}
    {φ : ℝ → ℝ} {L_φ : ℝ≥0} {R : ℝ} (hφ : IsSmoothedBoundedConfidence φ L_φ R)
    {s ℓ : ℝ → ℝ} {u_plus u_minus S : ℝ}
    (hs0 : s 0 = 0) (hs_plus : 0 < s u_plus) (hℓ_plus : ℓ u_plus ∈ Ioc (0 : ℝ) 1)
    (hS : 0 < S) (hS_eq : s u_minus = S) (hℓ_minus : ℓ u_minus = 0)
    {x₀ : Fin N → ℝ} {w₀ : Fin N → Fin N → ℝ} {x_star : ℝ}
    (hx₀ : IsAdmissibleInitial φ x₀ x_star)
    (hx_min : x_star ≠ vecMin x₀) (hx_max : x_star ≠ vecMax x₀)
    (hw₀ : IsNetworkWeight w₀)
    (hS_bound : vecDiameter x₀ * max (chainBoundD1 φ x₀ w₀)
      (max (targetBoundD2 x₀ w₀ x_star) (4 * ((N : ℝ) - 1) / R)) < S) :
    ∃ (u w : ℝ → Fin N → Fin N → ℝ) (x : ℝ → Fin N → ℝ),
      x 0 = x₀ ∧ w 0 = w₀ ∧
      (∀ t ≥ 0, ∀ i j : Fin N, u t i j ∈ ({0, u_plus, u_minus} : Set ℝ)) ∧
      IsControlledODESolution φ (memoryControl s ℓ) u x w ∧ ReachesConsensusAt x x_star := by
  classical
  let m : MCtrl := ⟨s, ℓ, u_plus, u_minus, S, hs0, hs_plus, hℓ_plus, hS, hS_eq, hℓ_minus⟩
  obtain ⟨hx_bdd, hx_ord, hx_mem, _⟩ := isAdmissibleInitial_iff.mp hx₀
  have hord := isOrderedOpinion_iff.mp hx_ord; have hR_pos := hφ.radius_pos
  have hr_pos := rStar_pos hφ.isInteractionFunction; have hR_le_r := radius_le_rStar hφ
  have hmin_lt : vecMin x₀ < x_star := lt_of_le_of_ne hx_mem.1 hx_min.symm
  have hlt_max : x_star < vecMax x₀ := lt_of_le_of_ne hx_mem.2 hx_max
  have hD_pos : 0 < vecDiameter x₀ := by rw [vecDiameter_apply]; linarith only [hmin_lt, hlt_max]
  have hN_ge2 : 2 ≤ N := by
    by_contra hle; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : N ≤ 1) with rfl | rfl
    · simp [vecDiameter_apply, vecMax_of_not_nonempty, vecMin_of_not_nonempty] at hD_pos
    · have : NeZero 1 := ⟨one_ne_zero⟩
      obtain ⟨i, hi⟩ := exists_eq_vecMin x₀; obtain ⟨j, hj⟩ := exists_eq_vecMax x₀
      rw [vecDiameter_apply, ← hj, ← hi, Subsingleton.elim i j, sub_self] at hD_pos
      exact hD_pos.false
  have : NeZero N := ⟨by omega⟩; have hN_ge2_R : (2 : ℝ) ≤ N := by exact_mod_cast hN_ge2
  let D_cap := vecDiameter x₀
  have hD_R4 : D_cap * ((N : ℝ) - 1) / S < R / 4 :=
    mul_card_sub_one_div_lt_quarter_R hN_ge2 hD_pos hR_pos hS_bound
  have hD_R4_one : D_cap / S < R / 4 := lt_of_le_of_lt (div_le_div_of_nonneg_right
    (le_mul_of_one_le_right hD_pos.le (by linarith only [hN_ge2_R])) hS.le) hD_R4
  let S_lt := Finset.univ.filter fun i : Fin N ↦ x₀ i < x_star
  have hSlt_ne : S_lt.Nonempty := let ⟨im, him⟩ := exists_eq_vecMin x₀; ⟨im, memF (him ▸ hmin_lt)⟩
  let a := S_lt.max' hSlt_ne
  have ha_lt : x₀ a < x_star := (Finset.mem_filter.mp (S_lt.max'_mem hSlt_ne)).2
  let S_gt := Finset.univ.filter fun i : Fin N ↦ x_star < x₀ i
  have hSgt_ne : S_gt.Nonempty := let ⟨iM, hiM⟩ := exists_eq_vecMax x₀; ⟨iM, memF (hiM ▸ hlt_max)⟩
  let b := S_gt.min' hSgt_ne
  have hb_gt : x_star < x₀ b := (Finset.mem_filter.mp (S_gt.min'_mem hSgt_ne)).2
  have hab : a.val < b.val := by
    by_contra hle; exact (ha_lt.trans hb_gt).not_ge (hord (Fin.le_def.mpr (Nat.le_of_not_lt hle)))
  have hmid_eq i (hai : a.val < i.val) (hib : i.val < b.val) : x₀ i = x_star := le_antisymm
    (not_lt.mp fun h ↦ (Nat.not_le_of_gt hib) (Fin.le_def.mp (Finset.min'_le S_gt i (memF h))))
    (not_lt.mp fun h ↦ (Nat.not_le_of_gt hai) (Fin.le_def.mp (Finset.le_max' S_lt i (memF h))))
  let m_mid := R / 4 - D_cap * ((N : ℝ) - 1) / S
  have hm_mid_lt : m_mid < R / 4 := by
    have : 0 < D_cap * ((N : ℝ) - 1) / S :=
      div_pos (mul_pos hD_pos (by linarith only [hN_ge2_R])) hS
    dsimp [m_mid]; linarith only [this]
  let m_ab := min (x_star - x₀ a - D_cap * (inDegree w₀ a - 1) / S)
    (x₀ b - x_star - D_cap * (inDegree w₀ b - 1) / S)
  have hm_ab : 0 < m_ab := by
    have h1 := mul_inDegree_sub_one_div_lt_abs_of_targetBoundD2 hD_pos hR_pos hS_bound ha_lt.ne
    have h2 := mul_inDegree_sub_one_div_lt_abs_of_targetBoundD2 hD_pos hR_pos hS_bound hb_gt.ne'
    rw [abs_of_neg (sub_neg.mpr ha_lt), neg_sub] at h1; rw [abs_of_pos (sub_pos.mpr hb_gt)] at h2
    exact lt_min (sub_pos.mpr h1) (sub_pos.mpr h2)
  have hN1_ne : (Finset.univ : Finset (Fin (N - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let gap_rem : Fin (N - 1) → ℝ := fun j ↦
    rStar φ - |x₀ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - x₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩| -
      D_cap * (inDegree w₀ ⟨j.1, Nat.lt_of_lt_pred j.2⟩ +
        inDegree w₀ ⟨j.1 + 1, Nat.add_lt_of_lt_sub j.2⟩ - 2) / S
  let m_chain := Finset.univ.inf' hN1_ne gap_rem
  have hm_chain : 0 < m_chain := (Finset.lt_inf'_iff hN1_ne).mpr fun j _ ↦ by
    have hc := mul_inDegree_pair_div_lt_sub_of_chainBoundD1 hx₀ hD_pos hR_pos hS_bound j.1
      (Nat.add_lt_of_lt_sub j.2)
    rw [abs_sub_comm] at hc; dsimp [gap_rem, D_cap]; linarith only [hc]
  have hm_chain_bd (j : ℕ) (hj : j + 1 < N) : m_chain ≤ rStar φ -
      |x₀ ⟨j + 1, hj⟩ - x₀ ⟨j, by omega⟩| -
      D_cap * (inDegree w₀ ⟨j, by omega⟩ + inDegree w₀ ⟨j + 1, hj⟩ - 2) / S :=
    Finset.inf'_le gap_rem (Finset.mem_univ ⟨j, Nat.lt_sub_of_add_lt hj⟩)
  let δ_buf := min (m_chain / 4) (rStar φ / 16); have hbuf_pos : 0 < δ_buf := by positivity
  let D_c := rStar φ - δ_buf / 2
  have hDc_ge2 : (3 / 4 : ℝ) * rStar φ ≤ D_c := by
    have := min_le_right (m_chain / 4) (rStar φ / 16); dsimp [D_c]; linarith only [this, hr_pos]
  obtain ⟨c₀, hc₀_pos, hc₀_lb⟩ := exists_pos_lower_bound_of_lt_rStar hφ.isInteractionFunction
    (le_trans (by positivity) hDc_ge2) (by dsimp [D_c]; linarith only [hbuf_pos])
  let α₀ := m.wP * c₀ / N; have hw_plus_pos := m.wP_pos; have hα₀_pos : 0 < α₀ := by positivity
  let η := min (R / 64) (min (rStar φ / 32) (min (δ_buf / 4) (m_ab / 4)))
  let m_end := min (R / 32) (m_ab / 4)
  let m_tgt := min (R / 128) (min (δ_buf / 8) (min (m_ab / 16) (m_mid / 8)))
  have hm_mid : 0 < m_mid := sub_pos.mpr hD_R4; have hη_pos : 0 < η := by positivity
  have hm_end : 0 < m_end := by positivity
  have hm_tgt : 0 < m_tgt := by positivity
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / (rStar φ / 16))
  let E_cap := min (min (min (η / (12 * N)) (η / 12 / (1 / α₀ ^ N + 1)))
      (min (δ_buf / (16 * N)) (rStar φ / (32 * N))))
    (min (min ((R / 4 - D_cap / S) / (2 * (N + 2))) (m_tgt / ((K + 1 : ℝ) * (N + 2))))
      (min (m_end / (8 * N)) (m_mid / (8 * N))))
  have hE_pos : 0 < E_cap := by positivity
  let δ₀ := min 1 (S * E_cap / (2 * N)); have hδ₀_pos : 0 < δ₀ := by positivity
  let Δ := errD N δ₀ S; have hΔ_nn : 0 ≤ Δ := by positivity
  have hΔ_E : Δ ≤ E_cap := (div_le_iff₀ hS).mpr <| by
    calc 2 * (N : ℝ) * δ₀ ≤ 2 * N * (S * E_cap / (2 * N)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = E_cap * S := by rw [mul_div_cancel₀ _ (by positivity), mul_comm]
  simp only [E_cap, le_min_iff] at hΔ_E
  rcases hΔ_E with ⟨⟨⟨hE1, hE2⟩, ⟨hE3, hE4⟩⟩, ⟨⟨hE5, hE6⟩, ⟨hE7, hE8⟩⟩⟩
  have hbd {A B : ℝ} (hB : 0 < B) (h : Δ ≤ A / B) : B * Δ ≤ A := (le_div_iff₀' hB).mp h
  have hΔ_eta1 : Δ / α₀ ^ N + Δ ≤ η / 12 := by
    have h1 := hbd (by positivity : 0 < 1 / α₀ ^ N + 1) hE2
    linarith only [show (1 / α₀ ^ N + 1) * Δ = Δ / α₀ ^ N + Δ by ring, h1]
  have hΔ_etaN : N * Δ ≤ η / 12 := by have := hbd (by positivity : 0 < 12 * (N : ℝ)) hE1; linarith
  have hΔ_buf : 16 * N * Δ ≤ δ_buf := hbd (by positivity) hE3
  have hΔ_r32 : 32 * N * Δ ≤ rStar φ := hbd (by positivity) hE4
  have hΔ_R4 : (N + 2) * Δ ≤ (R / 4 - D_cap / S) / 2 := by
    have := hbd (by positivity : 0 < 2 * ((N : ℝ) + 2)) hE5; linarith
  have hΔ_tgt : (K + 1 : ℝ) * ((N + 2) * Δ) ≤ m_tgt := by
    have := hbd (by positivity : 0 < (K + 1 : ℝ) * (N + 2)) hE6; linarith
  have hΔ_end : 8 * N * Δ ≤ m_end := hbd (by positivity) hE7
  have hΔ_mid : 8 * N * Δ ≤ m_mid := hbd (by positivity) hE8
  have hΔ_K : (K : ℝ) * ((N + 2) * Δ) ≤ m_tgt :=
    (mul_le_mul_of_nonneg_right (by linarith only : (K : ℝ) ≤ K + 1) (by positivity)).trans hΔ_tgt
  have hΔ_step : (N + 2) * Δ ≤ m_tgt :=
    (le_mul_of_one_le_left (by positivity) (by linarith only : (1 : ℝ) ≤ K + 1)).trans hΔ_tgt
  have hη_le : η ≤ min (R / 64) (rStar φ / 32) :=
    le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hη_buf : η ≤ δ_buf / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm_tgt_R : m_tgt ≤ R / 128 := min_le_left _ _
  have hm_tgt_buf : m_tgt ≤ δ_buf / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hm_tgt_ab : m_tgt ≤ m_ab / 16 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm_tgt_mid : m_tgt ≤ m_mid / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hm_tgt_end : m_tgt ≤ m_end / 4 := by
    rcases min_choice (R / 32) (m_ab / 4) with hm | hm <;>
      simp only [m_end, hm] <;> linarith only [hm_tgt_R, hm_tgt_ab]
  have h8N := mul_le_mul_of_nonneg_right (by linarith only [hN_ge2_R] : (8 : ℝ) ≤ 16 * N) hΔ_nn
  have h4N2 : 4 * (N : ℝ) ^ 2 * δ₀ / S = 2 * N * Δ := by dsimp [Δ]; ring
  let cfg : BandCfg φ m R N :=
    ⟨D_cap, δ₀, η, δ_buf, D_c, c₀, hD_R4_one, hδ₀_pos, min_le_left _ _, hη_pos, hη_le, hη_buf,
     le_rfl, hDc_ge2, hc₀_pos, hc₀_lb, by linarith only [hΔ_eta1, hη_pos],
     by linarith only [h8N, hΔ_buf],
     le_min hΔ_R4 (le_min (hΔ_step.trans (hm_tgt_R.trans (by linarith only [hR_pos])))
       (hΔ_step.trans (hm_tgt_R.trans (by linarith only [hR_le_r, hR_pos])))),
     by rw [h4N2]; linarith only [hΔ_r32, hη_le.trans (min_le_right _ _)]⟩
  have hxs_bd : x_star ∈ Icc (-1 : ℝ) 1 :=
    ⟨(le_vecMin_iff.mpr fun i ↦ ((isBoundedOpinion_iff.mp hx_bdd) i).1).trans hx_mem.1,
     hx_mem.2.trans (vecMax_le_iff.mpr fun i ↦ ((isBoundedOpinion_iff.mp hx_bdd) i).2)⟩
  refine canSteer_finish hφ.isInteractionFunction (canSteer_trans hφ.isInteractionFunction
    (phase0_and_step1 hφ cfg hx₀ hw₀ a b hab hmid_eq rfl hD_pos rfl rfl hm_chain_bd
      (by linarith only [min_le_left (m_chain / 4) (rStar φ / 16)])
      (by linarith only [min_le_right (R / 32) (m_ab / 4)]) hΔ_eta1 hΔ_etaN hΔ_buf hΔ_end hΔ_mid)
    fun _ _ h1 ↦ step2_two_marches hφ cfg a b hab K h1 ⟨hΔ_r32, hΔ_buf, hΔ_mid, hΔ_end⟩
      hK hΔ_K ⟨hm_tgt_R, hm_tgt_buf, hm_tgt_mid, hm_tgt_end⟩
      ⟨by linarith only [min_le_left (R / 32) (m_ab / 4)],
        by linarith only [min_le_right (R / 32) (m_ab / 4)]⟩
      hm_ab hm_mid_lt hN_ge2 hxs_bd) fun _ _ hfin ↦
    finish_after_diam_lt_R hφ a b hab hδ₀_pos hfin
      (by have : Δ < 8 * N * Δ :=
            lt_mul_of_one_lt_left (by positivity) (by linarith only [hN_ge2_R])
          linarith only [this, hΔ_end])

/-- Concrete non-degenerate `N = 3` witness instantiating
`exists_control_reachesConsensusAt_of_nonEmpty` with non-empty initial edge `w₀ 0 1 = 1 / 2`. -/
theorem controllability_nonEmpty_intended_witness :
    let R : ℝ := 1 / 2
    let φ := piecewiseSmoothedBoundedConfidence R 1
    let x₀ : Fin 3 → ℝ := ![-1 / 2, 1 / 4, 3 / 4]
    let w₀ : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if i = j then 1 else if i = 0 ∧ j = 1 then 1 / 2 else 0
    let x_star : ℝ := 0
    let S : ℝ := 21
    IsSmoothedBoundedConfidence φ (Real.toNNReal (1 / (1 - R))) R ∧
      IsAdmissibleInitial φ x₀ x_star ∧ x_star ≠ vecMin x₀ ∧ x_star ≠ vecMax x₀ ∧
      IsNetworkWeight w₀ ∧ IsNonEmptyNetwork w₀ ∧
      vecDiameter x₀ * max (chainBoundD1 φ x₀ w₀)
        (max (targetBoundD2 x₀ w₀ x_star) (4 * ((3 : ℝ) - 1) / R)) < S ∧
      ∃ (u w : ℝ → Fin 3 → Fin 3 → ℝ) (x : ℝ → Fin 3 → ℝ),
        x 0 = x₀ ∧ w 0 = w₀ ∧
        (∀ t ≥ 0, ∀ i j : Fin 3, u t i j ∈ ({0, (1 : ℝ), (-1 : ℝ)} : Set ℝ)) ∧
        IsControlledODESolution φ (memoryControl (quadRate S) linearTarget) u x w ∧
        ReachesConsensusAt x x_star := by
  intro R φ x₀ w₀ x_star S
  have hφ : IsSmoothedBoundedConfidence φ (Real.toNNReal (1 / (1 - R))) R :=
    isSmoothedBoundedConfidence_piecewise (R := R) (R₁ := 1) (by norm_num [R])
      (by norm_num [R]) (by norm_num)
  have hr : rStar φ = 1 := by
    have h1 : (1 : ℝ) ∈ phiRoots φ := mem_phiRoots_iff.mpr ⟨by norm_num, by simp [φ, R]⟩
    refine le_antisymm (rStar_of_nonempty ⟨1, h1⟩ ▸
      csInf_le ⟨0, fun s hs ↦ (mem_phiRoots_iff.mp hs).1.1⟩ h1) ?_
    rw [rStar_of_nonempty ⟨1, h1⟩]; refine le_csInf ⟨1, h1⟩ fun r hr_mem ↦ by
      by_contra hlt; push Not at hlt
      have h0 := (mem_phiRoots_iff.mp hr_mem).2
      simp only [φ, piecewiseSmoothedBoundedConfidence_apply] at h0
      linarith [le_max_right (0 : ℝ) (min 1 ((1 - r) / (1 - R))),
        lt_min zero_lt_one (div_pos (by linarith) (by norm_num [R]) : 0 < (1 - r) / (1 - R))]
  have hmin : vecMin x₀ = -1 / 2 := le_antisymm ((vecMin_le x₀ 0).trans (by norm_num [x₀]))
    (le_vecMin_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀])
  have hmax : vecMax x₀ = 3 / 4 := le_antisymm
    (vecMax_le_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀])
    ((by norm_num [x₀] : (3 / 4 : ℝ) ≤ x₀ 2).trans (le_vecMax x₀ 2))
  have hx₀ : IsAdmissibleInitial φ x₀ x_star := isAdmissibleInitial_iff.mpr
    ⟨isBoundedOpinion_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x₀],
     isOrderedOpinion_iff.mpr fun i j hij ↦ by
       fin_cases i <;> fin_cases j <;> simp_all [x₀] <;> norm_num,
     ⟨by rw [hmin]; norm_num [x_star], by rw [hmax]; norm_num [x_star]⟩,
     isRChain_iff.mpr ⟨by rw [hr]; norm_num, fun i hi ↦ by
       rw [hr]; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> norm_num [x₀]⟩⟩
  have hw₀ : IsNetworkWeight w₀ := isNetworkWeight_iff.mpr
    ⟨fun i j ↦ by dsimp [w₀]; split_ifs <;> norm_num, fun i ↦ by simp [w₀]⟩
  have hne : IsNonEmptyNetwork w₀ :=
    isNonEmptyNetwork_iff.mpr ⟨0, 1, by decide, by norm_num [w₀]⟩
  have hd1 : chainBoundD1 φ x₀ w₀ ≤ 2 := by
    have hne1 : (Finset.univ : Finset (Fin (3 - 1))).Nonempty := ⟨0, Finset.mem_univ _⟩
    rw [chainBoundD1_apply, dite_eq_left hne1]; refine Finset.sup'_le hne1 _ fun j _ ↦ ?_
    fin_cases j <;> simp [inDegree_apply, Fin.sum_univ_three, w₀, x₀, hr] <;> norm_num
  have hd2 : targetBoundD2 x₀ w₀ x_star ≤ 1 := by
    rw [targetBoundD2_apply]; refine Real.sSup_le ?_ (by norm_num)
    rintro _ ⟨i, _, rfl⟩
    fin_cases i <;> simp [inDegree_apply, Fin.sum_univ_three, w₀, x₀, x_star]; norm_num
  have hS_bd : vecDiameter x₀ * max (chainBoundD1 φ x₀ w₀)
      (max (targetBoundD2 x₀ w₀ x_star) (4 * ((3 : ℝ) - 1) / R)) < S := by
    have hD : vecDiameter x₀ = 5 / 4 := by rw [vecDiameter_apply, hmax, hmin]; norm_num
    have hmax_le : max (chainBoundD1 φ x₀ w₀)
        (max (targetBoundD2 x₀ w₀ x_star) (4 * ((3 : ℝ) - 1) / R)) ≤ 16 :=
      max_le (hd1.trans (by norm_num)) (max_le (hd2.trans (by norm_num)) (by norm_num [R]))
    rw [hD]; linarith
  exact ⟨hφ, hx₀, by rw [hmin]; norm_num [x_star], by rw [hmax]; norm_num [x_star], hw₀, hne,
    hS_bd, exists_control_reachesConsensusAt_of_nonEmpty hφ (quadRate_zero S)
      (by norm_num [quadRate_apply, S]) (by rw [linearTarget_one]; exact ⟨zero_lt_one, le_rfl⟩)
      (by norm_num [S]) (by norm_num [quadRate_apply, S]) linearTarget_neg_one hx₀
      (by rw [hmin]; norm_num [x_star]) (by rw [hmax]; norm_num [x_star]) hw₀ hS_bd⟩

end

end Papers.arxiv_2404_09849
