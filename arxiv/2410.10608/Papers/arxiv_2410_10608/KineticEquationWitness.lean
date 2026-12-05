module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Angelani, Alessandro De Gregorio,
   Roberto Garra, "Generalized time-fractional kinetic-type equations with multiple parameters",
   arXiv:2410.10608 (v1), https://arxiv.org/abs/2410.10608. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10608.Defs
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Papers.arxiv_2410_10608.RiemannLiouvilleLimit

/-!
# Non-Stationary Witness for the `GFRT` $\to$ `FRT` Limit Theorem

Constructs a concrete non-stationary, non-degenerate solution family `(P_fam, dxP_fam)` on
$[0, 1 / 64]$ satisfying all hypotheses of `gfrt_eq_frt_of_mu_one_lam_one` with non-vanishing
Caputo derivative, spatial derivative, and relaxation term at the FRT limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Filter MeasureTheory Set
open scoped Real Topology

/-- Concrete non-stationary, non-degenerate witness showing that the hypotheses of
`gfrt_eq_frt_of_mu_one_lam_one` are jointly satisfied for `v = 1`, `α = 1`, `ν = 1 / 2`,
`t = 1 / 64` (and `E = ℝ`), with non-vanishing fractional derivative, spatial derivative, and
relaxation term at `b = true`. -/
theorem exists_nonstationary_gfrt_eq_frt_witness :
    ∃ (P_fam dxP_fam : ℝ → ℝ → Bool → ℝ → ℝ) (P dxP : Bool → ℝ → ℝ),
      (∀ b : Bool, ContinuousOn (dxP b) (Icc 0 (1 / 64))) ∧
      (∀ b : Bool, ContinuousOn (P b) (Icc 0 (1 / 64))) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
        ∀ b : Bool, ContinuousOn (dxP_fam p.1 p.2 b) (Icc 0 (1 / 64))) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
        ∀ b : Bool, ContinuousOn (P_fam p.1 p.2 b) (Icc 0 (1 / 64))) ∧
      (∀ b : Bool,
        Tendsto (fun p : ℝ × ℝ ↦ MeasureTheory.caputoDeriv (1 / 2) 0 (P_fam p.1 p.2 b) (1 / 64))
          (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ))
          (𝓝 (MeasureTheory.caputoDeriv (1 / 2) 0 (P b) (1 / 64)))) ∧
      (∀ b : Bool,
        TendstoUniformlyOn (fun p : ℝ × ℝ ↦ dxP_fam p.1 p.2 b) (dxP b)
          (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (Icc 0 (1 / 64))) ∧
      (∀ b : Bool,
        TendstoUniformlyOn (fun p : ℝ × ℝ ↦ P_fam p.1 p.2 b) (P b)
          (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (Icc 0 (1 / 64))) ∧
      (∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ), ∀ b : Bool,
        MeasureTheory.caputoDeriv (1 / 2) 0 (P_fam p.1 p.2 b) (1 / 64) =
          -((1 * rtSign b) •
              MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (dxP_fam p.1 p.2 b) (1 / 64)) +
            (1 : ℝ) • (projOp (fun c ↦
                  MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 c) (1 / 64)) -
              MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 b) (1 / 64))) ∧
      MeasureTheory.caputoDeriv (1 / 2) 0 (P true) (1 / 64) ≠ 0 ∧
      dxP true (1 / 64) ≠ 0 ∧
      projOp (fun c ↦ P c (1 / 64)) - P true (1 / 64) ≠ 0 := by
  let P : Bool → ℝ → ℝ := fun b τ ↦ if b then τ else 0
  let P_fam : ℝ → ℝ → Bool → ℝ → ℝ := fun _ _ ↦ P
  let capVal : Bool → ℝ := fun b ↦ MeasureTheory.caputoDeriv (1 / 2) 0 (P b) (1 / 64)
  let relFam : ℝ → Bool → ℝ := fun lam b ↦
    projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (P c) (1 / 64)) -
      MeasureTheory.riemannLiouvilleIntegral (1 - lam) 0 (P b) (1 / 64)
  let relLim : Bool → ℝ := fun b ↦ projOp (fun c ↦ P c (1 / 64)) - P b (1 / 64)
  let scale : ℝ → ℝ := fun μ ↦ (1 / 64 : ℝ) ^ (1 - μ) / Real.Gamma (2 - μ)
  let dxP_fam : ℝ → ℝ → Bool → ℝ → ℝ := fun μ lam b _ ↦
    -(rtSign b * ((capVal b - relFam lam b) / scale μ))
  let dxP : Bool → ℝ → ℝ := fun b _ ↦ -(rtSign b * (capVal b - relLim b))
  have hP_cont : ∀ b : Bool, ContinuousOn (P b) (Icc 0 (1 / 64)) := by
    intro b; cases b <;> [exact continuousOn_const; exact continuousOn_id]
  have hdx_cont : ∀ b : Bool, ContinuousOn (dxP b) (Icc 0 (1 / 64)) := fun _ ↦ continuousOn_const
  have hdx_fam_cont : ∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
      ∀ b : Bool, ContinuousOn (dxP_fam p.1 p.2 b) (Icc 0 (1 / 64)) :=
    Filter.Eventually.of_forall fun _ _ ↦ continuousOn_const
  have hP_fam_cont : ∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
      ∀ b : Bool, ContinuousOn (P_fam p.1 p.2 b) (Icc 0 (1 / 64)) :=
    Filter.Eventually.of_forall fun _ ↦ hP_cont
  have hcap_lim : ∀ b : Bool, Tendsto
      (fun p : ℝ × ℝ ↦ MeasureTheory.caputoDeriv (1 / 2) 0 (P_fam p.1 p.2 b) (1 / 64))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (MeasureTheory.caputoDeriv (1 / 2) 0 (P b) (1 / 64))) :=
    fun _ ↦ tendsto_const_nhds
  have hP_lim : ∀ b : Bool, TendstoUniformlyOn (fun p : ℝ × ℝ ↦ P_fam p.1 p.2 b) (P b)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (Icc 0 (1 / 64)) := fun b ↦
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      Filter.Eventually.of_forall fun _ _ _ ↦ by dsimp only [P_fam]; rwa [dist_self]
  have hscale : Tendsto (fun p : ℝ × ℝ ↦ scale p.1) (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 1) := by
    have hrl : Tendsto
        (fun p : ℝ × ℝ ↦
          MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (fun _ : ℝ ↦ (1 : ℝ)) (1 / 64))
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 1) :=
      (tendsto_riemannLiouvilleIntegral_one_sub_nhdsLT_one (by norm_num : (0 : ℝ) < 1 / 64)
        continuousOn_const).comp tendsto_fst
    refine hrl.congr' ?_
    filter_upwards [tendsto_fst (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)] with p (hp1 : p.1 < 1)
    have hconst := MeasureTheory.riemannLiouvilleIntegral_const (sub_pos.mpr hp1)
      (by norm_num : (0 : ℝ) ≤ 1 / 64) (1 : ℝ)
    rw [sub_zero, show 1 - p.1 + 1 = 2 - p.1 by ring, smul_eq_mul, mul_one] at hconst
    exact hconst
  have hdx_lim : ∀ b : Bool, TendstoUniformlyOn (fun p : ℝ × ℝ ↦ dxP_fam p.1 p.2 b) (dxP b)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (Icc 0 (1 / 64)) := by
    intro b
    have hP_I : ∀ c : Bool, Tendsto
        (fun p : ℝ × ℝ ↦ MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P c) (1 / 64))
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (P c (1 / 64))) := fun c ↦
      (tendsto_riemannLiouvilleIntegral_one_sub_nhdsLT_one (by norm_num) (hP_cont c)).comp
        tendsto_snd
    have hproj : Tendsto (fun p : ℝ × ℝ ↦
        projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P c) (1 / 64)))
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (projOp (fun c ↦ P c (1 / 64)))) := by
      change Tendsto (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) •
        (MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P true) (1 / 64) +
          MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P false) (1 / 64)))
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ))
        (𝓝 ((1 / 2 : ℝ) • (P true (1 / 64) + P false (1 / 64))))
      exact ((hP_I true).add (hP_I false)).const_smul _
    have hrel : Tendsto (fun p : ℝ × ℝ ↦ relFam p.2 b)
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (relLim b)) :=
      hproj.sub (hP_I b)
    have hval : Tendsto (fun p : ℝ × ℝ ↦ dxP_fam p.1 p.2 b 0)
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (dxP b 0)) := by
      have hd :=
        ((((tendsto_const_nhds (x := capVal b)).sub hrel).div hscale one_ne_zero).const_smul
          (rtSign b)).neg
      simpa only [dxP_fam, dxP, Pi.div_apply, smul_eq_mul, div_one] using hd
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      (Metric.tendsto_nhds.mp hval ε hε).mono fun p hp τ _ ↦ by
        simpa only [dist_comm] using hp
  have hgfrt : ∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ), ∀ b : Bool,
      MeasureTheory.caputoDeriv (1 / 2) 0 (P_fam p.1 p.2 b) (1 / 64) =
        -((1 * rtSign b) •
            MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (dxP_fam p.1 p.2 b) (1 / 64)) +
          (1 : ℝ) • (projOp (fun c ↦
                MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 c) (1 / 64)) -
            MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 b) (1 / 64)) := by
    filter_upwards [tendsto_fst (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)] with p
      (hp1 : p.1 < 1) b
    have h1p : 0 < 1 - p.1 := sub_pos.mpr hp1
    have h2p : 0 < 2 - p.1 := sub_pos.mpr (hp1.trans one_lt_two)
    have hscale_pos : 0 < scale p.1 :=
      div_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos h2p)
    have hrl := MeasureTheory.riemannLiouvilleIntegral_const h1p (by norm_num : (0 : ℝ) ≤ 1 / 64)
      (dxP_fam p.1 p.2 b 0)
    rw [sub_zero, show 1 - p.1 + 1 = 2 - p.1 by ring] at hrl
    change capVal b = -((1 * rtSign b) •
      MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (fun _ ↦ dxP_fam p.1 p.2 b 0) (1 / 64)) +
      (1 : ℝ) • relFam p.2 b
    rw [hrl, smul_eq_mul, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
    have hsign : rtSign b * rtSign b = 1 := by
      cases b <;> [rw [rtSign_false]; rw [rtSign_true]] <;> norm_num
    change capVal b =
      -(rtSign b * (scale p.1 * -(rtSign b * ((capVal b - relFam p.2 b) / scale p.1)))) +
        relFam p.2 b
    rw [show -(rtSign b * (scale p.1 * -(rtSign b * ((capVal b - relFam p.2 b) / scale p.1)))) +
          relFam p.2 b =
        (rtSign b * rtSign b) * ((capVal b - relFam p.2 b) * (scale p.1 / scale p.1)) +
          relFam p.2 b by ring,
      hsign, div_self hscale_pos.ne', one_mul, mul_one, sub_add_cancel]
  have hP_true : P true = fun τ : ℝ ↦ (τ - 0) ^ (1 : ℝ) := by
    ext τ; dsimp only [P]; simp only [↓reduceIte, sub_zero, Real.rpow_one]
  have hcap_eq : capVal true =
      Real.Gamma (1 + 1) / Real.Gamma (1 + 1 - 1 / 2) * (1 / 64 - 0) ^ ((1 : ℝ) - 1 / 2) := by
    dsimp only [capVal]; rw [hP_true]
    exact MeasureTheory.caputoDeriv_sub_rpow (by norm_num) (by norm_num) (by norm_num)
  have hcap_pos : 0 < MeasureTheory.caputoDeriv (1 / 2) 0 (P true) (1 / 64) := by
    change 0 < capVal true
    rw [hcap_eq]
    exact mul_pos (div_pos (Real.Gamma_pos_of_pos (by norm_num))
      (Real.Gamma_pos_of_pos (by norm_num))) (Real.rpow_pos_of_pos (by norm_num) _)
  have hrel_eq : projOp (fun c ↦ P c (1 / 64)) - P true (1 / 64) = -1 / 128 := by
    have hPt : P true (1 / 64) = 1 / 64 := rfl
    have hPf : P false (1 / 64) = 0 := rfl
    change (1 / 2 : ℝ) • (P true (1 / 64) + P false (1 / 64)) - P true (1 / 64) = -1 / 128
    rw [hPt, hPf, smul_eq_mul]
    norm_num
  have hdx_neg : dxP true (1 / 64) < 0 := by
    dsimp only [dxP, relLim]
    rw [rtSign_true, hrel_eq]
    have hpos : 0 < 1 * (capVal true - -1 / 128) := by
      change 0 < 1 * (MeasureTheory.caputoDeriv (1 / 2) 0 (P true) (1 / 64) - -1 / 128)
      rw [one_mul, neg_div, sub_neg_eq_add]
      exact add_pos hcap_pos (by norm_num)
    exact neg_lt_zero.mpr hpos
  exact ⟨P_fam, dxP_fam, P, dxP, hdx_cont, hP_cont, hdx_fam_cont, hP_fam_cont, hcap_lim,
    hdx_lim, hP_lim, hgfrt, hcap_pos.ne', hdx_neg.ne, by rw [hrel_eq]; norm_num⟩

end Papers.arxiv_2410_10608
