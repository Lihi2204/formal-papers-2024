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

import Papers.arxiv_2410_10608.GammaLimit
import Papers.arxiv_2410_10608.RiemannLiouvilleLimit

/-!
# Fractional-Order `GFRT` $\to$ `FRT` Limit Reduction

Proves the right-hand-side limit identity `tendsto_gfrt_rhs_nhdsLT_one` and the uniform
solution-family limit theorem `gfrt_eq_frt_of_mu_one_lam_one` reducing `GFRT` to `FRT` as
$(\mu, \lambda) \to (1^-, 1^-)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_10608

open Filter MeasureTheory Set
open scoped Real Topology

/-- Limit of the right-hand side of `GFRT` on a fixed pair `(P, dxP)` as
$(\mu, \lambda) \to (1^-, 1^-)$. -/
theorem tendsto_gfrt_rhs_nhdsLT_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v α t : ℝ} {dxP P : Bool → ℝ → E} (ht : 0 < t)
    (hdx : ∀ b : Bool, ContinuousOn (dxP b) (Icc 0 t))
    (hP : ∀ b : Bool, ContinuousOn (P b) (Icc 0 t)) (b : Bool) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        -((v * rtSign b) • MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (dxP b) t) +
          α • (projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P c) t) -
            MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P b) t))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ))
      (𝓝 (-((v * rtSign b) • dxP b t) + α • (projOp (fun c ↦ P c t) - P b t))) := by
  have h1 : Tendsto (fun p : ℝ × ℝ ↦
      -((v * rtSign b) • MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (dxP b) t))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (-((v * rtSign b) • dxP b t))) :=
    (((tendsto_riemannLiouvilleIntegral_one_sub_nhdsLT_one ht (hdx b)).comp
      tendsto_fst).const_smul _).neg
  have hP_lim : ∀ c : Bool, Tendsto (fun p : ℝ × ℝ ↦
      MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P c) t)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (P c t)) := fun c ↦
    (tendsto_riemannLiouvilleIntegral_one_sub_nhdsLT_one ht (hP c)).comp tendsto_snd
  have hproj : Tendsto (fun p : ℝ × ℝ ↦
      projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P c) t))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (projOp (fun c ↦ P c t))) := by
    change Tendsto (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) •
      (MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P true) t +
        MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P false) t))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 ((1 / 2 : ℝ) • (P true t + P false t)))
    exact ((hP_lim true).add (hP_lim false)).const_smul _
  exact h1.add ((hproj.sub (hP_lim b)).const_smul α)

private lemma tendsto_riemannLiouvilleIntegral_one_sub_of_tendstoUniformlyOn {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Filter ι} {μ : ι → ℝ} {f_fam : ι → ℝ → E} {f : ℝ → E} {t : ℝ}
    (ht : 0 < t) (hμ : Tendsto μ F (𝓝[<] 1))
    (hf_cont : ContinuousOn f (Icc 0 t))
    (hfam_cont : ∀ᶠ p in F, ContinuousOn (f_fam p) (Icc 0 t))
    (hunif : TendstoUniformlyOn f_fam f F (Icc 0 t)) :
    Tendsto (fun p ↦ MeasureTheory.riemannLiouvilleIntegral (1 - μ p) 0 (f_fam p) t)
      F (𝓝 (f t)) := by
  have hlim_f : Tendsto (fun p ↦ MeasureTheory.riemannLiouvilleIntegral (1 - μ p) 0 f t)
      F (𝓝 (f t)) :=
    (tendsto_riemannLiouvilleIntegral_one_sub_nhdsLT_one ht hf_cont).comp hμ
  have h1sub : Tendsto (fun p ↦ 1 - μ p) F (𝓝[>] 0) := by
    have hmap : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun x : ℝ ↦ 1 - x) 1 := continuousAt_const.sub continuousAt_id
        simpa only [sub_self] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
      · exact eventually_nhdsWithin_of_forall fun x (hx : x < 1) ↦ sub_pos.mpr hx
    exact hmap.comp hμ
  have hcoeff_lim : Tendsto (fun p ↦ t ^ (1 - μ p) / Real.Gamma (2 - μ p)) F (𝓝 1) := by
    have hpow : Tendsto (fun ε : ℝ ↦ t ^ ε) (𝓝[>] 0) (𝓝 1) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ t ^ ε) 0 := Real.continuousAt_const_rpow ht.ne'
      have hc0 : Tendsto (fun ε : ℝ ↦ t ^ ε) (𝓝[>] 0) (𝓝 (t ^ (0 : ℝ))) :=
        hc.continuousWithinAt (s := Ioi 0)
      rwa [Real.rpow_zero] at hc0
    have hgam : Tendsto (fun ε : ℝ ↦ Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 1) :=
      tendsto_gamma_add_one_nhdsGT_zero
    have hdiv : Tendsto (fun ε : ℝ ↦ t ^ ε / Real.Gamma (ε + 1)) (𝓝[>] 0) (𝓝 1) := by
      have h1 := hpow.div hgam one_ne_zero
      rwa [div_one] at h1
    refine (hdiv.comp h1sub).congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [show 1 - μ p + 1 = 2 - μ p by ring]
  have hdiff : Tendsto
      (fun p ↦ MeasureTheory.riemannLiouvilleIntegral (1 - μ p) 0 (fun τ ↦ f_fam p τ - f τ) t)
      F (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    have hev_pos : ∀ᶠ p in F, 0 < 1 - μ p := h1sub (self_mem_nhdsWithin)
    have hev_coeff : ∀ᶠ p in F, t ^ (1 - μ p) / Real.Gamma (2 - μ p) < 2 :=
      hcoeff_lim.eventually (gt_mem_nhds (by norm_num))
    have hev_unif : ∀ᶠ p in F, ∀ τ ∈ Icc 0 t, dist (f τ) (f_fam p τ) < r / 2 :=
      Metric.tendstoUniformlyOn_iff.mp hunif (r / 2) (half_pos hr)
    filter_upwards [hev_pos, hev_coeff, hev_unif] with p hε hcoeff hu
    rw [dist_zero_right]
    have hbd : ∀ τ ∈ Ioo 0 t, ‖f_fam p τ - f τ‖ ≤ r / 2 := by
      intro τ hτ
      rw [← dist_eq_norm, dist_comm]
      exact (hu τ (Ioo_subset_Icc_self hτ)).le
    have hnorm := MeasureTheory.norm_riemannLiouvilleIntegral_le hε ht.le hbd
    rw [sub_zero, show 1 - μ p + 1 = 2 - μ p by ring] at hnorm
    calc ‖MeasureTheory.riemannLiouvilleIntegral (1 - μ p) 0 (fun τ ↦ f_fam p τ - f τ) t‖
        ≤ (r / 2) * t ^ (1 - μ p) / Real.Gamma (2 - μ p) := hnorm
      _ = (r / 2) * (t ^ (1 - μ p) / Real.Gamma (2 - μ p)) := mul_div_assoc (r / 2) _ _
      _ < (r / 2) * 2 := mul_lt_mul_of_pos_left hcoeff (half_pos hr)
      _ = r := div_mul_cancel₀ r two_ne_zero
  have hsum : Tendsto
      (fun p ↦ MeasureTheory.riemannLiouvilleIntegral (1 - μ p) 0 (fun τ ↦ f_fam p τ - f τ) t +
        MeasureTheory.riemannLiouvilleIntegral (1 - μ p) 0 f t)
      F (𝓝 (0 + f t)) := hdiff.add hlim_f
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [h1sub (self_mem_nhdsWithin), hfam_cont] with p (hε : 0 < 1 - μ p) hfc
  have h1 : RiemannLiouvilleIntegrable (1 - μ p) 0 (fun τ ↦ f_fam p τ - f τ) t :=
    (hfc.sub hf_cont).riemannLiouvilleIntegrable hε
  have h2 : RiemannLiouvilleIntegrable (1 - μ p) 0 f t := hf_cont.riemannLiouvilleIntegrable hε
  rw [← riemannLiouvilleIntegral_add h1 h2]
  exact riemannLiouvilleIntegral_congr fun τ _ ↦ sub_add_cancel (f_fam p τ) (f τ)

/-- Reduction of the generalized fractional kinetic equation (`GFRT`) to the fractional
run-and-tumble equation (`FRT`) in the limit $\mu \to 1^-, \lambda \to 1^-$ (parameter triplet
$(\nu, 1, 1)$): if a family `(P_fam μ lam, dxP_fam μ lam)` satisfies `GFRT` near $(1^-, 1^-)$,
with $I_{0^+}^{1 - \nu} \partial_t P_{\mu, \lambda} \to I_{0^+}^{1 - \nu} \partial_t P$
pointwise at $t$ and $(P_{\mu, \lambda}, \partial_x P_{\mu, \lambda}) \to (P, \partial_x P)$
uniformly on $[0, t]$, then ${}^C D_{0^+}^\nu P_{\mathbf{e}}(t) =
-v \mathbf{e}\, \partial_x P_{\mathbf{e}}(t) + \alpha (\mathbb{P} - 1) P_{\mathbf{e}}(t)$. -/
theorem gfrt_eq_frt_of_mu_one_lam_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v α ν t : ℝ} {P_fam dxP_fam : ℝ → ℝ → Bool → ℝ → E} {P dxP : Bool → ℝ → E}
    (ht : 0 < t)
    (hdx : ∀ b : Bool, ContinuousOn (dxP b) (Icc 0 t))
    (hP : ∀ b : Bool, ContinuousOn (P b) (Icc 0 t))
    (hdx_fam_cont : ∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
      ∀ b : Bool, ContinuousOn (dxP_fam p.1 p.2 b) (Icc 0 t))
    (hP_fam_cont : ∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
      ∀ b : Bool, ContinuousOn (P_fam p.1 p.2 b) (Icc 0 t))
    (hcap_lim : ∀ b : Bool,
      Tendsto (fun p : ℝ × ℝ ↦ MeasureTheory.caputoDeriv ν 0 (P_fam p.1 p.2 b) t)
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (MeasureTheory.caputoDeriv ν 0 (P b) t)))
    (hdx_lim : ∀ b : Bool,
      TendstoUniformlyOn (fun p : ℝ × ℝ ↦ dxP_fam p.1 p.2 b) (dxP b)
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (Icc 0 t))
    (hP_lim : ∀ b : Bool,
      TendstoUniformlyOn (fun p : ℝ × ℝ ↦ P_fam p.1 p.2 b) (P b)
        (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (Icc 0 t))
    (hgfrt : ∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ), ∀ b : Bool,
      MeasureTheory.caputoDeriv ν 0 (P_fam p.1 p.2 b) t =
        -((v * rtSign b) •
            MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (dxP_fam p.1 p.2 b) t) +
          α • (projOp (fun c ↦
                MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 c) t) -
            MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 b) t)) :
    ∀ b : Bool, MeasureTheory.caputoDeriv ν 0 (P b) t =
      -((v * rtSign b) • dxP b t) + α • (projOp (fun c ↦ P c t) - P b t) := by
  intro b
  have hdx_I : Tendsto (fun p : ℝ × ℝ ↦
      MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (dxP_fam p.1 p.2 b) t)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (dxP b t)) :=
    tendsto_riemannLiouvilleIntegral_one_sub_of_tendstoUniformlyOn ht tendsto_fst (hdx b)
      (hdx_fam_cont.mono fun _ h ↦ h b) (hdx_lim b)
  have h1 : Tendsto (fun p : ℝ × ℝ ↦
      -((v * rtSign b) •
          MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (dxP_fam p.1 p.2 b) t))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (-((v * rtSign b) • dxP b t))) :=
    (hdx_I.const_smul _).neg
  have hP_I : ∀ c : Bool, Tendsto (fun p : ℝ × ℝ ↦
      MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 c) t)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (P c t)) := fun c ↦
    tendsto_riemannLiouvilleIntegral_one_sub_of_tendstoUniformlyOn ht tendsto_snd (hP c)
      (hP_fam_cont.mono fun _ h ↦ h c) (hP_lim c)
  have hproj : Tendsto (fun p : ℝ × ℝ ↦
      projOp (fun c ↦ MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 c) t))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (projOp (fun c ↦ P c t))) := by
    change Tendsto (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) •
      (MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 true) t +
        MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 false) t))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 ((1 / 2 : ℝ) • (P true t + P false t)))
    exact ((hP_I true).add (hP_I false)).const_smul _
  have h2 : Tendsto (fun p : ℝ × ℝ ↦
      α • (projOp (fun c ↦
            MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 c) t) -
        MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 b) t))
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (α • (projOp (fun c ↦ P c t) - P b t))) :=
    (hproj.sub (hP_I b)).const_smul α
  have hrhs := h1.add h2
  have heq : (fun p : ℝ × ℝ ↦ MeasureTheory.caputoDeriv ν 0 (P_fam p.1 p.2 b) t) =ᶠ[
      𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)]
      (fun p : ℝ × ℝ ↦
        -((v * rtSign b) •
            MeasureTheory.riemannLiouvilleIntegral (1 - p.1) 0 (dxP_fam p.1 p.2 b) t) +
          α • (projOp (fun c ↦
                MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 c) t) -
            MeasureTheory.riemannLiouvilleIntegral (1 - p.2) 0 (P_fam p.1 p.2 b) t)) :=
    hgfrt.mono fun _ h ↦ h b
  exact tendsto_nhds_unique (hcap_lim b) (hrhs.congr' heq.symm)

end Papers.arxiv_2410_10608
