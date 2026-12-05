module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14253.Defs
public import Papers.arxiv_2404_14253.RotationalReduction

public import Papers.arxiv_2404_14253.MainFormulaPrep

import PaperLib.Geometry.BlaschkePetkantschin.LinearBlaschkePetkantschin
import PaperLib.Geometry.BlaschkePetkantschin.LinearIntersectionBP
import PaperLib.Geometry.BlaschkePetkantschin.RelativeAffineGrassmannian
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Section 4.1 & Section 7.1: Mixed Linear-Affine Blaschke–Petkantschin Formula

Formalization of Theorem 4.1 (`\label{ThmGeneral}`, `\eqref{eq:defJ}`, `\eqref{eq:Ddef}`,
`EmilMarkusChristoph.tex:390–413`) and its complete proof in Section 7.1
(`EmilMarkusChristoph.tex:886–1284`), including the Gamma/sphere-area telescoping identity
`\eqref{eq:!!!const}` (`bpInterConst_mul_ratajAxisConst_eq_bpConst`).
-/

public section

noncomputable section

namespace Papers.arxiv_2404_14253

open MeasureTheory EuclideanSpace ProbabilityTheory
open scoped ENNReal InnerProductSpace MeasureTheory EuclideanSpace.AffineGrassmannian


section MainTheoremLintegral

private lemma theorem_general_lintegral_radial {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {f_I H_I : ℝ → ℝ≥0∞} (hf_I : Measurable f_I) (hH_I : Measurable H_I) :
    let f : AffineGrassmannian n γ → ℝ≥0∞ :=
      fun E ↦ f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
    let H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞ :=
      fun E ↦ H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
    (∫⁻ L : Grassmannian n q,
      ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    ENNReal.ofReal (bpConst n q γ) *
      ∫⁻ E : AffineGrassmannian n γ,
        f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  intro f H
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  have hf_m : Measurable f := hf_I.comp (AffineGrassmannian.continuous_infDist_zero n γ).measurable
  have hH_m : Measurable H :=
    hH_I.comp (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable
  let F_GM : Grassmannian n q × Grassmannian n (n - q + γ) → ℝ≥0∞ := fun p ↦
    ∫⁻ x : p.2.toSubmoduleᗮ,
      f (AffineGrassmannian.interLinear hγn (AffineGrassmannian.mkOfPoint p.2 x.1) p.1) *
        H (AffineGrassmannian.mkOfPoint p.2 x.1) ∂volume
  have hF_GM : Measurable F_GM := by
    have hΦ : Measurable fun q :
        (Grassmannian n q × Grassmannian n (n - q + γ)) × EuclideanSpace ℝ (Fin n) ↦
        f (AffineGrassmannian.interLinear hγn (AffineGrassmannian.mkOfPoint q.1.2 q.2) q.1.1) *
          H (AffineGrassmannian.mkOfPoint q.1.2 q.2) :=
      (hf_m.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
        hγn hsum).comp (((AffineGrassmannian.continuous_mkOfPoint n (n - q + γ)).measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_fst.comp measurable_fst)))).mul
        (hH_m.comp ((AffineGrassmannian.continuous_mkOfPoint n (n - q + γ)).measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact measurable_lintegral_orthCompl hpn measurable_snd hΦ
  have h_disint_1 :
      (∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn
        ∂Grassmannian.probMeasure n q hqn.le) =
      ∫⁻ L : Grassmannian n q,
        ∫⁻ M : Grassmannian n (n - q + γ), F_GM (L, M)
          ∂Grassmannian.probMeasure n (n - q + γ) hpn
        ∂Grassmannian.probMeasure n q hqn.le := by
    refine lintegral_congr fun L ↦ ?_
    exact AffineGrassmannian.lintegral_measure hpn
      ((hf_m.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
        hγn hsum).comp (measurable_id.prodMk measurable_const))).mul hH_m)
  have hbp := Grassmannian.lintegral_inter_blaschke_petkantschin
    (by omega : 1 ≤ n) hqn.le hpn (by omega : n ≤ q + (n - q + γ)) hF_GM
  have hdim_cast : ∀ (r : ℕ) (hr : r = γ) (hrn : r ≤ n) (hqr : r ≤ q) (hpr : r ≤ n - q + γ),
      (ENNReal.ofReal (bpInterConst n q r) *
        ∫⁻ L₀ : Grassmannian n r,
          ∫⁻ L : Grassmannian.Containing L₀.toSubmodule q,
            (∫⁻ M : Grassmannian.Containing L₀.toSubmodule (n - q + γ),
              F_GM (L.1, M.1) *
                ENNReal.ofReal (subspaceDet L.1.toSubmodule M.1.toSubmodule ^ r)
              ∂Grassmannian.containingProbMeasure L₀.toSubmodule (n - q + γ)
                (by rw [L₀.finrank_eq]; exact hpr) hpn)
            ∂Grassmannian.containingProbMeasure L₀.toSubmodule q
              (by rw [L₀.finrank_eq]; exact hqr) hqn.le
          ∂Grassmannian.probMeasure n r hrn) =
      ENNReal.ofReal (bpInterConst n q γ) *
        ∫⁻ L₀ : Grassmannian n γ,
          ∫⁻ L : Grassmannian.Containing L₀.toSubmodule q,
            (∫⁻ M : Grassmannian.Containing L₀.toSubmodule (n - q + γ),
              F_GM (L.1, M.1) *
                ENNReal.ofReal (subspaceDet L.1.toSubmodule M.1.toSubmodule ^ γ)
              ∂Grassmannian.containingProbMeasure L₀.toSubmodule (n - q + γ)
                (by rw [L₀.finrank_eq]; exact Nat.le_add_left γ (n - q)) hpn)
            ∂Grassmannian.containingProbMeasure L₀.toSubmodule q
              (by rw [L₀.finrank_eq]; exact hγq.le) hqn.le
          ∂Grassmannian.probMeasure n γ hγn := by
    rintro _ rfl _ _ _; rfl
  have hbp_γ :
      (∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn
        ∂Grassmannian.probMeasure n q hqn.le) =
      ENNReal.ofReal (bpInterConst n q γ) *
        ∫⁻ L₀ : Grassmannian n γ,
          ∫⁻ L : Grassmannian.Containing L₀.toSubmodule q,
            (∫⁻ M : Grassmannian.Containing L₀.toSubmodule (n - q + γ),
              F_GM (L.1, M.1) *
                ENNReal.ofReal (subspaceDet L.1.toSubmodule M.1.toSubmodule ^ γ)
              ∂Grassmannian.containingProbMeasure L₀.toSubmodule (n - q + γ)
                (by rw [L₀.finrank_eq]; exact Nat.le_add_left γ (n - q)) hpn)
            ∂Grassmannian.containingProbMeasure L₀.toSubmodule q
              (by rw [L₀.finrank_eq]; exact hγq.le) hqn.le
          ∂Grassmannian.probMeasure n γ hγn := by
    rw [h_disint_1, hbp,
      hdim_cast (q + (n - q + γ) - n) (by omega) (by omega) (by omega) (by omega)]
  let m := n - γ
  let s := q - γ
  let p := (n - q + γ) - γ
  have hm2 : 2 ≤ m := by omega
  have hs1 : 1 ≤ s := by omega
  have hp1 : 1 ≤ p := by omega
  have hsp : s + p = m := by omega
  let W_int : ℝ≥0∞ :=
    ∫⁻ W₁ : Grassmannian m s,
      ∫⁻ W₂ : Grassmannian m p,
        (∫⁻ x : W₁.toSubmodule,
          f_I ‖x‖ * H_I ‖W₂.toSubmoduleᗮ.starProjection x.1‖ ∂volume) *
          ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (γ + 1))
        ∂Grassmannian.probMeasure m p (by omega)
      ∂Grassmannian.probMeasure m s (by omega)
  have h_L₀_eval : ∀ L₀ : Grassmannian n γ,
      (∫⁻ L : Grassmannian.Containing L₀.toSubmodule q,
        (∫⁻ M : Grassmannian.Containing L₀.toSubmodule (n - q + γ),
          F_GM (L.1, M.1) *
            ENNReal.ofReal (subspaceDet L.1.toSubmodule M.1.toSubmodule ^ γ)
          ∂Grassmannian.containingProbMeasure L₀.toSubmodule (n - q + γ)
            (L₀.finrank_eq.trans_le (by omega)) hpn)
        ∂Grassmannian.containingProbMeasure L₀.toSubmodule q
          (L₀.finrank_eq.trans_le hγq.le) hqn.le) = W_int := by
    intro L₀
    have hfin_L₀O : Module.finrank ℝ L₀.toSubmoduleᗮ = m := by
      rw [finrank_orth_eq, L₀.finrank_eq]
    let e₀ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] L₀.toSubmoduleᗮ :=
      ((stdOrthonormalBasis ℝ L₀.toSubmoduleᗮ).reindex (finCongr hfin_L₀O)).repr.symm
    let U₀ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      L₀.toSubmoduleᗮ.subtype.comp e₀.toLinearIsometry.toLinearMap
    have hU₀_inj : Function.Injective U₀ := Subtype.val_injective.comp e₀.injective
    have hm_outer : Measurable fun L : Grassmannian.Containing L₀.toSubmodule q ↦
        ∫⁻ M : Grassmannian.Containing L₀.toSubmodule (n - q + γ),
          F_GM (L.1, M.1) *
            ENNReal.ofReal (subspaceDet L.1.toSubmodule M.1.toSubmodule ^ γ)
          ∂Grassmannian.containingProbMeasure L₀.toSubmodule (n - q + γ)
            (L₀.finrank_eq.trans_le (by omega)) hpn := by
      have hm_in : ∀ L : Grassmannian.Containing L₀.toSubmodule q,
          Measurable fun M : Grassmannian.Containing L₀.toSubmodule (n - q + γ) ↦
            F_GM (L.1, M.1) *
              ENNReal.ofReal (subspaceDet L.1.toSubmodule M.1.toSubmodule ^ γ) := fun L ↦
        (hF_GM.comp (measurable_const.prodMk measurable_subtype_coe)).mul
          (((measurable_subspaceDet_grassmannian n q (n - q + γ)).comp
            (measurable_const.prodMk measurable_subtype_coe)).pow_const _).ennreal_ofReal
      have h_emb_L : ∀ L : Grassmannian.Containing L₀.toSubmodule q,
          (∫⁻ M : Grassmannian.Containing L₀.toSubmodule (n - q + γ),
            F_GM (L.1, M.1) *
              ENNReal.ofReal (subspaceDet L.1.toSubmodule M.1.toSubmodule ^ γ)
            ∂Grassmannian.containingProbMeasure L₀.toSubmodule (n - q + γ)
              (L₀.finrank_eq.trans_le (by omega)) hpn) =
          ∫⁻ W₂ : Grassmannian m p,
            F_GM (L.1, ⟨L₀.toSubmodule ⊔ W₂.toSubmodule.map U₀, by
              have hdisj : Disjoint L₀.toSubmodule (W₂.toSubmodule.map U₀) := by
                rw [disjoint_iff, Submodule.eq_bot_iff]
                rintro x ⟨hx0, w, _, rfl⟩
                exact (Submodule.mem_bot ℝ).mp
                  (L₀.toSubmodule.orthogonal_disjoint.le_bot ⟨hx0, (e₀ w).2⟩)
              have hd := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule
                (W₂.toSubmodule.map U₀)
              rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, L₀.finrank_eq,
                (Submodule.equivMapOfInjective _ hU₀_inj W₂.toSubmodule).finrank_eq.symm,
                W₂.finrank_eq] at hd
              omega⟩) *
              ENNReal.ofReal (subspaceDet L.1.toSubmodule
                (L₀.toSubmodule ⊔ W₂.toSubmodule.map U₀) ^ γ)
            ∂Grassmannian.probMeasure m p (by omega) :=
        fun L ↦ lintegral_containingProbMeasure_embed L₀ (by omega : γ ≤ n - q + γ) hpn e₀
          (hm_in L)
      simp_rw [h_emb_L]
      let G₂ : Grassmannian m p → Grassmannian n (n - q + γ) := fun W₂ ↦
        ⟨L₀.toSubmodule ⊔ W₂.toSubmodule.map U₀, by
          have hdisj : Disjoint L₀.toSubmodule (W₂.toSubmodule.map U₀) := by
            rw [disjoint_iff, Submodule.eq_bot_iff]
            rintro x ⟨hx0, w, _, rfl⟩
            exact (Submodule.mem_bot ℝ).mp
              (L₀.toSubmodule.orthogonal_disjoint.le_bot ⟨hx0, (e₀ w).2⟩)
          have hd := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule
            (W₂.toSubmodule.map U₀)
          rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, L₀.finrank_eq,
            (Submodule.equivMapOfInjective _ hU₀_inj W₂.toSubmodule).finrank_eq.symm,
            W₂.finrank_eq] at hd
          omega⟩
      have hG₂_meas : Measurable G₂ := by
        let hle_dim : Module.finrank ℝ L₀.toSubmodule ≤ n - q + γ := by
          rw [L₀.finrank_eq]; omega
        let castW : Grassmannian m p →
            Grassmannian m ((n - q + γ) - Module.finrank ℝ L₀.toSubmodule) :=
          fun W₂ ↦ ⟨W₂.toSubmodule, by rw [W₂.finrank_eq, L₀.finrank_eq]⟩
        have hcast_W : Measurable castW := by
          have : ∀ (d : ℕ) (hd : d = γ) (hle : (n - q + γ) - d ≤ m),
              Measurable fun W₂ : Grassmannian m p ↦
                (⟨W₂.toSubmodule, by rw [W₂.finrank_eq, hd]⟩ :
                  Grassmannian m ((n - q + γ) - d)) := by
            rintro _ rfl _; exact measurable_id
          exact this (Module.finrank ℝ L₀.toSubmodule) L₀.finrank_eq
            (by rw [L₀.finrank_eq]; dsimp only [m]; omega)
        have heq_G₂ : G₂ = fun W₂ ↦
            (Grassmannian.embedContaining e₀ hle_dim (castW W₂)).1 := by
          funext W₂; apply Grassmannian.ext
          exact (Grassmannian.toSubmodule_embedContaining e₀ hle_dim (castW W₂)).symm
        rw [heq_G₂]
        exact measurable_subtype_coe.comp
          ((Grassmannian.embedContaining e₀ hle_dim).continuous.measurable.comp hcast_W)
      exact ((hF_GM.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
        (hG₂_meas.comp measurable_snd))).mul
        (((measurable_subspaceDet_grassmannian n q (n - q + γ)).comp
          ((measurable_subtype_coe.comp measurable_fst).prodMk
            (hG₂_meas.comp measurable_snd))).pow_const _).ennreal_ofReal).lintegral_prod_right'
    rw [lintegral_containingProbMeasure_embed L₀ hγq.le hqn.le e₀ hm_outer]
    refine lintegral_congr fun W₁ ↦ ?_
    let L₁_sub := L₀.toSubmodule ⊔ W₁.toSubmodule.map U₀
    have hL₁_le : L₀.toSubmodule ≤ L₁_sub := le_sup_left
    have hL₁_dim : Module.finrank ℝ L₁_sub = q := by
      have hdisj : Disjoint L₀.toSubmodule (W₁.toSubmodule.map U₀) := by
        rw [disjoint_iff, Submodule.eq_bot_iff]
        rintro x ⟨hx0, w, _, rfl⟩
        exact (Submodule.mem_bot ℝ).mp (L₀.toSubmodule.orthogonal_disjoint.le_bot ⟨hx0, (e₀ w).2⟩)
      have hd := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule (W₁.toSubmodule.map U₀)
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, L₀.finrank_eq,
        (Submodule.equivMapOfInjective _ hU₀_inj W₁.toSubmodule).finrank_eq.symm,
        W₁.finrank_eq] at hd
      dsimp only [L₁_sub]
      omega
    let L₁ : Grassmannian.Containing L₀.toSubmodule q := ⟨⟨L₁_sub, hL₁_dim⟩, hL₁_le⟩
    have hm_M : Measurable fun M : Grassmannian.Containing L₀.toSubmodule (n - q + γ) ↦
        F_GM (L₁.1, M.1) *
          ENNReal.ofReal (subspaceDet L₁.1.toSubmodule M.1.toSubmodule ^ γ) :=
      (hF_GM.comp (measurable_const.prodMk measurable_subtype_coe)).mul
        (((measurable_subspaceDet_grassmannian n q (n - q + γ)).comp
          (measurable_const.prodMk measurable_subtype_coe)).pow_const _).ennreal_ofReal
    rw [lintegral_containingProbMeasure_embed L₀ (by omega : γ ≤ n - q + γ) hpn e₀ hm_M]
    have hae := Grassmannian.ae_transverse_probMeasure
      (by omega : s ≤ m) (by omega : p ≤ m) (by omega : m ≤ s + p) W₁
    refine lintegral_congr_ae (hae.mono fun W₂ hsupW ↦ ?_)
    let L₂_sub := L₀.toSubmodule ⊔ W₂.toSubmodule.map U₀
    have hL₂_le : L₀.toSubmodule ≤ L₂_sub := le_sup_left
    have hL₂_dim : Module.finrank ℝ L₂_sub = n - q + γ := by
      dsimp only [L₂_sub]
      have hdisj : Disjoint L₀.toSubmodule (W₂.toSubmodule.map U₀) := by
        rw [disjoint_iff, Submodule.eq_bot_iff]
        rintro x ⟨hx0, w, _, rfl⟩
        exact (Submodule.mem_bot ℝ).mp (L₀.toSubmodule.orthogonal_disjoint.le_bot ⟨hx0, (e₀ w).2⟩)
      have hd := Submodule.finrank_sup_add_finrank_inf_eq L₀.toSubmodule (W₂.toSubmodule.map U₀)
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, L₀.finrank_eq,
        (Submodule.equivMapOfInjective _ hU₀_inj W₂.toSubmodule).finrank_eq.symm,
        W₂.finrank_eq] at hd
      dsimp only [p] at hd
      omega
    let L₂ : Grassmannian.Containing L₀.toSubmodule (n - q + γ) := ⟨⟨L₂_sub, hL₂_dim⟩, hL₂_le⟩
    have hsup12 : L₁.1.toSubmodule ⊔ L₂.1.toSubmodule = ⊤ := by
      change L₁_sub ⊔ L₂_sub = ⊤
      have hrange : LinearMap.range U₀ = L₀.toSubmoduleᗮ := by
        ext y; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, U₀]
        exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (e₀ w).2, fun hy ↦ ⟨e₀.symm ⟨y, hy⟩, by simp⟩⟩
      have hsup_map : W₁.toSubmodule.map U₀ ⊔ W₂.toSubmodule.map U₀ = L₀.toSubmoduleᗮ := by
        rw [← Submodule.map_sup, hsupW, Submodule.map_top, hrange]
      have hmem : L₀.toSubmodule ⊔ L₀.toSubmoduleᗮ ≤ L₁_sub ⊔ L₂_sub := by
        refine sup_le (le_sup_left.trans le_sup_left) ?_
        rw [← hsup_map]
        exact sup_le (le_sup_right.trans le_sup_left) (le_sup_right.trans le_sup_right)
      rw [eq_top_iff]
      intro x _
      refine hmem ?_
      rw [← Submodule.starProjection_add_starProjection_orthogonal (K := L₀.toSubmodule) x]
      exact Submodule.add_mem_sup (Submodule.starProjection_apply_mem L₀.toSubmodule x)
        (Submodule.starProjection_apply_mem L₀.toSubmoduleᗮ x)
    have hdet_eq : subspaceDet L₁_sub L₂_sub = subspaceDet W₁.toSubmodule W₂.toSubmodule := by
      have hW₁_orth : W₁.toSubmodule.map U₀ ≤ L₀.toSubmoduleᗮ := by
        rintro _ ⟨w, _, rfl⟩; exact (e₀ w).2
      have hW₂_orth : W₂.toSubmodule.map U₀ ≤ L₀.toSubmoduleᗮ := by
        rintro _ ⟨w, _, rfl⟩; exact (e₀ w).2
      have hdim_sum : Module.finrank ℝ L₀.toSubmoduleᗮ ≤
          Module.finrank ℝ (W₁.toSubmodule.map U₀) + Module.finrank ℝ (W₂.toSubmodule.map U₀) := by
        rw [hfin_L₀O,
          (Submodule.equivMapOfInjective _ hU₀_inj W₁.toSubmodule).finrank_eq.symm,
          (Submodule.equivMapOfInjective _ hU₀_inj W₂.toSubmodule).finrank_eq.symm,
          W₁.finrank_eq, W₂.finrank_eq]
        omega
      rw [subspaceDet_sup_of_le_orthogonal hW₁_orth hW₂_orth hdim_sum]
      have hcomap : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)),
          (W.map U₀).comap L₀.toSubmoduleᗮ.subtype = W.map e₀.toLinearMap := fun W ↦ by
        ext y; simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map]
        exact ⟨fun ⟨w, hw, hw_eq⟩ ↦ ⟨w, hw, Subtype.ext hw_eq⟩,
          fun ⟨w, hw, hw_eq⟩ ↦ ⟨w, hw, congrArg Subtype.val hw_eq⟩⟩
      rw [hcomap W₁.toSubmodule, hcomap W₂.toSubmodule, subspaceDet_map_linearIsometryEquiv]
    have h_inner_eval := lintegral_orthCompl_interLinear_eq hqn hγq hf_I hH_I L₀ L₁ L₂ hsup12
    change F_GM (L₁.1, L₂.1) *
        ENNReal.ofReal (subspaceDet L₁.1.toSubmodule L₂.1.toSubmodule ^ γ) = _
    have hF_eq : F_GM (L₁.1, L₂.1) =
        ENNReal.ofReal (subspaceDet L₁.1.toSubmodule L₂.1.toSubmodule) *
          ∫⁻ t' : ↥((L₁.1.toSubmodule ⊓ L₀.toSubmoduleᗮ).comap L₀.toSubmoduleᗮ.subtype),
            f_I ‖(t' : EuclideanSpace ℝ (Fin n))‖ *
              H_I ‖L₂.1.toSubmoduleᗮ.starProjection (t' : EuclideanSpace ℝ (Fin n))‖ ∂volume :=
      h_inner_eval
    rw [hF_eq, mul_right_comm,
      ← ENNReal.ofReal_mul (subspaceDet_nonneg L₁.1.toSubmodule L₂.1.toSubmodule),
      ← pow_succ']
    change (ENNReal.ofReal (subspaceDet L₁_sub L₂_sub ^ (γ + 1)) *
        ∫⁻ t' : ↥((L₁_sub ⊓ L₀.toSubmoduleᗮ).comap L₀.toSubmoduleᗮ.subtype),
          f_I ‖(t' : EuclideanSpace ℝ (Fin n))‖ *
            H_I ‖L₂_subᗮ.starProjection (t' : EuclideanSpace ℝ (Fin n))‖ ∂volume) = _
    rw [hdet_eq, mul_comm]
    congr 1
    let B₁' := (L₁_sub ⊓ L₀.toSubmoduleᗮ).comap L₀.toSubmoduleᗮ.subtype
    let ψ₁ : W₁.toSubmodule ≃ₗᵢ[ℝ] B₁' :=
      { toFun := fun x ↦ ⟨e₀ x.1, ⟨Submodule.mem_sup_right (Submodule.mem_map_of_mem x.2),
          (e₀ x.1).2⟩⟩
        invFun := fun t' ↦ ⟨e₀.symm t'.1, by
          have ht' : (t'.1 : EuclideanSpace ℝ (Fin n)) ∈ L₀.toSubmodule ⊔ W₁.toSubmodule.map U₀ :=
            t'.2.1
          rcases Submodule.mem_sup.mp ht' with ⟨a, ha, _, ⟨w, hw, rfl⟩, haw⟩
          have h0 : a = 0 := by
            have ha_eq : a = U₀ (e₀.symm t'.1 - w) := by
              have ht1 : (t'.1 : EuclideanSpace ℝ (Fin n)) = U₀ (e₀.symm t'.1) := by
                change (t'.1 : EuclideanSpace ℝ (Fin n)) = (e₀ (e₀.symm t'.1) :
                  EuclideanSpace ℝ (Fin n))
                rw [e₀.apply_symm_apply]
              rw [map_sub, ← ht1]
              exact eq_sub_of_add_eq haw
            exact (Submodule.mem_bot ℝ).mp (L₀.toSubmodule.orthogonal_disjoint.le_bot
              ⟨ha, ha_eq ▸ (e₀ _).2⟩)
          subst h0
          rw [zero_add] at haw
          have heq_w : e₀.symm t'.1 = w := by
            apply e₀.injective
            apply Subtype.ext
            change (e₀ (e₀.symm t'.1) : EuclideanSpace ℝ (Fin n)) = U₀ w
            rw [e₀.apply_symm_apply, haw]
          exact heq_w ▸ hw⟩
        map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp))
        map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (by simp))
        left_inv := fun x ↦ Subtype.ext (e₀.symm_apply_apply x.1)
        right_inv := fun t' ↦ Subtype.ext (e₀.apply_symm_apply t'.1)
        norm_map' := fun x ↦ e₀.norm_map x.1 }
    have hm_t' : Measurable fun t' : B₁' ↦
        f_I ‖(t' : EuclideanSpace ℝ (Fin n))‖ *
          H_I ‖L₂_subᗮ.starProjection (t' : EuclideanSpace ℝ (Fin n))‖ :=
      (hf_I.comp (continuous_norm.comp
        (continuous_subtype_val.comp continuous_subtype_val)).measurable).mul
        (hH_I.comp (continuous_norm.comp (L₂_subᗮ.starProjection.continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val))).measurable)
    rw [← ψ₁.measurePreserving.map_eq, lintegral_map hm_t' ψ₁.continuous.measurable]
    refine lintegral_congr fun x ↦ ?_
    have hx_norm : ‖((ψ₁ x : B₁') : EuclideanSpace ℝ (Fin n))‖ = ‖x‖ := e₀.norm_map x.1
    have hproj_norm : ‖L₂_subᗮ.starProjection ((ψ₁ x : B₁') : EuclideanSpace ℝ (Fin n))‖ =
        ‖W₂.toSubmoduleᗮ.starProjection x.1‖ := by
      have hproj : L₂_subᗮ.starProjection (e₀ x.1 : EuclideanSpace ℝ (Fin n)) =
          (e₀ (W₂.toSubmoduleᗮ.starProjection x.1) : EuclideanSpace ℝ (Fin n)) := by
        have hmem : (e₀ (W₂.toSubmoduleᗮ.starProjection x.1) :
            EuclideanSpace ℝ (Fin n)) ∈ L₂_subᗮ := by
          rw [← Submodule.inf_orthogonal, Submodule.mem_inf]
          refine ⟨(e₀ _).2, ?_⟩
          rw [Submodule.mem_orthogonal]
          rintro _ ⟨w, hw, rfl⟩
          change ⟪(e₀ w : EuclideanSpace ℝ (Fin n)),
            (e₀ (W₂.toSubmoduleᗮ.starProjection x.1) : EuclideanSpace ℝ (Fin n))⟫_ℝ = 0
          rw [show ⟪(e₀ w : EuclideanSpace ℝ (Fin n)),
              (e₀ (W₂.toSubmoduleᗮ.starProjection x.1) : EuclideanSpace ℝ (Fin n))⟫_ℝ =
            ⟪e₀ w, e₀ (W₂.toSubmoduleᗮ.starProjection x.1)⟫_ℝ from rfl,
            e₀.inner_map_map]
          exact (Submodule.mem_orthogonal W₂.toSubmodule _).mp
            (Submodule.starProjection_apply_mem W₂.toSubmoduleᗮ x.1) w hw
        have hsub : (e₀ x.1 : EuclideanSpace ℝ (Fin n)) -
            (e₀ (W₂.toSubmoduleᗮ.starProjection x.1) : EuclideanSpace ℝ (Fin n)) ∈ L₂_sub := by
          have heq : (e₀ x.1 : EuclideanSpace ℝ (Fin n)) -
              (e₀ (W₂.toSubmoduleᗮ.starProjection x.1) : EuclideanSpace ℝ (Fin n)) =
              U₀ (W₂.toSubmodule.starProjection x.1) := by
            change U₀ x.1 - U₀ (W₂.toSubmoduleᗮ.starProjection x.1) = _
            rw [← map_sub, Submodule.starProjection_orthogonal_val, sub_sub_cancel]
          rw [heq]
          exact Submodule.mem_sup_right
            (Submodule.mem_map_of_mem (Submodule.starProjection_apply_mem W₂.toSubmodule x.1))
        exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun v hv ↦ by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal _ _).mp
            (Submodule.le_orthogonal_orthogonal L₂_sub hsub) v hv
      change ‖L₂_subᗮ.starProjection (e₀ x.1 : EuclideanSpace ℝ (Fin n))‖ = _
      rw [hproj]
      exact e₀.norm_map _
    rw [hx_norm, hproj_norm]
  simp_rw [h_L₀_eval, lintegral_const, measure_univ, mul_one] at hbp_γ
  -- Expand `W_int` in polar coordinates and swap `r` outside:
  let K_sp : Grassmannian m s × Grassmannian m p × ℝ → ℝ≥0∞ := fun q ↦
    ∫⁻ u in Metric.sphere (0 : q.1.toSubmodule) 1,
      H_I (q.2.2 * subspaceDet (ℝ ∙ u.1) q.2.1.toSubmodule) *
        ENNReal.ofReal (subspaceDet q.1.toSubmodule q.2.1.toSubmodule ^ (γ + 1))
    ∂μHE[s - 1]
  have hK_sp : Measurable K_sp := by
    let F_sp : (Grassmannian m s × Grassmannian m p × ℝ) × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ :=
      fun q ↦
        H_I (q.1.2.2 * subspaceDet (ℝ ∙ q.2) q.1.2.1.toSubmodule) *
          ENNReal.ofReal (subspaceDet q.1.1.toSubmodule q.1.2.1.toSubmodule ^ (γ + 1))
    have hF_sp : Measurable F_sp :=
      (hH_I.comp ((measurable_snd.comp (measurable_snd.comp measurable_fst)).mul
        ((measurable_subspaceDet_span_singleton (by omega : p < m)).comp
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
            measurable_snd)))).mul
        (((measurable_subspaceDet_grassmannian m s p).comp
          ((measurable_fst.comp measurable_fst).prodMk
            (measurable_fst.comp (measurable_snd.comp measurable_fst)))).pow_const _).ennreal_ofReal
    exact measurable_lintegral_sphere_family (by omega : 0 < s) measurable_fst hF_sp
  have hm_W₁W₂r : Measurable fun q : (Grassmannian m s × Grassmannian m p) × ℝ ↦
      f_I q.2 * ENNReal.ofReal (q.2 ^ (s - 1)) * K_sp (q.1.1, q.1.2, q.2) :=
    ((hf_I.comp measurable_snd).mul ((measurable_snd.pow_const _).ennreal_ofReal)).mul
      (hK_sp.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hW_polar : ∀ (W₁ : Grassmannian m s) (W₂ : Grassmannian m p),
      ((∫⁻ x : W₁.toSubmodule,
          f_I ‖x‖ * H_I ‖W₂.toSubmoduleᗮ.starProjection x.1‖ ∂volume) *
          ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (γ + 1))) =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        f_I r * ENNReal.ofReal (r ^ (s - 1)) * K_sp (W₁, W₂, r) := by
    intro W₁ W₂
    have hm_x : Measurable fun x : W₁.toSubmodule ↦
        f_I ‖x‖ * H_I ‖W₂.toSubmoduleᗮ.starProjection x.1‖ :=
      (hf_I.comp continuous_norm.measurable).mul
        (hH_I.comp (continuous_norm.comp
          (W₂.toSubmoduleᗮ.starProjection.continuous.comp continuous_subtype_val)).measurable)
    rw [lintegral_polar_submodule W₁.finrank_eq hs1 hm_x]
    have hm_r_in : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (s - 1)) *
        ∫⁻ u in Metric.sphere (0 : W₁.toSubmodule) 1,
          f_I ‖r • u‖ * H_I ‖W₂.toSubmoduleᗮ.starProjection (r • u).1‖ ∂μHE[s - 1] := by
      have hm_sp1 : Measurable fun r : ℝ ↦
          ∫⁻ u in Metric.sphere (0 : W₁.toSubmodule) 1,
            f_I ‖r • u‖ * H_I ‖W₂.toSubmoduleᗮ.starProjection (r • u).1‖ ∂μHE[s - 1] := by
        let F1 : ℝ × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun q ↦
          f_I ‖q.1 • q.2‖ * H_I ‖W₂.toSubmoduleᗮ.starProjection (q.1 • q.2)‖
        have hF1 : Measurable F1 :=
          (hf_I.comp (continuous_norm.comp (continuous_fst.smul continuous_snd)).measurable).mul
            (hH_I.comp (continuous_norm.comp (W₂.toSubmoduleᗮ.starProjection.continuous.comp
              (continuous_fst.smul continuous_snd))).measurable)
        exact measurable_lintegral_sphere_family hs1 (measurable_const (a := W₁)) hF1
      exact ((measurable_id.pow_const _).ennreal_ofReal).mul hm_sp1
    rw [← lintegral_mul_const _ hm_r_in]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr
    have hW₂_dim : Module.finrank ℝ W₂.toSubmodule <
        Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
      rw [W₂.finrank_eq, finrank_euclideanSpace_fin]; omega
    have hcongr : ∀ u ∈ Metric.sphere (0 : W₁.toSubmodule) 1,
        f_I ‖r • u‖ * H_I ‖W₂.toSubmoduleᗮ.starProjection (r • u).1‖ *
          ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (γ + 1)) =
        f_I r * (H_I (r * subspaceDet (ℝ ∙ u.1) W₂.toSubmodule) *
          ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (γ + 1))) := by
      intro u hu
      rw [Metric.mem_sphere, dist_zero_right] at hu
      have hru : ‖r • u‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one]
      have hproj : ‖W₂.toSubmoduleᗮ.starProjection (r • u).1‖ =
          r * subspaceDet (ℝ ∙ u.1) W₂.toSubmodule := by
        rw [Submodule.coe_smul, map_smul, norm_smul, Real.norm_of_nonneg hr_pos.le,
          subspaceDet_span_singleton (show ‖u.1‖ = 1 from hu) hW₂_dim]
      rw [hru, hproj, mul_assoc]
    have hm_u1 : Measurable fun u : W₁.toSubmodule ↦
        f_I ‖r • u‖ * H_I ‖W₂.toSubmoduleᗮ.starProjection (r • u).1‖ :=
      hm_x.comp (measurable_const_smul r)
    have hm_u2 : Measurable fun u : W₁.toSubmodule ↦
        H_I (r * subspaceDet (ℝ ∙ u.1) W₂.toSubmodule) *
          ENNReal.ofReal (subspaceDet W₁.toSubmodule W₂.toSubmodule ^ (γ + 1)) :=
      (hH_I.comp (measurable_const.mul
        ((measurable_subspaceDet_span_singleton (by omega : p < m)).comp
          (measurable_const.prodMk measurable_subtype_coe)))).mul measurable_const
    rw [mul_assoc, ← lintegral_mul_const _ hm_u1,
      setLIntegral_congr_fun Metric.isClosed_sphere.measurableSet hcongr,
      lintegral_const_mul _ hm_u2, ← mul_assoc, mul_comm (ENNReal.ofReal (r ^ (s - 1))) (f_I r)]
  have hW_int_eq : W_int =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ) *
          (sphereArea s / sphereArea m) * (sphereArea s * sphereArea p)) *
        (f_I r * ENNReal.ofReal (r ^ (s - 1)) * jhWeightENNReal n q H_I r) := by
    dsimp only [W_int]
    simp_rw [hW_polar]
    have hprod_W :
        (∫⁻ W₁ : Grassmannian m s,
          ∫⁻ W₂ : Grassmannian m p,
            (∫⁻ r in Set.Ioi (0 : ℝ), f_I r * ENNReal.ofReal (r ^ (s - 1)) * K_sp (W₁, W₂, r))
            ∂Grassmannian.probMeasure m p (by omega)
          ∂Grassmannian.probMeasure m s (by omega)) =
        ∫⁻ q : Grassmannian m s × Grassmannian m p,
          (∫⁻ r in Set.Ioi (0 : ℝ), f_I r * ENNReal.ofReal (r ^ (s - 1)) * K_sp (q.1, q.2, r))
          ∂((Grassmannian.probMeasure m s (by omega)).prod
            (Grassmannian.probMeasure m p (by omega))) :=
      (lintegral_prod (fun q : Grassmannian m s × Grassmannian m p ↦
        ∫⁻ r in Set.Ioi (0 : ℝ), f_I r * ENNReal.ofReal (r ^ (s - 1)) * K_sp (q.1, q.2, r))
        hm_W₁W₂r.lintegral_prod_right'.aemeasurable).symm
    rw [hprod_W, lintegral_lintegral_swap hm_W₁W₂r.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    have hm_W₁W₂ : Measurable fun q : Grassmannian m s × Grassmannian m p ↦
        f_I r * ENNReal.ofReal (r ^ (s - 1)) * K_sp (q.1, q.2, r) :=
      hm_W₁W₂r.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_prod _ hm_W₁W₂.aemeasurable]
    have h_swap_W :
        (∫⁻ W₁ : Grassmannian m s,
          ∫⁻ W₂ : Grassmannian m p,
            f_I r * ENNReal.ofReal (r ^ (s - 1)) * K_sp (W₁, W₂, r)
            ∂Grassmannian.probMeasure m p (by omega)
          ∂Grassmannian.probMeasure m s (by omega)) =
        ∫⁻ W₂ : Grassmannian m p,
          ∫⁻ W₁ : Grassmannian m s,
            f_I r * ENNReal.ofReal (r ^ (s - 1)) * K_sp (W₁, W₂, r)
            ∂Grassmannian.probMeasure m s (by omega)
          ∂Grassmannian.probMeasure m p (by omega) :=
      lintegral_lintegral_swap hm_W₁W₂.aemeasurable
    rw [h_swap_W]
    have h_each_W₂ : ∀ W₂ : Grassmannian m p,
        (∫⁻ W₁ : Grassmannian m s,
          f_I r * ENNReal.ofReal (r ^ (s - 1)) * K_sp (W₁, W₂, r)
          ∂Grassmannian.probMeasure m s (by omega)) =
        ENNReal.ofReal (ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ) *
            (sphereArea s / sphereArea m) * (sphereArea s * sphereArea p)) *
          (f_I r * ENNReal.ofReal (r ^ (s - 1)) * jhWeightENNReal n q H_I r) := by
      intro W₂
      have hm_K_W₁ : Measurable fun W₁ : Grassmannian m s ↦ K_sp (W₁, W₂, r) :=
        hK_sp.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_const_mul _ hm_K_W₁]
      have h_kern := lintegral_grassmannian_sphere_kernel (γ := γ) hm2 hs1 hp1 hsp hH_I r W₂
      change f_I r * ENNReal.ofReal (r ^ (s - 1)) *
          (∫⁻ W₁ : Grassmannian m s, K_sp (W₁, W₂, r) ∂Grassmannian.probMeasure m s _) = _
      rw [h_kern]
      have hsq : s + γ = q := by omega
      have hpq : p = n - q := by omega
      have hjh : (∫⁻ z in Set.Ioo (0 : ℝ) 1,
          H_I (r * z) * ENNReal.ofReal (z ^ (s + γ) * (1 - z ^ 2) ^ (((p : ℕ) : ℝ) / 2 - 1))) =
          jhWeightENNReal n q H_I r := by
        rw [jhWeightENNReal_apply, hsq, hpq]
      rw [hjh]
      ring
    simp_rw [h_each_W₂, lintegral_const, measure_univ, mul_one]
  have hm_rhs_r : Measurable fun r : ℝ ↦
      f_I r * ENNReal.ofReal (r ^ (s - 1)) * jhWeightENNReal n q H_I r :=
    (hf_I.mul ((measurable_id.pow_const _).ennreal_ofReal)).mul
      (measurable_jhWeightENNReal n q hH_I)
  rw [hW_int_eq, lintegral_const_mul _ hm_rhs_r] at hbp_γ
  -- Now evaluate the RHS of the theorem via `lintegral_infDist_zero_measure`:
  let g_rhs : ℝ → ℝ≥0∞ := fun r ↦
    f_I r * ENNReal.ofReal (r ^ (-((n - q : ℕ) : ℝ))) * jhWeightENNReal n q H_I r
  have hg_rhs : Measurable g_rhs :=
    (hf_I.mul ((measurable_id.pow_const _).ennreal_ofReal)).mul
      (measurable_jhWeightENNReal n q hH_I)
  have hrhs_polar := AffineGrassmannian.lintegral_infDist_zero_measure (by omega : γ < n) hg_rhs
  change _ = ENNReal.ofReal (bpConst n q γ) *
    ∫⁻ E : AffineGrassmannian n γ, g_rhs (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
      (E : Set _)) ∂AffineGrassmannian.measure n γ hγn
  rw [hrhs_polar]
  have h_r_congr : ∀ r ∈ Set.Ioi (0 : ℝ),
      g_rhs r * ENNReal.ofReal (r ^ (n - γ - 1)) =
        f_I r * ENNReal.ofReal (r ^ (s - 1)) * jhWeightENNReal n q H_I r := by
    intro r hr
    have hr_pos : 0 < r := hr
    dsimp only [g_rhs]
    have hpow_r : ENNReal.ofReal (r ^ (-((n - q : ℕ) : ℝ))) * ENNReal.ofReal (r ^ (n - γ - 1)) =
        ENNReal.ofReal (r ^ (s - 1)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr_pos.le _),
        ← Real.rpow_natCast r (n - γ - 1), ← Real.rpow_add hr_pos,
        ← Real.rpow_natCast r (s - 1)]
      congr 2
      have hcast : (-((n - q : ℕ) : ℝ)) + ((n - γ - 1 : ℕ) : ℝ) = ((s - 1 : ℕ) : ℝ) := by
        have hnat : n - γ - 1 = (n - q) + (s - 1) := by dsimp only [s]; omega
        have hreal : ((n - γ - 1 : ℕ) : ℝ) = ((n - q : ℕ) : ℝ) + ((s - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      exact hcast
    rw [mul_right_comm _ (ENNReal.ofReal (r ^ (-((n - q : ℕ) : ℝ)))), mul_assoc _ _
      (ENNReal.ofReal (r ^ (n - γ - 1))), hpow_r, mul_right_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioi h_r_congr, hbp_γ, ← mul_assoc, ← mul_assoc]
  conv_rhs => rw [← mul_assoc]
  congr 1
  have hm_pos : 0 < sphereArea m := sphereArea_pos (by omega)
  have hconst_real :
      bpInterConst n q γ * (ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ) *
          (sphereArea s / sphereArea m) * sphereArea s * sphereArea p) =
        bpConst n q γ * sphereArea (n - γ) := by
    have htel := bpInterConst_mul_ratajAxisConst_eq_bpConst hn hq1 hqn hγq
    have htel' : bpInterConst n q γ * ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ) *
        (sphereArea s / sphereArea m) * (sphereArea p * sphereArea s / sphereArea m) =
      bpConst n q γ := by
      dsimp only [m, p, s]
      rwa [show (n - q + γ) - γ = n - q by omega]
    calc bpInterConst n q γ * (ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ) *
          (sphereArea s / sphereArea m) * sphereArea s * sphereArea p)
        = (bpInterConst n q γ * ratajAxisConst m p s ((γ + 1 : ℕ) : ℝ) *
            (sphereArea s / sphereArea m) * (sphereArea p * sphereArea s / sphereArea m)) *
          sphereArea m := by
            field_simp [hm_pos.ne']
      _ = bpConst n q γ * sphereArea (n - γ) := by rw [htel']
  rw [← ENNReal.ofReal_mul (bpInterConst_nonneg n q γ),
    ← ENNReal.ofReal_mul (bpConst_pos hqn hγq).le]
  exact congrArg ENNReal.ofReal hconst_real

private lemma theorem_general_lintegral_of_bounded {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞} {H_I : ℝ → ℝ≥0∞}
    (hH_meas : Measurable H_I)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    (N : ℕ) (hH_bound : ∀ r : ℝ, H_I r ≤ (N : ℝ≥0∞))
    {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ L : Grassmannian n q,
      ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    ENNReal.ofReal (bpConst n q γ) *
      ∫⁻ E : AffineGrassmannian n γ,
        f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let μp := AffineGrassmannian.measure n (n - q + γ) hpn
  have hH_m : Measurable H := by
    have heq : H = fun E : AffineGrassmannian n (n - q + γ) ↦
        H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) :=
      funext hH_eq
    rw [heq]
    exact hH_meas.comp (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable
  let tildeMu : Measure (AffineGrassmannian n (n - q + γ)) := μp.withDensity H
  have : SigmaFinite tildeMu := SigmaFinite.withDensity_of_ne_top (Filter.Eventually.of_forall
    fun E ↦ (lt_of_le_of_lt (hH_eq E ▸ hH_bound _) (ENNReal.natCast_lt_top N)).ne)
  have htildeMu : ∀ g : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      tildeMu.map (AffineGrassmannian.rotAct g) = tildeMu := by
    intro g
    have hm_rot : Measurable (AffineGrassmannian.rotAct g :
        AffineGrassmannian n (n - q + γ) → AffineGrassmannian n (n - q + γ)) :=
      ((AffineGrassmannian.continuous_rotAct n (n - q + γ)).comp
        (continuous_const.prodMk continuous_id)).measurable
    ext s hs
    rw [Measure.map_apply hm_rot hs, withDensity_apply _ (hm_rot hs), withDensity_apply _ hs,
      ← lintegral_indicator (hm_rot hs), ← lintegral_indicator hs]
    have hcongr : ∀ E : AffineGrassmannian n (n - q + γ),
        (AffineGrassmannian.rotAct g ⁻¹' s).indicator H E =
          s.indicator H (AffineGrassmannian.rotAct g E) := by
      intro E
      have hHE : H (AffineGrassmannian.rotAct g E) = H E := by
        rw [hH_eq, hH_eq, AffineGrassmannian.infDist_zero_rotAct]
      by_cases hE : AffineGrassmannian.rotAct g E ∈ s
      · rw [Set.indicator_of_mem (show E ∈ AffineGrassmannian.rotAct g ⁻¹' s from hE),
          Set.indicator_of_mem hE, hHE]
      · rw [Set.indicator_of_notMem (show E ∉ AffineGrassmannian.rotAct g ⁻¹' s from hE),
          Set.indicator_of_notMem hE]
    simp_rw [hcongr]
    rw [← lintegral_map (hH_m.indicator hs) hm_rot,
      (AffineGrassmannian.measurePreserving_rotAct hpn g).map_eq]
  let J : AffineGrassmannian n γ → ℝ≥0∞ := fun E ↦
    ENNReal.ofReal (bpConst n q γ) *
      (ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ))) *
        jhWeightENNReal n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
  have hJ_meas : Measurable J :=
    measurable_const.mul
      ((((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
        (-((n - q : ℕ) : ℝ))).ennreal_ofReal).mul
        ((measurable_jhWeightENNReal n q hH_meas).comp
          (AffineGrassmannian.continuous_infDist_zero n γ).measurable))
  have hJ_inv : IsRotationInvariant J := by
    rw [isRotationInvariant_iff]
    intro g E
    dsimp only [J]
    rw [AffineGrassmannian.infDist_zero_rotAct]
  have h_inv_eq : ∀ f₀ : AffineGrassmannian n γ → ℝ≥0∞,
      Measurable f₀ → IsRotationInvariant f₀ →
        (∫⁻ L : Grassmannian n q,
          ∫⁻ E : AffineGrassmannian n (n - q + γ),
            f₀ (AffineGrassmannian.interLinear hγn E L) ∂tildeMu
          ∂Grassmannian.probMeasure n q hqn.le) =
        ∫⁻ E : AffineGrassmannian n γ,
          f₀ E * J E ∂AffineGrassmannian.measure n γ hγn := by
    intro f₀ hf₀_m hf₀_inv
    obtain ⟨f_I, hf_I_m, hf_I_eq⟩ :=
      exists_measurable_radialProfile hn (by omega : γ < n) hf₀_m hf₀_inv
    have h_lhs_rew :
        (∫⁻ L : Grassmannian n q,
          ∫⁻ E : AffineGrassmannian n (n - q + γ),
            f₀ (AffineGrassmannian.interLinear hγn E L) ∂tildeMu
          ∂Grassmannian.probMeasure n q hqn.le) =
        ∫⁻ L : Grassmannian n q,
          ∫⁻ E : AffineGrassmannian n (n - q + γ),
            f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n))
              ((AffineGrassmannian.interLinear hγn E L : AffineGrassmannian n γ) : Set _)) *
              H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
          ∂μp ∂Grassmannian.probMeasure n q hqn.le := by
      refine lintegral_congr fun L ↦ ?_
      have hm_fL : Measurable fun E : AffineGrassmannian n (n - q + γ) ↦
          f₀ (AffineGrassmannian.interLinear hγn E L) :=
        hf₀_m.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
          hγn hsum).comp (measurable_id.prodMk measurable_const))
      rw [lintegral_withDensity_eq_lintegral_mul μp hH_m hm_fL]
      refine lintegral_congr fun E ↦ ?_
      dsimp only [Pi.mul_apply]
      rw [mul_comm, hf_I_eq, hH_eq]
    have h_rad := theorem_general_lintegral_radial hn hq1 hqn hγq hf_I_m hH_meas
    dsimp only at h_rad
    rw [h_lhs_rew, h_rad]
    have hm_rhs_E : Measurable fun E : AffineGrassmannian n γ ↦
        f₀ E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) :=
      (hf₀_m.mul (((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
        (-((n - q : ℕ) : ℝ))).ennreal_ofReal)).mul
        ((measurable_jhWeightENNReal n q hH_meas).comp
          (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
    have hrhs_congr :
        (∫⁻ E : AffineGrassmannian n γ,
          f_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) *
            ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ))) *
            jhWeightENNReal n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
          ∂AffineGrassmannian.measure n γ hγn) =
        ∫⁻ E : AffineGrassmannian n γ,
          f₀ E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ))) *
            jhWeightENNReal n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
          ∂AffineGrassmannian.measure n γ hγn :=
      lintegral_congr fun E ↦ by rw [← hf_I_eq E]
    rw [hrhs_congr, ← lintegral_const_mul _ hm_rhs_E]
    refine lintegral_congr fun E ↦ ?_
    dsimp only [J]
    ring
  have h_res := lemma_enough_rotational hn hq1 hqn hγq tildeMu htildeMu hJ_meas hJ_inv h_inv_eq f hf
  have h_lhs_rew :
      (∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) ∂tildeMu
        ∂Grassmannian.probMeasure n q hqn.le) =
      ∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H E
        ∂μp ∂Grassmannian.probMeasure n q hqn.le := by
    refine lintegral_congr fun L ↦ ?_
    have hm_fL : Measurable fun E : AffineGrassmannian n (n - q + γ) ↦
        f (AffineGrassmannian.interLinear hγn E L) :=
      hf.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
        hγn hsum).comp (measurable_id.prodMk measurable_const))
    rw [lintegral_withDensity_eq_lintegral_mul μp hH_m hm_fL]
    refine lintegral_congr fun E ↦ mul_comm _ _
  have hm_rhs_E : Measurable fun E : AffineGrassmannian n γ ↦
      f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
          (-((n - q : ℕ) : ℝ))) *
        jhWeightENNReal n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) :=
    (hf.mul (((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
      (-((n - q : ℕ) : ℝ))).ennreal_ofReal)).mul
      ((measurable_jhWeightENNReal n q hH_meas).comp
        (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
  rw [← h_lhs_rew, h_res, ← lintegral_const_mul _ hm_rhs_E]
  refine lintegral_congr fun E ↦ ?_
  dsimp only [J]
  ring

private lemma iSup_min_natCast_eq (a : ℝ≥0∞) : (⨆ N : ℕ, min a (N : ℝ≥0∞)) = a := by
  refine le_antisymm (iSup_le fun N ↦ min_le_left a N) ?_
  by_cases ha : a = ⊤
  · subst ha
    simp [ENNReal.iSup_natCast]
  · obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt ha
    exact le_iSup_of_le N (le_min le_rfl hN.le)

/-- **Theorem 4.1 (`\label{ThmGeneral}`, `\eqref{eq:defJ}`, `\eqref{eq:Ddef}`,
`EmilMarkusChristoph.tex:390–413`) — `ℝ≥0∞` Formulation**:
For $n \ge 2$, $1 \le q < n$, $0 \le \gamma < q$, any $\mathrm{SO}(n)$-invariant function
$H(E) = H_I(\mathrm{dist}(0, E))$ on $A(n, n - q + \gamma)$ with Borel measurable radial
profile $H_I : \mathbb{R} \to [0, \infty]$, and any Borel measurable $f : A(n, \gamma) \to
[0, \infty]$,
$$\int_{G(n, q)} \int_{A(n, n - q + \gamma)} f(E \cap L)\, H(E)\, d\mu_{n - q + \gamma}(E)\,
    d\nu_q(L)
  = D(n, q, \gamma) \int_{A(n, \gamma)} f(E)\, \mathrm{dist}(0, E)^{-(n - q)}\,
    J_H(\mathrm{dist}(0, E))\, d\mu_\gamma(E).$$ -/
theorem theorem_general_lintegral {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞} {H_I : ℝ → ℝ≥0∞}
    (hH_meas : Measurable H_I)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ L : Grassmannian n q,
      ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    ENNReal.ofReal (bpConst n q γ) *
      ∫⁻ E : AffineGrassmannian n γ,
        f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  let H_I_N : ℕ → ℝ → ℝ≥0∞ := fun N r ↦ min (H_I r) (N : ℝ≥0∞)
  let H_N : ℕ → AffineGrassmannian n (n - q + γ) → ℝ≥0∞ := fun N E ↦
    H_I_N N (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
  have hH_I_N_meas : ∀ N, Measurable (H_I_N N) := fun N ↦ hH_meas.min measurable_const
  have hH_N_meas : ∀ N, Measurable (H_N N) := fun N ↦
    (hH_I_N_meas N).comp (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable
  have h_each : ∀ N : ℕ,
      (∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H_N N E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn
        ∂Grassmannian.probMeasure n q hqn.le) =
      ENNReal.ofReal (bpConst n q γ) *
        ∫⁻ E : AffineGrassmannian n γ,
          f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
              (-((n - q : ℕ) : ℝ))) *
            jhWeightENNReal n q (H_I_N N)
              (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
          ∂AffineGrassmannian.measure n γ hγn :=
    fun N ↦ theorem_general_lintegral_of_bounded hn hq1 hqn hγq (hH_I_N_meas N)
      (fun _ ↦ rfl) N (fun _ ↦ min_le_right _ _) hf
  have h_lhs_sup :
      (∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn
        ∂Grassmannian.probMeasure n q hqn.le) =
      ⨆ N : ℕ, ∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H_N N E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn
        ∂Grassmannian.probMeasure n q hqn.le := by
    have hm_outer : ∀ N : ℕ, Measurable fun L : Grassmannian n q ↦
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H_N N E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn := by
      intro N
      have hm_pair : Measurable fun p : Grassmannian n q × AffineGrassmannian n (n - q + γ) ↦
          f (AffineGrassmannian.interLinear hγn p.2 p.1) * H_N N p.2 :=
        (hf.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
          hγn hsum).comp measurable_swap)).mul ((hH_N_meas N).comp measurable_snd)
      exact hm_pair.lintegral_prod_right'
    have hmono_outer : Monotone fun N : ℕ ↦ fun L : Grassmannian n q ↦
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H_N N E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn := by
      intro N₁ N₂ hN L
      refine lintegral_mono fun E ↦ mul_le_mul' le_rfl (min_le_min_left _ (Nat.cast_le.mpr hN))
    rw [← lintegral_iSup hm_outer hmono_outer]
    refine lintegral_congr fun L ↦ ?_
    have hm_in : ∀ N : ℕ, Measurable fun E : AffineGrassmannian n (n - q + γ) ↦
        f (AffineGrassmannian.interLinear hγn E L) * H_N N E := fun N ↦
      (hf.comp ((AffineGrassmannian.measurable_interLinear (p := n - q + γ) (q := q)
        hγn hsum).comp (measurable_id.prodMk measurable_const))).mul (hH_N_meas N)
    have hmono_in : Monotone fun N : ℕ ↦ fun E : AffineGrassmannian n (n - q + γ) ↦
        f (AffineGrassmannian.interLinear hγn E L) * H_N N E := by
      intro N₁ N₂ hN E
      exact mul_le_mul' le_rfl (min_le_min_left _ (Nat.cast_le.mpr hN))
    rw [← lintegral_iSup hm_in hmono_in]
    refine lintegral_congr fun E ↦ ?_
    rw [← ENNReal.mul_iSup]
    congr 1
    dsimp only [H_N, H_I_N]
    rw [← hH_eq E]
    exact (iSup_min_natCast_eq (H E)).symm
  have h_rhs_sup :
      (∫⁻ E : AffineGrassmannian n γ,
        f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ hγn) =
      ⨆ N : ℕ, ∫⁻ E : AffineGrassmannian n γ,
        f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q (H_I_N N)
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ hγn := by
    have hm_E : ∀ N : ℕ, Measurable fun E : AffineGrassmannian n γ ↦
        f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q (H_I_N N)
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) := fun N ↦
      (hf.mul (((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
        (-((n - q : ℕ) : ℝ))).ennreal_ofReal)).mul
        ((measurable_jhWeightENNReal n q (hH_I_N_meas N)).comp
          (AffineGrassmannian.continuous_infDist_zero n γ).measurable)
    have hmono_E : Monotone fun N : ℕ ↦ fun E : AffineGrassmannian n γ ↦
        f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q (H_I_N N)
            (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)) := by
      intro N₁ N₂ hN E
      refine mul_le_mul' le_rfl ?_
      simp only [jhWeightENNReal_apply]
      refine setLIntegral_mono' measurableSet_Ioo fun z _ ↦ ?_
      exact mul_le_mul' (min_le_min_left _ (Nat.cast_le.mpr hN)) le_rfl
    rw [← lintegral_iSup hm_E hmono_E]
    refine lintegral_congr fun E ↦ ?_
    rw [← ENNReal.mul_iSup]
    congr 1
    let r := Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)
    simp only [jhWeightENNReal_apply]
    have hm_z : ∀ N : ℕ, Measurable fun z : ℝ ↦
        H_I_N N (r * z) * ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) :=
      fun N ↦ ((hH_I_N_meas N).comp (measurable_const.mul measurable_id)).mul
        ((measurable_id.pow_const q).mul
          ((measurable_const.sub (measurable_id.pow_const 2)).pow_const _)).ennreal_ofReal
    have hmono_z : Monotone fun N : ℕ ↦ fun z : ℝ ↦
        H_I_N N (r * z) * ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := by
      intro N₁ N₂ hN z
      exact mul_le_mul' (min_le_min_left _ (Nat.cast_le.mpr hN)) le_rfl
    rw [← lintegral_iSup hm_z hmono_z]
    refine setLIntegral_congr_fun measurableSet_Ioo fun z _ ↦ ?_
    rw [← ENNReal.iSup_mul]
    congr 1
    exact (iSup_min_natCast_eq (H_I (r * z))).symm
  rw [h_lhs_sup, h_rhs_sup, ENNReal.mul_iSup]
  exact iSup_congr h_each

/-- Radial-profile independence of `jhWeightENNReal`: if `H_I₁` and `H_I₂` both represent the
same function `H` on `AffineGrassmannian n (n - q + γ)` (`q < n`, `γ < q`), then
`jhWeightENNReal n q H_I₁ r = jhWeightENNReal n q H_I₂ r` for every `0 ≤ r`. -/
theorem jhWeightENNReal_congr_of_radialProfile {n q γ : ℕ} (hqn : q < n) (hγq : γ < q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞} {H_I₁ H_I₂ : ℝ → ℝ≥0∞}
    (h1 : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I₁ (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    (h2 : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I₂ (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {r : ℝ} (hr : 0 ≤ r) :
    jhWeightENNReal n q H_I₁ r = jhWeightENNReal n q H_I₂ r := by
  have hk : n - q + γ < n := by omega
  have hpos : 0 < Module.finrank ℝ
      (Grassmannian.stdCoord n (n - q + γ) hk.le).toSubmoduleᗮ := by
    have hd := Submodule.finrank_add_finrank_orthogonal
      (Grassmannian.stdCoord n (n - q + γ) hk.le).toSubmodule
    rw [(Grassmannian.stdCoord n (n - q + γ) hk.le).finrank_eq, finrank_euclideanSpace_fin] at hd
    omega
  let u₀ := stdOrthonormalBasis ℝ
    (Grassmannian.stdCoord n (n - q + γ) hk.le).toSubmoduleᗮ ⟨0, hpos⟩
  have hu₀ : ‖u₀‖ = 1 :=
    (stdOrthonormalBasis ℝ
      (Grassmannian.stdCoord n (n - q + γ) hk.le).toSubmoduleᗮ).orthonormal.1 _
  have hs_eq : ∀ s : ℝ, 0 ≤ s → H_I₁ s = H_I₂ s := by
    intro s hs
    let E₀ := AffineGrassmannian.mkOfPoint (Grassmannian.stdCoord n (n - q + γ) hk.le) (s • u₀.1)
    have hdist : Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E₀ : Set _) = s := by
      rw [AffineGrassmannian.infDist_zero_eq_norm_orthBasepoint,
        AffineGrassmannian.orthBasepoint_mkOfPoint,
        Submodule.starProjection_eq_self_iff.mpr
          ((Grassmannian.stdCoord n (n - q + γ) hk.le).toSubmoduleᗮ.smul_mem s u₀.2),
        norm_smul, Real.norm_of_nonneg hs, show ‖u₀.1‖ = 1 from hu₀, mul_one]
    have h12 := (h1 E₀).symm.trans (h2 E₀)
    rwa [hdist] at h12
  simp only [jhWeightENNReal_apply]
  refine setLIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
  rw [hs_eq (r * z) (mul_nonneg hr hz.1.le)]

/-- Existential measurable-profile form of **Theorem 4.1 (`\label{ThmGeneral}`)**: for any
Borel measurable, $\mathrm{SO}(n)$-invariant `H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞`,
there exists a Borel measurable radial profile `H_I : ℝ → ℝ≥0∞` representing `H` via
`exists_measurable_radialProfile` and satisfying the mixed linear-affine Blaschke–Petkantschin
formula for all Borel measurable `f : AffineGrassmannian n γ → ℝ≥0∞`. -/
theorem theorem_general_lintegral_of_isRotationInvariant {n q γ : ℕ}
    (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞}
    (hH_meas : Measurable H) (hH_inv : IsRotationInvariant H) :
    ∃ H_I : ℝ → ℝ≥0∞, Measurable H_I ∧
      (∀ E : AffineGrassmannian n (n - q + γ),
        H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))) ∧
      ∀ {f : AffineGrassmannian n γ → ℝ≥0∞}, Measurable f →
        (∫⁻ L : Grassmannian n q,
          ∫⁻ E : AffineGrassmannian n (n - q + γ),
            f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
            ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
          ∂Grassmannian.probMeasure n q hqn.le) =
        ENNReal.ofReal (bpConst n q γ) *
          ∫⁻ E : AffineGrassmannian n γ,
            f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
                (-((n - q : ℕ) : ℝ))) *
              jhWeightENNReal n q H_I
                (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
            ∂AffineGrassmannian.measure n γ (by omega) := by
  obtain ⟨H_I, hH_I_meas, hH_I_eq⟩ :=
    exists_measurable_radialProfile hn (by omega : n - q + γ < n) hH_meas hH_inv
  exact ⟨H_I, hH_I_meas, hH_I_eq,
    fun hf ↦ theorem_general_lintegral hn hq1 hqn hγq hH_I_meas hH_I_eq hf⟩

end MainTheoremLintegral

end Papers.arxiv_2404_14253
end
end
