module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Burger, N. Loy, A. Rossi, "Asymptotic
   and stability analysis of kinetic models for opinion formation on networks: an Allen-Cahn
   approach", arXiv:2407.03375 (v1), https://arxiv.org/abs/2407.03375. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2407_03375.AllenCahn
public import Papers.arxiv_2407_03375.PositiveSpectral

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.IntermediateValue

/-!
# Resolvent Eigenvalue Existence, Theorem 1 (Sec. 2.3), Counterexample, and Remark 1

Formalization of the resolvent spectral argument, repaired Theorem 1 (`\label{thm_pos}`,
Section 2.3) under $\Gamma(c) \ge \gamma_0 > 0$, a standard-Lean-axioms counterexample showing
Theorem 1 fails under Assumptions 1--2 alone, a non-vacuity witness for the repaired theorem, and
Remark 1 (separable kernels) of Burger, Loy, and Rossi (`arXiv:2407.03375v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2407_03375.exists_pos_eigenvalue_resolvent_eq_one`: positive resolvent
  eigenvalue/eigenfunction existence under $0 < d_{\min} \le D_0(c) < R_0(c)$.
* `Papers.arxiv_2407_03375.allenCahn_half_has_pos_eigenvalue_of_rate_lower_bound`:
  repaired **Theorem 1** (`\label{thm_pos}`, Sec. 2.3) under Assumptions 1--2 and
  $\Gamma \ge \gamma_0 > 0$.
* `Papers.arxiv_2407_03375.counterexample_theorem1_no_pos_eigenvalue`: disproof of unpatched
  Theorem 1 under Assumptions 1--2 alone via `counterexampleG` and `counterexampleOmega`.
* `Papers.arxiv_2407_03375.witness_theorem1_repaired`: non-vacuity witness for repaired Thm. 1.
* `Papers.arxiv_2407_03375.remark1_separable_kernel_formula`,
  `Papers.arxiv_2407_03375.remark1_separable_kernel_no_neg_eigenvalue`: Remark 1 separable
  kernel formula and absence of negative eigenvalues.
-/

public section
namespace Papers.arxiv_2407_03375
open Filter MeasureTheory Set Topology
open scoped ENNReal
/-! ### 1. Resolvent Positive Eigenvalue Existence on $[0, \lambda_{\mathrm{hi}}]$ -/
/-- For a bounded strictly positive kernel $K_0(c, c_\ast)$ and bounded strictly positive rate
$D_0(c)$ satisfying $0 < d_{\min} \le D_0(c) < \int_{\mathbb{R}_+} K_0(c, c_\ast) g(c_\ast)\,
\mathrm{d}c_\ast$ on $\mathbb{R}_+$, there exist $\lambda > 0$ and a measurable, $\mu$-a.e.
strictly positive eigenfunction $k$ ($\int_{\mathbb{R}_+} k(c) g(c)\,\mathrm{d}c = 1$) such that
$\int_{\mathbb{R}_+} K_0(c, c_\ast) k(c_\ast) g(c_\ast)\,\mathrm{d}c_\ast = (\lambda + D_0(c))
k(c)$ for $\mu$-a.e. $c \in \mathbb{R}_+$. -/
theorem exists_pos_eigenvalue_resolvent_eq_one
    {g : ℝ → ℝ} {K₀ : ℝ → ℝ → ℝ} {D₀ : ℝ → ℝ} {B₀ M_D d_min : ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g)
    (hK₀_meas : Measurable (Function.uncurry K₀))
    (hK₀_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < K₀ c c₁)
    (hK₀_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, K₀ c c₁ ≤ B₀)
    (hD₀_meas : Measurable D₀) (hD₀_pos : ∀ c ∈ connDomain, 0 < D₀ c)
    (hD₀_bdd : ∀ c ∈ connDomain, D₀ c ≤ M_D) (hd_min_pos : 0 < d_min)
    (hD₀_ge : ∀ c ∈ connDomain, d_min ≤ D₀ c)
    (hR₀_gt : ∀ c ∈ connDomain, D₀ c < ∫ c₁ in connDomain, K₀ c c₁ * g c₁) :
    ∃ (lam : ℝ) (k : ℝ → ℝ),
      0 < lam ∧ Measurable k ∧ (∀ᵐ c ∂connMeasure g, 0 < k c) ∧
      (∫ c in connDomain, k c * g c = 1) ∧ (∀ᵐ c ∂connMeasure g,
        (∫ c₁ in connDomain, K₀ c c₁ * k c₁ * g c₁) = (lam + D₀ c) * k c) := by
  classical
  have _ := hD₀_bdd; have : IsProbabilityMeasure (connMeasure g) :=
    isProbabilityMeasure_connMeasure hg
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (hK₀_pos 1 zero_lt_one 1 zero_lt_one)
    (hK₀_bdd 1 zero_lt_one 1 zero_lt_one)
  let Klam : ℝ → ℝ → ℝ → ℝ := fun lam c c₁ ↦ K₀ c c₁ / (lam + D₀ c)
  have hKlam_meas : ∀ lam : ℝ, Measurable (Function.uncurry (Klam lam)) := fun lam ↦
    hK₀_meas.div (measurable_const.add (hD₀_meas.comp measurable_fst))
  have hKlam_pos : ∀ {lam : ℝ}, 0 ≤ lam → ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain,
      0 < Klam lam c c₁ := fun _ c hc c₁ hc₁ ↦ div_pos (hK₀_pos c hc c₁ hc₁)
      (by linarith [hD₀_pos c hc])
  have hKlam_bdd : ∀ {lam : ℝ}, 0 ≤ lam → ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain,
      Klam lam c c₁ ≤ B₀ / d_min := fun _ c hc c₁ hc₁ ↦ div_le_div₀ hB₀_pos.le
      (hK₀_bdd c hc c₁ hc₁) hd_min_pos (by linarith [hD₀_ge c hc])
  have hKlam_div : ∀ (lam c : ℝ) (f : ℝ → ℝ), (∫ c₁ in connDomain, Klam lam c c₁ * f c₁ * g c₁) =
      (∫ c₁ in connDomain, K₀ c c₁ * f c₁ * g c₁) / (lam + D₀ c) := fun lam c f ↦ by
    rw [show (fun c₁ ↦ Klam lam c c₁ * f c₁ * g c₁) = fun c₁ ↦ (K₀ c c₁ * f c₁ * g c₁) *
      (lam + D₀ c)⁻¹ from by ext c₁; dsimp only [Klam]; ring, integral_mul_const, div_eq_mul_inv]
  have hex : ∀ p : {lam : ℝ // 0 ≤ lam}, ∃ (δ : ℝ) (k : ℝ → ℝ), 0 < δ ∧ Measurable k ∧
      (∀ᵐ c ∂connMeasure g, 0 < k c) ∧ (∫ c in connDomain, k c * g c = 1) ∧
      (∀ᵐ c ∂connMeasure g, (∫ c₁ in connDomain, Klam p.1 c c₁ * k c₁ * g c₁) = δ * k c) :=
    fun p ↦ exists_pos_eigenfunction_integralOp hg hg_meas (hKlam_meas p.1) (hKlam_pos p.2)
      (hKlam_bdd p.2)
  let δ_fn : ℝ → ℝ := fun lam ↦ if h : 0 ≤ lam then Classical.choose (hex ⟨lam, h⟩) else 0
  let k_fn : ∀ (lam : ℝ) (_ : 0 ≤ lam), ℝ → ℝ := fun lam h ↦
    Classical.choose (Classical.choose_spec (hex ⟨lam, h⟩))
  have hspec : ∀ {lam : ℝ} (h : 0 ≤ lam),
      0 < δ_fn lam ∧ Measurable (k_fn lam h) ∧ (∀ᵐ c ∂connMeasure g, 0 < k_fn lam h c) ∧
      (∫ c in connDomain, k_fn lam h c * g c = 1) ∧ (∀ᵐ c ∂connMeasure g,
        (∫ c₁ in connDomain, Klam lam c c₁ * k_fn lam h c₁ * g c₁) = δ_fn lam * k_fn lam h c) :=
    fun {lam} h ↦ by
      dsimp only [δ_fn, k_fn]; simp only [h, ↓reduceDIte]
      exact Classical.choose_spec (Classical.choose_spec (hex ⟨lam, h⟩))
  have hδ_pos : ∀ {lam : ℝ} (h : 0 ≤ lam), 0 < δ_fn lam := fun h ↦ (hspec h).1
  have hk_meas : ∀ {lam : ℝ} (h : 0 ≤ lam), Measurable (k_fn lam h) := fun h ↦ (hspec h).2.1
  have hk_pos : ∀ {lam : ℝ} (h : 0 ≤ lam), ∀ᵐ c ∂connMeasure g, 0 < k_fn lam h c := fun h ↦
    (hspec h).2.2.1
  have hk_int1 : ∀ {lam : ℝ} (h : 0 ≤ lam), ∫ c in connDomain, k_fn lam h c * g c = 1 := fun h ↦
    (hspec h).2.2.2.1
  have hk_eig : ∀ {lam : ℝ} (h : 0 ≤ lam), ∀ᵐ c ∂connMeasure g, (∫ c₁ in connDomain,
      Klam lam c c₁ * k_fn lam h c₁ * g c₁) = δ_fn lam * k_fn lam h c := fun h ↦ (hspec h).2.2.2.2
  have h_mono_ratio : ∀ {lam₁ lam₂ : ℝ} (h₁ : 0 ≤ lam₁) (h₂ : 0 ≤ lam₂), lam₁ ≤ lam₂ →
      δ_fn lam₂ ≤ δ_fn lam₁ ∧ δ_fn lam₁ ≤ (1 + (lam₂ - lam₁) / d_min) * δ_fn lam₂ := by
    intro lam₁ lam₂ h₁ h₂ hle
    refine ⟨(eigenvalue_le_mul_of_kernel_le_mul hg hg_meas (hKlam_meas lam₂) (hKlam_pos h₂)
        (hKlam_bdd h₂) (hKlam_meas lam₁) (hKlam_pos h₁) (hKlam_bdd h₁) (hk_meas h₂)
        (hk_meas h₁) (hk_pos h₂) (hk_pos h₁) (hk_int1 h₂) (hk_int1 h₁) (hk_eig h₂)
        (hk_eig h₁) zero_le_one fun c hc c₁ hc₁ ↦ (div_le_div_of_nonneg_left
          (hK₀_pos c hc c₁ hc₁).le (by linarith [hD₀_pos c hc]) (by linarith)).trans_eq
          (one_mul _).symm).trans_eq (one_mul _),
      eigenvalue_le_mul_of_kernel_le_mul hg hg_meas (hKlam_meas lam₁) (hKlam_pos h₁)
        (hKlam_bdd h₁) (hKlam_meas lam₂) (hKlam_pos h₂) (hKlam_bdd h₂) (hk_meas h₁)
        (hk_meas h₂) (hk_pos h₁) (hk_pos h₂) (hk_int1 h₁) (hk_int1 h₂) (hk_eig h₁)
        (hk_eig h₂) (by positivity) fun c hc c₁ hc₁ ↦ ?_⟩
    dsimp only [Klam]
    have hd₁ : 0 < lam₁ + D₀ c := by linarith [hD₀_ge c hc]
    have hd₂ : 0 < lam₂ + D₀ c := by linarith [hD₀_ge c hc]
    have h_ge : 1 ≤ (lam₁ + D₀ c) / d_min :=
      (one_le_div hd_min_pos).mpr (by linarith [hD₀_ge c hc])
    have h_eq : (lam₂ - lam₁) / d_min * (lam₁ + D₀ c) =
        (lam₂ - lam₁) * ((lam₁ + D₀ c) / d_min) := by ring
    have h_mul : lam₂ + D₀ c ≤ (1 + (lam₂ - lam₁) / d_min) * (lam₁ + D₀ c) := by
      nlinarith [mul_le_mul_of_nonneg_left h_ge (sub_nonneg.mpr hle)]
    rw [div_le_iff₀ hd₁]
    exact (le_mul_of_one_le_right (hK₀_pos c hc c₁ hc₁).le ((one_le_div hd₂).mpr h_mul)).trans_eq
      (by field_simp [ne_of_gt hd₂])
  have hδ_cont : ContinuousOn δ_fn (Ici 0) := by
    rw [Metric.continuousOn_iff]; intro lam₀ (hlam₀ : 0 ≤ lam₀) ε hε
    have hδ₀_pos : 0 < δ_fn 0 := hδ_pos le_rfl
    refine ⟨ε * d_min / (δ_fn 0 + 1), div_pos (mul_pos hε hd_min_pos) (by linarith),
      fun lam (hlam : 0 ≤ lam) hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h_lip : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ≤ b →
        |δ_fn b - δ_fn a| ≤ (|b - a| / d_min) * δ_fn 0 := fun ha hb hab ↦ by
      rw [abs_of_nonpos (sub_nonpos.mpr (h_mono_ratio ha hb hab).1), neg_sub,
        abs_of_nonneg (sub_nonneg.mpr hab)]
      have := (h_mono_ratio ha hb hab).2
      have := mul_le_mul_of_nonneg_left (h_mono_ratio le_rfl hb hb).1 (div_nonneg
        (sub_nonneg.mpr hab) hd_min_pos.le); linarith
    have h_bound : |δ_fn lam - δ_fn lam₀| ≤ (|lam - lam₀| / d_min) * δ_fn 0 := by
      rcases le_total lam₀ lam with hle | hge
      · exact h_lip hlam₀ hlam hle
      · rw [abs_sub_comm (δ_fn lam), abs_sub_comm lam]; exact h_lip hlam hlam₀ hge
    have h1 : (|lam - lam₀| / d_min) * δ_fn 0 < ((ε * d_min / (δ_fn 0 + 1)) / d_min) * δ_fn 0 :=
      by gcongr
    have h2 : ((ε * d_min / (δ_fn 0 + 1)) / d_min) * δ_fn 0 = ε * (δ_fn 0 / (δ_fn 0 + 1)) := by
      field_simp [ne_of_gt hd_min_pos]
    have h3 : ε * (δ_fn 0 / (δ_fn 0 + 1)) < ε := by
      simpa using mul_lt_mul_of_pos_left ((div_lt_one (by linarith)).mpr (by linarith)) hε
    linarith
  let lam_hi : ℝ := B₀ + 1
  have hlam_hi_pos : 0 < lam_hi := by linarith
  have hδ_hi_le : δ_fn lam_hi ≤ 1 := by
    refine (eigenvalue_eq_of_adjoint_and_bounds hg hg_meas (hKlam_meas lam_hi)
      (hKlam_pos hlam_hi_pos.le) (hKlam_bdd hlam_hi_pos.le) (hk_meas hlam_hi_pos.le)
      (hk_pos hlam_hi_pos.le) (hk_int1 hlam_hi_pos.le) (hk_eig hlam_hi_pos.le) (r_min := 0)
      (r_max := 1) (fun c hc ↦ setIntegral_nonneg measurableSet_connDomain fun c₁ hc₁ ↦
        mul_nonneg (hKlam_pos hlam_hi_pos.le c hc c₁ hc₁).le (hg.nonneg c₁ hc₁)) fun c hc ↦ ?_).2
    have h_div := hKlam_div lam_hi c (fun _ ↦ 1)
    simp only [mul_one] at h_div; rw [h_div, div_le_one (by linarith [hD₀_pos c hc])]
    have h_int_le : (∫ c₁ in connDomain, K₀ c c₁ * g c₁) ≤ B₀ := by
      rw [← integral_connMeasure hg hg_meas]
      refine (integral_mono_ae ((integrable_const B₀).mono'
        (hK₀_meas.comp (measurable_const.prodMk
        measurable_id)).aestronglyMeasurable ?_) (integrable_const B₀) ((ae_connDomain_connMeasure
        hg hg_meas).mono fun c₁ hc₁ ↦ hK₀_bdd c hc c₁ hc₁)).trans_eq (by simp [integral_const,
        probReal_univ])
      filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c₁ hc₁
      dsimp only [Function.comp_def, Function.uncurry_def, id_eq]
      rw [Real.norm_of_nonneg (hK₀_pos c hc c₁ hc₁).le]; exact hK₀_bdd c hc c₁ hc₁
    linarith [hD₀_pos c hc]
  have hδ_zero_gt : 1 < δ_fn 0 := by
    obtain ⟨δ_adj, ψ, hδ_adj_pos, hψ_meas, hψ_pos, hψ_int1, hψ_eig⟩ :=
      exists_pos_eigenfunction_integralOp (K := flip (Klam 0)) hg hg_meas
        ((hKlam_meas 0).comp measurable_swap) (fun c hc c₁ hc₁ ↦ hKlam_pos le_rfl c₁ hc₁ c hc)
        (fun c hc c₁ hc₁ ↦ hKlam_bdd le_rfl c₁ hc₁ c hc)
    have hk_int := integrable_of_integral_eq_one
      (by rw [integral_connMeasure hg hg_meas]; exact hk_int1 le_rfl)
    have hψ_int := integrable_of_integral_eq_one
      (by rw [integral_connMeasure hg hg_meas]; exact hψ_int1)
    have hψ_nn : 0 ≤ᵐ[connMeasure g] ψ := hψ_pos.mono fun _ h ↦ le_of_lt h
    have hψ_bdd : ∀ᵐ c ∂connMeasure g, |ψ c| ≤ (B₀ / d_min) / δ_adj := by
      filter_upwards [hψ_eig, hψ_pos, ae_connDomain_connMeasure hg hg_meas] with c hce hpc hc
      have h_ib : ∀ᵐ c₁ ∂connMeasure g, ‖flip (Klam 0) c c₁ * ψ c₁‖ ≤ (B₀ / d_min) * ψ c₁ :=
        (ae_connDomain_connMeasure hg hg_meas).mp (hψ_nn.mono fun c₁ hψc₁ hc₁ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hψc₁]
          refine mul_le_mul_of_nonneg_right ?_ hψc₁
          dsimp only [flip]; rw [abs_of_pos (hKlam_pos le_rfl c₁ hc₁ c hc)]
          exact hKlam_bdd le_rfl c₁ hc₁ c hc)
      have h_int_f := (hψ_int.const_mul (B₀ / d_min)).mono' (((hKlam_meas 0).comp
        (measurable_id.prodMk measurable_const)).mul hψ_meas).aestronglyMeasurable h_ib
      have h2 : |∫ c₁, flip (Klam 0) c c₁ * ψ c₁ ∂connMeasure g| ≤ B₀ / d_min := by
        rw [← Real.norm_eq_abs]; exact (norm_integral_le_integral_norm _).trans
          ((integral_mono_ae h_int_f.norm (hψ_int.const_mul (B₀ / d_min)) h_ib).trans_eq
            (by rw [integral_const_mul, integral_connMeasure hg hg_meas, hψ_int1, mul_one]))
      rw [integral_connMeasure hg hg_meas, hce, abs_mul, abs_of_pos hδ_adj_pos] at h2
      exact (le_div_iff₀' hδ_adj_pos).mpr ((abs_of_pos hpc).symm ▸ h2)
    have h_pair_pos : 0 < ∫ c, ψ c * k_fn 0 le_rfl c ∂connMeasure g := integral_pos_of_ae_pos
      (by simp) (hψ_pos.mp ((hk_pos le_rfl).mono fun _ h2 h1 ↦ mul_pos h1 h2))
      ((hk_int.const_mul ((B₀ / d_min) / δ_adj)).mono' (hψ_meas.mul (hk_meas le_rfl)
        ).aestronglyMeasurable (hψ_bdd.mp ((hk_pos le_rfl).mono fun c hkc hc ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos hkc]
          exact mul_le_mul_of_nonneg_right hc hkc.le)))
    have h_prod_klam_int : ∀ {f : ℝ → ℝ}, Measurable f → (∀ᵐ c ∂connMeasure g, 0 < f c) →
        Integrable f (connMeasure g) →
        Integrable (fun p : ℝ × ℝ ↦ ψ p.1 * Klam 0 p.1 p.2 * f p.2)
          ((connMeasure g).prod (connMeasure g)) := fun {f} hf_meas _ hf_int ↦ by
      refine ((hψ_int.norm.mul_prod hf_int.norm).const_mul (B₀ / d_min)).mono'
        ((((hψ_meas.comp measurable_fst).mul (hKlam_meas 0)).mul
          (hf_meas.comp measurable_snd)).aestronglyMeasurable) ?_
      have hae := ae_connDomain_connMeasure hg hg_meas
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
        Measure.quasiMeasurePreserving_snd.ae hae] with p hp1 hp2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hKlam_pos le_rfl p.1 hp1 p.2 hp2)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hKlam_bdd le_rfl p.1 hp1 p.2 hp2) (abs_nonneg _)) (abs_nonneg _)).trans_eq
        (by rw [Real.norm_eq_abs, Real.norm_eq_abs]; ring)
    have hδ_eq : δ_fn 0 = δ_adj := by
      refine mul_right_cancel₀ (ne_of_gt h_pair_pos) ?_
      calc δ_fn 0 * ∫ c, ψ c * k_fn 0 le_rfl c ∂connMeasure g
          = ∫ c, ψ c * (δ_fn 0 * k_fn 0 le_rfl c) ∂connMeasure g := by
              rw [← integral_const_mul]; congr 1 with c; ring
        _ = ∫ c, ∫ c₁, ψ c * Klam 0 c c₁ * k_fn 0 le_rfl c₁ ∂connMeasure g ∂connMeasure g := by
              refine integral_congr_ae ((hk_eig le_rfl).mono fun c hc ↦ ?_); dsimp only
              rw [← hc, ← integral_connMeasure hg hg_meas, ← integral_const_mul]
              congr 1 with c₁; ring
        _ = ∫ c₁, ∫ c, ψ c * Klam 0 c c₁ * k_fn 0 le_rfl c₁ ∂connMeasure g ∂connMeasure g :=
              integral_integral_swap (h_prod_klam_int (hk_meas le_rfl) (hk_pos le_rfl) hk_int)
        _ = δ_adj * ∫ c, ψ c * k_fn 0 le_rfl c ∂connMeasure g := by
              rw [← integral_const_mul]; refine integral_congr_ae (hψ_eig.mono fun c₁ hc₁ ↦ ?_)
              have h_sw : (∫ c, ψ c * Klam 0 c c₁ * k_fn 0 le_rfl c₁ ∂connMeasure g) =
                  (∫ c, flip (Klam 0) c₁ c * ψ c ∂connMeasure g) * k_fn 0 le_rfl c₁ := by
                rw [← integral_mul_const]; congr 1 with c; dsimp only [flip]; ring
              dsimp only; rw [h_sw, integral_connMeasure hg hg_meas, hc₁]; ring
    have h_prod_one : Integrable (fun p : ℝ × ℝ ↦ ψ p.1 * Klam 0 p.1 p.2)
        ((connMeasure g).prod (connMeasure g)) := by
      simpa using h_prod_klam_int measurable_const (Filter.Eventually.of_forall fun _ ↦ one_pos)
        (integrable_const (1 : ℝ))
    have hδ_adj_eq : δ_adj = ∫ c, ψ c * (∫ c₁, Klam 0 c c₁ ∂connMeasure g) ∂connMeasure g := by
      have h1 : δ_adj = ∫ c₁, ∫ c, ψ c * Klam 0 c c₁ ∂connMeasure g ∂connMeasure g := by
        rw [← mul_one δ_adj, ← hψ_int1, ← integral_connMeasure hg hg_meas, ← integral_const_mul]
        refine integral_congr_ae (hψ_eig.mono fun c₁ hc₁ ↦ ?_)
        dsimp only; rw [← hc₁, ← integral_connMeasure hg hg_meas]
        congr 1 with c; dsimp only [flip]; ring
      rw [h1, ← integral_integral_swap h_prod_one]; congr 1 with c; rw [integral_const_mul]
    have h_row_gt : ∀ c ∈ connDomain, 1 < ∫ c₁, Klam 0 c c₁ ∂connMeasure g := fun c hc ↦ by
      have h_div := hKlam_div 0 c (fun _ ↦ 1); simp only [mul_one, zero_add] at h_div
      rw [integral_connMeasure hg hg_meas, h_div, one_lt_div (hD₀_pos c hc)]; exact hR₀_gt c hc
    have h_fst_int : Integrable (fun c ↦ ψ c * ∫ c₁, Klam 0 c c₁ ∂connMeasure g)
        (connMeasure g) := h_prod_one.integral_prod_left.congr
      (Filter.Eventually.of_forall fun c ↦ by dsimp only; exact integral_const_mul _ _)
    have h_diff_pos : 0 < ∫ c, (ψ c * (∫ c₁, Klam 0 c c₁ ∂connMeasure g) - ψ c)
        ∂connMeasure g :=
      integral_pos_of_ae_pos (by simp)
        ((ae_connDomain_connMeasure hg hg_meas).mp (hψ_pos.mono fun c hψc hc ↦ by
          nlinarith [h_row_gt c hc])) (h_fst_int.sub hψ_int)
    rw [integral_sub h_fst_int hψ_int, ← hδ_adj_eq, integral_connMeasure hg hg_meas, hψ_int1]
      at h_diff_pos; rw [hδ_eq]; linarith
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc' hlam_hi_pos.le
    (hδ_cont.mono Icc_subset_Ici_self) ⟨hδ_hi_le, hδ_zero_gt.le⟩
  have hlam_pos : 0 < lam := lt_of_le_of_ne hlam_mem.1 fun heq ↦ by
    rw [← heq] at hlam_eq; rw [hlam_eq] at hδ_zero_gt; exact lt_irrefl 1 hδ_zero_gt
  refine ⟨lam, k_fn lam hlam_pos.le, hlam_pos, hk_meas hlam_pos.le, hk_pos hlam_pos.le,
    hk_int1 hlam_pos.le, (hk_eig hlam_pos.le).mp ((ae_connDomain_connMeasure hg hg_meas).mono
      fun c hc hce ↦ ?_)⟩
  rw [hlam_eq, one_mul, hKlam_div] at hce
  exact ((div_eq_iff (ne_of_gt (by linarith [hD₀_pos c hc]))).mp hce).trans (mul_comm _ _)
/-! ### 2. Repaired Theorem 1 (`\label{thm_pos}`, Sec. 2.3): Instability of $1/2$ -/

private lemma integrable_ternary_of_ae_bound {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {M c : ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g)
    (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2))
    (hω_c : ∀ᵐ q : ℝ × ℝ ∂(connMeasure g).prod (connMeasure g), ‖ω c q.1 q.2‖ ≤ M) :
    Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure) := by
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have : SFinite connLebMeasure := by rw [connLebMeasure_def]; infer_instance
  have hg_int_leb : Integrable g connLebMeasure := by rw [connLebMeasure_def]; exact hg.integrable
  have h_meas_q : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2)
      (connLebMeasure.prod connLebMeasure) := (((hω_meas.comp (measurable_const.prodMk
      measurable_id)).mul (hg_meas.comp measurable_fst)).mul (hg_meas.comp
      measurable_snd)).aestronglyMeasurable
  have h_ae_c1 : ∀ᵐ c₁ ∂connLebMeasure, ENNReal.ofReal (g c₁) ≠ 0 → ∀ᵐ c₂ ∂connLebMeasure,
      ENNReal.ofReal (g c₂) ≠ 0 → ‖ω c c₁ c₂‖ ≤ M := by
    have h_iter := Measure.ae_ae_of_ae_prod hω_c
    rw [connMeasure_def, ae_withDensity_iff hg_meas.ennreal_ofReal] at h_iter
    exact h_iter.mono fun c₁ hc₁ hne1 ↦ by
      have h_in := hc₁ hne1; rwa [ae_withDensity_iff hg_meas.ennreal_ofReal] at h_in
  have h_slice : ∀ᵐ c₁ ∂connLebMeasure,
      Integrable (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂) connLebMeasure ∧
        (∫ c₂, ‖ω c c₁ c₂ * g c₁ * g c₂‖ ∂connLebMeasure) ≤ M * g c₁ := by
    filter_upwards [h_ae_c1, ae_restrict_mem measurableSet_connDomain] with c₁ hc₁ hc₁_dom
    by_cases hg1 : g c₁ = 0
    · simp [hg1]
    · have hg1_pos : 0 < g c₁ := lt_of_le_of_ne (hg.nonneg c₁ hc₁_dom) (Ne.symm hg1)
      have h_ib : ∀ᵐ c₂ ∂connLebMeasure, ‖ω c c₁ c₂ * g c₁ * g c₂‖ ≤ M * g c₁ * g c₂ := by
        filter_upwards [hc₁ (ENNReal.ofReal_pos.mpr hg1_pos).ne',
          ae_restrict_mem measurableSet_connDomain] with c₂ hc₂ hc₂_dom
        by_cases hg2 : g c₂ = 0
        · simp [hg2]
        · have hg2_pos : 0 < g c₂ := lt_of_le_of_ne (hg.nonneg c₂ hc₂_dom) (Ne.symm hg2)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hg1_pos, abs_of_pos hg2_pos]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hc₂ (ENNReal.ofReal_pos.mpr hg2_pos).ne') hg1_pos.le) hg2_pos.le
      have h_si : Integrable (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂) connLebMeasure :=
        (hg_int_leb.const_mul (M * g c₁)).mono' ((((hω_meas.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))).mul measurable_const).mul hg_meas
          ).aestronglyMeasurable) (h_ib.mono fun c₂ h ↦ by simpa [mul_assoc] using h)
      refine ⟨h_si, (integral_mono_ae h_si.norm (hg_int_leb.const_mul (M * g c₁))
        (h_ib.mono fun c₂ h ↦ by simpa [mul_assoc] using h)).trans_eq
        (by rw [integral_const_mul, connLebMeasure_def, hg.integral_eq_one, mul_one])⟩
  refine (integrable_prod_iff h_meas_q).mpr ⟨h_slice.mono fun _ h ↦ h.1, (hg_int_leb.const_mul
    M).mono' h_meas_q.norm.integral_prod_right' (h_slice.mono fun c₁ hc₁ ↦ ?_)⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]; exact hc₁.2
/-- **Repaired Theorem 1 (`\label{thm_pos}`, Section 2.3)**: Let $\omega$ satisfy Assumptions 1
and 2 (`Assumption2 ω g`) and suppose the ternary interaction rate is $\mu$-a.e. uniformly
bounded away from zero ($\Gamma(c) \ge \gamma_0 > 0$). Then the linearized Allen-Cahn operator
$\mathcal{D}'(\frac{1}{2}) + \frac{\Gamma}{2}\mathrm{Id}$ admits a strictly positive eigenvalue
$\lambda > 0$ with a measurable, $\mu$-a.e. strictly positive eigenfunction $k$
($\int_{\mathbb{R}_+} k(c) g(c)\,\mathrm{d}c = 1$), so the coexistence stationary state
$\tilde{p}_2 = \frac{1}{2}$ of `\label{eq:Allen_Cahn}` is linearly unstable. -/
theorem allenCahn_half_has_pos_eigenvalue_of_rate_lower_bound
    {ω : ℝ → ℝ → ℝ → ℝ} {g : ℝ → ℝ} {γ₀ : ℝ}
    (hg : IsConnectivityDensity g) (hg_meas : Measurable g)
    (hω : Assumption2 ω g) (hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2))
    (hγ₀_pos : 0 < γ₀) (hΓ_ge : ∀ᵐ c ∂connMeasure g, γ₀ ≤ ternaryRate ω g c) :
    ∃ (lam : ℝ) (k : ℝ → ℝ), 0 < lam ∧ Measurable k ∧ (∀ᵐ c ∂connMeasure g, 0 < k c) ∧
      (∫ c in connDomain, k c * g c = 1) ∧ (∀ᵐ c ∂connMeasure g,
        allenCahnDiffDeriv ω g (fun _ ↦ 1 / 2) k c + (ternaryRate ω g c / 2) * k c =
          lam * k c) := by classical
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  set M := (eLpNorm (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) ⊤
    ((connMeasure g).prod ((connMeasure g).prod (connMeasure g)))).toReal
  let B₀ : ℝ := max M 1
  have hG_meas : Measurable (Function.uncurry (averagedKernel ω g)) := by
    rw [show Function.uncurry (averagedKernel ω g) = fun p : ℝ × ℝ ↦ ∫ c₂, ω p.1 p.2 c₂
      ∂connMeasure g from by ext ⟨c, c₁⟩; exact (integral_connMeasure hg hg_meas _).symm]
    exact (hω_meas.comp
      MeasurableEquiv.prodAssoc.measurable).stronglyMeasurable.integral_prod_right'.measurable
  have hΓ_meas : Measurable (ternaryRate ω g) := by
    rw [show ternaryRate ω g = fun c ↦ ∫ c₁, Function.uncurry (averagedKernel ω g) (c, c₁)
      ∂connMeasure g from by ext c; rw [ternaryRate_eq_integral_averagedKernel,
      ← integral_connMeasure hg hg_meas]; rfl]
    exact hG_meas.stronglyMeasurable.integral_prod_right'.measurable
  have h_ae3 : ∀ᵐ q : ℝ × ℝ × ℝ ∂((connMeasure g).prod ((connMeasure g).prod (connMeasure g))),
      ‖ω q.1 q.2.1 q.2.2‖ ≤ M := by
    have h1 := ae_le_eLpNormEssSup (f := fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2)
      (μ := (connMeasure g).prod ((connMeasure g).prod (connMeasure g)))
    rw [← eLpNorm_exponent_top hω_meas.aestronglyMeasurable] at h1
    filter_upwards [h1] with q hq; rw [Real.eNorm_eq_ofReal_abs] at hq
    exact (ENNReal.ofReal_le_iff_le_toReal (ne_of_lt hω.mem_Linf)).mp hq
  have hG_ae_bounds : ∀ᵐ c ∂connMeasure g, ∀ᵐ c₁ ∂connMeasure g,
      0 < averagedKernel ω g c c₁ ∧ averagedKernel ω g c c₁ ≤ B₀ := by
    have hae := ae_connDomain_connMeasure hg hg_meas
    filter_upwards [hae, Measure.ae_ae_of_ae_prod h_ae3] with c hc h_c
    filter_upwards [hae, Measure.ae_ae_of_ae_prod h_c] with c₁ hc₁ h_cc₁
    have h_int_c₂ : Integrable (fun c₂ ↦ ω c c₁ c₂) (connMeasure g) := (integrable_const M).mono'
      (hω_meas.comp (measurable_const.prodMk (measurable_const.prodMk
        measurable_id))).aestronglyMeasurable h_cc₁
    rw [averagedKernel_def, ← integral_connMeasure hg hg_meas]
    exact ⟨integral_pos_of_ae_pos (by simp) ((ae_connDomain_connMeasure hg hg_meas).mono
        fun c₂ hc₂ ↦ hω.pos c hc c₁ hc₁ c₂ hc₂) h_int_c₂,
      ((le_abs_self _).trans ((norm_integral_le_of_norm_le_const h_cc₁).trans_eq
        (by simp [probReal_univ]))).trans (le_max_left _ _)⟩
  let goodG : Set (ℝ × ℝ) := {p | 0 < Function.uncurry (averagedKernel ω g) p ∧
    Function.uncurry (averagedKernel ω g) p ≤ B₀}
  have hgoodG_meas : MeasurableSet goodG := (measurableSet_lt measurable_const hG_meas).inter
    (measurableSet_le hG_meas measurable_const)
  let indG : ℝ → ℝ → ℝ := fun c c₁ ↦ if (c, c₁) ∈ goodG then 0 else 1
  have hindG_meas : Measurable (Function.uncurry indG) :=
    Measurable.ite hgoodG_meas measurable_const measurable_const
  let I_exc : ℝ → ℝ := fun c ↦ ∫ c₁, indG c c₁ ∂connMeasure g
  have hI_exc_zero_iff : ∀ c, I_exc c = 0 ↔ ∀ᵐ c₁ ∂connMeasure g, (c, c₁) ∈ goodG := fun c ↦ by
    have h_int : Integrable (indG c) (connMeasure g) := (integrable_const (1 : ℝ)).mono'
      (hindG_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun c₁ ↦ by dsimp only [indG]; split_ifs <;> simp)
    rw [show I_exc c = ∫ c₁, indG c c₁ ∂connMeasure g from rfl, integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun c₁ ↦ by dsimp only [indG]; split_ifs <;> norm_num) h_int]
    refine ⟨fun h ↦ h.mono fun c₁ hc₁ ↦ ?_, fun h ↦ h.mono fun c₁ hc₁ ↦ ?_⟩
    · by_contra hnot; simp only [indG, hnot, ↓reduceIte] at hc₁; norm_num at hc₁
    · simp only [indG, hc₁, ↓reduceIte, Pi.zero_apply]
  let S₁ : Set ℝ := connDomain ∩ ({c | I_exc c = 0} ∩ {c | γ₀ ≤ ternaryRate ω g c})
  have hS₁_meas : MeasurableSet S₁ := measurableSet_connDomain.inter ((measurableSet_eq_fun
    hindG_meas.stronglyMeasurable.integral_prod_right'.measurable measurable_const).inter
    (measurableSet_le measurable_const hΓ_meas))
  have hS₁_ae : ∀ᵐ c ∂connMeasure g, c ∈ S₁ := by
    filter_upwards [ae_connDomain_connMeasure hg hg_meas, hG_ae_bounds, hΓ_ge]
      with c hc hGc hΓc; exact ⟨hc, (hI_exc_zero_iff c).mpr hGc, hΓc⟩
  have hS₁_good : ∀ c ∈ S₁, ∀ᵐ c₁ ∂connMeasure g, (c, c₁) ∈ goodG := fun c hc ↦
    (hI_exc_zero_iff c).mp hc.2.1
  have hΓ_S₁_pos : ∀ c ∈ S₁, 0 < ternaryRate ω g c := fun _ hc ↦ lt_of_lt_of_le hγ₀_pos hc.2.2
  have hΓ_S₁_le : ∀ c ∈ S₁, ternaryRate ω g c ≤ B₀ := fun c hc ↦ by
    rw [ternaryRate_eq_integral_averagedKernel, ← integral_connMeasure hg hg_meas]
    refine (integral_mono_ae ((integrable_const B₀).mono' (hG_meas.comp (measurable_const.prodMk
      measurable_id)).aestronglyMeasurable ?_) (integrable_const B₀) ((hS₁_good c hc).mono
      fun _ h ↦ h.2)).trans_eq (by simp [integral_const, probReal_univ])
    filter_upwards [ae_connDomain_connMeasure hg hg_meas, hS₁_good c hc] with c₁ hc₁ hgood
    dsimp only [Function.comp_def, Function.uncurry_def, id_eq]
    rw [Real.norm_of_nonneg (averagedKernel_nonneg hg hω.toAssumption1 hc.1 hc₁)]; exact hgood.2
  let G_mod : ℝ → ℝ → ℝ := fun c c₁ ↦
    if c ∈ S₁ ∧ c₁ ∈ S₁ ∧ (c, c₁) ∈ goodG then averagedKernel ω g c c₁ else 1
  have hG_mod_meas : Measurable (Function.uncurry G_mod) := Measurable.ite
    ((measurable_fst hS₁_meas).inter ((measurable_snd hS₁_meas).inter hgoodG_meas))
    hG_meas measurable_const
  have hG_mod_pos : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, 0 < G_mod c c₁ := fun c _ c₁ _ ↦ by
    dsimp only [G_mod]; split_ifs with h <;> [exact h.2.2.1; exact zero_lt_one]
  have hG_mod_bdd : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, G_mod c c₁ ≤ B₀ := fun c _ c₁ _ ↦ by
    dsimp only [G_mod]; split_ifs with h <;> [exact h.2.2.2; exact le_max_right M 1]
  let d_min : ℝ := min (γ₀ / 2) (1 / 4)
  have hd_min_pos : 0 < d_min := lt_min (half_pos hγ₀_pos) (by norm_num)
  let D_mod : ℝ → ℝ := fun c ↦ if c ∈ S₁ then ternaryRate ω g c / 2 else d_min
  have hD_mod_pos : ∀ c ∈ connDomain, 0 < D_mod c := fun c _ ↦ by
    dsimp only [D_mod]; split_ifs with h <;> [exact half_pos (hΓ_S₁_pos c h); exact hd_min_pos]
  have hD_mod_bdd : ∀ c ∈ connDomain, D_mod c ≤ B₀ := fun c _ ↦ by
    dsimp only [D_mod]; split_ifs with h
    · linarith [hΓ_S₁_le c h, hΓ_S₁_pos c h]
    · exact (min_le_right _ _).trans ((by norm_num : (1 / 4 : ℝ) ≤ 1).trans (le_max_right M 1))
  have hD_mod_ge : ∀ c ∈ connDomain, d_min ≤ D_mod c := fun c _ ↦ by
    dsimp only [D_mod]; split_ifs with h
    · exact (min_le_left _ _).trans (div_le_div_of_nonneg_right h.2.2 (by norm_num))
    · rfl
  have hG_mod_ae_eq : ∀ c ∈ S₁, G_mod c =ᵐ[connMeasure g] averagedKernel ω g c := fun c hc ↦
    hS₁_ae.mp ((hS₁_good c hc).mono fun c₁ hgood hc₁ ↦ by dsimp only [G_mod]; simp only [hc,
      hc₁, hgood, and_self, ↓reduceIte])
  have hR_mod_gt : ∀ c ∈ connDomain, D_mod c < ∫ c₁ in connDomain, G_mod c c₁ * g c₁ :=
    fun c _ ↦ by
      dsimp only [D_mod]; split_ifs with hc
      · rw [← integral_connMeasure hg hg_meas (G_mod c), integral_congr_ae (hG_mod_ae_eq c hc),
          integral_connMeasure hg hg_meas, ← ternaryRate_eq_integral_averagedKernel]
        linarith [hΓ_S₁_pos c hc]
      · rw [show G_mod c = fun _ ↦ (1 : ℝ) from by ext c₁; dsimp only [G_mod]; simp [hc]]
        simp only [one_mul, hg.integral_eq_one]; exact (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨lam, k, hlam_pos, hk_meas, hk_pos, hk_int1, hk_eig⟩ :=
    exists_pos_eigenvalue_resolvent_eq_one hg hg_meas hG_mod_meas hG_mod_pos hG_mod_bdd
      (Measurable.ite hS₁_meas (hΓ_meas.div_const 2) measurable_const)
      hD_mod_pos hD_mod_bdd hd_min_pos hD_mod_ge hR_mod_gt
  have hk_int := integrable_of_integral_eq_one
    (by rw [integral_connMeasure hg hg_meas]; exact hk_int1)
  have hk_nn : 0 ≤ᵐ[connMeasure g] k := hk_pos.mono fun _ h ↦ le_of_lt h
  have hk_bdd_ae : ∀ᵐ c ∂connMeasure g, k c ≤ B₀ / lam := by
    filter_upwards [hk_eig, hS₁_ae, hk_pos] with c hce hc _
    have h_bd : ∀ᵐ c₁ ∂connMeasure g, G_mod c c₁ * k c₁ ≤ B₀ * k c₁ :=
      (ae_connDomain_connMeasure hg hg_meas).mp (hk_nn.mono fun c₁ hkc₁ hc₁ ↦
        mul_le_mul_of_nonneg_right (hG_mod_bdd c hc.1 c₁ hc₁) hkc₁)
    have h_int_le : (∫ c₁ in connDomain, G_mod c c₁ * k c₁ * g c₁) ≤ B₀ := by
      rw [← integral_connMeasure hg hg_meas (fun c₁ ↦ G_mod c c₁ * k c₁)]
      refine (integral_mono_ae ((hk_int.const_mul B₀).mono' ((hG_mod_meas.comp
        (measurable_const.prodMk measurable_id)).mul hk_meas).aestronglyMeasurable ?_)
        (hk_int.const_mul B₀) h_bd).trans_eq (by rw [integral_const_mul,
        integral_connMeasure hg hg_meas, hk_int1, mul_one])
      filter_upwards [ae_connDomain_connMeasure hg hg_meas, hk_nn] with c₁ hc₁ hkc₁
      dsimp only [Pi.mul_apply, Function.comp_def, Function.uncurry_def, id_eq]
      rw [Real.norm_of_nonneg (mul_nonneg (hG_mod_pos c hc.1 c₁ hc₁).le hkc₁)]
      exact mul_le_mul_of_nonneg_right (hG_mod_bdd c hc.1 c₁ hc₁) hkc₁
    have hce' : ∫ c₁ in connDomain, G_mod c c₁ * k c₁ * g c₁ = (lam + D_mod c) * k c := hce
    exact (le_div_iff₀' hlam_pos).mpr (by nlinarith [hD_mod_pos c hc.1, hce' ▸ h_int_le])
  let k_mod : ℝ → ℝ := fun c ↦ if c ∈ S₁ ∧ 0 ≤ k c ∧ k c ≤ B₀ / lam then k c else 0
  have hk_mod_meas : Measurable k_mod := Measurable.ite (hS₁_meas.inter ((measurableSet_le
    measurable_const hk_meas).inter (measurableSet_le hk_meas measurable_const)))
    hk_meas measurable_const
  have hk_mod_ae : k_mod =ᵐ[connMeasure g] k := hS₁_ae.mp (hk_nn.mp (hk_bdd_ae.mono
    fun c hkb hkn hc ↦
    by simp only [Pi.zero_apply] at hkn; dsimp only [k_mod]; simp only [hc, hkn, hkb, and_self,
      ↓reduceIte]))
  refine ⟨lam, k_mod, hlam_pos, hk_mod_meas, hk_mod_ae.mp (hk_pos.mono fun _ h heq ↦
    heq.symm ▸ h), ?_, ?_⟩
  · rw [← integral_connMeasure hg hg_meas, integral_congr_ae (hk_mod_ae.mono fun _ hc ↦ by
      rw [hc]),
      integral_connMeasure hg hg_meas]; exact hk_int1
  have : SFinite connLebMeasure := by rw [connLebMeasure_def]; infer_instance
  filter_upwards [hk_eig, hk_mod_ae, hS₁_ae, Measure.ae_ae_of_ae_prod h_ae3] with c hce hkc hc
    hω_c
  have hΓ_int := integrable_ternary_of_ae_bound hg hg_meas hω_meas hω_c
  have hk_int_prod : Integrable (fun q : ℝ × ℝ ↦ ω c q.1 q.2 * g q.1 * g q.2 * k_mod q.1)
      (connLebMeasure.prod connLebMeasure) := by
    refine (hΓ_int.norm.mul_const (B₀ / lam)).mono' (hΓ_int.aestronglyMeasurable.mul
      (hk_mod_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)) (Filter.Eventually.of_forall fun q ↦ ?_)
    have hk_nn' : 0 ≤ k_mod q.1 := by dsimp only [k_mod]; split_ifs with h <;> [exact h.2.1; rfl]
    have hk_le' : k_mod q.1 ≤ B₀ / lam := by
      dsimp only [k_mod]; split_ifs with h <;> [exact h.2.2; positivity]
    rw [norm_mul, Real.norm_of_nonneg hk_nn']
    exact mul_le_mul_of_nonneg_left hk_le' (norm_nonneg _)
  have h_lin := allenCahnLinearized_half hω.toAssumption1 hc.1 hk_int_prod hΓ_int
  have hG_int_eq : (∫ c₁ in connDomain, averagedKernel ω g c c₁ * k_mod c₁ * g c₁) =
      ∫ c₁ in connDomain, G_mod c c₁ * k c₁ * g c₁ := by
    rw [← integral_connMeasure hg hg_meas (fun c₁ ↦ averagedKernel ω g c c₁ * k_mod c₁),
      ← integral_connMeasure hg hg_meas (fun c₁ ↦ G_mod c c₁ * k c₁)]
    exact integral_congr_ae ((hG_mod_ae_eq c hc).mp (hk_mod_ae.mono fun c₁ h2 h1 ↦ by
      dsimp only; rw [h1, h2]))
  have hce' : ∫ c₁ in connDomain, G_mod c c₁ * k c₁ * g c₁ =
      (lam + ternaryRate ω g c / 2) * k c := by
    rw [hce, ite_eq_left_iff.mpr fun h ↦ (h ⟨hc.1, hc.2⟩).elim]
  norm_num at h_lin
  have h_half : ternaryRate ω g c * (1 / 2) * k_mod c = ternaryRate ω g c / 2 * k_mod c := by ring
  rw [h_half, hG_int_eq, hce', ← hkc] at h_lin; linarith
/-! ### 3. Counterexample to Unpatched Theorem 1 (Assumptions 1--2 Alone) -/
/-- Dyadic-step connectivity density $g(c) = 2^{-\lceil c\rceil}$ on $\mathbb{R}_+ = (0, \infty)$
for the counterexample to unpatched Theorem 1. -/
@[expose] noncomputable def counterexampleG (c : ℝ) : ℝ := (1 / 2 : ℝ) ^ (Nat.ceil c)
/-- Unfolding lemma for `counterexampleG`. -/
lemma counterexampleG_def (c : ℝ) : counterexampleG c = (1 / 2 : ℝ) ^ (Nat.ceil c) := rfl
/-- Asymmetric forward-shift binary block kernel
$K_0(c, c_\ast) = \mathbf{1}_{\lceil c_\ast\rceil = \lceil c\rceil + 1} +
10^{-\lceil c\rceil} \mathbf{1}_{\lceil c_\ast\rceil \ne \lceil c\rceil + 1}$. -/
@[expose] noncomputable def counterexampleK (c c₁ : ℝ) : ℝ :=
  if Nat.ceil c₁ = Nat.ceil c + 1 then 1 else (1 / 10 : ℝ) ^ (Nat.ceil c)
/-- Unfolding lemma for `counterexampleK`. -/
lemma counterexampleK_def (c c₁ : ℝ) : counterexampleK c c₁ =
    if Nat.ceil c₁ = Nat.ceil c + 1 then 1 else (1 / 10 : ℝ) ^ (Nat.ceil c) := rfl
/-- Symmetric ternary kernel
$\omega(c, c_\ast, c_{\ast\ast}) = K_0(c, c_\ast) K_0(c, c_{\ast\ast})$
satisfying Assumptions 1 and 2 with `counterexampleG`, yet having no positive eigenvalue
$\lambda > 0$ for $\mathcal{D}'(\frac{1}{2}) + \frac{\Gamma}{2}\mathrm{Id}$. -/
@[expose] noncomputable def counterexampleOmega (c c₁ c₂ : ℝ) : ℝ :=
  counterexampleK c c₁ * counterexampleK c c₂
/-- Unfolding lemma for `counterexampleOmega`. -/
lemma counterexampleOmega_def (c c₁ c₂ : ℝ) : counterexampleOmega c c₁ c₂ =
    counterexampleK c c₁ * counterexampleK c c₂ := rfl
private lemma ceil_eq_succ_of_mem_Ioc {n : ℕ} {c : ℝ} (hc : c ∈ Ioc (n : ℝ) ((n : ℝ) + 1)) :
    Nat.ceil c = n + 1 := (Nat.ceil_eq_iff (Nat.succ_ne_zero n)).mpr
  ⟨by simpa using hc.1, by simpa [Nat.cast_succ] using hc.2⟩
private lemma iUnion_Ioc_nat_eq_connDomain :
    (⋃ n : ℕ, Ioc (n : ℝ) ((n : ℝ) + 1)) = connDomain := by
  ext c; rw [connDomain_def]; simp only [mem_iUnion, mem_Ioc, mem_Ioi]
  refine ⟨fun ⟨n, hn1, _⟩ ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hn1, fun hc ↦ ?_⟩
  have h_iff := (Nat.ceil_eq_iff (Nat.succ_ne_zero (Nat.ceil c - 1))).mp
    (Nat.sub_add_cancel (Nat.ceil_pos.mpr hc)).symm
  exact ⟨Nat.ceil c - 1, h_iff.1, h_iff.2.trans_eq (by simp [Nat.cast_succ])⟩
private lemma pairwise_disjoint_Ioc_nat :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ Ioc (n : ℝ) ((n : ℝ) + 1)) := by
  intro m n hne; refine Set.disjoint_left.mpr fun x hm hn ↦ ?_
  rcases lt_or_gt_of_ne hne with h | h
  · linarith [hm.2, hn.1, show (m : ℝ) + 1 ≤ n from by exact_mod_cast Nat.succ_le_of_lt h]
  · linarith [hm.1, hn.2, show (n : ℝ) + 1 ≤ m from by exact_mod_cast Nat.succ_le_of_lt h]
private lemma integrableOn_iUnion_of_summable_norm {f : ℝ → ℝ} (hf_meas : Measurable f)
    (h_sum : Summable fun n : ℕ ↦ ∫ c in Ioc (n : ℝ) ((n : ℝ) + 1), ‖f c‖)
    (h_int : ∀ n : ℕ, IntegrableOn f (Ioc (n : ℝ) ((n : ℝ) + 1)) volume) :
    IntegrableOn f connDomain volume := by
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← iUnion_Ioc_nat_eq_connDomain,
    Measure.restrict_iUnion pairwise_disjoint_Ioc_nat (fun _ ↦ measurableSet_Ioc),
    lintegral_sum_measure]
  have h_eq : ∀ n : ℕ, (∫⁻ c in Ioc (n : ℝ) ((n : ℝ) + 1), ‖f c‖ₑ) =
      ENNReal.ofReal (∫ c in Ioc (n : ℝ) ((n : ℝ) + 1), ‖f c‖) := fun n ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (h_int n).norm
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)]
    congr 1 with c; rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs]
  simp_rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) h_sum]
  exact ENNReal.ofReal_lt_top
private lemma hasSum_pow_succ_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ r ^ (n + 1)) (r * (1 - r)⁻¹) := by
  simpa [pow_succ'] using (hasSum_geometric_of_lt_one hr0 hr1).mul_left r

/-- **Disproof of unpatched Theorem 1 (`\label{thm_pos}`, Sec. 2.3)**: `counterexampleG` and
`counterexampleOmega` satisfy every standing and local hypothesis of Section 2 (including
positive density, finite mean connectivity $m_C < \infty$, and Assumptions 1--2), yet for every
$\lambda > 0$ the only $L^1(\mu)$ solution to
$(\mathcal{D}'(\frac{1}{2}) + \frac{\Gamma}{2}\mathrm{Id})k = \lambda k$ is $k = 0$
$\mu$-a.e. -/
theorem counterexample_theorem1_no_pos_eigenvalue :
    IsConnectivityDensity counterexampleG ∧ Measurable counterexampleG ∧
    (∀ c ∈ connDomain, 0 < counterexampleG c) ∧
    IntegrableOn (fun c ↦ c * counterexampleG c) connDomain volume ∧
    Assumption2 counterexampleOmega counterexampleG ∧
    Measurable (fun q : ℝ × ℝ × ℝ ↦ counterexampleOmega q.1 q.2.1 q.2.2) ∧
    (∀ lam : ℝ, 0 < lam → ∀ k : ℝ → ℝ, Integrable k (connMeasure counterexampleG) →
      (∀ᵐ c ∂connMeasure counterexampleG,
        allenCahnDiffDeriv counterexampleOmega counterexampleG (fun _ ↦ 1 / 2) k c +
          (ternaryRate counterexampleOmega counterexampleG c / 2) * k c = lam * k c) →
      k =ᵐ[connMeasure counterexampleG] 0) := by
  classical
  have hg_meas : Measurable counterexampleG :=
    Measurable.const_pow Nat.ceil_mono.measurable (1 / 2 : ℝ)
  have hg_pos : ∀ c : ℝ, 0 < counterexampleG c := fun c ↦ by rw [counterexampleG_def]; positivity
  have hg_on_Ioc : ∀ n : ℕ, ∀ c ∈ Ioc (n : ℝ) ((n : ℝ) + 1),
      counterexampleG c = (1 / 2 : ℝ) ^ (n + 1) :=
    fun n c hc ↦ by rw [counterexampleG_def, ceil_eq_succ_of_mem_Ioc hc]
  have hIoc_vol : ∀ n : ℕ, volume.real (Ioc (n : ℝ) ((n : ℝ) + 1)) = 1 := fun n ↦ by
    rw [measureReal_def, Real.volume_Ioc, show (n : ℝ) + 1 - n = 1 by ring,
      ENNReal.toReal_ofReal zero_le_one]
  have hg_int_Ioc : ∀ n : ℕ, IntegrableOn counterexampleG (Ioc (n : ℝ) ((n : ℝ) + 1)) volume :=
    fun n ↦ (integrable_const _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun c hc ↦ (hg_on_Ioc n c hc).symm)
  have hg_setInt_Ioc : ∀ n : ℕ, (∫ c in Ioc (n : ℝ) ((n : ℝ) + 1), counterexampleG c) =
      (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by rw [setIntegral_congr_fun measurableSet_Ioc
    (hg_on_Ioc n), setIntegral_const, hIoc_vol n, smul_eq_mul, one_mul]
  have h_geom_sum : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    have h1 := hasSum_pow_succ_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rwa [show (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 by norm_num] at h1
  have hg_int : IntegrableOn counterexampleG connDomain volume :=
    integrableOn_iUnion_of_summable_norm
    hg_meas (by simp_rw [show ∀ n : ℕ, (∫ c in Ioc (n : ℝ) ((n : ℝ) + 1), ‖counterexampleG c‖) =
      (1 / 2 : ℝ) ^ (n + 1) from fun n ↦ (setIntegral_congr_fun measurableSet_Ioc fun c _ ↦
      Real.norm_of_nonneg (hg_pos c).le).trans (hg_setInt_Ioc n)]; exact h_geom_sum.summable)
    hg_int_Ioc
  have hg_int1 : ∫ c in connDomain, counterexampleG c = 1 := by
    rw [← iUnion_Ioc_nat_eq_connDomain, integral_iUnion (fun _ ↦ measurableSet_Ioc)
      pairwise_disjoint_Ioc_nat (iUnion_Ioc_nat_eq_connDomain.symm ▸ hg_int),
      tsum_congr hg_setInt_Ioc]; exact h_geom_sum.tsum_eq
  have hg_dens : IsConnectivityDensity counterexampleG :=
    ⟨fun c _ ↦ (hg_pos c).le, hg_int, hg_int1⟩
  have hmc_int : IntegrableOn (fun c ↦ c * counterexampleG c) connDomain volume := by
    have h_bd : ∀ n : ℕ, ∀ c ∈ Ioc (n : ℝ) ((n : ℝ) + 1),
        ‖c * counterexampleG c‖ ≤ ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1) := fun n c hc ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (lt_of_le_of_lt (Nat.cast_nonneg n) hc.1).le
        (hg_pos c).le), hg_on_Ioc n c hc]; exact mul_le_mul_of_nonneg_right hc.2 (by positivity)
    have h_Ioc_int : ∀ n : ℕ,
        IntegrableOn (fun c ↦ c * counterexampleG c) (Ioc (n : ℝ) ((n : ℝ) + 1)) volume :=
      fun n ↦ (integrable_const _).mono' (measurable_id.mul hg_meas).aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Ioc (h_bd n))
    have h_sum_bound : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 / 2 : ℝ) ^ (n + 1)) := by
      have hs1 := summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
      have hs0 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      refine ((hs1.add hs0).mul_right (1 / 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      simp only [pow_succ]; ring_nf; rfl
    exact integrableOn_iUnion_of_summable_norm (measurable_id.mul hg_meas)
      (h_sum_bound.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦
        (setIntegral_mono_on (h_Ioc_int n).norm (integrable_const _) measurableSet_Ioc
          (h_bd n)).trans_eq (by rw [setIntegral_const, hIoc_vol n, smul_eq_mul, one_mul]))
      h_Ioc_int
  have hK_meas : Measurable (Function.uncurry counterexampleK) := Measurable.ite
    (measurableSet_eq_fun (Nat.ceil_mono.measurable.comp measurable_snd)
      ((Nat.ceil_mono.measurable.comp measurable_fst).add_const 1)) measurable_const
    (Measurable.const_pow (Nat.ceil_mono.measurable.comp measurable_fst) (1 / 10 : ℝ))
  have hK_pos : ∀ c c₁ : ℝ, 0 < counterexampleK c c₁ := fun c c₁ ↦ by
    rw [counterexampleK_def]; split_ifs <;> positivity
  have hK_le_one : ∀ c c₁ : ℝ, counterexampleK c c₁ ≤ 1 := fun c c₁ ↦ by
    rw [counterexampleK_def]; split_ifs <;>
      [exact le_rfl; exact pow_le_one₀ (by norm_num) (by norm_num)]
  have hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ counterexampleOmega q.1 q.2.1 q.2.2) :=
    (hK_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hK_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hω_ass2 : Assumption2 counterexampleOmega counterexampleG := by
    refine ⟨⟨fun c _ c₁ _ c₂ _ ↦ mul_pos (hK_pos c c₁) (hK_pos c c₂),
      fun c _ c₁ _ c₂ _ ↦ mul_comm _ _⟩, ?_⟩
    have : IsProbabilityMeasure (connMeasure counterexampleG) :=
      isProbabilityMeasure_connMeasure hg_dens
    refine (eLpNorm_le_of_ae_bound hω_meas.aestronglyMeasurable (C := 1)
      (Filter.Eventually.of_forall fun q ↦ ?_)).trans_lt (by simp)
    rw [counterexampleOmega_def,
      Real.norm_of_nonneg (mul_pos (hK_pos q.1 q.2.1) (hK_pos q.1 q.2.2)).le]
    exact (mul_le_of_le_one_left (hK_pos q.1 q.2.2).le (hK_le_one q.1 q.2.1)).trans
      (hK_le_one q.1 q.2.2)
  refine ⟨hg_dens, hg_meas, fun c _ ↦ hg_pos c, hmc_int, hω_ass2, hω_meas, ?_⟩
  intro lam hlam k hk_int h_eig; have : IsProbabilityMeasure (connMeasure counterexampleG) :=
    isProbabilityMeasure_connMeasure hg_dens
  have h_ae_leb : ∀ᵐ c ∂connLebMeasure, allenCahnDiffDeriv counterexampleOmega counterexampleG
      (fun _ ↦ 1 / 2) k c + (ternaryRate counterexampleOmega counterexampleG c / 2) * k c =
      lam * k c := by
    rw [connMeasure_def, ae_withDensity_iff hg_meas.ennreal_ofReal] at h_eig
    exact h_eig.mono fun c hc ↦ hc (ENNReal.ofReal_pos.mpr (hg_pos c)).ne'
  have hk_int_leb : IntegrableOn (fun c ↦ k c * counterexampleG c) connDomain volume := by
    rw [connMeasure_def, integrable_withDensity_iff hg_meas.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), connLebMeasure_def] at hk_int
    exact hk_int.congr (Filter.Eventually.of_forall fun c ↦ by dsimp only; rw
      [ENNReal.toReal_ofReal (hg_pos c).le])
  have hk_abs_int_leb : IntegrableOn (fun c ↦ |k c| * counterexampleG c) connDomain volume :=
    hk_int_leb.norm.congr (Filter.Eventually.of_forall fun c ↦ by
      dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hg_pos c)])
  let I : ℕ → Set ℝ := fun n ↦ Ioc (n : ℝ) ((n : ℝ) + 1)
  let p : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  let R : ℕ → ℝ := fun n ↦ p (n + 1) + (1 / 10 : ℝ) ^ (n + 1) * (1 - p (n + 1))
  have hI_sub : ∀ n : ℕ, I n ⊆ connDomain := fun n _ hx ↦ lt_of_le_of_lt (Nat.cast_nonneg n) hx.1
  have hp_pos : ∀ n : ℕ, 0 < p n := fun n ↦ by dsimp only [p]; positivity
  have hR_ge : ∀ n : ℕ, p (n + 1) ≤ R n := fun n ↦ le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))))
  have hR_pos : ∀ n : ℕ, 0 < R n := fun n ↦ (hp_pos (n + 1)).trans_le (hR_ge n)
  have hR_le : ∀ n : ℕ, R n ≤ p n := fun n ↦ by
    dsimp only [R, p]
    have h2 : (2 : ℝ) ^ (n + 2) ≤ (10 : ℝ) ^ (n + 1) :=
      (show (2 : ℝ) ^ (n + 2) = 2 * (2 : ℝ) ^ (n + 1) by ring).trans_le
        ((mul_le_mul_of_nonneg_right ((by norm_num : (2 : ℝ) ≤ 5).trans
          (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n))) (by positivity)).trans_eq
          (by rw [← mul_pow]; norm_num))
    have h10 : (1 / 10 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ (n + 2) := by
      rw [one_div_pow, one_div_pow, one_div, one_div]; exact inv_anti₀ (by positivity) h2
    have hsub : (1 / 10 : ℝ) ^ (n + 1) * (1 - (1 / 2 : ℝ) ^ (n + 2)) ≤ (1 / 2 : ℝ) ^ (n + 2) :=
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans h10
    linarith [show (1 / 2 : ℝ) ^ (n + 2) + (1 / 2 : ℝ) ^ (n + 2) = (1 / 2 : ℝ) ^ (n + 1) by ring]
  have hK_eq_ite : ∀ (n : ℕ) {c : ℝ}, c ∈ I n → ∀ c₁ : ℝ, counterexampleK c c₁ =
      if c₁ ∈ I (n + 1) then 1 else (1 / 10 : ℝ) ^ (n + 1) := fun n {c} hc c₁ ↦ by
    rw [counterexampleK_def, ceil_eq_succ_of_mem_Ioc hc]
    have h_iff : Nat.ceil c₁ = n + 1 + 1 ↔ c₁ ∈ I (n + 1) := by
      rw [Nat.ceil_eq_iff (Nat.succ_ne_zero (n + 1))]; simp [I, Nat.succ_eq_add_one]
    by_cases h : c₁ ∈ I (n + 1) <;> simp [h_iff, h]
  have h_compl_g : ∀ n, (∫ c₁ in connDomain \ I (n + 1), counterexampleG c₁) =
      1 - p (n + 1) := fun n ↦ by
    have hs := setIntegral_union disjoint_sdiff_self_right (measurableSet_connDomain.diff
      measurableSet_Ioc) (hg_int.mono_set (hI_sub (n + 1))) (hg_int.mono_set sdiff_subset)
    rw [union_sdiff_cancel (hI_sub (n + 1)), hg_int1, hg_setInt_Ioc (n + 1)] at hs; linarith
  have h_int_K : ∀ (n : ℕ) {c : ℝ}, c ∈ I n →
      (∫ c₁ in connDomain, counterexampleK c c₁ * counterexampleG c₁) = R n :=
    fun n {c} hc ↦ by
      have hKg_int : IntegrableOn (fun c₁ ↦ counterexampleK c c₁ * counterexampleG c₁)
          connDomain volume :=
        hg_int.mono' ((hK_meas.comp (measurable_const.prodMk measurable_id)).mul
          hg_meas).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_connDomain
            fun c₁ _ ↦ by
              rw [Real.norm_of_nonneg (mul_pos (hK_pos c c₁) (hg_pos c₁)).le]
              exact mul_le_of_le_one_left (hg_pos c₁).le (hK_le_one c c₁))
      have h_split := setIntegral_union disjoint_sdiff_self_right
        (measurableSet_connDomain.diff measurableSet_Ioc)
        (hKg_int.mono_set (hI_sub (n + 1))) (hKg_int.mono_set sdiff_subset)
      rw [union_sdiff_cancel (hI_sub (n + 1)), setIntegral_congr_fun measurableSet_Ioc (fun c₁ hc₁ ↦
          by rw [hK_eq_ite n hc c₁, ite_eq_left_iff.mpr (fun h ↦ (h hc₁).elim), one_mul]),
        hg_setInt_Ioc (n + 1), setIntegral_congr_fun (measurableSet_connDomain.diff
          measurableSet_Ioc) (fun c₁ hc₁ ↦ by rw [hK_eq_ite n hc c₁, ite_eq_right_iff.mpr (fun h ↦
            (hc₁.2 h).elim)]), integral_const_mul, h_compl_g n] at h_split; exact h_split
  have h_avg : ∀ (n : ℕ) {c : ℝ}, c ∈ I n → ∀ c₁ : ℝ, averagedKernel counterexampleOmega
      counterexampleG c c₁ = counterexampleK c c₁ * R n :=
    fun n {c} hc c₁ ↦ by
      rw [averagedKernel_def, show (fun c₂ ↦ counterexampleOmega c c₁ c₂ * counterexampleG c₂) =
        fun c₂ ↦ counterexampleK c c₁ * (counterexampleK c c₂ * counterexampleG c₂) from by
          ext c₂; rw [counterexampleOmega_def]; ring, integral_const_mul, h_int_K n hc]
  have h_rate : ∀ (n : ℕ) {c : ℝ}, c ∈ I n → ternaryRate counterexampleOmega counterexampleG c =
      (R n) ^ 2 :=
    fun n {c} hc ↦ by
      rw [ternaryRate_eq_integral_averagedKernel, show (fun c₁ ↦ averagedKernel counterexampleOmega
        counterexampleG c c₁ * counterexampleG c₁) = fun c₁ ↦ R n * (counterexampleK c c₁ *
        counterexampleG c₁) from by ext c₁; rw [h_avg n hc c₁]; ring, integral_const_mul,
        h_int_K n hc, sq]
  have : SFinite connLebMeasure := by rw [connLebMeasure_def]; infer_instance
  have h_lin_ae : ∀ᵐ c ∂connLebMeasure, (lam + ternaryRate counterexampleOmega counterexampleG
      c / 2) * k c = ∫ c₁ in connDomain, averagedKernel counterexampleOmega counterexampleG c c₁ *
      k c₁ * counterexampleG c₁ := by
    filter_upwards [h_ae_leb, ae_restrict_mem measurableSet_connDomain] with c hce hc
    have hω_pos_c : ∀ q₁ q₂, 0 < counterexampleOmega c q₁ q₂ := fun q₁ q₂ ↦ mul_pos (hK_pos c q₁)
      (hK_pos c q₂)
    have hω_le1_c : ∀ q₁ q₂, counterexampleOmega c q₁ q₂ ≤ 1 := fun q₁ q₂ ↦ (mul_le_of_le_one_left
      (hK_pos c q₂).le (hK_le_one c q₁)).trans (hK_le_one c q₂)
    have hΓ_int := integrable_ternary_of_ae_bound hg_dens hg_meas hω_meas
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (hω_pos_c q.1 q.2).le]; exact hω_le1_c q.1 q.2)
    have hk_prod_int : Integrable (fun q : ℝ × ℝ ↦
        counterexampleOmega c q.1 q.2 * counterexampleG q.1 * counterexampleG q.2 * k q.1)
        (connLebMeasure.prod connLebMeasure) := by
      have hg_leb : Integrable counterexampleG connLebMeasure := connLebMeasure_def ▸ hg_int
      have hkg_leb : Integrable (fun x ↦ k x * counterexampleG x) connLebMeasure :=
        connLebMeasure_def ▸ hk_int_leb
      have hk_aem : AEStronglyMeasurable k connLebMeasure := (hkg_leb.aestronglyMeasurable.mul
        hg_meas.inv.aestronglyMeasurable).congr (Filter.Eventually.of_forall fun x ↦ by
          change k x * counterexampleG x * (counterexampleG x)⁻¹ = k x
          field_simp [ne_of_gt (hg_pos x)])
      refine (hkg_leb.norm.mul_prod hg_leb).mono' (((((hω_meas.comp (measurable_const.prodMk
        measurable_id)).mul (hg_meas.comp measurable_fst)).mul (hg_meas.comp measurable_snd)
        ).aestronglyMeasurable).mul (hk_aem.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)) (Filter.Eventually.of_forall fun q ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (hω_pos_c q.1 q.2),
        abs_of_pos (hg_pos q.1), abs_of_pos (hg_pos q.2), Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (hg_pos q.2).le)
        (hω_le1_c q.1 q.2)).trans_eq' (by rw [abs_mul, abs_of_pos (hg_pos q.1)]; ring)
    have h_lin := allenCahnLinearized_half hω_ass2.toAssumption1 hc hk_prod_int hΓ_int
    norm_num at h_lin; linarith
  let m : ℕ → ℝ := fun n ↦ ∫ c in I n, |k c| * counterexampleG c
  let S : ℝ := ∫ c in connDomain, |k c| * counterexampleG c
  have hm_nonneg : ∀ n : ℕ, 0 ≤ m n := fun n ↦ setIntegral_nonneg measurableSet_Ioc fun c _ ↦
    mul_nonneg (abs_nonneg _) (hg_pos c).le
  have hS_nonneg : 0 ≤ S := setIntegral_nonneg measurableSet_connDomain fun c _ ↦
    mul_nonneg (abs_nonneg _) (hg_pos c).le
  have hm_sum : HasSum m S := by
    have h_u := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_nat
      (iUnion_Ioc_nat_eq_connDomain.symm ▸ hk_abs_int_leb)
    rwa [iUnion_Ioc_nat_eq_connDomain] at h_u
  have hm_le_S : ∀ n : ℕ, m n ≤ S := fun n ↦ setIntegral_mono_set hk_abs_int_leb
    (ae_restrict_of_forall_mem measurableSet_connDomain fun c _ ↦
      mul_nonneg (abs_nonneg _) (hg_pos c).le) (Filter.Eventually.of_forall (hI_sub n))
  have hm_rec : ∀ n : ℕ, (lam + (R n) ^ 2 / 2) * m n ≤
      p n * R n * (m (n + 1) + (1 / 10 : ℝ) ^ (n + 1) * S) := by
    intro n
    have h_rhs_bound : ∀ {c : ℝ}, c ∈ I n →
        |∫ c₁ in connDomain, counterexampleK c c₁ * k c₁ * counterexampleG c₁| ≤
          m (n + 1) + (1 / 10 : ℝ) ^ (n + 1) * S := by
      intro c hc
      have hKkg_int : IntegrableOn (fun c₁ ↦ counterexampleK c c₁ * |k c₁| * counterexampleG c₁)
          connDomain volume :=
        hk_abs_int_leb.mono' (((hK_meas.comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable.mul hk_abs_int_leb.aestronglyMeasurable).congr
          (Filter.Eventually.of_forall fun c₁ ↦ (mul_assoc _ _ _).symm))
          (ae_restrict_of_forall_mem measurableSet_connDomain fun c₁ _ ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hK_pos c c₁), abs_abs,
              abs_of_pos (hg_pos c₁)]
            exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (hg_pos c₁).le)
              (hK_le_one c c₁)).trans_eq' (by ring))
      have h_split := setIntegral_union disjoint_sdiff_self_right (measurableSet_connDomain.diff
        measurableSet_Ioc) (hKkg_int.mono_set (hI_sub (n + 1))) (hKkg_int.mono_set sdiff_subset)
      rw [union_sdiff_cancel (hI_sub (n + 1)), setIntegral_congr_fun measurableSet_Ioc
          (fun c₁ hc₁ ↦ by rw [hK_eq_ite n hc c₁, ite_eq_left_iff.mpr (fun h ↦ (h hc₁).elim),
            one_mul]), setIntegral_congr_fun (measurableSet_connDomain.diff measurableSet_Ioc)
          (fun c₁ hc₁ ↦ by rw [hK_eq_ite n hc c₁, ite_eq_right_iff.mpr (fun h ↦
            (hc₁.2 h).elim), mul_assoc]), integral_const_mul] at h_split
      have h2 := mul_le_mul_of_nonneg_left (setIntegral_mono_set hk_abs_int_leb
        (ae_restrict_of_forall_mem measurableSet_connDomain fun c₁ _ ↦ mul_nonneg (abs_nonneg _)
        (hg_pos c₁).le) (Filter.Eventually.of_forall (@sdiff_subset ℝ connDomain (I (n + 1)))))
        (by positivity : 0 ≤ (1 / 10 : ℝ) ^ (n + 1))
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_congr_fun
        measurableSet_connDomain fun c₁ _ ↦ by rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (hK_pos c c₁), abs_of_pos (hg_pos c₁)]).trans_le (by linarith))
    have h_ae_In : ∀ᵐ c ∂volume.restrict (I n),
        (lam + (R n) ^ 2 / 2) * (|k c| * counterexampleG c) ≤
          p n * R n * (m (n + 1) + (1 / 10 : ℝ) ^ (n + 1) * S) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hI_sub n)
        (by rwa [← connLebMeasure_def]), ae_restrict_mem measurableSet_Ioc] with c hce hc
      have h_avg_eq : (∫ c₁ in connDomain, averagedKernel counterexampleOmega counterexampleG c c₁
          * k c₁ * counterexampleG c₁) = R n * ∫ c₁ in connDomain,
          counterexampleK c c₁ * k c₁ * counterexampleG c₁ := by
        rw [show (fun c₁ ↦ averagedKernel counterexampleOmega counterexampleG c c₁ * k c₁ *
          counterexampleG c₁) = fun c₁ ↦ R n * (counterexampleK c c₁ * k c₁ * counterexampleG c₁)
          from by ext c₁; rw [h_avg n hc c₁]; ring, integral_const_mul]
      rw [h_rate n hc, h_avg_eq] at hce
      have h_step : (lam + (R n) ^ 2 / 2) * |k c| ≤ R n * (m (n + 1) + (1 / 10 : ℝ) ^ (n + 1)
          * S) := by
        rw [← abs_of_pos (by positivity : 0 < lam + (R n) ^ 2 / 2), ← abs_mul, hce, abs_mul,
          abs_of_pos (hR_pos n)]; exact mul_le_mul_of_nonneg_left (h_rhs_bound hc) (hR_pos n).le
      exact ((show (lam + (R n) ^ 2 / 2) * (|k c| * counterexampleG c) = ((lam + (R n) ^ 2 / 2)
        * |k c|) * counterexampleG c by ring).trans_le (mul_le_mul_of_nonneg_right h_step
        (hg_pos c).le)).trans_eq (by rw [hg_on_Ioc n c hc]; dsimp only [p]; ring)
    exact ((integral_const_mul _ _).symm.trans_le (integral_mono_ae ((hk_abs_int_leb.mono_set
      (hI_sub n)).const_mul _) (integrableOn_const (by rw [Real.volume_Ioc]; exact
      ENNReal.ofReal_ne_top)) h_ae_In)).trans_eq (by rw [setIntegral_const, hIoc_vol n,
      smul_eq_mul, one_mul])
  let A : ℕ → ℝ := fun n ↦ p n * R n / (lam + (R n) ^ 2 / 2)
  have hA_le4 : ∀ n : ℕ, A n ≤ 4 := fun n ↦ by
    have h1 : A n ≤ p n * R n / ((R n) ^ 2 / 2) := div_le_div_of_nonneg_left
      (mul_nonneg (hp_pos n).le (hR_pos n).le) (div_pos (sq_pos_of_pos (hR_pos n)) (by norm_num))
      (by linarith)
    have h2 : p n * R n / ((R n) ^ 2 / 2) = 2 * p n / R n := by
      field_simp [ne_of_gt (hR_pos n)]
    have h3 : (2 : ℝ) * p n / R n ≤ 2 * p n / p (n + 1) :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (hp_pos n).le)
        (hp_pos (n + 1)) (hR_ge n)
    have h4 : (2 : ℝ) * p n / p (n + 1) = 4 := by
      dsimp only [p]; rw [pow_succ]; field_simp; ring
    linarith
  have hA_le_tail : ∀ n : ℕ, A n ≤ (1 / 4 : ℝ) ^ (n + 1) / lam := fun n ↦
    (div_le_div_of_nonneg_left (mul_nonneg (hp_pos n).le (hR_pos n).le) hlam
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by norm_num)))).trans
      (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left (hR_le n) (hp_pos n).le).trans_eq
        (by dsimp only [p]; rw [← mul_pow]; norm_num)) hlam.le)
  have hm_step : ∀ n : ℕ, m n ≤ A n * (m (n + 1) + (1 / 10 : ℝ) ^ (n + 1) * S) := fun n ↦ by
    dsimp only [A]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < lam + (R n) ^ 2 / 2),
      mul_comm]; exact hm_rec n
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < lam / 2)
    (by norm_num : (1 / 4 : ℝ) < 1)
  have hA_tail : ∀ n : ℕ, N ≤ n → A n ≤ 1 / 2 := fun n hn ↦ (hA_le_tail n).trans
    ((div_le_div_of_nonneg_right ((pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hn.trans (Nat.le_succ n))).trans hN.le) hlam.le).trans_eq (by field_simp [ne_of_gt hlam]))
  have hm_tail_iter : ∀ (r n : ℕ), N ≤ n →
      m n ≤ (1 / 2 : ℝ) ^ r * S + S * (1 / 10 : ℝ) ^ (n + 1) := by
    intro r
    induction r with
    | zero =>
      intro n _; simp only [pow_zero, one_mul]
      exact (hm_le_S n).trans (le_add_of_nonneg_right (mul_nonneg hS_nonneg (by positivity)))
    | succ r ih =>
      intro n hn; have h1 := (hm_step n).trans (mul_le_mul_of_nonneg_right (hA_tail n hn)
        (add_nonneg (hm_nonneg (n + 1)) (mul_nonneg (by positivity) hS_nonneg)))
      have h2 := ih (n + 1) (hn.trans (Nat.le_succ n))
      have h11 : (11 / 20 : ℝ) * (S * (1 / 10 : ℝ) ^ (n + 1)) ≤ S * (1 / 10 : ℝ) ^ (n + 1) :=
        mul_le_of_le_one_left (mul_nonneg hS_nonneg (by positivity)) (by norm_num)
      have h_eq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ r * S + S * (1 / 10 : ℝ) ^ (n + 1 + 1)) +
          (1 / 10 : ℝ) ^ (n + 1) * S) = (1 / 2 : ℝ) ^ (r + 1) * S + (11 / 20 : ℝ) * (S *
          (1 / 10 : ℝ) ^ (n + 1)) := by rw [pow_succ, pow_succ]; ring
      linarith
  have hm_tail : ∀ n : ℕ, N ≤ n → m n ≤ 7 * S * (1 / 10 : ℝ) ^ (n + 1) := fun n hn ↦ by
    have h_ten := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).mul_const S).add (tendsto_const_nhds (x := S * (1 / 10 : ℝ) ^ (n + 1)))
    have h_le1 : m n ≤ S * (1 / 10 : ℝ) ^ (n + 1) := by
      simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds h_ten fun r ↦ hm_tail_iter r n hn
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 7)
      (mul_nonneg hS_nonneg (by positivity : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (n + 1))); linarith
  have hm_down : ∀ d : ℕ, d ≤ N → m (N - d) ≤ 7 * S * (1 / 10 : ℝ) ^ (N - d + 1) := by
    intro d
    induction d with
    | zero => intro _; simpa using hm_tail N le_rfl
    | succ d ih =>
      intro hd; have h_succ : N - (d + 1) + 1 = N - d := by omega
      have h1 := (hm_step (N - (d + 1))).trans (mul_le_mul_of_nonneg_right (hA_le4 _) (add_nonneg
        (hm_nonneg _) (mul_nonneg (by positivity) hS_nonneg)))
      have h2 := ih ((Nat.le_succ d).trans hd); rw [← h_succ] at h2
      have h_eq : 4 * (7 * S * (1 / 10 : ℝ) ^ (N - (d + 1) + 1 + 1) + (1 / 10 : ℝ) ^
          (N - (d + 1) + 1) * S) = (4 * (7 / 10 + 1)) * (S * (1 / 10 : ℝ) ^ (N - (d + 1) +
          1)) := by rw [pow_succ (1 / 10 : ℝ) (N - (d + 1) + 1)]; ring
      have h_pos : 0 ≤ S * (1 / 10 : ℝ) ^ (N - (d + 1) + 1) :=
        mul_nonneg hS_nonneg (by positivity)
      linarith
  have hm_all : ∀ n : ℕ, m n ≤ 7 * S * (1 / 10 : ℝ) ^ (n + 1) := fun n ↦
    if hn : N ≤ n then hm_tail n hn
    else by simpa [Nat.sub_sub_self (le_of_not_ge hn)] using hm_down (N - n) (Nat.sub_le N n)
  have h10_sum : HasSum (fun n : ℕ ↦ (1 / 10 : ℝ) ^ (n + 1)) (1 / 9) := by
    have h1 := hasSum_pow_succ_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)
    rwa [show (1 / 10 : ℝ) * (1 - 1 / 10)⁻¹ = 1 / 9 by norm_num] at h1
  have hS_le : S ≤ (7 / 9 : ℝ) * S := by
    have h_sum_le := hm_sum.summable.tsum_le_tsum hm_all (h10_sum.mul_left (7 * S)).summable
    rw [hm_sum.tsum_eq, (h10_sum.mul_left (7 * S)).tsum_eq] at h_sum_le; linarith
  have hk_abs_ae : (fun c ↦ |k c| * counterexampleG c) =ᵐ[volume.restrict connDomain] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_connDomain
      fun c _ ↦ mul_nonneg (abs_nonneg _) (hg_pos c).le) hk_abs_int_leb).mp (by linarith)
  rw [Filter.EventuallyEq, connMeasure_def, ae_withDensity_iff hg_meas.ennreal_ofReal,
    connLebMeasure_def]
  exact hk_abs_ae.mono fun c hc _ ↦
    abs_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (hg_pos c).ne')
/-! ### 4. Non-Vacuity Witness for Repaired Theorem 1 -/

/-- Unconditional non-vacuity witness showing that $g(c) = e^{-c}$ and the non-constant
ternary kernel $\omega(c, c_\ast, c_{\ast\ast}) = 1 + e^{-(c + c_\ast + c_{\ast\ast})}$
satisfy every hypothesis of `allenCahn_half_has_pos_eigenvalue_of_rate_lower_bound` with
$\gamma_0 = 1$, yielding a strictly positive eigenvalue $\lambda > 0$. -/
theorem witness_theorem1_repaired :
    ∃ (lam : ℝ) (k : ℝ → ℝ),
      0 < lam ∧ Measurable k ∧ (∀ᵐ c ∂connMeasure (fun c ↦ Real.exp (-c)), 0 < k c) ∧
      (∫ c in connDomain, k c * Real.exp (-c) = 1) ∧
      (∀ᵐ c ∂connMeasure (fun c ↦ Real.exp (-c)),
        allenCahnDiffDeriv (fun x y z ↦ 1 + Real.exp (-(x + y + z)))
          (fun c ↦ Real.exp (-c)) (fun _ ↦ 1 / 2) k c +
        (ternaryRate (fun x y z ↦ 1 + Real.exp (-(x + y + z)))
          (fun c ↦ Real.exp (-c)) c / 2) * k c = lam * k c) := by
  let g : ℝ → ℝ := fun c ↦ Real.exp (-c)
  let ω : ℝ → ℝ → ℝ → ℝ := fun c c₁ c₂ ↦ 1 + Real.exp (-(c + c₁ + c₂))
  have hg : IsConnectivityDensity g :=
    ⟨fun _ _ ↦ (Real.exp_pos _).le, integrableOn_exp_neg_Ioi 0, integral_exp_neg_Ioi_zero⟩
  have hg_meas : Measurable g := (Real.continuous_exp.comp continuous_neg).measurable
  have hω_meas : Measurable (fun q : ℝ × ℝ × ℝ ↦ ω q.1 q.2.1 q.2.2) := (continuous_const.add
    (Real.continuous_exp.comp ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
      (continuous_snd.comp continuous_snd)).neg)).measurable
  have : IsProbabilityMeasure (connMeasure g) := isProbabilityMeasure_connMeasure hg
  have hω_le2 : ∀ c ∈ connDomain, ∀ c₁ ∈ connDomain, ∀ c₂ ∈ connDomain, ω c c₁ c₂ ≤ 2 :=
    fun c hc c₁ hc₁ c₂ hc₂ ↦ by
      have := Real.exp_le_one_iff.mpr (by linarith [show 0 < c from hc, show 0 < c₁ from hc₁,
        show 0 < c₂ from hc₂] : -(c + c₁ + c₂) ≤ 0); dsimp only [ω]; linarith
  have hω_ass2 : Assumption2 ω g := by
    refine ⟨⟨fun _ _ _ _ _ _ ↦ by positivity, fun _ _ _ _ _ _ ↦ by dsimp only [ω]; ring_nf⟩,
      (eLpNorm_le_of_ae_bound hω_meas.aestronglyMeasurable (C := 2) ?_).trans_lt (by simp)⟩
    have hae := ae_connDomain_connMeasure hg hg_meas
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae,
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd).ae hae,
      (Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).ae hae]
      with q h1 h2 h3
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ω q.1 q.2.1 q.2.2)]
    exact hω_le2 q.1 h1 q.2.1 h2 q.2.2 h3
  have hΓ_ge : ∀ᵐ c ∂connMeasure g, 1 ≤ ternaryRate ω g c := by
    filter_upwards [ae_connDomain_connMeasure hg hg_meas] with c hc; rw [ternaryRate_def]
    have h_bd2 : ∀ c₁ ∈ connDomain, ∀ c₂ ∈ connDomain, ‖ω c c₁ c₂ * g c₁ * g c₂‖ ≤
        2 * g c₁ * g c₂ := fun c₁ hc₁ c₂ hc₂ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (hg.nonneg c₁ hc₁))
        (hg.nonneg c₂ hc₂))]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hω_le2 c hc c₁ hc₁ c₂ hc₂) (hg.nonneg c₁ hc₁)) (hg.nonneg c₂ hc₂)
    have h_int_ω : ∀ c₁ ∈ connDomain,
        IntegrableOn (fun c₂ ↦ ω c c₁ c₂ * g c₁ * g c₂) connDomain volume := fun c₁ hc₁ ↦
      (hg.integrable.const_mul (2 * g c₁)).mono' (((hω_meas.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))).mul measurable_const).mul hg_meas
        ).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_connDomain (h_bd2 c₁ hc₁))
    have h_inner_ge : ∀ c₁ ∈ connDomain, g c₁ ≤ ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂ :=
      fun c₁ hc₁ ↦ (by rw [integral_const_mul, hg.integral_eq_one, mul_one] : g c₁ = ∫ c₂ in
        connDomain, g c₁ * g c₂).trans_le (setIntegral_mono_on (hg.integrable.const_mul (g c₁))
        (h_int_ω c₁ hc₁) measurableSet_connDomain fun c₂ hc₂ ↦ by
        have h1 : 1 ≤ ω c c₁ c₂ := by dsimp only [ω]; linarith [Real.exp_pos (-(c + c₁ + c₂))]
        simpa [one_mul] using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1
          (hg.nonneg c₁ hc₁)) (hg.nonneg c₂ hc₂))
    have h_outer_int : IntegrableOn (fun c₁ ↦ ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂)
        connDomain volume := by
      refine (hg.integrable.const_mul 2).mono' ?_ (ae_restrict_of_forall_mem
        measurableSet_connDomain fun c₁ hc₁ ↦ ?_)
      · rw [show (fun c₁ ↦ ∫ c₂ in connDomain, ω c c₁ c₂ * g c₁ * g c₂) = fun c₁ ↦ ∫ c₂,
          ω c c₁ c₂ * g c₁ ∂connMeasure g from by ext c₁; exact (integral_connMeasure hg hg_meas
          _).symm]
        exact (((hω_meas.comp (measurable_const.prodMk measurable_id)).mul (hg_meas.comp
          measurable_fst)).stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      · have hnn : ∀ c₂ ∈ connDomain, 0 ≤ ω c c₁ c₂ * g c₁ * g c₂ := fun c₂ hc₂ ↦
          mul_nonneg (mul_nonneg (by positivity) (hg.nonneg c₁ hc₁)) (hg.nonneg c₂ hc₂)
        rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_connDomain hnn)]
        exact (setIntegral_mono_on (h_int_ω c₁ hc₁) (hg.integrable.const_mul (2 * g c₁))
          measurableSet_connDomain fun c₂ hc₂ ↦ by
            have := h_bd2 c₁ hc₁ c₂ hc₂; rwa [Real.norm_of_nonneg (hnn c₂ hc₂)] at this
          ).trans_eq (by rw [integral_const_mul, hg.integral_eq_one, mul_one])
    exact (hg.integral_eq_one.symm).trans_le (setIntegral_mono_on hg.integrable h_outer_int
      measurableSet_connDomain h_inner_ge)
  exact allenCahn_half_has_pos_eigenvalue_of_rate_lower_bound hg hg_meas hω_ass2 hω_meas one_pos
    hΓ_ge
/-! ### 5. Remark 1 (Sec. 2.3): Separable Kernels and Absence of Negative Eigenvalues -/

/-- **Remark 1 (Section 2.3), explicit eigenfunction formula**: For a separable ternary kernel
$\omega(c, c_\ast, c_{\ast\ast}) = \omega_1(c)\omega_2(c_\ast)\omega_3(c_{\ast\ast})$ with
$\omega_2, \omega_3, \omega_2 k \in L^1(\mu)$, any solution $k$ to the resolvent equation
$k(c) = \int_{\mathbb{R}_+} G_\lambda(c, c_\ast) k(c_\ast) g(c_\ast)\,\mathrm{d}c_\ast$ has
the explicit rank-one representation
$$k(c) = \omega_1(c)\frac{\left(\int_{\mathbb{R}_+} \omega_2(c_\ast)k(c_\ast)\,
\mathrm{d}\mu(c_\ast)\right)\left(\int_{\mathbb{R}_+} \omega_3(c_{\ast\ast})\,
\mathrm{d}\mu(c_{\ast\ast})\right)}{\lambda + \frac{1}{2}\omega_1(c)
\left(\int_{\mathbb{R}_+} \omega_2(c_\ast)\,\mathrm{d}\mu(c_\ast)\right)
\left(\int_{\mathbb{R}_+} \omega_3(c_{\ast\ast})\,\mathrm{d}\mu(c_{\ast\ast})\right)}.$$ -/
theorem remark1_separable_kernel_formula {ω₁ ω₂ ω₃ g k : ℝ → ℝ} {lam c : ℝ}
    (hk_eig : k c = ∫ c₁ in connDomain,
      resolventKernel (fun x y z ↦ ω₁ x * ω₂ y * ω₃ z) g lam c c₁ * k c₁ * g c₁) :
    k c = ω₁ c * ((∫ c₁ in connDomain, ω₂ c₁ * k c₁ * g c₁) *
        (∫ c₂ in connDomain, ω₃ c₂ * g c₂)) /
      (lam + (1 / 2) * ω₁ c * (∫ c₁ in connDomain, ω₂ c₁ * g c₁) *
        (∫ c₂ in connDomain, ω₃ c₂ * g c₂)) := by
  let ω : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ ω₁ x * ω₂ y * ω₃ z
  have hG_sep : ∀ c₁, averagedKernel ω g c c₁ = ω₁ c * ω₂ c₁ * ∫ c₂ in connDomain, ω₃ c₂ * g c₂ :=
    fun c₁ ↦ by rw [averagedKernel_def, show (fun c₂ ↦ ω c c₁ c₂ * g c₂) =
      fun c₂ ↦ (ω₁ c * ω₂ c₁) * (ω₃ c₂ * g c₂) from by ext c₂; dsimp only [ω]; ring,
      integral_const_mul]
  have hΓ_sep : ternaryRate ω g c = ω₁ c * (∫ c₁ in connDomain, ω₂ c₁ * g c₁) *
      (∫ c₂ in connDomain, ω₃ c₂ * g c₂) := by
    rw [ternaryRate_eq_integral_averagedKernel, show (fun c₁ ↦ averagedKernel ω g c c₁ * g c₁) =
      fun c₁ ↦ (ω₁ c * ∫ c₂ in connDomain, ω₃ c₂ * g c₂) * (ω₂ c₁ * g c₁) from by
      ext c₁; rw [hG_sep c₁]; ring, integral_const_mul]; ring
  have h_num : (∫ c₁ in connDomain, averagedKernel ω g c c₁ * k c₁ * g c₁) = ω₁ c *
      ((∫ c₁ in connDomain, ω₂ c₁ * k c₁ * g c₁) * (∫ c₂ in connDomain, ω₃ c₂ * g c₂)) := by
    rw [show (fun c₁ ↦ averagedKernel ω g c c₁ * k c₁ * g c₁) = fun c₁ ↦
      (ω₁ c * ∫ c₂ in connDomain, ω₃ c₂ * g c₂) * (ω₂ c₁ * k c₁ * g c₁) from by
      ext c₁; rw [hG_sep c₁]; ring, integral_const_mul]; ring
  have h_res : (∫ c₁ in connDomain, resolventKernel ω g lam c c₁ * k c₁ * g c₁) = (∫ c₁ in
      connDomain, averagedKernel ω g c c₁ * k c₁ * g c₁) / (lam + ternaryRate ω g c / 2) := by
    rw [← integral_div]; congr 1 with c₁; rw [resolventKernel_def]; ring
  rw [hk_eig, h_res, h_num, hΓ_sep]; congr 1; ring
private lemma setIntegral_mul_density_pos {f g : ℝ → ℝ} (hg : IsConnectivityDensity g)
    (hf_pos : ∀ c ∈ connDomain, 0 < f c)
    (hf_int : IntegrableOn (fun c ↦ f c * g c) connDomain volume) :
    0 < ∫ c in connDomain, f c * g c := by
  have hnn : 0 ≤ᵐ[volume.restrict connDomain] (fun c ↦ f c * g c) := ae_restrict_of_forall_mem
    measurableSet_connDomain fun c hc ↦ mul_nonneg (hf_pos c hc).le (hg.nonneg c hc)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (Ne.symm fun heq ↦ ?_)
  have hg0 : g =ᵐ[volume.restrict connDomain] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hf_int).mp heq,
      ae_restrict_mem measurableSet_connDomain] with c hfc hc
    exact (mul_eq_zero.mp hfc).resolve_left (hf_pos c hc).ne'
  have h1 := hg.integral_eq_one; rw [integral_eq_zero_of_ae hg0] at h1; norm_num at h1
/-- **Remark 1 (Section 2.3), non-existence of negative eigenvalues**: Under the separable kernel
$\omega(c, c_\ast, c_{\ast\ast}) = \omega_1(c)\omega_2(c_\ast)\omega_3(c_{\ast\ast})$ with
$\omega_i > 0$ on $\mathbb{R}_+$ and positive resolvent denominator $\lambda + \Gamma(c)/2 > 0$,
no nonnegative nontrivial ($\int_{\mathbb{R}_+} \omega_2(c_\ast) k(c_\ast)\,\mathrm{d}\mu > 0$)
eigenfunction $k$ exists for $\lambda < 0$. -/
theorem remark1_separable_kernel_no_neg_eigenvalue {ω₁ ω₂ ω₃ g k : ℝ → ℝ} {lam : ℝ}
    (hg : IsConnectivityDensity g) (hω₁_pos : ∀ c ∈ connDomain, 0 < ω₁ c)
    (hω₂_pos : ∀ c ∈ connDomain, 0 < ω₂ c) (hω₃_pos : ∀ c ∈ connDomain, 0 < ω₃ c)
    (hω₂_int : IntegrableOn (fun c₁ ↦ ω₂ c₁ * g c₁) connDomain volume)
    (hω₃_int : IntegrableOn (fun c₂ ↦ ω₃ c₂ * g c₂) connDomain volume)
    (hω₂k_int : IntegrableOn (fun c₁ ↦ ω₂ c₁ * k c₁ * g c₁) connDomain volume)
    (hk_pos_moment : 0 < ∫ c₁ in connDomain, ω₂ c₁ * k c₁ * g c₁)
    (hdenom_pos : ∀ c ∈ connDomain,
      0 < lam + ternaryRate (fun x y z ↦ ω₁ x * ω₂ y * ω₃ z) g c / 2)
    (hk_eig : ∀ c ∈ connDomain, k c = ∫ c₁ in connDomain,
      resolventKernel (fun x y z ↦ ω₁ x * ω₂ y * ω₃ z) g lam c c₁ * k c₁ * g c₁)
    (hlam_neg : lam < 0) : False := by
  let ω : ℝ → ℝ → ℝ → ℝ := fun x y z ↦ ω₁ x * ω₂ y * ω₃ z
  set I₂ := ∫ c₁ in connDomain, ω₂ c₁ * g c₁; set I₃ := ∫ c₂ in connDomain, ω₃ c₂ * g c₂
  set I₂k := ∫ c₁ in connDomain, ω₂ c₁ * k c₁ * g c₁
  have hI₂_pos : 0 < I₂ := setIntegral_mul_density_pos hg hω₂_pos hω₂_int
  have hI₃_pos : 0 < I₃ := setIntegral_mul_density_pos hg hω₃_pos hω₃_int
  have hΓ_sep : ∀ c : ℝ, ternaryRate ω g c = ω₁ c * I₂ * I₃ := fun c ↦ by
    rw [ternaryRate_eq_integral_averagedKernel, show (fun c₁ ↦ averagedKernel ω g c c₁ * g c₁) =
      fun c₁ ↦ (ω₁ c * I₃) * (ω₂ c₁ * g c₁) from by
        ext c₁; rw [averagedKernel_def, show (fun c₂ ↦ ω c c₁ c₂ * g c₂) =
          fun c₂ ↦ (ω₁ c * ω₂ c₁) * (ω₃ c₂ * g c₂) from by ext c₂; dsimp only [ω]; ring,
          integral_const_mul]; dsimp only [I₃]; ring, integral_const_mul]
    dsimp only [I₂]; ring
  have hk_gt : ∀ c ∈ connDomain, I₂k / I₂ < k c := fun c hc ↦ by
    have hform := remark1_separable_kernel_formula (hk_eig c hc)
    have hd_pos : 0 < lam + (1 / 2) * ω₁ c * I₂ * I₃ := by
      have := hdenom_pos c hc; rw [hΓ_sep c] at this; linarith
    have h_den_lt : lam + (1 / 2) * ω₁ c * I₂ * I₃ < ω₁ c * I₂ * I₃ := by
      linarith [mul_pos (mul_pos (hω₁_pos c hc) hI₂_pos) hI₃_pos]
    have hdiv_lt := div_lt_div_of_pos_left (mul_pos (hω₁_pos c hc)
      (mul_pos hk_pos_moment hI₃_pos)) hd_pos h_den_lt
    have hcancel : (ω₁ c * (I₂k * I₃)) / (ω₁ c * I₂ * I₃) = I₂k / I₂ := by
      field_simp [(hω₁_pos c hc).ne', hI₃_pos.ne']
    rw [hform]; dsimp only [I₂k, I₂, I₃] at hcancel hdiv_lt ⊢; linarith
  let diff : ℝ → ℝ := fun c ↦ (k c - I₂k / I₂) * (ω₂ c * g c)
  have hdiff_eq : diff = fun c ↦ ω₂ c * k c * g c - (I₂k / I₂) * (ω₂ c * g c) := by
    ext c; dsimp only [diff]; ring
  have hdiff_int : Integrable diff connLebMeasure := by
    rw [connLebMeasure_def, hdiff_eq]; exact hω₂k_int.sub (hω₂_int.const_mul (I₂k / I₂))
  have hdiff_zero : ∫ c, diff c ∂connLebMeasure = 0 := by
    rw [connLebMeasure_def, hdiff_eq, integral_sub hω₂k_int (hω₂_int.const_mul (I₂k / I₂)),
      integral_const_mul]
    change I₂k - (I₂k / I₂) * I₂ = 0; rw [div_mul_cancel₀ _ hI₂_pos.ne', sub_self]
  have hdiff_ae_zero : diff =ᵐ[connLebMeasure] 0 := (integral_eq_zero_iff_of_nonneg_ae (by
    rw [connLebMeasure_def]; exact ae_restrict_of_forall_mem measurableSet_connDomain fun c hc ↦
      mul_nonneg (sub_nonneg.mpr (hk_gt c hc).le) (mul_nonneg (hω₂_pos c hc).le
      (hg.nonneg c hc))) hdiff_int).mp hdiff_zero
  have hg_ae_zero : ∀ᵐ c ∂connLebMeasure, g c = 0 := by
    filter_upwards [hdiff_ae_zero, ae_restrict_mem measurableSet_connDomain] with c h0 hc
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (sub_ne_zero.mpr (hk_gt c hc).ne'))).resolve_left (hω₂_pos c hc).ne'
  have h_one := hg.integral_eq_one
  rw [← connLebMeasure_def, integral_eq_zero_of_ae hg_ae_zero] at h_one; norm_num at h_one
end Papers.arxiv_2407_03375
