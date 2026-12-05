module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanghui Chen, Zheng Wang, Hongxin Lin,
   Pengguang Du, Yongming Huang, "Online Adaptive Real-Time Beamforming Design for Dynamic
   Environments in Cell-Free Systems", arXiv:2412.09629 (v1), https://arxiv.org/abs/2412.09629.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09629.Concentration
import PaperLib.Analysis.CompletelyMonotone.Schoenberg

/-!
# Multi-Source Generalization Error Bound for HGNet (Proposition 3)

Formalizes Appendix A (Eqs. (569)–(614)) and **Proposition 3** (Section III-E, Eq. (351)) of
Chen et al., *Online Adaptive Real-Time Beamforming Design for Dynamic Environments in Cell-Free
Systems* (`arXiv:2412.09629v1`).

## Main declarations

* `Papers.arxiv_2412_09629.risk`: single-predictor expected risk `R_μ[g] = R_μ[g, y₀]`.
* `Papers.arxiv_2412_09629.pairRisk_mixtureMeasure`: linearity of disagreement risk on convex
  mixtures `R_{\overline{T_{in}}}[g*, g] = ∑_t κ_t R_{S_{tr}^t}[g*, g]`.
* `Papers.arxiv_2412_09629.risk_transfer_via_mixture_source`: deterministic multi-source
  domain-adaptation decomposition (Appendix A, Eq. (603)).
* `Papers.arxiv_2412_09629.hgnet_generalization_risk_bound`: high-probability finite-sample
  generalization bound (**Proposition 3**, general kernel diagonal bound `K`).
* `Papers.arxiv_2412_09629.hgnet_generalization_risk_bound_half`: normalized specialization
  `K = 1 / 2` matching Eq. (351) with exact concentration constant `2 √(log(2/δ)/(2D))`.
* `Papers.arxiv_2412_09629.literal_prop3_erratum_counterexample`: constructive disproof on a
  Gaussian kernel and Dirac channel distributions showing that the literal Eq. (351) term
  `d_{G-MMD}(\hat{\overline{T_{in}}}, \overline{T_{in}})` fails under distribution shift and
  must be `d_{G-MMD}(\hat{\overline{T_{in}}}, \hat{T_{in}})` as derived in Appendix A.
* `Papers.arxiv_2412_09629.nonvacuity_prop3_gaussian_multisource`: joint non-vacuity witness on
  distinct multi-source channel distributions (`T = 2`, `C = 2`, `D = 1`) with Gaussian kernels.

## Source correspondence

* `Manuscript.tex`: Section III-E (Proposition 3, Eq. (351)) and
  Appendix A (Eqs. (569)–(614)).

## Formalization Notes

* In `Manuscript.tex` (Section III-E, Eq. (351)), the second term on
  the right-hand side of Proposition 3 is printed as
  `d_{G-MMD}(\hat{\overline{T_{in}}}, \overline{T_{in}})`, whereas Appendix A (Lemma 2 and the
  concluding substitution into Eq. (603)) derives
  `d_{G-MMD}(\hat{\overline{T_{in}}}, \hat{T_{in}})`.
  Both the repaired bound (`hgnet_generalization_risk_bound` /
  `hgnet_generalization_risk_bound_half`) and a compiling counterexample to the literal Eq. (351)
  formula (`literal_prop3_erratum_counterexample`) are proved below; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2412_09629

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators

section Proposition3Bound

variable {G Xc Y : Type*}

/-- Single-predictor expected risk `R_μ[g] = R_μ[g, y₀] = E_{x ∼ μ}[ℓ(g(x), y₀)]` relative to a
reference target value `y₀ : Y` (denoted `R_μ[g, 0]` in Appendix A). -/
noncomputable def risk [MeasurableSpace G] (μ : Measure G) (ℓ : Y → Y → ℝ) (y₀ : Y)
    (g : G → Y) : ℝ :=
  pairRisk μ ℓ g (fun _ ↦ y₀)

theorem risk_def [MeasurableSpace G] (μ : Measure G) (ℓ : Y → Y → ℝ) (y₀ : Y) (g : G → Y) :
    risk μ ℓ y₀ g = pairRisk μ ℓ g (fun _ ↦ y₀) := by
  rfl

/-- Symmetry of expected pairwise risk when the loss `ℓ` is symmetric. -/
theorem pairRisk_symm [MeasurableSpace G] (μ : Measure G) {ℓ : Y → Y → ℝ}
    (hℓ_symm : ∀ a b, ℓ a b = ℓ b a) (g₁ g₂ : G → Y) :
    pairRisk μ ℓ g₁ g₂ = pairRisk μ ℓ g₂ g₁ := by
  rw [pairRisk_def, pairRisk_def]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  exact hℓ_symm (g₁ x) (g₂ x)

/-- Triangle inequality for expected risk on a single domain:
`R_μ[g] ≤ R_μ[g*] + R_μ[g*, g]` when `ℓ` satisfies symmetry and the triangle inequality. -/
theorem risk_le_risk_add_pairRisk [MeasurableSpace G] (μ : Measure G) {ℓ : Y → Y → ℝ}
    (hℓ_symm : ∀ a b, ℓ a b = ℓ b a)
    (hℓ_tri : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c)
    (y₀ : Y) {gStar g : G → Y}
    (hint0 : Integrable (fun x ↦ ℓ (g x) y₀) μ)
    (hint1 : Integrable (fun x ↦ ℓ (gStar x) y₀) μ)
    (hint2 : Integrable (fun x ↦ ℓ (gStar x) (g x)) μ) :
    risk μ ℓ y₀ g ≤ risk μ ℓ y₀ gStar + pairRisk μ ℓ gStar g := by
  rw [risk_def, risk_def, pairRisk_def, pairRisk_def, pairRisk_def, ← integral_add hint1 hint2]
  refine integral_mono_ae hint0 (hint1.add hint2) (ae_of_all μ fun x ↦ ?_)
  calc
    ℓ (g x) y₀ ≤ ℓ (g x) (gStar x) + ℓ (gStar x) y₀ := hℓ_tri _ _ _
    _ = ℓ (gStar x) y₀ + ℓ (gStar x) (g x) := by rw [hℓ_symm (g x) (gStar x), add_comm]

/-- Triangle inequality for disagreement risk on a single domain:
`R_μ[g*, g] ≤ R_μ[g*] + R_μ[g]` (used in Eq. (594)). -/
theorem pairRisk_le_risk_add_risk [MeasurableSpace G] (μ : Measure G) {ℓ : Y → Y → ℝ}
    (hℓ_symm : ∀ a b, ℓ a b = ℓ b a)
    (hℓ_tri : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c)
    (y₀ : Y) {gStar g : G → Y}
    (hint1 : Integrable (fun x ↦ ℓ (gStar x) y₀) μ)
    (hint2 : Integrable (fun x ↦ ℓ (g x) y₀) μ)
    (hint12 : Integrable (fun x ↦ ℓ (gStar x) (g x)) μ) :
    pairRisk μ ℓ gStar g ≤ risk μ ℓ y₀ gStar + risk μ ℓ y₀ g := by
  rw [risk_def, risk_def, pairRisk_def, pairRisk_def, pairRisk_def, ← integral_add hint1 hint2]
  refine integral_mono_ae hint12 (hint1.add hint2) (ae_of_all μ fun x ↦ ?_)
  calc
    ℓ (gStar x) (g x) ≤ ℓ (gStar x) y₀ + ℓ y₀ (g x) := hℓ_tri _ _ _
    _ = ℓ (gStar x) y₀ + ℓ (g x) y₀ := by rw [hℓ_symm y₀ (g x)]

private lemma integrable_finset_mixture_real [MeasurableSpace G] {T : ℕ}
    (κ : Fin T → ℝ) {S : Fin T → Measure G} {f : G → ℝ}
    (hf : ∀ t, Integrable f (S t)) (s : Finset (Fin T)) :
    Integrable f (∑ t ∈ s, ENNReal.ofReal (κ t) • S t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((hf a).smul_measure ENNReal.ofReal_ne_top).add_measure ih

/-- Integrability of a real-valued function under a finite nonnegative mixture measure. -/
theorem integrable_real_mixtureMeasure [MeasurableSpace G] {T : ℕ}
    (κ : Fin T → ℝ) {S : Fin T → Measure G} {f : G → ℝ}
    (hf : ∀ t, Integrable f (S t)) :
    Integrable f (mixtureMeasure κ S) := by
  rw [mixtureMeasure_def]
  exact integrable_finset_mixture_real κ hf Finset.univ

/-- Linearity of expected pairwise risk on a finite nonnegative mixture measure
`\overline{T_{in}} = ∑_{t=1}^T κ_t S_{tr}^t` (Eqs. (575)–(594)):
`R_{\overline{T_{in}}}[g₁, g₂] = ∑_{t=1}^T κ_t R_{S_{tr}^t}[g₁, g₂]`. -/
theorem pairRisk_mixtureMeasure [MeasurableSpace G] {T : ℕ}
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) {S : Fin T → Measure G}
    (ℓ : Y → Y → ℝ) (g₁ g₂ : G → Y)
    (hint : ∀ t, Integrable (fun x ↦ ℓ (g₁ x) (g₂ x)) (S t)) :
    pairRisk (mixtureMeasure κ S) ℓ g₁ g₂ = ∑ t : Fin T, κ t * pairRisk (S t) ℓ g₁ g₂ := by
  rw [pairRisk_def, mixtureMeasure_def]
  have hsum : ∀ s : Finset (Fin T),
      ∫ x, ℓ (g₁ x) (g₂ x) ∂(∑ t ∈ s, ENNReal.ofReal (κ t) • S t) =
        ∑ t ∈ s, κ t * pairRisk (S t) ℓ g₁ g₂ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have ha_int : Integrable (fun x ↦ ℓ (g₁ x) (g₂ x)) (ENNReal.ofReal (κ a) • S a) :=
        (hint a).smul_measure ENNReal.ofReal_ne_top
      have hs_int : Integrable (fun x ↦ ℓ (g₁ x) (g₂ x))
          (∑ t ∈ s, ENNReal.ofReal (κ t) • S t) :=
        integrable_finset_mixture_real κ hint s
      rw [integral_add_measure ha_int hs_int, integral_smul_measure,
        ENNReal.toReal_ofReal (hκ0 a), smul_eq_mul, pairRisk_def, ih]
  exact hsum Finset.univ

/-- Linearity of single-predictor risk on a finite nonnegative mixture measure:
`R_{\overline{T_{in}}}[g] = ∑_{t=1}^T κ_t R_{S_{tr}^t}[g]`. -/
theorem risk_mixtureMeasure [MeasurableSpace G] {T : ℕ}
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) {S : Fin T → Measure G}
    (ℓ : Y → Y → ℝ) (y₀ : Y) (g : G → Y)
    (hint : ∀ t, Integrable (fun x ↦ ℓ (g x) y₀) (S t)) :
    risk (mixtureMeasure κ S) ℓ y₀ g = ∑ t : Fin T, κ t * risk (S t) ℓ y₀ g :=
  pairRisk_mixtureMeasure hκ0 ℓ g (fun _ ↦ y₀) hint

/-- Deterministic multi-source domain adaptation risk bound (Appendix A, Eqs. (569)–(603))
for a convex mixture `\overline{T_{in}} = ∑_{t=1}^T κ_t S_{tr}^t` (`κ_t ≥ 0`, `∑_t κ_t = 1`). -/
theorem risk_transfer_via_mixture_source [MeasurableSpace G] [MeasurableSpace Xc]
    {T C : ℕ} (hT : Nonempty (Fin T))
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    {π : Fin C → G → Xc} (hπ : ∀ c, Measurable (π c))
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) (hκ1 : ∑ t : Fin T, κ t = 1)
    {S_tr : Fin T → Measure G} {T_in : Measure G}
    (hS_int : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)))
    (hT_int : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)))
    {ℓ : Y → Y → ℝ}
    (hℓ_symm : ∀ a b, ℓ a b = ℓ b a)
    (hℓ_tri : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c)
    (y₀ : Y) {gStar g : G → Y}
    (hloss : ∃ h : ∀ c : Fin C, (hk c).KolmogorovSpace,
      (∀ c, ‖h c‖ ≤ 1) ∧
      ∀ x : G, ℓ (gStar x) (g x) =
        (C : ℝ)⁻¹ * ∑ c : Fin C, ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ)
    (hint_g_T : Integrable (fun x ↦ ℓ (g x) y₀) T_in)
    (hint_gStar_T : Integrable (fun x ↦ ℓ (gStar x) y₀) T_in)
    (hint_pair_T : Integrable (fun x ↦ ℓ (gStar x) (g x)) T_in)
    (hint_g_S : ∀ t, Integrable (fun x ↦ ℓ (g x) y₀) (S_tr t))
    (hint_gStar_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) y₀) (S_tr t))
    (hint_pair_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) (g x)) (S_tr t)) :
    risk T_in ℓ y₀ g ≤
      ((Finset.univ : Finset (Fin T × Fin T)).sup'
        (Finset.univ_nonempty_iff.mpr inferInstance)
        (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))) +
      gmmdDist hk π (mixtureMeasure κ S_tr) T_in +
      (∑ t : Fin T, κ t * risk (S_tr t) ℓ y₀ g) +
      (risk (mixtureMeasure κ S_tr) ℓ y₀ gStar + risk T_in ℓ y₀ gStar) := by
  let S_sup : ℝ := (Finset.univ : Finset (Fin T × Fin T)).sup'
    (Finset.univ_nonempty_iff.mpr inferInstance)
    (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))
  have hS_sup_eq : S_sup = (Finset.univ : Finset (Fin T × Fin T)).sup'
      (Finset.univ_nonempty_iff.mpr inferInstance)
      (fun p ↦ gmmdDist hk π (S_tr p.1) (S_tr p.2)) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      exact Finset.le_sup' (fun q : Fin T × Fin T ↦ gmmdDist hk π (S_tr q.1) (S_tr q.2))
        (Finset.mem_univ (p.2, p.1))
    · refine Finset.sup'_le _ _ fun p _ ↦ ?_
      exact Finset.le_sup' (fun q : Fin T × Fin T ↦ gmmdDist hk π (S_tr q.2) (S_tr q.1))
        (Finset.mem_univ (p.2, p.1))
  -- Eq. (569)–(575): risk triangle inequality on T_in and convex decomposition over sources
  have hkey12 : risk T_in ℓ y₀ g ≤
      risk T_in ℓ y₀ gStar +
      (∑ t : Fin T, κ t * pairRisk (S_tr t) ℓ gStar g) +
      (∑ t : Fin T, κ t * pairRisk T_in ℓ gStar g) -
      (∑ t : Fin T, κ t * pairRisk (S_tr t) ℓ gStar g) := by
    have htri := risk_le_risk_add_pairRisk T_in hℓ_symm hℓ_tri y₀ hint_g_T hint_gStar_T hint_pair_T
    have hsum_T : (∑ t : Fin T, κ t * pairRisk T_in ℓ gStar g) = pairRisk T_in ℓ gStar g := by
      rw [← Finset.sum_mul, hκ1, one_mul]
    linarith
  -- Eq. (585): Lemma 1 transfer from each source S_tr^t to T_in
  have hkey3 : risk T_in ℓ y₀ g ≤
      risk T_in ℓ y₀ gStar +
      (∑ t : Fin T, κ t * pairRisk (S_tr t) ℓ gStar g) +
      (∑ t : Fin T, κ t * gmmdDist hk π (S_tr t) T_in) := by
    have htransfer : ∑ t : Fin T, κ t * pairRisk T_in ℓ gStar g ≤
        ∑ t : Fin T, κ t * (pairRisk (S_tr t) ℓ gStar g + gmmdDist hk π (S_tr t) T_in) :=
      Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        (risk_transfer_le_gmmd hk hπ (hS_int · t) hT_int hloss) (hκ0 t)
    simp_rw [mul_add, Finset.sum_add_distrib] at htransfer
    linarith
  -- Eq. (594): triangle inequality on each source domain S_tr^t and mixture linearity
  have hkey4 : ∑ t : Fin T, κ t * pairRisk (S_tr t) ℓ gStar g ≤
      risk (mixtureMeasure κ S_tr) ℓ y₀ gStar + ∑ t : Fin T, κ t * risk (S_tr t) ℓ y₀ g := by
    rw [risk_mixtureMeasure hκ0 ℓ y₀ gStar hint_gStar_S, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have htri_t := pairRisk_le_risk_add_risk (S_tr t) hℓ_symm hℓ_tri y₀
      (hint_gStar_S t) (hint_g_S t) (hint_pair_S t)
    calc
      κ t * pairRisk (S_tr t) ℓ gStar g
          ≤ κ t * (risk (S_tr t) ℓ y₀ gStar + risk (S_tr t) ℓ y₀ g) :=
            mul_le_mul_of_nonneg_left htri_t (hκ0 t)
      _ = κ t * risk (S_tr t) ℓ y₀ gStar + κ t * risk (S_tr t) ℓ y₀ g := mul_add _ _ _
  -- Eq. (597): G-MMD triangle inequality via \overline{T_{in}} and convexity bound
  have hmix_int : ∀ c : Fin C,
      Integrable (hk c).kolmogorovFeature ((mixtureMeasure κ S_tr).map (π c)) := fun c ↦ by
    rw [map_mixtureMeasure κ S_tr (hπ c)]
    exact integrable_mixtureMeasure (hk c) κ (hS_int c)
  have hkey5 : ∑ t : Fin T, κ t * gmmdDist hk π (S_tr t) T_in ≤
      S_sup + gmmdDist hk π (mixtureMeasure κ S_tr) T_in := by
    have htri_gmmd : ∑ t : Fin T, κ t * gmmdDist hk π (S_tr t) T_in ≤
        ∑ t : Fin T, κ t *
          (gmmdDist hk π (S_tr t) (mixtureMeasure κ S_tr) +
           gmmdDist hk π (mixtureMeasure κ S_tr) T_in) :=
      Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
        (gmmdDist_triangle hk π (hS_int · t) hmix_int hT_int) (hκ0 t)
    simp_rw [mul_add, Finset.sum_add_distrib] at htri_gmmd
    have hfirst : ∑ t : Fin T, κ t * gmmdDist hk π (S_tr t) (mixtureMeasure κ S_tr) ≤ S_sup := by
      rw [hS_sup_eq]
      calc
        ∑ t : Fin T, κ t * gmmdDist hk π (S_tr t) (mixtureMeasure κ S_tr)
            ≤ ∑ t : Fin T, κ t *
                ((Finset.univ : Finset (Fin T × Fin T)).sup'
                  (Finset.univ_nonempty_iff.mpr inferInstance)
                  (fun p ↦ gmmdDist hk π (S_tr p.1) (S_tr p.2))) :=
              Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
                (gmmdDist_le_sup_pairwise hT hk hπ hκ0 hκ1 hS_int t) (hκ0 t)
        _ = (∑ t : Fin T, κ t) *
              ((Finset.univ : Finset (Fin T × Fin T)).sup'
                (Finset.univ_nonempty_iff.mpr inferInstance)
                (fun p ↦ gmmdDist hk π (S_tr p.1) (S_tr p.2))) := by rw [← Finset.sum_mul]
        _ = _ := by rw [hκ1, one_mul]
    have hsecond : ∑ t : Fin T, κ t * gmmdDist hk π (mixtureMeasure κ S_tr) T_in =
        gmmdDist hk π (mixtureMeasure κ S_tr) T_in := by
      rw [← Finset.sum_mul, hκ1, one_mul]
    linarith
  -- Eq. (603): combine Eqs. (585), (594), and (597)
  linarith

/-- **Proposition 3** (Section III-E, Eq. (351), Appendix A, Eq. (614)): finite-sample
generalization error bound for the high-generalization beamforming module `G(·, θ_l)` of HGNet
on a target channel distribution `T_{in}` given `T` source channel distributions `S_{tr}^t`
(general kernel diagonal bound `k_c(u, u) ≤ K` with `0 < K`).

With probability at least `1 - δ` under `jointSampleMeasure S_tr T_in D`, `R_{T_{in}}[g]` is
bounded via `d_{G-MMD}(\hat{\overline{T_{in}}}, \hat{T_{in}})` plus complexity terms. -/
theorem hgnet_generalization_risk_bound [MeasurableSpace G] [MeasurableSpace Xc]
    {T C D : ℕ} (hT : Nonempty (Fin T)) (hD : 0 < D)
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (hk_meas : ∀ c, Measurable (Function.uncurry (k c)))
    (π : Fin C → G → Xc) (hπ : ∀ c, Measurable (π c))
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) (hκ1 : ∑ t : Fin T, κ t = 1)
    (S_tr : Fin T → Measure G) [∀ t, IsProbabilityMeasure (S_tr t)]
    (T_in : Measure G) [IsProbabilityMeasure T_in]
    (hS_int : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)))
    (hT_int : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)))
    {K : ℝ} (hK : 0 < K) (hk_bdd : ∀ c u, k c u u ≤ K)
    {ℓ : Y → Y → ℝ}
    (hℓ_symm : ∀ a b, ℓ a b = ℓ b a)
    (hℓ_tri : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c)
    (y₀ : Y) {gStar g : G → Y}
    (hloss : ∃ h : ∀ c : Fin C, (hk c).KolmogorovSpace,
      (∀ c, ‖h c‖ ≤ 1) ∧
      ∀ x : G, ℓ (gStar x) (g x) =
        (C : ℝ)⁻¹ * ∑ c : Fin C, ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ)
    (hint_g_T : Integrable (fun x ↦ ℓ (g x) y₀) T_in)
    (hint_gStar_T : Integrable (fun x ↦ ℓ (gStar x) y₀) T_in)
    (hint_pair_T : Integrable (fun x ↦ ℓ (gStar x) (g x)) T_in)
    (hint_g_S : ∀ t, Integrable (fun x ↦ ℓ (g x) y₀) (S_tr t))
    (hint_gStar_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) y₀) (S_tr t))
    (hint_pair_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) (g x)) (S_tr t))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (jointSampleMeasure S_tr T_in D).real
      {ω | risk T_in ℓ y₀ g ≤
        ((Finset.univ : Finset (Fin T × Fin T)).sup'
          (Finset.univ_nonempty_iff.mpr inferInstance)
          (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))) +
        empiricalMixtureGmmdDist hk π κ (unflattenSource ω) (unflattenTarget ω) +
        (∑ t : Fin T, κ t * risk (S_tr t) ℓ y₀ g) +
        (risk (mixtureMeasure κ S_tr) ℓ y₀ gStar + risk T_in ℓ y₀ gStar) +
        ((2 / (D : ℝ)) *
          ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
            expectedSqrtKernelTrace k π T_in D) +
          2 * Real.sqrt (2 * K) * Real.sqrt (Real.log (2 / δ) / (2 * (D : ℝ))))} := by
  have : ∀ idx : (Fin T × Fin D) ⊕ Fin D,
      IsProbabilityMeasure (Sum.elim (fun p : Fin T × Fin D ↦ S_tr p.1) (fun _ : Fin D ↦ T_in) idx)
    | Sum.inl p => inferInstanceAs (IsProbabilityMeasure (S_tr p.1))
    | Sum.inr _ => inferInstanceAs (IsProbabilityMeasure T_in)
  have hΩ_prob : IsProbabilityMeasure (jointSampleMeasure S_tr T_in D) := by
    rw [jointSampleMeasure_def]
    exact Measure.pi.instIsProbabilityMeasure _
  have hdet := risk_transfer_via_mixture_source hT hk hπ hκ0 hκ1 hS_int hT_int
    hℓ_symm hℓ_tri y₀ hloss hint_g_T hint_gStar_T hint_pair_T hint_g_S hint_gStar_S hint_pair_S
  have hconc := gmmdDist_concentration_bound hD hk hk_meas π hπ hκ0 hκ1 S_tr T_in
    hS_int hT_int hK hk_bdd hδ0 hδ1
  refine hconc.trans (measureReal_mono fun ω hω ↦ ?_)
  rw [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- Specialization of **Proposition 3** to normalized kernels `k_c(u, u) ≤ 1 / 2` (Eq. (351)),
yielding the exact concentration constant `2 * √(log (2 / δ) / (2 * D))`. -/
theorem hgnet_generalization_risk_bound_half [MeasurableSpace G] [MeasurableSpace Xc]
    {T C D : ℕ} (hT : Nonempty (Fin T)) (hD : 0 < D)
    {k : Fin C → Xc → Xc → ℝ} (hk : ∀ c, Matrix.PosSemidef (k c))
    (hk_meas : ∀ c, Measurable (Function.uncurry (k c)))
    (π : Fin C → G → Xc) (hπ : ∀ c, Measurable (π c))
    {κ : Fin T → ℝ} (hκ0 : ∀ t, 0 ≤ κ t) (hκ1 : ∑ t : Fin T, κ t = 1)
    (S_tr : Fin T → Measure G) [∀ t, IsProbabilityMeasure (S_tr t)]
    (T_in : Measure G) [IsProbabilityMeasure T_in]
    (hS_int : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)))
    (hT_int : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)))
    (hk_bdd : ∀ c u, k c u u ≤ 1 / 2)
    {ℓ : Y → Y → ℝ}
    (hℓ_symm : ∀ a b, ℓ a b = ℓ b a)
    (hℓ_tri : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c)
    (y₀ : Y) {gStar g : G → Y}
    (hloss : ∃ h : ∀ c : Fin C, (hk c).KolmogorovSpace,
      (∀ c, ‖h c‖ ≤ 1) ∧
      ∀ x : G, ℓ (gStar x) (g x) =
        (C : ℝ)⁻¹ * ∑ c : Fin C, ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ)
    (hint_g_T : Integrable (fun x ↦ ℓ (g x) y₀) T_in)
    (hint_gStar_T : Integrable (fun x ↦ ℓ (gStar x) y₀) T_in)
    (hint_pair_T : Integrable (fun x ↦ ℓ (gStar x) (g x)) T_in)
    (hint_g_S : ∀ t, Integrable (fun x ↦ ℓ (g x) y₀) (S_tr t))
    (hint_gStar_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) y₀) (S_tr t))
    (hint_pair_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) (g x)) (S_tr t))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ (jointSampleMeasure S_tr T_in D).real
      {ω | risk T_in ℓ y₀ g ≤
        ((Finset.univ : Finset (Fin T × Fin T)).sup'
          (Finset.univ_nonempty_iff.mpr inferInstance)
          (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))) +
        empiricalMixtureGmmdDist hk π κ (unflattenSource ω) (unflattenTarget ω) +
        (∑ t : Fin T, κ t * risk (S_tr t) ℓ y₀ g) +
        (risk (mixtureMeasure κ S_tr) ℓ y₀ gStar + risk T_in ℓ y₀ gStar) +
        ((2 / (D : ℝ)) *
          ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
            expectedSqrtKernelTrace k π T_in D) +
          2 * Real.sqrt (Real.log (2 / δ) / (2 * (D : ℝ))))} := by
  have h := hgnet_generalization_risk_bound hT hD hk hk_meas π hπ hκ0 hκ1 S_tr T_in
    hS_int hT_int (K := 1 / 2) (by norm_num) hk_bdd hℓ_symm hℓ_tri y₀ hloss
    hint_g_T hint_gStar_T hint_pair_T hint_g_S hint_gStar_S hint_pair_S hδ0 hδ1
  have hconst : (2 : ℝ) * Real.sqrt (2 * (1 / 2 : ℝ)) = 2 := by norm_num
  simpa only [hconst] using h

end Proposition3Bound

section ErratumAndNonVacuity

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace BigOperators

private noncomputable def scaledGaussianKernel (t : ℝ) (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-(t * ‖x - y‖ ^ (2 : ℝ)))

private lemma posSemidef_scaledGaussianKernel {t : ℝ} (ht : 0 ≤ t) :
    Matrix.PosSemidef (scaledGaussianKernel t) := by
  have hbase : Matrix.PosSemidef (fun x y : ℝ ↦ Real.exp (-(t * ‖x - y‖ ^ (2 : ℝ)))) :=
    TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow (V := ℝ) zero_lt_two le_rfl ht
  exact hbase.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)

private lemma measurable_scaledGaussianKernel (t : ℝ) :
    Measurable (Function.uncurry (scaledGaussianKernel t)) := by
  have hcont : Continuous (Function.uncurry (scaledGaussianKernel t)) := by
    unfold Function.uncurry scaledGaussianKernel
    fun_prop
  exact hcont.measurable

private lemma scaledGaussianKernel_diag_le_half (t : ℝ) (x : ℝ) :
    scaledGaussianKernel t x x ≤ 1 / 2 := by
  simp [scaledGaussianKernel]

private lemma integrable_kolmogorovFeature_dirac {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (x₀ : X) :
    Integrable hk.kolmogorovFeature (Measure.dirac x₀) :=
  integrable_dirac (by simp)

private lemma pi_dirac_eq {ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (x : ∀ i, α i) :
    (Measure.pi fun i ↦ Measure.dirac (x i)) = Measure.dirac x := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [fun i ↦ Measure.dirac_apply' (x i) (hs i)]
  by_cases hmem : ∀ i, x i ∈ s i
  · have hmem' : x ∈ Set.univ.pi s := fun i _ ↦ hmem i
    simp [hmem, hmem']
  · have hmem' : x ∉ Set.univ.pi s := fun h ↦ hmem fun i ↦ h i trivial
    rw [Set.indicator_of_notMem hmem']
    push Not at hmem
    rcases hmem with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm

/-- Constructive counterexample to the literal Eq. (351) statement in Section III-E of
`arXiv:2412.09629v1`, where the second right-hand side term is printed as
`d_{G-MMD}(\hat{\overline{T_{in}}}, \overline{T_{in}})` instead of
`d_{G-MMD}(\hat{\overline{T_{in}}}, \hat{T_{in}})`:
on a positive-semidefinite Gaussian kernel with `k(x, x) = 1 / 2`, two identical source
distributions `S_{tr}^0 = S_{tr}^1 = δ_2`, shifted target `T_{in} = δ_0`, and unit-ball RKHS
disagreement loss, all hypotheses of Proposition 3 hold while the literal Eq. (351) inequality
fails on a set of full probability `1`. -/
theorem literal_prop3_erratum_counterexample :
    ∃ (T C D : ℕ) (_ : Nonempty (Fin T)) (_ : 0 < D)
      (k : Fin C → ℝ → ℝ → ℝ) (hk : ∀ c, Matrix.PosSemidef (k c))
      (_ : ∀ c, Measurable (Function.uncurry (k c)))
      (π : Fin C → ℝ → ℝ) (_ : ∀ c, Measurable (π c))
      (κ : Fin T → ℝ) (_ : ∀ t, 0 ≤ κ t) (_ : ∑ t : Fin T, κ t = 1)
      (S_tr : Fin T → Measure ℝ) (_ : ∀ t, IsProbabilityMeasure (S_tr t))
      (T_in : Measure ℝ) (_ : IsProbabilityMeasure T_in)
      (_ : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)))
      (_ : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)))
      (_ : ∀ c u, k c u u ≤ 1 / 2)
      (ℓ : ℝ → ℝ → ℝ)
      (_ : ∀ a b, ℓ a b = ℓ b a)
      (_ : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c)
      (y₀ : ℝ) (gStar g : ℝ → ℝ)
      (_ : ∃ h : ∀ c : Fin C, (hk c).KolmogorovSpace,
        (∀ c, ‖h c‖ ≤ 1) ∧
        ∀ x : ℝ, ℓ (gStar x) (g x) =
          (C : ℝ)⁻¹ * ∑ c : Fin C, ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ)
      (_ : Integrable (fun x ↦ ℓ (g x) y₀) T_in)
      (_ : Integrable (fun x ↦ ℓ (gStar x) y₀) T_in)
      (_ : Integrable (fun x ↦ ℓ (gStar x) (g x)) T_in)
      (_ : ∀ t, Integrable (fun x ↦ ℓ (g x) y₀) (S_tr t))
      (_ : ∀ t, Integrable (fun x ↦ ℓ (gStar x) y₀) (S_tr t))
      (_ : ∀ t, Integrable (fun x ↦ ℓ (gStar x) (g x)) (S_tr t)),
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
        ¬ (1 - δ ≤ (jointSampleMeasure S_tr T_in D).real
          {ω | risk T_in ℓ y₀ g ≤
            ((Finset.univ : Finset (Fin T × Fin T)).sup'
              (Finset.univ_nonempty_iff.mpr inferInstance)
              (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))) +
            empiricalMixtureGmmdDist hk π κ (unflattenSource ω)
              (fun _ : Fin D ↦ (2 : ℝ)) +
            (∑ t : Fin T, κ t * risk (S_tr t) ℓ y₀ g) +
            (risk (mixtureMeasure κ S_tr) ℓ y₀ gStar + risk T_in ℓ y₀ gStar) +
            ((2 / (D : ℝ)) *
              ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
                expectedSqrtKernelTrace k π T_in D) +
              2 * Real.sqrt (Real.log (2 / δ) / (2 * (D : ℝ))))}) := by
  let k : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ scaledGaussianKernel 1
  have hk : ∀ c, Matrix.PosSemidef (k c) := fun _ ↦ posSemidef_scaledGaussianKernel zero_le_one
  have hk_meas : ∀ c, Measurable (Function.uncurry (k c)) :=
    fun _ ↦ measurable_scaledGaussianKernel 1
  let π : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  have hπ : ∀ c, Measurable (π c) := fun _ ↦ measurable_id
  let κ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hκ0 : ∀ t, 0 ≤ κ t := fun _ ↦ by norm_num [κ]
  have hκ1 : ∑ t : Fin 2, κ t = 1 := by simp [κ]
  let S_tr : Fin 2 → Measure ℝ := fun _ ↦ Measure.dirac 2
  let T_in : Measure ℝ := Measure.dirac 0
  have hS_prob : ∀ t, IsProbabilityMeasure (S_tr t) := fun _ ↦ inferInstance
  have hT_prob : IsProbabilityMeasure T_in := inferInstance
  have hmap_S : ∀ (c : Fin 1) (t : Fin 2), (S_tr t).map (π c) = Measure.dirac 2 := fun _ _ ↦ by
    simp [S_tr, π, Measure.map_dirac]
  have hmap_T : ∀ (c : Fin 1), T_in.map (π c) = Measure.dirac 0 := fun _ ↦ by
    simp [T_in, π, Measure.map_dirac]
  have hS_int : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)) := fun c t ↦ by
    rw [hmap_S c t]
    exact integrable_kolmogorovFeature_dirac (hk c) 2
  have hT_int : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)) := fun c ↦ by
    rw [hmap_T c]
    exact integrable_kolmogorovFeature_dirac (hk c) 0
  let ℓ : ℝ → ℝ → ℝ := fun a b ↦ |a - b|
  have hℓ_symm : ∀ a b, ℓ a b = ℓ b a := fun a b ↦ abs_sub_comm a b
  have hℓ_tri : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c := fun a b c ↦ abs_sub_le a b c
  let y₀ : ℝ := 0
  let gStar : ℝ → ℝ := fun _ ↦ 0
  let g : ℝ → ℝ := fun x ↦ k 0 0 x
  have hk02 : k 0 0 2 = (1 / 2 : ℝ) * Real.exp (-4) := by
    simp [k, scaledGaussianKernel]
    norm_num
  have hloss : ∃ h : ∀ c : Fin 1, (hk c).KolmogorovSpace,
      (∀ c, ‖h c‖ ≤ 1) ∧
      ∀ x : ℝ, ℓ (gStar x) (g x) =
        ((1 : ℕ) : ℝ)⁻¹ * ∑ c : Fin 1, ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ := by
    let h0 : (hk 0).KolmogorovSpace := (hk 0).kolmogorovFeature 0
    have hh0_le : ‖h0‖ ≤ 1 := by
      have hsq : ‖h0‖ ^ 2 ≤ 1 ^ 2 := by
        rw [(hk 0).norm_kolmogorovFeature_sq, RCLike.re_to_real]
        have hk00 : k 0 0 0 = 1 / 2 := by simp [k, scaledGaussianKernel]
        linarith
      nlinarith [norm_nonneg h0]
    refine ⟨fun _ ↦ h0, fun c ↦ by fin_cases c; exact hh0_le, fun x ↦ ?_⟩
    have hg_nonneg : 0 ≤ g x := by
      dsimp only [g, k, scaledGaussianKernel]
      positivity
    simp only [ℓ, gStar, zero_sub, abs_neg, abs_of_nonneg hg_nonneg, Nat.cast_one, inv_one,
      Fin.sum_univ_one, one_mul, π, h0, (hk 0).inner_kolmogorovFeature, g]
  have hint_g_T : Integrable (fun x ↦ ℓ (g x) y₀) T_in := integrable_dirac (by simp)
  have hint_gStar_T : Integrable (fun x ↦ ℓ (gStar x) y₀) T_in := integrable_dirac (by simp)
  have hint_pair_T : Integrable (fun x ↦ ℓ (gStar x) (g x)) T_in := integrable_dirac (by simp)
  have hint_g_S : ∀ t, Integrable (fun x ↦ ℓ (g x) y₀) (S_tr t) :=
    fun _ ↦ integrable_dirac (by simp)
  have hint_gStar_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) y₀) (S_tr t) :=
    fun _ ↦ integrable_dirac (by simp)
  have hint_pair_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) (g x)) (S_tr t) :=
    fun _ ↦ integrable_dirac (by simp)
  refine ⟨2, 1, 800, inferInstance, by norm_num, k, hk, hk_meas, π, hπ, κ, hκ0, hκ1,
    S_tr, hS_prob, T_in, hT_prob, hS_int, hT_int, fun _ x ↦ scaledGaussianKernel_diag_le_half 1 x,
    ℓ, hℓ_symm, hℓ_tri, y₀, gStar, g, hloss, hint_g_T, hint_gStar_T, hint_pair_T,
    hint_g_S, hint_gStar_S, hint_pair_S, 1 / 3, by norm_num, by norm_num, ?_⟩
  intro hcontra
  have hJointProb : ∀ idx : (Fin 2 × Fin 800) ⊕ Fin 800,
      IsProbabilityMeasure
        (Sum.elim (fun p : Fin 2 × Fin 800 ↦ S_tr p.1) (fun _ : Fin 800 ↦ T_in) idx)
    | Sum.inl p => inferInstanceAs (IsProbabilityMeasure (S_tr p.1))
    | Sum.inr _ => inferInstanceAs (IsProbabilityMeasure T_in)
  let Ω := jointSampleMeasure S_tr T_in 800
  have hΩ_prob : IsProbabilityMeasure Ω := by
    dsimp only [Ω]
    rw [jointSampleMeasure_def]
    exact Measure.pi.instIsProbabilityMeasure _
  have hrisk_T : risk T_in ℓ y₀ g = 1 / 2 := by
    simp [risk_def, pairRisk_def, T_in, ℓ, y₀, g, k, scaledGaussianKernel]
  have hrisk_S : ∀ t : Fin 2, risk (S_tr t) ℓ y₀ g = (1 / 2 : ℝ) * Real.exp (-4) := fun _ ↦ by
    simp only [risk_def, pairRisk_def, S_tr, ℓ, y₀, integral_dirac, sub_zero]
    have hg2 : 0 ≤ g 2 := by
      dsimp only [g, k, scaledGaussianKernel]
      positivity
    rw [abs_of_nonneg hg2]
    exact hk02
  have hrisk_gStar_T : risk T_in ℓ y₀ gStar = 0 := by
    simp [risk_def, pairRisk_def, T_in, ℓ, gStar, y₀]
  have hrisk_gStar_mix : risk (mixtureMeasure κ S_tr) ℓ y₀ gStar = 0 := by
    rw [risk_mixtureMeasure hκ0 ℓ y₀ gStar hint_gStar_S]
    simp [risk_def, pairRisk_def, S_tr, ℓ, gStar, y₀]
  have hsup_zero :
      ((Finset.univ : Finset (Fin 2 × Fin 2)).sup'
        (Finset.univ_nonempty_iff.mpr inferInstance)
        (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun p _ ↦ ?_) ?_
    · rw [gmmdDist_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul,
        mmdDist_eq_norm_kernelMeanEmbedding_sub (hk 0) (hS_int 0 p.2) (hS_int 0 p.1)]
      simp [S_tr]
    · exact (gmmdDist_nonneg hk π (hS_int · 0) (hS_int · 0)).trans
        (Finset.le_sup' (fun p : Fin 2 × Fin 2 ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))
          (Finset.mem_univ (0, 0)))
  have htrace_S : ∀ t : Fin 2, expectedSqrtKernelTrace k π (S_tr t) 800 = 20 := fun _ ↦ by
    rw [expectedSqrtKernelTrace_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]
    have hpi : (Measure.pi fun _ : Fin 800 ↦ S_tr 0) =
        Measure.dirac (fun _ : Fin 800 ↦ (2 : ℝ)) := by
      simpa [S_tr] using pi_dirac_eq (fun _ : Fin 800 ↦ (2 : ℝ))
    simp only [S_tr] at hpi ⊢
    rw [hpi, integral_dirac]
    have hsum : (∑ _d : Fin 800, k 0 (π 0 2) (π 0 2)) = 400 := by
      simp only [π, k, scaledGaussianKernel, sub_self, norm_zero,
        Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), neg_zero, mul_zero, Real.exp_zero, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum, show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have htrace_T : expectedSqrtKernelTrace k π T_in 800 = 20 := by
    rw [expectedSqrtKernelTrace_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]
    have hpi : (Measure.pi fun _ : Fin 800 ↦ T_in) =
        Measure.dirac (fun _ : Fin 800 ↦ (0 : ℝ)) := by
      simpa [T_in] using pi_dirac_eq (fun _ : Fin 800 ↦ (0 : ℝ))
    rw [hpi, integral_dirac]
    have hsum : (∑ _d : Fin 800, k 0 (π 0 0) (π 0 0)) = 400 := by
      simp only [π, k, scaledGaussianKernel, sub_self, norm_zero,
        Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0), neg_zero, mul_zero, Real.exp_zero, mul_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [hsum, show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp4_lt : Real.exp (-4) < 1 / 4 := by
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by
      linarith [Real.add_one_le_exp (4 : ℝ)]
    rw [Real.exp_neg]
    calc
      (Real.exp 4)⁻¹ ≤ 5⁻¹ := inv_anti₀ (by norm_num) h4
      _ < 1 / 4 := by norm_num
  have hlog_lt : Real.log (2 / (1 / 3 : ℝ)) < 2 := by
    rw [show (2 / (1 / 3 : ℝ)) = 6 by norm_num, Real.log_lt_iff_lt_exp (by norm_num)]
    have hstep : (6 / 5 : ℝ) ≤ Real.exp (1 / 5 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    have hpow : (6 / 5 : ℝ) ^ 10 ≤ Real.exp 2 := by
      calc
        (6 / 5 : ℝ) ^ 10 ≤ (Real.exp (1 / 5 : ℝ)) ^ 10 := by gcongr
        _ = Real.exp ((10 : ℕ) * (1 / 5 : ℝ)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 2 := by norm_num
    have h6 : (6 : ℝ) < (6 / 5 : ℝ) ^ 10 := by norm_num
    linarith
  have hsqrt_lt : 2 * Real.sqrt (Real.log (2 / (1 / 3 : ℝ)) / (2 * (800 : ℝ))) < 1 / 10 := by
    have hquot : Real.log (2 / (1 / 3 : ℝ)) / (2 * (800 : ℝ)) < (1 / 20 : ℝ) ^ 2 := by
      linarith
    have hsq : Real.sqrt (Real.log (2 / (1 / 3 : ℝ)) / (2 * (800 : ℝ))) < 1 / 20 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 20)]
      exact Real.sqrt_lt_sqrt (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) hquot
    linarith
  let ω₀ : ((Fin 2 × Fin 800) ⊕ Fin 800) → ℝ :=
    Sum.elim (fun _ ↦ 2) (fun _ ↦ 0)
  have hΩ_dirac : Ω = Measure.dirac ω₀ := by
    dsimp only [Ω]
    rw [jointSampleMeasure_def]
    have hvec : (Sum.elim (fun p : Fin 2 × Fin 800 ↦ S_tr p.1) (fun _ : Fin 800 ↦ T_in)) =
        fun idx ↦ Measure.dirac (ω₀ idx) := by
      funext idx
      rcases idx with ⟨t, d⟩ | d <;> simp [S_tr, T_in, ω₀]
    rw [hvec, pi_dirac_eq]
  have hω₀_not_mem : ω₀ ∉
      {ω | risk T_in ℓ y₀ g ≤
        ((Finset.univ : Finset (Fin 2 × Fin 2)).sup'
          (Finset.univ_nonempty_iff.mpr inferInstance)
          (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))) +
        empiricalMixtureGmmdDist hk π κ (unflattenSource ω)
          (fun _ : Fin 800 ↦ (2 : ℝ)) +
        (∑ t : Fin 2, κ t * risk (S_tr t) ℓ y₀ g) +
        (risk (mixtureMeasure κ S_tr) ℓ y₀ gStar + risk T_in ℓ y₀ gStar) +
        ((2 / (800 : ℝ)) *
          ((∑ t : Fin 2, κ t * expectedSqrtKernelTrace k π (S_tr t) 800) +
            expectedSqrtKernelTrace k π T_in 800) +
          2 * Real.sqrt (Real.log (2 / (1 / 3 : ℝ)) / (2 * (800 : ℝ))))} := by
    rw [Set.mem_ofPred_eq, not_le]
    have hemp_zero :
        empiricalMixtureGmmdDist hk π κ (unflattenSource ω₀) (fun _ : Fin 800 ↦ (2 : ℝ)) = 0 := by
      rw [empiricalMixtureGmmdDist_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul]
      have hunf : unflattenSource ω₀ = fun _ _ ↦ (2 : ℝ) := by
        funext t d
        simp [unflattenSource_def, ω₀]
      rw [hunf]
      have hsum_emb :
          (∑ t : Fin 2, κ t • empiricalMeanEmbedding (hk 0) (fun _ : Fin 800 ↦ π 0 2)) =
            empiricalMeanEmbedding (hk 0) (fun _ : Fin 800 ↦ π 0 2) := by
        rw [← Finset.sum_smul, hκ1, one_smul]
      rw [hsum_emb, sub_self, norm_zero]
    rw [hrisk_T, hsup_zero, hemp_zero, hrisk_gStar_mix, hrisk_gStar_T, htrace_T]
    simp only [hrisk_S, htrace_S, κ, Fin.sum_univ_two]
    ring_nf at *
    linarith
  have hreal_zero : (jointSampleMeasure S_tr T_in 800).real
      {ω | risk T_in ℓ y₀ g ≤
        ((Finset.univ : Finset (Fin 2 × Fin 2)).sup'
          (Finset.univ_nonempty_iff.mpr inferInstance)
          (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))) +
        empiricalMixtureGmmdDist hk π κ (unflattenSource ω)
          (fun _ : Fin 800 ↦ (2 : ℝ)) +
        (∑ t : Fin 2, κ t * risk (S_tr t) ℓ y₀ g) +
        (risk (mixtureMeasure κ S_tr) ℓ y₀ gStar + risk T_in ℓ y₀ gStar) +
        ((2 / (800 : ℝ)) *
          ((∑ t : Fin 2, κ t * expectedSqrtKernelTrace k π (S_tr t) 800) +
            expectedSqrtKernelTrace k π T_in 800) +
          2 * Real.sqrt (Real.log (2 / (1 / 3 : ℝ)) / (2 * (800 : ℝ))))} = 0 := by
    change Ω.real _ = 0
    rw [hΩ_dirac, Measure.real, Measure.dirac_apply, Set.indicator_of_notMem hω₀_not_mem]
    simp
  linarith

/-- Intended-domain non-vacuity witness for **Proposition 3**: confirms that all hypotheses of
`hgnet_generalization_risk_bound_half` hold simultaneously on a nontrivial multi-source channel
model (`T = 2` distinct source channel distributions `δ_0` and `δ_1`, `C = 2` feature channels
with distinct Gaussian kernel bandwidths, sample size `D = 1`, and unit-ball RKHS disagreement
loss). -/
theorem nonvacuity_prop3_gaussian_multisource :
    ∃ (T C D : ℕ) (hT : Nonempty (Fin T)) (_ : 0 < D)
      (k : Fin C → ℝ → ℝ → ℝ) (hk : ∀ c, Matrix.PosSemidef (k c))
      (_ : ∀ c, Measurable (Function.uncurry (k c)))
      (π : Fin C → ℝ → ℝ) (_ : ∀ c, Measurable (π c))
      (κ : Fin T → ℝ) (_ : ∀ t, 0 ≤ κ t) (_ : ∑ t : Fin T, κ t = 1)
      (S_tr : Fin T → Measure ℝ) (_ : ∀ t, IsProbabilityMeasure (S_tr t))
      (T_in : Measure ℝ) (_ : IsProbabilityMeasure T_in)
      (_ : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)))
      (_ : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)))
      (_ : ∀ c u, k c u u ≤ 1 / 2)
      (ℓ : ℝ → ℝ → ℝ)
      (_ : ∀ a b, ℓ a b = ℓ b a)
      (_ : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c)
      (y₀ : ℝ) (gStar g : ℝ → ℝ)
      (_ : ∃ h : ∀ c : Fin C, (hk c).KolmogorovSpace,
        (∀ c, ‖h c‖ ≤ 1) ∧
        ∀ x : ℝ, ℓ (gStar x) (g x) =
          (C : ℝ)⁻¹ * ∑ c : Fin C, ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ)
      (_ : Integrable (fun x ↦ ℓ (g x) y₀) T_in)
      (_ : Integrable (fun x ↦ ℓ (gStar x) y₀) T_in)
      (_ : Integrable (fun x ↦ ℓ (gStar x) (g x)) T_in)
      (_ : ∀ t, Integrable (fun x ↦ ℓ (g x) y₀) (S_tr t))
      (_ : ∀ t, Integrable (fun x ↦ ℓ (gStar x) y₀) (S_tr t))
      (_ : ∀ t, Integrable (fun x ↦ ℓ (gStar x) (g x)) (S_tr t)),
      S_tr ⟨0, hT.some.pos⟩ ≠ S_tr ⟨1 % T, Nat.mod_lt 1 hT.some.pos⟩ ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        1 - δ ≤ (jointSampleMeasure S_tr T_in D).real
          {ω | risk T_in ℓ y₀ g ≤
            ((Finset.univ : Finset (Fin T × Fin T)).sup'
              (Finset.univ_nonempty_iff.mpr inferInstance)
              (fun p ↦ gmmdDist hk π (S_tr p.2) (S_tr p.1))) +
            empiricalMixtureGmmdDist hk π κ (unflattenSource ω) (unflattenTarget ω) +
            (∑ t : Fin T, κ t * risk (S_tr t) ℓ y₀ g) +
            (risk (mixtureMeasure κ S_tr) ℓ y₀ gStar + risk T_in ℓ y₀ gStar) +
            ((2 / (D : ℝ)) *
              ((∑ t : Fin T, κ t * expectedSqrtKernelTrace k π (S_tr t) D) +
                expectedSqrtKernelTrace k π T_in D) +
              2 * Real.sqrt (Real.log (2 / δ) / (2 * (D : ℝ))))} := by
  let k : Fin 2 → ℝ → ℝ → ℝ := fun c ↦ scaledGaussianKernel ((c : ℕ) + 1)
  have hk : ∀ c, Matrix.PosSemidef (k c) := fun c ↦
    posSemidef_scaledGaussianKernel (by positivity)
  have hk_meas : ∀ c, Measurable (Function.uncurry (k c)) := fun c ↦
    measurable_scaledGaussianKernel ((c : ℕ) + 1)
  let π : Fin 2 → ℝ → ℝ := fun c x ↦ x + (c : ℝ)
  have hπ : ∀ c, Measurable (π c) := fun _ ↦ measurable_id.add measurable_const
  let κ : Fin 2 → ℝ := fun t ↦ if t = 0 then 1 / 3 else 2 / 3
  have hκ0 : ∀ t, 0 ≤ κ t := fun t ↦ by fin_cases t <;> norm_num [κ]
  have hκ1 : ∑ t : Fin 2, κ t = 1 := by
    simp only [κ, Fin.sum_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero]
    norm_num
  let S_tr : Fin 2 → Measure ℝ := fun t ↦ if t = 0 then Measure.dirac 0 else Measure.dirac 1
  let T_in : Measure ℝ := Measure.dirac (1 / 2)
  have hS_prob : ∀ t, IsProbabilityMeasure (S_tr t) := fun t ↦ by
    fin_cases t <;> dsimp [S_tr] <;> infer_instance
  have hT_prob : IsProbabilityMeasure T_in := inferInstance
  have hS_int : ∀ c t, Integrable (hk c).kolmogorovFeature ((S_tr t).map (π c)) := fun c t ↦ by
    fin_cases t <;> simp [S_tr, Measure.map_dirac, integrable_kolmogorovFeature_dirac (hk c)]
  have hT_int : ∀ c, Integrable (hk c).kolmogorovFeature (T_in.map (π c)) := fun c ↦ by
    simp [T_in, Measure.map_dirac, integrable_kolmogorovFeature_dirac (hk c)]
  let ℓ : ℝ → ℝ → ℝ := fun a b ↦ |a - b|
  have hℓ_symm : ∀ a b, ℓ a b = ℓ b a := fun a b ↦ abs_sub_comm a b
  have hℓ_tri : ∀ a b c, ℓ a c ≤ ℓ a b + ℓ b c := fun a b c ↦ abs_sub_le a b c
  let y₀ : ℝ := 0
  let gStar : ℝ → ℝ := fun x ↦ ((2 : ℕ) : ℝ)⁻¹ * ∑ c : Fin 2, k c 0 (π c x)
  let g : ℝ → ℝ := fun _ ↦ 0
  have hloss : ∃ h : ∀ c : Fin 2, (hk c).KolmogorovSpace,
      (∀ c, ‖h c‖ ≤ 1) ∧
      ∀ x : ℝ, ℓ (gStar x) (g x) =
        ((2 : ℕ) : ℝ)⁻¹ * ∑ c : Fin 2, ⟪h c, (hk c).kolmogorovFeature (π c x)⟫_ℝ := by
    refine ⟨fun c ↦ (hk c).kolmogorovFeature 0, fun c ↦ ?_, fun x ↦ ?_⟩
    · have hsq : ‖(hk c).kolmogorovFeature 0‖ ^ 2 ≤ 1 ^ 2 := by
        rw [(hk c).norm_kolmogorovFeature_sq, RCLike.re_to_real]
        have hdiag : k c 0 0 = 1 / 2 := by simp [k, scaledGaussianKernel]
        linarith
      nlinarith [norm_nonneg ((hk c).kolmogorovFeature 0)]
    · have hgStar_nonneg : 0 ≤ gStar x := by
        dsimp only [gStar, k, scaledGaussianKernel]
        positivity
      simp only [ℓ, g, sub_zero, abs_of_nonneg hgStar_nonneg, gStar,
        (hk _).inner_kolmogorovFeature]
  have hint_g_T : Integrable (fun x ↦ ℓ (g x) y₀) T_in := integrable_dirac (by simp)
  have hint_gStar_T : Integrable (fun x ↦ ℓ (gStar x) y₀) T_in := integrable_dirac (by simp)
  have hint_pair_T : Integrable (fun x ↦ ℓ (gStar x) (g x)) T_in := integrable_dirac (by simp)
  have hint_g_S : ∀ t, Integrable (fun x ↦ ℓ (g x) y₀) (S_tr t) :=
    fun t ↦ by fin_cases t <;> dsimp [S_tr] <;> exact integrable_dirac (by simp)
  have hint_gStar_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) y₀) (S_tr t) :=
    fun t ↦ by fin_cases t <;> dsimp [S_tr] <;> exact integrable_dirac (by simp)
  have hint_pair_S : ∀ t, Integrable (fun x ↦ ℓ (gStar x) (g x)) (S_tr t) :=
    fun t ↦ by fin_cases t <;> dsimp [S_tr] <;> exact integrable_dirac (by simp)
  have hS_ne : S_tr ⟨0, Nat.zero_lt_two⟩ ≠ S_tr ⟨1 % 2, Nat.mod_lt 1 Nat.zero_lt_two⟩ := by
    intro h
    have h0 := congr_arg (fun μ : Measure ℝ ↦ μ {0}) h
    have hev0 : S_tr ⟨0, Nat.zero_lt_two⟩ {0} = 1 := by
      have heq : (⟨0, Nat.zero_lt_two⟩ : Fin 2) = 0 := by decide
      dsimp only [S_tr]
      rw [ite_eq_left_iff.mpr (fun hne ↦ absurd heq hne), Measure.dirac_apply,
        Set.indicator_of_mem (by simp)]
      simp
    have hev1 : S_tr ⟨1 % 2, Nat.mod_lt 1 Nat.zero_lt_two⟩ {0} = 0 := by
      have hne : (⟨1 % 2, Nat.mod_lt 1 Nat.zero_lt_two⟩ : Fin 2) ≠ 0 := by decide
      dsimp only [S_tr]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), Measure.dirac_apply,
        Set.indicator_of_notMem (by simp)]
    rw [hev0, hev1] at h0
    exact one_ne_zero h0
  refine ⟨2, 2, 1, inferInstance, zero_lt_one, k, hk, hk_meas, π, hπ, κ, hκ0, hκ1,
    S_tr, hS_prob, T_in, hT_prob, hS_int, hT_int,
    fun c x ↦ scaledGaussianKernel_diag_le_half ((c : ℕ) + 1) x,
    ℓ, hℓ_symm, hℓ_tri, y₀, gStar, g, hloss, hint_g_T, hint_gStar_T, hint_pair_T,
    hint_g_S, hint_gStar_S, hint_pair_S, hS_ne, fun {δ} hδ0 hδ1 ↦ ?_⟩
  exact hgnet_generalization_risk_bound_half inferInstance zero_lt_one hk hk_meas π hπ
    hκ0 hκ1 S_tr T_in hS_int hT_int (fun c x ↦ scaledGaussianKernel_diag_le_half ((c : ℕ) + 1) x)
    hℓ_symm hℓ_tri y₀ hloss hint_g_T hint_gStar_T hint_pair_T hint_g_S hint_gStar_S hint_pair_S
    hδ0 hδ1

end ErratumAndNonVacuity

end Papers.arxiv_2412_09629
