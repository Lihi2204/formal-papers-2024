module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v1,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
public import Papers.arxiv_2406_00502.SemiFBEuler
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2406_00502.ConvexTransport
import Papers.arxiv_2406_00502.SubdiffCalculus
import Papers.arxiv_2406_00502.SubdiffGraph
import TauCeti.MeasureTheory.OptimalTransport.Stability
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Moment

/-!
# Asymptotic Subsequential Convergence to Critical Points for Semi Forward-Backward Euler

This module proves Theorem 1 (`thm:asymptoticconvergence`) for the semi Forward-Backward (FB)
Euler scheme on $\mathcal{P}_2(\mathbb{R}^d)$ under `MainProblemAssumptions` and continuous
differentiability $H \in C^1(\mathbb{R}^d)$ (`assum:extra`):

1. **Cluster points and lower semicontinuity**: equivalence between `MapClusterPt` in
   $\mathcal{P}_2(\mathbb{R}^d)$ and strictly monotone convergent subsequences, lower
   semicontinuity of $\mathscr{H} + \mathcal{E}_G$ and $\mathcal{F}$, and proof that every
   cluster point $\mu^*$ lies in $\mathrm{dom}(\mathcal{F}) \subseteq
   \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$.
2. **Shifted and forward-step convergence**: $W_2(\mu_n, \mu_{n+1}) \to 0$ giving
   $\mu_{n_k + 1} \to \mu^*$, and continuity of $S = \nabla H$ with quadratic growth of
   $\|I + \eta S\|^2$ yielding narrow and second-moment convergence, hence Wasserstein convergence
   $\nu_{n_k + 1} \to \nu^* := (I + \eta \nabla H)_\# \mu^*$.
3. **Uniform $L^2$ subgradient bounds**: compactness of $\overline{\{\mu_n\}}$ implies bounded
   second moments $\sup_n \mathfrak{m}_2(\mu_n) < +\infty$ and $\sup_n \mathfrak{m}_2(\nu_n) <
   +\infty$, which combined with $\sup_n \mathscr{H}(\nu_n) < +\infty$ and the generalized-geodesic
   subgradient inequality uniformly bounds
   $\|\eta^{-1}(T_{\mu_{n+1}}^{\nu_{n+1}} - I)\|_{L^2(\mu_{n+1})}$.
4. **Graph-plan stability and weak subgradient convergence**: subsequential optimal-plan
   convergence $\rho_{n_{k_i} + 1} \to \rho^* := (I, T_{\mu^*}^{\nu^*})_\# \mu^*$ in
   $\mathcal{P}_2(\mathbb{R}^d \times \mathbb{R}^d)$, yielding weak convergence of
   $\eta^{-1}(T_{\mu_{n_{k_i}+1}}^{\nu_{n_{k_i}+1}} - I)$ against all bounded continuous test
   vector fields $\zeta \in C_b(\mathbb{R}^d; \mathbb{R}^d)$, and applying subdifferential graph
   closedness to conclude that every cluster point $\mu^*$ is a critical point of $\mathcal{F}$.

## Main declarations

* `Papers.«arxiv-2406.00502».mapClusterPt_wSpace_iff_exists_strictMono_tendsto`
* `Papers.«arxiv-2406.00502».MainProblemAssumptions.lowerSemicontinuous_reg_add_potential`,
  `Papers.«arxiv-2406.00502».MainProblemAssumptions.lowerSemicontinuous_potential_add_reg`,
  `Papers.«arxiv-2406.00502».MainProblemAssumptions.lowerSemicontinuous_dcObjective`,
  `Papers.«arxiv-2406.00502».MainProblemAssumptions.isProperFunctional_reg_add_potential`,
  `Papers.«arxiv-2406.00502».MainProblemAssumptions.isConvexAlongGeodesics_reg_add_potential`
* `Papers.«arxiv-2406.00502».mem_effDom_dcObjective_of_tendsto_subseq`
* `Papers.«arxiv-2406.00502».tendsto_dist_succ_zero`,
  `Papers.«arxiv-2406.00502».tendsto_succ_subseq_of_tendsto`,
  `Papers.«arxiv-2406.00502».tendsto_forwardStep_of_tendsto`,
  `Papers.«arxiv-2406.00502».tendsto_nu_subseq_of_tendsto`
* `Papers.«arxiv-2406.00502».bddAbove_wSecondMoment_mu_of_isCompact_closure`,
  `Papers.«arxiv-2406.00502».bddAbove_wSecondMoment_nu_of_isCompact_closure`,
  `Papers.«arxiv-2406.00502».bddAbove_norm_jko_subgrad_iterates`
* `Papers.«arxiv-2406.00502».tendsto_integral_inner_bcf_of_tendsto_optimalTransportMap`
* `Papers.«arxiv-2406.00502».asymptotic_convergence_of_tendsto_subseq`,
  `Papers.«arxiv-2406.00502».asymptotic_convergence`

## Source correspondence

* `arXiv:2406.00502v1` (`plain.tex`, Section 4.1 and Appendix B.3): `\label{assum:extra}`,
  `\label{thm:asymptoticconvergence}`, `\label{subsect:proofthmasym}`.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient RealInnerProductSpace

/-! ### Section 1: Cluster points, lower semicontinuity, and effective domain of cluster points -/

/-- In $\mathcal{P}_2(\mathbb{R}^d)$, cluster points of a sequence $\{\mu_n\}_{n \in \mathbb{N}}$
coincide with limits of strictly monotone subsequences $\{\mu_{\varphi(k)}\}_{k \in \mathbb{N}}$. -/
theorem mapClusterPt_wSpace_iff_exists_strictMono_tendsto {d : ℕ} {μ : ℕ → WSpace d}
    {μ_star : WSpace d} :
    MapClusterPt μ_star atTop μ ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ μ (φ k)) atTop (𝓝 μ_star) := by
  refine ⟨fun h ↦ h.tendsto_subseq, ?_⟩
  rintro ⟨φ, hφ, htend⟩
  have hcl : MapClusterPt μ_star atTop (μ ∘ φ) := htend.mapClusterPt
  rw [mapClusterPt_comp] at hcl
  exact hcl.mono (Filter.map_mono hφ.tendsto_atTop)

private lemma iSup_lt_top_iff_exists_coe_le {ι : Type*} {f : ι → EReal}
    (hbot : ∀ i, f i ≠ ⊥) :
    ⨆ i, f i < ⊤ ↔ ∃ C : ℝ, ∀ i, f i ≤ (C : EReal) := by
  constructor
  · intro hlt
    rcases isEmpty_or_nonempty ι with hempty | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun i ↦ (IsEmpty.false i).elim⟩
    · have hne_top : ⨆ i, f i ≠ ⊤ := hlt.ne
      have hne_bot : ⨆ i, f i ≠ ⊥ :=
        ne_bot_of_le_ne_bot (hbot i₀) (le_iSup f i₀)
      refine ⟨(⨆ i, f i).toReal, fun i ↦ ?_⟩
      rw [EReal.coe_toReal hne_top hne_bot]
      exact le_iSup f i
  · rintro ⟨C, hC⟩
    exact (iSup_le hC).trans_lt (EReal.coe_lt_top C)

private lemma lowerSemicontinuous_reg_add_coe {d : ℕ} {ℋ : WSpace d → EReal}
    (hℋ_lsc : LowerSemicontinuous ℋ) (hℋ_bot : ∀ σ, ℋ σ ≠ ⊥)
    {f : WSpace d → ℝ} (hf : Continuous f) :
    LowerSemicontinuous (fun σ ↦ ℋ σ + (f σ : EReal)) := by
  refine hℋ_lsc.add' (continuous_coe_real_ereal.comp hf).lowerSemicontinuous fun σ ↦ ?_
  exact EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inl (hℋ_bot σ))

namespace MainProblemAssumptions

variable {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}

/-- Under `MainProblemAssumptions`, $\mathscr{H} + \mathcal{E}_G$ is lower semicontinuous in the
Wasserstein topology. -/
theorem lowerSemicontinuous_reg_add_potential (h : MainProblemAssumptions G H ℋ η₀) :
    LowerSemicontinuous (fun σ ↦ ℋ σ + potentialFunctional G σ) := by
  have heq : (fun σ : WSpace d ↦ ℋ σ + potentialFunctional G σ) =
      fun σ ↦ ℋ σ + ((∫ x, G x ∂(wMeasure σ) : ℝ) : EReal) := by
    ext σ
    rw [h.potentialFunctional_G_eq σ]
  rw [heq]
  exact lowerSemicontinuous_reg_add_coe h.lsc_reg (isProperFunctional_iff.1 h.proper_reg).1
    (continuous_integral_of_hasQuadraticGrowth h.continuous_G h.quadGrowth_G)

/-- Under `MainProblemAssumptions`, $\mathcal{E}_G + \mathscr{H}$ is lower semicontinuous in the
Wasserstein topology. -/
theorem lowerSemicontinuous_potential_add_reg (h : MainProblemAssumptions G H ℋ η₀) :
    LowerSemicontinuous (fun σ ↦ potentialFunctional G σ + ℋ σ) := by
  simpa only [add_comm] using h.lowerSemicontinuous_reg_add_potential

/-- Under `MainProblemAssumptions`, the composite objective $\mathcal{F} = \mathcal{E}_{G - H} +
\mathscr{H}$ is lower semicontinuous in the Wasserstein topology. -/
theorem lowerSemicontinuous_dcObjective (h : MainProblemAssumptions G H ℋ η₀) :
    LowerSemicontinuous (dcObjective G H ℋ) := by
  have heq : dcObjective G H ℋ =
      fun σ ↦ ℋ σ + ((∫ x, (G x - H x) ∂(wMeasure σ) : ℝ) : EReal) := by
    ext σ
    have hpot : potentialFunctional (fun x ↦ G x - H x) σ =
        ((∫ x, G x - H x ∂(wMeasure σ) : ℝ) : EReal) :=
      potentialFunctional_of_integrable ((h.integrable_G σ).sub (h.integrable_H σ))
    rw [dcObjective_def, hpot, add_comm]
  rw [heq]
  exact lowerSemicontinuous_reg_add_coe h.lsc_reg (isProperFunctional_iff.1 h.proper_reg).1
    (continuous_integral_of_hasQuadraticGrowth (h.continuous_G.sub h.continuous_H)
      (h.quadGrowth_G.sub h.quadGrowth_H))

/-- Under `MainProblemAssumptions`, $\mathscr{H} + \mathcal{E}_G$ is proper. -/
theorem isProperFunctional_reg_add_potential (h : MainProblemAssumptions G H ℋ η₀) :
    IsProperFunctional (fun σ ↦ ℋ σ + potentialFunctional G σ) := by
  simpa only [add_comm] using h.isProperFunctional_potential_add_reg

/-- Under `MainProblemAssumptions`, $\mathscr{H} + \mathcal{E}_G$ is geodesically convex on
$\mathcal{P}_2(\mathbb{R}^d)$. -/
theorem isConvexAlongGeodesics_reg_add_potential (h : MainProblemAssumptions G H ℋ η₀) :
    IsConvexAlongGeodesics (fun σ ↦ ℋ σ + potentialFunctional G σ) := by
  have hgen : IsConvexAlongGeneralizedGeodesics (fun σ ↦ ℋ σ + potentialFunctional G σ) := by
    simpa only [add_comm] using h.genGeoConvex_potential_add_reg
  refine hgen.isConvexAlongAbsContGeodesics.isConvexAlongGeodesics_of_effDom_subset ?_
  have hdom : effDom (fun σ ↦ ℋ σ + potentialFunctional G σ) = effDom ℋ := by
    simpa only [add_comm] using h.effDom_potential_add_reg_eq
  rw [hdom]
  exact h.dom_subset_absCont

end MainProblemAssumptions

/-- Every Wasserstein limit $\mu^*$ of a subsequence $\{\mu_{\varphi(k)}\}$ of a semi FB Euler
sequence lies in $\mathrm{dom}(\mathcal{F})$ and hence in
$\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ (`plain.tex`, lines 1057–1063). -/
theorem mem_effDom_dcObjective_of_tendsto_subseq {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) {η : ℝ}
    (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ_star : WSpace d}
    (htend : Tendsto (fun k ↦ μ (φ k)) atTop (𝓝 μ_star)) :
    μ_star ∈ effDom (dcObjective G H ℋ) ∧ IsAbsCont μ_star := by
  have hanti := antitone_dcObjective_iterates h hS hη hseq hμ₀
  have hclosed := h.lowerSemicontinuous_dcObjective.isClosed_preimage (dcObjective G H ℋ (μ 1))
  have hmem_sub : ∀ k : ℕ, μ (φ (k + 1)) ∈
      (dcObjective G H ℋ) ⁻¹' Set.Iic (dcObjective G H ℋ (μ 1)) := fun k ↦ by
    change dcObjective G H ℋ (μ (φ (k + 1))) ≤ dcObjective G H ℋ (μ 1)
    exact hanti (Nat.succ_le_of_lt (hφ.id_le 0 |>.trans_lt (hφ (Nat.zero_lt_succ k))))
  have htend_shift : Tendsto (fun k ↦ μ (φ (k + 1))) atTop (𝓝 μ_star) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hle : dcObjective G H ℋ μ_star ≤ dcObjective G H ℋ (μ 1) :=
    hclosed.mem_of_tendsto htend_shift (.of_forall hmem_sub)
  have hdom1 : μ 1 ∈ effDom (dcObjective G H ℋ) :=
    (mem_effDom_iterates_succ h hη.1 hseq 0).2.1
  have hdom_star : μ_star ∈ effDom (dcObjective G H ℋ) :=
    mem_effDom_iff.2 (hle.trans_lt (mem_effDom_iff.1 hdom1))
  exact ⟨hdom_star, h.isAbsCont_of_mem_effDom_dcObjective hdom_star⟩

/-! ### Section 2: Shifted iterate convergence and forward-step Wasserstein convergence -/

/-- Consecutive Wasserstein distances vanish along semi FB Euler iterates:
$W_2(\mu_n, \mu_{n+1}) \to 0$ as $n \to \infty$ (`plain.tex`, lines 1085–1087). -/
theorem tendsto_dist_succ_zero {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) :
    Tendsto (fun n ↦ dist (μ n) (μ (n + 1))) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ dist (μ n) (μ (n + 1)) ^ 2) atTop (𝓝 0) :=
    (summable_dist_sq h hS hη hseq hμ₀).tendsto_atTop_zero
  have hsqrt : Tendsto (fun n ↦ Real.sqrt (dist (μ n) (μ (n + 1)) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using hsqrt

/-- If a subsequence $\{\mu_{\varphi(k)}\}$ converges to $\mu^*$ in $\mathcal{P}_2(\mathbb{R}^d)$,
then the shifted subsequence $\{\mu_{\varphi(k) + 1}\}$ also converges to $\mu^*$ (`plain.tex`,
line 1087). -/
theorem tendsto_succ_subseq_of_tendsto {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ_star : WSpace d}
    (htend : Tendsto (fun k ↦ μ (φ k)) atTop (𝓝 μ_star)) :
    Tendsto (fun k ↦ μ (φ k + 1)) atTop (𝓝 μ_star) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hstep : Tendsto (fun k ↦ dist (μ (φ k + 1)) (μ (φ k))) atTop (𝓝 0) := by
    simp_rw [dist_comm (μ (φ _ + 1)) (μ (φ _))]
    exact (tendsto_dist_succ_zero h hS hη hseq hμ₀).comp hφ.tendsto_atTop
  have hmain : Tendsto (fun k ↦ dist (μ (φ k)) μ_star) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 htend
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun k ↦ dist_triangle (μ (φ k + 1)) (μ (φ k)) μ_star) ?_
  simpa only [add_zero] using hstep.add hmain

private lemma continuous_gradient_of_contDiff_one {d : ℕ} {H : EucSpace d → ℝ}
    (hH : ContDiff ℝ 1 H) :
    Continuous (gradient H) := by
  have heq : gradient H = (InnerProductSpace.toDual ℝ (EucSpace d)).symm ∘ fderiv ℝ H := by
    ext x v
    rfl
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EucSpace d)).symm.continuous.comp
    (hH.continuous_fderiv one_ne_zero)

private lemma hasQuadraticGrowth_norm_sq_id_add_smul {d : ℕ} {H : EucSpace d → ℝ}
    {S : EucSpace d → EucSpace d} (hH_quad : HasQuadraticGrowth H)
    (hS : IsSubgradSelector H S) (η : ℝ) :
    HasQuadraticGrowth (fun x : EucSpace d ↦ ‖x + η • S x‖ ^ 2) := by
  have hS_sq := norm_sq_subgradSelector_quadraticGrowth hH_quad hS
  obtain ⟨c, hc, hSc⟩ := hasQuadraticGrowth_iff.1 hS_sq
  refine hasQuadraticGrowth_iff.2 ⟨2 + 2 * c * η ^ 2, by positivity, fun x ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖x + η • S x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖η • S x‖ ^ 2 := by
    have ha := norm_add_sq_real x (η • S x)
    have hb := norm_sub_sq_real x (η • S x)
    nlinarith [sq_nonneg ‖x - η • S x‖]
  have h2 : ‖η • S x‖ ^ 2 = η ^ 2 * ‖S x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hS_bd : ‖S x‖ ^ 2 ≤ c * (‖x‖ ^ 2 + 1) := by
    simpa only [abs_of_nonneg (sq_nonneg (‖S x‖))] using hSc x
  nlinarith [sq_nonneg η]

/-- Continuity of the forward Euler pushforward step $\sigma \mapsto (I + \eta S)_\# \sigma$ in
the Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$ when $H \in C^1(\mathbb{R}^d)$ has quadratic
growth (`plain.tex`, lines 1089–1135). -/
theorem tendsto_forwardStep_of_tendsto {d : ℕ} {H : EucSpace d → ℝ}
    (hH_cont : ContDiff ℝ 1 H) (hH_quad : HasQuadraticGrowth H)
    {S : EucSpace d → EucSpace d} (hS : IsSubgradSelector H S) (η : ℝ)
    {σs : ℕ → WSpace d} {μ_star : WSpace d} (htend : Tendsto σs atTop (𝓝 μ_star)) :
    Tendsto (fun k ↦ forwardStep S η (σs k)) atTop (𝓝 (forwardStep S η μ_star)) := by
  have hS_eq : S = gradient H := eq_gradient_of_contDiff_isSubgradSelector hH_cont hS
  have hS_meas : IsMeasurableSelector H S :=
    isMeasurableSelector_of_contDiff_isSubgradSelector hH_cont hS
  have hS_cont : Continuous S := hS_eq ▸ continuous_gradient_of_contDiff_one hH_cont
  let T : EucSpace d → EucSpace d := fun x ↦ x + η • S x
  have hT_cont : Continuous T := by fun_prop
  rw [tendsto_wSpace_iff_convergesNarrowly_and_wSecondMoment]
  refine ⟨?_, ?_⟩
  · rw [convergesNarrowly_iff]
    intro f
    let g : EucSpace d →ᵇ ℝ := f.compContinuous ⟨T, hT_cont⟩
    have hint_eq : ∀ σ : WSpace d,
        ∫ y, f y ∂(wMeasure (forwardStep S η σ)) = ∫ x, g x ∂(wMeasure σ) := fun σ ↦ by
      have hmap : wMeasure (forwardStep S η σ) = (wMeasure σ).map T :=
        wMeasure_forwardStep_eq_map hH_quad hS_meas η σ
      rw [hmap, integral_map hT_cont.measurable.aemeasurable f.continuous.aestronglyMeasurable]
      rfl
    simp_rw [hint_eq]
    exact (convergesNarrowly_iff.1 (Tendsto.convergesNarrowly htend)) g
  · have hψ_cont : Continuous (fun x : EucSpace d ↦ ‖T x‖ ^ 2) := by fun_prop
    have hψ_quad : HasQuadraticGrowth (fun x : EucSpace d ↦ ‖T x‖ ^ 2) :=
      hasQuadraticGrowth_norm_sq_id_add_smul hH_quad hS η
    have hm2_eq : ∀ σ : WSpace d,
        wSecondMoment (forwardStep S η σ) = ∫ x, ‖T x‖ ^ 2 ∂(wMeasure σ) := fun σ ↦ by
      have hmap : wMeasure (forwardStep S η σ) = (wMeasure σ).map T :=
        wMeasure_forwardStep_eq_map hH_quad hS_meas η σ
      have hnorm_meas : AEStronglyMeasurable (fun x : EucSpace d ↦ ‖x‖ ^ 2)
          ((wMeasure σ).map T) :=
        (by fun_prop : Continuous fun x : EucSpace d ↦ ‖x‖ ^ 2).aestronglyMeasurable
      rw [wSecondMoment_def, hmap, integral_map hT_cont.measurable.aemeasurable hnorm_meas]
    simp_rw [hm2_eq]
    exact ((continuous_integral_of_hasQuadraticGrowth hψ_cont hψ_quad).tendsto μ_star).comp htend

/-- Subsequential Wasserstein convergence of the forward iterates $\nu_{\varphi(k)} \to
(I + \eta S)_\# \mu^*$ along a semi FB Euler sequence when $H \in C^1(\mathbb{R}^d)$. -/
theorem tendsto_nu_subseq_of_tendsto {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀) (hH : ContDiff ℝ 1 H)
    {S : EucSpace d → EucSpace d} (η : ℝ) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) {φ : ℕ → ℕ} {μ_star : WSpace d}
    (htend : Tendsto (fun k ↦ μ (φ k)) atTop (𝓝 μ_star)) :
    Tendsto (fun k ↦ ν (φ k)) atTop (𝓝 (forwardStep S η μ_star)) := by
  have hS_sub : IsSubgradSelector H S := (isSemiFBEulerSeq_iff.1 hseq).1
  have hS_meas : IsMeasurableSelector H S :=
    isMeasurableSelector_of_contDiff_isSubgradSelector hH hS_sub
  have hν_eq : (fun k ↦ ν (φ k)) = fun k ↦ forwardStep S η (μ (φ k)) := by
    ext1 k
    exact (forwardStep_eq_of_isSemiFBEulerSeq hS_meas hseq (φ k)).symm
  rw [hν_eq]
  exact tendsto_forwardStep_of_tendsto hH h.quadGrowth_H hS_sub η htend

/-! ### Section 3: Uniform second-moment and $L^2$ subgradient bounds -/

/-- Relative compactness of $\{\mu_n\}$ in $\mathcal{P}_2(\mathbb{R}^d)$ implies uniform boundedness
of second moments $\sup_n \mathfrak{m}_2(\mu_n) < +\infty$ (`plain.tex`, lines 1160–1177). -/
theorem bddAbove_wSecondMoment_mu_of_isCompact_closure {d : ℕ} {μ : ℕ → WSpace d}
    (hcompact : IsCompact (closure (Set.range μ))) :
    BddAbove (Set.range fun n ↦ wSecondMoment (μ n)) := by
  obtain ⟨M, hM⟩ := hcompact.bddAbove_image continuous_wSecondMoment.continuousOn
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hM (Set.mem_image_of_mem _ (subset_closure (Set.mem_range_self n)))

/-- Uniform boundedness of second moments $\sup_n \mathfrak{m}_2(\nu_n) < +\infty$ along a
relatively compact semi FB Euler sequence (`plain.tex`, lines 1177–1189). -/
theorem bddAbove_wSecondMoment_nu_of_isCompact_closure {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) (η : ℝ)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν)
    (hcompact : IsCompact (closure (Set.range μ))) :
    BddAbove (Set.range fun n ↦ wSecondMoment (ν n)) := by
  obtain ⟨M_μ, hM_μ⟩ := bddAbove_wSecondMoment_mu_of_isCompact_closure hcompact
  have hS_sub : IsSubgradSelector H S := (isMeasurableSelector_iff.1 hS).1
  obtain ⟨a, ha, hquad⟩ :=
    hasQuadraticGrowth_iff.1 (hasQuadraticGrowth_norm_sq_id_add_smul h.quadGrowth_H hS_sub η)
  refine ⟨a * (M_μ + 1), ?_⟩
  rintro _ ⟨n, rfl⟩
  have hm_eq : wSecondMoment (ν n) = ∫ x, ‖x + η • S x‖ ^ 2 ∂(wMeasure (μ n)) := by
    let T : EucSpace d → EucSpace d := fun x ↦ x + η • S x
    have hT_meas : Measurable T :=
      measurable_id.add ((isMeasurableSelector_iff.1 hS).2.const_smul η)
    have hmap : wMeasure (ν n) = (wMeasure (μ n)).map T := by
      rw [← forwardStep_eq_of_isSemiFBEulerSeq hS hseq n]
      exact wMeasure_forwardStep_eq_map h.quadGrowth_H hS η (μ n)
    rw [wSecondMoment_def, hmap, integral_map hT_meas.aemeasurable (by fun_prop)]
  have hL2 := memLp_id_add_smul_of_isMeasurableSelector h.quadGrowth_H hS η (μ n)
  have hint_lhs : Integrable (fun x : EucSpace d ↦ ‖x + η • S x‖ ^ 2) (wMeasure (μ n)) :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
  have hint_rhs : Integrable (fun x : EucSpace d ↦ a * (‖x‖ ^ 2 + 1)) (wMeasure (μ n)) :=
    ((integrable_norm_sq_wMeasure (μ n)).add (integrable_const (1 : ℝ))).const_mul a
  have hm_le : ∫ x, ‖x + η • S x‖ ^ 2 ∂(wMeasure (μ n)) ≤ a * (wSecondMoment (μ n) + 1) := by
    calc ∫ x, ‖x + η • S x‖ ^ 2 ∂(wMeasure (μ n))
        ≤ ∫ x, a * (‖x‖ ^ 2 + 1) ∂(wMeasure (μ n)) :=
          integral_mono hint_lhs hint_rhs fun x ↦ by
            have hx := hquad x
            rwa [abs_of_nonneg (sq_nonneg ‖x + η • S x‖)] at hx
      _ = a * (wSecondMoment (μ n) + 1) := by
          rw [integral_const_mul, integral_add (integrable_norm_sq_wMeasure (μ n))
            (integrable_const (1 : ℝ)), integral_const, probReal_univ, smul_eq_mul, mul_one,
            ← wSecondMoment_def]
  have hμn_le : wSecondMoment (μ n) ≤ M_μ := hM_μ (Set.mem_range_self n)
  change wSecondMoment (ν n) ≤ a * (M_μ + 1)
  rw [hm_eq]
  exact hm_le.trans (mul_le_mul_of_nonneg_left (by linarith) ha.le)

/-- Uniform $L^2(\mu_{n+1})$ bound on the backward subgradients
$\eta^{-1}(T_{\mu_{n+1}}^{\nu_{n+1}} - I) \in \partial_S(\mathscr{H} + \mathcal{E}_G)(\mu_{n+1})$
under relative compactness of $\{\mu_n\}$ and $\sup_n \mathscr{H}(\nu_n) < +\infty$ (`eq:boundedT`,
`plain.tex`, lines 1153–1200). -/
theorem bddAbove_norm_jko_subgrad_iterates {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) {η : ℝ}
    (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hcompact : IsCompact (closure (Set.range μ))) (hℋ_bdd : ⨆ n, ℋ (ν n) < ⊤) :
    BddAbove (Set.range fun n ↦
      ‖(memLp_smul_optimalTransportMap_sub_id
          ((isAbsCont_iterates h hS hη hseq hμ₀).1 (n + 1)) η⁻¹).toLp
        (fun x ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) x - x))‖) := by
  have hμ_abs : ∀ n, IsAbsCont (μ n) := (isAbsCont_iterates h hS hη hseq hμ₀).1
  obtain ⟨M_μ, hM_μ⟩ := bddAbove_wSecondMoment_mu_of_isCompact_closure hcompact
  obtain ⟨M_ν, hM_ν⟩ := bddAbove_wSecondMoment_nu_of_isCompact_closure h hS η hseq hcompact
  obtain ⟨a_G, ha_G, hG_quad⟩ := hasQuadraticGrowth_iff.1 h.quadGrowth_G
  obtain ⟨a_H, ha_H, hH_quad⟩ := hasQuadraticGrowth_iff.1 h.quadGrowth_H
  obtain ⟨m, hm⟩ := h.bddBelow_objective
  have hℋ_bot := (isProperFunctional_iff.1 h.proper_reg).1
  obtain ⟨C_ℋ, hC_ℋ⟩ := (iSup_lt_top_iff_exists_coe_le (fun n ↦ hℋ_bot (ν n))).1 hℋ_bdd
  have hG_bd : ∀ n, |∫ x, G x ∂(wMeasure (ν n))| ≤ a_G * (M_ν + 1) := fun n ↦ by
    have hint_rhs : Integrable (fun x : EucSpace d ↦ a_G * (‖x‖ ^ 2 + 1)) (wMeasure (ν n)) :=
      ((integrable_norm_sq_wMeasure (ν n)).add (integrable_const (1 : ℝ))).const_mul a_G
    calc |∫ x, G x ∂(wMeasure (ν n))|
        ≤ ∫ x, |G x| ∂(wMeasure (ν n)) := abs_integral_le_integral_abs
      _ ≤ ∫ x, a_G * (‖x‖ ^ 2 + 1) ∂(wMeasure (ν n)) :=
          integral_mono (h.integrable_G (ν n)).abs hint_rhs hG_quad
      _ = a_G * (wSecondMoment (ν n) + 1) := by
          rw [integral_const_mul, integral_add (integrable_norm_sq_wMeasure (ν n))
            (integrable_const (1 : ℝ)), integral_const, probReal_univ, smul_eq_mul, mul_one,
            ← wSecondMoment_def]
      _ ≤ a_G * (M_ν + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hM_ν (Set.mem_range_self n)]) ha_G.le
  have hH_bd : ∀ n, |∫ x, H x ∂(wMeasure (μ (n + 1)))| ≤ a_H * (M_μ + 1) := fun n ↦ by
    have hint_rhs : Integrable (fun x : EucSpace d ↦ a_H * (‖x‖ ^ 2 + 1))
        (wMeasure (μ (n + 1))) :=
      ((integrable_norm_sq_wMeasure (μ (n + 1))).add (integrable_const (1 : ℝ))).const_mul a_H
    calc |∫ x, H x ∂(wMeasure (μ (n + 1)))|
        ≤ ∫ x, |H x| ∂(wMeasure (μ (n + 1))) := abs_integral_le_integral_abs
      _ ≤ ∫ x, a_H * (‖x‖ ^ 2 + 1) ∂(wMeasure (μ (n + 1))) :=
          integral_mono (h.integrable_H (μ (n + 1))).abs hint_rhs hH_quad
      _ = a_H * (wSecondMoment (μ (n + 1)) + 1) := by
          rw [integral_const_mul, integral_add (integrable_norm_sq_wMeasure (μ (n + 1)))
            (integrable_const (1 : ℝ)), integral_const, probReal_univ, smul_eq_mul, mul_one,
            ← wSecondMoment_def]
      _ ≤ a_H * (M_μ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hM_μ (Set.mem_range_self (n + 1))]) ha_H.le
  let 𝒢 : WSpace d → EReal := fun σ ↦ potentialFunctional G σ + ℋ σ
  let K : ℝ := (a_G * (M_ν + 1) + C_ℋ) - (m - a_H * (M_μ + 1))
  refine ⟨max 1 (K / η), ?_⟩
  rintro _ ⟨n, rfl⟩
  set hL2 := memLp_smul_optimalTransportMap_sub_id (hμ_abs (n + 1)) η⁻¹
  set ξ_n := hL2.toLp (fun x ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) x - x))
  have hξ_mem : ξ_n ∈ strongFrechetSubdiff 𝒢 (μ (n + 1)) :=
    jko_optimalTransportMap_mem_strongFrechetSubdiff hη.1 h.isProperFunctional_potential_add_reg
      ((isSemiFBEulerSeq_iff.1 hseq).2.2 n) (hμ_abs (n + 1))
  have hν_dom : ν n ∈ effDom 𝒢 := by
    rw [show effDom 𝒢 = effDom ℋ from h.effDom_potential_add_reg_eq, mem_effDom_iff]
    exact (hC_ℋ n).trans_lt (EReal.coe_lt_top C_ℋ)
  have hineq := generalizedGeodesic_subgradient_ineq_toReal h.isProperFunctional_potential_add_reg
    h.genGeoConvex_potential_add_reg (hμ_abs (n + 1)) (μ (n + 1)) hν_dom hξ_mem
  have hlhs : ∫ x, ⟪ξ_n (optimalTransportMap (μ (n + 1)) (μ (n + 1)) x),
      optimalTransportMap (μ (n + 1)) (ν n) x -
        optimalTransportMap (μ (n + 1)) (μ (n + 1)) x⟫ ∂(wMeasure (μ (n + 1))) =
      η * ‖ξ_n‖ ^ 2 := by
    have hsq : ‖ξ_n‖ ^ 2 = ∫ x, ‖ξ_n x‖ ^ 2 ∂(wMeasure (μ (n + 1))) := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      exact real_inner_self_eq_norm_sq (ξ_n x)
    rw [hsq, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(hμ_abs (n + 1)).optimalTransportMap_self_ae_eq_id, hL2.coeFn_toLp] with x
      hx_id hx_ξ
    simp only [id_eq] at hx_id
    rw [hx_id]
    rw [hx_ξ, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hη.1.le), mul_pow]
    field_simp [hη.1.ne']
  have h𝒢_ν : (𝒢 (ν n)).toReal ≤ a_G * (M_ν + 1) + C_ℋ := by
    have hν_top : ℋ (ν n) ≠ ⊤ := ((hC_ℋ n).trans_lt (EReal.coe_lt_top C_ℋ)).ne
    have hℋ_eq : ℋ (ν n) = ((ℋ (ν n)).toReal : EReal) :=
      (EReal.coe_toReal hν_top (hℋ_bot _)).symm
    have h𝒢_eq : 𝒢 (ν n) = ((∫ x, G x ∂(wMeasure (ν n)) + (ℋ (ν n)).toReal : ℝ) : EReal) := by
      dsimp only [𝒢]
      rw [h.potentialFunctional_G_eq (ν n)]
      nth_rw 1 [hℋ_eq]
      rw [← EReal.coe_add]
    have htoReal : (𝒢 (ν n)).toReal = ∫ x, G x ∂(wMeasure (ν n)) + (ℋ (ν n)).toReal := by
      rw [h𝒢_eq, EReal.toReal_coe]
    have hC_le : (ℋ (ν n)).toReal ≤ C_ℋ := by
      have h1 := hC_ℋ n
      rwa [hℋ_eq, EReal.coe_le_coe_iff] at h1
    rw [htoReal]
    linarith [(abs_le.1 (hG_bd n)).2]
  have h𝒢_μ : m - a_H * (M_μ + 1) ≤ (𝒢 (μ (n + 1))).toReal := by
    have hμ_dom : μ (n + 1) ∈ effDom ℋ := (mem_effDom_iterates_succ h hη.1 hseq n).1
    have hμ_top : ℋ (μ (n + 1)) ≠ ⊤ := (mem_effDom_iff.1 hμ_dom).ne
    have hℋ_eq : ℋ (μ (n + 1)) = ((ℋ (μ (n + 1))).toReal : EReal) :=
      (EReal.coe_toReal hμ_top (hℋ_bot _)).symm
    have h𝒢_eq : 𝒢 (μ (n + 1)) =
        ((∫ x, G x ∂(wMeasure (μ (n + 1))) + (ℋ (μ (n + 1))).toReal : ℝ) : EReal) := by
      dsimp only [𝒢]
      rw [h.potentialFunctional_G_eq (μ (n + 1))]
      nth_rw 1 [hℋ_eq]
      rw [← EReal.coe_add]
    have hF_eq : dcObjective G H ℋ (μ (n + 1)) =
        ((∫ x, G x ∂(wMeasure (μ (n + 1))) - ∫ x, H x ∂(wMeasure (μ (n + 1))) +
          (ℋ (μ (n + 1))).toReal : ℝ) : EReal) := by
      rw [h.dcObjective_eq (μ (n + 1))]
      nth_rw 1 [hℋ_eq]
      rw [← EReal.coe_add]
    have hm_le := hm (μ (n + 1))
    rw [hF_eq, EReal.coe_le_coe_iff] at hm_le
    have htoReal : (𝒢 (μ (n + 1))).toReal =
        ∫ x, G x ∂(wMeasure (μ (n + 1))) + (ℋ (μ (n + 1))).toReal := by
      rw [h𝒢_eq, EReal.toReal_coe]
    rw [htoReal]
    linarith [(abs_le.1 (hH_bd n)).1]
  rw [hlhs] at hineq
  have hsq_le : ‖ξ_n‖ ^ 2 ≤ K / η := by
    rw [le_div_iff₀ hη.1, mul_comm]
    dsimp only [K]
    linarith
  by_cases h1 : ‖ξ_n‖ ≤ 1
  · exact h1.trans (le_max_left 1 (K / η))
  · push Not at h1
    have hle_sq : ‖ξ_n‖ ≤ ‖ξ_n‖ ^ 2 := by nlinarith
    exact (hle_sq.trans hsq_le).trans (le_max_right 1 (K / η))

/-! ### Section 4: Graph-plan Wasserstein convergence and weak subgradient convergence -/

private noncomputable def doubleEucIso (d : ℕ) :
    EucSpace (d + d) ≃L[ℝ] EucSpace d × EucSpace d :=
  EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := d) (m := d)

private noncomputable def prodToDoubleEuc (d : ℕ) :
    EucSpace d × EucSpace d → EucSpace (d + d) :=
  (doubleEucIso d).symm

private noncomputable def doubleEucToProd (d : ℕ) :
    EucSpace (d + d) → EucSpace d × EucSpace d :=
  doubleEucIso d

private lemma continuous_prodToDoubleEuc (d : ℕ) : Continuous (prodToDoubleEuc d) :=
  (doubleEucIso d).symm.continuous

private lemma continuous_doubleEucToProd (d : ℕ) : Continuous (doubleEucToProd d) :=
  (doubleEucIso d).continuous

private lemma doubleEucToProd_prodToDoubleEuc {d : ℕ} (z : EucSpace d × EucSpace d) :
    doubleEucToProd d (prodToDoubleEuc d z) = z :=
  (doubleEucIso d).apply_symm_apply z

private lemma prodToDoubleEuc_doubleEucToProd {d : ℕ} (w : EucSpace (d + d)) :
    prodToDoubleEuc d (doubleEucToProd d w) = w :=
  (doubleEucIso d).symm_apply_apply w

private lemma norm_sq_prodToDoubleEuc {d : ℕ} (z : EucSpace d × EucSpace d) :
    ‖prodToDoubleEuc d z‖ ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := by
  let α : Fin d ⊕ Fin d → Type := fun _ ↦ ℝ
  have h1 : prodToDoubleEuc d z =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finSumFinEquiv.symm).symm
        ((PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 α).symm
          ((WithLp.prodContinuousLinearEquiv 2 ℝ (EucSpace d) (EucSpace d)).symm z)) := by
    rfl
  rw [h1, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
    WithLp.prod_norm_sq_eq_of_L2]
  rfl

private lemma norm_sq_doubleEucToProd {d : ℕ} (w : EucSpace (d + d)) :
    ‖(doubleEucToProd d w).1‖ ^ 2 + ‖(doubleEucToProd d w).2‖ ^ 2 = ‖w‖ ^ 2 := by
  have h := norm_sq_prodToDoubleEuc (doubleEucToProd d w)
  rw [prodToDoubleEuc_doubleEucToProd w] at h
  exact h.symm

private noncomputable def prodPlanToWSpace {d : ℕ} {σ τ : WSpace d}
    (γ : ProbabilityMeasure (EucSpace d × EucSpace d))
    (hγ : TauCeti.IsCoupling (γ : Measure (EucSpace d × EucSpace d)) (wMeasure σ) (wMeasure τ)) :
    WSpace (d + d) :=
  TauCeti.WassersteinSpace.mk (γ.map (prodToDoubleEuc d)) <| by
    rw [ProbabilityMeasure.toMeasure_map,
      TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero ENNReal.ofNat_ne_top
        (0 : EucSpace (d + d))]
    have hm : Measurable (fun y : EucSpace (d + d) ↦ edist 0 y ^ (2 : ℝ≥0∞).toReal) :=
      (measurable_edist_right (x := (0 : EucSpace (d + d)))).pow_const _
    rw [lintegral_map hm (continuous_prodToDoubleEuc d).measurable]
    have hpt : (fun z : EucSpace d × EucSpace d ↦
        edist (0 : EucSpace (d + d)) (prodToDoubleEuc d z) ^ (2 : ℝ≥0∞).toReal) ≤
        fun z ↦ ENNReal.ofReal (‖z.1‖ ^ 2) + ENNReal.ofReal (‖z.2‖ ^ 2) := fun z ↦ by
      dsimp only
      rw [ENNReal.toReal_ofNat, edist_dist, dist_zero_left,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
        norm_sq_prodToDoubleEuc, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have hlt : ∫⁻ z, (ENNReal.ofReal (‖z.1‖ ^ 2) + ENNReal.ofReal (‖z.2‖ ^ 2))
        ∂(γ : Measure (EucSpace d × EucSpace d)) < ⊤ := by
      have hm1 : Measurable (fun z : EucSpace d × EucSpace d ↦ ENNReal.ofReal (‖z.1‖ ^ 2)) :=
        by fun_prop
      have hm2 : Measurable (fun z : EucSpace d × EucSpace d ↦ ENNReal.ofReal (‖z.2‖ ^ 2)) :=
        by fun_prop
      rw [lintegral_add_left hm1]
      have h1 : ∫⁻ z, ENNReal.ofReal (‖z.1‖ ^ 2) ∂(γ : Measure (EucSpace d × EucSpace d)) =
          secondMoment (σ : ProbabilityMeasure (EucSpace d)) := by
        rw [secondMoment_def, ← wMeasure_def, ← hγ.measurePreserving_fst.map_eq,
          lintegral_map (by fun_prop) measurable_fst]
      have h2 : ∫⁻ z, ENNReal.ofReal (‖z.2‖ ^ 2) ∂(γ : Measure (EucSpace d × EucSpace d)) =
          secondMoment (τ : ProbabilityMeasure (EucSpace d)) := by
        rw [secondMoment_def, ← wMeasure_def, ← hγ.measurePreserving_snd.map_eq,
          lintegral_map (by fun_prop) measurable_snd]
      rw [h1, h2]
      exact ENNReal.add_lt_top.2
        ⟨(secondMoment_coe_ne_top σ).lt_top, (secondMoment_coe_ne_top τ).lt_top⟩
    exact ((lintegral_mono hpt).trans_lt hlt).ne

private lemma wMeasure_prodPlanToWSpace {d : ℕ} {σ τ : WSpace d}
    (γ : ProbabilityMeasure (EucSpace d × EucSpace d))
    (hγ : TauCeti.IsCoupling (γ : Measure (EucSpace d × EucSpace d)) (wMeasure σ) (wMeasure τ)) :
    wMeasure (prodPlanToWSpace γ hγ) =
      (γ : Measure (EucSpace d × EucSpace d)).map (prodToDoubleEuc d) := by
  unfold prodPlanToWSpace
  rw [wMeasure_mk, ProbabilityMeasure.toMeasure_map]

private lemma wSecondMoment_prodPlanToWSpace {d : ℕ} {σ τ : WSpace d}
    (γ : ProbabilityMeasure (EucSpace d × EucSpace d))
    (hγ : TauCeti.IsCoupling (γ : Measure (EucSpace d × EucSpace d)) (wMeasure σ) (wMeasure τ)) :
    wSecondMoment (prodPlanToWSpace γ hγ) = wSecondMoment σ + wSecondMoment τ := by
  have _ : IsProbabilityMeasure (γ : Measure (EucSpace d × EucSpace d)) := γ.prop
  have ha1 : AEStronglyMeasurable (fun x : EucSpace d ↦ ‖x‖ ^ 2)
      ((γ : Measure (EucSpace d × EucSpace d)).map Prod.fst) :=
    (by fun_prop : Continuous fun x : EucSpace d ↦ ‖x‖ ^ 2).aestronglyMeasurable
  have ha2 : AEStronglyMeasurable (fun x : EucSpace d ↦ ‖x‖ ^ 2)
      ((γ : Measure (EucSpace d × EucSpace d)).map Prod.snd) :=
    (by fun_prop : Continuous fun x : EucSpace d ↦ ‖x‖ ^ 2).aestronglyMeasurable
  have h1 : Integrable (fun z : EucSpace d × EucSpace d ↦ ‖z.1‖ ^ 2)
      (γ : Measure (EucSpace d × EucSpace d)) := by
    refine (integrable_map_measure ha1 measurable_fst.aemeasurable).1 ?_
    rw [hγ.measurePreserving_fst.map_eq]
    exact integrable_norm_sq_wMeasure σ
  have h2 : Integrable (fun z : EucSpace d × EucSpace d ↦ ‖z.2‖ ^ 2)
      (γ : Measure (EucSpace d × EucSpace d)) := by
    refine (integrable_map_measure ha2 measurable_snd.aemeasurable).1 ?_
    rw [hγ.measurePreserving_snd.map_eq]
    exact integrable_norm_sq_wMeasure τ
  rw [wSecondMoment_def, wMeasure_prodPlanToWSpace,
    integral_map (continuous_prodToDoubleEuc d).measurable.aemeasurable (by fun_prop)]
  have hpt : (fun z : EucSpace d × EucSpace d ↦ ‖prodToDoubleEuc d z‖ ^ 2) =
      fun z ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := funext norm_sq_prodToDoubleEuc
  rw [hpt, integral_add h1 h2, wSecondMoment_def, wSecondMoment_def,
    ← hγ.measurePreserving_fst.map_eq, ← hγ.measurePreserving_snd.map_eq,
    integral_map measurable_fst.aemeasurable ha1,
    integral_map measurable_snd.aemeasurable ha2]

private lemma tendsto_prodPlanToWSpace_of_tendsto {d : ℕ}
    {σs τs : ℕ → WSpace d} {σ τ : WSpace d}
    (hσ : Tendsto σs atTop (𝓝 σ)) (hτ : Tendsto τs atTop (𝓝 τ))
    {γs : ℕ → ProbabilityMeasure (EucSpace d × EucSpace d)}
    {γ : ProbabilityMeasure (EucSpace d × EucSpace d)}
    (hγs : ∀ k, TauCeti.IsCoupling (γs k : Measure (EucSpace d × EucSpace d))
      (wMeasure (σs k)) (wMeasure (τs k)))
    (hγ : TauCeti.IsCoupling (γ : Measure (EucSpace d × EucSpace d))
      (wMeasure σ) (wMeasure τ))
    (hγ_tend : Tendsto γs atTop (𝓝 γ)) :
    Tendsto (fun k ↦ prodPlanToWSpace (γs k) (hγs k)) atTop (𝓝 (prodPlanToWSpace γ hγ)) := by
  rw [tendsto_wSpace_iff_convergesNarrowly_and_wSecondMoment]
  refine ⟨?_, ?_⟩
  · rw [convergesNarrowly_iff_tendsto_probabilityMeasure]
    have hcont : Continuous (fun ρ : ProbabilityMeasure (EucSpace d × EucSpace d) ↦
        ρ.map (prodToDoubleEuc d)) :=
      ProbabilityMeasure.continuous_map (continuous_prodToDoubleEuc d)
    have hcoe : (fun k ↦ (prodPlanToWSpace (γs k) (hγs k) :
        ProbabilityMeasure (EucSpace (d + d)))) =
        fun k ↦ (γs k).map (prodToDoubleEuc d) := funext fun k ↦ by
      rw [prodPlanToWSpace, TauCeti.WassersteinSpace.coe_mk]
    have hcoe_lim : (prodPlanToWSpace γ hγ : ProbabilityMeasure (EucSpace (d + d))) =
        γ.map (prodToDoubleEuc d) := by
      rw [prodPlanToWSpace, TauCeti.WassersteinSpace.coe_mk]
    rw [hcoe, hcoe_lim]
    exact (hcont.tendsto γ).comp hγ_tend
  · simp_rw [wSecondMoment_prodPlanToWSpace]
    exact ((continuous_wSecondMoment.tendsto σ).comp hσ).add
      ((continuous_wSecondMoment.tendsto τ).comp hτ)

private lemma hasQuadraticGrowth_prod_inner_bcf {d : ℕ}
    (ζ : BoundedContinuousFunction (EucSpace d) (EucSpace d)) (η : ℝ) :
    HasQuadraticGrowth (fun w : EucSpace (d + d) ↦
      ⟪ζ (doubleEucToProd d w).1,
        η⁻¹ • ((doubleEucToProd d w).2 - (doubleEucToProd d w).1)⟫) := by
  refine hasQuadraticGrowth_iff.2 ⟨‖ζ‖ * |η⁻¹| + 1, by positivity, fun w ↦ ?_⟩
  set z := doubleEucToProd d w
  have hz_sq : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = ‖w‖ ^ 2 := norm_sq_doubleEucToProd w
  have hz1 : ‖z.1‖ ≤ ‖w‖ := by
    have h := Real.sqrt_le_sqrt (show ‖z.1‖ ^ 2 ≤ ‖w‖ ^ 2 by nlinarith [sq_nonneg ‖z.2‖])
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  have hz2 : ‖z.2‖ ≤ ‖w‖ := by
    have h := Real.sqrt_le_sqrt (show ‖z.2‖ ^ 2 ≤ ‖w‖ ^ 2 by nlinarith [sq_nonneg ‖z.1‖])
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  have hcs : |⟪ζ z.1, η⁻¹ • (z.2 - z.1)⟫| ≤ ‖ζ‖ * |η⁻¹| * (2 * ‖w‖) := by
    calc |⟪ζ z.1, η⁻¹ • (z.2 - z.1)⟫|
        ≤ ‖ζ z.1‖ * ‖η⁻¹ • (z.2 - z.1)‖ := abs_real_inner_le_norm _ _
      _ = ‖ζ z.1‖ * (|η⁻¹| * ‖z.2 - z.1‖) := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖ζ‖ * (|η⁻¹| * (‖z.2‖ + ‖z.1‖)) :=
          mul_le_mul (ζ.norm_coe_le_norm z.1)
            (mul_le_mul_of_nonneg_left (norm_sub_le z.2 z.1) (abs_nonneg _))
            (by positivity) (norm_nonneg ζ)
      _ ≤ ‖ζ‖ * (|η⁻¹| * (‖w‖ + ‖w‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (add_le_add hz2 hz1) (abs_nonneg _)) (norm_nonneg ζ)
      _ = ‖ζ‖ * |η⁻¹| * (2 * ‖w‖) := by ring
  have h2w : 2 * ‖w‖ ≤ ‖w‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖w‖ - 1)]
  calc |⟪ζ z.1, η⁻¹ • (z.2 - z.1)⟫|
      ≤ ‖ζ‖ * |η⁻¹| * (2 * ‖w‖) := hcs
    _ ≤ ‖ζ‖ * |η⁻¹| * (‖w‖ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left h2w (by positivity)
    _ ≤ (‖ζ‖ * |η⁻¹| + 1) * (‖w‖ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Subsequential weak convergence of optimal transport displacements (`plain.tex`, lines
1205–1300): if $\sigma_k \to \sigma$ and $\tau_k \to \tau$ in $\mathcal{P}_2(\mathbb{R}^d)$
with $\sigma_k, \sigma \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, then a subsequence of the
graph plans $(I, T_{\sigma_k}^{\tau_k})_\# \sigma_k$ converges in
$\mathcal{P}_2(\mathbb{R}^d \times \mathbb{R}^d)$ to $(I, T_\sigma^\tau)_\# \sigma$, and in
particular $\eta^{-1}(T_{\sigma_{k_i}}^{\tau_{k_i}} - I)$ converges weakly against all bounded
continuous vector fields $\zeta \in C_b(\mathbb{R}^d; \mathbb{R}^d)$ to
$\eta^{-1}(T_\sigma^\tau - I)$. -/
theorem tendsto_integral_inner_bcf_of_tendsto_optimalTransportMap {d : ℕ}
    {σs τs : ℕ → WSpace d} {σ τ : WSpace d}
    (hσs_abs : ∀ k, IsAbsCont (σs k)) (hσ_abs : IsAbsCont σ)
    (hσ_tend : Tendsto σs atTop (𝓝 σ)) (hτ_tend : Tendsto τs atTop (𝓝 τ)) (η : ℝ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ ζ : BoundedContinuousFunction (EucSpace d) (EucSpace d),
        Tendsto (fun k ↦ ∫ x,
          ⟪ζ x, η⁻¹ • (optimalTransportMap (σs (ψ k)) (τs (ψ k)) x - x)⟫
            ∂(wMeasure (σs (ψ k))))
          atTop
          (𝓝 (∫ x, ⟪ζ x, η⁻¹ • (optimalTransportMap σ τ x - x)⟫ ∂(wMeasure σ))) := by
  let cost : EucSpace d × EucSpace d → ℝ≥0∞ := fun z ↦ edist z.1 z.2 ^ (2 : ℝ)
  have hcost_cont : Continuous cost :=
    ENNReal.continuous_rpow_const.comp continuous_edist
  have hcost_eq : ∀ ρ₁ ρ₂ : WSpace d,
      TauCeti.transportCost cost
        ((ρ₁ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
        ((ρ₂ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) =
        edist ρ₁ ρ₂ ^ (2 : ℝ) := fun ρ₁ ρ₂ ↦ by
    have h := TauCeti.wassersteinEDist_rpow_eq_transportCost (p := 2)
      (X := EucSpace d) measurable_edist two_ne_zero ENNReal.ofNat_ne_top
      ((ρ₁ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
      ((ρ₂ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
    simp only [ENNReal.toReal_ofNat] at h
    rw [← h, TauCeti.WassersteinSpace.edist_def]
  have hval_tend : Tendsto
      (fun k ↦ TauCeti.transportCost cost
        ((σs k : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
        ((τs k : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)))
      atTop (𝓝 (TauCeti.transportCost cost
        ((σ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
        ((τ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)))) := by
    simp_rw [hcost_eq]
    exact (ENNReal.continuous_rpow_const.tendsto (edist σ τ)).comp (hσ_tend.edist hτ_tend)
  let πs : ℕ → ProbabilityMeasure (EucSpace d × EucSpace d) := fun k ↦
    ⟨TauCeti.graphPlan (optimalTransportMap (σs k) (τs k)) (wMeasure (σs k)),
      (TauCeti.isCoupling_graphPlan
        ((hσs_abs k).hasLaw_optimalTransportMap (τs k))).isProbabilityMeasure⟩
  have hopt_πs : ∀ k, TauCeti.IsOptimalCoupling cost (πs k).toMeasure
      (wMeasure (σs k)) (wMeasure (τs k)) := fun k ↦ by
    exact ((hσs_abs k).isOptimalCoupling_iff_eq_graphPlan (τs k)).2 rfl
  have hopt_πs' : ∀ k, TauCeti.IsOptimalCoupling cost (πs k).toMeasure
      ((σs k : ProbabilityMeasure (EucSpace d)).toMeasure)
      ((τs k : ProbabilityMeasure (EucSpace d)).toMeasure) := fun k ↦ by
    simpa only [← wMeasure_def] using hopt_πs k
  obtain ⟨π_star, ψ, hψ, hπ_tend, hπ_opt⟩ :=
    TauCeti.exists_isOptimalCoupling_tendsto_of_polishSpace
      (TauCeti.isCostLiminfStable_const hcost_cont.lowerSemicontinuous)
      (le_of_eq hval_tend.limsup_eq)
      (convergesNarrowly_iff_tendsto_probabilityMeasure.1 (Tendsto.convergesNarrowly hσ_tend))
      (convergesNarrowly_iff_tendsto_probabilityMeasure.1 (Tendsto.convergesNarrowly hτ_tend))
      (.of_forall hopt_πs')
  have hπ_opt' : TauCeti.IsOptimalCoupling cost (π_star : Measure (EucSpace d × EucSpace d))
      (wMeasure σ) (wMeasure τ) := by
    simpa only [wMeasure_def] using hπ_opt
  have hπ_eq : (π_star : Measure (EucSpace d × EucSpace d)) =
      TauCeti.graphPlan (optimalTransportMap σ τ) (wMeasure σ) :=
    (hσ_abs.isOptimalCoupling_iff_eq_graphPlan τ).1 hπ_opt'
  have hσ_sub : Tendsto (fun k ↦ σs (ψ k)) atTop (𝓝 σ) := hσ_tend.comp hψ.tendsto_atTop
  have hτ_sub : Tendsto (fun k ↦ τs (ψ k)) atTop (𝓝 τ) := hτ_tend.comp hψ.tendsto_atTop
  have hρ_tend := tendsto_prodPlanToWSpace_of_tendsto hσ_sub hτ_sub
    (fun k ↦ (hopt_πs (ψ k)).toIsCoupling) hπ_opt'.toIsCoupling hπ_tend
  refine ⟨ψ, hψ, fun ζ ↦ ?_⟩
  let fζ : EucSpace (d + d) → ℝ := fun w ↦
    ⟪ζ (doubleEucToProd d w).1,
      η⁻¹ • ((doubleEucToProd d w).2 - (doubleEucToProd d w).1)⟫
  have hf_cont : Continuous fζ := by
    have hc := continuous_doubleEucToProd d
    fun_prop
  have hf_quad : HasQuadraticGrowth fζ := hasQuadraticGrowth_prod_inner_bcf ζ η
  have hint_eq : ∀ (ρ : WSpace d) (_hρ : IsAbsCont ρ) (ρ' : WSpace d)
      (γ : ProbabilityMeasure (EucSpace d × EucSpace d))
      (hγ_coup : TauCeti.IsCoupling (γ : Measure (EucSpace d × EucSpace d))
        (wMeasure ρ) (wMeasure ρ'))
      (hγ_eq : (γ : Measure (EucSpace d × EucSpace d)) =
        TauCeti.graphPlan (optimalTransportMap ρ ρ') (wMeasure ρ)),
      ∫ w, fζ w ∂(wMeasure (prodPlanToWSpace γ hγ_coup)) =
        ∫ x, ⟪ζ x, η⁻¹ • (optimalTransportMap ρ ρ' x - x)⟫ ∂(wMeasure ρ) := by
    intro ρ _hρ ρ' γ hγ_coup hγ_eq
    rw [wMeasure_prodPlanToWSpace,
      integral_map (continuous_prodToDoubleEuc d).measurable.aemeasurable
        hf_cont.aestronglyMeasurable]
    have hcomp : (fun z : EucSpace d × EucSpace d ↦ fζ (prodToDoubleEuc d z)) =
        fun z ↦ ⟪ζ z.1, η⁻¹ • (z.2 - z.1)⟫ := by
      ext z
      dsimp only [fζ]
      rw [doubleEucToProd_prodToDoubleEuc z]
    rw [hcomp, hγ_eq]
    exact TauCeti.integral_graphPlan (measurable_optimalTransportMap ρ ρ').aemeasurable
      (by fun_prop)
  have hseq_eq : (fun k ↦ ∫ x,
      ⟪ζ x, η⁻¹ • (optimalTransportMap (σs (ψ k)) (τs (ψ k)) x - x)⟫
        ∂(wMeasure (σs (ψ k)))) =
      fun k ↦ ∫ w, fζ w
        ∂(wMeasure (prodPlanToWSpace (πs (ψ k)) (hopt_πs (ψ k)).toIsCoupling)) :=
    funext fun k ↦ (hint_eq (σs (ψ k)) (hσs_abs (ψ k)) (τs (ψ k)) (πs (ψ k))
      (hopt_πs (ψ k)).toIsCoupling rfl).symm
  have hlim_eq : ∫ x, ⟪ζ x, η⁻¹ • (optimalTransportMap σ τ x - x)⟫ ∂(wMeasure σ) =
      ∫ w, fζ w ∂(wMeasure (prodPlanToWSpace π_star hπ_opt'.toIsCoupling)) :=
    (hint_eq σ hσ_abs τ π_star hπ_opt'.toIsCoupling hπ_eq).symm
  rw [hseq_eq, hlim_eq]
  exact ((continuous_integral_of_hasQuadraticGrowth hf_cont hf_quad).tendsto _).comp hρ_tend

/-! ### Section 5: Asymptotic subsequential convergence (`thm:asymptoticconvergence`) -/

/-- Subsequential convergence to critical points (`thm:asymptoticconvergence`): under
`MainProblemAssumptions` and $H \in C^1(\mathbb{R}^d)$ (`assum:extra`), if $\{\mu_n\}, \{\nu_n\}$
are produced by semi FB Euler starting from $\mu_0 \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$
with $\eta \in (0, \eta_0)$, $\overline{\{\mu_n\}}$ is Wasserstein-compact,
$\sup_n \mathscr{H}(\nu_n) < +\infty$, and $\mu_{\varphi(k)} \xrightarrow{W_2} \mu^*$ along a
strictly monotone subsequence, then $\mu^* \in \mathrm{dom}(\mathcal{F})$,
$\mu^* \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, and $\mu^*$ is a critical point of
$\mathcal{F}$. -/
theorem asymptotic_convergence_of_tendsto_subseq {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    (hH : ContDiff ℝ 1 H) {S : EucSpace d → EucSpace d} {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hcompact : IsCompact (closure (Set.range μ))) (hℋ_bdd : ⨆ n, ℋ (ν n) < ⊤)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {μ_star : WSpace d}
    (htend : Tendsto (fun k ↦ μ (φ k)) atTop (𝓝 μ_star)) :
    μ_star ∈ effDom (dcObjective G H ℋ) ∧ IsAbsCont μ_star ∧ IsCriticalPoint G H ℋ μ_star := by
  have hS_sub : IsSubgradSelector H S := (isSemiFBEulerSeq_iff.1 hseq).1
  have hS_meas : IsMeasurableSelector H S :=
    isMeasurableSelector_of_contDiff_isSubgradSelector hH hS_sub
  obtain ⟨hdom_star, hμ_star_abs⟩ :=
    mem_effDom_dcObjective_of_tendsto_subseq h hS_meas hη hseq hμ₀ hφ htend
  have hμ_abs : ∀ n, IsAbsCont (μ n) := (isAbsCont_iterates h hS_meas hη hseq hμ₀).1
  have hσ_tend : Tendsto (fun k ↦ μ (φ k + 1)) atTop (𝓝 μ_star) :=
    tendsto_succ_subseq_of_tendsto h hS_meas hη hseq hμ₀ hφ htend
  have hτ_tend : Tendsto (fun k ↦ ν (φ k)) atTop (𝓝 (forwardStep S η μ_star)) :=
    tendsto_nu_subseq_of_tendsto h hH η hseq htend
  obtain ⟨ψ, hψ, hweak_raw⟩ :=
    tendsto_integral_inner_bcf_of_tendsto_optimalTransportMap
      (fun k ↦ hμ_abs (φ k + 1)) hμ_star_abs hσ_tend hτ_tend η
  let α : ℕ → ℕ := fun k ↦ φ (ψ k)
  let σs : ℕ → WSpace d := fun k ↦ μ (α k + 1)
  have hσs_abs : ∀ k, IsAbsCont (σs k) := fun k ↦ hμ_abs (α k + 1)
  have hσs_tend : Tendsto σs atTop (𝓝 μ_star) :=
    tendsto_succ_subseq_of_tendsto h hS_meas hη hseq hμ₀ (hφ.comp hψ)
      (htend.comp hψ.tendsto_atTop)
  let ξs : ∀ k, Lp (EucSpace d) 2 (wMeasure (σs k)) := fun k ↦
    (memLp_smul_optimalTransportMap_sub_id (hσs_abs k) η⁻¹).toLp
      (fun x ↦ η⁻¹ • (optimalTransportMap (σs k) (ν (α k)) x - x))
  let ν_star : WSpace d := forwardStep S η μ_star
  have hξ_mem : ∀ k,
      ξs k ∈ frechetSubdiff (fun σ ↦ ℋ σ + potentialFunctional G σ) (σs k) := fun k ↦ by
    have hfun : (fun σ ↦ ℋ σ + potentialFunctional G σ) =
        fun σ ↦ potentialFunctional G σ + ℋ σ := funext fun σ ↦ add_comm _ _
    rw [hfun]
    exact jko_optimalTransportMap_mem_frechetSubdiff hη.1 h.isProperFunctional_potential_add_reg
      ((isSemiFBEulerSeq_iff.1 hseq).2.2 (α k)) (hσs_abs k)
  obtain ⟨M, hM⟩ := bddAbove_norm_jko_subgrad_iterates h hS_meas hη hseq hμ₀ hcompact hℋ_bdd
  have hξ_bdd : BddAbove (Set.range fun k ↦ ‖ξs k‖) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM (Set.mem_range_self (α k))
  let ξ_lim : Lp (EucSpace d) 2 (wMeasure μ_star) :=
    (memLp_smul_optimalTransportMap_sub_id hμ_star_abs η⁻¹).toLp
      (fun x ↦ η⁻¹ • (optimalTransportMap μ_star ν_star x - x))
  have hweak : ∀ ζ : BoundedContinuousFunction (EucSpace d) (EucSpace d),
      Tendsto (fun k ↦ ∫ x, ⟪ζ x, ξs k x⟫ ∂(wMeasure (σs k))) atTop
        (𝓝 (∫ x, ⟪ζ x, ξ_lim x⟫ ∂(wMeasure μ_star))) := by
    intro ζ
    have hlim := hweak_raw ζ
    have hlhs_eq : (fun k ↦ ∫ x, ⟪ζ x, ξs k x⟫ ∂(wMeasure (σs k))) =
        fun k ↦ ∫ x,
          ⟪ζ x, η⁻¹ • (optimalTransportMap (μ (φ (ψ k) + 1)) (ν (φ (ψ k))) x - x)⟫
            ∂(wMeasure (μ (φ (ψ k) + 1))) := by
      ext k
      refine integral_congr_ae ?_
      filter_upwards [(memLp_smul_optimalTransportMap_sub_id (hσs_abs k) η⁻¹).coeFn_toLp]
        with x hx
      rw [hx]
    have hrhs_eq : ∫ x, ⟪ζ x, ξ_lim x⟫ ∂(wMeasure μ_star) =
        ∫ x, ⟪ζ x, η⁻¹ • (optimalTransportMap μ_star ν_star x - x)⟫ ∂(wMeasure μ_star) := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_smul_optimalTransportMap_sub_id hμ_star_abs η⁻¹).coeFn_toLp]
        with x hx
      rw [hx]
    rw [hlhs_eq, hrhs_eq]
    exact hlim
  have hξ_lim_mem : ξ_lim ∈ frechetSubdiff (fun σ ↦ ℋ σ + potentialFunctional G σ) μ_star :=
    mem_frechetSubdiff_of_tendsto_weak h.isProperFunctional_reg_add_potential
      h.lowerSemicontinuous_reg_add_potential h.isConvexAlongGeodesics_reg_add_potential
      hσs_abs hμ_star_abs hσs_tend hξ_mem hξ_bdd hweak
  have hS_L2 := memLp_two_of_isMeasurableSelector h.quadGrowth_H hS_meas μ_star
  let ξ_S : Lp (EucSpace d) 2 (wMeasure μ_star) := hS_L2.toLp S
  have hξ_eq : ξ_lim = ξ_S := by
    refine Lp.ext (EventuallyEq.trans ?_ hS_L2.coeFn_toLp.symm)
    filter_upwards [(memLp_smul_optimalTransportMap_sub_id hμ_star_abs η⁻¹).coeFn_toLp,
      optimalTransportMap_forwardStep_ae_eq h.quadGrowth_H hS_meas hη.1.le hμ_star_abs]
      with x hx₁ hx₂
    change ξ_lim x = η⁻¹ • (optimalTransportMap μ_star ν_star x - x) at hx₁
    change optimalTransportMap μ_star ν_star x = x + η • S x at hx₂
    rw [hx₁, hx₂, add_sub_cancel_left, inv_smul_smul₀ hη.1.ne']
  have hξS_HG : ξ_S ∈ frechetSubdiff (fun σ ↦ ℋ σ + potentialFunctional G σ) μ_star :=
    hξ_eq ▸ hξ_lim_mem
  have hξS_H : ξ_S ∈ frechetSubdiff (potentialFunctional H) μ_star :=
    mem_frechetSubdiff_potentialFunctional_of_isMeasurableSelector h.quadGrowth_H hS_meas μ_star
  exact ⟨hdom_star, hμ_star_abs, isCriticalPoint_iff.2 ⟨hdom_star, ⟨ξ_S, hξS_HG, hξS_H⟩⟩⟩

/-- Asymptotic subsequential convergence to critical points (`thm:asymptoticconvergence`):
under `MainProblemAssumptions` and $H \in C^1(\mathbb{R}^d)$ (`assum:extra`), let
$\{\mu_n\}, \{\nu_n\}$ be sequences produced by `IsSemiFBEulerSeq G H ℋ S η μ ν` starting from
$\mu_0 \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ with $\eta \in (0, \eta_0)$. If $\{\mu_n\}$
is relatively compact with respect to the Wasserstein topology and
$\sup_{n \in \mathbb{N}} \mathscr{H}(\nu_n) < +\infty$, then every cluster point $\mu^*$ of
$\{\mu_n\}$ belongs to $\mathrm{dom}(\mathcal{F}) \subseteq \mathcal{P}_{2,\mathrm{abs}}$ and
is a critical point of $\mathcal{F}$. -/
theorem asymptotic_convergence {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀) (hH : ContDiff ℝ 1 H)
    {S : EucSpace d → EucSpace d} {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) {μ ν : ℕ → WSpace d}
    (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hcompact : IsCompact (closure (Set.range μ))) (hℋ_bdd : ⨆ n, ℋ (ν n) < ⊤)
    {μ_star : WSpace d} (hcluster : MapClusterPt μ_star atTop μ) :
    μ_star ∈ effDom (dcObjective G H ℋ) ∧ IsAbsCont μ_star ∧ IsCriticalPoint G H ℋ μ_star := by
  obtain ⟨φ, hφ, htend⟩ := mapClusterPt_wSpace_iff_exists_strictMono_tendsto.1 hcluster
  exact asymptotic_convergence_of_tendsto_subseq h hH hη hseq hμ₀ hcompact hℋ_bdd hφ htend

end Papers.arxiv_2406_00502
