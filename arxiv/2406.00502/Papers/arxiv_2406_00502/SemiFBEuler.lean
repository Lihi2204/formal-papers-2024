module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phuc Hau Luu, Hanlin Yu, Bernardo
   Williams, Petrus Mikkola, Marcelo Hartmann, Kai Puolamäki, Arto Klami,
   "Non-geodesically-convex optimization in the Wasserstein space", arXiv:2406.00502v3,
   https://arxiv.org/abs/2406.00502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00502.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2406_00502.ConvexTransport
import Papers.arxiv_2406_00502.SubdiffCalculus
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.GeneralizedGeodesic.Stability

/-!
# Semi Forward-Backward Euler Scheme, Variational Subgradient Inequalities, and Descent Lemma

This module establishes well-definedness, uniqueness, subgradient optimality, and energy descent
for the semi Forward-Backward (FB) Euler discretization of difference-of-convex optimization
problems in the quadratic Wasserstein space $\mathcal{P}_2(\mathbb{R}^d)$:

1. **Generalized geodesic convexity of sums and JKO uniqueness**: closure of
   `IsConvexAlongGeneralizedGeodesics` under addition of functionals bounded below away from
   $-\infty$, implying subsingleton uniqueness of the backward JKO step anchored at any law in
   $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$.
2. **Strong Fréchet subgradient of JKO minimizers**: coupling-pushforward proof of
   Ambrosio–Gigli–Savaré Lemma 10.1.2 showing $\eta^{-1}(T_{\mu_{\mathrm{next}}}^\nu - I) \in
   \partial_S \varphi(\mu_{\mathrm{next}})$ for $\mu_{\mathrm{next}} \in \mathrm{JKO}_{\eta
   \varphi}(\nu) \cap \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$.
3. **Subgradient inequality along generalized geodesics**: global variational inequality
   $\mathcal{G}(\mu) + \int \langle \xi \circ T_\nu^\mu, T_\nu^\pi - T_\nu^\mu \rangle\,d\nu \le
   \mathcal{G}(\pi)$ for strong Fréchet subgradients of proper functionals convex along generalized
   geodesics.
4. **Semi FB Euler existence, regularity, descent lemma, and square-summable displacements**:
   existence of semi FB Euler sequences from any $\mu_0 \in \mathcal{P}_2(\mathbb{R}^d)$,
   preservation of $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, the exact generalized-geodesic
   descent inequality (`lem:descent`), and $\sum_n W_2^2(\mu_n, \mu_{n+1}) < +\infty$.
5. **Uniqueness of subgradient selectors under $C^1$ smoothness**: identification $S = \nabla H$
   and automatic Borel measurability whenever $H \in C^1(\mathbb{R}^d)$.

## Main declarations

* `Papers.«arxiv-2406.00502».isConvexAlongGeneralizedGeodesics_add`,
  `Papers.«arxiv-2406.00502».subsingleton_jko_of_genGeoConvex`,
  `Papers.«arxiv-2406.00502».jkoStep_eq_of_mem_jko`
* `Papers.«arxiv-2406.00502».jko_optimalTransportMap_mem_strongFrechetSubdiff`,
  `Papers.«arxiv-2406.00502».jko_optimalTransportMap_mem_frechetSubdiff`
* `Papers.«arxiv-2406.00502».generalizedGeodesic_subgradient_ineq`,
  `Papers.«arxiv-2406.00502».generalizedGeodesic_subgradient_ineq_toReal`
* `Papers.«arxiv-2406.00502».exists_isSemiFBEulerSeq`,
  `Papers.«arxiv-2406.00502».isAbsCont_iterates`,
  `Papers.«arxiv-2406.00502».descent_lemma`,
  `Papers.«arxiv-2406.00502».dist_sq_iterates_le_step_integral`,
  `Papers.«arxiv-2406.00502».summable_step_integral`,
  `Papers.«arxiv-2406.00502».summable_dist_sq`
* `Papers.«arxiv-2406.00502».eq_gradient_of_contDiff_isSubgradSelector`,
  `Papers.«arxiv-2406.00502».isMeasurableSelector_of_contDiff_isSubgradSelector`

## Source correspondence

* `arXiv:2406.00502v3` (`plain.tex`, Section 3.2, Section 4.1, Appendix A, and Appendix B.1–B.2):
  `plain.tex` lines 340–362, `\label{lem:descent}`, `\label{assum:extra}`,
  `\label{lem:generalgeoineq}`, `\label{subsect:prooflemdescent}` (`\label{eq:Tmunnu}`,
  `\label{eq:Tmun1nu}`, `\label{eq:secondinequality}`), `\label{eq:TTcompose}`,
  `\label{eq:TTTopt}`, `\label{eq:finitesum}`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_00502

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction Gradient RealInnerProductSpace

/-! ### Section 1: Generalized geodesic convexity of sums and JKO uniqueness -/

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ :=
  fun h ↦ (EReal.add_eq_bot_iff.1 h).elim ha hb

/-- Closure of `IsConvexAlongGeneralizedGeodesics` under addition of extended-real functionals
never taking the value $-\infty$. -/
theorem isConvexAlongGeneralizedGeodesics_add {d : ℕ} {φ ψ : WSpace d → EReal}
    (hφ_bot : ∀ σ, φ σ ≠ ⊥) (hψ_bot : ∀ σ, ψ σ ≠ ⊥)
    (hφ : IsConvexAlongGeneralizedGeodesics φ) (hψ : IsConvexAlongGeneralizedGeodesics ψ) :
    IsConvexAlongGeneralizedGeodesics (fun σ ↦ φ σ + ψ σ) := by
  have hsum_bot : ∀ σ, φ σ + ψ σ ≠ ⊥ := fun σ ↦ ereal_add_ne_bot (hφ_bot σ) (hψ_bot σ)
  rw [isConvexAlongGeneralizedGeodesics_iff_forall_tauCeti hsum_bot]
  intro ν hν
  have h1 := (isConvexAlongGeneralizedGeodesics_iff_forall_tauCeti hφ_bot).1 hφ ν hν
  have h2 := (isConvexAlongGeneralizedGeodesics_iff_forall_tauCeti hψ_bot).1 hψ ν hν
  have hfun : (fun σ ↦ φ σ + ψ σ) = φ + ψ := rfl
  rw [hfun]
  simpa only [zero_add] using h1.add h2 hφ_bot hψ_bot

/-- Uniqueness of the JKO minimizer set $\mathrm{JKO}_{\eta \varphi}(\nu)$ for $\eta > 0$ and
$\nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ when $\varphi$ is proper and convex along
generalized geodesics. -/
theorem subsingleton_jko_of_genGeoConvex {d : ℕ} {φ : WSpace d → EReal}
    (hφ_prop : IsProperFunctional φ) (hφ_conv : IsConvexAlongGeneralizedGeodesics φ)
    {η : ℝ} (hη : 0 < η) {ν : WSpace d} (hν : IsAbsCont ν) :
    (jko φ η ν).Subsingleton := by
  obtain ⟨hbot, ⟨σ₀, hσ₀⟩⟩ := isProperFunctional_iff.1 hφ_prop
  have htc : TauCeti.ConvexAlongGeneralizedGeodesics 0 φ ν :=
    (isConvexAlongGeneralizedGeodesics_iff_forall_tauCeti hbot).1 hφ_conv ν hν
  rw [jko_def]
  exact htc.generalizedGeodesicallyConvex.subsingleton_moreauYosidaResolvent
    (Real.toNNReal_pos.2 hη) (by simp) hbot ⟨σ₀, lt_top_iff_ne_top.1 (mem_effDom_iff.1 hσ₀)⟩

/-- Every minimizer $\mu_{\mathrm{next}} \in \mathrm{JKO}_{\eta \varphi}(\nu)$ of a proper
functional $\varphi$ for $\eta > 0$ lies in the effective domain $\mathrm{dom}(\varphi)$. -/
theorem mem_effDom_of_mem_jko {d : ℕ} {φ : WSpace d → EReal} {η : ℝ} (hη : 0 < η)
    (hφ_prop : IsProperFunctional φ) {ν μ_next : WSpace d} (hμ_next : μ_next ∈ jko φ η ν) :
    μ_next ∈ effDom φ := by
  obtain ⟨_, ⟨σ₀, hσ₀⟩⟩ := isProperFunctional_iff.1 hφ_prop
  have hle := (mem_jko_iff_forall_le hη).1 hμ_next σ₀
  have hrhs : φ σ₀ + ((dist ν σ₀ ^ 2 / (2 * η) : ℝ) : EReal) ≠ ⊤ :=
    EReal.add_ne_top (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hσ₀)) (EReal.coe_ne_top _)
  rw [mem_effDom_iff, lt_top_iff_ne_top]
  intro htop
  rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hle
  exact hrhs (top_le_iff.1 hle)

namespace MainProblemAssumptions

variable {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}

/-- Under `MainProblemAssumptions`, $\mathcal{E}_G + \mathscr{H}$ has the same effective domain as
$\mathscr{H}$. -/
theorem effDom_potential_add_reg_eq (h : MainProblemAssumptions G H ℋ η₀) :
    effDom (fun σ ↦ potentialFunctional G σ + ℋ σ) = effDom ℋ := by
  ext σ
  simp only [mem_effDom_iff, h.potentialFunctional_G_eq σ, lt_top_iff_ne_top]
  constructor
  · intro htop hℋ
    exact htop (by rw [hℋ, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)])
  · intro hℋ
    exact EReal.add_ne_top (EReal.coe_ne_top _) hℋ

/-- Under `MainProblemAssumptions`, the backward functional $\mathcal{E}_G + \mathscr{H}$ is
proper. -/
theorem isProperFunctional_potential_add_reg (h : MainProblemAssumptions G H ℋ η₀) :
    IsProperFunctional (fun σ ↦ potentialFunctional G σ + ℋ σ) := by
  obtain ⟨hℋ_bot, hℋ_dom⟩ := isProperFunctional_iff.1 h.proper_reg
  refine isProperFunctional_iff.2 ⟨fun σ ↦ ?_, ?_⟩
  · rw [h.potentialFunctional_G_eq σ]
    exact ereal_add_ne_bot (EReal.coe_ne_bot _) (hℋ_bot σ)
  · rwa [h.effDom_potential_add_reg_eq]

/-- Under `MainProblemAssumptions`, the backward functional $\mathcal{E}_G + \mathscr{H}$ is convex
along generalized geodesics. -/
theorem genGeoConvex_potential_add_reg (h : MainProblemAssumptions G H ℋ η₀) :
    IsConvexAlongGeneralizedGeodesics (fun σ ↦ potentialFunctional G σ + ℋ σ) :=
  isConvexAlongGeneralizedGeodesics_add
    (fun σ ↦ by rw [h.potentialFunctional_G_eq σ]; exact EReal.coe_ne_bot _)
    (isProperFunctional_iff.1 h.proper_reg).1
    (genGeoConvex_potentialFunctional h.convex_G h.quadGrowth_G)
    h.genGeoConvex_reg

/-- Under `MainProblemAssumptions`, $\mathrm{JKO}_{\eta(\mathcal{E}_G + \mathscr{H})}(\nu)$ has at
most one element whenever $\eta > 0$ and $\nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem subsingleton_jko (h : MainProblemAssumptions G H ℋ η₀) {η : ℝ} (hη : 0 < η)
    {ν : WSpace d} (hν : IsAbsCont ν) :
    (jko (fun σ ↦ potentialFunctional G σ + ℋ σ) η ν).Subsingleton :=
  subsingleton_jko_of_genGeoConvex h.isProperFunctional_potential_add_reg
    h.genGeoConvex_potential_add_reg hη hν

end MainProblemAssumptions

/-- Identification `jkoStep G ℋ S η μ = μ_next` when the forward step $\nu = (I + \eta S)_\# \mu$
lies in $\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ and
$\mu_{\mathrm{next}} \in \mathrm{JKO}_{\eta(\mathcal{E}_G + \mathscr{H})}(\nu)$. -/
theorem jkoStep_eq_of_mem_jko_of_isAbsCont {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {S : EucSpace d → EucSpace d} {η : ℝ} (hη : 0 < η) {μ ν μ_next : WSpace d}
    (hν_eq : ν = forwardStep S η μ) (hν_abs : IsAbsCont ν)
    (hμ_next : μ_next ∈ jko (fun σ ↦ potentialFunctional G σ + ℋ σ) η ν) :
    jkoStep G ℋ S η μ = μ_next := by
  subst hν_eq
  exact jkoStep_eq_of_subsingleton hμ_next (h.subsingleton_jko hη hν_abs)

/-- Identification `jkoStep G ℋ S η μ = μ_next` under `MainProblemAssumptions`, a Borel measurable
subgradient selector $S$ of $H$, $\eta \in (0, \eta_0)$, and $\mu \in
\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem jkoStep_eq_of_mem_jko {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) {μ ν μ_next : WSpace d}
    (hμ : IsAbsCont μ) (hν_eq : ν = forwardStep S η μ)
    (hμ_next : μ_next ∈ jko (fun σ ↦ potentialFunctional G σ + ℋ σ) η ν) :
    jkoStep G ℋ S η μ = μ_next :=
  jkoStep_eq_of_mem_jko_of_isAbsCont h hη.1 hν_eq
    (hν_eq ▸ isAbsCont_forwardStep h.quadGrowth_H hS hη.1.le hμ) hμ_next

/-! ### Section 2: Strong Fréchet subgradient of JKO minimizers -/

/-- Square-integrability of the scaled optimal displacement $c (T_\mu^\nu - I)$ under
$\mu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem memLp_smul_optimalTransportMap_sub_id {d : ℕ} {μ ν : WSpace d} (hμ : IsAbsCont μ)
    (c : ℝ) :
    MemLp (fun x ↦ c • (optimalTransportMap μ ν x - x)) 2 (wMeasure μ) :=
  ((hμ.memLp_optimalTransportMap ν).sub (memLp_id_wMeasure μ)).const_smul c

private lemma integrable_inner_of_memLp {d : ℕ} {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {u v : α → EucSpace d} (hu : MemLp u 2 ρ) (hv : MemLp v 2 ρ) :
    Integrable (fun z ↦ ⟪u z, v z⟫) ρ := by
  have hu2 := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hv2 := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  refine (hu2.add hv2).mono' (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (u z) (v z), sq_nonneg (‖u z‖ - ‖v z‖),
    norm_nonneg (u z), norm_nonneg (v z)]

/-- Ambrosio–Gigli–Savaré Lemma 10.1.2 (`eq:Tmun1nu`): for $\eta > 0$, a proper functional
$\varphi$, and an absolutely continuous minimizer $\mu_{\mathrm{next}} \in
\mathrm{JKO}_{\eta \varphi}(\nu) \cap \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, the scaled
displacement $\eta^{-1}(T_{\mu_{\mathrm{next}}}^\nu - I)$ belongs to the strong Fréchet
subdifferential $\partial_S \varphi(\mu_{\mathrm{next}})$. -/
theorem jko_optimalTransportMap_mem_strongFrechetSubdiff {d : ℕ} {φ : WSpace d → EReal}
    {η : ℝ} (hη : 0 < η) (hφ_proper : IsProperFunctional φ) {ν μ_next : WSpace d}
    (hμ_next : μ_next ∈ jko φ η ν) (h_next : IsAbsCont μ_next) :
    (memLp_smul_optimalTransportMap_sub_id h_next η⁻¹).toLp
      (fun x ↦ η⁻¹ • (optimalTransportMap μ_next ν x - x)) ∈ strongFrechetSubdiff φ μ_next := by
  have hbot : φ μ_next ≠ ⊥ := (isProperFunctional_iff.1 hφ_proper).1 μ_next
  have htop : φ μ_next ≠ ⊤ :=
    lt_top_iff_ne_top.1 (mem_effDom_iff.1 (mem_effDom_of_mem_jko hη hφ_proper hμ_next))
  set hL2 := memLp_smul_optimalTransportMap_sub_id h_next η⁻¹
  set ξ := hL2.toLp (fun x ↦ η⁻¹ • (optimalTransportMap μ_next ν x - x))
  rw [mem_strongFrechetSubdiff_iff]
  refine ⟨hbot, htop, fun ε hε ↦ ⟨2 * η * ε, by positivity, fun σ γ hγ hδ ↦ ?_⟩⟩
  by_cases hσ_top : φ σ = ⊤
  · rw [hσ_top]
    exact le_top
  have hσ_bot : φ σ ≠ ⊥ := (isProperFunctional_iff.1 hφ_proper).1 σ
  obtain ⟨r_next, hr_next⟩ : ∃ r_next : ℝ, φ μ_next = r_next :=
    ⟨(φ μ_next).toReal, (EReal.coe_toReal htop hbot).symm⟩
  obtain ⟨r_σ, hr_σ⟩ : ∃ r_σ : ℝ, φ σ = r_σ :=
    ⟨(φ σ).toReal, (EReal.coe_toReal hσ_top hσ_bot).symm⟩
  set T := optimalTransportMap μ_next ν
  have hT_meas : Measurable T := measurable_optimalTransportMap μ_next ν
  let F : EucSpace d × EucSpace d → EucSpace d × EucSpace d := fun z ↦ (T z.1, z.2)
  have hF_meas : Measurable F := (hT_meas.comp measurable_fst).prodMk measurable_snd
  have hγ'_coup : TauCeti.IsCoupling (γ.map F)
      ((ν : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
      ((σ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hF_meas]
      have hcomp : (Prod.fst ∘ F) = (T ∘ Prod.fst) := rfl
      rw [hcomp, ← Measure.map_map hT_meas measurable_fst, ← Measure.fst, hγ.fst_eq,
        ← wMeasure_def, h_next.map_optimalTransportMap ν]
    · rw [Measure.snd, Measure.map_map measurable_snd hF_meas]
      have hcomp : (Prod.snd ∘ F) = Prod.snd := rfl
      rw [hcomp, ← Measure.snd, hγ.snd_eq, wMeasure_def]
  have hdist_νσ : dist ν σ ^ 2 ≤ ∫ z, ‖T z.1 - z.2‖ ^ 2 ∂γ := by
    calc dist ν σ ^ 2
        ≤ ∫ w, ‖w.1 - w.2‖ ^ 2 ∂(γ.map F) := TauCeti.WassersteinSpace.dist_sq_le_integral hγ'_coup
      _ = ∫ z, ‖T z.1 - z.2‖ ^ 2 ∂γ := integral_map hF_meas.aemeasurable (by fun_prop)
  have hfst := hγ.measurePreserving_fst
  have hsnd := hγ.measurePreserving_snd
  have hdist_νμ : dist ν μ_next ^ 2 = ∫ z, ‖T z.1 - z.1‖ ^ 2 ∂γ := by
    have hm : AEStronglyMeasurable (fun x : EucSpace d ↦ ‖x - T x‖ ^ 2)
        (γ.map Prod.fst) :=
      (show Measurable fun x : EucSpace d ↦ ‖x - T x‖ ^ 2 from
        (measurable_id.sub hT_meas).norm.pow_const 2).aestronglyMeasurable
    rw [dist_comm, h_next.dist_sq_eq_integral_optimalTransportMap ν, ← hfst.map_eq,
      integral_map measurable_fst.aemeasurable hm]
    exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [norm_sub_rev])
  have hu_L2 : MemLp (fun z : EucSpace d × EucSpace d ↦ T z.1 - z.1) 2 γ :=
    ((h_next.memLp_optimalTransportMap ν).sub (memLp_id_wMeasure μ_next)).comp_measurePreserving
      hfst
  have hv_L2 : MemLp (fun z : EucSpace d × EucSpace d ↦ z.2 - z.1) 2 γ :=
    ((memLp_id_wMeasure σ).comp_measurePreserving hsnd).sub
      ((memLp_id_wMeasure μ_next).comp_measurePreserving hfst)
  have hu_int : Integrable (fun z : EucSpace d × EucSpace d ↦ ‖T z.1 - z.1‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hu_L2.aestronglyMeasurable).1 hu_L2
  have hv_int : Integrable (fun z : EucSpace d × EucSpace d ↦ ‖z.2 - z.1‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hv_L2.aestronglyMeasurable).1 hv_L2
  have huv_int : Integrable (fun z : EucSpace d × EucSpace d ↦ ⟪T z.1 - z.1, z.2 - z.1⟫) γ :=
    integrable_inner_of_memLp hu_L2 hv_L2
  have hexpand : ∫ z, ‖T z.1 - z.2‖ ^ 2 ∂γ =
      dist ν μ_next ^ 2 - 2 * ∫ z, ⟪T z.1 - z.1, z.2 - z.1⟫ ∂γ + ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ := by
    have hpt : (fun z : EucSpace d × EucSpace d ↦ ‖T z.1 - z.2‖ ^ 2) =
        fun z ↦ (‖T z.1 - z.1‖ ^ 2 - 2 * ⟪T z.1 - z.1, z.2 - z.1⟫) + ‖z.2 - z.1‖ ^ 2 := by
      ext z
      have hsub : T z.1 - z.2 = (T z.1 - z.1) - (z.2 - z.1) := by abel
      rw [hsub, norm_sub_sq_real]
    have h1 := integral_add (hu_int.sub (huv_int.const_mul 2)) hv_int
    have h2 := integral_sub hu_int (huv_int.const_mul 2)
    have h3 : ∫ z, 2 * ⟪T z.1 - z.1, z.2 - z.1⟫ ∂γ =
        2 * ∫ z, ⟪T z.1 - z.1, z.2 - z.1⟫ ∂γ := integral_const_mul _ _
    simp only [Pi.sub_apply] at h1 h2
    rw [hpt, h1, h2, h3, ← hdist_νμ]
  have hξ_int : ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ =
      η⁻¹ * ∫ z, ⟪T z.1 - z.1, z.2 - z.1⟫ ∂γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hfst.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hL2)] with z hz
    change ⟪ξ z.1, z.2 - z.1⟫ = η⁻¹ * ⟪T z.1 - z.1, z.2 - z.1⟫
    rw [hz, real_inner_smul_left]
  have hjko := (mem_jko_iff_forall_le hη).1 hμ_next σ
  rw [hr_next, hr_σ, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hjko
  rw [hr_next, hr_σ, ← EReal.coe_add, EReal.coe_le_coe_iff]
  set D := Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ)
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hD_sq : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ = D ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  have h2η : 0 < 2 * η := by positivity
  have hjko' : r_next + dist ν μ_next ^ 2 / (2 * η) ≤
      r_σ + (dist ν μ_next ^ 2 - 2 * ∫ z, ⟪T z.1 - z.1, z.2 - z.1⟫ ∂γ + D ^ 2) / (2 * η) :=
    hjko.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (hdist_νσ.trans_eq
      (by rw [hexpand, hD_sq])) h2η.le))
  have hdiv_eq :
      (dist ν μ_next ^ 2 - 2 * ∫ z, ⟪T z.1 - z.1, z.2 - z.1⟫ ∂γ + D ^ 2) / (2 * η) =
        dist ν μ_next ^ 2 / (2 * η) - ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ + D ^ 2 / (2 * η) := by
    rw [hξ_int]
    field_simp [hη.ne']
  have hD_bound : D ^ 2 / (2 * η) ≤ ε * D := by
    rw [div_le_iff₀ h2η]
    nlinarith [mul_le_mul_of_nonneg_right hδ.le hD_nn]
  linarith

/-- Fréchet subgradient corollary of `jko_optimalTransportMap_mem_strongFrechetSubdiff`:
$\eta^{-1}(T_{\mu_{\mathrm{next}}}^\nu - I) \in \partial_F^- \varphi(\mu_{\mathrm{next}})$. -/
theorem jko_optimalTransportMap_mem_frechetSubdiff {d : ℕ} {φ : WSpace d → EReal}
    {η : ℝ} (hη : 0 < η) (hφ_proper : IsProperFunctional φ) {ν μ_next : WSpace d}
    (hμ_next : μ_next ∈ jko φ η ν) (h_next : IsAbsCont μ_next) :
    (memLp_smul_optimalTransportMap_sub_id h_next η⁻¹).toLp
      (fun x ↦ η⁻¹ • (optimalTransportMap μ_next ν x - x)) ∈ frechetSubdiff φ μ_next :=
  strongFrechetSubdiff_subset_frechetSubdiff
    (jko_optimalTransportMap_mem_strongFrechetSubdiff hη hφ_proper hμ_next h_next)

/-! ### Section 3: Variational subgradient inequality along generalized geodesics -/

private lemma add_le_of_forall_pos_exists_step {r_μ r_π I D : ℝ} (hD : 0 ≤ D)
    (h : ∀ ε > 0, ∃ s > 0, r_μ + (s * I - ε * (s * D)) ≤ (1 - s) * r_μ + s * r_π) :
    r_μ + I ≤ r_π := by
  have hK : 0 < D + 1 := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨s, hs, hstep⟩ := h (η / (D + 1)) (by positivity)
  have hmul : s * (I - η / (D + 1) * D) ≤ s * (r_π - r_μ) := by nlinarith
  have hdiv : I - η / (D + 1) * D ≤ r_π - r_μ := le_of_mul_le_mul_left hmul hs
  have hηD : η / (D + 1) * D ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hK]
    nlinarith
  linarith

/-- Subgradient inequality along generalized geodesics (`lem:generalgeoineq`, Salim–Korba–Luise
Proposition 2): if $\mathcal{G} : \mathcal{P}_2(\mathbb{R}^d) \to (-\infty, +\infty]$ is proper
and convex along generalized geodesics, $\nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$,
$\mu, \pi \in \mathcal{P}_2(\mathbb{R}^d)$, and $\xi \in \partial_S \mathcal{G}(\mu)$, then
$\mathcal{G}(\mu) + \int \langle \xi \circ T_\nu^\mu, T_\nu^\pi - T_\nu^\mu \rangle\,d\nu \le
\mathcal{G}(\pi)$. -/
theorem generalizedGeodesic_subgradient_ineq {d : ℕ} {𝒢 : WSpace d → EReal}
    (h𝒢_prop : IsProperFunctional 𝒢) (h𝒢_conv : IsConvexAlongGeneralizedGeodesics 𝒢)
    {ν : WSpace d} (hν : IsAbsCont ν) (μ π : WSpace d)
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} (hξ : ξ ∈ strongFrechetSubdiff 𝒢 μ) :
    𝒢 μ + ((∫ x, ⟪ξ (optimalTransportMap ν μ x),
        optimalTransportMap ν π x - optimalTransportMap ν μ x⟫ ∂(wMeasure ν) : ℝ) : EReal) ≤
      𝒢 π := by
  obtain ⟨hμ_bot, hμ_top, hsub⟩ := mem_strongFrechetSubdiff_iff.1 hξ
  obtain ⟨r_μ, hr_μ⟩ : ∃ r_μ : ℝ, 𝒢 μ = r_μ :=
    ⟨(𝒢 μ).toReal, (EReal.coe_toReal hμ_top hμ_bot).symm⟩
  by_cases hπ_top : 𝒢 π = ⊤
  · rw [hπ_top]
    exact le_top
  have hπ_bot : 𝒢 π ≠ ⊥ := (isProperFunctional_iff.1 h𝒢_prop).1 π
  obtain ⟨r_π, hr_π⟩ : ∃ r_π : ℝ, 𝒢 π = r_π :=
    ⟨(𝒢 π).toReal, (EReal.coe_toReal hπ_top hπ_bot).symm⟩
  rw [hr_μ, hr_π, ← EReal.coe_add, EReal.coe_le_coe_iff]
  set T_μ := optimalTransportMap ν μ
  set T_π := optimalTransportMap ν π
  set I := ∫ x, ⟪ξ (T_μ x), T_π x - T_μ x⟫ ∂(wMeasure ν)
  set S_sq := ∫ x, ‖T_π x - T_μ x‖ ^ 2 ∂(wMeasure ν)
  set D := Real.sqrt S_sq
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg S_sq
  have hD1_pos : 0 < D + 1 := by positivity
  refine add_le_of_forall_pos_exists_step hD_nn fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hstep⟩ := hsub ε hε
  set s := min (1 / 2 : ℝ) (δ / (2 * (D + 1)))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
  have ht_mem : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set σ_s := pushforwardWSpace ν (fun x ↦ (1 - s) • T_μ x + (1 - (1 - s)) • T_π x)
    (measurable_smul_optimalTransportMap_add ν μ π (1 - s)).aemeasurable
    (hν.memLp_smul_optimalTransportMap_add μ π (1 - s))
  let Φ : EucSpace d → EucSpace d × EucSpace d :=
    fun x ↦ (T_μ x, (1 - s) • T_μ x + (1 - (1 - s)) • T_π x)
  have hΦ_meas : Measurable Φ :=
    (measurable_optimalTransportMap ν μ).prodMk (measurable_smul_optimalTransportMap_add ν μ π _)
  set γ_s := (wMeasure ν).map Φ
  have hγ_coup : TauCeti.IsCoupling γ_s (wMeasure μ) (wMeasure σ_s) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hΦ_meas]
      exact hν.map_optimalTransportMap μ
    · rw [Measure.snd, Measure.map_map measurable_snd hΦ_meas, wMeasure_pushforwardWSpace]
      rfl
  have hdisp_eq : ∀ x : EucSpace d, (Φ x).2 - (Φ x).1 = s • (T_π x - T_μ x) := fun x ↦ by
    dsimp only [Φ]
    module
  have hnorm_int : ∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ_s = s ^ 2 * S_sq := by
    rw [integral_map hΦ_meas.aemeasurable (by fun_prop)]
    have hpt : (fun x : EucSpace d ↦ ‖(Φ x).2 - (Φ x).1‖ ^ 2) =
        fun x ↦ s ^ 2 * ‖T_π x - T_μ x‖ ^ 2 := by
      ext x
      rw [hdisp_eq x, norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
    rw [hpt, integral_const_mul]
  have hsqrt_eq : Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ_s) = s * D := by
    rw [hnorm_int, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
  have hsqrt_lt : Real.sqrt (∫ z, ‖z.2 - z.1‖ ^ 2 ∂γ_s) < δ := by
    rw [hsqrt_eq]
    have hsD : s * (D + 1) ≤ δ / 2 := by
      calc s * (D + 1) ≤ (δ / (2 * (D + 1))) * (D + 1) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hD1_pos.le
        _ = δ / 2 := by field_simp [hD1_pos.ne']
    linarith
  have hm_inner : AEStronglyMeasurable (fun z : EucSpace d × EucSpace d ↦ ⟪ξ z.1, z.2 - z.1⟫) γ_s :=
    ((Lp.aestronglyMeasurable ξ).comp_measurePreserving hγ_coup.measurePreserving_fst).inner
      (by fun_prop)
  have hinner_int : ∫ z, ⟪ξ z.1, z.2 - z.1⟫ ∂γ_s = s * I := by
    rw [integral_map hΦ_meas.aemeasurable hm_inner]
    have hpt : (fun x : EucSpace d ↦ ⟪ξ (Φ x).1, (Φ x).2 - (Φ x).1⟫) =
        fun x ↦ s * ⟪ξ (T_μ x), T_π x - T_μ x⟫ := by
      ext x
      rw [hdisp_eq x, real_inner_smul_right]
    rw [hpt, integral_const_mul]
  have hlow := hstep σ_s γ_s hγ_coup hsqrt_lt
  rw [hinner_int, hsqrt_eq, hr_μ, ← EReal.coe_add] at hlow
  have hup := (isConvexAlongGeneralizedGeodesics_def 𝒢 ▸ h𝒢_conv) μ π ν hν (1 - s) ht_mem
  change 𝒢 σ_s ≤ ((1 - s : ℝ) : EReal) * 𝒢 μ + ((1 - (1 - s) : ℝ) : EReal) * 𝒢 π at hup
  have h1s : (1 - (1 - s) : ℝ) = s := by ring
  rw [hr_μ, hr_π, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, h1s] at hup
  exact ⟨s, hs_pos, EReal.coe_le_coe_iff.1 (hlow.trans hup)⟩

/-- Real-valued specialization of `generalizedGeodesic_subgradient_ineq` when $\mathcal{G}(\pi) <
+\infty$. -/
theorem generalizedGeodesic_subgradient_ineq_toReal {d : ℕ} {𝒢 : WSpace d → EReal}
    (h𝒢_prop : IsProperFunctional 𝒢) (h𝒢_conv : IsConvexAlongGeneralizedGeodesics 𝒢)
    {ν : WSpace d} (hν : IsAbsCont ν) (μ : WSpace d) {π : WSpace d} (hπ : π ∈ effDom 𝒢)
    {ξ : Lp (EucSpace d) 2 (wMeasure μ)} (hξ : ξ ∈ strongFrechetSubdiff 𝒢 μ) :
    ∫ x, ⟪ξ (optimalTransportMap ν μ x),
        optimalTransportMap ν π x - optimalTransportMap ν μ x⟫ ∂(wMeasure ν) ≤
      (𝒢 π).toReal - (𝒢 μ).toReal := by
  obtain ⟨hμ_bot, hμ_top, -⟩ := mem_strongFrechetSubdiff_iff.1 hξ
  have hπ_bot : 𝒢 π ≠ ⊥ := (isProperFunctional_iff.1 h𝒢_prop).1 π
  have hπ_top : 𝒢 π ≠ ⊤ := lt_top_iff_ne_top.1 (mem_effDom_iff.1 hπ)
  have hineq := generalizedGeodesic_subgradient_ineq h𝒢_prop h𝒢_conv hν μ π hξ
  rw [← EReal.coe_toReal hμ_top hμ_bot, ← EReal.coe_toReal hπ_top hπ_bot,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
  linarith

/-! ### Section 4: Semi FB Euler existence, regularity, descent lemma, and summability -/

/-- Existence of a semi Forward-Backward Euler iterate pair $(\{\mu_n\}, \{\nu_n\})$ starting from
any $\mu_0 \in \mathcal{P}_2(\mathbb{R}^d)$ for $\eta \in (0, \eta_0)$. -/
theorem exists_isSemiFBEulerSeq {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀) (μ₀ : WSpace d) :
    ∃ μ ν : ℕ → WSpace d, μ 0 = μ₀ ∧ IsSemiFBEulerSeq G H ℋ S η μ ν := by
  let μ : ℕ → WSpace d := fun n ↦ Nat.recOn n μ₀ fun _ μ_k ↦ jkoStep G ℋ S η μ_k
  let ν : ℕ → WSpace d := fun n ↦ forwardStep S η (μ n)
  refine ⟨μ, ν, rfl, isSemiFBEulerSeq_iff.2 ⟨(isMeasurableSelector_iff.1 hS).1, fun n ↦ ?_,
    fun n ↦ ?_⟩⟩
  · exact wMeasure_forwardStep_eq_map h.quadGrowth_H hS η (μ n)
  · exact jkoStep_mem_jko (h.jko_nonempty η hη (forwardStep S η (μ n)))

/-- Along any semi FB Euler sequence with a Borel measurable selector $S$, $\nu_n$ coincides with
`forwardStep S η (μ n)` for every $n \in \mathbb{N}$. -/
theorem forwardStep_eq_of_isSemiFBEulerSeq {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {S : EucSpace d → EucSpace d} {η : ℝ} {μ ν : ℕ → WSpace d}
    (hS : IsMeasurableSelector H S) (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (n : ℕ) :
    forwardStep S η (μ n) = ν n :=
  forwardStep_eq_of_wMeasure_eq (isMeasurableSelector_iff.1 hS).2
    ((isSemiFBEulerSeq_iff.1 hseq).2.1 n)

/-- Every backward iterate $\mu_{n+1}$ ($n \ge 0$) of a semi FB Euler sequence with $\eta > 0$
lies in $\mathrm{dom}(\mathscr{H}) = \mathrm{dom}(\mathcal{F}) \subseteq
\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, even without assuming $\mu_0 \in
\mathrm{dom}(\mathcal{F})$. -/
theorem mem_effDom_iterates_succ {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d} {η : ℝ} (hη : 0 < η)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (n : ℕ) :
    μ (n + 1) ∈ effDom ℋ ∧ μ (n + 1) ∈ effDom (dcObjective G H ℋ) ∧ IsAbsCont (μ (n + 1)) := by
  have hmem := mem_effDom_of_mem_jko hη h.isProperFunctional_potential_add_reg
    ((isSemiFBEulerSeq_iff.1 hseq).2.2 n)
  rw [h.effDom_potential_add_reg_eq] at hmem
  have hmem_F : μ (n + 1) ∈ effDom (dcObjective G H ℋ) := h.effDom_dcObjective_eq.symm ▸ hmem
  exact ⟨hmem, hmem_F, h.dom_subset_absCont hmem⟩

/-- Absolute continuity and effective-domain regularity of all semi FB Euler iterates starting from
$\mu_0 \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$ (`plain.tex`, line 345). -/
theorem isAbsCont_iterates {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) :
    (∀ n : ℕ, IsAbsCont (μ n)) ∧ (∀ n : ℕ, IsAbsCont (ν n)) ∧
      (∀ n : ℕ, 1 ≤ n → μ n ∈ effDom (dcObjective G H ℋ)) := by
  have hμ_abs : ∀ n : ℕ, IsAbsCont (μ n) := fun n ↦ by
    cases n with
    | zero => exact hμ₀
    | succ k => exact (mem_effDom_iterates_succ h hη.1 hseq k).2.2
  refine ⟨hμ_abs, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · rw [← forwardStep_eq_of_isSemiFBEulerSeq hS hseq n]
    exact isAbsCont_forwardStep h.quadGrowth_H hS hη.1.le (hμ_abs n)
  · cases n with
    | zero => omega
    | succ k => exact (mem_effDom_iterates_succ h hη.1 hseq k).2.1

/-- Along any semi FB Euler sequence starting from $\mu_0 \in
\mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$, `jkoStep G ℋ S η (μ n) = μ (n + 1)` for all $n$. -/
theorem jkoStep_iterates_eq {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (n : ℕ) :
    jkoStep G ℋ S η (μ n) = μ (n + 1) := by
  obtain ⟨hμ_abs, -, -⟩ := isAbsCont_iterates h hS hη hseq hμ₀
  exact jkoStep_eq_of_mem_jko h hS hη (hμ_abs n)
    (forwardStep_eq_of_isSemiFBEulerSeq hS hseq n).symm ((isSemiFBEulerSeq_iff.1 hseq).2.2 n)

/-- Descent lemma for semi FB Euler (`lem:descent`, `plain.tex` lines 351–355 and 963–1052): for
all $n \in \mathbb{N}$,
$\mathcal{F}(\mu_{n+1}) + \frac{1}{\eta} \int \|T_{\nu_{n+1}}^{\mu_n} -
T_{\nu_{n+1}}^{\mu_{n+1}}\|^2\,d\nu_{n+1} \le \mathcal{F}(\mu_n)$. -/
theorem descent_lemma {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (n : ℕ) :
    dcObjective G H ℋ (μ (n + 1)) +
      (((1 / η) * ∫ x,
        ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
          ∂(wMeasure (ν n)) : ℝ) : EReal) ≤
      dcObjective G H ℋ (μ n) := by
  by_cases hFn_top : dcObjective G H ℋ (μ n) = ⊤
  · rw [hFn_top]
    exact le_top
  obtain ⟨hμ_abs, hν_abs, -⟩ := isAbsCont_iterates h hS hη hseq hμ₀
  have hμn : IsAbsCont (μ n) := hμ_abs n
  have hμn1 : IsAbsCont (μ (n + 1)) := hμ_abs (n + 1)
  have hνn : IsAbsCont (ν n) := hν_abs n
  have hdom_n : μ n ∈ effDom ℋ :=
    h.effDom_dcObjective_eq ▸ mem_effDom_iff.2 (lt_top_iff_ne_top.2 hFn_top)
  have hdom_n1 : μ (n + 1) ∈ effDom ℋ := (mem_effDom_iterates_succ h hη.1 hseq n).1
  have hℋ_bot := (isProperFunctional_iff.1 h.proper_reg).1
  obtain ⟨r_ℋn, hr_ℋn⟩ : ∃ r_ℋn : ℝ, ℋ (μ n) = r_ℋn :=
    ⟨(ℋ (μ n)).toReal,
      (EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hdom_n)) (hℋ_bot _)).symm⟩
  obtain ⟨r_ℋn1, hr_ℋn1⟩ : ∃ r_ℋn1 : ℝ, ℋ (μ (n + 1)) = r_ℋn1 :=
    ⟨(ℋ (μ (n + 1))).toReal,
      (EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hdom_n1)) (hℋ_bot _)).symm⟩
  -- (a) Subgradient inequality on `potentialFunctional H` at `μ n`, target `μ (n + 1)`
  have hH_prop : IsProperFunctional (potentialFunctional H) :=
    isProperFunctional_iff.2 ⟨fun σ ↦ by
      rw [h.potentialFunctional_H_eq σ]; exact EReal.coe_ne_bot _,
      ⟨μ 0, by rw [mem_effDom_iff, h.potentialFunctional_H_eq]; exact EReal.coe_lt_top _⟩⟩
  have hH_conv := genGeoConvex_potentialFunctional h.convex_H h.quadGrowth_H
  set hL2_S := memLp_two_of_isMeasurableSelector h.quadGrowth_H hS (μ n)
  set ξ_H := hL2_S.toLp S
  have hξ_H : ξ_H ∈ strongFrechetSubdiff (potentialFunctional H) (μ n) :=
    mem_strongFrechetSubdiff_potentialFunctional_of_isMeasurableSelector h.quadGrowth_H hS (μ n)
  have hineq_H := generalizedGeodesic_subgradient_ineq hH_prop hH_conv hνn (μ n) (μ (n + 1)) hξ_H
  rw [h.potentialFunctional_H_eq (μ n), h.potentialFunctional_H_eq (μ (n + 1)),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq_H
  set u := optimalTransportMap (ν n) (μ n)
  set v := optimalTransportMap (ν n) (μ (n + 1))
  have hmp_u : MeasurePreserving u (wMeasure (ν n)) (wMeasure (μ n)) :=
    ⟨measurable_optimalTransportMap (ν n) (μ n), hνn.map_optimalTransportMap (μ n)⟩
  have hfwd_ae : optimalTransportMap (μ n) (ν n) =ᵐ[wMeasure (μ n)] fun y ↦ y + η • S y := by
    rw [← forwardStep_eq_of_isSemiFBEulerSeq hS hseq n]
    exact optimalTransportMap_forwardStep_ae_eq h.quadGrowth_H hS hη.1.le hμn
  have hint_H_eq : ∫ x, ⟪ξ_H (u x), v x - u x⟫ ∂(wMeasure (ν n)) =
      (1 / η) * ∫ x, ⟪x - u x, v x - u x⟫ ∂(wMeasure (ν n)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmp_u.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hL2_S),
      hmp_u.quasiMeasurePreserving.ae hfwd_ae,
      hμn.optimalTransportMap_comp_ae_eq_id hνn] with x hx_S hx_fwd hx_inv
    simp only [Function.comp_apply, id_eq] at hx_inv
    have hSu : S (u x) = η⁻¹ • (x - u x) := by
      have h1 : u x + η • S (u x) = x := hx_fwd.symm.trans hx_inv
      have h2 : η • S (u x) = x - u x := eq_sub_of_add_eq' h1
      rw [← h2, inv_smul_smul₀ hη.1.ne']
    change ⟪ξ_H (u x), v x - u x⟫ = 1 / η * ⟪x - u x, v x - u x⟫
    rw [hx_S, hSu, real_inner_smul_left, one_div]
  rw [hint_H_eq] at hineq_H
  -- (b) Subgradient inequality on `potentialFunctional G + ℋ` at `μ (n + 1)`, target `μ n`
  set 𝒢 := fun σ ↦ potentialFunctional G σ + ℋ σ
  set hL2_G := memLp_smul_optimalTransportMap_sub_id hμn1 η⁻¹
  set ξ_G := hL2_G.toLp (fun y ↦ η⁻¹ • (optimalTransportMap (μ (n + 1)) (ν n) y - y))
  have hξ_G : ξ_G ∈ strongFrechetSubdiff 𝒢 (μ (n + 1)) :=
    jko_optimalTransportMap_mem_strongFrechetSubdiff hη.1 h.isProperFunctional_potential_add_reg
      ((isSemiFBEulerSeq_iff.1 hseq).2.2 n) hμn1
  have hineq_G := generalizedGeodesic_subgradient_ineq h.isProperFunctional_potential_add_reg
    h.genGeoConvex_potential_add_reg hνn (μ (n + 1)) (μ n) hξ_G
  change 𝒢 (μ (n + 1)) + ((∫ x, ⟪ξ_G (v x), u x - v x⟫ ∂(wMeasure (ν n)) : ℝ) : EReal) ≤
    𝒢 (μ n) at hineq_G
  have h𝒢_n : 𝒢 (μ n) = ((∫ x, G x ∂(wMeasure (μ n)) + r_ℋn : ℝ) : EReal) := by
    simp only [𝒢, h.potentialFunctional_G_eq (μ n), hr_ℋn, EReal.coe_add]
  have h𝒢_n1 : 𝒢 (μ (n + 1)) = ((∫ x, G x ∂(wMeasure (μ (n + 1))) + r_ℋn1 : ℝ) : EReal) := by
    simp only [𝒢, h.potentialFunctional_G_eq (μ (n + 1)), hr_ℋn1, EReal.coe_add]
  rw [h𝒢_n1, h𝒢_n, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq_G
  have hmp_v : MeasurePreserving v (wMeasure (ν n)) (wMeasure (μ (n + 1))) :=
    ⟨measurable_optimalTransportMap (ν n) (μ (n + 1)), hνn.map_optimalTransportMap (μ (n + 1))⟩
  have hint_G_eq : ∫ x, ⟪ξ_G (v x), u x - v x⟫ ∂(wMeasure (ν n)) =
      (1 / η) * ∫ x, ⟪x - v x, u x - v x⟫ ∂(wMeasure (ν n)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hmp_v.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hL2_G),
      hμn1.optimalTransportMap_comp_ae_eq_id hνn] with x hx_G hx_inv
    simp only [Function.comp_apply, id_eq] at hx_inv
    change ⟪ξ_G (v x), u x - v x⟫ = 1 / η * ⟪x - v x, u x - v x⟫
    rw [hx_G, hx_inv, real_inner_smul_left, one_div]
  rw [hint_G_eq] at hineq_G
  -- (c) Combine both inequalities
  have hu_L2 : MemLp u 2 (wMeasure (ν n)) := hνn.memLp_optimalTransportMap (μ n)
  have hv_L2 : MemLp v 2 (wMeasure (ν n)) := hνn.memLp_optimalTransportMap (μ (n + 1))
  have hid_L2 : MemLp id 2 (wMeasure (ν n)) := memLp_id_wMeasure (ν n)
  have hint1 : Integrable (fun x ↦ ⟪x - u x, v x - u x⟫) (wMeasure (ν n)) :=
    integrable_inner_of_memLp (hid_L2.sub hu_L2) (hv_L2.sub hu_L2)
  have hint2 : Integrable (fun x ↦ ⟪x - v x, u x - v x⟫) (wMeasure (ν n)) :=
    integrable_inner_of_memLp (hid_L2.sub hv_L2) (hu_L2.sub hv_L2)
  have hsum_int : ∫ x, ⟪x - u x, v x - u x⟫ ∂(wMeasure (ν n)) +
      ∫ x, ⟪x - v x, u x - v x⟫ ∂(wMeasure (ν n)) =
      ∫ x, ‖u x - v x‖ ^ 2 ∂(wMeasure (ν n)) := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have h1 : ⟪x - u x, v x - u x⟫ = -⟪x - u x, u x - v x⟫ := by
      rw [← inner_neg_right, neg_sub]
    rw [h1]
    have h2 : -⟪x - u x, u x - v x⟫ + ⟪x - v x, u x - v x⟫ = ⟪u x - v x, u x - v x⟫ := by
      rw [← inner_neg_left, ← inner_add_left]
      congr 1
      abel
    rw [h2, real_inner_self_eq_norm_sq]
  rw [h.dcObjective_eq (μ (n + 1)), h.dcObjective_eq (μ n), hr_ℋn1, hr_ℋn,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hcomb : (1 / η) * ∫ x, ⟪x - u x, v x - u x⟫ ∂(wMeasure (ν n)) +
      (1 / η) * ∫ x, ⟪x - v x, u x - v x⟫ ∂(wMeasure (ν n)) =
      (1 / η) * ∫ x, ‖u x - v x‖ ^ 2 ∂(wMeasure (ν n)) := by
    rw [← mul_add, hsum_int]
  linarith

/-- Monotonicity (non-increasing property) of $\mathcal{F}(\mu_n)$ along semi FB Euler iterates. -/
theorem antitone_dcObjective_iterates {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) :
    Antitone (fun n ↦ dcObjective G H ℋ (μ n)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hnn : (0 : EReal) ≤
      (((1 / η) * ∫ x,
        ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
          ∂(wMeasure (ν n)) : ℝ) : EReal) :=
    EReal.coe_nonneg.2 (mul_nonneg (one_div_nonneg.2 hη.1.le)
      (integral_nonneg fun _ ↦ sq_nonneg _))
  exact (le_add_of_nonneg_right hnn).trans (descent_lemma h hS hη hseq hμ₀ n)

/-- Real-valued single-step descent bound whenever $\mu_n \in \mathrm{dom}(\mathcal{F})$:
$\int \|T_{\nu_{n+1}}^{\mu_n} - T_{\nu_{n+1}}^{\mu_{n+1}}\|^2\,d\nu_{n+1} \le
\eta (\mathcal{F}(\mu_n) - \mathcal{F}(\mu_{n+1}))$. -/
theorem step_integral_le_dcObjective_sub {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    {n : ℕ} (hdom : μ n ∈ effDom (dcObjective G H ℋ)) :
    ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
        ∂(wMeasure (ν n)) ≤
      η * ((dcObjective G H ℋ (μ n)).toReal - (dcObjective G H ℋ (μ (n + 1))).toReal) := by
  have hdom1 := (mem_effDom_iterates_succ h hη.1 hseq n).2.1
  have hdesc := descent_lemma h hS hη hseq hμ₀ n
  rw [← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hdom1)) (h.dcObjective_ne_bot _),
    ← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 hdom)) (h.dcObjective_ne_bot _),
    ← EReal.coe_add, EReal.coe_le_coe_iff, one_div, ← div_eq_inv_mul,
    add_comm, ← le_sub_iff_add_le, div_le_iff₀ hη.1, mul_comm] at hdesc
  exact hdesc

/-- Generalized-geodesic coupling bound $W_2^2(\mu, \pi) \le \int \|T_\nu^\mu - T_\nu^\pi\|^2\,d\nu$
for any anchor $\nu \in \mathcal{P}_{2,\mathrm{abs}}(\mathbb{R}^d)$. -/
theorem IsAbsCont.dist_sq_le_integral_optimalTransportMap_sub {d : ℕ} {ν : WSpace d}
    (hν : IsAbsCont ν) (μ π : WSpace d) :
    dist μ π ^ 2 ≤
      ∫ x, ‖optimalTransportMap ν μ x - optimalTransportMap ν π x‖ ^ 2 ∂(wMeasure ν) := by
  let F : EucSpace d → EucSpace d × EucSpace d :=
    fun x ↦ (optimalTransportMap ν μ x, optimalTransportMap ν π x)
  have hF_meas : Measurable F :=
    (measurable_optimalTransportMap ν μ).prodMk (measurable_optimalTransportMap ν π)
  have hcoup : TauCeti.IsCoupling ((wMeasure ν).map F)
      ((μ : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d))
      ((π : ProbabilityMeasure (EucSpace d)) : Measure (EucSpace d)) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst hF_meas]
      exact (hν.map_optimalTransportMap μ).trans (wMeasure_def μ)
    · rw [Measure.snd, Measure.map_map measurable_snd hF_meas]
      exact (hν.map_optimalTransportMap π).trans (wMeasure_def π)
  exact (TauCeti.WassersteinSpace.dist_sq_le_integral hcoup).trans_eq
    (integral_map hF_meas.aemeasurable (by fun_prop))

/-- Bound $W_2^2(\mu_n, \mu_{n+1}) \le \int \|T_{\nu_{n+1}}^{\mu_n} -
T_{\nu_{n+1}}^{\mu_{n+1}}\|^2\,d\nu_{n+1}$ along semi FB Euler iterates (`eq:TTcompose`,
`eq:TTTopt`, `plain.tex` lines 1066–1075). -/
theorem dist_sq_iterates_le_step_integral {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (n : ℕ) :
    dist (μ n) (μ (n + 1)) ^ 2 ≤
      ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
        ∂(wMeasure (ν n)) :=
  ((isAbsCont_iterates h hS hη hseq hμ₀).2.1 n).dist_sq_le_integral_optimalTransportMap_sub
    (μ n) (μ (n + 1))

private lemma sum_range_le_of_step_le (f g : ℕ → ℝ) (hstep : ∀ k, f k ≤ g k - g (k + 1))
    (N : ℕ) :
    ∑ k ∈ Finset.range N, f k ≤ g 0 - g N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [hstep k]

private lemma sum_range_shift_eq_sum_Icc (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, f (k + 1) = ∑ n ∈ Finset.Icc 1 N, f n := by
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro _ _ _ _ heq
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    exact ⟨n - 1, Finset.mem_range.2 (by omega), by omega⟩

/-- Telescoping bound on $\sum_{n=1}^N \int \|T_{\nu_{n+1}}^{\mu_n} -
T_{\nu_{n+1}}^{\mu_{n+1}}\|^2\,d\nu_{n+1}$ for any real lower bound $m \le \mathcal{F}$, valid
without assuming $\mu_0 \in \mathrm{dom}(\mathcal{F})$. -/
theorem sum_Icc_step_integral_le {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal}
    {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    {m : ℝ} (hm : ∀ σ, (m : EReal) ≤ dcObjective G H ℋ σ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
      ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
        ∂(wMeasure (ν n)) ≤
      η * ((dcObjective G H ℋ (μ 1)).toReal - m) := by
  let stepInt : ℕ → ℝ := fun n ↦
    ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
      ∂(wMeasure (ν n))
  have hdom : ∀ k : ℕ, μ (k + 1) ∈ effDom (dcObjective G H ℋ) :=
    fun k ↦ (mem_effDom_iterates_succ h hη.1 hseq k).2.1
  have hm_N : m ≤ (dcObjective G H ℋ (μ (N + 1))).toReal := by
    have hk := hm (μ (N + 1))
    rwa [← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 (hdom N)))
      (h.dcObjective_ne_bot _), EReal.coe_le_coe_iff] at hk
  change ∑ n ∈ Finset.Icc 1 N, stepInt n ≤ η * ((dcObjective G H ℋ (μ 1)).toReal - m)
  rw [← sum_range_shift_eq_sum_Icc stepInt N]
  have htel := sum_range_le_of_step_le (fun k ↦ stepInt (k + 1))
    (fun k ↦ η * (dcObjective G H ℋ (μ (k + 1))).toReal)
    (fun k ↦ by
      have hs := step_integral_le_dcObjective_sub h hS hη hseq hμ₀ (hdom k)
      dsimp only [stepInt]
      linarith) N
  exact htel.trans (by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hm_N _) hη.1.le)

/-- Telescoping bound from $n = 0$ when $\mu_0 \in \mathrm{dom}(\mathcal{F})$. -/
theorem sum_range_step_integral_le_of_mem_effDom {d : ℕ} {G H : EucSpace d → ℝ}
    {ℋ : WSpace d → EReal} {η₀ : ℝ} (h : MainProblemAssumptions G H ℋ η₀)
    {S : EucSpace d → EucSpace d} (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0))
    (hdom₀ : μ 0 ∈ effDom (dcObjective G H ℋ))
    {m : ℝ} (hm : ∀ σ, (m : EReal) ≤ dcObjective G H ℋ σ) (N : ℕ) :
    ∑ n ∈ Finset.range N,
      ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
        ∂(wMeasure (ν n)) ≤
      η * ((dcObjective G H ℋ (μ 0)).toReal - m) := by
  let stepInt : ℕ → ℝ := fun n ↦
    ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
      ∂(wMeasure (ν n))
  have hdom : ∀ n : ℕ, μ n ∈ effDom (dcObjective G H ℋ) := fun n ↦ by
    cases n with
    | zero => exact hdom₀
    | succ k => exact (mem_effDom_iterates_succ h hη.1 hseq k).2.1
  have hm_N : m ≤ (dcObjective G H ℋ (μ N)).toReal := by
    have hn := hm (μ N)
    rwa [← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_effDom_iff.1 (hdom N)))
      (h.dcObjective_ne_bot _), EReal.coe_le_coe_iff] at hn
  have htel := sum_range_le_of_step_le stepInt
    (fun k ↦ η * (dcObjective G H ℋ (μ k)).toReal)
    (fun k ↦ by
      have hs := step_integral_le_dcObjective_sub h hS hη hseq hμ₀ (hdom k)
      dsimp only [stepInt]
      linarith) N
  exact htel.trans (by
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left hm_N _) hη.1.le)

/-- Summability $\sum_{n=0}^\infty \int \|T_{\nu_{n+1}}^{\mu_n} -
T_{\nu_{n+1}}^{\mu_{n+1}}\|^2\,d\nu_{n+1} < +\infty$ along semi FB Euler iterates (`plain.tex`
line 1380). -/
theorem summable_step_integral {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) :
    Summable (fun n ↦
      ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
        ∂(wMeasure (ν n))) := by
  let stepInt : ℕ → ℝ := fun n ↦
    ∫ x, ‖optimalTransportMap (ν n) (μ n) x - optimalTransportMap (ν n) (μ (n + 1)) x‖ ^ 2
      ∂(wMeasure (ν n))
  change Summable stepInt
  rw [← summable_nat_add_iff 1]
  obtain ⟨m, hm⟩ := h.bddBelow_objective
  refine summable_of_sum_range_le
    (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (c := η * ((dcObjective G H ℋ (μ 1)).toReal - m)) fun N ↦ ?_
  rw [sum_range_shift_eq_sum_Icc stepInt N]
  exact sum_Icc_step_integral_le h hS hη hseq hμ₀ hm N

/-- Summability $\sum_{n=0}^\infty W_2^2(\mu_n, \mu_{n+1}) < +\infty$ of squared consecutive
Wasserstein step distances (`eq:finitesum`, `plain.tex` line 1085). -/
theorem summable_dist_sq {d : ℕ} {G H : EucSpace d → ℝ} {ℋ : WSpace d → EReal} {η₀ : ℝ}
    (h : MainProblemAssumptions G H ℋ η₀) {S : EucSpace d → EucSpace d}
    (hS : IsMeasurableSelector H S) {η : ℝ} (hη : η ∈ Set.Ioo 0 η₀)
    {μ ν : ℕ → WSpace d} (hseq : IsSemiFBEulerSeq G H ℋ S η μ ν) (hμ₀ : IsAbsCont (μ 0)) :
    Summable (fun n ↦ dist (μ n) (μ (n + 1)) ^ 2) :=
  (summable_step_integral h hS hη hseq hμ₀).of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (dist_sq_iterates_le_step_integral h hS hη hseq hμ₀)

/-! ### Section 5: Uniqueness of subgradient selectors under $C^1$ smoothness -/

/-- When $H \in C^1(\mathbb{R}^d)$, any global subgradient selector $S(x) \in \partial H(x)$
coincides pointwise with $\nabla H$ (`assum:extra`, `plain.tex` lines 359–362 and 1089). -/
theorem eq_gradient_of_contDiff_isSubgradSelector {d : ℕ} {H : EucSpace d → ℝ}
    {S : EucSpace d → EucSpace d} (hH : ContDiff ℝ 1 H) (hS : IsSubgradSelector H S) :
    S = gradient H := by
  have hdiff : Differentiable ℝ H := hH.differentiable one_ne_zero
  have hS' := isSubgradSelector_iff.1 hS
  ext x : 1
  have hle : ∀ v : EucSpace d, ⟪S x, v⟫ ≤ ⟪gradient H x, v⟫ := by
    intro v
    have hderiv : HasDerivAt (fun t : ℝ ↦ H (x + t • v)) ⟪gradient H x, v⟫ 0 := by
      have ht : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hp : HasDerivAt (fun t : ℝ ↦ H (x + t • v))
          (fderiv ℝ H (x + (0 : ℝ) • v) v) 0 :=
        (hdiff (x + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 ht
      simp only [zero_smul, add_zero, ← toDual_gradient,
        InnerProductSpace.toDual_apply_apply] at hp
      exact hp
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (H (x + t • v) - H x)) (𝓝[>] 0)
        (𝓝 ⟪gradient H x, v⟫) := by
      have hs := hderiv.tendsto_slope_zero_right
      simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hs
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht
    have hsub := mem_convexSubdiff_iff.1 (hS' x) (x + t • v)
    rw [add_sub_cancel_left, real_inner_smul_right] at hsub
    exact (le_inv_mul_iff₀ ht).2 (by linarith)
  have h0 : ‖S x - gradient H x‖ ^ 2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]
    have h1 := hle (S x - gradient H x)
    have h2 := hle (-(S x - gradient H x))
    rw [inner_neg_right, inner_neg_right] at h2
    linarith
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (sq_eq_zero_iff.1
    (le_antisymm h0 (sq_nonneg _))).le)

/-- Under $H \in C^1(\mathbb{R}^d)$, every subgradient selector $S(x) \in \partial H(x)$ equals
$\nabla H$ and is therefore automatically Borel measurable (`IsMeasurableSelector H S`). -/
theorem isMeasurableSelector_of_contDiff_isSubgradSelector {d : ℕ} {H : EucSpace d → ℝ}
    {S : EucSpace d → EucSpace d} (hH : ContDiff ℝ 1 H) (hS : IsSubgradSelector H S) :
    IsMeasurableSelector H S :=
  isMeasurableSelector_iff.2 ⟨hS,
    (eq_gradient_of_contDiff_isSubgradSelector hH hS).symm ▸ TauCeti.measurable_gradient H⟩

end Papers.arxiv_2406_00502
