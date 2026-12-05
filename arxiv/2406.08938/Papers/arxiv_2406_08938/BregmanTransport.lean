module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clément Bonet, Théo Uscidda, Adam David,
   Pierre-Cyril Aubin-Frankowski, Anna Korba, "Mirror and Preconditioned Gradient Descent in
   Wasserstein Space", arXiv:2406.08938v2, https://arxiv.org/abs/2406.08938v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import Papers.arxiv_2406_08938.BregmanFormulas
public import Papers.arxiv_2406_08938.BregmanL2
public import Papers.arxiv_2406_08938.VariationalDuality
public import Papers.arxiv_2406_08938.WassersteinCalculus
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InteractionEnergy
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.OptimalTransport.Existence.Basic
import TauCeti.MeasureTheory.OptimalTransport.PolarFactorization

/-!
# Bregman Optimal Transport, Pushforward Compatibility, and Mirror Map Invertibility

Optimal transport formulation of Wasserstein Bregman divergences (`eq:optimal_bregman`,
`prop:ot_map`, `rk:related_work_bregman_ot`), the triangular Bregman inequality (`assumption:min`,
`prop:pushforward_compatible`), and invertibility/strong monotonicity of interaction and entropy
mirror maps (`lem:grad_w_invertible`, `lem:grad_h_invertible`). Explicit divergence formulas,
interaction mirror descent, and squared Wasserstein-2 Bregman formulas are re-exported from
`Papers.«arxiv-2406.08938».BregmanFormulas`.

## Main declarations

* `Papers.«arxiv-2406.08938».bregmanOptimalCost`: Bregman optimal transport cost
  $\mathcal{W}_\phi(\nu, \mu)$ (`eq:optimal_bregman`), specialized in
  `bregmanOptimalCost_half_norm_sq` and `bregmanOptimalCost_potentialEnergy`
  (`rk:related_work_bregman_ot`).
* `Papers.«arxiv-2406.08938».exists_unique_bregmanOptimalCoupling`: existence, uniqueness, and
  Brenier representation of the optimal Bregman transport map (`prop:ot_map`).
* `Papers.«arxiv-2406.08938».SatisfiesBregmanTriangle`,
  `Papers.«arxiv-2406.08938».exists_isBregmanTransportMin_of_pushforwardCompatible`,
  `Papers.«arxiv-2406.08938».bregmanOptimalCost_eq_of_isBregmanTransportMin`,
  `Papers.«arxiv-2406.08938».satisfiesBregmanTriangle_of_pushforwardCompatible`: triangular
  inequality and optimal cost equivalence for pushforward-compatible Bregman potentials
  (`assumption:min`, `prop:pushforward_compatible`).
* `Papers.«arxiv-2406.08938».strongMonotoneOn_integral_gradient_sub`,
  `Papers.«arxiv-2406.08938».injective_integral_gradient_sub`,
  `Papers.«arxiv-2406.08938».bijective_integral_gradient_sub`: strong monotonicity, injectivity,
  and bijectivity of $\nabla W \star \mu$ (`lem:grad_w_invertible`).
* `Papers.«arxiv-2406.08938».injective_gradient_log_mul_exp_neg`,
  `Papers.«arxiv-2406.08938».bijective_gradient_log_mul_exp_neg`: injectivity and bijectivity of
  $\nabla \log \rho$ for log-strongly-concave densities (`lem:grad_h_invertible`).

## Source correspondence

Read against `arXiv:2406.08938`:
* `main.tex` (`\label{assumption:min}`, `\label{prop:pushforward_compatible}`, L259–262):
  `bregmanOptimalCost`, `SatisfiesBregmanTriangle`,
  `exists_isBregmanTransportMin_of_pushforwardCompatible`,
  `bregmanOptimalCost_eq_of_isBregmanTransportMin`,
  `satisfiesBregmanTriangle_of_pushforwardCompatible`.
* `appendix/mirror_descent.tex` (`\label{eq:optimal_bregman}`, `\label{prop:ot_map}`,
  `\label{lem:grad_w_invertible}`, `\label{lem:grad_h_invertible}`,
  `\label{rk:related_work_bregman_ot}`, L97–110): `exists_unique_bregmanOptimalCoupling`,
  `strongMonotoneOn_integral_gradient_sub`, `bijective_integral_gradient_sub`,
  `bijective_gradient_log_mul_exp_neg`, `bregmanOptimalCost_half_norm_sq`,
  `bregmanOptimalCost_potentialEnergy`.

## Formalization notes

* `appendix/mirror_descent.tex:26` (`prop:ot_map`): Brenier's theorem yields a proper lower
  semicontinuous convex potential $u : \mathbb{R}^d \to \overline{\mathbb{R}}$ differentiable
  a.e. rather than finite everywhere $u, v : \mathbb{R}^d \to \mathbb{R}$; see
  `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti Topology
open scoped ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2406_08938

section BregmanOptimalTransport

section CostAndBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]

omit [SecondCountableTopology E] in
/-- **Bregman optimal transport cost** (`eq:optimal_bregman`, `main.tex:260`,
`appendix/mirror_descent.tex:16-18`):
`W_φ(ν, μ) = inf_{γ ∈ Π(ν, μ)} (φ ν - φ μ - ∫ ⟪G μ y, x - y⟫ dγ(x, y))`. -/
def bregmanOptimalCost (φ : WassersteinSpace 2 E → ℝ)
    (G : WassersteinSpace 2 E → E → E) (ν μ : WassersteinSpace 2 E) : ℝ :=
  sInf {r : ℝ | ∃ γ : Measure (E × E),
    IsCoupling γ ((ν : ProbabilityMeasure E) : Measure E)
      ((μ : ProbabilityMeasure E) : Measure E) ∧
    r = φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ}

omit [BorelSpace E] [SecondCountableTopology E] in
/-- Definitional formula for `bregmanOptimalCost`. -/
theorem bregmanOptimalCost_def (φ : WassersteinSpace 2 E → ℝ)
    (G : WassersteinSpace 2 E → E → E) (ν μ : WassersteinSpace 2 E) :
    bregmanOptimalCost φ G ν μ =
      sInf {r : ℝ | ∃ γ : Measure (E × E),
        IsCoupling γ ((ν : ProbabilityMeasure E) : Measure E)
          ((μ : ProbabilityMeasure E) : Measure E) ∧
        r = φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ} := rfl

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private lemma memLp_integrable_inner {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ := by
  have hf2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hg2 := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  refine (hf2.add hg2).mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_real_inner_le_norm (f x) (g x), sq_nonneg (‖f x‖ - ‖g x‖)]

private lemma coupling_inner_integrable_and_bound
    {ν μ : WassersteinSpace 2 E} {g : E → E}
    (hg : MemLp g 2 ((μ : ProbabilityMeasure E) : Measure E))
    {γ : Measure (E × E)}
    (hγ : IsCoupling γ ((ν : ProbabilityMeasure E) : Measure E)
      ((μ : ProbabilityMeasure E) : Measure E)) :
    Integrable (fun z : E × E ↦ ⟪g z.2, z.1 - z.2⟫_ℝ) γ ∧
      |∫ z : E × E, ⟪g z.2, z.1 - z.2⟫_ℝ ∂γ| ≤
        ∫ y, ‖g y‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) +
          ∫ x, ‖x‖ ^ 2 ∂((ν : ProbabilityMeasure E) : Measure E) +
          ∫ y, ‖y‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) := by
  have h1 : MemLp (fun z : E × E ↦ z.1) 2 γ :=
    ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_fst
  have h2 : MemLp (fun z : E × E ↦ z.2) 2 γ :=
    μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_snd
  have hg2 : MemLp (fun z : E × E ↦ g z.2) 2 γ :=
    hg.comp_measurePreserving hγ.measurePreserving_snd
  have hdiff : MemLp (fun z : E × E ↦ z.1 - z.2) 2 γ := h1.sub h2
  have hint : Integrable (fun z : E × E ↦ ⟪g z.2, z.1 - z.2⟫_ℝ) γ :=
    memLp_integrable_inner hg2 hdiff
  have hx_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) ((ν : ProbabilityMeasure E) : Measure E) :=
    (memLp_two_iff_integrable_sq_norm ν.hasFiniteMoment.memLp_id.aestronglyMeasurable).1
      ν.hasFiniteMoment.memLp_id
  have hy_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ((μ : ProbabilityMeasure E) : Measure E) :=
    (memLp_two_iff_integrable_sq_norm μ.hasFiniteMoment.memLp_id.aestronglyMeasurable).1
      μ.hasFiniteMoment.memLp_id
  have hg_sq : Integrable (fun y : E ↦ ‖g y‖ ^ 2) ((μ : ProbabilityMeasure E) : Measure E) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have h1_int := hγ.integrable_comp_fst hx_sq
  have h2_int := hγ.integrable_comp_snd hy_sq
  have hg_int := hγ.integrable_comp_snd hg_sq
  have hpt : ∀ z : E × E, |⟪g z.2, z.1 - z.2⟫_ℝ| ≤ ‖g z.2‖ ^ 2 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 :=
    fun z ↦ by
      have hcs := abs_real_inner_le_norm (g z.2) (z.1 - z.2)
      have htri := norm_sub_le z.1 z.2
      nlinarith [norm_nonneg (g z.2), sq_nonneg (‖g z.2‖ - ‖z.1‖), sq_nonneg (‖g z.2‖ - ‖z.2‖),
        sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  have hb := (abs_integral_le_integral_abs (f := fun z : E × E ↦ ⟪g z.2, z.1 - z.2⟫_ℝ)).trans
    (integral_mono_ae hint.abs ((hg_int.add h1_int).add h2_int) (.of_forall hpt))
  dsimp only [Pi.add_apply] at hb
  have hint1 := integral_add (hg_int.add h1_int) h2_int
  have hint2 := integral_add hg_int h1_int
  dsimp only [Pi.add_apply] at hint1 hint2
  rw [hint1, hint2,
    hγ.integral_comp_snd hg_sq.aestronglyMeasurable,
    hγ.integral_comp_fst hx_sq.aestronglyMeasurable,
    hγ.integral_comp_snd hy_sq.aestronglyMeasurable] at hb
  exact ⟨hint, hb⟩

/-- The coupling objective set in `bregmanOptimalCost` is nonempty and bounded below whenever
`G μ ∈ L²(μ)`. -/
theorem bregmanOptimalCost_bddBelow {φ : WassersteinSpace 2 E → ℝ}
    {G : WassersteinSpace 2 E → E → E} {ν μ : WassersteinSpace 2 E}
    (hG : MemLp (G μ) 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    BddBelow {r : ℝ | ∃ γ : Measure (E × E),
      IsCoupling γ ((ν : ProbabilityMeasure E) : Measure E)
        ((μ : ProbabilityMeasure E) : Measure E) ∧
      r = φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ} := by
  let B := ∫ y, ‖G μ y‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) +
    ∫ x, ‖x‖ ^ 2 ∂((ν : ProbabilityMeasure E) : Measure E) +
    ∫ y, ‖y‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E)
  refine ⟨φ ν - φ μ - B, ?_⟩
  rintro r ⟨γ, hγ, rfl⟩
  have hb := (abs_le.1 (coupling_inner_integrable_and_bound hG hγ).2).2
  linarith

/-- For any coupling `γ ∈ Π(ν, μ)`, `bregmanOptimalCost φ G ν μ` is at most the coupling cost. -/
theorem bregmanOptimalCost_le_coupling {φ : WassersteinSpace 2 E → ℝ}
    {G : WassersteinSpace 2 E → E → E} {ν μ : WassersteinSpace 2 E}
    (hG : MemLp (G μ) 2 ((μ : ProbabilityMeasure E) : Measure E))
    {γ : Measure (E × E)}
    (hγ : IsCoupling γ ((ν : ProbabilityMeasure E) : Measure E)
      ((μ : ProbabilityMeasure E) : Measure E)) :
    bregmanOptimalCost φ G ν μ ≤ φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ :=
  csInf_le (bregmanOptimalCost_bddBelow hG) ⟨γ, hγ, rfl⟩

/-- **Upper bound by L² Bregman divergence** (`appendix/mirror_descent.tex:20`): for any maps
`T, S ∈ L²(μ)`, `W_φ(T_# μ, S_# μ) ≤ D_{φ_μ}(T, S)`. -/
theorem bregmanOptimalCost_le_gateauxBregmanDiv [FiniteDimensional ℝ E]
    {φ : WassersteinSpace 2 E → ℝ} {G : WassersteinSpace 2 E → E → E}
    {μ : WassersteinSpace 2 E} {T S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    {gS : Lp E 2 ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E)}
    (hgS : HasTangentWassersteinGradAt (fun ρ ↦ (φ ρ : EReal)) (pushforwardMeasure μ S) gS)
    (hG_ae : (G (pushforwardMeasure μ S) : E → E) =ᵐ[((pushforwardMeasure μ S :
      ProbabilityMeasure E) : Measure E)] (gS : E → E)) :
    bregmanOptimalCost φ G (pushforwardMeasure μ T) (pushforwardMeasure μ S) ≤
      gateauxBregmanDiv (pullbackReal φ μ) T S := by
  have hG_mem : MemLp (G (pushforwardMeasure μ S)) 2
      ((pushforwardMeasure μ S : ProbabilityMeasure E) : Measure E) :=
    (Lp.memLp gS).ae_eq hG_ae.symm
  have hγ := isCoupling_graphPair μ T S
  have hmp := (measurePreserving_mk_pushforward S).quasiMeasurePreserving
  have hgrad_ae :
      (fun x ↦ ⟪G (pushforwardMeasure μ S) (S x), T x - S x⟫_ℝ) =ᵐ[((μ :
        ProbabilityMeasure E) : Measure E)]
      fun x ↦ ⟪gS (S x), T x - S x⟫_ℝ := by
    filter_upwards [hmp.ae_eq_comp hG_ae,
      (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk] with x hx1 hx2
    simp only [Function.comp_apply] at hx1
    rw [← hx2] at hx1; rw [hx1]
  have hint_eq : ∫ z, ⟪G (pushforwardMeasure μ S) z.2, z.1 - z.2⟫_ℝ
      ∂(((μ : ProbabilityMeasure E) : Measure E).map fun x ↦ (T x, S x)) =
      ⟪compLp μ S gS, T - S⟫_ℝ := by
    have hm_pair : AEMeasurable (fun x ↦ (T x, S x)) ((μ : ProbabilityMeasure E) : Measure E) :=
      (Lp.aestronglyMeasurable T).aemeasurable.prodMk (Lp.aestronglyMeasurable S).aemeasurable
    have hm_int : AEStronglyMeasurable
        (fun z : E × E ↦ ⟪G (pushforwardMeasure μ S) z.2, z.1 - z.2⟫_ℝ)
        (((μ : ProbabilityMeasure E) : Measure E).map fun x ↦ (T x, S x)) :=
      (hG_mem.aestronglyMeasurable.comp_measurePreserving hγ.measurePreserving_snd).inner
        (continuous_fst.sub continuous_snd).aestronglyMeasurable
    rw [integral_map hm_pair hm_int, integral_congr_ae hgrad_ae,
      ← (inner_compLp_eq_integral μ S T gS).1]
  calc bregmanOptimalCost φ G (pushforwardMeasure μ T) (pushforwardMeasure μ S)
      ≤ φ (pushforwardMeasure μ T) - φ (pushforwardMeasure μ S) -
          ∫ z, ⟪G (pushforwardMeasure μ S) z.2, z.1 - z.2⟫_ℝ
            ∂(((μ : ProbabilityMeasure E) : Measure E).map fun x ↦ (T x, S x)) :=
        bregmanOptimalCost_le_coupling hG_mem hγ
    _ = pullbackReal φ μ T - pullbackReal φ μ S - ⟪gateauxGrad (pullbackReal φ μ) S, T - S⟫_ℝ := by
        rw [hint_eq, pullbackReal_apply, pullbackReal_apply, gateauxGrad_pullbackReal hgS]
    _ = gateauxBregmanDiv (pullbackReal φ μ) T S := (gateauxBregmanDiv_def _ _ _).symm

end CostAndBounds

section BrenierBregmanOT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

private lemma coupling_bregman_eq_quad_cost
    (φ : WassersteinSpace 2 E → ℝ) {ν μ : WassersteinSpace 2 E} {g : E → E}
    (hg : MemLp g 2 ((μ : ProbabilityMeasure E) : Measure E))
    {γ : Measure (E × E)}
    (hγ : IsCoupling γ ((ν : ProbabilityMeasure E) : Measure E)
      ((μ : ProbabilityMeasure E) : Measure E)) :
    φ ν - φ μ - ∫ z, ⟪g z.2, z.1 - z.2⟫_ℝ ∂γ =
      (φ ν - φ μ -
        (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂((ν : ProbabilityMeasure E) : Measure E) -
        (1 / 2 : ℝ) * ∫ y, ‖g y‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) +
        ∫ y, ⟪g y, y⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E)) +
      (1 / 2 : ℝ) * ∫ z, ‖z.1 - g z.2‖ ^ 2 ∂γ := by
  have hx_mem : MemLp (fun z : E × E ↦ z.1) 2 γ :=
    ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_fst
  have hy_mem : MemLp (fun z : E × E ↦ z.2) 2 γ :=
    μ.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_snd
  have hg_mem : MemLp (fun z : E × E ↦ g z.2) 2 γ :=
    hg.comp_measurePreserving hγ.measurePreserving_snd
  have hx_sq : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hx_mem.aestronglyMeasurable).1 hx_mem
  have hg_sq : Integrable (fun z : E × E ↦ ‖g z.2‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).1 hg_mem
  have hdiff_sq : Integrable (fun z : E × E ↦ ‖z.1 - g z.2‖ ^ 2) γ :=
    (memLp_two_iff_integrable_sq_norm (hx_mem.sub hg_mem).aestronglyMeasurable).1
      (hx_mem.sub hg_mem)
  have hgy_int : Integrable (fun z : E × E ↦ ⟪g z.2, z.2⟫_ℝ) γ :=
    memLp_integrable_inner hg_mem hy_mem
  have hpt : ∀ z : E × E, -⟪g z.2, z.1 - z.2⟫_ℝ =
      -(1 / 2 : ℝ) * ‖z.1‖ ^ 2 - (1 / 2 : ℝ) * ‖g z.2‖ ^ 2 + ⟪g z.2, z.2⟫_ℝ +
        (1 / 2 : ℝ) * ‖z.1 - g z.2‖ ^ 2 := fun z ↦ by
    have hnorm : ‖z.1 - g z.2‖ ^ 2 = ‖z.1‖ ^ 2 - 2 * ⟪z.1, g z.2⟫_ℝ + ‖g z.2‖ ^ 2 :=
      norm_sub_sq_real z.1 (g z.2)
    rw [inner_sub_right, real_inner_comm z.1 (g z.2)]
    linarith [hnorm]
  have hx_sq_ν : Integrable (fun x : E ↦ ‖x‖ ^ 2) ((ν : ProbabilityMeasure E) : Measure E) :=
    (memLp_two_iff_integrable_sq_norm ν.hasFiniteMoment.memLp_id.aestronglyMeasurable).1
      ν.hasFiniteMoment.memLp_id
  have hg_sq_μ : Integrable (fun y : E ↦ ‖g y‖ ^ 2) ((μ : ProbabilityMeasure E) : Measure E) :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).1 hg
  have hgy_μ : Integrable (fun y : E ↦ ⟪g y, y⟫_ℝ) ((μ : ProbabilityMeasure E) : Measure E) :=
    memLp_integrable_inner hg μ.hasFiniteMoment.memLp_id
  have hint_x : ∫ z : E × E, ‖z.1‖ ^ 2 ∂γ =
      ∫ x, ‖x‖ ^ 2 ∂((ν : ProbabilityMeasure E) : Measure E) :=
    hγ.integral_comp_fst hx_sq_ν.aestronglyMeasurable
  have hint_g : ∫ z : E × E, ‖g z.2‖ ^ 2 ∂γ =
      ∫ y, ‖g y‖ ^ 2 ∂((μ : ProbabilityMeasure E) : Measure E) :=
    hγ.integral_comp_snd hg_sq_μ.aestronglyMeasurable
  have hint_gy : ∫ z : E × E, ⟪g z.2, z.2⟫_ℝ ∂γ =
      ∫ y, ⟪g y, y⟫_ℝ ∂((μ : ProbabilityMeasure E) : Measure E) :=
    hγ.integral_comp_snd hgy_μ.aestronglyMeasurable
  have hint_all : ∫ z : E × E, -⟪g z.2, z.1 - z.2⟫_ℝ ∂γ =
      -(1 / 2 : ℝ) * ∫ z : E × E, ‖z.1‖ ^ 2 ∂γ - (1 / 2 : ℝ) * ∫ z : E × E, ‖g z.2‖ ^ 2 ∂γ +
        ∫ z : E × E, ⟪g z.2, z.2⟫_ℝ ∂γ + (1 / 2 : ℝ) * ∫ z : E × E, ‖z.1 - g z.2‖ ^ 2 ∂γ := by
    have ha1 := integral_add
      (((hx_sq.const_mul (-(1 / 2 : ℝ))).sub (hg_sq.const_mul (1 / 2 : ℝ))).add hgy_int)
      (hdiff_sq.const_mul (1 / 2 : ℝ))
    have ha2 := integral_add
      ((hx_sq.const_mul (-(1 / 2 : ℝ))).sub (hg_sq.const_mul (1 / 2 : ℝ))) hgy_int
    have hs1 := integral_sub (hx_sq.const_mul (-(1 / 2 : ℝ))) (hg_sq.const_mul (1 / 2 : ℝ))
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 hs1
    rw [integral_congr_ae (.of_forall hpt), ha1, ha2, hs1,
      integral_const_mul, integral_const_mul, integral_const_mul]
  rw [sub_eq_add_neg, ← integral_neg, hint_all, hint_x, hint_g, hint_gy]; ring

/-- **Existence, uniqueness, and Brenier factorization of Bregman optimal transport maps**
(`prop:ot_map`, `appendix/mirror_descent.tex:26-67`):
When `μ ≪ volume`, `G μ` is a measurable bijection with `G μ ∈ L²(μ)` and `(G μ)_# μ ≪ volume`,
1. There exists a unique optimal coupling `γ*` attaining `bregmanOptimalCost φ G ν μ`, of the form
   `γ* = (T_opt, id)_# μ` with `T_opt = ∇ u ∘ G μ` for a proper l.s.c. convex `u : E → EReal`.
2. When additionally `ν ≪ volume`, `γ* = (id, T̄_opt)_# ν` with `T̄_opt = (G μ)⁻¹ ∘ ∇ v` for a
   proper l.s.c. convex `v : E → EReal`, and `T_opt ∘ T̄_opt = id` `ν`-a.e.,
   `T̄_opt ∘ T_opt = id` `μ`-a.e.
3. `bregmanOptimalCost φ G ν μ` is attained by `T_opt` and (when `ν ≪ volume`) `T̄_opt`. -/
theorem exists_unique_bregmanOptimalCoupling
    (φ : WassersteinSpace 2 E → ℝ) (G : WassersteinSpace 2 E → E → E)
    {μ ν : WassersteinSpace 2 E}
    (hμ : ((μ : ProbabilityMeasure E) : Measure E) ≪ volume)
    (hG_meas : Measurable (G μ))
    (hG_mem : MemLp (G μ) 2 ((μ : ProbabilityMeasure E) : Measure E))
    (hG_bij : Function.Bijective (G μ))
    (hG_ac : (((μ : ProbabilityMeasure E) : Measure E).map (G μ)) ≪ volume) :
    ∃ (u : E → EReal) (T_opt : E → E),
      Convex ℝ {p : E × ℝ | u p.1 ≤ p.2} ∧ LowerSemicontinuous u ∧ (∀ x, u x ≠ ⊥) ∧
      Measurable T_opt ∧ T_opt = (∇ fun z ↦ (u z).toReal) ∘ G μ ∧
      HasLaw T_opt ((ν : ProbabilityMeasure E) : Measure E)
        ((μ : ProbabilityMeasure E) : Measure E) ∧
      (let γ_star := ((μ : ProbabilityMeasure E) : Measure E).map (fun y ↦ (T_opt y, y))
       IsCoupling γ_star ((ν : ProbabilityMeasure E) : Measure E)
         ((μ : ProbabilityMeasure E) : Measure E) ∧
       φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ_star = bregmanOptimalCost φ G ν μ ∧
       (∀ γ : Measure (E × E),
         IsCoupling γ ((ν : ProbabilityMeasure E) : Measure E)
           ((μ : ProbabilityMeasure E) : Measure E) →
         φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ = bregmanOptimalCost φ G ν μ →
         γ = γ_star)) ∧
      (((ν : ProbabilityMeasure E) : Measure E) ≪ volume →
        ∃ (v : E → EReal) (T_bar : E → E),
          Convex ℝ {p : E × ℝ | v p.1 ≤ p.2} ∧ LowerSemicontinuous v ∧ (∀ x, v x ≠ ⊥) ∧
          Measurable T_bar ∧ T_bar = Function.invFun (G μ) ∘ (∇ fun x ↦ (v x).toReal) ∧
          HasLaw T_bar ((μ : ProbabilityMeasure E) : Measure E)
            ((ν : ProbabilityMeasure E) : Measure E) ∧
          ((ν : ProbabilityMeasure E) : Measure E).map (fun x ↦ (x, T_bar x)) =
            ((μ : ProbabilityMeasure E) : Measure E).map (fun y ↦ (T_opt y, y)) ∧
          T_opt ∘ T_bar =ᵐ[((ν : ProbabilityMeasure E) : Measure E)] id ∧
          T_bar ∘ T_opt =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] id) := by
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  let νm := ((ν : ProbabilityMeasure E) : Measure E)
  let G_Lp : Lp E 2 μm := hG_mem.toLp (G μ)
  let ρ : WassersteinSpace 2 E := pushforwardMeasure μ G_Lp
  let ρm := ((ρ : ProbabilityMeasure E) : Measure E)
  have hρm_eq : ρm = μm.map (G μ) := by
    dsimp only [ρm, ρ]
    rw [coe_pushforwardMeasure]
    exact Measure.map_congr hG_mem.coeFn_toLp
  have hG_ac' : ρm ≪ volume := hρm_eq ▸ hG_ac
  have hfin : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)) ρm νm ≠ ∞ :=
    TauCeti.transportCost_norm_sub_sq_div_two_ne_top ρ ν
  obtain ⟨u, hconv, hlsc, hbot, -, hT_ot, hopt_iff, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hG_ac' hfin
  let grad_u : E → E := ∇ fun z ↦ (u z).toReal
  let T_opt : E → E := grad_u ∘ G μ
  have hgrad_u_meas : Measurable grad_u := measurable_gradient _
  have hT_meas : Measurable T_opt := hgrad_u_meas.comp hG_meas
  have hT_law : HasLaw T_opt νm μm :=
    { aemeasurable := hT_meas.aemeasurable
      map_eq := by
        rw [← Measure.map_map hgrad_u_meas hG_meas, ← hρm_eq]; exact hT_ot.toHasLaw.map_eq }
  let γ_star : Measure (E × E) := μm.map (fun y ↦ (T_opt y, y))
  have hγ_star : IsCoupling γ_star νm μm :=
    isCoupling_map_prodMk_of_aemeasurable hT_meas.aemeasurable aemeasurable_id
      hT_law.map_eq Measure.map_id
  let Φ : E × E → E × E := fun z ↦ (z.1, G μ z.2)
  have hΦ_meas : Measurable Φ := measurable_fst.prodMk (hG_meas.comp measurable_snd)
  have hΦ_inj : Function.Injective Φ := fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ by
    simp only [Φ, Prod.mk.injEq] at h
    exact Prod.ext h.1 (hG_bij.1 h.2)
  have hstar_push : γ_star.map Φ = (graphPlan grad_u ρm).map Prod.swap := by
    have hm1 : Measurable (fun y : E ↦ (T_opt y, y)) := hT_meas.prodMk measurable_id
    have hm2 : Measurable (fun z : E ↦ (grad_u z, z)) := hgrad_u_meas.prodMk measurable_id
    rw [show γ_star = μm.map (fun y ↦ (T_opt y, y)) from rfl, Measure.map_map hΦ_meas hm1,
      map_swap_graphPlan hgrad_u_meas.aemeasurable, hρm_eq, Measure.map_map hm2 hG_meas]
    rfl
  have hopt_swap : IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      ((graphPlan grad_u ρm).map Prod.swap) νm ρm := by
    have hgp : IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (graphPlan grad_u ρm) ρm νm := (hopt_iff (graphPlan grad_u ρm)).2 rfl
    have hcs : (fun z : E × E ↦ ENNReal.ofReal (‖z.swap.1 - z.swap.2‖ ^ 2 / 2)) =
        fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := by
      ext z; rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
    exact hcs ▸ hgp.swap
  have hfin_swap : transportCost (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      νm ρm ≠ ∞ :=
    TauCeti.transportCost_norm_sub_sq_div_two_ne_top ν ρ
  have hint_quad : ∀ {γ : Measure (E × E)}, IsCoupling γ νm μm →
      Integrable (fun z : E × E ↦ ‖z.1 - G μ z.2‖ ^ 2 / 2) γ := fun {γ} hγ ↦ by
    have hsub : MemLp (fun z : E × E ↦ z.1 - G μ z.2) 2 γ :=
      (ν.hasFiniteMoment.memLp_id.comp_measurePreserving hγ.measurePreserving_fst).sub
        (hG_mem.comp_measurePreserving hγ.measurePreserving_snd)
    exact ((memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).1 hsub).div_const 2
  have hmap_coupling : ∀ {γ : Measure (E × E)}, IsCoupling γ νm μm →
      IsCoupling (γ.map Φ) νm ρm := fun {γ} hγ ↦ by
    have hΦ_eq : Prod.map (id : E → E) (G μ) = Φ := funext fun ⟨_, _⟩ ↦ rfl
    have hc := hγ.map_right hG_meas
    rwa [hΦ_eq, ← hρm_eq] at hc
  have hcost_star_le (γ : Measure (E × E)) (hγ : IsCoupling γ νm μm) :
      φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ_star ≤
        φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ := by
    rw [coupling_bregman_eq_quad_cost φ hG_mem hγ_star, coupling_bregman_eq_quad_cost φ hG_mem hγ]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hγ' := hmap_coupling hγ
    have h1 : (1 / 2 : ℝ) * ∫ z : E × E, ‖z.1 - G μ z.2‖ ^ 2 ∂γ_star =
        (∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(γ_star.map Φ)).toReal := by
      rw [lintegral_map continuous_ofReal_norm_sub_sq_div_two.measurable hΦ_meas,
        ← ofReal_integral_eq_lintegral_ofReal (hint_quad hγ_star)
          (.of_forall fun _ ↦ by positivity),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), integral_div]
      ring
    have h2 : (1 / 2 : ℝ) * ∫ z : E × E, ‖z.1 - G μ z.2‖ ^ 2 ∂γ =
        (∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(γ.map Φ)).toReal := by
      rw [lintegral_map continuous_ofReal_norm_sub_sq_div_two.measurable hΦ_meas,
        ← ofReal_integral_eq_lintegral_ofReal (hint_quad hγ)
          (.of_forall fun _ ↦ by positivity),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity), integral_div]
      ring
    have hle_enn : ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(γ_star.map Φ) ≤
        ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(γ.map Φ) := by
      rw [hstar_push, hopt_swap.lintegral_eq]
      exact transportCost_le_lintegral hγ' _
    have hne_top : ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(γ.map Φ) ≠ ⊤ := by
      rw [lintegral_map continuous_ofReal_norm_sub_sq_div_two.measurable hΦ_meas,
        ← ofReal_integral_eq_lintegral_ofReal (hint_quad hγ)
          (.of_forall fun _ ↦ by positivity)]
      exact ENNReal.ofReal_ne_top
    linarith [ENNReal.toReal_mono hne_top hle_enn]
  have hval_star : φ ν - φ μ - ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂γ_star = bregmanOptimalCost φ G ν μ :=
    le_antisymm (le_csInf ⟨_, ⟨γ_star, hγ_star, rfl⟩⟩ fun r ⟨γ, hγ, hr⟩ ↦ hr ▸ hcost_star_le γ hγ)
      (bregmanOptimalCost_le_coupling hG_mem hγ_star)
  refine ⟨u, T_opt, hconv, hlsc, hbot, hT_meas, rfl, hT_law,
    ⟨hγ_star, hval_star, fun γ hγ hγ_eq ↦ ?_⟩, fun hν_ac ↦ ?_⟩
  · have hγ' := hmap_coupling hγ
    have hdiff_eq : ∫ z : E × E, ‖z.1 - G μ z.2‖ ^ 2 ∂γ =
        ∫ z : E × E, ‖z.1 - G μ z.2‖ ^ 2 ∂γ_star := by
      have heq := hγ_eq.trans hval_star.symm
      rw [coupling_bregman_eq_quad_cost φ hG_mem hγ,
        coupling_bregman_eq_quad_cost φ hG_mem hγ_star] at heq
      linarith
    have hopt_γ'_swap : IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        ((γ.map Φ).map Prod.swap) ρm νm := by
      have hgp : IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
          (graphPlan grad_u ρm) ρm νm := (hopt_iff (graphPlan grad_u ρm)).2 rfl
      refine ⟨hγ'.swap, ?_⟩
      have hcs : (fun z : E × E ↦ ENNReal.ofReal (‖z.swap.1 - z.swap.2‖ ^ 2 / 2)) =
          fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := by
        ext z; rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
      rw [← hgp.lintegral_eq, lintegral_map continuous_ofReal_norm_sub_sq_div_two.measurable
          measurable_swap, hcs,
        lintegral_map continuous_ofReal_norm_sub_sq_div_two.measurable hΦ_meas]
      have hs1 : ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(graphPlan grad_u ρm) =
          ∫⁻ z : E × E, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) ∂(γ_star.map Φ) := by
        rw [hstar_push, lintegral_map continuous_ofReal_norm_sub_sq_div_two.measurable
          measurable_swap, hcs]
      rw [hs1, lintegral_map continuous_ofReal_norm_sub_sq_div_two.measurable hΦ_meas,
        ← ofReal_integral_eq_lintegral_ofReal (hint_quad hγ)
          (.of_forall fun _ ↦ by positivity),
        ← ofReal_integral_eq_lintegral_ofReal (hint_quad hγ_star)
          (.of_forall fun _ ↦ by positivity),
        integral_div, integral_div, hdiff_eq]
    have hgp : IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (graphPlan grad_u ρm) ρm νm := (hopt_iff (graphPlan grad_u ρm)).2 rfl
    have hswap_eq : (γ.map Φ).map Prod.swap = graphPlan grad_u ρm :=
      hopt_γ'_swap.unique (ρ := volume) hG_ac' hgp hfin
    have hmap_eq : γ.map Φ = γ_star.map Φ := by
      have h1 := congrArg (fun m : Measure (E × E) ↦ m.map Prod.swap) hswap_eq
      change ((γ.map Φ).map Prod.swap).map Prod.swap = (graphPlan grad_u ρm).map Prod.swap at h1
      rw [Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id,
        ← hstar_push] at h1
      exact h1
    have hΦ_emb : MeasurableEmbedding Φ := Measurable.measurableEmbedding hΦ_meas hΦ_inj
    exact hΦ_emb.map_injective hmap_eq
  · obtain ⟨v, hconv_v, hlsc_v, hbot_v, -, hTbar_ot, hopt_v_iff, -⟩ :=
      TauCeti.exists_isKantorovichOptimalTransportMap_gradient (ρ := volume) hν_ac hfin_swap
    have hG_emb : MeasurableEmbedding (G μ) := Measurable.measurableEmbedding hG_meas hG_bij.1
    let eG : E ≃ᵐ E :=
      { toEquiv := Equiv.ofBijective (G μ) hG_bij
        measurable_toFun := hG_meas
        measurable_invFun := fun s hs ↦ by
          have himg : (Equiv.ofBijective (G μ) hG_bij).symm ⁻¹' s = (G μ) '' s := by
            ext z; constructor
            · intro hz
              refine ⟨(Equiv.ofBijective (G μ) hG_bij).symm z, hz, ?_⟩
              exact (Equiv.ofBijective (G μ) hG_bij).apply_symm_apply z
            · rintro ⟨x, hx, rfl⟩
              simpa using hx
          rw [himg]
          exact hG_emb.measurableSet_image.2 hs }
    have heG_coe : (eG : E → E) = G μ := rfl
    have hinv_eq : Function.invFun (G μ) = eG.symm := funext fun z ↦ by
      apply hG_bij.1
      have h1 : G μ (Function.invFun (G μ) z) = z :=
        Function.invFun_eq ⟨eG.symm z, eG.apply_symm_apply z⟩
      have h2 : G μ (eG.symm z) = z := eG.apply_symm_apply z
      exact h1.trans h2.symm
    let grad_v : E → E := ∇ fun x ↦ (v x).toReal
    let T_bar : E → E := Function.invFun (G μ) ∘ grad_v
    have hgrad_v_meas : Measurable grad_v := measurable_gradient _
    have hTbar_eq : T_bar = eG.symm ∘ grad_v := by ext x; simp [T_bar, hinv_eq]
    have hTbar_meas : Measurable T_bar := hTbar_eq ▸ eG.symm.measurable.comp hgrad_v_meas
    have hTbar_law : HasLaw T_bar μm νm :=
      { aemeasurable := hTbar_meas.aemeasurable
        map_eq := by
          rw [hTbar_eq, ← Measure.map_map eG.symm.measurable hgrad_v_meas,
            hTbar_ot.toHasLaw.map_eq, hρm_eq, ← heG_coe,
            Measure.map_map eG.symm.measurable eG.measurable]
          simp }
    let γ_bar : Measure (E × E) := νm.map (fun x ↦ (x, T_bar x))
    have hbar_push : γ_bar.map Φ = graphPlan grad_v νm := by
      have hm1 : Measurable (fun x : E ↦ (x, T_bar x)) := measurable_id.prodMk hTbar_meas
      rw [show γ_bar = νm.map (fun x ↦ (x, T_bar x)) from rfl, Measure.map_map hΦ_meas hm1,
        graphPlan_def]
      congr 1; funext x
      refine Prod.ext rfl ?_
      dsimp only [Function.comp_apply, Φ, T_bar]
      rw [hinv_eq, ← heG_coe, eG.apply_symm_apply]
    have hopt_bar' : IsOptimalCoupling (fun z : E × E ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
        (γ_bar.map Φ) νm ρm := by
      rw [hbar_push]; exact (hopt_v_iff (graphPlan grad_v νm)).2 rfl
    have hΦ_emb : MeasurableEmbedding Φ := Measurable.measurableEmbedding hΦ_meas hΦ_inj
    have hbar_eq : γ_bar = γ_star :=
      hΦ_emb.map_injective ((hopt_bar'.unique (ρ := volume) hν_ac hopt_swap hfin_swap).trans
        hstar_push.symm)
    have h1_ae : T_opt ∘ T_bar =ᵐ[νm] id := by
      have hst : ∀ᵐ z ∂γ_star, z.1 = T_opt z.2 := by
        rw [show γ_star = μm.map (fun y ↦ (T_opt y, y)) from rfl]
        refine (ae_map_iff (p := fun z : E × E ↦ z.1 = T_opt z.2)
          (hT_meas.prodMk measurable_id).aemeasurable
          (measurableSet_eq_fun measurable_fst (hT_meas.comp measurable_snd))).2 ?_
        exact .of_forall fun _ ↦ rfl
      rw [← hbar_eq, show γ_bar = νm.map (fun x ↦ (x, T_bar x)) from rfl] at hst
      have hst' := (ae_map_iff (p := fun z : E × E ↦ z.1 = T_opt z.2)
        (measurable_id.prodMk hTbar_meas).aemeasurable
        (measurableSet_eq_fun measurable_fst (hT_meas.comp measurable_snd))).1 hst
      exact hst'.mono fun _ hx ↦ hx.symm
    have h2_ae : T_bar ∘ T_opt =ᵐ[μm] id := by
      have hbr : ∀ᵐ z ∂γ_bar, z.2 = T_bar z.1 := by
        rw [show γ_bar = νm.map (fun x ↦ (x, T_bar x)) from rfl]
        refine (ae_map_iff (p := fun z : E × E ↦ z.2 = T_bar z.1)
          (measurable_id.prodMk hTbar_meas).aemeasurable
          (measurableSet_eq_fun measurable_snd (hTbar_meas.comp measurable_fst))).2 ?_
        exact .of_forall fun _ ↦ rfl
      rw [hbar_eq, show γ_star = μm.map (fun y ↦ (T_opt y, y)) from rfl] at hbr
      have hbr' := (ae_map_iff (p := fun z : E × E ↦ z.2 = T_bar z.1)
        (hT_meas.prodMk measurable_id).aemeasurable
        (measurableSet_eq_fun measurable_snd (hTbar_meas.comp measurable_fst))).1 hbr
      exact hbr'.mono fun _ hy ↦ hy.symm
    let _ := hμ
    exact ⟨v, T_bar, hconv_v, hlsc_v, hbot_v, hTbar_meas, rfl, hTbar_law, hbar_eq, h1_ae, h2_ae⟩

/-- `T_opt` is a Bregman transport minimizer from `μ` to `ν` (`assumption:min`, `main.tex:249`). -/
def IsBregmanTransportMin
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ)
    (μ ν : WassersteinSpace 2 E)
    (T_opt : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)) : Prop :=
  pushforwardMeasure μ T_opt = ν ∧
    ∀ T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      pushforwardMeasure μ T = ν →
      gateauxBregmanDiv (φ μ) T_opt (idLp μ) ≤ gateauxBregmanDiv (φ μ) T (idLp μ)

/-- Triangular Bregman inequality (`assumption:min`, `main.tex:249–252`):
`D_{φ_μ}(T_{φ_μ}^{μ,ν}, S) ≥ D_{φ_ρ}(U_{φ_ρ}^{ρ,ν}, id)` whenever `S_# μ = ρ`. -/
def SatisfiesBregmanTriangle
    (φ : ∀ μ : WassersteinSpace 2 E, Lp E 2 ((μ : ProbabilityMeasure E) : Measure E) → ℝ) :
    Prop :=
  ∀ (μ ρ ν : WassersteinSpace 2 E)
    (T_opt : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    (U_opt : Lp E 2 ((ρ : ProbabilityMeasure E) : Measure E))
    (S : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)),
    ((μ : ProbabilityMeasure E) : Measure E) ≪ volume →
    ((ρ : ProbabilityMeasure E) : Measure E) ≪ volume →
    IsBregmanTransportMin φ μ ν T_opt →
    IsBregmanTransportMin φ ρ ν U_opt →
    pushforwardMeasure μ S = ρ →
    gateauxBregmanDiv (φ ρ) U_opt (idLp ρ) ≤ gateauxBregmanDiv (φ μ) T_opt S

private lemma gateauxGrad_pullbackReal_idLp
    {φ : WassersteinSpace 2 E → ℝ} {ρ : WassersteinSpace 2 E}
    {gρ : Lp E 2 ((ρ : ProbabilityMeasure E) : Measure E)}
    (hgρ : HasTangentWassersteinGradAt (fun η ↦ (φ η : EReal)) ρ gρ) :
    gateauxGrad (pullbackReal φ ρ) (idLp ρ) = gρ := by
  have helper : ∀ (ρ' : WassersteinSpace 2 E) (h : ρ' = pushforwardMeasure ρ (idLp ρ))
      (g' : Lp E 2 ((ρ' : ProbabilityMeasure E) : Measure E)),
      HasTangentWassersteinGradAt (fun η ↦ (φ η : EReal)) ρ' g' →
      gateauxGrad (pullbackReal φ ρ) (idLp ρ) = compLp ρ (idLp ρ) (h ▸ g') := by
    rintro _ rfl g' hg'
    exact gateauxGrad_pullbackReal hg'
  have h1 := helper ρ (pushforwardMeasure_idLp ρ).symm gρ hgρ
  rw [h1]
  apply Lp.ext_iff.2
  filter_upwards [compLp_ae_eq ρ (idLp ρ) ((pushforwardMeasure_idLp ρ).symm ▸ gρ),
    idLp_ae_eq ρ] with y hy1 hy2
  rw [hy1, hy2, id_eq]
  have hfn : ∀ (ρ' : WassersteinSpace 2 E) (h : ρ' = pushforwardMeasure ρ (idLp ρ))
      (g' : Lp E 2 ((ρ' : ProbabilityMeasure E) : Measure E)),
      ((h ▸ g' : Lp E 2 ((pushforwardMeasure ρ (idLp ρ) : ProbabilityMeasure E) : Measure E)) :
        E → E) = (g' : E → E) := by
    rintro _ rfl g'; rfl
  rw [hfn ρ (pushforwardMeasure_idLp ρ).symm gρ]

private lemma bregmanOptimalCost_le_gateauxBregmanDiv_id
    {φ : WassersteinSpace 2 E → ℝ} {G : WassersteinSpace 2 E → E → E}
    {μ : WassersteinSpace 2 E} (T : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E))
    {gμ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hgμ : HasTangentWassersteinGradAt (fun η ↦ (φ η : EReal)) μ gμ)
    (hG_ae : (G μ : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] (gμ : E → E)) :
    bregmanOptimalCost φ G (pushforwardMeasure μ T) μ ≤
      gateauxBregmanDiv (pullbackReal φ μ) T (idLp μ) := by
  have helper : ∀ (μ' : WassersteinSpace 2 E) (h : μ' = pushforwardMeasure μ (idLp μ))
      (g' : Lp E 2 ((μ' : ProbabilityMeasure E) : Measure E)),
      HasTangentWassersteinGradAt (fun η ↦ (φ η : EReal)) μ' g' →
      (G μ' : E → E) =ᵐ[((μ' : ProbabilityMeasure E) : Measure E)] (g' : E → E) →
      bregmanOptimalCost φ G (pushforwardMeasure μ T) μ' ≤
        gateauxBregmanDiv (pullbackReal φ μ) T (idLp μ) := by
    rintro _ rfl g' hg' hG'
    exact bregmanOptimalCost_le_gateauxBregmanDiv hg' hG'
  have h := helper μ (pushforwardMeasure_idLp μ).symm gμ hgμ hG_ae
  simpa only [pushforwardMeasure_idLp] using h

/-- **Existence of an optimal Bregman transport map in `L²(μ)`** (`prop:ot_map`,
`main.tex:249, 259–262`): under pushforward-compatibility and invertibility of `G μ`, there exists
`T_opt ∈ L²(μ)` minimizing `D_{φ_μ}(T, id)` among maps with `T_# μ = ν`, achieving cost
`bregmanOptimalCost φ G ν μ`. -/
theorem exists_isBregmanTransportMin_of_pushforwardCompatible
    (φ : WassersteinSpace 2 E → ℝ) (G : WassersteinSpace 2 E → E → E)
    {μ ν : WassersteinSpace 2 E}
    (hμ_ac : ((μ : ProbabilityMeasure E) : Measure E) ≪ volume)
    {gμ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hgμ : HasTangentWassersteinGradAt (fun η ↦ (φ η : EReal)) μ gμ)
    (hG_ae : (G μ : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] (gμ : E → E))
    (hG_meas : Measurable (G μ)) (hG_bij : Function.Bijective (G μ))
    (hG_ac : (((μ : ProbabilityMeasure E) : Measure E).map (G μ)) ≪ volume) :
    ∃ T_opt : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E),
      IsBregmanTransportMin (fun η ↦ pullbackReal φ η) μ ν T_opt ∧
      gateauxBregmanDiv (pullbackReal φ μ) T_opt (idLp μ) = bregmanOptimalCost φ G ν μ := by
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  have hG_mem : MemLp (G μ) 2 μm := (Lp.memLp gμ).ae_eq hG_ae.symm
  obtain ⟨_, T_fn, _, _, _, hT_meas, _, hT_law, ⟨_, hT_val, _⟩, _⟩ :=
    exists_unique_bregmanOptimalCoupling φ G (ν := ν) hμ_ac hG_meas hG_mem hG_bij hG_ac
  have hT_mem : MemLp T_fn 2 μm := by
    have hm : MemLp id 2 (μm.map T_fn) := by
      rw [hT_law.map_eq]; exact ν.hasFiniteMoment.memLp_id
    exact (memLp_map_measure_iff aestronglyMeasurable_id hT_meas.aemeasurable).1 hm
  let T_opt : Lp E 2 μm := hT_mem.toLp T_fn
  have hT_push : pushforwardMeasure μ T_opt = ν := by
    apply WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [coe_pushforwardMeasure, Measure.map_congr hT_mem.coeFn_toLp, hT_law.map_eq]
  have hT_div : gateauxBregmanDiv (pullbackReal φ μ) T_opt (idLp μ) =
      bregmanOptimalCost φ G ν μ := by
    have hγ_eq : μm.map (fun y ↦ (T_opt y, y)) = μm.map (fun y ↦ (T_fn y, y)) :=
      Measure.map_congr (hT_mem.coeFn_toLp.mono fun y hy ↦ by dsimp only; rw [hy])
    have hint : ∫ z, ⟪G μ z.2, z.1 - z.2⟫_ℝ ∂(μm.map (fun y ↦ (T_opt y, y))) =
        ⟪gateauxGrad (pullbackReal φ μ) (idLp μ), T_opt - idLp μ⟫_ℝ := by
      rw [gateauxGrad_pullbackReal_idLp hgμ, L2.inner_def]
      have hm_pair : AEMeasurable (fun y ↦ (T_opt y, y)) μm :=
        (Lp.aestronglyMeasurable T_opt).aemeasurable.prodMk aemeasurable_id
      have hγ_t : IsCoupling (μm.map (fun y ↦ (T_opt y, y)))
          ((pushforwardMeasure μ T_opt : ProbabilityMeasure E) : Measure E) μm :=
        isCoupling_map_prodMk_of_aemeasurable (Lp.aestronglyMeasurable T_opt).aemeasurable
          aemeasurable_id (coe_pushforwardMeasure μ T_opt).symm Measure.map_id
      have hm_int : AEStronglyMeasurable (fun z : E × E ↦ ⟪G μ z.2, z.1 - z.2⟫_ℝ)
          (μm.map (fun y ↦ (T_opt y, y))) :=
        (hG_mem.aestronglyMeasurable.comp_measurePreserving hγ_t.measurePreserving_snd).inner
          (continuous_fst.sub continuous_snd).aestronglyMeasurable
      have hae : (fun y ↦ ⟪G μ y, T_opt y - y⟫_ℝ) =ᵐ[μm]
          fun y ↦ ⟪gμ y, (T_opt - idLp μ : Lp E 2 μm) y⟫_ℝ := by
        filter_upwards [hG_ae, Lp.coeFn_sub T_opt (idLp μ), idLp_ae_eq μ] with y hy1 hy2 hy3
        rw [hy1, hy2, Pi.sub_apply, hy3, id_eq]
      rw [integral_map hm_pair hm_int, integral_congr_ae hae]
    rw [gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply, hT_push,
      pushforwardMeasure_idLp, ← hint, hγ_eq]
    exact hT_val
  refine ⟨T_opt, ⟨hT_push, fun T hT ↦ ?_⟩, hT_div⟩
  exact hT_div.le.trans (hT ▸ bregmanOptimalCost_le_gateauxBregmanDiv_id T hgμ hG_ae)

/-- **Bregman optimal transport cost equals the minimal `L²(μ)` Bregman divergence**
(`main.tex:259–262`, `appendix/proofs.tex:20–25`): for any Bregman transport minimizer `T_opt` from
`μ ≪ volume` to `ν`, `bregmanOptimalCost φ G ν μ = D_{pullbackReal φ μ}(T_opt, id)`. -/
theorem bregmanOptimalCost_eq_of_isBregmanTransportMin
    (φ : WassersteinSpace 2 E → ℝ) (G : WassersteinSpace 2 E → E → E)
    {μ ν : WassersteinSpace 2 E}
    (hμ_ac : ((μ : ProbabilityMeasure E) : Measure E) ≪ volume)
    {gμ : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hgμ : HasTangentWassersteinGradAt (fun η ↦ (φ η : EReal)) μ gμ)
    (hG_ae : (G μ : E → E) =ᵐ[((μ : ProbabilityMeasure E) : Measure E)] (gμ : E → E))
    (hG_meas : Measurable (G μ)) (hG_bij : Function.Bijective (G μ))
    (hG_ac : (((μ : ProbabilityMeasure E) : Measure E).map (G μ)) ≪ volume)
    {T_opt : Lp E 2 ((μ : ProbabilityMeasure E) : Measure E)}
    (hT_opt : IsBregmanTransportMin (fun η ↦ pullbackReal φ η) μ ν T_opt) :
    bregmanOptimalCost φ G ν μ = gateauxBregmanDiv (pullbackReal φ μ) T_opt (idLp μ) := by
  have hle : bregmanOptimalCost φ G ν μ ≤ gateauxBregmanDiv (pullbackReal φ μ) T_opt (idLp μ) := by
    rw [← hT_opt.1]
    exact bregmanOptimalCost_le_gateauxBregmanDiv_id T_opt hgμ hG_ae
  obtain ⟨T_bren, hT_bren_min, hT_bren_div⟩ :=
    exists_isBregmanTransportMin_of_pushforwardCompatible φ G (ν := ν)
      hμ_ac hgμ hG_ae hG_meas hG_bij hG_ac
  exact le_antisymm hle ((hT_opt.2 T_bren hT_bren_min.1).trans hT_bren_div.le)

/-- **Pushforward-compatible Bregman potentials satisfy `SatisfiesBregmanTriangle`**
`prop:pushforward_compatible` (`main.tex:254–257`, `proofs.tex:17–25`). -/
theorem satisfiesBregmanTriangle_of_pushforwardCompatible
    (φ : WassersteinSpace 2 E → ℝ) (G : WassersteinSpace 2 E → E → E)
    (hG_grad : ∀ ρ : WassersteinSpace 2 E,
      ((ρ : ProbabilityMeasure E) : Measure E) ≪ volume →
      ∃ gρ : Lp E 2 ((ρ : ProbabilityMeasure E) : Measure E),
        HasTangentWassersteinGradAt (fun η ↦ (φ η : EReal)) ρ gρ ∧
        (G ρ : E → E) =ᵐ[((ρ : ProbabilityMeasure E) : Measure E)] (gρ : E → E) ∧
        Measurable (G ρ) ∧ Function.Bijective (G ρ) ∧
        (((ρ : ProbabilityMeasure E) : Measure E).map (G ρ)) ≪ volume) :
    SatisfiesBregmanTriangle (fun μ ↦ pullbackReal φ μ) := by
  intro μ ρ ν T_opt U_opt S _ hρ_ac hT_min hU_min hS_eq
  obtain ⟨gρ, hgρ, hGρ_ae, hGρ_meas, hGρ_bij, hGρ_ac⟩ := hG_grad ρ hρ_ac
  have hGρ_mem : MemLp (G ρ) 2 ((ρ : ProbabilityMeasure E) : Measure E) :=
    (Lp.memLp gρ).ae_eq hGρ_ae.symm
  have hU_cost : bregmanOptimalCost φ G ν ρ =
      gateauxBregmanDiv (pullbackReal φ ρ) U_opt (idLp ρ) :=
    bregmanOptimalCost_eq_of_isBregmanTransportMin φ G hρ_ac hgρ hGρ_ae hGρ_meas hGρ_bij
      hGρ_ac hU_min
  have hγ_TS : IsCoupling
      (((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ (T_opt x, S x)))
      ((ν : ProbabilityMeasure E) : Measure E) ((ρ : ProbabilityMeasure E) : Measure E) := by
    have h := isCoupling_graphPair μ T_opt S
    rwa [hT_min.1, hS_eq] at h
  have hint_TS : ∫ z, ⟪G ρ z.2, z.1 - z.2⟫_ℝ
      ∂(((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ (T_opt x, S x))) =
      ⟪gateauxGrad (pullbackReal φ μ) S, T_opt - S⟫_ℝ := by
    cases hS_eq
    rw [gateauxGrad_pullbackReal hgρ]
    have hm_pair : AEMeasurable (fun x ↦ (T_opt x, S x))
        ((μ : ProbabilityMeasure E) : Measure E) :=
      (Lp.aestronglyMeasurable T_opt).aemeasurable.prodMk (Lp.aestronglyMeasurable S).aemeasurable
    have hm_int : AEStronglyMeasurable
        (fun z : E × E ↦ ⟪G (pushforwardMeasure μ S) z.2, z.1 - z.2⟫_ℝ)
        (((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ (T_opt x, S x))) :=
      (hGρ_mem.aestronglyMeasurable.comp_measurePreserving
        hγ_TS.measurePreserving_snd).inner (continuous_fst.sub continuous_snd).aestronglyMeasurable
    have hmp := (measurePreserving_mk_pushforward S).quasiMeasurePreserving
    have hae : (fun x ↦ ⟪G (pushforwardMeasure μ S) (S x), T_opt x - S x⟫_ℝ) =ᵐ[((μ :
        ProbabilityMeasure E) : Measure E)]
        fun x ↦ ⟪gρ (S x), T_opt x - S x⟫_ℝ := by
      filter_upwards [hmp.ae_eq_comp hGρ_ae,
        (Lp.aestronglyMeasurable S).aemeasurable.ae_eq_mk] with x hx1 hx2
      simp only [Function.comp_apply] at hx1
      rw [← hx2] at hx1; rw [hx1]
    rw [integral_map hm_pair hm_int, integral_congr_ae hae,
      ← (inner_compLp_eq_integral μ S T_opt gρ).1]
  have hupper : bregmanOptimalCost φ G ν ρ ≤ gateauxBregmanDiv (pullbackReal φ μ) T_opt S := by
    calc bregmanOptimalCost φ G ν ρ
        ≤ φ ν - φ ρ - ∫ z, ⟪G ρ z.2, z.1 - z.2⟫_ℝ
            ∂(((μ : ProbabilityMeasure E) : Measure E).map (fun x ↦ (T_opt x, S x))) :=
          bregmanOptimalCost_le_coupling hGρ_mem hγ_TS
      _ = gateauxBregmanDiv (pullbackReal φ μ) T_opt S := by
          rw [hint_TS, gateauxBregmanDiv_def, pullbackReal_apply, pullbackReal_apply,
            hT_min.1, hS_eq]
  exact hU_cost ▸ hupper

/-- **Squared Wasserstein-2 recovery of `bregmanOptimalCost`** (`rk:related_work_bregman_ot`,
`appendix/mirror_descent.tex:97–98`): for `φ(η) = (1 / 2) ∫ ‖x‖^2 dη` with `G(μ)(y) = y`,
`bregmanOptimalCost φ G ν μ = (1 / 2) * dist ν μ ^ 2`. -/
theorem bregmanOptimalCost_half_norm_sq (ν μ : WassersteinSpace 2 E) :
    bregmanOptimalCost
      (fun η : WassersteinSpace 2 E ↦
        (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂((η : ProbabilityMeasure E) : Measure E))
      (fun _ y ↦ y) ν μ = (1 / 2 : ℝ) * dist ν μ ^ 2 := by
  let νm := ((ν : ProbabilityMeasure E) : Measure E)
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  let φ : WassersteinSpace 2 E → ℝ :=
    fun η ↦ (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂((η : ProbabilityMeasure E) : Measure E)
  have hG : MemLp (fun y : E ↦ y) 2 μm := μ.hasFiniteMoment.memLp_id
  have hcost_eq : ∀ {γ : Measure (E × E)}, IsCoupling γ νm μm →
      φ ν - φ μ - ∫ z, ⟪z.2, z.1 - z.2⟫_ℝ ∂γ = (1 / 2 : ℝ) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ := by
    intro γ hγ
    have h1 := coupling_bregman_eq_quad_cost φ hG hγ
    have hint : ∫ y, ⟪y, y⟫_ℝ ∂μm = ∫ y, ‖y‖ ^ 2 ∂μm :=
      integral_congr_ae (.of_forall fun y ↦ real_inner_self_eq_norm_sq y)
    rw [hint] at h1
    dsimp only [φ] at h1 ⊢
    linarith
  have hne : {r : ℝ | ∃ γ : Measure (E × E), IsCoupling γ νm μm ∧
      r = φ ν - φ μ - ∫ z, ⟪z.2, z.1 - z.2⟫_ℝ ∂γ}.Nonempty :=
    ⟨_, νm.prod μm, TauCeti.isCoupling_prod νm μm, rfl⟩
  have hle : (1 / 2 : ℝ) * dist ν μ ^ 2 ≤ bregmanOptimalCost φ (fun _ y ↦ y) ν μ := by
    refine le_csInf hne ?_
    rintro r ⟨γ, hγ, rfl⟩
    rw [hcost_eq hγ]
    exact mul_le_mul_of_nonneg_left (TauCeti.WassersteinSpace.dist_sq_le_integral hγ) (by norm_num)
  obtain ⟨γ_opt, hγ_opt⟩ :=
    TauCeti.exists_isOptimalCoupling_edist_rpow νm μm (2 : ℝ)
  have hge : bregmanOptimalCost φ (fun _ y ↦ y) ν μ ≤ (1 / 2 : ℝ) * dist ν μ ^ 2 := by
    calc bregmanOptimalCost φ (fun _ y ↦ y) ν μ
        ≤ φ ν - φ μ - ∫ z, ⟪z.2, z.1 - z.2⟫_ℝ ∂γ_opt :=
          bregmanOptimalCost_le_coupling hG hγ_opt.toIsCoupling
      _ = (1 / 2 : ℝ) * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ_opt := hcost_eq hγ_opt.toIsCoupling
      _ = (1 / 2 : ℝ) * dist ν μ ^ 2 := by
          rw [TauCeti.WassersteinSpace.dist_sq_eq_integral hγ_opt]
  exact le_antisymm hge hle

omit [FiniteDimensional ℝ E] in
/-- **Bregman-Wasserstein divergence recovery for potential energies**
(`rk:related_work_bregman_ot`, `appendix/mirror_descent.tex:98–105`): for `φ(η) = ∫ V dη`
with `G(μ) = ∇V`, `bregmanOptimalCost φ G ν μ = inf_{γ ∈ Π(ν, μ)} ∫ D_V(x, y) dγ(x, y)`. -/
theorem bregmanOptimalCost_potentialEnergy [SecondCountableTopology E] [CompleteSpace E]
    {V : E → ℝ} (hV_diff : Differentiable ℝ V) (ν μ : WassersteinSpace 2 E)
    (hVν : Integrable V ((ν : ProbabilityMeasure E) : Measure E))
    (hVμ : Integrable V ((μ : ProbabilityMeasure E) : Measure E))
    (hgrad : MemLp (gradient V) 2 ((μ : ProbabilityMeasure E) : Measure E)) :
    bregmanOptimalCost
      (fun η : WassersteinSpace 2 E ↦ ∫ x, V x ∂((η : ProbabilityMeasure E) : Measure E))
      (fun _ ↦ gradient V) ν μ =
      sInf {r : ℝ | ∃ γ : Measure (E × E),
        IsCoupling γ ((ν : ProbabilityMeasure E) : Measure E)
          ((μ : ProbabilityMeasure E) : Measure E) ∧
        r = ∫ z : E × E, gateauxBregmanDiv V z.1 z.2 ∂γ} := by
  let νm := ((ν : ProbabilityMeasure E) : Measure E)
  let μm := ((μ : ProbabilityMeasure E) : Measure E)
  have hcost_eq : ∀ {γ : Measure (E × E)}, IsCoupling γ νm μm →
      (∫ x, V x ∂νm) - (∫ y, V y ∂μm) - ∫ z, ⟪gradient V z.2, z.1 - z.2⟫_ℝ ∂γ =
        ∫ z : E × E, gateauxBregmanDiv V z.1 z.2 ∂γ := by
    intro γ hγ
    have hV1 : Integrable (fun z : E × E ↦ V z.1) γ := hγ.integrable_comp_fst hVν
    have hV2 : Integrable (fun z : E × E ↦ V z.2) γ := hγ.integrable_comp_snd hVμ
    have hg_int : Integrable (fun z : E × E ↦ ⟪gradient V z.2, z.1 - z.2⟫_ℝ) γ :=
      (coupling_inner_integrable_and_bound hgrad hγ).1
    have h1 := hγ.integral_comp_fst hVν.aestronglyMeasurable
    have h2 := hγ.integral_comp_snd hVμ.aestronglyMeasurable
    rw [← h1, ← h2]
    have hs1 := (integral_sub hV1 hV2).symm
    have hs2 := (integral_sub (hV1.sub hV2) hg_int).symm
    dsimp only [Pi.sub_apply] at hs1 hs2
    rw [hs1, hs2]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [gateauxBregmanDiv_def, gateauxGrad_eq_gradient (hV_diff z.2)]
  rw [bregmanOptimalCost_def]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun γ ↦ and_congr_right fun hγ ↦ by rw [hcost_eq hγ]

end BrenierBregmanOT

section MirrorMapInvertibility

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private lemma hasGateauxDerivAt_const_mul_norm_sq (c : ℝ) (x : E) :
    HasGateauxDerivAt (fun z : E ↦ c * ‖z‖ ^ 2) (innerSL ℝ ((2 * c) • x)) x := fun v ↦ by
  have hexp : (fun t : ℝ ↦ c * ‖x + t • v‖ ^ 2) =
      fun t : ℝ ↦ c * ‖x‖ ^ 2 + t * ⟪(2 * c) • x, v⟫_ℝ + t ^ 2 * (c * ‖v‖ ^ 2) :=
    funext fun t ↦ by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_smul_left]
      ring
  change HasDerivAt (fun t : ℝ ↦ c * ‖x + t • v‖ ^ 2) ((innerSL ℝ ((2 * c) • x)) v) 0
  rw [hexp, innerSL_apply_apply]
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const ⟪(2 * c) • x, v⟫_ℝ).const_add
    (c * ‖x‖ ^ 2)).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (c * ‖v‖ ^ 2))
  exact hd.congr_deriv (by simp)

private lemma strongConvexOn_gradient_secant {W : E → ℝ} {ε : ℝ}
    (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W) (x y : E) :
    W x + ⟪gradient W x, y - x⟫_ℝ + (ε / 2) * ‖y - x‖ ^ 2 ≤ W y := by
  have hconv : ConvexOn ℝ Set.univ (fun z ↦ W z - ε / 2 * ‖z‖ ^ 2) :=
    strongConvexOn_iff_convex.1 hW_sc
  have hgd : ∀ z : E, HasGateauxDerivAt (fun w ↦ W w - ε / 2 * ‖w‖ ^ 2)
      (innerSL ℝ (gradient W z - ε • z)) z := fun z v ↦ by
    have hgW1 := hasGateauxDerivAt_innerSL_gateauxGrad
      (hW_diff z).hasFDerivAt.hasGateauxDerivAt.gateauxDifferentiableAt v
    rw [gateauxGrad_eq_gradient (hW_diff z)] at hgW1
    have hgN1 : HasDerivAt (fun t : ℝ ↦ ε / 2 * ‖z + t • v‖ ^ 2)
        ((innerSL ℝ (ε • z)) v) 0 := by
      have h := hasGateauxDerivAt_const_mul_norm_sq (ε / 2) z v
      rwa [show 2 * (ε / 2) = ε by ring] at h
    change HasDerivAt (fun t : ℝ ↦ W (z + t • v) - ε / 2 * ‖z + t • v‖ ^ 2)
      ((innerSL ℝ (gradient W z - ε • z)) v) 0
    rw [map_sub]
    exact hgW1.sub hgN1
  have h1 := ((convexOn_iff_gateauxBregmanDiv_nonneg
    fun z ↦ (hgd z).gateauxDifferentiableAt).1 hconv) y x
  rw [gateauxBregmanDiv_def, gateauxGrad_eq_of_hasGateauxDerivAt (hgd x),
    inner_sub_left, real_inner_smul_left] at h1
  have hnorm : ε * (‖y - x‖ ^ 2) = ε * (‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖x‖ ^ 2) :=
    congrArg (ε * ·) (norm_sub_sq_real y x)
  have hx_inner : ε * ⟪x, y - x⟫_ℝ = ε * (⟪y, x⟫_ℝ - ‖x‖ ^ 2) := by
    rw [inner_sub_right, real_inner_comm x y, real_inner_self_eq_norm_sq]
  linarith

private lemma strongConvexOn_gradient_strongMonotone {W : E → ℝ} {ε : ℝ}
    (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W) (x y : E) :
    ε * ‖x - y‖ ^ 2 ≤ ⟪gradient W x - gradient W y, x - y⟫_ℝ := by
  have h1 := strongConvexOn_gradient_secant hW_diff hW_sc x y
  have h2 := strongConvexOn_gradient_secant hW_diff hW_sc y x
  have h1_neg : ⟪gradient W x, y - x⟫_ℝ = -⟪gradient W x, x - y⟫_ℝ := by
    rw [← neg_sub x y, inner_neg_right]
  rw [norm_sub_rev y x, h1_neg] at h1
  rw [inner_sub_left]
  linarith

/-- **Strong monotonicity of `∇ W ⋆ μ`** (`lem:grad_w_invertible`,
`appendix/mirror_descent.tex:71–84`): if `W` is `ε`-strongly convex and differentiable, then
`x ↦ ∫ z, gradient W (x - z) ∂μ` is `ε`-strongly monotone on `E`. -/
theorem strongMonotoneOn_integral_gradient_sub [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {W : E → ℝ} {ε : ℝ}
    (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W)
    (hint : ∀ x : E, Integrable (fun z ↦ gradient W (x - z)) μ) (x y : E) :
    ε * ‖x - y‖ ^ 2 ≤
      ⟪(∫ z, gradient W (x - z) ∂μ) - ∫ z, gradient W (y - z) ∂μ, x - y⟫_ℝ := by
  have hsub := integral_sub (hint x) (hint y)
  have hcomm := (innerSL ℝ (x - y)).integral_comp_comm ((hint x).sub (hint y))
  dsimp only [Pi.sub_apply, Function.comp_def, innerSL_apply_apply] at hsub hcomm
  rw [← hsub, real_inner_comm, ← hcomm]
  have hle : (fun _ ↦ ε * ‖x - y‖ ^ 2) ≤ᵐ[μ]
      fun z ↦ ⟪x - y, gradient W (x - z) - gradient W (y - z)⟫_ℝ :=
    .of_forall fun z ↦ by
      have h := strongConvexOn_gradient_strongMonotone hW_diff hW_sc (x - z) (y - z)
      rw [show (x - z) - (y - z) = x - y by abel, real_inner_comm] at h
      exact h
  have hint_rhs : Integrable (fun z ↦ ⟪x - y, gradient W (x - z) - gradient W (y - z)⟫_ℝ) μ :=
    (innerSL ℝ (x - y)).integrable_comp ((hint x).sub (hint y))
  calc ε * ‖x - y‖ ^ 2
      = ∫ _, ε * ‖x - y‖ ^ 2 ∂μ := by simp
    _ ≤ ∫ z, ⟪x - y, gradient W (x - z) - gradient W (y - z)⟫_ℝ ∂μ :=
        integral_mono_ae (integrable_const _) hint_rhs hle

private lemma strongConvexOn_gradient_secant_line {W : E → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W)
    (a b : ℝ) (x z : E) :
    (b - a) * ⟪gradient W (a • x - z), x⟫_ℝ ≤ W (b • x - z) - W (a • x - z) ∧
      W (b • x - z) - W (a • x - z) ≤ (b - a) * ⟪gradient W (b • x - z), x⟫_ℝ := by
  have h1 := strongConvexOn_gradient_secant hW_diff hW_sc (a • x - z) (b • x - z)
  have h2 := strongConvexOn_gradient_secant hW_diff hW_sc (b • x - z) (a • x - z)
  have hsub1 : (b • x - z) - (a • x - z) = (b - a) • x := by
    rw [sub_smul]; abel
  have hsub2 : (a • x - z) - (b • x - z) = (-(b - a)) • x := by
    rw [neg_smul, sub_smul]; abel
  rw [hsub1, real_inner_smul_right] at h1
  rw [hsub2, real_inner_smul_right] at h2
  have hsq1 : 0 ≤ ε / 2 * ‖(b - a) • x‖ ^ 2 := mul_nonneg (half_pos hε).le (sq_nonneg _)
  have hsq2 : 0 ≤ ε / 2 * ‖(-(b - a)) • x‖ ^ 2 := mul_nonneg (half_pos hε).le (sq_nonneg _)
  exact ⟨by linarith, by linarith⟩

private lemma inner_gradient_line_mono {W : E → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W)
    {s t : ℝ} (hst : s ≤ t) (x z : E) :
    ⟪gradient W (s • x - z), x⟫_ℝ ≤ ⟪gradient W (t • x - z), x⟫_ℝ := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · have hm := strongConvexOn_gradient_strongMonotone hW_diff hW_sc (t • x - z) (s • x - z)
    have hsub : (t • x - z) - (s • x - z) = (t - s) • x := by rw [sub_smul]; abel
    rw [hsub, real_inner_smul_right, inner_sub_left] at hm
    have hnonneg : 0 ≤ (t - s) * (⟪gradient W (t • x - z), x⟫_ℝ -
        ⟪gradient W (s • x - z), x⟫_ℝ) :=
      le_trans (mul_nonneg hε.le (sq_nonneg _)) hm
    have hdiff_nonneg := nonneg_of_mul_nonneg_right hnonneg (sub_pos.2 hlt)
    linarith

private lemma aestronglyMeasurable_sub_gradient [MeasurableSpace E]
    {μ : Measure E} {W : E → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W)
    (hint : ∀ x : E, Integrable (fun z ↦ gradient W (x - z)) μ) (x : E) :
    AEStronglyMeasurable (fun z ↦ W (x - z) - W (-z)) μ := by
  let S : ℕ → E → ℝ := fun n z ↦
    (1 / ((n + 1 : ℕ) : ℝ)) *
      ∑ i ∈ Finset.range (n + 1), ⟪gradient W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z), x⟫_ℝ
  have hS_meas : ∀ n : ℕ, AEStronglyMeasurable (S n) μ := fun n ↦ by
    refine AEStronglyMeasurable.const_mul ?_ _
    induction Finset.range (n + 1) using Finset.induction with
    | empty =>
      simpa using (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : E ↦ (0 : ℝ)) μ)
    | @insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hterm : AEStronglyMeasurable
          (fun z ↦ ⟪gradient W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z), x⟫_ℝ) μ := by
        simpa only [innerSL_apply_apply, real_inner_comm] using
          ((innerSL ℝ x).integrable_comp
            (hint (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x))).aestronglyMeasurable
      exact hterm.add ih
  have hS_tendsto : ∀ z : E, Tendsto (fun n ↦ S n z) atTop (𝓝 (W (x - z) - W (-z))) := by
    intro z
    have hbound : ∀ n : ℕ,
        |S n z - (W (x - z) - W (-z))| ≤
          (1 / ((n + 1 : ℕ) : ℝ)) *
            |⟪gradient W (x - z), x⟫_ℝ - ⟪gradient W (-z), x⟫_ℝ| := by
      intro n
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos n)
      have hdiff_pt : ∀ i : ℕ,
          ((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - (i : ℝ) / ((n + 1 : ℕ) : ℝ) =
            1 / ((n + 1 : ℕ) : ℝ) := fun i ↦ by
        push_cast; field_simp [hpos.ne']; ring
      have hlo : S n z ≤ W (x - z) - W (-z) := by
        have hsum :
            ∑ i ∈ Finset.range (n + 1),
              (1 / ((n + 1 : ℕ) : ℝ)) *
                ⟪gradient W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z), x⟫_ℝ ≤
            ∑ i ∈ Finset.range (n + 1),
              (W ((((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z) -
                W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z)) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hs := (strongConvexOn_gradient_secant_line hε hW_diff hW_sc
              ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) x z).1
            rwa [hdiff_pt i] at hs
        rw [← Finset.mul_sum] at hsum
        have htel := Finset.sum_range_sub (fun i : ℕ ↦ W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z))
          (n + 1)
        simp only [Nat.cast_zero, zero_div, zero_smul, zero_sub, div_self hpos.ne', one_smul]
          at htel
        exact hsum.trans_eq htel
      have hhi : W (x - z) - W (-z) ≤
          S n z + (1 / ((n + 1 : ℕ) : ℝ)) *
            (⟪gradient W (x - z), x⟫_ℝ - ⟪gradient W (-z), x⟫_ℝ) := by
        have hsum :
            ∑ i ∈ Finset.range (n + 1),
              (W ((((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z) -
                W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z)) ≤
            ∑ i ∈ Finset.range (n + 1),
              (1 / ((n + 1 : ℕ) : ℝ)) *
                ⟪gradient W ((((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z), x⟫_ℝ :=
          Finset.sum_le_sum fun i _ ↦ by
            have hs := (strongConvexOn_gradient_secant_line hε hW_diff hW_sc
              ((i : ℝ) / ((n + 1 : ℕ) : ℝ)) (((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) x z).2
            rwa [hdiff_pt i] at hs
        rw [← Finset.mul_sum] at hsum
        have htel := Finset.sum_range_sub (fun i : ℕ ↦ W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z))
          (n + 1)
        simp only [Nat.cast_zero, zero_div, zero_smul, zero_sub, div_self hpos.ne', one_smul]
          at htel
        rw [htel] at hsum
        have htel2 := Finset.sum_range_sub
          (fun i : ℕ ↦ ⟪gradient W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z), x⟫_ℝ) (n + 1)
        simp only [Nat.cast_zero, zero_div, zero_smul, zero_sub, div_self hpos.ne', one_smul]
          at htel2
        have hshift : ∑ i ∈ Finset.range (n + 1),
              ⟪gradient W ((((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z), x⟫_ℝ -
            ∑ i ∈ Finset.range (n + 1),
              ⟪gradient W (((i : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z), x⟫_ℝ =
            ⟪gradient W (x - z), x⟫_ℝ - ⟪gradient W (-z), x⟫_ℝ := by
          rw [← Finset.sum_sub_distrib]; exact htel2
        have hmul :
            (1 / ((n + 1 : ℕ) : ℝ)) *
                ∑ i ∈ Finset.range (n + 1),
                  ⟪gradient W ((((i + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) • x - z), x⟫_ℝ -
              S n z =
            (1 / ((n + 1 : ℕ) : ℝ)) * (⟪gradient W (x - z), x⟫_ℝ - ⟪gradient W (-z), x⟫_ℝ) := by
          dsimp only [S]; rw [← mul_sub, hshift]
        linarith
      rw [abs_le]
      have h0 : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) := (one_div_pos.2 hpos).le
      have hdiff_nn : 0 ≤ ⟪gradient W (x - z), x⟫_ℝ - ⟪gradient W (-z), x⟫_ℝ := by
        have hm := inner_gradient_line_mono hε hW_diff hW_sc zero_le_one x z
        simpa only [zero_smul, zero_sub, one_smul] using sub_nonneg.2 hm
      rw [abs_of_nonneg hdiff_nn]
      constructor <;> linarith [mul_nonneg h0 hdiff_nn]
    have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) *
        |⟪gradient W (x - z), x⟫_ℝ - ⟪gradient W (-z), x⟫_ℝ|) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const
        |⟪gradient W (x - z), x⟫_ℝ - ⟪gradient W (-z), x⟫_ℝ|)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim
  exact aestronglyMeasurable_of_tendsto_ae atTop hS_meas (ae_of_all μ hS_tendsto)

private lemma integrable_sub_gradient [MeasurableSpace E]
    {μ : Measure E} {W : E → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W)
    (hint : ∀ x : E, Integrable (fun z ↦ gradient W (x - z)) μ) (x : E) :
    Integrable (fun z ↦ W (x - z) - W (-z)) μ := by
  have hm := aestronglyMeasurable_sub_gradient hε hW_diff hW_sc hint x
  have h0 : Integrable (fun z ↦ ⟪gradient W (-z), x⟫_ℝ) μ := by
    simpa only [zero_sub, innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ x).integrable_comp (hint 0)
  have hx : Integrable (fun z ↦ ⟪gradient W (x - z), x⟫_ℝ) μ := by
    simpa only [innerSL_apply_apply, real_inner_comm] using
      (innerSL ℝ x).integrable_comp (hint x)
  refine (h0.norm.add hx.norm).mono' hm (.of_forall fun z ↦ ?_)
  have hs := strongConvexOn_gradient_secant_line hε hW_diff hW_sc 0 1 x z
  simp only [sub_zero, one_mul, zero_smul, zero_sub, one_smul] at hs
  change ‖W (x - z) - W (-z)‖ ≤ ‖⟪gradient W (-z), x⟫_ℝ‖ + ‖⟪gradient W (x - z), x⟫_ℝ‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor
  · linarith [neg_le_abs ⟪gradient W (-z), x⟫_ℝ, abs_nonneg ⟪gradient W (x - z), x⟫_ℝ]
  · linarith [le_abs_self ⟪gradient W (x - z), x⟫_ℝ, abs_nonneg ⟪gradient W (-z), x⟫_ℝ]

/-- **Invertibility of `∇ W ⋆ μ`** (`lem:grad_w_invertible`, `appendix/mirror_descent.tex:71–84`):
when `ε > 0`, `x ↦ ∫ z, gradient W (x - z) ∂μ` is bijective on `E`. -/
theorem bijective_integral_gradient_sub [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {W : E → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W)
    (hint : ∀ x : E, Integrable (fun z ↦ gradient W (x - z)) μ) :
    Function.Bijective (fun x ↦ ∫ z, gradient W (x - z) ∂μ) := by
  let φ : E → ℝ := fun x ↦ ∫ z, (W (x - z) - W (-z)) ∂μ
  have hint_φ : ∀ x : E, Integrable (fun z ↦ W (x - z) - W (-z)) μ :=
    integrable_sub_gradient hε hW_diff hW_sc hint
  have hφ_sc : StrongConvexOn Set.univ ε φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hpt : ∀ z : E, W ((a • x + b • y) - z) - W (-z) ≤
        a * (W (x - z) - W (-z)) + b * (W (y - z) - W (-z)) -
          ε / 2 * a * b * ‖x - y‖ ^ 2 := fun z ↦ by
      have hw := hW_sc.2 (mem_univ (x - z)) (mem_univ (y - z)) ha hb hab
      dsimp only at hw
      simp only [smul_eq_mul] at hw
      have hcomb : a • (x - z) + b • (y - z) = (a • x + b • y) - z := by
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
      have hdiff : (x - z) - (y - z) = x - y := by abel
      rw [hcomb, hdiff] at hw
      have hW0 : a * W (-z) + b * W (-z) = W (-z) := by linear_combination W (-z) * hab
      have hterm : ε / 2 * a * b * ‖x - y‖ ^ 2 = a * b * (ε / 2 * ‖x - y‖ ^ 2) := by ring
      linarith
    have hle := integral_mono_ae (hint_φ (a • x + b • y))
      ((((hint_φ x).const_mul a).add ((hint_φ y).const_mul b)).sub (integrable_const _))
      (.of_forall hpt)
    have hsub := integral_sub (((hint_φ x).const_mul a).add ((hint_φ y).const_mul b))
      (integrable_const (ε / 2 * a * b * ‖x - y‖ ^ 2))
    have hadd := integral_add ((hint_φ x).const_mul a) ((hint_φ y).const_mul b)
    dsimp only [Pi.sub_apply, Pi.add_apply] at hsub hadd
    rw [hadd, integral_const_mul, integral_const_mul, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hsub
    dsimp only; simp only [smul_eq_mul]
    refine hle.trans_eq (hsub.trans ?_)
    ring
  have hφ_super : VariationalAnalysis.IsSupercoercive (fun x : E ↦ (φ x : EReal)) := by
    let g0 : E := ∫ z, gradient W (-z) ∂μ
    intro M
    refine ⟨max 1 ((2 / ε) * (M + ‖g0‖)), fun x hx ↦ ?_⟩
    have hpt : ∀ z : E, ⟪gradient W (-z), x⟫_ℝ + ε / 2 * ‖x‖ ^ 2 ≤ W (x - z) - W (-z) := by
      intro z
      have hs := strongConvexOn_gradient_secant hW_diff hW_sc (-z) (x - z)
      rw [show (x - z) - (-z) = x by abel] at hs
      linarith
    have h0_int : Integrable (fun z ↦ ⟪gradient W (-z), x⟫_ℝ) μ := by
      simpa only [zero_sub, innerSL_apply_apply, real_inner_comm] using
        (innerSL ℝ x).integrable_comp (hint 0)
    have hle := integral_mono_ae (h0_int.add (integrable_const (ε / 2 * ‖x‖ ^ 2)))
      (hint_φ x) (.of_forall hpt)
    have hcomm : ∫ z, ⟪gradient W (-z), x⟫_ℝ ∂μ = ⟪g0, x⟫_ℝ := by
      simpa only [zero_sub, Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        ((innerSL ℝ x).integral_comp_comm (hint 0))
    have hadd := integral_add h0_int (integrable_const (ε / 2 * ‖x‖ ^ 2))
    rw [hcomm, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, one_smul] at hadd
    have hle' : ⟪g0, x⟫_ℝ + ε / 2 * ‖x‖ ^ 2 ≤ φ x := hadd.symm.trans_le hle
    have hcs : -(‖g0‖ * ‖x‖) ≤ ⟪g0, x⟫_ℝ := by
      have h1 := abs_real_inner_le_norm g0 x
      linarith [neg_abs_le ⟪g0, x⟫_ℝ]
    have h1 : 1 ≤ ‖x‖ := (le_max_left 1 _).trans hx
    have h2 : (2 / ε) * (M + ‖g0‖) ≤ ‖x‖ := (le_max_right 1 _).trans hx
    have h3 : M + ‖g0‖ ≤ (ε / 2) * ‖x‖ := by
      have hm := mul_le_mul_of_nonneg_left h2 (div_nonneg hε.le zero_le_two)
      rwa [show (ε / 2) * ((2 / ε) * (M + ‖g0‖)) = M + ‖g0‖ by field_simp [hε.ne']] at hm
    have h4 : (M + ‖g0‖) * ‖x‖ ≤ (ε / 2) * ‖x‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg x)
    exact EReal.coe_le_coe_iff.2 (by nlinarith)
  have hφ_gd : ∀ x : E, HasGateauxDerivAt φ (innerSL ℝ (∫ z, gradient W (x - z) ∂μ)) x := by
    intro x v
    let q : ℝ → E → ℝ := fun t z ↦ t⁻¹ * (W ((x + t • v) - z) - W (x - z))
    let bound : E → ℝ := fun z ↦
      ‖⟪gradient W ((x + v) - z), v⟫_ℝ‖ + ‖⟪gradient W ((x - v) - z), v⟫_ℝ‖
    have hbound_int : Integrable bound μ := by
      have hplus : Integrable (fun z ↦ ⟪gradient W ((x + v) - z), v⟫_ℝ) μ := by
        simpa only [innerSL_apply_apply, real_inner_comm] using
          (innerSL ℝ v).integrable_comp (hint (x + v))
      have hminus : Integrable (fun z ↦ ⟪gradient W ((x - v) - z), v⟫_ℝ) μ := by
        simpa only [innerSL_apply_apply, real_inner_comm] using
          (innerSL ℝ v).integrable_comp (hint (x - v))
      exact hplus.norm.add hminus.norm
    have hq_meas : ∀ᶠ t in 𝓝[≠] (0 : ℝ), AEStronglyMeasurable (q t) μ :=
      Eventually.of_forall fun t ↦ by
        have heq : q t = fun z ↦
            t⁻¹ * ((W ((x + t • v) - z) - W (-z)) - (W (x - z) - W (-z))) := by
          ext z; ring
        rw [heq]
        exact ((hint_φ (x + t • v)).sub (hint_φ x)).aestronglyMeasurable.const_mul t⁻¹
    have hq_bound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ z ∂μ, ‖q t z‖ ≤ bound z := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∩ ({(0 : ℝ)}ᶜ) ∈ 𝓝[≠] (0 : ℝ) :=
        inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num)))
          self_mem_nhdsWithin
      filter_upwards [hmem] with t ht
      refine .of_forall fun z ↦ ?_
      rcases ht with ⟨⟨ht_gt, ht_lt⟩, ht_ne⟩
      have hl : ∀ s : ℝ, s • v - (z - x) = (x + s • v) - z := fun s ↦ by abel
      have hlo_hi : ⟪gradient W ((x - v) - z), v⟫_ℝ ≤ q t z ∧
          q t z ≤ ⟪gradient W ((x + v) - z), v⟫_ℝ := by
        rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
        · have hs := strongConvexOn_gradient_secant_line hε hW_diff hW_sc t 0 v (z - x)
          rw [hl t, hl 0, zero_smul, add_zero, zero_sub] at hs
          have hmul : (-t) * q t z = W (x - z) - W ((x + t • v) - z) := by
            simp only [q]; field_simp [ht_neg.ne]; ring
          have hdiv1 : ⟪gradient W ((x + t • v) - z), v⟫_ℝ ≤ q t z :=
            (mul_le_mul_iff_right₀ (neg_pos.2 ht_neg)).1 (hs.1.trans_eq hmul.symm)
          have hdiv2 : q t z ≤ ⟪gradient W (x - z), v⟫_ℝ :=
            (mul_le_mul_iff_right₀ (neg_pos.2 ht_neg)).1 (hmul.trans_le hs.2)
          have hm1 : ⟪gradient W ((x - v) - z), v⟫_ℝ ≤
              ⟪gradient W ((x + t • v) - z), v⟫_ℝ := by
            have hm := inner_gradient_line_mono hε hW_diff hW_sc (by linarith : (-1 : ℝ) ≤ t) v
              (z - x)
            rw [hl (-1), hl t, neg_one_smul, ← sub_eq_add_neg] at hm
            exact hm
          have hm2 : ⟪gradient W (x - z), v⟫_ℝ ≤ ⟪gradient W ((x + v) - z), v⟫_ℝ := by
            have hm := inner_gradient_line_mono hε hW_diff hW_sc zero_le_one v (z - x)
            rw [hl 0, hl 1, zero_smul, add_zero, one_smul] at hm
            exact hm
          exact ⟨hm1.trans hdiv1, hdiv2.trans hm2⟩
        · have hs := strongConvexOn_gradient_secant_line hε hW_diff hW_sc 0 t v (z - x)
          rw [hl 0, hl t, zero_smul, add_zero, sub_zero] at hs
          have hmul : t * q t z = W ((x + t • v) - z) - W (x - z) := by
            simp only [q]; field_simp [ht_pos.ne']
          have hdiv1 : ⟪gradient W (x - z), v⟫_ℝ ≤ q t z :=
            (mul_le_mul_iff_right₀ ht_pos).1 (hs.1.trans_eq hmul.symm)
          have hdiv2 : q t z ≤ ⟪gradient W ((x + t • v) - z), v⟫_ℝ :=
            (mul_le_mul_iff_right₀ ht_pos).1 (hmul.trans_le hs.2)
          have hm1 : ⟪gradient W ((x - v) - z), v⟫_ℝ ≤ ⟪gradient W (x - z), v⟫_ℝ := by
            have hm := inner_gradient_line_mono hε hW_diff hW_sc (by norm_num : (-1 : ℝ) ≤ 0) v
              (z - x)
            rw [hl (-1), hl 0, neg_one_smul, ← sub_eq_add_neg, zero_smul, add_zero] at hm
            exact hm
          have hm2 : ⟪gradient W ((x + t • v) - z), v⟫_ℝ ≤
              ⟪gradient W ((x + v) - z), v⟫_ℝ := by
            have hm := inner_gradient_line_mono hε hW_diff hW_sc ht_lt.le v (z - x)
            rw [hl t, hl 1, one_smul] at hm
            exact hm
          exact ⟨hm1.trans hdiv1, hdiv2.trans hm2⟩
      rw [Real.norm_eq_abs, abs_le]
      dsimp only [bound]
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      constructor
      · linarith [neg_le_abs ⟪gradient W ((x - v) - z), v⟫_ℝ,
          abs_nonneg ⟪gradient W ((x + v) - z), v⟫_ℝ]
      · linarith [le_abs_self ⟪gradient W ((x + v) - z), v⟫_ℝ,
          abs_nonneg ⟪gradient W ((x - v) - z), v⟫_ℝ]
    have hq_lim : ∀ᵐ z ∂μ, Tendsto (fun t ↦ q t z) (𝓝[≠] 0) (𝓝 ⟪gradient W (x - z), v⟫_ℝ) :=
      .of_forall fun z ↦ by
        have hline : HasDerivAt (fun t : ℝ ↦ W ((x + t • v) - z))
            ⟪gradient W (x - z), v⟫_ℝ 0 := by
          have ha : HasDerivAt (fun t : ℝ ↦ (x + t • v) - z) v 0 := by
            have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
            simpa only [id_eq, one_smul, zero_smul, add_zero] using h.sub_const z
          have hfW : HasFDerivAt W (fderiv ℝ W (x - z)) (x + (0 : ℝ) • v - z) := by
            rw [zero_smul, add_zero]
            exact (hW_diff (x - z)).hasFDerivAt
          have hg := hfW.comp_hasDerivAt (0 : ℝ) ha
          rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply] at hg
          exact hg
        have hsl := hline.tendsto_slope_zero
        simpa only [q, zero_add, zero_smul, add_zero, smul_eq_mul] using hsl
    have htend := tendsto_integral_filter_of_dominated_convergence bound hq_meas hq_bound
      hbound_int hq_lim
    have heq_int : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
        ∫ z, q t z ∂μ = t⁻¹ * (φ (x + t • v) - φ x) := by
      filter_upwards [self_mem_nhdsWithin] with t _
      have hsub : φ (x + t • v) - φ x = ∫ z, (W ((x + t • v) - z) - W (x - z)) ∂μ := by
        rw [← integral_sub (hint_φ (x + t • v)) (hint_φ x)]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only [Pi.sub_apply]; ring
      rw [hsub, ← integral_const_mul]
    have hcomm : ∫ z, ⟪gradient W (x - z), v⟫_ℝ ∂μ = ⟪∫ z, gradient W (x - z) ∂μ, v⟫_ℝ := by
      simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm] using
        ((innerSL ℝ v).integral_comp_comm (hint x))
    rw [hcomm] at htend
    change HasDerivAt (fun t : ℝ ↦ φ (x + t • v)) ((innerSL ℝ (∫ z, gradient W (x - z) ∂μ)) v) 0
    rw [hasDerivAt_iff_tendsto_slope_zero, innerSL_apply_apply]
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using htend.congr' heq_int
  have hgrad_eq : gateauxGrad φ = fun x ↦ ∫ z, gradient W (x - z) ∂μ :=
    funext fun x ↦ gateauxGrad_eq_of_hasGateauxDerivAt (hφ_gd x)
  rw [← hgrad_eq]
  exact gateauxGrad_bijective (strictConvexOn_of_strongConvexOn hε hφ_sc) hφ_super
    fun x ↦ (hφ_gd x).gateauxDifferentiableAt

/-- **Injectivity of `∇ W ⋆ μ`** (`lem:grad_w_invertible`, `appendix/mirror_descent.tex:71–84`):
when `ε > 0`, `x ↦ ∫ z, gradient W (x - z) ∂μ` is injective. -/
theorem injective_integral_gradient_sub [MeasurableSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {W : E → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hW_diff : Differentiable ℝ W) (hW_sc : StrongConvexOn Set.univ ε W)
    (hint : ∀ x : E, Integrable (fun z ↦ gradient W (x - z)) μ) :
    Function.Injective (fun x ↦ ∫ z, gradient W (x - z) ∂μ) :=
  (bijective_integral_gradient_sub hε hW_diff hW_sc hint).injective

/-- **Invertibility of `∇ log ρ` for log-strongly-concave densities** (`lem:grad_h_invertible`,
`appendix/mirror_descent.tex:86–92`): when `ρ(x) = Z⁻¹ exp(-V(x))` with `Z > 0` and `V`
`ε`-strongly convex (`ε > 0`), `gradient (fun x ↦ Real.log (Z⁻¹ * Real.exp (-V x)))` is
bijective on `E`. -/
theorem bijective_gradient_log_mul_exp_neg {V : E → ℝ} {Z ε : ℝ}
    (hZ : 0 < Z) (hε : 0 < ε) (hV_diff : Differentiable ℝ V)
    (hV_sc : StrongConvexOn Set.univ ε V) :
    Function.Bijective (gradient (fun x ↦ Real.log (Z⁻¹ * Real.exp (-V x)))) := by
  have heq : (fun x ↦ Real.log (Z⁻¹ * Real.exp (-V x))) = fun x ↦ Real.log Z⁻¹ + (-V x) := by
    ext x
    rw [Real.log_mul (inv_ne_zero hZ.ne') (Real.exp_ne_zero _), Real.log_exp]
  have hgrad : gradient (fun x ↦ Real.log (Z⁻¹ * Real.exp (-V x))) = fun x ↦ -gradient V x := by
    ext x
    rw [heq]
    have hf : HasFDerivAt (fun z ↦ Real.log Z⁻¹ + (-V z)) (-(fderiv ℝ V x)) x :=
      hV_diff.differentiableAt.hasFDerivAt.neg.const_add (Real.log Z⁻¹)
    rw [gradient, gradient, hf.fderiv, map_neg]
  rw [hgrad]
  obtain ⟨_, _, hleft, hright, _, _⟩ :=
    hasGradientAt_fenchelConjReal_of_strongConvexOn hε hV_sc hV_diff
  exact Function.bijective_iff_has_inverse.2
    ⟨fun y ↦ gradient (fenchelConjReal V) (-y),
      fun x ↦ by simp [hleft x], fun y ↦ by simp [hright (-y)]⟩

/-- **Injectivity of `∇ log ρ` for log-strongly-concave densities** (`lem:grad_h_invertible`,
`appendix/mirror_descent.tex:86–92`): when `ρ(x) = Z⁻¹ exp(-V(x))` with `Z > 0` and `V`
`ε`-strongly convex (`ε > 0`), `gradient (fun x ↦ Real.log (Z⁻¹ * Real.exp (-V x)))` is
injective. -/
theorem injective_gradient_log_mul_exp_neg {V : E → ℝ} {Z ε : ℝ}
    (hZ : 0 < Z) (hε : 0 < ε) (hV_diff : Differentiable ℝ V)
    (hV_sc : StrongConvexOn Set.univ ε V) :
    Function.Injective (gradient (fun x ↦ Real.log (Z⁻¹ * Real.exp (-V x)))) :=
  (bijective_gradient_log_mul_exp_neg hZ hε hV_diff hV_sc).injective

end MirrorMapInvertibility

end BregmanOptimalTransport

end Papers.arxiv_2406_08938
