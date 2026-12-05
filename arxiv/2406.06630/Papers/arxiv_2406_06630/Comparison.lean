module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Aigner, Marcus Waurick, "A simple
   way to well-posedness in H1 of a delay differential equation from cell biology",
   arXiv:2406.06630, https://arxiv.org/abs/2406.06630, DOI:
   https://doi.org/10.1016/j.jde.2025.113241. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SobolevDelay.Continuation
public import Papers.arxiv_2406_06630.RightHandSide

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Outlook Comparison: Positivity-Domain Local and Maximal Well-Posedness

Section 4 of Bernhard Aigner and Marcus Waurick (`arXiv:2406.06630`, lines 696–723) compares
their $H^1$ well-posedness framework with the positivity-restricted local existence and maximal
continuation theorem of Balázs, Getto, and Röst (`\label{AssumptionsGetto}`, lines 699–713;
`[Getto2021, thm. 4.10]`, lines 715–717). Under standard Lean axioms, this module formalizes
`IsGetto2021Assumptions`, constructs a $C^1$-clamped global truncation satisfying
`IsGlobalBasicAssumptions` for every $R > 0$, proves radius-independence of `gettoRHS` and
invariance of $\mathbb{R}_+^2$, and proves local existence, uniqueness, and maximal
non-continuable continuation from nonnegative Lipschitz prehistories. Source discrepancies: None.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_06630

local instance instArxiv2406ComparisonIsFiniteMeasureRestrictIoo (a b : ℝ) :
    IsFiniteMeasure
      (volume.restrict ((⟨Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) : Set ℝ)) := ⟨by simp⟩

local notation:max "IVec" => ODE.IntervalH1Vec (Fin 2)
local notation:max "vRep" => ODE.intervalH1VecRepL
local notation:max "wRep" => TauCeti.W1p.intervalRepresentativeL
local notation:max "mHor" => maturationHorizon

/-! ### 1. Positivity-Domain Assumptions -/

/-- Positivity-restricted domain $\overline{\mathcal{B}(x_2, b)} \times \mathbb{R}_+$. -/
def maturationDomainGetto (x₂ b : ℝ) : Set (ℝ × ℝ) := Metric.closedBall x₂ b ×ˢ Ici 0
theorem maturationDomainGetto_def (x₂ b : ℝ) :
    maturationDomainGetto x₂ b = Metric.closedBall x₂ b ×ˢ Ici 0 := by rfl
@[simp, grind =] theorem mem_maturationDomainGetto_iff {x₂ b : ℝ} {p : ℝ × ℝ} :
    p ∈ maturationDomainGetto x₂ b ↔ p.1 ∈ Metric.closedBall x₂ b ∧ 0 ≤ p.2 := by rfl

/-- First-coordinate derivative of `g : ℝ × ℝ → ℝ` restricted within `Metric.closedBall x₂ b`. -/
def partialDerivFstWithin (x₂ b : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun u ↦ g (u, p.2)) (Metric.closedBall x₂ b) p.1

theorem partialDerivFstWithin_def (x₂ b : ℝ) (g : ℝ × ℝ → ℝ) :
    partialDerivFstWithin x₂ b g =
      fun p ↦ derivWithin (fun u ↦ g (u, p.2)) (Metric.closedBall x₂ b) p.1 := by rfl

@[simp, grind =] theorem partialDerivFstWithin_apply (x₂ b : ℝ) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialDerivFstWithin x₂ b g p =
      derivWithin (fun u ↦ g (u, p.2)) (Metric.closedBall x₂ b) p.1 := by rfl

/-- Positivity-domain regularity and sign hypotheses of Balázs, Getto, and Röst on $\mathbb{R}_+$
and $\mathcal{D}_g = \overline{\mathcal{B}(x_2, b)} \times \mathbb{R}_+$. -/
def IsGetto2021Assumptions (x₁ x₂ b ε K : ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) : Prop :=
  (0 < b ∧ 0 < ε ∧ x₂ - x₁ ∈ Ioo 0 (mHor b K * ε)) ∧ LocallyLipschitzOn (Ici 0) q ∧
    (LocallyLipschitzOn (Ici 0) β ∧ ∀ z ∈ Ici (0 : ℝ), 0 ≤ β z) ∧
    LocallyLipschitzOn (maturationDomainGetto x₂ b) d ∧
    (LocallyLipschitzOn (maturationDomainGetto x₂ b) g ∧
      (∀ p ∈ maturationDomainGetto x₂ b, ε ≤ g p ∧ g p ≤ K) ∧
      (∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ Ici (0 : ℝ),
        DifferentiableWithinAt ℝ (fun u ↦ g (u, z)) (Metric.closedBall x₂ b) x) ∧
      LocallyLipschitzOn (maturationDomainGetto x₂ b) (partialDerivFstWithin x₂ b g))

theorem isGetto2021Assumptions_def (x₁ x₂ b ε K : ℝ) (q β : ℝ → ℝ) (d g : ℝ × ℝ → ℝ) :
    IsGetto2021Assumptions x₁ x₂ b ε K q β d g =
      ((0 < b ∧ 0 < ε ∧ x₂ - x₁ ∈ Ioo 0 (mHor b K * ε)) ∧ LocallyLipschitzOn (Ici 0) q ∧
        (LocallyLipschitzOn (Ici 0) β ∧ ∀ z ∈ Ici (0 : ℝ), 0 ≤ β z) ∧
        LocallyLipschitzOn (maturationDomainGetto x₂ b) d ∧
        (LocallyLipschitzOn (maturationDomainGetto x₂ b) g ∧
          (∀ p ∈ maturationDomainGetto x₂ b, ε ≤ g p ∧ g p ≤ K) ∧
          (∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ Ici (0 : ℝ),
            DifferentiableWithinAt ℝ (fun u ↦ g (u, z)) (Metric.closedBall x₂ b) x) ∧
          LocallyLipschitzOn (maturationDomainGetto x₂ b) (partialDerivFstWithin x₂ b g))) := by
  rfl

@[simp, grind =] theorem isGetto2021Assumptions_iff {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ}
    {d g : ℝ × ℝ → ℝ} : IsGetto2021Assumptions x₁ x₂ b ε K q β d g ↔
      (0 < b ∧ 0 < ε ∧ x₂ - x₁ ∈ Ioo 0 (mHor b K * ε)) ∧ LocallyLipschitzOn (Ici 0) q ∧
        (LocallyLipschitzOn (Ici 0) β ∧ ∀ z ∈ Ici (0 : ℝ), 0 ≤ β z) ∧
        LocallyLipschitzOn (maturationDomainGetto x₂ b) d ∧
        (LocallyLipschitzOn (maturationDomainGetto x₂ b) g ∧
          (∀ p ∈ maturationDomainGetto x₂ b, ε ≤ g p ∧ g p ≤ K) ∧
          (∀ x ∈ Metric.closedBall x₂ b, ∀ z ∈ Ici (0 : ℝ),
            DifferentiableWithinAt ℝ (fun u ↦ g (u, z)) (Metric.closedBall x₂ b) x) ∧
          LocallyLipschitzOn (maturationDomainGetto x₂ b) (partialDerivFstWithin x₂ b g)) := by
  rfl

variable {x₁ x₂ b ε K : ℝ} {q β : ℝ → ℝ} {d g : ℝ × ℝ → ℝ}
local notation:max "Assump" => IsGetto2021Assumptions x₁ x₂ b ε K q β d g

theorem IsGetto2021Assumptions.pos_b (h : Assump) : 0 < b := h.1.1
theorem IsGetto2021Assumptions.pos_eps (h : Assump) : 0 < ε := h.1.2.1
theorem IsGetto2021Assumptions.sub_mem_Ioo (h : Assump) : x₂ - x₁ ∈ Ioo 0 (mHor b K * ε) :=
  h.1.2.2
theorem IsGetto2021Assumptions.locallyLipschitzOn_q (h : Assump) : LocallyLipschitzOn (Ici 0) q :=
  h.2.1
theorem IsGetto2021Assumptions.locallyLipschitzOn_beta (h : Assump) :
    LocallyLipschitzOn (Ici 0) β := h.2.2.1.1
theorem IsGetto2021Assumptions.beta_nonneg (h : Assump) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ β z :=
  h.2.2.1.2 z hz
theorem IsGetto2021Assumptions.locallyLipschitzOn_d (h : Assump) :
    LocallyLipschitzOn (maturationDomainGetto x₂ b) d := h.2.2.2.1
theorem IsGetto2021Assumptions.locallyLipschitzOn_g (h : Assump) :
    LocallyLipschitzOn (maturationDomainGetto x₂ b) g := h.2.2.2.2.1
theorem IsGetto2021Assumptions.g_bounds (h : Assump) {p : ℝ × ℝ}
    (hp : p ∈ maturationDomainGetto x₂ b) : ε ≤ g p ∧ g p ≤ K := h.2.2.2.2.2.1 p hp
theorem IsGetto2021Assumptions.differentiableWithinAt_g_fst (h : Assump) {x z : ℝ}
    (hx : x ∈ Metric.closedBall x₂ b) (hz : 0 ≤ z) :
    DifferentiableWithinAt ℝ (fun u ↦ g (u, z)) (Metric.closedBall x₂ b) x :=
  h.2.2.2.2.2.2.1 x hx z hz
theorem IsGetto2021Assumptions.locallyLipschitzOn_partialDerivFstWithin (h : Assump) :
    LocallyLipschitzOn (maturationDomainGetto x₂ b) (partialDerivFstWithin x₂ b g) :=
  h.2.2.2.2.2.2.2
theorem IsGetto2021Assumptions.eps_le_K (h : Assump) : ε ≤ K := by
  have hp₀ : (x₂, (0 : ℝ)) ∈ maturationDomainGetto x₂ b :=
    mem_maturationDomainGetto_iff.mpr ⟨Metric.mem_closedBall_self h.pos_b.le, le_rfl⟩
  exact (h.g_bounds hp₀).1.trans (h.g_bounds hp₀).2
theorem IsGetto2021Assumptions.pos_K (h : Assump) : 0 < K := h.pos_eps.trans_le h.eps_le_K
theorem IsGetto2021Assumptions.pos_horizon (h : Assump) : 0 < mHor b K :=
  maturationHorizon_pos h.pos_b h.pos_K
theorem IsGetto2021Assumptions.lt_x (h : Assump) : x₁ < x₂ := sub_pos.mp h.sub_mem_Ioo.1
theorem IsGetto2021Assumptions.sub_lt_horizon_mul_eps (h : Assump) : x₂ - x₁ < mHor b K * ε :=
  h.sub_mem_Ioo.2
theorem IsGetto2021Assumptions.sub_lt_b (h : Assump) : x₂ - x₁ < b :=
  h.sub_lt_horizon_mul_eps.trans_le ((mul_le_mul_of_nonneg_left h.eps_le_K
    h.pos_horizon.le).trans_eq (maturationHorizon_mul h.pos_K.ne'))

local notation:max "hNeg(" h ")" => neg_lt_zero.mpr (IsGetto2021Assumptions.pos_horizon h)

/-- The Hill-type cell-biology rates satisfy `IsGetto2021Assumptions` with `[x₁, x₂] = [0, 1]`,
`b = 4`, `ε = 1`, `K = 2`, and horizon `h = 2`. -/
theorem isGetto2021Assumptions_bio : IsGetto2021Assumptions 0 1 4 1 2
    bioGrowthRate bioMaturationInflow bioProgenitorNetRate bioMaturationSpeed := by
  have hb := isGlobalBasicAssumptions_bio.isBasicAssumptions
  obtain ⟨Lg, hLg⟩ := hb.exists_lipschitzOnWith_g
  rw [univ_prod_univ, lipschitzOnWith_univ] at hLg
  have hd_cd : ContDiff ℝ 1 bioProgenitorNetRate := (funext bioProgenitorNetRate_def) ▸
    contDiff_const.div ((contDiff_const.add (contDiff_fst.pow 2)).add (contDiff_snd.pow 2))
      fun _ ↦ by positivity
  have hpart_within_zero : partialDerivFstWithin 1 4 bioMaturationSpeed = fun _ ↦ 0 := by
    ext p
    rw [partialDerivFstWithin_apply, Real.closedBall_eq_Icc]
    simp only [bioMaturationSpeed_apply]
    by_cases hp : p.1 ∈ Icc ((1 : ℝ) - 4) (1 + 4)
    · exact (hasDerivWithinAt_const p.1 _ _).derivWithin (uniqueDiffOn_Icc (by norm_num) p.1 hp)
    · rw [derivWithin_zero_of_notMem_closure (by rwa [isClosed_Icc.closure_eq])]
  refine isGetto2021Assumptions_iff.mpr ⟨⟨hb.pos_b, hb.pos_eps, hb.sub_mem_Ioo⟩,
    hb.locallyLipschitzOn_q.mono (subset_univ _),
    ⟨hb.locallyLipschitzOn_beta.mono (subset_univ _), fun z _ ↦ by
      rw [bioMaturationInflow_apply]; positivity⟩, hd_cd.locallyLipschitz.locallyLipschitzOn,
    ⟨hLg.locallyLipschitz.locallyLipschitzOn, fun p hp ↦ hb.g_bounds p.1 hp.1 p.2 (mem_univ _),
      fun x _ z _ ↦ (hb.differentiableAt_g_fst x (mem_univ _) z
        (mem_univ _)).differentiableWithinAt,
      hpart_within_zero ▸ (LipschitzWith.const 0).locallyLipschitz.locallyLipschitzOn⟩⟩

/-! ### 2. Clamped Global-Regularity Truncation, Intrinsic RHS, and Positivity Invariance -/

/-- Nonnegative-clamped univariate rate $\hat{q}(z) = q(\max(z, 0))$. -/
def gettoClampQ (q : ℝ → ℝ) (z : ℝ) : ℝ := q (max z 0)
theorem gettoClampQ_def (q : ℝ → ℝ) : gettoClampQ q = fun z ↦ q (max z 0) := by rfl
@[simp, grind =] theorem gettoClampQ_apply (q : ℝ → ℝ) (z : ℝ) :
    gettoClampQ q z = q (max z 0) := by rfl

/-- Nonnegative-clamped inflow rate $\hat{\beta}(z) = \beta(\max(z, 0))$. -/
def gettoClampBeta (β : ℝ → ℝ) (z : ℝ) : ℝ := β (max z 0)
theorem gettoClampBeta_def (β : ℝ → ℝ) : gettoClampBeta β = fun z ↦ β (max z 0) := by rfl
@[simp, grind =] theorem gettoClampBeta_apply (β : ℝ → ℝ) (z : ℝ) :
    gettoClampBeta β z = β (max z 0) := by rfl

/-- Box-clamped net progenitor rate $\hat{d}_R(x, z)$. -/
def gettoClampD (hb : 0 < b) (x₂ : ℝ) {R : ℝ} (hR : 0 < R) (d : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  d ((projIcc (x₂ - b) (x₂ + b) (by linarith) p.1 : ℝ), (projIcc 0 R hR.le p.2 : ℝ))
theorem gettoClampD_def (hb : 0 < b) (x₂ : ℝ) {R : ℝ} (hR : 0 < R) (d : ℝ × ℝ → ℝ) :
    gettoClampD hb x₂ hR d = fun p ↦ d ((projIcc (x₂ - b) (x₂ + b) (by linarith) p.1 : ℝ),
      (projIcc 0 R hR.le p.2 : ℝ)) := by rfl
@[simp, grind =] theorem gettoClampD_apply (hb : 0 < b) (x₂ : ℝ) {R : ℝ} (hR : 0 < R)
    (d : ℝ × ℝ → ℝ) (x z : ℝ) : gettoClampD hb x₂ hR d (x, z) =
      d ((projIcc (x₂ - b) (x₂ + b) (by linarith) x : ℝ), (projIcc 0 R hR.le z : ℝ)) := by rfl

/-- Smoothly ramped $C^1$ clamping $\hat{g}_R(x, z)$ extending $g(x, \mathrm{proj}_{[0, R]}(z))$
outside $[x_2 - b, x_2 + b]$ with matching first partial derivative within
`Metric.closedBall x₂ b`. -/
def gettoClampG (hb : 0 < b) (x₂ : ℝ) {R : ℝ} (hR : 0 < R) (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  let xCl : ℝ := projIcc (x₂ - b) (x₂ + b) (by linarith) p.1
  g (xCl, (projIcc 0 R hR.le p.2 : ℝ)) +
    partialDerivFstWithin x₂ b g (xCl, (projIcc 0 R hR.le p.2 : ℝ)) * Real.sin (p.1 - xCl)
theorem gettoClampG_def (hb : 0 < b) (x₂ : ℝ) {R : ℝ} (hR : 0 < R) (g : ℝ × ℝ → ℝ) :
    gettoClampG hb x₂ hR g = fun p ↦ let xCl : ℝ := projIcc (x₂ - b) (x₂ + b) (by linarith) p.1
      g (xCl, (projIcc 0 R hR.le p.2 : ℝ)) +
        partialDerivFstWithin x₂ b g (xCl, (projIcc 0 R hR.le p.2 : ℝ)) * Real.sin (p.1 - xCl) :=
  by rfl
@[simp, grind =] theorem gettoClampG_apply (hb : 0 < b) (x₂ : ℝ) {R : ℝ} (hR : 0 < R)
    (g : ℝ × ℝ → ℝ) (x z : ℝ) : gettoClampG hb x₂ hR g (x, z) =
      let xCl : ℝ := projIcc (x₂ - b) (x₂ + b) (by linarith) x
      g (xCl, (projIcc 0 R hR.le z : ℝ)) +
        partialDerivFstWithin x₂ b g (xCl, (projIcc 0 R hR.le z : ℝ)) * Real.sin (x - xCl) := by
  rfl

private lemma mem_closedBall_iff_Icc {x : ℝ} :
    x ∈ Metric.closedBall x₂ b ↔ x ∈ Icc (x₂ - b) (x₂ + b) := by
  rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_le_iff, mem_Icc]; constructor <;>
    exact fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩
private lemma gettoClampG_of_mem_closedBall (hb : 0 < b) {R : ℝ} (hR : 0 < R) (g : ℝ × ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Metric.closedBall x₂ b) (z : ℝ) :
    gettoClampG hb x₂ hR g (x, z) = g (x, (projIcc 0 R hR.le z : ℝ)) := by
  rw [gettoClampG_apply, projIcc_of_mem (by linarith) (mem_closedBall_iff_Icc.mp hx)]; simp
private lemma locallyLipschitz_comp_max_zero {f : ℝ → ℝ} (hf : LocallyLipschitzOn (Ici 0) f) :
    LocallyLipschitz (fun z ↦ f (max z 0)) := fun z₀ ↦ by
  obtain ⟨Lf, hLf⟩ := (hf.mono Icc_subset_Ici_self).exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := 0) (b := |z₀| + 1))
  refine ⟨Lf, Metric.ball z₀ 1, Metric.ball_mem_nhds z₀ zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hm : ∀ w ∈ Metric.ball z₀ 1, max w 0 ∈ Icc 0 (|z₀| + 1) := fun w hw ↦ ⟨le_max_right _ _,
    max_le (by rw [Metric.mem_ball, Real.dist_eq] at hw
               linarith [abs_le.mp hw.le, le_abs_self z₀]) (by positivity)⟩
  exact (hLf.dist_le_mul _ (hm z₁ hz₁) _ (hm z₂ hz₂)).trans (mul_le_mul_of_nonneg_left
    (by simpa using (LipschitzWith.id.max_const (0 : ℝ)).dist_le_mul z₁ z₂) Lf.coe_nonneg)
private def gettoClampGDeriv (hb : 0 < b) (x₂ : ℝ) {R : ℝ} (hR : 0 < R) (g : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := let xCl : ℝ := projIcc (x₂ - b) (x₂ + b) (by linarith) p.1
  partialDerivFstWithin x₂ b g (xCl, (projIcc 0 R hR.le p.2 : ℝ)) * Real.cos (p.1 - xCl)
private lemma gettoClampGDeriv_of_mem_closedBall (hb : 0 < b) {R : ℝ} (hR : 0 < R) (g : ℝ × ℝ → ℝ)
    {x : ℝ} (hx : x ∈ Metric.closedBall x₂ b) (z : ℝ) :
    gettoClampGDeriv hb x₂ hR g (x, z) =
      partialDerivFstWithin x₂ b g (x, (projIcc 0 R hR.le z : ℝ)) := by
  dsimp only [gettoClampGDeriv]
  rw [projIcc_of_mem (by linarith) (mem_closedBall_iff_Icc.mp hx)]; simp

private lemma hasDerivAt_gettoClampG_fst (h_getto : Assump) {R : ℝ} (hR : 0 < R) (x z : ℝ) :
    HasDerivAt (fun u ↦ gettoClampG h_getto.pos_b x₂ hR g (u, z))
      (gettoClampGDeriv h_getto.pos_b x₂ hR g (x, z)) x := by
  let hb := h_getto.pos_b; let zR : ℝ := projIcc 0 R hR.le z
  have hd_side : ∀ (S : Set ℝ) (a : ℝ),
      (∀ w ∈ S, (projIcc (x₂ - b) (x₂ + b) (by linarith) w : ℝ) = a) → ∀ u ∈ S,
        HasDerivWithinAt (fun w ↦ gettoClampG hb x₂ hR g (w, z))
          (gettoClampGDeriv hb x₂ hR g (u, z)) S u := fun S a hpr u hu ↦ by
    have hr := (((Real.hasDerivAt_sin (u - a)).comp u ((hasDerivAt_id u).sub_const a)).const_mul
      (partialDerivFstWithin x₂ b g (a, zR))).const_add (g (a, zR))
    have hEq : ∀ w ∈ S, gettoClampG hb x₂ hR g (w, z) =
        g (a, zR) + partialDerivFstWithin x₂ b g (a, zR) * Real.sin (w - a) := fun w hw ↦ by
      rw [gettoClampG_apply]; dsimp only [zR]; rw [hpr w hw]
    convert hr.hasDerivWithinAt.congr hEq (hEq u hu) using 1
    dsimp only [gettoClampGDeriv, zR]; rw [hpr u hu]; ring
  have h_left := hd_side (Iic (x₂ - b)) (x₂ - b) fun w hw ↦
    congrArg Subtype.val (projIcc_of_le_left (by linarith) hw)
  have h_right := hd_side (Ici (x₂ + b)) (x₂ + b) fun w hw ↦
    congrArg Subtype.val (projIcc_of_right_le (by linarith) hw)
  have h_mid : ∀ u ∈ Icc (x₂ - b) (x₂ + b),
      HasDerivWithinAt (fun w ↦ gettoClampG hb x₂ hR g (w, z))
        (gettoClampGDeriv hb x₂ hR g (u, z)) (Icc (x₂ - b) (x₂ + b)) u := fun u hu ↦ by
    have hcb := mem_closedBall_iff_Icc.mpr hu
    rw [gettoClampGDeriv_of_mem_closedBall hb hR g hcb z, partialDerivFstWithin_apply,
      ← Real.closedBall_eq_Icc]
    have hdw :=
      (h_getto.differentiableWithinAt_g_fst hcb (projIcc 0 R hR.le z).2.1).hasDerivWithinAt
    rw [Real.closedBall_eq_Icc] at hdw ⊢
    exact hdw.congr
      (fun w hw ↦ gettoClampG_of_mem_closedBall hb hR g (mem_closedBall_iff_Icc.mpr hw) z)
      (gettoClampG_of_mem_closedBall hb hR g hcb z)
  rcases lt_trichotomy x (x₂ - b) with hlt | rfl | hgt
  · exact (h_left x hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · exact ((h_left _ le_rfl).union (h_mid _ ⟨le_rfl, by linarith⟩)).hasDerivAt (mem_of_superset
      (Iio_mem_nhds (by linarith : x₂ - b < x₂ + b)) fun w hw ↦
        (le_or_gt w (x₂ - b)).imp id fun hw' ↦ ⟨hw'.le, (mem_Iio.mp hw).le⟩)
  · rcases lt_trichotomy x (x₂ + b) with hmid | rfl | hfar
    · exact (h_mid x ⟨hgt.le, hmid.le⟩).hasDerivAt (Icc_mem_nhds hgt hmid)
    · exact ((h_mid _ ⟨by linarith, le_rfl⟩).union (h_right _ le_rfl)).hasDerivAt (mem_of_superset
        (Ioi_mem_nhds (by linarith : x₂ - b < x₂ + b)) fun w hw ↦
          (le_or_gt w (x₂ + b)).imp (fun hw' ↦ ⟨(mem_Ioi.mp hw).le, hw'⟩) le_of_lt)
    · exact (h_right x hfar.le).hasDerivAt (Ici_mem_nhds hfar)

/-- Every positive clamping radius `R > 0` turns `IsGetto2021Assumptions` into an instance of
`IsGlobalBasicAssumptions` via `(gettoClampQ, gettoClampBeta, gettoClampD, gettoClampG)`. -/
theorem IsGetto2021Assumptions.isGlobalBasicAssumptions_clamped (h_getto : Assump) {R : ℝ}
    (hR : 0 < R) : IsGlobalBasicAssumptions x₁ x₂ b ε K (gettoClampQ q) (gettoClampBeta β)
      (gettoClampD h_getto.pos_b x₂ hR d) (gettoClampG h_getto.pos_b x₂ hR g) := by
  let hb := h_getto.pos_b; have hab_b : x₂ - b ≤ x₂ + b := by linarith
  let Kbox : Set (ℝ × ℝ) := Metric.closedBall x₂ b ×ˢ Icc 0 R
  have hK_comp : IsCompact Kbox := isCompact_closedBall x₂ b |>.prod isCompact_Icc
  have hlipK : ∀ {f : ℝ × ℝ → ℝ}, LocallyLipschitzOn (maturationDomainGetto x₂ b) f →
      ∃ L, LipschitzOnWith L f Kbox := fun hf ↦
    (hf.mono (prod_mono_right Icc_subset_Ici_self)).exists_lipschitzOnWith_of_compact hK_comp
  obtain ⟨Ld, hLd⟩ := hlipK h_getto.locallyLipschitzOn_d
  obtain ⟨Lg, hLg⟩ := hlipK h_getto.locallyLipschitzOn_g
  obtain ⟨Ldg, hLdg⟩ := hlipK h_getto.locallyLipschitzOn_partialDerivFstWithin
  obtain ⟨p_m, -, hp_m⟩ := hK_comp.exists_isMaxOn
    ⟨(x₂, 0), Metric.mem_closedBall_self hb.le, left_mem_Icc.mpr hR.le⟩ hLdg.continuousOn.abs
  let Mdg : ℝ≥0 := ⟨|partialDerivFstWithin x₂ b g p_m|, abs_nonneg _⟩
  let clP (x z : ℝ) := ((projIcc (x₂ - b) (x₂ + b) hab_b x : ℝ), (projIcc 0 R hR.le z : ℝ))
  have hmem_K : ∀ x z : ℝ, clP x z ∈ Kbox := fun x z ↦
    ⟨mem_closedBall_iff_Icc.mpr (projIcc (x₂ - b) (x₂ + b) hab_b x).2, (projIcc 0 R hR.le z).2⟩
  have hp_dist : ∀ {a c : ℝ} (h : a ≤ c) (u v : ℝ),
      dist (projIcc a c h u : ℝ) (projIcc a c h v : ℝ) ≤ dist u v := fun h u v ↦ by
    simpa [Subtype.dist_eq] using (LipschitzWith.projIcc h).dist_le_mul u v
  have hlip_z : ∀ {f : ℝ × ℝ → ℝ} {L : ℝ≥0}, LipschitzOnWith L f Kbox → ∀ x z₁ z₂ : ℝ,
      |f (clP x z₁) - f (clP x z₂)| ≤ L * |z₁ - z₂| := fun {f L} hf x z₁ z₂ ↦ by
    have hb1 := hf.dist_le_mul _ (hmem_K x z₁) _ (hmem_K x z₂); have hdz := hp_dist hR.le z₁ z₂
    rw [Real.dist_eq, dist_prod_same_left, Real.dist_eq] at hb1; rw [Real.dist_eq] at hdz
    exact hb1.trans (mul_le_mul_of_nonneg_left hdz L.coe_nonneg)
  have hd_lip : LipschitzWith Ld (gettoClampD hb x₂ hR d) := LipschitzWith.of_dist_le_mul
    fun p₁ p₂ ↦ (hLd.dist_le_mul _ (hmem_K p₁.1 p₁.2) _ (hmem_K p₂.1 p₂.2)).trans
      (mul_le_mul_of_nonneg_left
        (max_le_max (hp_dist hab_b p₁.1 p₂.1) (hp_dist hR.le p₁.2 p₂.2)) Ld.coe_nonneg)
  have hg_lip_fst : ∀ z : ℝ, LipschitzWith Mdg (fun x ↦ gettoClampG hb x₂ hR g (x, z)) := fun z ↦
    lipschitzWith_of_nnNorm_deriv_le
      (fun x ↦ (hasDerivAt_gettoClampG_fst h_getto hR x z).differentiableAt) fun x ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        (hasDerivAt_gettoClampG_fst h_getto hR x z).deriv]; dsimp only [gettoClampGDeriv]
      rw [abs_mul]; exact (mul_le_mul (isMaxOn_iff.mp hp_m _ (hmem_K x z)) (Real.abs_cos_le_one _)
        (abs_nonneg _) Mdg.coe_nonneg).trans_eq (mul_one _)
  have hg_lip_snd : ∀ x : ℝ, LipschitzWith (Lg + Ldg) (fun z ↦ gettoClampG hb x₂ hR g (x, z)) :=
    fun x ↦ LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add, add_mul, gettoClampG_apply,
        gettoClampG_apply]; dsimp only
      set s := Real.sin (x - (projIcc (x₂ - b) (x₂ + b) hab_b x : ℝ))
      rw [show (g (clP x z₁) + partialDerivFstWithin x₂ b g (clP x z₁) * s) -
        (g (clP x z₂) + partialDerivFstWithin x₂ b g (clP x z₂) * s) =
          (g (clP x z₁) - g (clP x z₂)) +
            (partialDerivFstWithin x₂ b g (clP x z₁) -
              partialDerivFstWithin x₂ b g (clP x z₂)) * s by ring]
      exact (abs_add_le _ _).trans (add_le_add (hlip_z hLg x z₁ z₂) (by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
          (abs_nonneg _)).trans (by simpa only [mul_one] using hlip_z hLdg x z₁ z₂)))
  have hdg_snd : IsLocallySecondLipschitzOn univ univ
      (partialDerivFst (gettoClampG hb x₂ hR g)) :=
    isLocallySecondLipschitzOn_iff.mpr fun _ _ _ _ ↦ ⟨univ, univ_mem, Ldg, fun x z₁ z₂ _ _ ↦ by
      rw [partialDerivFst_apply, (hasDerivAt_gettoClampG_fst h_getto hR x z₁).deriv,
        partialDerivFst_apply, (hasDerivAt_gettoClampG_fst h_getto hR x z₂).deriv]
      dsimp only [gettoClampGDeriv]; rw [← sub_mul, abs_mul]
      exact (mul_le_mul (hlip_z hLdg x z₁ z₂) (Real.abs_cos_le_one _)
        (abs_nonneg _) (by positivity)).trans_eq (mul_one _)⟩
  refine isGlobalBasicAssumptions_iff.mpr
    ⟨locallyLipschitz_comp_max_zero h_getto.locallyLipschitzOn_q,
      locallyLipschitz_comp_max_zero h_getto.locallyLipschitzOn_beta, hd_lip.continuous,
      isLocallySecondLipschitzOn_of_locallyLipschitzOn hd_lip.locallyLipschitz.locallyLipschitzOn,
      ⟨Mdg + (Lg + Ldg), LipschitzWith.uncurry hg_lip_fst hg_lip_snd⟩,
      fun x z ↦ (hasDerivAt_gettoClampG_fst h_getto hR x z).differentiableAt, hdg_snd,
      h_getto.pos_b, h_getto.pos_eps, fun x hx y ↦ by
        rw [gettoClampG_of_mem_closedBall hb hR g hx y]
        exact h_getto.g_bounds ⟨hx, (projIcc 0 R hR.le y).2.1⟩, h_getto.sub_mem_Ioo⟩

private lemma vecRep_coord_le_norm {a c : ℝ} (hac : a < c) (u : IVec a c) (s : Icc a c)
    (i : Fin 2) : vRep hac u s i ≤ ‖vRep hac u‖ := (le_abs_self _).trans <| by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (vRep hac u s) i).trans ((vRep hac u).norm_coe_le_norm s)

/-- Canonical positive clamping radius $R(\Phi) = \|\Phi\|_{C([-h, 0])} + 1 > 0$. -/
def gettoClampRadius (h_getto : Assump) (Φ : IVec (-mHor b K) 0) : ℝ := ‖vRep hNeg(h_getto) Φ‖ + 1
theorem gettoClampRadius_def (h_getto : Assump) : gettoClampRadius h_getto =
    fun (Φ : IVec (-mHor b K) 0) ↦ ‖vRep hNeg(h_getto) Φ‖ + 1 := by rfl
@[simp, grind =] theorem gettoClampRadius_apply (h_getto : Assump) (Φ : IVec (-mHor b K) 0) :
    gettoClampRadius h_getto Φ = ‖vRep hNeg(h_getto) Φ‖ + 1 := by rfl
theorem gettoClampRadius_pos (h_getto : Assump) (Φ : IVec (-mHor b K) 0) :
    0 < gettoClampRadius h_getto Φ := by rw [gettoClampRadius_apply]; positivity

/-- Intrinsic positivity-domain right-hand side under `IsGetto2021Assumptions`. -/
def gettoRHS (h_getto : Assump) (μ : ℝ) (Φ : IVec (-mHor b K) 0) : Fin 2 → ℝ :=
  stemCellRHS (h_getto.isGlobalBasicAssumptions_clamped
    (gettoClampRadius_pos h_getto Φ)).isBasicAssumptions μ Φ
theorem gettoRHS_def (h_getto : Assump) (μ : ℝ) : gettoRHS h_getto μ = fun Φ ↦ stemCellRHS
    (h_getto.isGlobalBasicAssumptions_clamped
      (gettoClampRadius_pos h_getto Φ)).isBasicAssumptions μ Φ := by rfl
@[simp, grind =] theorem gettoRHS_apply (h_getto : Assump) (μ : ℝ) (Φ : IVec (-mHor b K) 0) :
    gettoRHS h_getto μ Φ = stemCellRHS (h_getto.isGlobalBasicAssumptions_clamped
      (gettoClampRadius_pos h_getto Φ)).isBasicAssumptions μ Φ := by rfl

private lemma stemCellRHS_clamped_eq_formula {R : ℝ} (h_getto : Assump) (hR : 0 < R) (μ : ℝ)
    {Φ : IVec (-mHor b K) 0}
    (hΦ : ∀ s : Icc (-mHor b K) 0, vRep hNeg(h_getto) Φ s 1 ∈ Icc 0 R) :
    let hR₀ := gettoClampRadius_pos h_getto Φ
    let hb₀ := (h_getto.isGlobalBasicAssumptions_clamped hR₀).isBasicAssumptions
    let φ := wRep hNeg(h_getto) (Φ 0); let ψ := wRep hNeg(h_getto) (Φ 1)
    let hψ_u : ∀ s : Icc (-mHor b K) 0, ψ s ∈ (univ : Set ℝ) := fun _ ↦ mem_univ _
    let τ := maturationDelay hb₀ ψ hψ_u
    let s0 : Icc (-mHor b K) 0 := ⟨0, ⟨hNeg(h_getto).le, le_rfl⟩⟩
    let sτ : Icc (-mHor b K) 0 := ⟨-τ, ⟨neg_le_neg (maturationDelay_mem_Icc hb₀ ψ hψ_u).2,
      neg_nonpos.mpr (maturationDelay_mem_Icc hb₀ ψ hψ_u).1⟩⟩
    let pt (s : ℝ) : ℝ × ℝ := (charFlow hb₀ ψ hψ_u s, ψ (backTime h_getto.pos_horizon.le s))
    stemCellRHS (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions μ Φ =
      Fin.cases (q (ψ s0) * φ s0) fun _ ↦ β (ψ sτ) * φ sτ * (g (x₂, ψ s0) *
        Real.exp (∫ s in (0 : ℝ)..τ, (d (pt s) - partialDerivFstWithin x₂ b g (pt s)))) -
        μ * ψ s0 := by
  intro hR₀ hb₀ φ ψ hψ_u τ s0 sτ pt
  let hbR := (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions
  have hψR : ∀ s, ψ s ∈ Icc 0 R := fun s ↦ by simpa only [ODE.intervalH1VecRepL_apply] using hΦ s
  have hψ₀ : ∀ s, ψ s ∈ Icc 0 (gettoClampRadius h_getto Φ) := fun s ↦ ⟨(hψR s).1, by
    rw [← ODE.intervalH1VecRepL_apply, gettoClampRadius_apply]
    linarith [vecRep_coord_le_norm hNeg(h_getto) Φ s 1]⟩
  have hy_eq : EqOn (charFlow hbR ψ hψ_u) (charFlow hb₀ ψ hψ_u) (Icc 0 (mHor b K)) :=
    eqOn_charFlow_of_hasDerivWithinAt hb₀ ψ hψ_u hb₀.pos_horizon.le le_rfl
      (charFlow_zero hbR ψ hψ_u) fun s hs ↦ by
      have hcb := charFlow_mem_closedBall hbR ψ hψ_u hs
      let st : Icc (-mHor b K) 0 := ⟨-s, ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩⟩
      have hd₁ := hasDerivWithinAt_charFlow hbR ψ hψ_u hs
      rwa [gettoClampG_of_mem_closedBall h_getto.pos_b hR g hcb,
        congrArg Subtype.val (projIcc_of_mem hR.le (hψR st)),
        ← congrArg Subtype.val (projIcc_of_mem hR₀.le (hψ₀ st)),
        ← gettoClampG_of_mem_closedBall h_getto.pos_b hR₀ g hcb] at hd₁
  have hτR_mem := maturationDelay_mem_Icc hbR ψ hψ_u
  have hτ_eq : maturationDelay hbR ψ hψ_u = τ := eq_maturationDelay_of_charFlow_eq hb₀ ψ hψ_u
    hτR_mem ((hy_eq hτR_mem).symm.trans (charFlow_maturationDelay_eq hbR ψ hψ_u))
  ext i; refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun k ↦ nomatch k) j) i
  · rw [stemCellRHS_zero, stemCellRHS₁_apply, gettoClampQ_apply, ODE.intervalH1VecRepL_apply,
      ODE.intervalH1VecRepL_apply]
    change q (max (ψ s0) 0) * φ s0 = q (ψ s0) * φ s0; rw [max_eq_left (hψR s0).1]
  · simp only [Fin.cases_succ]; rw [Fin.succ_zero_eq_one, stemCellRHS_one, stemCellRHS₂_apply]
    dsimp only; have hsτ_eq : (⟨-maturationDelayH1 hbR (Φ 1),
        ⟨neg_le_neg (maturationDelayH1_mem_Icc hbR (Φ 1)).2,
          neg_nonpos.mpr (maturationDelayH1_mem_Icc hbR (Φ 1)).1⟩⟩ : Icc (-mHor b K) 0) = sτ :=
      Subtype.ext (congrArg Neg.neg ((maturationDelayH1_eq hbR (subset_univ _)).trans hτ_eq))
    rw [(evalMaturationDelay_apply hbR (Φ 1)).trans (congrArg ψ hsτ_eq), hsτ_eq,
      gettoClampBeta_apply, max_eq_left (hψR sτ).1, maturationFactor_eq hbR (subset_univ _),
      maturationFactorC0_def, maturationExponentC0_def, hτ_eq,
      gettoClampG_of_mem_closedBall h_getto.pos_b hR g
        (Metric.mem_closedBall_self (x := x₂) h_getto.pos_b.le),
      congrArg Subtype.val (projIcc_of_mem hR.le (hψR s0)),
      ODE.intervalH1VecRepL_apply, ODE.intervalH1VecRepL_apply]
    congr 4; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hτ_m := maturationDelay_mem_Icc hb₀ ψ hψ_u; rw [uIcc_of_le hτ_m.1] at hs
    have hs_c : s ∈ Icc 0 (mHor b K) := ⟨hs.1, hs.2.trans hτ_m.2⟩
    have hcb := charFlow_mem_closedBall hb₀ ψ hψ_u hs_c
    let sb := backTime h_getto.pos_horizon.le s
    rw [hy_eq hs_c, gettoClampD_apply, congrArg Subtype.val (projIcc_of_mem
      (by linarith [h_getto.pos_b]) (mem_closedBall_iff_Icc.mp hcb)),
      congrArg Subtype.val (projIcc_of_mem hR.le (hψR sb)), partialDerivFst_apply,
      (hasDerivAt_gettoClampG_fst h_getto hR _ _).deriv,
      gettoClampGDeriv_of_mem_closedBall h_getto.pos_b hR g hcb,
      congrArg Subtype.val (projIcc_of_mem hR.le (hψR sb))]

/-- On nonnegative mature-cell histories, `gettoRHS` evaluates `q, β, d, g, D₁ g` strictly inside
their un-clamped domains `Ici 0` and `maturationDomainGetto x₂ b`. -/
theorem gettoRHS_eq_unclamped_of_nonneg (h_getto : Assump) (μ : ℝ) {Φ : IVec (-mHor b K) 0}
    (hΦ : ∀ s : Icc (-mHor b K) 0, 0 ≤ vRep hNeg(h_getto) Φ s 1) :
    let hb₀ := (h_getto.isGlobalBasicAssumptions_clamped
      (gettoClampRadius_pos h_getto Φ)).isBasicAssumptions
    let φ := wRep hNeg(h_getto) (Φ 0); let ψ := wRep hNeg(h_getto) (Φ 1)
    let hψ_u : ∀ s : Icc (-mHor b K) 0, ψ s ∈ (univ : Set ℝ) := fun _ ↦ mem_univ _
    let τ := maturationDelay hb₀ ψ hψ_u
    let s0 : Icc (-mHor b K) 0 := ⟨0, ⟨hNeg(h_getto).le, le_rfl⟩⟩
    let sτ : Icc (-mHor b K) 0 := ⟨-τ, ⟨neg_le_neg (maturationDelay_mem_Icc hb₀ ψ hψ_u).2,
      neg_nonpos.mpr (maturationDelay_mem_Icc hb₀ ψ hψ_u).1⟩⟩
    gettoRHS h_getto μ Φ 0 = q (ψ s0) * φ s0 ∧ gettoRHS h_getto μ Φ 1 =
      β (ψ sτ) * φ sτ * (g (x₂, ψ s0) * Real.exp (∫ s in (0 : ℝ)..τ,
        (d (charFlow hb₀ ψ hψ_u s, ψ (backTime h_getto.pos_horizon.le s)) -
          partialDerivFstWithin x₂ b g
            (charFlow hb₀ ψ hψ_u s, ψ (backTime h_getto.pos_horizon.le s))))) -
        μ * ψ s0 := by
  intro hb₀ φ ψ hψ_u τ s0 sτ
  have h := stemCellRHS_clamped_eq_formula h_getto (gettoClampRadius_pos h_getto Φ) μ fun s ↦
    ⟨hΦ s, by rw [gettoClampRadius_apply]; linarith [vecRep_coord_le_norm hNeg(h_getto) Φ s 1]⟩
  exact ⟨congrFun h 0, congrFun h (Fin.succ 0)⟩

/-- **Radius-independence**: for any `R > 0`, whenever coordinate `1` of `Φ` takes values in
`[0, R]`, `gettoRHS` coincides identically with the `R`-clamped `stemCellRHS`. -/
theorem gettoRHS_eq_stemCellRHS_clamped {R : ℝ} (h_getto : Assump) (hR : 0 < R) (μ : ℝ)
    {Φ : IVec (-mHor b K) 0}
    (hΦ : ∀ s : Icc (-mHor b K) 0, vRep hNeg(h_getto) Φ s 1 ∈ Icc 0 R) :
    gettoRHS h_getto μ Φ =
      stemCellRHS (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions μ Φ :=
  (stemCellRHS_clamped_eq_formula h_getto (gettoClampRadius_pos h_getto Φ) μ fun s ↦ ⟨(hΦ s).1,
    by rw [gettoClampRadius_apply]; linarith [vecRep_coord_le_norm hNeg(h_getto) Φ s 1]⟩).trans
    (stemCellRHS_clamped_eq_formula h_getto hR μ hΦ).symm

private lemma rep_eq_of_initial {h : ℝ} (hneg : -h < 0) {T : ℝ} (hT : 0 ≤ T) {Φ : IVec (-h) 0}
    {x : IVec (-h) T} (hinit : ODE.historyH1VecSegment x (left_mem_Icc.mpr hT) = Φ)
    (r : Icc (-h) 0) (i : Fin 2) :
    vRep (hneg.trans_le hT) x ⟨r.1, r.2.1, r.2.2.trans hT⟩ i = vRep hneg Φ r i := by
  have h0 := ODE.intervalH1VecRepL_historyH1VecSegment hneg x (left_mem_Icc.mpr hT) r
  rw [hinit] at h0; simpa only [add_zero] using congrFun h0.symm i

/-- **Positivity invariance for the clamped system**: every weak $H^1$-solution of the
`R`-clamped system starting from a nonnegative prehistory `Φ` remains nonnegative in both
compartments across `[-h, T]`. -/
theorem nonneg_of_isStemCellSolutionOn_clamped {R T : ℝ} (h_getto : Assump) (hR : 0 < R) (μ : ℝ)
    (hT : 0 ≤ T) {Φ : IVec (-mHor b K) 0}
    (hΦ : ∀ s : Icc (-mHor b K) 0, 0 ≤ vRep hNeg(h_getto) Φ s 0 ∧ 0 ≤ vRep hNeg(h_getto) Φ s 1)
    {x : IVec (-mHor b K) T}
    (hx : IsStemCellSolutionOn (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions
      μ hT Φ x) : ∀ s : Icc (-mHor b K) T,
      0 ≤ vRep (hNeg(h_getto).trans_le hT) x s 0 ∧
        0 ≤ vRep (hNeg(h_getto).trans_le hT) x s 1 := by
  let hbR := (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions
  let hneg := hNeg(h_getto); let hfull := hneg.trans_le hT
  have hx_sol := isStemCellSolutionOn_iff.mp hx
  have hG_cont := (isLocallyAlmostUniformlyLipschitz_stemCellRHS_univ hbR rfl μ T).continuousOn
  have hΦ_i : ∀ (r : Icc (-mHor b K) 0) (i : Fin 2), 0 ≤ vRep hneg Φ r i :=
    fun r ↦ Fin.cases (hΦ r).1 (fun j ↦ Fin.cases (hΦ r).2 (fun k ↦ nomatch k) j)
  let u (i : Fin 2) (r : ℝ) : ℝ := vRep hfull x (projIcc _ T hfull.le r) i
  have hnn_mono : ∀ (i : Fin 2) (c f' : ℝ → ℝ), c 0 = 0 →
      (∀ t ∈ Icc 0 T, HasDerivWithinAt (fun r ↦ u i r * Real.exp (c r)) (f' t) (Icc 0 T) t) →
      (∀ t, 0 ≤ f' t) → ∀ s : Icc (-mHor b K) T, 0 ≤ vRep hfull x s i :=
    fun i c f' hc0 hd hf' s ↦ by
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
        (fun t ht ↦ (hd t ht).continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht)).mono interior_subset) fun t _ ↦ hf' t
      rcases le_or_gt s.1 0 with hs0 | hs_pos
      · rw [show s = ⟨s.1, s.2.1, hs0.trans hT⟩ from Subtype.ext rfl,
          rep_eq_of_initial hneg hT hx_sol.initial ⟨s.1, s.2.1, hs0⟩ i]; exact hΦ_i _ i
      · have h0_le : 0 ≤ u i 0 * Real.exp (c 0) := by
          dsimp only [u]; rw [hc0, Real.exp_zero, mul_one, projIcc_of_mem hfull.le ⟨hneg.le, hT⟩,
            rep_eq_of_initial hneg hT hx_sol.initial ⟨0, hneg.le, le_rfl⟩ i]; exact hΦ_i _ i
        have hs_le := h0_le.trans (hmono (left_mem_Icc.mpr hT) ⟨hs_pos.le, s.2.2⟩ hs_pos.le)
        dsimp only [u] at hs_le; rw [projIcc_of_mem hfull.le s.2] at hs_le
        exact nonneg_of_mul_nonneg_left hs_le (Real.exp_pos _)
  have hqv_cont : Continuous (fun r ↦ gettoClampQ q (u 1 r)) :=
    (locallyLipschitz_comp_max_zero h_getto.locallyLipschitzOn_q).continuous.comp
      (((continuous_apply 1).comp (vRep hfull x).continuous).comp continuous_projIcc)
  have hw_all := hnn_mono 0 (fun t ↦ -∫ r in (0 : ℝ)..t, gettoClampQ q (u 1 r)) (fun _ ↦ 0)
    (by simp) (fun t ht ↦ by
      have hd := hasDerivWithinAt_pi.mp (hx_sol.hasDerivWithinAt hneg hG_cont ht) 0
      rw [stemCellRHS_zero, stemCellRHS₁_apply,
        ODE.intervalH1VecRepL_historyH1VecSegment hneg x ht ⟨0, right_mem_Icc.mpr hneg.le⟩] at hd
      simp only [zero_add] at hd
      have hi := intervalIntegral.integral_hasDerivAt_right (hqv_cont.intervalIntegrable 0 t)
        hqv_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hqv_cont.continuousAt
      convert hd.mul hi.neg.exp.hasDerivWithinAt using 1
      dsimp only [u]; rw [projIcc_of_mem hfull.le ⟨hneg.le.trans ht.1, ht.2⟩]; ring)
    (fun _ ↦ le_rfl)
  let xt (t : ℝ) : IVec (-mHor b K) 0 := ODE.historyH1VecSegment x (projIcc 0 T hT t).2
  let sτ (t : ℝ) : Icc (-mHor b K) 0 := ⟨-maturationDelayH1 hbR (xt t 1),
    ⟨neg_le_neg (maturationDelayH1_mem_Icc hbR (xt t 1)).2,
      neg_nonpos.mpr (maturationDelayH1_mem_Icc hbR (xt t 1)).1⟩⟩
  let St (t : ℝ) : ℝ := gettoClampBeta β (evalMaturationDelay hbR (xt t 1)) *
    vRep hneg (xt t) (sτ t) 0 * maturationFactor hbR (xt t 1) * Real.exp (μ * t)
  refine fun s ↦ ⟨hw_all s,
    hnn_mono 1 (fun t ↦ μ * t) St (mul_zero μ) (fun t ht ↦ ?_) (fun t ↦ ?_) s⟩
  · have hd := hasDerivWithinAt_pi.mp (hx_sol.hasDerivWithinAt hneg hG_cont ht) 1
    have hxt : xt t = ODE.historyH1VecSegment x ht :=
      congrArg (fun p ↦ ODE.historyH1VecSegment x p.2) (projIcc_of_mem hT ht)
    rw [← hxt, stemCellRHS_one, stemCellRHS₂_apply] at hd
    convert hd.mul (by simpa [mul_comm] using
      (((hasDerivAt_id t).const_mul μ).exp).hasDerivWithinAt) using 1
    dsimp only [St, sτ, u]; rw [hxt, ODE.intervalH1VecRepL_historyH1VecSegment hneg x ht
      ⟨0, right_mem_Icc.mpr hneg.le⟩]
    simp only [zero_add, projIcc_of_mem hfull.le ⟨hneg.le.trans ht.1, ht.2⟩]; ring
  · have hw_sτ : 0 ≤ vRep hneg (xt t) (sτ t) 0 := by
      dsimp only [xt]; rw [ODE.intervalH1VecRepL_historyH1VecSegment]; exact hw_all _
    exact mul_nonneg (mul_nonneg (mul_nonneg (h_getto.beta_nonneg (le_max_right _ _)) hw_sτ)
      (maturationFactor_pos hbR (subset_univ _)).le) (Real.exp_pos _).le

/-- Positivity-preserving weak $H^1$-solution predicate under `IsGetto2021Assumptions` on
`[-h, T]` (`0 ≤ T`). -/
def IsGettoSolutionOn (h_getto : Assump) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (Φ : IVec (-mHor b K) 0) (x : IVec (-mHor b K) T) : Prop :=
  ODE.IsH1FDESolutionOn hT (fun _ ↦ gettoRHS h_getto μ) Φ x ∧ ∀ s : Icc (-mHor b K) T,
    0 ≤ vRep (hNeg(h_getto).trans_le hT) x s 0 ∧ 0 ≤ vRep (hNeg(h_getto).trans_le hT) x s 1
theorem isGettoSolutionOn_def (h_getto : Assump) (μ : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (Φ : IVec (-mHor b K) 0) (x : IVec (-mHor b K) T) : IsGettoSolutionOn h_getto μ hT Φ x =
      (ODE.IsH1FDESolutionOn hT (fun _ ↦ gettoRHS h_getto μ) Φ x ∧ ∀ s : Icc (-mHor b K) T,
        0 ≤ vRep (hNeg(h_getto).trans_le hT) x s 0 ∧
          0 ≤ vRep (hNeg(h_getto).trans_le hT) x s 1) := by rfl
@[simp, grind =] theorem isGettoSolutionOn_iff {μ T : ℝ} {h_getto : Assump} {hT : 0 ≤ T}
    {Φ : IVec (-mHor b K) 0} {x : IVec (-mHor b K) T} : IsGettoSolutionOn h_getto μ hT Φ x ↔
      ODE.IsH1FDESolutionOn hT (fun _ ↦ gettoRHS h_getto μ) Φ x ∧ ∀ s : Icc (-mHor b K) T,
        0 ≤ vRep (hNeg(h_getto).trans_le hT) x s 0 ∧
          0 ≤ vRep (hNeg(h_getto).trans_le hT) x s 1 := by rfl
theorem IsGettoSolutionOn.initial {μ T : ℝ} {h_getto : Assump} {hT : 0 ≤ T}
    {Φ : IVec (-mHor b K) 0} {x : IVec (-mHor b K) T} (hx : IsGettoSolutionOn h_getto μ hT Φ x) :
    ODE.historyH1VecSegment x (left_mem_Icc.mpr hT) = Φ := (isGettoSolutionOn_iff.mp hx).1.initial
theorem IsGettoSolutionOn.restrict {μ T₁ T₂ : ℝ} {h_getto : Assump} {hT₁ : 0 ≤ T₁}
    (hT₂ : 0 ≤ T₂) (hT₂₁ : T₂ ≤ T₁) {Φ : IVec (-mHor b K) 0} {x : IVec (-mHor b K) T₁}
    (hx : IsGettoSolutionOn h_getto μ hT₁ Φ x) :
    IsGettoSolutionOn h_getto μ hT₂ Φ (ODE.restrictIntervalH1Vec hT₂₁ x) := by
  obtain ⟨hx_sol, hx_nn⟩ := isGettoSolutionOn_iff.mp hx
  refine isGettoSolutionOn_iff.mpr ⟨hx_sol.restrict hNeg(h_getto).le hT₂ hT₂₁, fun s ↦ ?_⟩
  have hr := ODE.intervalH1VecRepL_restrictIntervalH1Vec (hNeg(h_getto).trans_le hT₂) hT₂₁ x s
  rw [congrFun hr 0, congrFun hr 1]; exact hx_nn ⟨s.1, s.2.1, s.2.2.trans hT₂₁⟩

/-! ### 3. Local and Maximal Non-Continuable Solutions -/

/-- Every `L`-Lipschitz curve `Φ₀ : C([a, c], Fin 2 → ℝ)` lifts uniquely to `IntervalH1Vec`. -/
theorem existsUnique_liftLipschitzPrehistory {a c : ℝ} (hac : a < c) {L : ℝ≥0}
    (Φ₀ : C(Icc a c, Fin 2 → ℝ)) (hL : LipschitzWith L Φ₀) :
    ∃! u : IVec a c, vRep hac u = Φ₀ := by
  have hv_lip : ∀ i : Fin 2, LipschitzWith L (fun r ↦ Φ₀ (projIcc a c hac.le r) i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun r₁ r₂ ↦ (dist_le_pi_dist _ _ i).trans
      ((hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (by simpa using (LipschitzWith.projIcc hac.le).dist_le_mul r₁ r₂) L.coe_nonneg))
  obtain ⟨u, hu, -⟩ := ODE.existsUnique_intervalH1VecRepL_eq hac
    (fun i ↦ (hv_lip i).lipschitzOnWith.absolutelyContinuousOnInterval) fun i ↦
      MemLp.of_bound (measurable_deriv _).aestronglyMeasurable L (Filter.Eventually.of_forall
        fun r ↦ norm_deriv_le_of_lipschitz (𝕜 := ℝ) (x₀ := r) (hv_lip i))
  have hu_eq : vRep hac u = Φ₀ := by
    ext s i; rw [congrFun (hu s) i, projIcc_of_mem hac.le s.2]
  exact ⟨u, hu_eq, fun w hw ↦ ODE.intervalH1VecRepL_injective hac (hw.trans hu_eq.symm)⟩

/-- Canonical lift of an `L`-Lipschitz prehistory `Φ₀ : C([a, c], Fin 2 → ℝ)` into
`IntervalH1Vec`. -/
def liftLipschitzPrehistory {a c : ℝ} (hac : a < c) {L : ℝ≥0} (Φ₀ : C(Icc a c, Fin 2 → ℝ))
    (hL : LipschitzWith L Φ₀) : IVec a c :=
  (existsUnique_liftLipschitzPrehistory hac Φ₀ hL).choose
theorem liftLipschitzPrehistory_def {a c : ℝ} (hac : a < c) {L : ℝ≥0} (Φ₀ : C(Icc a c, Fin 2 → ℝ))
    (hL : LipschitzWith L Φ₀) : liftLipschitzPrehistory hac Φ₀ hL =
      (existsUnique_liftLipschitzPrehistory hac Φ₀ hL).choose := by rfl
@[simp, grind =] theorem intervalH1VecRepL_liftLipschitzPrehistory {a c : ℝ} (hac : a < c)
    {L : ℝ≥0} (Φ₀ : C(Icc a c, Fin 2 → ℝ)) (hL : LipschitzWith L Φ₀) :
    vRep hac (liftLipschitzPrehistory hac Φ₀ hL) = Φ₀ :=
  (existsUnique_liftLipschitzPrehistory hac Φ₀ hL).choose_spec.1
theorem hasBoundedWeakDerivVec_liftLipschitzPrehistory {a c : ℝ} (hac : a < c) {L : ℝ≥0}
    (Φ₀ : C(Icc a c, Fin 2 → ℝ)) (hL : LipschitzWith L Φ₀) :
    ODE.HasBoundedWeakDerivVec L (liftLipschitzPrehistory hac Φ₀ hL) :=
  ODE.hasBoundedWeakDerivVec_iff.mpr fun i ↦
    (ODE.hasBoundedWeakDeriv_iff_lipschitzWith hac L.coe_nonneg _).mpr <|
      LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
        simp only [← ODE.intervalH1VecRepL_apply, intervalH1VecRepL_liftLipschitzPrehistory]
        exact (dist_le_pi_dist _ _ i).trans (hL.dist_le_mul s₁ s₂)
theorem eq_liftLipschitzPrehistory_of_rep_eq {a c : ℝ} (hac : a < c) {L : ℝ≥0}
    (Φ₀ : C(Icc a c, Fin 2 → ℝ)) (hL : LipschitzWith L Φ₀) {u : IVec a c} (hu : vRep hac u = Φ₀) :
    u = liftLipschitzPrehistory hac Φ₀ hL :=
  (existsUnique_liftLipschitzPrehistory hac Φ₀ hL).choose_spec.2 u hu

private lemma isStemCellSolutionOn_clamped_of_getto {R μ T : ℝ} (h_getto : Assump) (hR : 0 < R)
    (hT : 0 ≤ T) {Φ : IVec (-mHor b K) 0} {x : IVec (-mHor b K) T}
    (hx : IsGettoSolutionOn h_getto μ hT Φ x)
    (hxR : ∀ s : Icc (-mHor b K) T, vRep (hNeg(h_getto).trans_le hT) x s 1 ≤ R) :
    IsStemCellSolutionOn (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions
      μ hT Φ x := by
  obtain ⟨hx_sol, hx_nn⟩ := isGettoSolutionOn_iff.mp hx
  refine isStemCellSolutionOn_iff.mpr (hx_sol.congr_field fun t ht ↦
    gettoRHS_eq_stemCellRHS_clamped h_getto hR μ fun s ↦ ?_)
  rw [ODE.intervalH1VecRepL_historyH1VecSegment hNeg(h_getto) x ht s]; exact ⟨(hx_nn _).2, hxR _⟩

/-- **Uniqueness of positive solutions (`IsGettoSolutionOn`)** on `[-h, T]` from `Φ ∈ V_{α₀}`. -/
theorem eq_of_isGettoSolutionOn {μ T α₀ : ℝ} (h_getto : Assump) (hT : 0 ≤ T)
    {Φ : IVec (-mHor b K) 0} (hΦ_bd : ODE.HasBoundedWeakDerivVec α₀ Φ)
    {x₁' x₂' : IVec (-mHor b K) T} (hx₁ : IsGettoSolutionOn h_getto μ hT Φ x₁')
    (hx₂ : IsGettoSolutionOn h_getto μ hT Φ x₂') : x₁' = x₂' := by
  let hfull := hNeg(h_getto).trans_le hT; let R : ℝ := ‖vRep hfull x₁'‖ + ‖vRep hfull x₂'‖ + 1
  have hR : 0 < R := by positivity
  have h₁ := isStemCellSolutionOn_clamped_of_getto h_getto hR hT hx₁ fun s ↦ by
    dsimp only [R]; linarith [vecRep_coord_le_norm hfull x₁' s 1, norm_nonneg (vRep hfull x₂')]
  have h₂ := isStemCellSolutionOn_clamped_of_getto h_getto hR hT hx₂ fun s ↦ by
    dsimp only [R]; linarith [vecRep_coord_le_norm hfull x₂' s 1, norm_nonneg (vRep hfull x₁')]
  exact ODE.eq_of_isH1FDESolutionOn_locally hNeg(h_getto) hT le_rfl
    (isLocallyAlmostUniformlyLipschitz_stemCellRHS_univ
      (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions rfl μ T)
    hΦ_bd (isStemCellSolutionOn_iff.mp h₁) (isStemCellSolutionOn_iff.mp h₂) fun _ _ ↦ mem_univ _

private lemma exists_local_isGettoSolutionOn {μ α₀ : ℝ} (h_getto : Assump)
    {Φ : IVec (-mHor b K) 0} (hΦ_bd : ODE.HasBoundedWeakDerivVec α₀ Φ)
    (hΦ_nn : ∀ s : Icc (-mHor b K) 0,
      0 ≤ vRep hNeg(h_getto) Φ s 0 ∧ 0 ≤ vRep hNeg(h_getto) Φ s 1) :
    ∃ (T : ℝ) (hT : 0 < T) (x : IVec (-mHor b K) T), IsGettoSolutionOn h_getto μ hT.le Φ x := by
  let hneg := hNeg(h_getto); let R : ℝ := ‖vRep hneg Φ‖ + 2; have hR : 0 < R := by positivity
  let hbR := (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions
  obtain ⟨T₀, hT₀, -, α, x₀, hα, hx₀_bd, hx₀_sol, -, -⟩ :=
    ODE.exists_isH1FDESolutionOn_of_locally hneg zero_lt_one
      (isLocallyAlmostUniformlyLipschitz_stemCellRHS_univ hbR rfl μ 1) hΦ_bd (mem_univ _)
  have hx₀_nn := nonneg_of_isStemCellSolutionOn_clamped h_getto hR μ hT₀.le hΦ_nn
    (isStemCellSolutionOn_iff.mpr hx₀_sol)
  let T₁ : ℝ := min T₀ (1 / (α + 1)); have hT₁₀ : T₁ ≤ T₀ := min_le_left _ _
  have hT₁ : 0 < T₁ := lt_min hT₀ (div_pos zero_lt_one (by linarith))
  let x : IVec (-mHor b K) T₁ := ODE.restrictIntervalH1Vec hT₁₀ x₀
  have hres := ODE.intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans hT₁) hT₁₀ x₀
  have hx_nn : ∀ s : Icc (-mHor b K) T₁,
      0 ≤ vRep (hneg.trans hT₁) x s 0 ∧ 0 ≤ vRep (hneg.trans hT₁) x s 1 := fun s ↦ by
    rw [congrFun (hres s) 0, congrFun (hres s) 1]; exact hx₀_nn ⟨s.1, s.2.1, s.2.2.trans hT₁₀⟩
  have hx_R : ∀ s : Icc (-mHor b K) T₁, vRep (hneg.trans hT₁) x s 1 ≤ R := fun s ↦ by
    rw [congrFun (hres s) 1]; rcases le_or_gt s.1 0 with hs0 | hs_pos
    · rw [show (⟨s.1, s.2.1, s.2.2.trans hT₁₀⟩ : Icc (-mHor b K) T₀) =
        ⟨s.1, s.2.1, hs0.trans hT₀.le⟩ from Subtype.ext rfl,
        rep_eq_of_initial hneg hT₀.le hx₀_sol.initial ⟨s.1, s.2.1, hs0⟩ 1]
      dsimp only [R]; linarith [vecRep_coord_le_norm hneg Φ ⟨s.1, s.2.1, hs0⟩ 1]
    · have hlip := (ODE.hasBoundedWeakDeriv_iff_lipschitzWith (hneg.trans hT₀) hα.le (x₀ 1)).mp
        ((ODE.hasBoundedWeakDerivVec_iff.mp hx₀_bd) 1)
      let z_hist : Icc (-mHor b K) 0 := ⟨0, right_mem_Icc.mpr hneg.le⟩
      have hd := hlip.dist_le_mul ⟨s.1, ⟨s.2.1, s.2.2.trans hT₁₀⟩⟩ ⟨0, ⟨hneg.le, hT₀.le⟩⟩
      rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hs_pos,
        ← ODE.intervalH1VecRepL_apply, ← ODE.intervalH1VecRepL_apply,
        rep_eq_of_initial hneg hT₀.le hx₀_sol.initial z_hist 1] at hd
      have hs_le : (⟨α, hα.le⟩ : ℝ≥0) * s.1 ≤ 1 :=
        (mul_le_mul_of_nonneg_left (s.2.2.trans (min_le_right _ _)) hα.le).trans
          (by rw [mul_one_div]; exact div_le_one_of_le₀ (by linarith) (by linarith))
      dsimp only [R]; linarith [sub_le_iff_le_add'.mp ((abs_le.mp hd).2.trans hs_le),
        vecRep_coord_le_norm hneg Φ z_hist 1]
  have hsol := (hx₀_sol.restrict hneg.le hT₁.le hT₁₀).congr_field fun t ht ↦
    (gettoRHS_eq_stemCellRHS_clamped h_getto hR μ fun s ↦ by
      rw [ODE.intervalH1VecRepL_historyH1VecSegment hneg x ht s]
      exact ⟨(hx_nn _).2, hx_R _⟩).symm
  exact ⟨T₁, hT₁, x, isGettoSolutionOn_iff.mpr ⟨hsol, hx_nn⟩⟩

private lemma exists_step_isGettoSolutionOn {μ T₁ α₀ : ℝ} (h_getto : Assump) (hT₁ : 0 < T₁)
    {Φ : IVec (-mHor b K) 0} (hΦ_bd : ODE.HasBoundedWeakDerivVec α₀ Φ)
    {u₁ : IVec (-mHor b K) T₁} (hu₁ : IsGettoSolutionOn h_getto μ hT₁.le Φ u₁) :
    ∃ (ε₁ : ℝ) (hε₁ : 0 < ε₁) (u : IVec (-mHor b K) (T₁ + ε₁)),
      IsGettoSolutionOn h_getto μ (add_nonneg hT₁.le hε₁.le) Φ u := by
  let hneg := hNeg(h_getto); let hfull := hneg.trans hT₁
  obtain ⟨hu₁_sol, hu₁_nn⟩ := isGettoSolutionOn_iff.mp hu₁
  let R : ℝ := ‖vRep hfull u₁‖ + 1; have hR : 0 < R := by positivity
  have hu₁_R := isStemCellSolutionOn_clamped_of_getto h_getto hR hT₁.le hu₁ fun s ↦ by
    dsimp only [R]; linarith [vecRep_coord_le_norm hfull u₁ s 1]
  obtain ⟨_, -, hu₁_bd⟩ := (isStemCellSolutionOn_iff.mp hu₁_R).exists_hasBoundedWeakDerivVec hneg
    (isLocallyAlmostUniformlyLipschitz_stemCellRHS_univ
      (h_getto.isGlobalBasicAssumptions_clamped hR).isBasicAssumptions rfl μ T₁).continuousOn
    hΦ_bd fun _ _ ↦ mem_univ _
  let hT₁_m := right_mem_Icc.mpr hT₁.le
  obtain ⟨ε₁, hε₁, u₂, hu₂⟩ := exists_local_isGettoSolutionOn h_getto
    (ODE.hasBoundedWeakDerivVec_historyH1VecSegment hu₁_bd hT₁_m) (fun s ↦ by
      rw [ODE.intervalH1VecRepL_historyH1VecSegment hneg u₁ hT₁_m s]; exact hu₁_nn _) (μ := μ)
  obtain ⟨hu₂_sol, hu₂_nn⟩ := isGettoSolutionOn_iff.mp hu₂
  obtain ⟨u, hu_res, hu_sh, hu_sol, -, -, -⟩ :=
    ODE.glue_isH1FDESolutionOn hneg hT₁ hε₁ hu₁_sol hu₂_sol
  refine ⟨ε₁, hε₁, u, isGettoSolutionOn_iff.mpr ⟨hu_sol, fun s ↦ ?_⟩⟩
  rcases le_or_gt s.1 T₁ with hs_le | hs_gt
  · have hr := hu_res ▸ ODE.intervalH1VecRepL_restrictIntervalH1Vec hfull
      (le_add_of_nonneg_right hε₁.le) u ⟨s.1, s.2.1, hs_le⟩
    rw [show (⟨s.1, s.2.1, hs_le.trans (le_add_of_nonneg_right hε₁.le)⟩ :
      Icc (-mHor b K) (T₁ + ε₁)) = s from Subtype.ext rfl] at hr
    rw [congrFun hr.symm 0, congrFun hr.symm 1]; exact hu₁_nn _
  · have hr := hu_sh ▸ ODE.intervalH1VecRepL_shiftIntervalH1Vec (hneg.trans hε₁) hT₁.le u
      ⟨s.1 - T₁, ⟨by linarith [hneg], by linarith [s.2.2]⟩⟩
    rw [show (⟨s.1 - T₁ + T₁, by linarith [s.2.1], by linarith [s.2.2]⟩ :
      Icc (-mHor b K) (T₁ + ε₁)) = s from Subtype.ext (by ring)] at hr
    rw [congrFun hr.symm 0, congrFun hr.symm 1]; exact hu₂_nn _

/-- **Local existence and uniqueness under `IsGetto2021Assumptions`**: through any nonnegative
`L`-Lipschitz prehistory `Φ₀ : C([-h, 0], ℝ²)` there exists a strictly positive horizon `T > 0`
admitting a unique positive weak $H^1$-solution on `[-h, T]`. -/
theorem existsUnique_local_getto2021Solution (h_getto : Assump) (μ : ℝ) {L : ℝ≥0}
    {Φ₀ : C(Icc (-mHor b K) 0, Fin 2 → ℝ)} (hL : LipschitzWith L Φ₀)
    (hΦ₀ : ∀ s : Icc (-mHor b K) 0, 0 ≤ Φ₀ s 0 ∧ 0 ≤ Φ₀ s 1) :
    ∃ (T : ℝ) (hT : 0 < T), ∃! x : IVec (-mHor b K) T,
      IsGettoSolutionOn h_getto μ hT.le (liftLipschitzPrehistory hNeg(h_getto) Φ₀ hL) x := by
  have hΦ_bd := hasBoundedWeakDerivVec_liftLipschitzPrehistory hNeg(h_getto) Φ₀ hL
  obtain ⟨T, hT, x, hx⟩ := exists_local_isGettoSolutionOn h_getto hΦ_bd (fun s ↦ by
    simpa only [intervalH1VecRepL_liftLipschitzPrehistory] using hΦ₀ s) (μ := μ)
  exact ⟨T, hT, x, hx, fun y hy ↦ eq_of_isGettoSolutionOn h_getto hT.le hΦ_bd hy hx⟩

/-- **Unique maximal non-continuable positive solution under `IsGetto2021Assumptions`**: through
any nonnegative `L`-Lipschitz prehistory `Φ₀ : C([-h, 0], ℝ²)` there exist a unique maximal
existence horizon `T_max : WithTop ℝ` with `0 < T_max` and a unique trajectory `x` on
`[-h, T_max)` restricting to a positive weak $H^1$-solution on every compact sub-horizon
`[-h, T₁]` (`0 < T₁ < T_max`) and admitting no continuation to any horizon `T₂ ≥ T_max`. -/
theorem existsUnique_maximal_getto2021Solution (h_getto : Assump) (μ : ℝ) {L : ℝ≥0}
    {Φ₀ : C(Icc (-mHor b K) 0, Fin 2 → ℝ)} (hL : LipschitzWith L Φ₀)
    (hΦ₀ : ∀ s : Icc (-mHor b K) 0, 0 ≤ Φ₀ s 0 ∧ 0 ≤ Φ₀ s 1) :
    ∃! T_max : WithTop ℝ, ((0 : ℝ) : WithTop ℝ) < T_max ∧
      ∃! x : {t : ℝ // -mHor b K ≤ t ∧ (t : WithTop ℝ) < T_max} → Fin 2 → ℝ,
        (∀ (T₁ : ℝ) (hT₁ : 0 < T₁) (hT₁_lt : (T₁ : WithTop ℝ) < T_max),
          ∃ u : IVec (-mHor b K) T₁,
            IsGettoSolutionOn h_getto μ hT₁.le (liftLipschitzPrehistory hNeg(h_getto) Φ₀ hL) u ∧
              ∀ s : Icc (-mHor b K) T₁, vRep (hNeg(h_getto).trans hT₁) u s =
                x ⟨s.1, s.2.1, (WithTop.coe_le_coe.mpr s.2.2).trans_lt hT₁_lt⟩) ∧
        (∀ (T₂ : ℝ) (hT₂ : 0 < T₂), T_max ≤ (T₂ : WithTop ℝ) → ¬ ∃ u : IVec (-mHor b K) T₂,
          IsGettoSolutionOn h_getto μ hT₂.le
            (liftLipschitzPrehistory hNeg(h_getto) Φ₀ hL) u) := by
  classical
  let hneg := hNeg(h_getto); let Φ := liftLipschitzPrehistory hneg Φ₀ hL
  have hΦ_bd := hasBoundedWeakDerivVec_liftLipschitzPrehistory hneg Φ₀ hL
  let S : Set ℝ := {T₁ | ∃ hT₁ : 0 < T₁, ∃ u, IsGettoSolutionOn h_getto μ hT₁.le Φ u}
  obtain ⟨T₀, hT₀, u₀, hu₀⟩ := exists_local_isGettoSolutionOn h_getto hΦ_bd (fun s ↦ by
    simpa only [Φ, intervalH1VecRepL_liftLipschitzPrehistory] using hΦ₀ s) (μ := μ)
  have hT₀_mem : T₀ ∈ S := ⟨hT₀, u₀, hu₀⟩
  have hS_down : ∀ {T₁ T₁' : ℝ}, 0 < T₁ → T₁ ≤ T₁' → T₁' ∈ S → T₁ ∈ S :=
    fun hT₁ hle ⟨_, u', hu'⟩ ↦ ⟨hT₁, ODE.restrictIntervalH1Vec hle u', hu'.restrict hT₁.le hle⟩
  let T_max : WithTop ℝ := if BddAbove S then ((sSup S : ℝ) : WithTop ℝ) else ⊤
  have hT_max_pos : ((0 : ℝ) : WithTop ℝ) < T_max := by
    dsimp only [T_max]; split_ifs with hB
    exacts [WithTop.coe_lt_coe.mpr (hT₀.trans_le (le_csSup hB hT₀_mem)), WithTop.coe_lt_top 0]
  have hmem_iff : ∀ {T₁ : ℝ}, 0 < T₁ → ((T₁ : WithTop ℝ) < T_max ↔ T₁ ∈ S) := fun hT₁ ↦
    ⟨fun hlt ↦ by
      dsimp only [T_max] at hlt; split_ifs at hlt with hB
      · obtain ⟨T₁', hT₁'S, hlt'⟩ :=
          exists_lt_of_lt_csSup ⟨T₀, hT₀_mem⟩ (WithTop.coe_lt_coe.mp hlt)
        exact hS_down hT₁ hlt'.le hT₁'S
      · obtain ⟨T₁', hT₁'S, hlt'⟩ := not_bddAbove_iff.mp hB _; exact hS_down hT₁ hlt'.le hT₁'S,
     fun ⟨hT₁', u₁, hu₁⟩ ↦ by
      obtain ⟨ε₁, hε₁, u_ext, hu_ext⟩ := exists_step_isGettoSolutionOn h_getto hT₁' hΦ_bd hu₁
      dsimp only [T_max]; split_ifs with hB
      exacts [WithTop.coe_lt_coe.mpr ((lt_add_of_pos_right _ hε₁).trans_le
        (le_csSup hB ⟨by linarith, u_ext, hu_ext⟩)), WithTop.coe_lt_top _]⟩
  have hex_sub : ∀ (t : ℝ), (t : WithTop ℝ) < T_max →
      ∃ T₁ : ℝ, 0 < T₁ ∧ t ≤ T₁ ∧ (T₁ : WithTop ℝ) < T_max := fun t ht_lt ↦ by
    cases hT : T_max with
    | top => exact ⟨max t 0 + 1, by positivity, (le_max_left _ _).trans (by linarith),
        WithTop.coe_lt_top _⟩
    | coe m => have hm := max_lt (WithTop.coe_lt_coe.mp (hT ▸ ht_lt))
                 (WithTop.coe_lt_coe.mp (hT ▸ hT_max_pos))
               exact ⟨(max t 0 + m) / 2, by linarith [le_max_right t 0],
                 (le_max_left t 0).trans (by linarith), WithTop.coe_lt_coe.mpr (by linarith)⟩
  let x : {t : ℝ // -mHor b K ≤ t ∧ (t : WithTop ℝ) < T_max} → Fin 2 → ℝ := fun t ↦
    let hT₁ := (hex_sub t.1 t.2.2).choose_spec
    vRep (hneg.trans hT₁.1) (((hmem_iff hT₁.1).mp hT₁.2.2).2.choose) ⟨t.1, t.2.1, hT₁.2.1⟩
  have hx_compat : ∀ (T₁ : ℝ) (hT₁ : 0 < T₁) (hT₁_lt : (T₁ : WithTop ℝ) < T_max),
      ∃ u : IVec (-mHor b K) T₁, IsGettoSolutionOn h_getto μ hT₁.le Φ u ∧
        ∀ s : Icc (-mHor b K) T₁, vRep (hneg.trans hT₁) u s =
          x ⟨s.1, s.2.1, (WithTop.coe_le_coe.mpr s.2.2).trans_lt hT₁_lt⟩ := fun T₁ hT₁ hlt ↦ by
    obtain ⟨_, u, hu⟩ := (hmem_iff hT₁).mp hlt; refine ⟨u, hu, fun s ↦ ?_⟩
    let hT' := (hex_sub s.1 ((WithTop.coe_le_coe.mpr s.2.2).trans_lt hlt)).choose_spec
    have hTm : 0 < min T₁ _ := lt_min hT₁ hT'.1
    have hres_eq := eq_of_isGettoSolutionOn h_getto hTm.le hΦ_bd (hu.restrict hTm.le
      (min_le_left _ _)) ((((hmem_iff hT'.1).mp hT'.2.2).2.choose_spec).restrict hTm.le
        (min_le_right _ _))
    let sm : Icc (-mHor b K) (min T₁ _) := ⟨s.1, s.2.1, le_min s.2.2 hT'.2.1⟩
    exact (ODE.intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans hTm) (min_le_left _ _) u sm
      ).symm.trans ((congrArg (fun w ↦ vRep (hneg.trans hTm) w sm) hres_eq).trans
        (ODE.intervalH1VecRepL_restrictIntervalH1Vec (hneg.trans hTm) (min_le_right _ _) _ sm))
  have hx_noncont : ∀ (T₂ : ℝ) (hT₂ : 0 < T₂), T_max ≤ (T₂ : WithTop ℝ) →
      ¬ ∃ u : IVec (-mHor b K) T₂, IsGettoSolutionOn h_getto μ hT₂.le Φ u :=
    fun T₂ hT₂ hle ⟨u₂, hu₂⟩ ↦ not_lt_of_ge hle ((hmem_iff hT₂).mpr ⟨hT₂, u₂, hu₂⟩)
  refine ⟨T_max, ⟨hT_max_pos, ⟨x, ⟨hx_compat, hx_noncont⟩, fun y ⟨hy, _⟩ ↦ ?_⟩⟩, ?_⟩
  · ext t i; obtain ⟨T₁, hT₁, htT₁, hT₁_lt⟩ := hex_sub t.1 t.2.2
    obtain ⟨u₁, hu₁, hrep₁⟩ := hy T₁ hT₁ hT₁_lt
    obtain ⟨u₂, hu₂, hrep₂⟩ := hx_compat T₁ hT₁ hT₁_lt
    rw [← eq_of_isGettoSolutionOn h_getto hT₁.le hΦ_bd hu₁ hu₂] at hrep₂
    exact congrFun ((hrep₁ ⟨t.1, t.2.1, htT₁⟩).symm.trans (hrep₂ ⟨t.1, t.2.1, htT₁⟩)) i
  · rintro M ⟨hM₀, y, ⟨hy_compat, hy_noncont⟩, -⟩; apply le_antisymm <;> by_contra! hlt
    · cases hT_eq : T_max with
      | top => exact not_top_lt (hT_eq ▸ hlt)
      | coe m => obtain ⟨u, hu, -⟩ := hy_compat m (WithTop.coe_lt_coe.mp (hT_eq ▸ hT_max_pos))
                   (hT_eq ▸ hlt)
                 exact hx_noncont m (WithTop.coe_lt_coe.mp (hT_eq ▸ hT_max_pos))
                   (hT_eq ▸ le_rfl) ⟨u, hu⟩
    · cases M with
      | top => exact not_top_lt hlt
      | coe m => obtain ⟨u, hu, -⟩ := hx_compat m (WithTop.coe_lt_coe.mp hM₀) hlt
                 exact hy_noncont m (WithTop.coe_lt_coe.mp hM₀) le_rfl ⟨u, hu⟩

end Papers.arxiv_2406_06630
