module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Kamihigashi, John Stachurski,
   "Quantitative convergence rates for stochastically monotone Markov chains", arXiv:2409.19874,
   https://arxiv.org/abs/2409.19874, DOI: https://doi.org/10.1017/jpr.2025.10055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19874.Setup
public import Mathlib.Probability.Martingale.Basic

import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Geometric Drift, Small-Set Visit Counts, and Supermartingale (`arXiv:2409.19874`, Section 2.3)

Formalizes the geometric drift condition, small sets `C = {x | V x ≤ d}`, pair Lyapunov function
`W(x, x') = (V x + V x') / 2`, initial drift energy `H(μ, μ')`, small-set visit counters `N_t` and
`N_{t-1}` (with `N_{-1} = 0`), the drift supermartingale `M_t`, and Lemma 2.2 of
Takashi Kamihigashi and John Stachurski, *Quantitative convergence rates for stochastically
monotone Markov chains* (`arXiv:2409.19874`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_19874.IsGeometricDrift`, `driftGamma`, `driftSmallSet`, `pairPotential`,
  `driftH`, `ennrealDriftH`.
* `Papers.arxiv_2409_19874.visitCount`, `Papers.arxiv_2409_19874.prevVisitCount`: cumulative
  visits `N_t` and `N_{t-1}` to `C × C` (with `N_{-1} = 0`).
* `Papers.arxiv_2409_19874.IsMarkovProcess.setLIntegral_succ_eq`,
  `Papers.arxiv_2409_19874.IsMarkovProcess.setIntegral_succ_eq_of_integrable`: one-step Markov
  identities for unbounded nonnegative functions.
* `Papers.arxiv_2409_19874.driftMartingale`,
  `Papers.arxiv_2409_19874.supermartingale_driftMartingale`: the `ℱ`-supermartingale `M_t`.
* `Papers.arxiv_2409_19874.prob_visitCount_lt_le`,
  `Papers.arxiv_2409_19874.measure_visitCount_lt_le_ennreal`: Lemma 2.2.

## Source correspondence

* `ocb2.tex` Section 2.3 (`Drift`) and Appendix A
  (`Proof of Lemma 2.2`).

## Formalization Notes

* Appendix A sets `N_{-1} := 1` in the definition of `M_t`, whereas the recursion
  `N_0 = N_{-1} + F_0` and `𝔼[M_0] = H(μ, μ')` require `N_{-1} := 0`, realized here by
  `prevVisitCount`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_19874

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

section DriftCondition

variable {X : Type*}

/-- Geometric drift condition `Q V x ≤ lam * V x + beta` for a kernel `Q` and a measurable
Lyapunov function `V : X → [1, ∞)` that is integrable under every `Q x`. -/
def IsGeometricDrift [MeasurableSpace X] (Q : Kernel X X) (V : X → ℝ) (lam beta : ℝ) : Prop :=
  0 ≤ lam ∧ 0 ≤ beta ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧ (∀ x, Integrable V (Q x)) ∧
    ∀ x, rightMarkovOp Q V x ≤ lam * V x + beta

/-- Definitional unfolding of `IsGeometricDrift`. -/
theorem isGeometricDrift_def [MeasurableSpace X] (Q : Kernel X X) (V : X → ℝ) (lam beta : ℝ) :
    IsGeometricDrift Q V lam beta =
      (0 ≤ lam ∧ 0 ≤ beta ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧ (∀ x, Integrable V (Q x)) ∧
        ∀ x, rightMarkovOp Q V x ≤ lam * V x + beta) := by rfl

/-- Characterization of `IsGeometricDrift`. -/
@[simp]
theorem isGeometricDrift_iff [MeasurableSpace X] {Q : Kernel X X} {V : X → ℝ} {lam beta : ℝ} :
    IsGeometricDrift Q V lam beta ↔
      0 ≤ lam ∧ 0 ≤ beta ∧ Measurable V ∧ (∀ x, 1 ≤ V x) ∧ (∀ x, Integrable V (Q x)) ∧
        ∀ x, rightMarkovOp Q V x ≤ lam * V x + beta := by rfl

/-- Nonnegativity of `lam` in a geometric drift condition. -/
theorem IsGeometricDrift.lam_nonneg [MeasurableSpace X] {Q : Kernel X X} {V : X → ℝ}
    {lam beta : ℝ} (h : IsGeometricDrift Q V lam beta) : 0 ≤ lam := h.1

/-- Nonnegativity of `beta` in a geometric drift condition. -/
theorem IsGeometricDrift.beta_nonneg [MeasurableSpace X] {Q : Kernel X X} {V : X → ℝ}
    {lam beta : ℝ} (h : IsGeometricDrift Q V lam beta) : 0 ≤ beta := h.2.1

/-- Measurability of `V` in a geometric drift condition. -/
theorem IsGeometricDrift.measurable [MeasurableSpace X] {Q : Kernel X X} {V : X → ℝ}
    {lam beta : ℝ} (h : IsGeometricDrift Q V lam beta) : Measurable V := h.2.2.1

/-- Lower bound `1 ≤ V x` in a geometric drift condition. -/
theorem IsGeometricDrift.one_le [MeasurableSpace X] {Q : Kernel X X} {V : X → ℝ}
    {lam beta : ℝ} (h : IsGeometricDrift Q V lam beta) (x : X) : 1 ≤ V x := h.2.2.2.1 x

/-- Integrability of `V` under `Q x` in a geometric drift condition. -/
theorem IsGeometricDrift.integrable [MeasurableSpace X] {Q : Kernel X X} {V : X → ℝ}
    {lam beta : ℝ} (h : IsGeometricDrift Q V lam beta) (x : X) :
    Integrable V (Q x) := h.2.2.2.2.1 x

/-- Pointwise drift inequality `rightMarkovOp Q V x ≤ lam * V x + beta`. -/
theorem IsGeometricDrift.rightMarkovOp_le [MeasurableSpace X] {Q : Kernel X X} {V : X → ℝ}
    {lam beta : ℝ} (h : IsGeometricDrift Q V lam beta) (x : X) :
    rightMarkovOp Q V x ≤ lam * V x + beta := h.2.2.2.2.2 x

/-- The drift rate parameter `γ = lam + 2 * beta / d`. -/
def driftGamma (lam beta d : ℝ) : ℝ := lam + 2 * beta / d

/-- Definitional unfolding of `driftGamma`. -/
theorem driftGamma_def (lam beta d : ℝ) : driftGamma lam beta d = lam + 2 * beta / d := by rfl

/-- Nonnegativity of `driftGamma lam beta d` when `0 ≤ lam`, `0 ≤ beta`, and `0 < d`. -/
theorem driftGamma_nonneg {lam beta d : ℝ} (hlam : 0 ≤ lam) (hbeta : 0 ≤ beta) (hd : 0 < d) :
    0 ≤ driftGamma lam beta d := by rw [driftGamma_def]; positivity

private lemma driftGamma_pos_of_prob_point [MeasurableSpace X] {Q : Kernel X X} {V : X → ℝ}
    {lam beta d : ℝ} (h : IsGeometricDrift Q V lam beta) (x₀ : X)
    [IsProbabilityMeasure (Q x₀)] (hd : 1 ≤ d) : 0 < driftGamma lam beta d := by
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have h1 : (1 : ℝ) ≤ lam * V x₀ + beta := calc
    (1 : ℝ) = ∫ _ : X, (1 : ℝ) ∂(Q x₀) := by simp
    _ ≤ ∫ y, V y ∂(Q x₀) := integral_mono (integrable_const 1) (h.integrable x₀) h.one_le
    _ = rightMarkovOp Q V x₀ := (rightMarkovOp_def Q V x₀).symm
    _ ≤ lam * V x₀ + beta := h.rightMarkovOp_le x₀
  rw [driftGamma_def]
  rcases h.lam_nonneg.lt_or_eq with hlam_pos | hlam_zero
  · linarith [show 0 ≤ 2 * beta / d by positivity [h.beta_nonneg]]
  · have hbeta_pos : 0 < beta := by rw [← hlam_zero, zero_mul, zero_add] at h1; linarith
    linarith [show 0 < 2 * beta / d by positivity]

/-- Positivity of `driftGamma lam beta d` under geometric drift on a nonempty space for a Markov
kernel `Q` and `1 ≤ d`. -/
theorem IsGeometricDrift.driftGamma_pos [MeasurableSpace X] [Nonempty X]
    {Q : Kernel X X} [IsMarkovKernel Q] {V : X → ℝ} {lam beta d : ℝ}
    (h : IsGeometricDrift Q V lam beta) (hd : 1 ≤ d) : 0 < driftGamma lam beta d :=
  driftGamma_pos_of_prob_point h (Classical.arbitrary X) hd

/-- The small set `C = {x : X | V x ≤ d}` associated with `V` and level `d`. -/
def driftSmallSet (V : X → ℝ) (d : ℝ) : Set X := {x : X | V x ≤ d}

/-- Definitional unfolding of `driftSmallSet`. -/
theorem driftSmallSet_def (V : X → ℝ) (d : ℝ) : driftSmallSet V d = {x : X | V x ≤ d} := by rfl

/-- Membership characterization for `driftSmallSet`. -/
@[simp]
theorem mem_driftSmallSet_iff {V : X → ℝ} {d : ℝ} {x : X} :
    x ∈ driftSmallSet V d ↔ V x ≤ d := by rfl

/-- Measurability of `driftSmallSet V d` when `V` is measurable. -/
theorem measurableSet_driftSmallSet [MeasurableSpace X] {V : X → ℝ} (hV : Measurable V)
    (d : ℝ) : MeasurableSet (driftSmallSet V d) := hV measurableSet_Iic

/-- Symmetrized pair potential `W(x, x') = (V x + V x') / 2`. -/
def pairPotential (V : X → ℝ) (p : X × X) : ℝ := (V p.1 + V p.2) / 2

/-- Definitional unfolding of `pairPotential`. -/
theorem pairPotential_def (V : X → ℝ) : pairPotential V = fun p ↦ (V p.1 + V p.2) / 2 := by rfl

/-- Pointwise evaluation of `pairPotential`. -/
@[simp]
theorem pairPotential_apply (V : X → ℝ) (p : X × X) :
    pairPotential V p = (V p.1 + V p.2) / 2 := by rfl

/-- Measurability of `pairPotential V` when `V` is measurable. -/
theorem measurable_pairPotential [MeasurableSpace X] {V : X → ℝ} (hV : Measurable V) :
    Measurable (pairPotential V) := by
  rw [pairPotential_def]
  exact ((hV.comp measurable_fst).add (hV.comp measurable_snd)).div_const 2

/-- Lower bound `1 ≤ pairPotential V p` when `1 ≤ V x` for all `x`. -/
theorem one_le_pairPotential {V : X → ℝ} (hV : ∀ x, 1 ≤ V x) (p : X × X) :
    1 ≤ pairPotential V p := by rw [pairPotential_apply]; linarith [hV p.1, hV p.2]

/-- Upper bound `pairPotential V p ≤ d` on `driftSmallSet V d ×ˢ driftSmallSet V d`. -/
theorem pairPotential_le_of_mem_prod {V : X → ℝ} {d : ℝ} {p : X × X}
    (hp : p ∈ driftSmallSet V d ×ˢ driftSmallSet V d) : pairPotential V p ≤ d := by
  rw [mem_prod, mem_driftSmallSet_iff, mem_driftSmallSet_iff] at hp
  rw [pairPotential_apply]; linarith

/-- Lower bound `d / 2 ≤ pairPotential V p` outside `driftSmallSet V d ×ˢ driftSmallSet V d`. -/
theorem div_two_le_pairPotential_of_notMem_prod {V : X → ℝ} (hV : ∀ x, 1 ≤ V x) {d : ℝ}
    {p : X × X} (hp : p ∉ driftSmallSet V d ×ˢ driftSmallSet V d) :
    d / 2 ≤ pairPotential V p := by
  rw [mem_prod, mem_driftSmallSet_iff, mem_driftSmallSet_iff, not_and_or, not_le, not_le] at hp
  have h1 : 0 ≤ V p.1 := zero_le_one.trans (hV p.1)
  have h2 : 0 ≤ V p.2 := zero_le_one.trans (hV p.2)
  rw [pairPotential_apply]; rcases hp with hlt | hlt <;> linarith

private lemma integrable_fst_of_fst_eq [MeasurableSpace X] {ρ : Measure (X × X)} {μ : Measure X}
    {V : X → ℝ} (hfst : ρ.fst = μ) (hV : Integrable V μ) :
    Integrable (fun p : X × X ↦ V p.1) ρ :=
  (by change Integrable V ρ.fst; rwa [hfst] : Integrable V (ρ.map Prod.fst)).comp_measurable
    measurable_fst

private lemma integrable_snd_of_snd_eq [MeasurableSpace X] {ρ : Measure (X × X)} {μ : Measure X}
    {V : X → ℝ} (hsnd : ρ.snd = μ) (hV : Integrable V μ) :
    Integrable (fun p : X × X ↦ V p.2) ρ :=
  (by change Integrable V ρ.snd; rwa [hsnd] : Integrable V (ρ.map Prod.snd)).comp_measurable
    measurable_snd

private lemma integral_fst_of_fst_eq [MeasurableSpace X] {ρ : Measure (X × X)} {μ : Measure X}
    {V : X → ℝ} (hV : Integrable V μ) (hfst : ρ.fst = μ) :
    ∫ p : X × X, V p.1 ∂ρ = ∫ x, V x ∂μ :=
  ((integral_map measurable_fst.aemeasurable (by
    change AEStronglyMeasurable V ρ.fst; rw [hfst]; exact hV.aestronglyMeasurable)).symm).trans
    (by change ∫ x, V x ∂ρ.fst = _; rw [hfst])

private lemma integral_snd_of_snd_eq [MeasurableSpace X] {ρ : Measure (X × X)} {μ : Measure X}
    {V : X → ℝ} (hV : Integrable V μ) (hsnd : ρ.snd = μ) :
    ∫ p : X × X, V p.2 ∂ρ = ∫ x, V x ∂μ :=
  ((integral_map measurable_snd.aemeasurable (by
    change AEStronglyMeasurable V ρ.snd; rw [hsnd]; exact hV.aestronglyMeasurable)).symm).trans
    (by change ∫ x, V x ∂ρ.snd = _; rw [hsnd])

/-- Integrability of `pairPotential V` under any Markov coupling `hatQ p`. -/
theorem IsMarkovCoupling.integrable_pairPotential [MeasurableSpace X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} (hhatQ : IsMarkovCoupling Q hatQ) {V : X → ℝ}
    (hV_int : ∀ x, Integrable V (Q x)) (p : X × X) :
    Integrable (pairPotential V) (hatQ p) := by
  have hfst := integrable_fst_of_fst_eq (hhatQ.isCoupling p).fst_eq (hV_int p.1)
  have hsnd := integrable_snd_of_snd_eq (hhatQ.isCoupling p).snd_eq (hV_int p.2)
  simpa [pairPotential_def] using (hfst.add hsnd).div_const 2

/-- Identity `(hatQ (pairPotential V)) p = (Q V p.1 + Q V p.2) / 2` for any Markov coupling. -/
theorem IsMarkovCoupling.rightMarkovOp_pairPotential_eq [MeasurableSpace X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} (hhatQ : IsMarkovCoupling Q hatQ) {V : X → ℝ}
    (hV_int : ∀ x, Integrable V (Q x)) (p : X × X) :
    rightMarkovOp hatQ (pairPotential V) p =
      (rightMarkovOp Q V p.1 + rightMarkovOp Q V p.2) / 2 := by
  have hfst := integrable_fst_of_fst_eq (hhatQ.isCoupling p).fst_eq (hV_int p.1)
  have hsnd := integrable_snd_of_snd_eq (hhatQ.isCoupling p).snd_eq (hV_int p.2)
  rw [rightMarkovOp_def, rightMarkovOp_def, rightMarkovOp_def]
  simp only [pairPotential_apply]
  rw [integral_div, integral_add hfst hsnd,
    integral_fst_of_fst_eq (hV_int p.1) (hhatQ.isCoupling p).fst_eq,
    integral_snd_of_snd_eq (hV_int p.2) (hhatQ.isCoupling p).snd_eq]

/-- Geometric drift inequality for `pairPotential V` under any Markov coupling `hatQ`. -/
theorem IsMarkovCoupling.rightMarkovOp_pairPotential_le [MeasurableSpace X] {Q : Kernel X X}
    {hatQ : Kernel (X × X) (X × X)} (hhatQ : IsMarkovCoupling Q hatQ) {V : X → ℝ}
    {lam beta : ℝ} (hV : IsGeometricDrift Q V lam beta) (p : X × X) :
    rightMarkovOp hatQ (pairPotential V) p ≤ lam * pairPotential V p + beta := by
  rw [hhatQ.rightMarkovOp_pairPotential_eq hV.integrable p, pairPotential_apply]
  linarith [hV.rightMarkovOp_le p.1, hV.rightMarkovOp_le p.2]

/-- Real-valued initial drift energy `H(μ, μ') = (∫ V dμ + ∫ V dμ') / 2`. -/
def driftH [MeasurableSpace X] (V : X → ℝ) (μ μ' : Measure X) : ℝ :=
  (∫ x, V x ∂μ + ∫ x, V x ∂μ') / 2

/-- Definitional unfolding of `driftH`. -/
theorem driftH_def [MeasurableSpace X] (V : X → ℝ) (μ μ' : Measure X) :
    driftH V μ μ' = (∫ x, V x ∂μ + ∫ x, V x ∂μ') / 2 := by rfl

/-- Symmetry `driftH V μ μ' = driftH V μ' μ`. -/
theorem driftH_comm [MeasurableSpace X] (V : X → ℝ) (μ μ' : Measure X) :
    driftH V μ μ' = driftH V μ' μ := by rw [driftH_def, driftH_def, add_comm]

/-- Nonnegativity of `driftH V μ μ'` when `V` is nonnegative. -/
theorem driftH_nonneg [MeasurableSpace X] {V : X → ℝ} (hV : ∀ x, 0 ≤ V x)
    (μ μ' : Measure X) : 0 ≤ driftH V μ μ' := by
  rw [driftH_def]
  exact div_nonneg (add_nonneg (integral_nonneg hV) (integral_nonneg hV)) (by norm_num)

/-- Extended-nonnegative initial drift energy `H(μ, μ')` in `ℝ≥0∞`. -/
def ennrealDriftH [MeasurableSpace X] (V : X → ℝ) (μ μ' : Measure X) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (V x) ∂μ + ∫⁻ x, ENNReal.ofReal (V x) ∂μ') / 2

/-- Definitional unfolding of `ennrealDriftH`. -/
theorem ennrealDriftH_def [MeasurableSpace X] (V : X → ℝ) (μ μ' : Measure X) :
    ennrealDriftH V μ μ' =
      (∫⁻ x, ENNReal.ofReal (V x) ∂μ + ∫⁻ x, ENNReal.ofReal (V x) ∂μ') / 2 := by rfl

/-- Symmetry `ennrealDriftH V μ μ' = ennrealDriftH V μ' μ`. -/
theorem ennrealDriftH_comm [MeasurableSpace X] (V : X → ℝ) (μ μ' : Measure X) :
    ennrealDriftH V μ μ' = ennrealDriftH V μ' μ := by
  rw [ennrealDriftH_def, ennrealDriftH_def, add_comm]

/-- Agreement of `ennrealDriftH` with `ENNReal.ofReal (driftH V μ μ')` for integrable `V ≥ 0`. -/
theorem ennrealDriftH_eq_ofReal_driftH [MeasurableSpace X] {V : X → ℝ} (hV : ∀ x, 0 ≤ V x)
    {μ μ' : Measure X} (hμ : Integrable V μ) (hμ' : Integrable V μ') :
    ennrealDriftH V μ μ' = ENNReal.ofReal (driftH V μ μ') := by
  rw [ennrealDriftH_def, driftH_def,
    ← ofReal_integral_eq_lintegral_ofReal hμ (.of_forall hV),
    ← ofReal_integral_eq_lintegral_ofReal hμ' (.of_forall hV),
    ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_add (integral_nonneg hV) (integral_nonneg hV)]
  norm_num

/-- `ennrealDriftH V μ μ' = ⊤` when `V ≥ 0` is measurable and non-integrable under `μ` or `μ'`. -/
theorem ennrealDriftH_eq_top_of_not_integrable [MeasurableSpace X] {V : X → ℝ}
    (hV_meas : Measurable V) (hV_nonneg : ∀ x, 0 ≤ V x) {μ μ' : Measure X}
    (h : ¬ Integrable V μ ∨ ¬ Integrable V μ') : ennrealDriftH V μ μ' = ⊤ := by
  have htop : ∀ {ν : Measure X}, ¬ Integrable V ν → ∫⁻ x, ENNReal.ofReal (V x) ∂ν = ⊤ := by
    intro ν hnot; by_contra hne; apply hnot
    refine ⟨hV_meas.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖V x‖ₑ ∂ν < ⊤
    have heq : (fun x ↦ ‖V x‖ₑ) = fun x ↦ ENNReal.ofReal (V x) :=
      funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hV_nonneg x)]
    rw [heq]; exact lt_top_iff_ne_top.mpr hne
  rw [ennrealDriftH_def]
  rcases h with hnot | hnot
  · rw [htop hnot, top_add, ENNReal.top_div]; simp
  · rw [htop hnot, add_top, ENNReal.top_div]; simp

private lemma integrable_pairPotential_prod [MeasurableSpace X] {V : X → ℝ}
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable V μ) (hμ' : Integrable V μ') :
    Integrable (pairPotential V) (μ.prod μ') := by
  have hfst := integrable_fst_of_fst_eq (by simp : (μ.prod μ').fst = μ) hμ
  have hsnd := integrable_snd_of_snd_eq (by simp : (μ.prod μ').snd = μ') hμ'
  simpa [pairPotential_def] using (hfst.add hsnd).div_const 2

/-- Integral of `pairPotential V` under `μ.prod μ'` equals `driftH V μ μ'` for probability
measures `μ`, `μ'`. -/
theorem integral_pairPotential_prod_eq_driftH [MeasurableSpace X] {V : X → ℝ}
    {μ μ' : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable V μ) (hμ' : Integrable V μ') :
    ∫ p, pairPotential V p ∂(μ.prod μ') = driftH V μ μ' := by
  have hfst := integrable_fst_of_fst_eq (by simp : (μ.prod μ').fst = μ) hμ
  have hsnd := integrable_snd_of_snd_eq (by simp : (μ.prod μ').snd = μ') hμ'
  rw [driftH_def]; simp only [pairPotential_apply]
  rw [integral_div, integral_add hfst hsnd,
    integral_fst_of_fst_eq hμ (by simp : (μ.prod μ').fst = μ),
    integral_snd_of_snd_eq hμ' (by simp : (μ.prod μ').snd = μ')]

end DriftCondition

section VisitCounts

variable {Ω X : Type*}

/-- Number of visits of `Z` to `C ×ˢ C` up to and including time `t`. -/
def visitCount (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range (t + 1), @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `visitCount`. -/
theorem visitCount_def (C : Set X) (Z : ℕ → Ω → X × X) :
    visitCount C Z = fun t ω ↦
      ∑ i ∈ Finset.range (t + 1), @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Pointwise evaluation of `visitCount`. -/
theorem visitCount_apply (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    visitCount C Z t ω =
      ∑ i ∈ Finset.range (t + 1), @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0 := by
  rfl

/-- Number of visits of `Z` to `C ×ˢ C` strictly before time `t` (`N_{-1} = 0` at `t = 0`). -/
def prevVisitCount (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range t, @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `prevVisitCount`. -/
theorem prevVisitCount_def (C : Set X) (Z : ℕ → Ω → X × X) :
    prevVisitCount C Z = fun t ω ↦
      ∑ i ∈ Finset.range t, @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0 := by rfl

/-- Pointwise evaluation of `prevVisitCount`. -/
theorem prevVisitCount_apply (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    prevVisitCount C Z t ω =
      ∑ i ∈ Finset.range t, @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0 := by rfl

/-- Initial value `N_{-1} = 0`. -/
@[simp]
theorem prevVisitCount_zero (C : Set X) (Z : ℕ → Ω → X × X) (ω : Ω) :
    prevVisitCount C Z 0 ω = 0 := by simp [prevVisitCount_apply]

/-- Recursion `prevVisitCount C Z (t + 1) ω = visitCount C Z t ω`. -/
theorem prevVisitCount_succ (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    prevVisitCount C Z (t + 1) ω = visitCount C Z t ω := by rfl

/-- Decomposition `visitCount C Z t ω = prevVisitCount C Z t ω + 1_{Z t ω ∈ C ×ˢ C}`. -/
theorem visitCount_eq_prevVisitCount_add (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    visitCount C Z t ω =
      prevVisitCount C Z t ω + @ite ℕ (Z t ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0 := by
  rw [visitCount_apply, prevVisitCount_apply, Finset.sum_range_succ]

/-- When `Z t ω ∈ C ×ˢ C`, `visitCount C Z t ω = prevVisitCount C Z t ω + 1`. -/
theorem visitCount_eq_prevVisitCount_add_one_of_mem {C : Set X} {Z : ℕ → Ω → X × X} {t : ℕ}
    {ω : Ω} (hmem : Z t ω ∈ C ×ˢ C) :
    visitCount C Z t ω = prevVisitCount C Z t ω + 1 := by
  classical
  simp [visitCount_eq_prevVisitCount_add, hmem]

/-- When `Z t ω ∉ C ×ˢ C`, `visitCount C Z t ω = prevVisitCount C Z t ω`. -/
theorem visitCount_eq_prevVisitCount_of_notMem {C : Set X} {Z : ℕ → Ω → X × X} {t : ℕ}
    {ω : Ω} (hmem : Z t ω ∉ C ×ˢ C) :
    visitCount C Z t ω = prevVisitCount C Z t ω := by
  classical
  simp [visitCount_eq_prevVisitCount_add, hmem]

/-- Monotonicity `prevVisitCount C Z t ω ≤ visitCount C Z t ω`. -/
theorem prevVisitCount_le_visitCount (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    prevVisitCount C Z t ω ≤ visitCount C Z t ω := by
  rw [visitCount_eq_prevVisitCount_add]; exact Nat.le_add_right _ _

/-- Upper bound `prevVisitCount C Z t ω ≤ t`. -/
theorem prevVisitCount_le (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    prevVisitCount C Z t ω ≤ t := by
  rw [prevVisitCount_apply]
  calc ∑ i ∈ Finset.range t, @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0
      ≤ ∑ _ ∈ Finset.range t, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = t := by simp

/-- Upper bound `visitCount C Z t ω ≤ t + 1`. -/
theorem visitCount_le_add_one (C : Set X) (Z : ℕ → Ω → X × X) (t : ℕ) (ω : Ω) :
    visitCount C Z t ω ≤ t + 1 := by
  rw [← prevVisitCount_succ]; exact prevVisitCount_le C Z (t + 1) ω

/-- `ℱ t`-measurability of `prevVisitCount C Z t` when `C` is measurable and `Z` is adapted. -/
theorem measurable_prevVisitCount {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {ℱ : Filtration ℕ mΩ} {C : Set X} (hC : MeasurableSet C) {Z : ℕ → Ω → X × X}
    (hZ : Adapted ℱ Z) (t : ℕ) : Measurable[ℱ t] (prevVisitCount C Z t) := by
  classical
  rw [show prevVisitCount C Z t = fun ω ↦ ∑ i ∈ Finset.range t,
      @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0 from
    funext fun ω ↦ prevVisitCount_apply C Z t ω]
  refine Finset.measurable_sum (Finset.range t) fun i hi ↦ Measurable.ite
    ((hC.prod hC).preimage ((hZ i).mono (ℱ.mono (Finset.mem_range.mp hi).le) le_rfl))
    measurable_const measurable_const

/-- `ℱ t`-measurability of `visitCount C Z t` when `C` is measurable and `Z` is adapted. -/
theorem measurable_visitCount {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {ℱ : Filtration ℕ mΩ} {C : Set X} (hC : MeasurableSet C) {Z : ℕ → Ω → X × X}
    (hZ : Adapted ℱ Z) (t : ℕ) : Measurable[ℱ t] (visitCount C Z t) := by
  classical
  rw [show visitCount C Z t = fun ω ↦ ∑ i ∈ Finset.range (t + 1),
      @ite ℕ (Z i ω ∈ C ×ˢ C) (Classical.propDecidable _) 1 0 from
    funext fun ω ↦ visitCount_apply C Z t ω]
  refine Finset.measurable_sum (Finset.range (t + 1)) fun i hi ↦ Measurable.ite
    ((hC.prod hC).preimage ((hZ i).mono (ℱ.mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      le_rfl)) measurable_const measurable_const

end VisitCounts

section MarkovStep

/-- One-step set Lebesgue integral identity for a `Markov-(Q, μ)` process and any measurable
nonnegative function `g : X → ℝ≥0∞`. -/
theorem IsMarkovProcess.setLIntegral_succ_eq {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} [IsMarkovKernel Q] {μ : Measure X}
    (h : IsMarkovProcess P ℱ Xproc Q μ) (t : ℕ) {g : X → ℝ≥0∞} (hg : Measurable g)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    ∫⁻ ω in A, g (Xproc (t + 1) ω) ∂P = ∫⁻ ω in A, ∫⁻ y, g y ∂(Q (Xproc t ω)) ∂P := by
  let s : ℕ → SimpleFunc X ℝ≥0∞ := SimpleFunc.eapprox g
  have hstep : ∀ n : ℕ, ∫⁻ ω in A, s n (Xproc (t + 1) ω) ∂P =
      ∫⁻ ω in A, ∫⁻ y, s n y ∂(Q (Xproc t ω)) ∂P := fun n ↦ by
    let fn : X → ℝ := fun x ↦ (s n x).toReal
    have hfn_meas : Measurable fn := (s n).measurable.ennreal_toReal
    have hfn_nn : ∀ x, 0 ≤ fn x := fun _ ↦ ENNReal.toReal_nonneg
    have hfn_bdd : ∀ x, |fn x| ≤ ∑ r ∈ (s n).range, r.toReal := fun x ↦ by
      dsimp only [fn]; rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact Finset.single_le_sum (f := ENNReal.toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) ((s n).mem_range_self x)
    have heq := congrArg ENNReal.ofReal (h.setIntegral_succ_eq t hfn_meas hfn_bdd hA)
    have := h.isProbabilityMeasure
    have hlhs_int : Integrable (fun ω ↦ fn (Xproc (t + 1) ω)) (P.restrict A) :=
      .of_bound (hfn_meas.comp (h.measurable (t + 1))).aestronglyMeasurable _
        (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hfn_bdd (Xproc (t + 1) ω))
    have hrhs_nn : ∀ x, 0 ≤ rightMarkovOp Q fn x := fun x ↦ by
      rw [rightMarkovOp_def]; exact integral_nonneg hfn_nn
    have hrhs_int : Integrable (fun ω ↦ rightMarkovOp Q fn (Xproc t ω)) (P.restrict A) := by
      refine .of_bound ((hfn_meas.stronglyMeasurable.integral_kernel.measurable).comp
        (h.measurable t)).aestronglyMeasurable (∑ r ∈ (s n).range, r.toReal)
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hrhs_nn (Xproc t ω)), rightMarkovOp_def]
      calc ∫ y, fn y ∂(Q (Xproc t ω)) ≤ ∫ _, (∑ r ∈ (s n).range, r.toReal) ∂(Q (Xproc t ω)) :=
            integral_mono (.of_bound hfn_meas.aestronglyMeasurable _
              (.of_forall fun z ↦ by simpa [Real.norm_eq_abs] using hfn_bdd z))
              (integrable_const _) fun y ↦ by simpa [abs_of_nonneg (hfn_nn y)] using hfn_bdd y
        _ = ∑ r ∈ (s n).range, r.toReal := by simp
    rw [ofReal_integral_eq_lintegral_ofReal hlhs_int (.of_forall fun _ ↦ hfn_nn _),
      ofReal_integral_eq_lintegral_ofReal hrhs_int (.of_forall fun _ ↦ hrhs_nn _)] at heq
    have hlhs_eq : ∫⁻ ω in A, ENNReal.ofReal (fn (Xproc (t + 1) ω)) ∂P =
        ∫⁻ ω in A, s n (Xproc (t + 1) ω) ∂P :=
      lintegral_congr fun _ ↦ ENNReal.ofReal_toReal (SimpleFunc.eapprox_lt_top g n _).ne
    have hrhs_eq : ∫⁻ ω in A, ENNReal.ofReal (rightMarkovOp Q fn (Xproc t ω)) ∂P =
        ∫⁻ ω in A, ∫⁻ y, s n y ∂(Q (Xproc t ω)) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      have hQint : Integrable fn (Q (Xproc t ω)) := .of_bound hfn_meas.aestronglyMeasurable _
        (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hfn_bdd y)
      rw [rightMarkovOp_def, ofReal_integral_eq_lintegral_ofReal hQint (.of_forall hfn_nn)]
      exact lintegral_congr fun y ↦ ENNReal.ofReal_toReal (SimpleFunc.eapprox_lt_top g n y).ne
    rwa [hlhs_eq, hrhs_eq] at heq
  have hlhs : ∫⁻ ω in A, g (Xproc (t + 1) ω) ∂P =
      ⨆ n, ∫⁻ ω in A, s n (Xproc (t + 1) ω) ∂P := by
    rw [show (fun ω ↦ g (Xproc (t + 1) ω)) = fun ω ↦ ⨆ n, s n (Xproc (t + 1) ω) from
      funext fun ω ↦ (SimpleFunc.iSup_eapprox_apply hg _).symm]
    exact lintegral_iSup (fun n ↦ (s n).measurable.comp (h.measurable (t + 1)))
      fun _ _ hij ω ↦ SimpleFunc.monotone_eapprox g hij (Xproc (t + 1) ω)
  have hrhs : ∫⁻ ω in A, ∫⁻ y, g y ∂(Q (Xproc t ω)) ∂P =
      ⨆ n, ∫⁻ ω in A, ∫⁻ y, s n y ∂(Q (Xproc t ω)) ∂P := by
    have hsup : (fun ω ↦ ∫⁻ y, g y ∂(Q (Xproc t ω))) =
        fun ω ↦ ⨆ n, ∫⁻ y, s n y ∂(Q (Xproc t ω)) := by
      ext ω
      conv_lhs => rw [show g = fun y ↦ ⨆ n, s n y from
        funext fun y ↦ (SimpleFunc.iSup_eapprox_apply hg y).symm]
      exact lintegral_iSup (fun n ↦ (s n).measurable) fun _ _ hij y ↦
        SimpleFunc.monotone_eapprox g hij y
    rw [hsup]
    exact lintegral_iSup (fun n ↦ (s n).measurable.lintegral_kernel.comp (h.measurable t))
      fun _ _ hij ω ↦ lintegral_mono fun y ↦ SimpleFunc.monotone_eapprox g hij y
  rw [hlhs, hrhs]; exact iSup_congr hstep

/-- One-step set Bochner integral identity for a `Markov-(Q, μ)` process and an integrable
nonnegative measurable function `f : X → ℝ`. -/
theorem IsMarkovProcess.setIntegral_succ_eq_of_integrable {Ω X : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace X] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Xproc : ℕ → Ω → X}
    {Q : Kernel X X} [IsMarkovKernel Q] {μ : Measure X}
    (h : IsMarkovProcess P ℱ Xproc Q μ) (t : ℕ) {f : X → ℝ} (hf_meas : Measurable f)
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_next : Integrable (fun ω ↦ f (Xproc (t + 1) ω)) P)
    (hfQ : ∀ x, Integrable f (Q x))
    (hf_curr : Integrable (fun ω ↦ rightMarkovOp Q f (Xproc t ω)) P)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, f (Xproc (t + 1) ω) ∂P = ∫ ω in A, rightMarkovOp Q f (Xproc t ω) ∂P := by
  have hlin := h.setLIntegral_succ_eq t hf_meas.ennreal_ofReal hA
  have hrhs_nn : ∀ x, 0 ≤ rightMarkovOp Q f x := fun x ↦ by
    rw [rightMarkovOp_def]; exact integral_nonneg hf_nonneg
  have hcongr : (fun ω ↦ ∫⁻ y, ENNReal.ofReal (f y) ∂(Q (Xproc t ω))) =
      fun ω ↦ ENNReal.ofReal (rightMarkovOp Q f (Xproc t ω)) := funext fun ω ↦ by
    rw [rightMarkovOp_def]
    exact (ofReal_integral_eq_lintegral_ofReal (hfQ (Xproc t ω)) (.of_forall hf_nonneg)).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hf_next.integrableOn (.of_forall fun _ ↦ hf_nonneg _),
    hcongr, ← ofReal_integral_eq_lintegral_ofReal hf_curr.integrableOn
      (.of_forall fun _ ↦ hrhs_nn _)] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg (ℱ.le t A hA) fun _ _ ↦ hf_nonneg _)
    (setIntegral_nonneg (ℱ.le t A hA) fun _ _ ↦ hrhs_nn _)).mp hlin

end MarkovStep

section SupermartingaleAndLemma22

variable {Ω X : Type*}

/-- Drift supermartingale `M_t = γ ^ (-t) * d ^ (-N_{t-1}) * W(Z_t)`, using `N_{-1} = 0`. -/
def driftMartingale (V : X → ℝ) (lam beta d : ℝ) (C : Set X) (Z : ℕ → Ω → X × X)
    (t : ℕ) (ω : Ω) : ℝ :=
  driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-(prevVisitCount C Z t ω : ℤ)) *
    pairPotential V (Z t ω)

/-- Definitional unfolding of `driftMartingale`. -/
theorem driftMartingale_def (V : X → ℝ) (lam beta d : ℝ) (C : Set X) (Z : ℕ → Ω → X × X) :
    driftMartingale V lam beta d C Z = fun (t : ℕ) (ω : Ω) ↦
      driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-(prevVisitCount C Z t ω : ℤ)) *
        pairPotential V (Z t ω) := by rfl

/-- Pointwise evaluation of `driftMartingale`. -/
theorem driftMartingale_apply (V : X → ℝ) (lam beta d : ℝ) (C : Set X) (Z : ℕ → Ω → X × X)
    (t : ℕ) (ω : Ω) :
    driftMartingale V lam beta d C Z t ω =
      driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-(prevVisitCount C Z t ω : ℤ)) *
        pairPotential V (Z t ω) := by rfl

private lemma driftMartingale_nonneg {V : X → ℝ} (hV : ∀ x, 1 ≤ V x) {lam beta d : ℝ}
    (hγ : 0 ≤ driftGamma lam beta d) (hd : 0 ≤ d) (C : Set X) (Z : ℕ → Ω → X × X)
    (t : ℕ) (ω : Ω) : 0 ≤ driftMartingale V lam beta d C Z t ω := by
  rw [driftMartingale_apply]
  exact mul_nonneg (mul_nonneg (zpow_nonneg hγ _) (zpow_nonneg hd _))
    (zero_le_one.trans (one_le_pairPotential hV _))

private lemma zpow_neg_succ_mul (a : ℝ) (ha : a ≠ 0) (k : ℕ) :
    a ^ (-((k + 1 : ℕ) : ℤ)) * a = a ^ (-(k : ℤ)) := by
  conv_lhs => rhs; rw [← zpow_one a]
  rw [← zpow_add₀ ha]; congr 1; omega

private lemma driftGamma_pos_of_markov {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)} {γ₀ : Measure (X × X)}
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta)
    (hhatQ : IsMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ γ₀) (hd : 1 ≤ d) :
    0 < driftGamma lam beta d := by
  have := hZ.isProbabilityMeasure
  have := hhatQ.isMarkovKernel
  have hne : (Set.univ : Set Ω).Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    have hp : P Set.univ = 1 := measure_univ; rw [h, measure_empty] at hp; exact zero_ne_one hp
  obtain ⟨ω₀, _⟩ := hne
  have hQ_prob : IsProbabilityMeasure (Q (Z 0 ω₀).1) := by
    rw [← (hhatQ.isCoupling ((Z 0 ω₀).1, (Z 0 ω₀).1)).fst_eq]; infer_instance
  exact driftGamma_pos_of_prob_point hV (Z 0 ω₀).1 hd

/-- Integrability of `ω ↦ pairPotential V (Z t ω)` for every `t : ℕ` when `V` is integrable under
both initial marginals `μ` and `μ'`. -/
theorem integrable_pairPotential_comp {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)} {μ μ' : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {V : X → ℝ} {lam beta : ℝ} (hV : IsGeometricDrift Q V lam beta)
    (hhatQ : IsMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ (μ.prod μ'))
    (hμ : Integrable V μ) (hμ' : Integrable V μ') (t : ℕ) :
    Integrable (fun ω ↦ pairPotential V (Z t ω)) P := by
  have := hZ.isProbabilityMeasure
  have := hhatQ.isMarkovKernel
  induction t with
  | zero => exact hZ.hasLaw_zero.integrable_comp (integrable_pairPotential_prod hμ hμ')
  | succ t ih =>
    refine ⟨((measurable_pairPotential hV.measurable).comp
      (hZ.measurable (t + 1))).aestronglyMeasurable, ?_⟩
    change ∫⁻ ω, ‖pairPotential V (Z (t + 1) ω)‖ₑ ∂P < ⊤
    have heq_norm : ∀ s : ℕ, (fun ω ↦ ‖pairPotential V (Z s ω)‖ₑ) =
        fun ω ↦ ENNReal.ofReal (pairPotential V (Z s ω)) := fun s ↦ funext fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (zero_le_one.trans (one_le_pairPotential hV.one_le _))]
    have hstep := hZ.setLIntegral_succ_eq t
      (measurable_pairPotential hV.measurable).ennreal_ofReal MeasurableSet.univ
    simp only [Measure.restrict_univ] at hstep
    rw [heq_norm (t + 1), hstep]
    have hpt : ∀ ω, ∫⁻ q, ENNReal.ofReal (pairPotential V q) ∂(hatQ (Z t ω)) ≤
        ENNReal.ofReal lam * ENNReal.ofReal (pairPotential V (Z t ω)) + ENNReal.ofReal beta :=
      fun ω ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hhatQ.integrable_pairPotential hV.integrable _)
          (.of_forall fun q ↦ zero_le_one.trans (one_le_pairPotential hV.one_le q)),
        ← rightMarkovOp_def, ← ENNReal.ofReal_mul hV.lam_nonneg, ← ENNReal.ofReal_add
          (mul_nonneg hV.lam_nonneg (zero_le_one.trans (one_le_pairPotential hV.one_le _)))
          hV.beta_nonneg]
      exact ENNReal.ofReal_le_ofReal (hhatQ.rightMarkovOp_pairPotential_le hV (Z t ω))
    have hmeas_t : Measurable fun ω ↦ ENNReal.ofReal (pairPotential V (Z t ω)) :=
      ((measurable_pairPotential hV.measurable).comp (hZ.measurable t)).ennreal_ofReal
    have hbound : ∫⁻ ω, ∫⁻ q, ENNReal.ofReal (pairPotential V q) ∂(hatQ (Z t ω)) ∂P ≤
        ENNReal.ofReal lam * ∫⁻ ω, ENNReal.ofReal (pairPotential V (Z t ω)) ∂P +
          ENNReal.ofReal beta := (lintegral_mono hpt).trans_eq (by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hmeas_t,
        lintegral_const, measure_univ, mul_one])
    exact lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by rw [← heq_norm t]; exact ih.hasFiniteIntegral), ENNReal.ofReal_lt_top⟩)

/-- The process `driftMartingale V lam beta d (driftSmallSet V d) Z` is an `ℱ`-supermartingale
under `P`. -/
theorem supermartingale_driftMartingale {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)} {μ μ' : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta)
    (hhatQ : IsMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ (μ.prod μ'))
    (hμ : Integrable V μ) (hμ' : Integrable V μ') (hd : 1 ≤ d) :
    Supermartingale (driftMartingale V lam beta d (driftSmallSet V d) Z) ℱ P := by
  have := hZ.isProbabilityMeasure
  have := hhatQ.isMarkovKernel
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hγ_pos : 0 < driftGamma lam beta d := driftGamma_pos_of_markov hV hhatQ hZ hd
  let C : Set X := driftSmallSet V d
  let M : ℕ → Ω → ℝ := driftMartingale V lam beta d C Z
  have hC_meas : MeasurableSet C := measurableSet_driftSmallSet hV.measurable d
  have hW_meas : Measurable (pairPotential V) := measurable_pairPotential hV.measurable
  have hW_int := integrable_pairPotential_comp hV hhatQ hZ hμ hμ'
  have hadp : StronglyAdapted ℱ M := fun t ↦ by
    have hpow := (measurable_from_top : Measurable fun n : ℕ ↦ d ^ (-(n : ℤ))).comp
      (measurable_prevVisitCount hC_meas hZ.adapted t)
    have hM_meas : Measurable[ℱ t] (M t) := by
      change Measurable[ℱ t] (fun ω ↦ driftGamma lam beta d ^ (-(t : ℤ)) *
        d ^ (-(prevVisitCount C Z t ω : ℤ)) * pairPotential V (Z t ω))
      exact (measurable_const.mul hpow).mul (hW_meas.comp (hZ.adapted t))
    exact hM_meas.stronglyMeasurable
  have hint : ∀ t, Integrable (M t) P := fun t ↦ by
    refine Integrable.mono' ((hW_int t).const_mul (driftGamma lam beta d ^ (-(t : ℤ))))
      ((hadp t).measurable.mono (ℱ.le t) le_rfl).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hdz : d ^ (-(prevVisitCount C Z t ω : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hd)
    have hγ_pow : 0 ≤ driftGamma lam beta d ^ (-(t : ℤ)) := zpow_nonneg hγ_pos.le _
    have hW_nn : 0 ≤ pairPotential V (Z t ω) :=
      zero_le_one.trans (one_le_pairPotential hV.one_le _)
    rw [Real.norm_eq_abs,
      abs_of_nonneg (driftMartingale_nonneg hV.one_le hγ_pos.le hd_pos.le C Z t ω),
      driftMartingale_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa using mul_le_mul_of_nonneg_right hdz hW_nn) hγ_pow
  refine supermartingale_of_setIntegral_succ_le hadp hint fun t A hA ↦ ?_
  have hQ_int : Integrable (fun ω ↦ rightMarkovOp hatQ (pairPotential V) (Z t ω)) P := by
    refine Integrable.mono' (((hW_int t).const_mul lam).add (integrable_const beta))
      ((hW_meas.stronglyMeasurable.integral_kernel.measurable).comp
        (hZ.measurable t)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ rightMarkovOp hatQ (pairPotential V) (Z t ω) := by
      rw [rightMarkovOp_def]
      exact integral_nonneg fun q ↦ zero_le_one.trans (one_le_pairPotential hV.one_le q)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact hhatQ.rightMarkovOp_pairPotential_le hV (Z t ω)
  have hγ_cancel := zpow_neg_succ_mul (driftGamma lam beta d) hγ_pos.ne' t
  have step_piece : ∀ {B : Set Ω} (hB : MeasurableSet[ℱ t] B)
      (hsub : (∀ ω ∈ B, Z t ω ∈ C ×ˢ C) ∨ (∀ ω ∈ B, Z t ω ∉ C ×ˢ C)),
      ∫ ω in B, M (t + 1) ω ∂P ≤ ∫ ω in B, M t ω ∂P := fun {B} hB hsub ↦ by
    let Bn : ℕ → Set Ω := fun n ↦ B ∩ {ω | prevVisitCount C Z t ω = n}
    have hBn_meas : ∀ n, MeasurableSet[ℱ t] (Bn n) := fun n ↦
      hB.inter ((measurable_prevVisitCount hC_meas hZ.adapted t) (measurableSet_singleton n))
    have hBn_disj : Set.PairwiseDisjoint (Finset.range (t + 1) : Set ℕ) Bn :=
      fun _ _ _ _ hnm ↦ Set.disjoint_left.mpr fun _ hωn hωm ↦ hnm (hωn.2.symm.trans hωm.2)
    have hBn_union : (⋃ n ∈ Finset.range (t + 1), Bn n) = B := by
      ext ω
      simp only [Bn, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Finset.mem_range, exists_prop]
      exact ⟨fun ⟨_, _, hωB, _⟩ ↦ hωB, fun hωB ↦
        ⟨prevVisitCount C Z t ω, Nat.lt_succ_of_le (prevVisitCount_le C Z t ω), hωB, rfl⟩⟩
    have hsum : ∀ s, ∫ ω in B, M s ω ∂P =
        ∑ n ∈ Finset.range (t + 1), ∫ ω in Bn n, M s ω ∂P := fun s ↦ by
      nth_rw 1 [← hBn_union]
      exact integral_biUnion_finset (Finset.range (t + 1)) (fun n _ ↦ ℱ.le t _ (hBn_meas n))
        hBn_disj fun n _ ↦ (hint s).integrableOn
    rw [hsum (t + 1), hsum t]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hsucc_eq := hZ.setIntegral_succ_eq_of_integrable t hW_meas
      (fun q ↦ zero_le_one.trans (one_le_pairPotential hV.one_le q))
      (hW_int (t + 1)) (hhatQ.integrable_pairPotential hV.integrable) hQ_int (hBn_meas n)
    have hMt_eq : ∫ ω in Bn n, M t ω ∂P =
        (driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-(n : ℤ))) *
          ∫ ω in Bn n, pairPotential V (Z t ω) ∂P := by
      have hcongr : Set.EqOn (M t) (fun ω ↦ (driftGamma lam beta d ^ (-(t : ℤ)) *
          d ^ (-(n : ℤ))) * pairPotential V (Z t ω)) (Bn n) := fun ω hω ↦ by
        dsimp only [M]; rw [driftMartingale_apply, hω.2]
      rw [setIntegral_congr_fun (ℱ.le t _ (hBn_meas n)) hcongr, integral_const_mul]
    have step_const : ∀ (k : ℕ) (κ : ℝ), (∀ ω ∈ Bn n, visitCount C Z t ω = k) →
        (∀ ω ∈ Bn n, rightMarkovOp hatQ (pairPotential V) (Z t ω) ≤ κ * pairPotential V (Z t ω)) →
        driftGamma lam beta d ^ (-((t + 1 : ℕ) : ℤ)) * d ^ (-(k : ℤ)) * κ =
          driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-(n : ℤ)) →
        ∫ ω in Bn n, M (t + 1) ω ∂P ≤ ∫ ω in Bn n, M t ω ∂P := fun k κ hk hQ_pt hcoeff ↦ by
      have hcongr : Set.EqOn (M (t + 1)) (fun ω ↦ (driftGamma lam beta d ^ (-((t + 1 : ℕ) : ℤ)) *
          d ^ (-(k : ℤ))) * pairPotential V (Z (t + 1) ω)) (Bn n) := fun ω hω ↦ by
        dsimp only [M]; rw [driftMartingale_apply, prevVisitCount_succ, hk ω hω]
      have hnn : 0 ≤ driftGamma lam beta d ^ (-((t + 1 : ℕ) : ℤ)) * d ^ (-(k : ℤ)) :=
        mul_nonneg (zpow_nonneg hγ_pos.le _) (zpow_nonneg hd_pos.le _)
      rw [setIntegral_congr_fun (ℱ.le t _ (hBn_meas n)) hcongr, integral_const_mul,
        hsucc_eq, hMt_eq]
      refine (mul_le_mul_of_nonneg_left (setIntegral_mono_on hQ_int.integrableOn
        ((hW_int t).const_mul κ).integrableOn (ℱ.le t _ (hBn_meas n)) hQ_pt) hnn).trans_eq ?_
      rw [integral_const_mul, ← mul_assoc, hcoeff]
    rcases hsub with h_in | h_out
    · refine step_const (n + 1) (d * driftGamma lam beta d)
        (fun ω hω ↦ by rw [visitCount_eq_prevVisitCount_add_one_of_mem (h_in ω hω.1), hω.2])
        (fun ω hω ↦ ?_) (by
          calc driftGamma lam beta d ^ (-((t + 1 : ℕ) : ℤ)) * d ^ (-((n + 1 : ℕ) : ℤ)) *
                (d * driftGamma lam beta d)
              = (driftGamma lam beta d ^ (-((t + 1 : ℕ) : ℤ)) * driftGamma lam beta d) *
                  (d ^ (-((n + 1 : ℕ) : ℤ)) * d) := by ring
            _ = driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-(n : ℤ)) := by
                  rw [hγ_cancel, zpow_neg_succ_mul d hd_pos.ne' n])
      have hW_le_d := pairPotential_le_of_mem_prod (h_in ω hω.1)
      have h1_le_W := one_le_pairPotential hV.one_le (Z t ω)
      have hdg : lam * d + beta ≤ d * driftGamma lam beta d := by
        rw [driftGamma_def, mul_add, mul_div_cancel₀ _ hd_pos.ne']; linarith [hV.beta_nonneg]
      calc rightMarkovOp hatQ (pairPotential V) (Z t ω)
          ≤ lam * pairPotential V (Z t ω) + beta := hhatQ.rightMarkovOp_pairPotential_le hV _
        _ ≤ d * driftGamma lam beta d := by nlinarith [hV.lam_nonneg]
        _ ≤ (d * driftGamma lam beta d) * pairPotential V (Z t ω) := by
            nlinarith [mul_pos hd_pos hγ_pos]
    · refine step_const n (driftGamma lam beta d)
        (fun ω hω ↦ by rw [visitCount_eq_prevVisitCount_of_notMem (h_out ω hω.1), hω.2])
        (fun ω hω ↦ ?_) (by
          calc driftGamma lam beta d ^ (-((t + 1 : ℕ) : ℤ)) * d ^ (-(n : ℤ)) *
                driftGamma lam beta d
              = (driftGamma lam beta d ^ (-((t + 1 : ℕ) : ℤ)) * driftGamma lam beta d) *
                  d ^ (-(n : ℤ)) := by ring
            _ = driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-(n : ℤ)) := by rw [hγ_cancel])
      have hd2_le := div_two_le_pairPotential_of_notMem_prod hV.one_le (h_out ω hω.1)
      have hbeta_le : beta ≤ (2 * beta / d) * pairPotential V (Z t ω) := by
        calc beta = (2 * beta / d) * (d / 2) := by field_simp [hd_pos.ne']
          _ ≤ (2 * beta / d) * pairPotential V (Z t ω) := by gcongr; positivity [hV.beta_nonneg]
      calc rightMarkovOp hatQ (pairPotential V) (Z t ω)
          ≤ lam * pairPotential V (Z t ω) + beta := hhatQ.rightMarkovOp_pairPotential_le hV _
        _ ≤ driftGamma lam beta d * pairPotential V (Z t ω) := by
            rw [driftGamma_def, add_mul]; gcongr
  let A_in : Set Ω := A ∩ {ω | Z t ω ∈ C ×ˢ C}
  let A_out : Set Ω := A ∩ {ω | Z t ω ∉ C ×ˢ C}
  have hZ_pre : MeasurableSet[ℱ t] {ω | Z t ω ∈ C ×ˢ C} :=
    (hC_meas.prod hC_meas).preimage (hZ.adapted t)
  have hA_out : MeasurableSet[ℱ t] A_out := hA.inter hZ_pre.compl
  have hdisj : Disjoint A_in A_out := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
  have hunion : A_in ∪ A_out = A := by
    ext ω; simp only [A_in, A_out, mem_union, mem_inter_iff, mem_ofPred_eq]; tauto
  change ∫ ω in A, M (t + 1) ω ∂P ≤ ∫ ω in A, M t ω ∂P
  rw [← hunion, setIntegral_union hdisj (ℱ.le t _ hA_out) (hint (t + 1)).integrableOn
      (hint (t + 1)).integrableOn,
    setIntegral_union hdisj (ℱ.le t _ hA_out) (hint t).integrableOn (hint t).integrableOn]
  exact add_le_add (step_piece (hA.inter hZ_pre) (Or.inl fun _ hω ↦ hω.2))
    (step_piece hA_out (Or.inr fun _ hω ↦ hω.2))

/-- Supermartingale tail bound for `prevVisitCount (driftSmallSet V d) Z t`. -/
theorem prob_prevVisitCount_lt_le {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)} {μ μ' : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta)
    (hhatQ : IsMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ (μ.prod μ'))
    (hμ : Integrable V μ) (hμ' : Integrable V μ') (hd : 1 ≤ d) (t j : ℕ) :
    P.real {ω | prevVisitCount (driftSmallSet V d) Z t ω < j} ≤
      driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' := by
  have := hZ.isProbabilityMeasure
  have hd_pos : 0 < d := zero_lt_one.trans_le hd
  have hγ_pos : 0 < driftGamma lam beta d := driftGamma_pos_of_markov hV hhatQ hZ hd
  let C : Set X := driftSmallSet V d
  let M : ℕ → Ω → ℝ := driftMartingale V lam beta d C Z
  have hM := supermartingale_driftMartingale hV hhatQ hZ hμ hμ' hd
  let S : Set Ω := {ω | prevVisitCount C Z t ω < j}
  have hS_meas : MeasurableSet S :=
    ((measurable_prevVisitCount (measurableSet_driftSmallSet hV.measurable d) hZ.adapted t).mono
      (ℱ.le t) le_rfl) measurableSet_Iio
  let c : ℝ := driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-((j : ℤ) - 1))
  have hc_pos : 0 < c := mul_pos (zpow_pos hγ_pos _) (zpow_pos hd_pos _)
  have hc_le : ∀ ω ∈ S, c ≤ M t ω := fun ω hω ↦ by
    have hlt : prevVisitCount C Z t ω < j := hω
    have hd_pow := zpow_le_zpow_right₀ hd (neg_le_neg (show (prevVisitCount C Z t ω : ℤ) ≤
      (j : ℤ) - 1 by omega))
    have h1_le_W := one_le_pairPotential hV.one_le (Z t ω)
    have hγ_nn : 0 ≤ driftGamma lam beta d ^ (-(t : ℤ)) := zpow_nonneg hγ_pos.le _
    dsimp only [M]; rw [driftMartingale_apply]
    calc c = driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-((j : ℤ) - 1)) * 1 := by ring
      _ ≤ driftGamma lam beta d ^ (-(t : ℤ)) * d ^ (-(prevVisitCount C Z t ω : ℤ)) *
            pairPotential V (Z t ω) := by gcongr
  have hmarkov : c * P.real S ≤ ∫ ω, M 0 ω ∂P := calc
    c * P.real S = ∫ _ in S, c ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ ω in S, M t ω ∂P := setIntegral_mono_on (integrable_const c).integrableOn
        (hM.integrable t).integrableOn hS_meas hc_le
    _ ≤ ∫ ω, M t ω ∂P := setIntegral_le_integral (hM.integrable t)
        (.of_forall fun ω ↦ driftMartingale_nonneg hV.one_le hγ_pos.le hd_pos.le C Z t ω)
    _ ≤ ∫ ω, M 0 ω ∂P := by
        simpa using hM.setIntegral_le (Nat.zero_le t) (MeasurableSet.univ : MeasurableSet[ℱ 0] _)
  have hM0_eq : ∫ ω, M 0 ω ∂P = driftH V μ μ' := by
    have heq : M 0 = fun ω ↦ pairPotential V (Z 0 ω) := funext fun ω ↦ by
      dsimp only [M]; simp [driftMartingale_apply]
    rw [heq, ← integral_map (hZ.measurable 0).aemeasurable
      (measurable_pairPotential hV.measurable).aestronglyMeasurable, hZ.hasLaw_zero.map_eq]
    exact integral_pairPotential_prod_eq_driftH hμ hμ'
  rw [hM0_eq] at hmarkov
  have hcinv : c⁻¹ = driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) := by
    simp only [c, mul_inv, ← zpow_neg, neg_neg, zpow_natCast]
  calc P.real S = c⁻¹ * (c * P.real S) := by field_simp [hc_pos.ne']
    _ ≤ c⁻¹ * driftH V μ μ' := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hc_pos.le)
    _ = driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' := by rw [hcinv]

/-- **Lemma 2.2**: under geometric drift, for all `t, j : ℕ`,
`P.real {ω | visitCount (driftSmallSet V d) Z t ω < j} ≤ γ ^ t * d ^ ((j : ℤ) - 1) * H(μ, μ')`. -/
theorem prob_visitCount_lt_le {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)} {μ μ' : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta)
    (hhatQ : IsMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ (μ.prod μ'))
    (hμ : Integrable V μ) (hμ' : Integrable V μ') (hd : 1 ≤ d) (t j : ℕ) :
    P.real {ω | visitCount (driftSmallSet V d) Z t ω < j} ≤
      driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) * driftH V μ μ' := by
  have := hZ.isProbabilityMeasure
  refine le_trans (measureReal_mono fun ω hω ↦ ?_)
    (prob_prevVisitCount_lt_le hV hhatQ hZ hμ hμ' hd t j)
  exact lt_of_le_of_lt (prevVisitCount_le_visitCount _ Z t ω) hω

/-- Extended-nonnegative tail bound for `prevVisitCount (driftSmallSet V d) Z t`, valid without
integrability hypotheses on `V` with respect to `μ` and `μ'`. -/
theorem measure_prevVisitCount_lt_le_ennreal {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)} {μ μ' : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta)
    (hhatQ : IsMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ (μ.prod μ'))
    (hd : 1 ≤ d) (t j : ℕ) :
    P {ω | prevVisitCount (driftSmallSet V d) Z t ω < j} ≤
      ENNReal.ofReal (driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1)) * ennrealDriftH V μ μ' := by
  have := hZ.isProbabilityMeasure
  have hcoeff_pos : 0 < driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1) :=
    mul_pos (pow_pos (driftGamma_pos_of_markov hV hhatQ hZ hd) t)
      (zpow_pos (zero_lt_one.trans_le hd) _)
  by_cases hμ : Integrable V μ ∧ Integrable V μ'
  · rw [← ofReal_measureReal,
      ennrealDriftH_eq_ofReal_driftH (fun x ↦ zero_le_one.trans (hV.one_le x)) hμ.1 hμ.2,
      ← ENNReal.ofReal_mul hcoeff_pos.le]
    exact ENNReal.ofReal_le_ofReal (prob_prevVisitCount_lt_le hV hhatQ hZ hμ.1 hμ.2 hd t j)
  · rw [ennrealDriftH_eq_top_of_not_integrable hV.measurable
      (fun x ↦ zero_le_one.trans (hV.one_le x)) (not_and_or.mp hμ),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcoeff_pos).ne']
    exact le_top

/-- Extended-nonnegative **Lemma 2.2**, valid without integrability hypotheses
on `V` with respect to `μ` and `μ'`. -/
theorem measure_visitCount_lt_le_ennreal {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → X × X}
    {Q : Kernel X X} {hatQ : Kernel (X × X) (X × X)} {μ μ' : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {V : X → ℝ} {lam beta d : ℝ} (hV : IsGeometricDrift Q V lam beta)
    (hhatQ : IsMarkovCoupling Q hatQ) (hZ : IsMarkovProcess P ℱ Z hatQ (μ.prod μ'))
    (hd : 1 ≤ d) (t j : ℕ) :
    P {ω | visitCount (driftSmallSet V d) Z t ω < j} ≤
      ENNReal.ofReal (driftGamma lam beta d ^ t * d ^ ((j : ℤ) - 1)) * ennrealDriftH V μ μ' := by
  refine le_trans (measure_mono fun ω hω ↦ ?_)
    (measure_prevVisitCount_lt_le_ennreal hV hhatQ hZ hd t j)
  exact lt_of_le_of_lt (prevVisitCount_le_visitCount _ Z t ω) hω

end SupermartingaleAndLemma22

end Papers.arxiv_2409_19874
