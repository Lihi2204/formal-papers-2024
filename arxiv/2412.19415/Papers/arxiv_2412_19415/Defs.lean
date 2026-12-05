module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinchao Huang, Sibo Wang, "DIPS: Optimal
   Dynamic Index for Poisson $\boldsymbol{\pi}$ps Sampling", arXiv:2412.19415,
   https://arxiv.org/abs/2412.19415. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for DIPS: Poisson πps Sampling, Subset Sampling, and Costed PMFs

This module formalizes the foundational mathematical definitions from Section 2 of
Jinchao Huang and Sibo Wang, *DIPS: Optimal Dynamic Index for Poisson $\pi$ps Sampling*
(`arXiv:2412.19415`):

- **Problem 1** (`main.tex:241-246`): Poisson $\pi$ps Sampling (PPS), `PPSInstance` and `ppsPMF`,
  together with the exact product formula and mutual independence of element inclusions.
- **Problem 2** (`main.tex:254-259`): Subset Sampling (SS), `SSInstance` and `ssPMF`, together
  with the reduction from PPS to SS (Section 2.3), disjoint-union factorization, independent
  thinning (rejection sampling), and expected sample size.
- **Remark** (`main.tex:266`): Unit-cost probabilistic primitives (`CostedPMF`, Bernoulli, uniform
  integer, geometric, and truncated geometric distributions) and the Lebesgue inverse-transform
  proof that $\lfloor \log(1 - q U) / \log(1 - p) \rfloor$ realizes the truncated geometric law.
- **Dynamic interface**: `DynamicPPSIndex` capturing concrete dynamic PPS data structures with
  explicit space counts, exact initialization/update step counts, and cost-instrumented query
  PMFs.

## Main definitions

* `Papers.arxiv_2412_19415.SSInstance`: a subset sampling instance
  $\langle \mathcal{S}, p \rangle$.
* `Papers.arxiv_2412_19415.PPSInstance`: a Poisson $\pi$ps sampling instance
  $\langle \mathcal{S}, w, c \rangle$.
* `Papers.arxiv_2412_19415.ssPMF`: the subset sampling probability mass function on `Finset α`.
* `Papers.arxiv_2412_19415.ppsPMF`: the Poisson $\pi$ps sampling probability mass function.
* `Papers.arxiv_2412_19415.CostedPMF`: joint PMF of output values and algorithmic step counts.
* `Papers.arxiv_2412_19415.geomPMF`, `Papers.arxiv_2412_19415.truncGeomPMF`: geometric and
  truncated geometric distributions.
* `Papers.arxiv_2412_19415.DynamicPPSIndex`: operational interface for dynamic PPS structures.

## Main results

* `Papers.arxiv_2412_19415.ssPMF_apply_of_subset`: exact product formula of Problem 2.
* `Papers.arxiv_2412_19415.ppsPMF_apply_of_subset`: exact product formula of Problem 1.
* `Papers.arxiv_2412_19415.ssPMF_iIndepFun`: mutual independence of element inclusions.
* `Papers.arxiv_2412_19415.ssPMF_union_disjoint`: independent union factorization.
* `Papers.arxiv_2412_19415.ssPMF_thin`: exactness of independent rejection thinning.
* `Papers.arxiv_2412_19415.remark_truncGeom_inverse_transform`: Lebesgue measure verification
  of the inverse-transform formula from Remark (`main.tex:266`).
-/

public section

namespace Papers.arxiv_2412_19415

open scoped ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory

/-! ### Section 1: Subset Sampling (Problem 2) and Poisson πps Sampling (Problem 1) -/

/-- A subset sampling problem instance $\phi = \langle \mathcal{S}, p \rangle$
(Problem 2, `main.tex:254-259`). -/
@[ext]
structure SSInstance (α : Type*) where
  /-- The finite ground set $\mathcal{S}$. -/
  elems : Finset α
  /-- The inclusion probability function $p : \mathcal{S} \to [0, 1]$. -/
  prob : α → ℝ
  /-- Inclusion probabilities are nonnegative on $\mathcal{S}$. -/
  prob_nonneg : ∀ v ∈ elems, 0 ≤ prob v
  /-- Inclusion probabilities are at most $1$ on $\mathcal{S}$. -/
  prob_le_one : ∀ v ∈ elems, prob v ≤ 1

/-- A Poisson $\pi$ps sampling problem instance $\Phi = \langle \mathcal{S}, w, c \rangle$
(Problem 1, `main.tex:241-246`). -/
@[ext]
structure PPSInstance (α : Type*) where
  /-- The finite ground set $\mathcal{S}$. -/
  elems : Finset α
  /-- The nonnegative weight function $w : \mathcal{S} \to \mathbb{R}_{\ge 0}$. -/
  weight : α → ℝ
  /-- The scaling constant $c \in (0, 1]$. -/
  paramC : ℝ
  /-- Positivity of $c$. -/
  paramC_pos : 0 < paramC
  /-- Upper bound $c \le 1$. -/
  paramC_le_one : paramC ≤ 1
  /-- Weights are nonnegative on $\mathcal{S}$. -/
  weight_nonneg : ∀ v ∈ elems, 0 ≤ weight v

namespace PPSInstance

variable {α : Type*}

/-- The total weight $W_{\mathcal{S}} = \sum_{u \in \mathcal{S}} w(u)$. -/
def totalWeight (Φ : PPSInstance α) : ℝ :=
  ∑ u ∈ Φ.elems, Φ.weight u

/-- Evaluation of `PPSInstance.totalWeight` as a finite sum. -/
theorem totalWeight_eq (Φ : PPSInstance α) :
    Φ.totalWeight = ∑ u ∈ Φ.elems, Φ.weight u := by
  unfold totalWeight
  rfl

/-- Total weight is nonnegative. -/
theorem totalWeight_nonneg (Φ : PPSInstance α) : 0 ≤ Φ.totalWeight :=
  Finset.sum_nonneg Φ.weight_nonneg

/-- Every element weight is at most the total weight. -/
theorem weight_le_totalWeight (Φ : PPSInstance α) {v : α} (hv : v ∈ Φ.elems) :
    Φ.weight v ≤ Φ.totalWeight :=
  Finset.single_le_sum Φ.weight_nonneg hv

/-- The inclusion probability $p_w(v) = \frac{c \cdot w(v)}{W_{\mathcal{S}}}$
(totalized to $0$ when $W_{\mathcal{S}} = 0$). -/
noncomputable def inclProb (Φ : PPSInstance α) (v : α) : ℝ :=
  Φ.paramC * Φ.weight v / Φ.totalWeight

/-- Evaluation of `PPSInstance.inclProb` as the normalized weight ratio. -/
theorem inclProb_eq (Φ : PPSInstance α) (v : α) :
    Φ.inclProb v = Φ.paramC * Φ.weight v / Φ.totalWeight := by
  unfold inclProb
  rfl

/-- Inclusion probabilities of a PPS instance are nonnegative on $\mathcal{S}$. -/
theorem inclProb_nonneg (Φ : PPSInstance α) {v : α} (hv : v ∈ Φ.elems) :
    0 ≤ Φ.inclProb v := by
  unfold inclProb
  exact div_nonneg (mul_nonneg Φ.paramC_pos.le (Φ.weight_nonneg v hv)) Φ.totalWeight_nonneg

/-- Inclusion probabilities of a PPS instance are at most $1$ on $\mathcal{S}$. -/
theorem inclProb_le_one (Φ : PPSInstance α) {v : α} (hv : v ∈ Φ.elems) :
    Φ.inclProb v ≤ 1 := by
  unfold inclProb
  by_cases hW : Φ.totalWeight = 0
  · simp [hW]
  · have hWpos : 0 < Φ.totalWeight := lt_of_le_of_ne Φ.totalWeight_nonneg (Ne.symm hW)
    rw [div_le_one hWpos]
    calc Φ.paramC * Φ.weight v ≤ 1 * Φ.weight v :=
          mul_le_mul_of_nonneg_right Φ.paramC_le_one (Φ.weight_nonneg v hv)
      _ = Φ.weight v := one_mul _
      _ ≤ Φ.totalWeight := Φ.weight_le_totalWeight hv

/-- The subset sampling instance $\phi = \langle \mathcal{S}, p_w \rangle$ induced by a PPS
instance $\Phi = \langle \mathcal{S}, w, c \rangle$ (Section 2.3, `main.tex:277-278`). -/
noncomputable def toSSInstance (Φ : PPSInstance α) : SSInstance α where
  elems := Φ.elems
  prob := Φ.inclProb
  prob_nonneg := fun _ hv => Φ.inclProb_nonneg hv
  prob_le_one := fun _ hv => Φ.inclProb_le_one hv

/-- The sum of inclusion probabilities over $\mathcal{S}$ equals $c$ whenever $W_{\mathcal{S}} > 0$.
-/
theorem sum_inclProb_eq (Φ : PPSInstance α) (hW : 0 < Φ.totalWeight) :
    ∑ v ∈ Φ.elems, Φ.inclProb v = Φ.paramC := by
  simp only [inclProb, ← Finset.sum_div, ← Finset.mul_sum]
  change Φ.paramC * Φ.totalWeight / Φ.totalWeight = Φ.paramC
  exact mul_div_cancel_right₀ Φ.paramC hW.ne'

/-- The sum of inclusion probabilities over $\mathcal{S}$ is always at most $c$. -/
theorem sum_inclProb_le (Φ : PPSInstance α) :
    ∑ v ∈ Φ.elems, Φ.inclProb v ≤ Φ.paramC := by
  by_cases hW : Φ.totalWeight = 0
  · simp [inclProb, hW, Φ.paramC_pos.le]
  · exact (Φ.sum_inclProb_eq (lt_of_le_of_ne Φ.totalWeight_nonneg (Ne.symm hW))).le

end PPSInstance

/-! ### Section 2: Subset Sampling and PPS Distributions -/

/-- Convert a Boolean indicator on `S` into the corresponding `Finset α` subset of `S`. -/
def indicatorToFinset {α : Type*} [DecidableEq α] (S : Finset α) (f : S → Bool) : Finset α :=
  (S.attach.filter fun v => f v).image Subtype.val

private theorem mem_indicatorToFinset {α : Type*} [DecidableEq α] {S : Finset α}
    {f : S → Bool} {x : α} :
    x ∈ indicatorToFinset S f ↔ ∃ hx : x ∈ S, f ⟨x, hx⟩ = true := by
  simp [indicatorToFinset]

private theorem indicatorToFinset_subset {α : Type*} [DecidableEq α] (S : Finset α)
    (f : S → Bool) : indicatorToFinset S f ⊆ S := by
  intro x hx
  obtain ⟨hmem, _⟩ := mem_indicatorToFinset.mp hx
  exact hmem

private theorem indicatorToFinset_injective {α : Type*} [DecidableEq α] (S : Finset α) :
    Function.Injective (indicatorToFinset S) := by
  intro f g hfg
  funext ⟨x, hx⟩
  have hiff : f ⟨x, hx⟩ = true ↔ g ⟨x, hx⟩ = true := by
    have h1 := mem_indicatorToFinset (S := S) (f := f) (x := x)
    have h2 := mem_indicatorToFinset (S := S) (f := g) (x := x)
    rw [hfg] at h1
    constructor <;> intro h
    · obtain ⟨_, hg⟩ := h2.mp (h1.mpr ⟨hx, h⟩); exact hg
    · obtain ⟨_, hf⟩ := h1.mp (h2.mpr ⟨hx, h⟩); exact hf
  cases hf : f ⟨x, hx⟩ <;> cases hg : g ⟨x, hx⟩ <;> simp_all

/-- Helper wrapping a real probability $p \in [0, 1]$ into the unit interval `I`. -/
def mkUnitProb (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : I :=
  ⟨p, hp0, hp1⟩

/-- Coercion of `mkUnitProb` back to `ℝ`. -/
@[simp]
theorem mkUnitProb_coe (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((mkUnitProb p hp0 hp1 : I) : ℝ) = p := by
  unfold mkUnitProb
  rfl

/-- The product Bernoulli distribution on indicators `S → Bool` with probabilities `p`,
built from `Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.coin`. -/
noncomputable def ssIndicatorPMF {α : Type*} (S : Finset α) (p : α → ℝ)
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp1 : ∀ v ∈ S, p v ≤ 1) : PMF (S → Bool) :=
  Cslib.Probability.PMF.pi fun v : S =>
    Cslib.Probability.PMF.coin (mkUnitProb (p v.1) (hp0 v.1 v.2) (hp1 v.1 v.2))

/-- The subset sampling distribution on `Finset α` (Problem 2, `main.tex:254-259`), defined by
pushing forward the independent Bernoulli product `Cslib.Probability.PMF.pi`. -/
noncomputable def ssPMF {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ)
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp1 : ∀ v ∈ S, p v ≤ 1) : PMF (Finset α) :=
  (ssIndicatorPMF S p hp0 hp1).map (indicatorToFinset S)

/-- Pointwise evaluation of `ssPMF` on subsets $T \subseteq S$ (Problem 2 formula,
`main.tex:257`). -/
theorem ssPMF_apply_of_subset {α : Type*} [DecidableEq α] {S T : Finset α} {p : α → ℝ}
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp1 : ∀ v ∈ S, p v ≤ 1) (hTS : T ⊆ S) :
    ssPMF S p hp0 hp1 T =
      (∏ v ∈ T, ENNReal.ofReal (p v)) * (∏ v ∈ S \ T, ENNReal.ofReal (1 - p v)) := by
  let fT : S → Bool := fun v => decide (v.1 ∈ T)
  have hfT : indicatorToFinset S fT = T := by
    ext x
    rw [mem_indicatorToFinset]
    constructor
    · rintro ⟨_, hx⟩; exact of_decide_eq_true hx
    · intro hx; exact ⟨hTS hx, decide_eq_true hx⟩
  rw [ssPMF, PMF.map_apply, tsum_eq_single fT]
  · rw [ite_eq_left hfT.symm, ssIndicatorPMF, Cslib.Probability.PMF.pi_apply]
    have hprod :
        ∏ v : S, Cslib.Probability.PMF.coin
            (mkUnitProb (p v.1) (hp0 v.1 v.2) (hp1 v.1 v.2)) (fT v) =
          ∏ v ∈ S, if v ∈ T then ENNReal.ofReal (p v) else ENNReal.ofReal (1 - p v) := by
      rw [← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [Cslib.Probability.PMF.coin_apply]
      by_cases hv : v.1 ∈ T
      · simp [fT, hv, mkUnitProb]
      · simp [fT, hv, mkUnitProb]
    rw [hprod, ← Finset.prod_filter_mul_prod_filter_not S (fun v => v ∈ T)]
    have h1 : S.filter (fun v => v ∈ T) = T := by
      ext x; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hTS h, h⟩⟩
    have h2 : S.filter (fun v => v ∉ T) = S \ T := by
      ext x; simp [Finset.mem_sdiff]
    rw [h1, h2]
    congr 1
    · refine Finset.prod_congr rfl fun v hv => ite_eq_left hv
    · refine Finset.prod_congr rfl fun v hv => ite_eq_right (Finset.mem_sdiff.mp hv).2
  · intro g hg
    rw [ite_eq_right]
    intro heq
    exact hg (indicatorToFinset_injective S (heq.symm.trans hfT.symm))

/-- `ssPMF` assigns mass $0$ to any set not contained in $S$. -/
theorem ssPMF_apply_of_not_subset {α : Type*} [DecidableEq α] {S T : Finset α} {p : α → ℝ}
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp1 : ∀ v ∈ S, p v ≤ 1) (hTS : ¬ T ⊆ S) :
    ssPMF S p hp0 hp1 T = 0 := by
  rw [ssPMF, PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun g => ?_
  rw [ite_eq_right]
  intro heq
  exact hTS (heq ▸ indicatorToFinset_subset S g)

/-- Every set in the support of `ssPMF S p` is a subset of `S`. -/
theorem subset_of_mem_support_ssPMF {α : Type*} [DecidableEq α] {S T : Finset α} {p : α → ℝ}
    {hp0 : ∀ v ∈ S, 0 ≤ p v} {hp1 : ∀ v ∈ S, p v ≤ 1}
    (hT : T ∈ (ssPMF S p hp0 hp1).support) : T ⊆ S := by
  by_contra hnot
  exact (PMF.mem_support_iff _ _).mp hT (ssPMF_apply_of_not_subset hp0 hp1 hnot)

/-- Extensional congruence for `ssPMF`: only values of `p` on `S` matter. -/
theorem ssPMF_congr {α : Type*} [DecidableEq α] {S : Finset α} {p q : α → ℝ}
    {hp0 : ∀ v ∈ S, 0 ≤ p v} {hp1 : ∀ v ∈ S, p v ≤ 1}
    {hq0 : ∀ v ∈ S, 0 ≤ q v} {hq1 : ∀ v ∈ S, q v ≤ 1}
    (hpq : ∀ v ∈ S, p v = q v) :
    ssPMF S p hp0 hp1 = ssPMF S q hq0 hq1 := by
  ext T
  by_cases hTS : T ⊆ S
  · rw [ssPMF_apply_of_subset hp0 hp1 hTS, ssPMF_apply_of_subset hq0 hq1 hTS]
    congr 1
    · exact Finset.prod_congr rfl fun v hv => by rw [hpq v (hTS hv)]
    · exact Finset.prod_congr rfl fun v hv => by rw [hpq v (Finset.mem_sdiff.mp hv).1]
  · rw [ssPMF_apply_of_not_subset hp0 hp1 hTS, ssPMF_apply_of_not_subset hq0 hq1 hTS]

/-- Subset sampling on the empty set is the point mass at `∅`. -/
theorem ssPMF_empty {α : Type*} [DecidableEq α] (p : α → ℝ)
    (hp0 : ∀ v ∈ (∅ : Finset α), 0 ≤ p v) (hp1 : ∀ v ∈ (∅ : Finset α), p v ≤ 1) :
    ssPMF ∅ p hp0 hp1 = PMF.pure ∅ := by
  ext T
  by_cases hT : T = ∅
  · subst hT
    rw [ssPMF_apply_of_subset hp0 hp1 (Finset.empty_subset _)]
    simp
  · have hnot : ¬ T ⊆ ∅ := fun h => hT (Finset.subset_empty.mp h)
    rw [ssPMF_apply_of_not_subset hp0 hp1 hnot, PMF.pure_apply, ite_eq_right hT]

/-- Mutual independence of element inclusion indicators under `ssPMF`, inherited from
`Cslib.Probability.PMF.iIndepFun_pi`. -/
theorem ssPMF_iIndepFun {α : Type*} [DecidableEq α] [MeasurableSpace (Finset α)]
    [DiscreteMeasurableSpace (Finset α)] (S : Finset α) (p : α → ℝ)
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp1 : ∀ v ∈ S, p v ≤ 1) :
    iIndepFun (fun (v : S) (T : Finset α) => decide (v.1 ∈ T))
      (ssPMF S p hp0 hp1).toMeasure := by
  have hpi := Cslib.Probability.PMF.iIndepFun_pi
    (fun v : S => Cslib.Probability.PMF.coin (mkUnitProb (p v.1) (hp0 v.1 v.2) (hp1 v.1 v.2)))
  have hmeas_ind : Measurable (indicatorToFinset S) := Measurable.of_discrete
  have hmap : (ssPMF S p hp0 hp1).toMeasure =
      Measure.map (indicatorToFinset S) (ssIndicatorPMF S p hp0 hp1).toMeasure := by
    rw [ssPMF, PMF.toMeasure_map _ _ hmeas_ind]
  rw [hmap]
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
  intro t sets hsets
  have heq : ∀ i ∈ t,
      indicatorToFinset S ⁻¹' ((fun T : Finset α => decide (i.1 ∈ T)) ⁻¹' sets i) =
        (fun f : S → Bool => f i) ⁻¹' sets i := by
    intro i _
    ext f
    simp only [Set.mem_preimage]
    have hdec : decide (i.1 ∈ indicatorToFinset S f) = f i := by
      cases hfi : f i
      · rw [decide_eq_false_iff_not, mem_indicatorToFinset]
        rintro ⟨_, h⟩
        simp [hfi] at h
      · rw [decide_eq_true_iff, mem_indicatorToFinset]
        exact ⟨i.2, hfi⟩
    rw [hdec]
  have hmeas_set : ∀ i ∈ t,
      MeasurableSet ((fun T : Finset α => decide (i.1 ∈ T)) ⁻¹' sets i) :=
    fun _ _ => MeasurableSet.of_discrete
  rw [Measure.map_apply hmeas_ind (Finset.measurableSet_biInter t hmeas_set)]
  rw [Set.preimage_iInter₂]
  have hpre : (⋂ i ∈ t, indicatorToFinset S ⁻¹'
      ((fun T : Finset α => decide (i.1 ∈ T)) ⁻¹' sets i)) =
      ⋂ i ∈ t, (fun f : S → Bool => f i) ⁻¹' sets i := by
    ext f
    simp only [Set.mem_iInter]
    constructor <;> intro h i hi
    · exact (heq i hi) ▸ h i hi
    · exact (heq i hi).symm ▸ h i hi
  rw [hpre]
  change (Cslib.Probability.PMF.pi fun v : S =>
      Cslib.Probability.PMF.coin (mkUnitProb (p v.1) (hp0 v.1 v.2) (hp1 v.1 v.2))).toMeasure
      (⋂ i ∈ t, (fun f : S → Bool => f i) ⁻¹' sets i) = _
  rw [hpi t hsets]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Measure.map_apply hmeas_ind (hmeas_set i hi), heq i hi]
  rfl

/-- Marginal inclusion probability of an element $v \in S$ under `ssPMF`. -/
theorem ssPMF_mem_prob {α : Type*} [DecidableEq α] {S : Finset α} {p : α → ℝ}
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp1 : ∀ v ∈ S, p v ≤ 1) {v : α} (hv : v ∈ S) :
    (ssPMF S p hp0 hp1).map (fun T => decide (v ∈ T)) true = ENNReal.ofReal (p v) := by
  rw [ssPMF, PMF.map_comp]
  have hcomp : ((fun T => decide (v ∈ T)) ∘ indicatorToFinset S) = fun f => f ⟨v, hv⟩ := by
    funext f
    simp only [Function.comp_apply]
    cases hf : f ⟨v, hv⟩
    · rw [decide_eq_false_iff_not, mem_indicatorToFinset]
      rintro ⟨_, h⟩; simp [hf] at h
    · rw [decide_eq_true_iff, mem_indicatorToFinset]; exact ⟨hv, hf⟩
  rw [hcomp, ssIndicatorPMF, Cslib.Probability.PMF.pi_map_eval, Cslib.Probability.PMF.coin_apply]
  simp [mkUnitProb]

/-- Disjoint-union factorization: independently sampling subsets from disjoint sets $S_1, S_2$ and
taking their union yields `ssPMF (S₁ ∪ S₂) p`. -/
theorem ssPMF_union_disjoint {α : Type*} [DecidableEq α] {S₁ S₂ : Finset α} (hdisj : Disjoint S₁ S₂)
    {p : α → ℝ} (hp0 : ∀ v ∈ S₁ ∪ S₂, 0 ≤ p v) (hp1 : ∀ v ∈ S₁ ∪ S₂, p v ≤ 1) :
    ((ssPMF S₁ p (fun v hv => hp0 v (Finset.mem_union_left S₂ hv))
        (fun v hv => hp1 v (Finset.mem_union_left S₂ hv))).bind fun X₁ =>
      (ssPMF S₂ p (fun v hv => hp0 v (Finset.mem_union_right S₁ hv))
        (fun v hv => hp1 v (Finset.mem_union_right S₁ hv))).map fun X₂ => X₁ ∪ X₂) =
      ssPMF (S₁ ∪ S₂) p hp0 hp1 := by
  ext T
  rw [PMF.bind_apply]
  by_cases hT : T ⊆ S₁ ∪ S₂
  · have hT1 : T ∩ S₁ ⊆ S₁ := Finset.inter_subset_right
    have hT2 : T ∩ S₂ ⊆ S₂ := Finset.inter_subset_right
    rw [tsum_eq_single (T ∩ S₁)]
    · rw [PMF.map_apply, tsum_eq_single (T ∩ S₂)]
      · have hunion : T ∩ S₁ ∪ T ∩ S₂ = T := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hT]
        rw [ite_eq_left hunion.symm]
        rw [ssPMF_apply_of_subset _ _ hT1, ssPMF_apply_of_subset _ _ hT2,
          ssPMF_apply_of_subset hp0 hp1 hT]
        have hdisjT : Disjoint (T ∩ S₁) (T ∩ S₂) :=
          hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hdisjS : Disjoint (S₁ \ (T ∩ S₁)) (S₂ \ (T ∩ S₂)) :=
          hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
        have hsdiff : (S₁ \ (T ∩ S₁)) ∪ (S₂ \ (T ∩ S₂)) = (S₁ ∪ S₂) \ T := by
          ext x
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
          tauto
        calc (∏ v ∈ T ∩ S₁, ENNReal.ofReal (p v)) *
              (∏ v ∈ S₁ \ (T ∩ S₁), ENNReal.ofReal (1 - p v)) *
              ((∏ v ∈ T ∩ S₂, ENNReal.ofReal (p v)) *
                (∏ v ∈ S₂ \ (T ∩ S₂), ENNReal.ofReal (1 - p v)))
            = ((∏ v ∈ T ∩ S₁, ENNReal.ofReal (p v)) *
                (∏ v ∈ T ∩ S₂, ENNReal.ofReal (p v))) *
              ((∏ v ∈ S₁ \ (T ∩ S₁), ENNReal.ofReal (1 - p v)) *
                (∏ v ∈ S₂ \ (T ∩ S₂), ENNReal.ofReal (1 - p v))) := by ring
          _ = (∏ v ∈ (T ∩ S₁) ∪ (T ∩ S₂), ENNReal.ofReal (p v)) *
              (∏ v ∈ (S₁ \ (T ∩ S₁)) ∪ (S₂ \ (T ∩ S₂)), ENNReal.ofReal (1 - p v)) := by
              rw [Finset.prod_union hdisjT, Finset.prod_union hdisjS]
          _ = (∏ v ∈ T, ENNReal.ofReal (p v)) *
              (∏ v ∈ (S₁ ∪ S₂) \ T, ENNReal.ofReal (1 - p v)) := by rw [hunion, hsdiff]
      · intro X₂ hX₂
        by_cases hX2sub : X₂ ⊆ S₂
        · rw [ite_eq_right]
          intro heq
          apply hX₂
          ext x
          simp only [Finset.mem_inter]
          constructor
          · intro hx
            have hxT : x ∈ T := by rw [heq]; exact Finset.mem_union_right _ hx
            exact ⟨hxT, hX2sub hx⟩
          · rintro ⟨hxT, hx2⟩
            rw [heq] at hxT
            rcases Finset.mem_union.mp hxT with hx1 | hx2'
            · exact absurd hx2 (Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx1).2)
            · exact hx2'
        · simp [ssPMF_apply_of_not_subset _ _ hX2sub]
    · intro X₁ hX₁
      by_cases hX1sub : X₁ ⊆ S₁
      · suffices h0 : ((ssPMF S₂ p (fun v hv => hp0 v (Finset.mem_union_right S₁ hv))
            (fun v hv => hp1 v (Finset.mem_union_right S₁ hv))).map fun X₂ => X₁ ∪ X₂) T = 0 by
          simp [h0]
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun X₂ => ?_
        by_cases hX2sub : X₂ ⊆ S₂
        · rw [ite_eq_right]
          intro heq
          apply hX₁
          ext x
          simp only [Finset.mem_inter]
          constructor
          · intro hx
            have hxT : x ∈ T := by rw [heq]; exact Finset.mem_union_left _ hx
            exact ⟨hxT, hX1sub hx⟩
          · rintro ⟨hxT, hx1⟩
            rw [heq] at hxT
            rcases Finset.mem_union.mp hxT with hx1' | hx2
            · exact hx1'
            · exact absurd hx1 (Finset.disjoint_right.mp hdisj (hX2sub hx2))
        · simp [ssPMF_apply_of_not_subset _ _ hX2sub]
      · simp [ssPMF_apply_of_not_subset _ _ hX1sub]
  · rw [ssPMF_apply_of_not_subset hp0 hp1 hT]
    refine tsum_eq_zero_iff.mpr fun X₁ => ?_
    by_cases hX1sub : X₁ ⊆ S₁
    · suffices h0 : ((ssPMF S₂ p (fun v hv => hp0 v (Finset.mem_union_right S₁ hv))
          (fun v hv => hp1 v (Finset.mem_union_right S₁ hv))).map fun X₂ => X₁ ∪ X₂) T = 0 by
        simp [h0]
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun X₂ => ?_
      by_cases hX2sub : X₂ ⊆ S₂
      · rw [ite_eq_right]
        intro heq
        exact hT (heq ▸ Finset.union_subset_union hX1sub hX2sub)
      · simp [ssPMF_apply_of_not_subset _ _ hX2sub]
    · simp [ssPMF_apply_of_not_subset _ _ hX1sub]

/-- Inserting one fresh element into `ssPMF` corresponds to an independent Bernoulli flip. -/
theorem ssPMF_insert {α : Type*} [DecidableEq α] {v : α} {S : Finset α} (hv : v ∉ S)
    {p : α → ℝ} (hp0 : ∀ u ∈ insert v S, 0 ≤ p u) (hp1 : ∀ u ∈ insert v S, p u ≤ 1) :
    ssPMF (insert v S) p hp0 hp1 =
      (Cslib.Probability.PMF.coin
          (mkUnitProb (p v) (hp0 v (Finset.mem_insert_self v S))
            (hp1 v (Finset.mem_insert_self v S)))).bind fun b =>
        (ssPMF S p (fun u hu => hp0 u (Finset.mem_insert_of_mem hu))
          (fun u hu => hp1 u (Finset.mem_insert_of_mem hu))).map fun X =>
            if b then insert v X else X := by
  have hdisj : Disjoint ({v} : Finset α) S := Finset.disjoint_singleton_left.mpr hv
  have hunion : ({v} : Finset α) ∪ S = insert v S := Finset.singleton_union v S
  have hsing :
      ssPMF ({v} : Finset α) p
        (fun u hu => hp0 u (by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_insert_self v S))
        (fun u hu => hp1 u (by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_insert_self v S)) =
      (Cslib.Probability.PMF.coin
          (mkUnitProb (p v) (hp0 v (Finset.mem_insert_self v S))
            (hp1 v (Finset.mem_insert_self v S)))).map
        fun b => if b then {v} else ∅ := by
    ext T
    rw [PMF.map_apply, tsum_bool]
    by_cases hT : T = {v}
    · subst hT
      rw [ssPMF_apply_of_subset _ _ (Finset.Subset.refl _)]
      simp [Cslib.Probability.PMF.coin_apply, mkUnitProb]
    · by_cases hTe : T = ∅
      · subst hTe
        rw [ssPMF_apply_of_subset _ _ (Finset.empty_subset _)]
        have hne : (∅ : Finset α) ≠ {v} := (Finset.singleton_ne_empty v).symm
        simp [Cslib.Probability.PMF.coin_apply, mkUnitProb, hne]
      · have hnot : ¬ T ⊆ {v} := by
          intro hsub
          rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
          · exact hTe rfl
          · exact hT rfl
        rw [ssPMF_apply_of_not_subset _ _ hnot]
        simp [hT, hTe]
  have hmain := ssPMF_union_disjoint hdisj
    (fun u hu => hp0 u (hunion ▸ hu)) (fun u hu => hp1 u (hunion ▸ hu))
  have hmain' : ssPMF (insert v S) p hp0 hp1 =
      (ssPMF ({v} : Finset α) p
        (fun u hu =>
          hp0 u (by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_insert_self v S))
        (fun u hu =>
          hp1 u (by rw [Finset.mem_singleton.mp hu]; exact Finset.mem_insert_self v S))).bind
      fun X₁ =>
        (ssPMF S p (fun u hu => hp0 u (Finset.mem_insert_of_mem hu))
          (fun u hu => hp1 u (Finset.mem_insert_of_mem hu))).map fun X₂ => X₁ ∪ X₂ := by
    rw [hmain]
    ext T
    by_cases hT : T ⊆ insert v S
    · have hT' : T ⊆ ({v} : Finset α) ∪ S := hunion.symm ▸ hT
      rw [ssPMF_apply_of_subset hp0 hp1 hT, ssPMF_apply_of_subset _ _ hT', hunion]
    · have hT' : ¬ T ⊆ ({v} : Finset α) ∪ S := hunion.symm ▸ hT
      rw [ssPMF_apply_of_not_subset hp0 hp1 hT, ssPMF_apply_of_not_subset _ _ hT']
  rw [hmain', hsing, PMF.bind_map]
  congr 1 with b
  cases b <;> simp

/-- Elements with inclusion probability $0$ can be removed from `S` without changing `ssPMF`. -/
theorem ssPMF_filter_pos {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ)
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp1 : ∀ v ∈ S, p v ≤ 1) (P : α → Prop) [DecidablePred P]
    (hzero : ∀ v ∈ S, ¬ P v → p v = 0) :
    ssPMF S p hp0 hp1 =
      ssPMF (S.filter P) p (fun v hv => hp0 v (Finset.mem_of_mem_filter v hv))
        (fun v hv => hp1 v (Finset.mem_of_mem_filter v hv)) := by
  ext T
  by_cases hTf : T ⊆ S.filter P
  · have hTS : T ⊆ S := hTf.trans (Finset.filter_subset P S)
    rw [ssPMF_apply_of_subset hp0 hp1 hTS, ssPMF_apply_of_subset _ _ hTf]
    congr 1
    have hsplit : S \ T = (S.filter P \ T) ∪ (S.filter fun v => ¬ P v) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hxS, hxT⟩
        by_cases hPx : P x
        · exact Or.inl ⟨⟨hxS, hPx⟩, hxT⟩
        · exact Or.inr ⟨hxS, hPx⟩
      · rintro (⟨⟨hxS, _⟩, hxT⟩ | ⟨hxS, hPx⟩)
        · exact ⟨hxS, hxT⟩
        · refine ⟨hxS, fun hxT => hPx (Finset.mem_filter.mp (hTf hxT)).2⟩
    have hdisj : Disjoint (S.filter P \ T) (S.filter fun v => ¬ P v) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx1).1).2
    rw [hsplit, Finset.prod_union hdisj]
    have hones : ∏ v ∈ S.filter (fun v => ¬ P v), ENNReal.ofReal (1 - p v) = 1 := by
      refine Finset.prod_eq_one fun v hv => ?_
      have hmem := Finset.mem_filter.mp hv
      rw [hzero v hmem.1 hmem.2, sub_zero, ENNReal.ofReal_one]
    rw [hones, mul_one]
  · rw [ssPMF_apply_of_not_subset _ _ hTf]
    by_cases hTS : T ⊆ S
    · rw [ssPMF_apply_of_subset hp0 hp1 hTS]
      obtain ⟨v, hvT, hvnot⟩ := Finset.not_subset.mp hTf
      have hvS : v ∈ S := hTS hvT
      have hnv : ¬ P v := fun hP => hvnot (Finset.mem_filter.mpr ⟨hvS, hP⟩)
      have hprod0 : ∏ u ∈ T, ENNReal.ofReal (p u) = 0 :=
        Finset.prod_eq_zero hvT (by rw [hzero v hvS hnv, ENNReal.ofReal_zero])
      rw [hprod0, zero_mul]
    · exact ssPMF_apply_of_not_subset hp0 hp1 hTS

/-- Product of two numbers in $[0, 1]$ lies in $[0, 1]$. -/
theorem mul_le_one_of_unit {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by
  calc a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha1 hb0
    _ = b := one_mul b
    _ ≤ 1 := hb1

/-- **Independent thinning (rejection sampling) lemma**: drawing a candidate subset
$C \sim \mathrm{SS}(S, \bar{p})$ and independently retaining each $v \in C$ with probability
$r(v) \in [0, 1]$ produces $\mathrm{SS}(S, v \mapsto \bar{p}(v) r(v))$. -/
theorem ssPMF_thin {α : Type*} [DecidableEq α] (S : Finset α) (pBar r : α → ℝ)
    (hp0 : ∀ v ∈ S, 0 ≤ pBar v) (hp1 : ∀ v ∈ S, pBar v ≤ 1)
    (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) :
    ((ssPMF S pBar hp0 hp1).bind fun C =>
      ssPMF C r (fun v _ => hr0 v) (fun v _ => hr1 v)) =
      ssPMF S (fun v => pBar v * r v)
        (fun v hv => mul_nonneg (hp0 v hv) (hr0 v))
        (fun v hv => mul_le_one_of_unit (hp1 v hv) (hr0 v) (hr1 v)) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [ssPMF_empty, ssPMF_empty, PMF.pure_bind, ssPMF_empty]
  | @insert v S hv ih =>
    have hp0' : ∀ u ∈ S, 0 ≤ pBar u := fun u hu => hp0 u (Finset.mem_insert_of_mem hu)
    have hp1' : ∀ u ∈ S, pBar u ≤ 1 := fun u hu => hp1 u (Finset.mem_insert_of_mem hu)
    rw [ssPMF_insert hv hp0 hp1, ssPMF_insert hv, PMF.bind_bind]
    have hstep : ∀ b : Bool,
        ((ssPMF S pBar hp0' hp1').map fun X => if b then insert v X else X).bind
          (fun C => ssPMF C r (fun u _ => hr0 u) (fun u _ => hr1 u)) =
        (if b then Cslib.Probability.PMF.coin (mkUnitProb (r v) (hr0 v) (hr1 v))
          else PMF.pure false).bind
          fun keep => (ssPMF S (fun u => pBar u * r u)
            (fun u hu => mul_nonneg (hp0' u hu) (hr0 u))
            (fun u hu => mul_le_one_of_unit (hp1' u hu) (hr0 u) (hr1 u))).map
            fun Y => if keep then insert v Y else Y := by
      intro b
      rw [PMF.bind_map]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
        have hmapid : (ssPMF S (fun u => pBar u * r u)
            (fun u hu => mul_nonneg (hp0' u hu) (hr0 u))
            (fun u hu => mul_le_one_of_unit (hp1' u hu) (hr0 u) (hr1 u))).map (fun Y => Y) =
            ssPMF S (fun u => pBar u * r u)
              (fun u hu => mul_nonneg (hp0' u hu) (hr0 u))
              (fun u hu => mul_le_one_of_unit (hp1' u hu) (hr0 u) (hr1 u)) :=
          PMF.map_id _
        rw [hmapid]
        exact ih hp0' hp1'
      · simp only [↓reduceIte]
        have hcongr : ∀ C ∈ (ssPMF S pBar hp0' hp1').support,
            ssPMF (insert v C) r (fun u _ => hr0 u) (fun u _ => hr1 u) =
            (Cslib.Probability.PMF.coin (mkUnitProb (r v) (hr0 v) (hr1 v))).bind fun keep =>
              (ssPMF C r (fun u _ => hr0 u) (fun u _ => hr1 u)).map
                fun Y => if keep then insert v Y else Y := by
          intro C hC
          have hvC : v ∉ C := fun hvmem => hv (subset_of_mem_support_ssPMF hC hvmem)
          exact ssPMF_insert hvC (fun u _ => hr0 u) (fun u _ => hr1 u)
        change ((ssPMF S pBar hp0' hp1').bind fun C =>
          ssPMF (insert v C) r (fun u _ => hr0 u) (fun u _ => hr1 u)) = _
        rw [Cslib.Probability.PMF.bind_congr_on_support _ _ _ hcongr]
        rw [PMF.bind_comm]
        congr 1 with keep
        rw [← PMF.map_bind, ih hp0' hp1']
    simp_rw [hstep, ← PMF.bind_bind]
    congr 1
    apply Cslib.Probability.PMF.ext_bool
    rw [PMF.bind_apply, tsum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, Bool.true_eq_false, mul_zero,
      zero_add, Cslib.Probability.PMF.coin_apply, mkUnitProb]
    rw [← ENNReal.ofReal_mul (hp0 v (Finset.mem_insert_self v S))]

/-- Expected cardinality of a subset drawn from `ssPMF` equals $\sum_{v \in S} p(v)$. -/
theorem ssPMF_expected_card {α : Type*} [DecidableEq α] (S : Finset α) (p : α → ℝ)
    (hp0 : ∀ v ∈ S, 0 ≤ p v) (hp1 : ∀ v ∈ S, p v ≤ 1) :
    (∑' T : Finset α, ssPMF S p hp0 hp1 T * (T.card : ℝ≥0∞)) =
      ∑ v ∈ S, ENNReal.ofReal (p v) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [ssPMF_empty, Finset.sum_empty, tsum_eq_single ∅]
    · simp
    · intro T hT; simp [PMF.pure_apply, hT]
  | @insert v S hv ih =>
    have hp0' : ∀ u ∈ S, 0 ≤ p u := fun u hu => hp0 u (Finset.mem_insert_of_mem hu)
    have hp1' : ∀ u ∈ S, p u ≤ 1 := fun u hu => hp1 u (Finset.mem_insert_of_mem hu)
    rw [ssPMF_insert hv hp0 hp1, Finset.sum_insert hv, Cslib.Probability.PMF.tsum_bind_mul]
    rw [tsum_bool]
    have hfalse : (∑' T, ((ssPMF S p hp0' hp1').map fun X => X) T * (T.card : ℝ≥0∞)) =
        ∑ u ∈ S, ENNReal.ofReal (p u) := by
      have hid : (ssPMF S p hp0' hp1').map (fun X => X) = ssPMF S p hp0' hp1' := PMF.map_id _
      rw [hid]
      exact ih hp0' hp1'
    have htrue : (∑' T, ((ssPMF S p hp0' hp1').map fun X => insert v X) T * (T.card : ℝ≥0∞)) =
        1 + ∑ u ∈ S, ENNReal.ofReal (p u) := by
      rw [Cslib.Probability.PMF.tsum_map_mul]
      have hterm : ∀ X, ssPMF S p hp0' hp1' X * ((insert v X).card : ℝ≥0∞) =
          ssPMF S p hp0' hp1' X * 1 + ssPMF S p hp0' hp1' X * (X.card : ℝ≥0∞) := by
        intro X
        by_cases hX : X ∈ (ssPMF S p hp0' hp1').support
        · have hvX : v ∉ X := fun h => hv (subset_of_mem_support_ssPMF hX h)
          rw [Finset.card_insert_of_notMem hvX, Nat.cast_add, Nat.cast_one, add_comm, mul_add]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hX]; simp
      simp_rw [hterm]
      rw [tsum_add, ih hp0' hp1']
      simp [PMF.tsum_coe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hfalse, htrue]
    let cCoin := Cslib.Probability.PMF.coin
      (mkUnitProb (p v) (hp0 v (Finset.mem_insert_self v S))
        (hp1 v (Finset.mem_insert_self v S)))
    have hbern : cCoin true + cCoin false = 1 :=
      Cslib.Probability.PMF.apply_true_add_apply_false cCoin
    have hpt : cCoin true = ENNReal.ofReal (p v) := by
      simp [cCoin, Cslib.Probability.PMF.coin_apply, mkUnitProb]
    calc cCoin false * ∑ u ∈ S, ENNReal.ofReal (p u) +
            cCoin true * (1 + ∑ u ∈ S, ENNReal.ofReal (p u))
        = cCoin true * 1 + (cCoin true + cCoin false) * ∑ u ∈ S, ENNReal.ofReal (p u) := by ring
      _ = ENNReal.ofReal (p v) + ∑ u ∈ S, ENNReal.ofReal (p u) := by
          rw [hbern, hpt, mul_one, one_mul]

/-- The Poisson $\pi$ps sampling distribution on `Finset α` for a PPS instance $\Phi$
(Problem 1, `main.tex:241-246`). -/
noncomputable def ppsPMF {α : Type*} [DecidableEq α] (Φ : PPSInstance α) : PMF (Finset α) :=
  ssPMF Φ.elems Φ.inclProb (fun _ hv => Φ.inclProb_nonneg hv) (fun _ hv => Φ.inclProb_le_one hv)

/-- Characterization of `ppsPMF` as `ssPMF` with probabilities `Φ.inclProb`. -/
theorem ppsPMF_eq_ssPMF {α : Type*} [DecidableEq α] (Φ : PPSInstance α) :
    ppsPMF Φ = ssPMF Φ.elems Φ.inclProb
      (fun _ hv => Φ.inclProb_nonneg hv) (fun _ hv => Φ.inclProb_le_one hv) := by
  unfold ppsPMF
  rfl

/-- Exact product probability formula for Poisson $\pi$ps sampling (Problem 1, `main.tex:244`). -/
theorem ppsPMF_apply_of_subset {α : Type*} [DecidableEq α] (Φ : PPSInstance α) {T : Finset α}
    (hT : T ⊆ Φ.elems) :
    ppsPMF Φ T =
      (∏ v ∈ T, ENNReal.ofReal (Φ.paramC * Φ.weight v / Φ.totalWeight)) *
      (∏ v ∈ Φ.elems \ T, ENNReal.ofReal (1 - Φ.paramC * Φ.weight v / Φ.totalWeight)) :=
  ssPMF_apply_of_subset _ _ hT

/-- `ppsPMF` assigns probability $0$ to any set not contained in $\mathcal{S}$. -/
theorem ppsPMF_apply_of_not_subset {α : Type*} [DecidableEq α] (Φ : PPSInstance α) {T : Finset α}
    (hT : ¬ T ⊆ Φ.elems) : ppsPMF Φ T = 0 :=
  ssPMF_apply_of_not_subset _ _ hT

/-- Equivalence between a PPS instance and its induced SS instance (Section 2.3,
`main.tex:277-278`). -/
theorem ppsPMF_eq_ssPMF_toSSInstance {α : Type*} [DecidableEq α] (Φ : PPSInstance α) :
    ppsPMF Φ = ssPMF Φ.toSSInstance.elems Φ.toSSInstance.prob
      Φ.toSSInstance.prob_nonneg Φ.toSSInstance.prob_le_one := by
  rw [ppsPMF, PPSInstance.toSSInstance]

/-- Zero-weight elements do not affect `ppsPMF`. -/
theorem ppsPMF_filter_pos_weight {α : Type*} [DecidableEq α] (Φ : PPSInstance α)
    [DecidablePred fun v => 0 < Φ.weight v] :
    ppsPMF Φ =
      ssPMF (Φ.elems.filter fun v => 0 < Φ.weight v) Φ.inclProb
        (fun _ hv => Φ.inclProb_nonneg (Finset.mem_of_mem_filter _ hv))
        (fun _ hv => Φ.inclProb_le_one (Finset.mem_of_mem_filter _ hv)) := by
  refine ssPMF_filter_pos Φ.elems Φ.inclProb _ _ (fun v => 0 < Φ.weight v) ?_
  intro v hv hnot
  have h0 : Φ.weight v = 0 := le_antisymm (not_lt.mp hnot) (Φ.weight_nonneg v hv)
  simp [PPSInstance.inclProb, h0]

/-- Expected sample size of `ppsPMF` is at most $c \le 1$. -/
theorem ppsPMF_expected_card_le {α : Type*} [DecidableEq α] (Φ : PPSInstance α) :
    (∑' T : Finset α, ppsPMF Φ T * (T.card : ℝ≥0∞)) ≤ ENNReal.ofReal Φ.paramC := by
  rw [ppsPMF, ssPMF_expected_card]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v hv => Φ.inclProb_nonneg hv)]
  exact ENNReal.ofReal_le_ofReal Φ.sum_inclProb_le

/-- Multiple consecutive queries drawn independently from `ppsPMF` are mutually independent
(`main.tex:239`). -/
theorem ppsPMF_repeated_iIndepFun {α : Type*} [DecidableEq α] [MeasurableSpace (Finset α)]
    (Φ : PPSInstance α) (k : ℕ) :
    iIndepFun (fun (i : Fin k) (samples : Fin k → Finset α) => samples i)
      (Measure.pi (fun _ : Fin k => (ppsPMF Φ).toMeasure)) :=
  ProbabilityTheory.iIndepFun_pi (fun _ => measurable_id.aemeasurable)

/-! ### Section 3: Cost-Instrumented Probabilistic Computations -/

/-- A probabilistic computation returning a value in `α` together with its exact algorithmic
step count in `ℕ`. -/
abbrev CostedPMF (α : Type*) := PMF (α × ℕ)

namespace CostedPMF

variable {α β : Type*}

/-- Marginal distribution of the output value of a costed computation. -/
noncomputable def output (m : CostedPMF α) : PMF α :=
  m.map Prod.fst

/-- Expected step count (in `ℝ≥0∞`) of a costed computation. -/
noncomputable def expectedTime (m : CostedPMF α) : ℝ≥0∞ :=
  ∑' x : α × ℕ, m x * (x.2 : ℝ≥0∞)

/-- Deterministic computation returning `a` in `k` steps. -/
noncomputable def pureCost (a : α) (k : ℕ) : CostedPMF α :=
  PMF.pure (a, k)

/-- Sequencing two costed computations, adding their step counts. -/
noncomputable def seq (m : CostedPMF α) (f : α → CostedPMF β) : CostedPMF β :=
  m.bind fun x => (f x.1).map fun y => (y.1, x.2 + y.2)

/-- Post-processing the output of a costed computation without adding extra steps. -/
noncomputable def mapOut (g : α → β) (m : CostedPMF α) : CostedPMF β :=
  m.map fun x => (g x.1, x.2)

/-- Adding deterministic overhead `k` to a costed computation. -/
noncomputable def addCost (k : ℕ) (m : CostedPMF α) : CostedPMF α :=
  m.map fun x => (x.1, k + x.2)

@[simp]
theorem output_pureCost (a : α) (k : ℕ) : (pureCost a k).output = PMF.pure a := by
  simp [output, pureCost]

@[simp]
theorem expectedTime_pureCost (a : α) (k : ℕ) : (pureCost a k).expectedTime = k := by
  rw [expectedTime, pureCost, tsum_eq_single (a, k)]
  · simp
  · intro x hx; simp [PMF.pure_apply, hx]

@[simp]
theorem output_mapOut (g : α → β) (m : CostedPMF α) :
    (m.mapOut g).output = m.output.map g := by
  rw [output, mapOut, output, PMF.map_comp, PMF.map_comp]
  rfl

@[simp]
theorem expectedTime_mapOut (g : α → β) (m : CostedPMF α) :
    (m.mapOut g).expectedTime = m.expectedTime := by
  rw [expectedTime, mapOut, Cslib.Probability.PMF.tsum_map_mul]
  rfl

@[simp]
theorem output_addCost (k : ℕ) (m : CostedPMF α) :
    (m.addCost k).output = m.output := by
  rw [output, addCost, PMF.map_comp]
  rfl

@[simp]
theorem expectedTime_addCost (k : ℕ) (m : CostedPMF α) :
    (m.addCost k).expectedTime = (k : ℝ≥0∞) + m.expectedTime := by
  rw [expectedTime, addCost, Cslib.Probability.PMF.tsum_map_mul]
  simp only [Nat.cast_add, mul_add]
  rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rfl

/-- Output distribution of sequenced costed computations is monadic `PMF.bind`. -/
theorem output_seq (m : CostedPMF α) (f : α → CostedPMF β) :
    (m.seq f).output = m.output.bind fun a => (f a).output := by
  rw [output, seq, PMF.map_bind, output, PMF.bind_map]
  congr 1 with x
  rw [PMF.map_comp]
  rfl

/-- Linearity of expected time under sequencing (`CostedPMF.seq`). -/
theorem expectedTime_seq (m : CostedPMF α) (f : α → CostedPMF β) :
    (m.seq f).expectedTime =
      m.expectedTime + ∑' a : α, m.output a * (f a).expectedTime := by
  rw [expectedTime, seq, Cslib.Probability.PMF.tsum_bind_mul]
  have hinner : ∀ x : α × ℕ,
      (∑' y : β × ℕ, ((f x.1).map fun z => (z.1, x.2 + z.2)) y * (y.2 : ℝ≥0∞)) =
        (x.2 : ℝ≥0∞) + (f x.1).expectedTime := by
    intro x
    rw [Cslib.Probability.PMF.tsum_map_mul]
    simp only [Nat.cast_add, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rfl
  simp_rw [hinner, mul_add]
  rw [tsum_add]
  congr 1
  rw [output, Cslib.Probability.PMF.tsum_map_mul]

/-- Uniform upper bound on the expected time of sequenced costed computations. -/
theorem expectedTime_seq_le (m : CostedPMF α) (f : α → CostedPMF β) {B : ℝ≥0∞}
    (hf : ∀ a ∈ m.output.support, (f a).expectedTime ≤ B) :
    (m.seq f).expectedTime ≤ m.expectedTime + B := by
  rw [expectedTime_seq]
  refine add_le_add le_rfl ?_
  calc ∑' a, m.output a * (f a).expectedTime
      ≤ ∑' a, m.output a * B := by
        refine tsum_le_tsum fun a => ?_
        by_cases ha : a ∈ m.output.support
        · exact mul_le_mul_of_nonneg_left (hf a ha) zero_le
        · rw [(PMF.apply_eq_zero_iff _ _).mpr ha, zero_mul, zero_mul]
    _ = B := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Sequencing a unit-cost computation with a zero-cost constant continuation returns that constant
at cost `1`. -/
theorem seq_unitCost_pureCost_zero {α β : Type*} (p : PMF α) (b : β) :
    seq (p.map (·, 1)) (fun _ => pureCost b 0) = pureCost b 1 := by
  ext ⟨y, c⟩
  rw [seq, pureCost, PMF.bind_map, PMF.bind_apply]
  simp only [Function.comp_apply, PMF.pure_map, add_zero]
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  rfl

end CostedPMF

/-! ### Section 4: Primitive Samplers and Remark (`main.tex:266`) -/

/-- Unit-cost Bernoulli coin flip with parameter $p \in [0, 1]$. -/
noncomputable def bernoulliCosted (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : CostedPMF Bool :=
  (Cslib.Probability.PMF.coin (mkUnitProb p hp0 hp1)).map (·, 1)

@[simp]
theorem output_bernoulliCosted (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliCosted p hp0 hp1).output = Cslib.Probability.PMF.coin (mkUnitProb p hp0 hp1) := by
  rw [CostedPMF.output, bernoulliCosted, PMF.map_comp]
  exact PMF.map_id _

@[simp]
theorem expectedTime_bernoulliCosted (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliCosted p hp0 hp1).expectedTime = 1 := by
  rw [CostedPMF.expectedTime, bernoulliCosted, Cslib.Probability.PMF.tsum_map_mul]
  simpa only [Nat.cast_one, mul_one] using
    (Cslib.Probability.PMF.coin (mkUnitProb p hp0 hp1)).tsum_coe

/-- Unit-cost uniform integer draw from `Fin n` (for `n > 0`). -/
noncomputable def unifFinCosted (n : ℕ) [NeZero n] : CostedPMF (Fin n) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n)).map (·, 1)

@[simp]
theorem output_unifFinCosted (n : ℕ) [NeZero n] :
    (unifFinCosted n).output = Cslib.Probability.PMF.uniformOfFintype (Fin n) := by
  rw [CostedPMF.output, unifFinCosted, PMF.map_comp]
  exact PMF.map_id _

@[simp]
theorem expectedTime_unifFinCosted (n : ℕ) [NeZero n] :
    (unifFinCosted n).expectedTime = 1 := by
  rw [CostedPMF.expectedTime, unifFinCosted, Cslib.Probability.PMF.tsum_map_mul]
  simpa only [Nat.cast_one, mul_one] using
    (Cslib.Probability.PMF.uniformOfFintype (Fin n)).tsum_coe

/-- Geometric distribution on `ℕ` with success probability $p \in (0, 1]$:
$\Pr[G = k] = p (1 - p)^k$. -/
noncomputable def geomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : PMF ℕ :=
  ⟨fun k => ENNReal.ofReal (p * (1 - p) ^ k), by
    have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hterm : (fun k : ℕ => ENNReal.ofReal (p * (1 - p) ^ k)) =
        fun k => ENNReal.ofReal p * (ENNReal.ofReal (1 - p)) ^ k := by
      funext k
      rw [ENNReal.ofReal_mul hp0.le, ENNReal.ofReal_pow h1mp]
    have hsum : HasSum (fun k : ℕ => ENNReal.ofReal (p * (1 - p) ^ k))
        (ENNReal.ofReal p * ∑' k : ℕ, (ENNReal.ofReal (1 - p)) ^ k) := by
      rw [hterm, ← ENNReal.tsum_mul_left]
      exact CompleteLattice.summable.hasSum
    have hgeom : (∑' k : ℕ, (ENNReal.ofReal (1 - p)) ^ k) = (ENNReal.ofReal p)⁻¹ := by
      rw [ENNReal.tsum_geometric]
      congr 1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ h1mp]
      ring_nf
    rw [hgeom] at hsum
    have hpne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
    have hpnetop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
    rwa [ENNReal.mul_inv_cancel hpne0 hpnetop] at hsum⟩

/-- Evaluation of `geomPMF`. -/
theorem geomPMF_apply (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) (k : ℕ) :
    geomPMF p hp0 hp1 k = ENNReal.ofReal (p * (1 - p) ^ k) := by
  unfold geomPMF
  rfl

/-- Unit-cost geometric draw (Remark, `main.tex:266`). -/
noncomputable def geomCosted (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) : CostedPMF ℕ :=
  (geomPMF p hp0 hp1).map (·, 1)

@[simp]
theorem output_geomCosted (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (geomCosted p hp0 hp1).output = geomPMF p hp0 hp1 := by
  rw [CostedPMF.output, geomCosted, PMF.map_comp]
  exact PMF.map_id _

@[simp]
theorem expectedTime_geomCosted (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (geomCosted p hp0 hp1).expectedTime = 1 := by
  rw [CostedPMF.expectedTime, geomCosted, Cslib.Probability.PMF.tsum_map_mul]
  simpa only [Nat.cast_one, mul_one] using (geomPMF p hp0 hp1).tsum_coe

/-- Sequencing `geomCosted` with a constant zero-cost continuation returns that constant at
cost `1`. -/
theorem seq_geomCosted_pureCost_zero {β : Type*} {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (b : β) :
    CostedPMF.seq (geomCosted p hp0 hp1) (fun _ => CostedPMF.pureCost b 0) =
      CostedPMF.pureCost b 1 :=
  CostedPMF.seq_unitCost_pureCost_zero (geomPMF p hp0 hp1) b

/-- Truncated geometric distribution on `Fin t` ($t > 0$, $p \in (0, 1)$):
$\Pr[G = i] = \frac{p (1 - p)^i}{1 - (1 - p)^t}$ (Remark, `main.tex:266`). -/
noncomputable def truncGeomPMF (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (ht : 0 < t) :
    PMF (Fin t) :=
  PMF.ofFintype
    (fun i => ENNReal.ofReal (p * (1 - p) ^ i.val / (1 - (1 - p) ^ t)))
    (by
      have h1mp0 : 0 < 1 - p := sub_pos.mpr hp1
      have h1mp1 : 1 - p < 1 := by linarith
      have hpowlt : (1 - p) ^ t < 1 := pow_lt_one₀ h1mp0.le h1mp1 ht.ne'
      have hdenom : 0 < 1 - (1 - p) ^ t := sub_pos.mpr hpowlt
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ =>
        div_nonneg (mul_nonneg hp0.le (pow_nonneg h1mp0.le _)) hdenom.le]
      have hsum : (∑ i : Fin t, p * (1 - p) ^ i.val / (1 - (1 - p) ^ t)) = 1 := by
        rw [← Finset.sum_div, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => (1 - p) ^ k)]
        rw [geom_sum_eq (ne_of_lt h1mp1)]
        have hne : (1 - p) - 1 ≠ 0 := by linarith
        field_simp [hdenom.ne', hne]
        ring
      rw [hsum, ENNReal.ofReal_one])

/-- Evaluation of `truncGeomPMF`. -/
theorem truncGeomPMF_apply (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (ht : 0 < t) (i : Fin t) :
    truncGeomPMF p hp0 hp1 t ht i =
      ENNReal.ofReal (p * (1 - p) ^ i.val / (1 - (1 - p) ^ t)) := by
  rw [truncGeomPMF, PMF.ofFintype_apply]

/-- Unit-cost truncated geometric draw (Remark, `main.tex:266`). -/
noncomputable def truncGeomCosted (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (ht : 0 < t) :
    CostedPMF (Fin t) :=
  (truncGeomPMF p hp0 hp1 t ht).map (·, 1)

@[simp]
theorem output_truncGeomCosted (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (ht : 0 < t) :
    (truncGeomCosted p hp0 hp1 t ht).output = truncGeomPMF p hp0 hp1 t ht := by
  rw [CostedPMF.output, truncGeomCosted, PMF.map_comp]
  exact PMF.map_id _

@[simp]
theorem expectedTime_truncGeomCosted (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) (ht : 0 < t) :
    (truncGeomCosted p hp0 hp1 t ht).expectedTime = 1 := by
  rw [CostedPMF.expectedTime, truncGeomCosted, Cslib.Probability.PMF.tsum_map_mul]
  simpa only [Nat.cast_one, mul_one] using (truncGeomPMF p hp0 hp1 t ht).tsum_coe

/-- **Remark (`main.tex:266`)**: For $p \in (0, 1)$, $q \in (0, 1]$, and $i \in \mathbb{N}$ with
$1 - (1 - p)^{i+1} \le q$, pushing forward $\mathrm{Uniform}[0, 1)$ along
$u \mapsto \lfloor \log(1 - q u) / \log(1 - p) \rfloor$ yields probability
$p (1 - p)^i / q$ at outcome $i$. -/
theorem remark_truncGeom_inverse_transform {p q : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) {i : ℕ} (hi : 1 - (1 - p) ^ (i + 1) ≤ q) :
    volume {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧
        ⌊Real.log (1 - q * u) / Real.log (1 - p)⌋ = (i : ℤ)} =
      ENNReal.ofReal (p * (1 - p) ^ i / q) := by
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp1
  have h1mp_lt : 1 - p < 1 := by linarith
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg h1mp_pos h1mp_lt
  set a : ℝ := (1 - (1 - p) ^ i) / q
  set b : ℝ := (1 - (1 - p) ^ (i + 1)) / q
  have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr (pow_le_one₀ h1mp_pos.le h1mp_lt.le)) hq0.le
  have hb1 : b ≤ 1 := (div_le_one hq0).mpr hi
  have hset : {u : ℝ | u ∈ Set.Ico (0 : ℝ) 1 ∧
      ⌊Real.log (1 - q * u) / Real.log (1 - p)⌋ = (i : ℤ)} = Set.Ico a b := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_Ico, Int.floor_eq_iff, Int.cast_natCast]
    constructor
    · rintro ⟨⟨hu0, hu1⟩, hlo, hhi⟩
      have h1qu : 0 < 1 - q * u := by nlinarith
      have hlog_le : Real.log (1 - q * u) ≤ (i : ℝ) * Real.log (1 - p) := by
        have := (le_div_iff_of_neg hlog_neg).mp hlo
        linarith
      have hlog_gt : ((i : ℝ) + 1) * Real.log (1 - p) < Real.log (1 - q * u) := by
        have := (div_lt_iff_of_neg hlog_neg).mp hhi
        linarith
      have hpow_le : 1 - q * u ≤ (1 - p) ^ i := by
        rw [← Real.log_pow] at hlog_le
        exact (Real.log_le_log_iff h1qu (pow_pos h1mp_pos i)).mp hlog_le
      have hpow_gt : (1 - p) ^ (i + 1) < 1 - q * u := by
        have hcast : ((i : ℝ) + 1) * Real.log (1 - p) = Real.log ((1 - p) ^ (i + 1)) := by
          rw [Real.log_pow]; push_cast; ring
        rw [hcast] at hlog_gt
        exact (Real.log_lt_log_iff (pow_pos h1mp_pos (i + 1)) h1qu).mp hlog_gt
      exact ⟨(div_le_iff₀ hq0).mpr (by linarith), (lt_div_iff₀ hq0).mpr (by linarith)⟩
    · rintro ⟨hau, hub⟩
      have hu0 : 0 ≤ u := ha0.trans hau
      have hu1 : u < 1 := lt_of_lt_of_le hub hb1
      have hpow_le : 1 - q * u ≤ (1 - p) ^ i := by
        have := (div_le_iff₀ hq0).mp hau; linarith
      have hpow_gt : (1 - p) ^ (i + 1) < 1 - q * u := by
        have := (lt_div_iff₀ hq0).mp hub; linarith
      have h1qu : 0 < 1 - q * u := lt_trans (pow_pos h1mp_pos (i + 1)) hpow_gt
      have hlog_le : Real.log (1 - q * u) ≤ (i : ℝ) * Real.log (1 - p) := by
        rw [← Real.log_pow]
        exact Real.log_le_log h1qu hpow_le
      have hlog_gt : ((i : ℝ) + 1) * Real.log (1 - p) < Real.log (1 - q * u) := by
        have hcast : ((i : ℝ) + 1) * Real.log (1 - p) = Real.log ((1 - p) ^ (i + 1)) := by
          rw [Real.log_pow]; push_cast; ring
        rw [hcast]
        exact Real.log_lt_log (pow_pos h1mp_pos (i + 1)) hpow_gt
      refine ⟨⟨hu0, hu1⟩, (le_div_iff_of_neg hlog_neg).mpr hlog_le,
        (div_lt_iff_of_neg hlog_neg).mpr hlog_gt⟩
  rw [hset, Real.volume_Ico]
  congr 1
  simp only [a, b]
  rw [← sub_div]
  congr 1
  rw [pow_succ]
  ring

/-! ### Section 5: Costed Independent Thinning on Lists and Finsets -/

/-- Scan a list `L` and independently retain each element `v` with probability `r v`,
charging `2` steps per list element plus `1` base step. -/
noncomputable def thinListCosted {α : Type*} [DecidableEq α] (r : α → ℝ)
    (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) : List α → CostedPMF (Finset α)
  | [] => CostedPMF.pureCost ∅ 1
  | v :: vs =>
    CostedPMF.addCost 1 <|
      CostedPMF.seq (bernoulliCosted (r v) (hr0 v) (hr1 v)) fun keep =>
        CostedPMF.mapOut (fun X => if keep then insert v X else X)
          (thinListCosted r hr0 hr1 vs)

/-- Output distribution of `thinListCosted` on a duplicate-free list is `ssPMF`. -/
theorem output_thinListCosted {α : Type*} [DecidableEq α] (r : α → ℝ)
    (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) :
    ∀ {L : List α}, L.Nodup →
      (thinListCosted r hr0 hr1 L).output =
        ssPMF L.toFinset r (fun v _ => hr0 v) (fun v _ => hr1 v)
  | [], _ => by
    simp [thinListCosted, ssPMF_empty]
  | v :: vs, hnd => by
    rw [List.nodup_cons] at hnd
    have hvnot : v ∉ vs.toFinset := by simpa [List.mem_toFinset] using hnd.1
    simp only [thinListCosted, CostedPMF.output_addCost, CostedPMF.output_seq,
      output_bernoulliCosted, CostedPMF.output_mapOut, output_thinListCosted r hr0 hr1 hnd.2]
    rw [List.toFinset_cons, ssPMF_insert hvnot]

/-- Exact expected step count of `thinListCosted` is `1 + 2 * L.length`. -/
theorem expectedTime_thinListCosted {α : Type*} [DecidableEq α] (r : α → ℝ)
    (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) :
    ∀ L : List α, (thinListCosted r hr0 hr1 L).expectedTime = 1 + 2 * (L.length : ℝ≥0∞)
  | [] => by simp [thinListCosted]
  | v :: vs => by
    simp only [thinListCosted, CostedPMF.expectedTime_addCost, CostedPMF.expectedTime_seq,
      expectedTime_bernoulliCosted, CostedPMF.expectedTime_mapOut,
      expectedTime_thinListCosted r hr0 hr1 vs, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    ring

/-- Costed independent thinning of a `Finset α` by iterating over its canonical list representation
(`Finset.toList`). -/
noncomputable def thinFinsetCosted {α : Type*} [DecidableEq α] (r : α → ℝ)
    (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) (T : Finset α) : CostedPMF (Finset α) :=
  thinListCosted r hr0 hr1 T.toList

/-- Output distribution of `thinFinsetCosted` is `ssPMF T r`. -/
theorem output_thinFinsetCosted {α : Type*} [DecidableEq α] (r : α → ℝ)
    (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) (T : Finset α) :
    (thinFinsetCosted r hr0 hr1 T).output =
      ssPMF T r (fun v _ => hr0 v) (fun v _ => hr1 v) := by
  rw [thinFinsetCosted, output_thinListCosted r hr0 hr1 (Finset.nodup_toList T)]
  congr 1
  exact Finset.toList_toFinset T

/-- Exact expected step count of `thinFinsetCosted` is `1 + 2 * T.card`. -/
theorem expectedTime_thinFinsetCosted {α : Type*} [DecidableEq α] (r : α → ℝ)
    (hr0 : ∀ v, 0 ≤ r v) (hr1 : ∀ v, r v ≤ 1) (T : Finset α) :
    (thinFinsetCosted r hr0 hr1 T).expectedTime = 1 + 2 * (T.card : ℝ≥0∞) := by
  rw [thinFinsetCosted, expectedTime_thinListCosted, Finset.length_toList]

/-! ### Section 6: Dynamic PPS Index Interface -/

/-- Operational interface for a dynamic Poisson $\pi$ps sampling data structure on key type `α`.
Each dynamic operation returns both the updated concrete state and its exact step count in the
unit-cost RAM / dictionary model of Section 2 (`main.tex:249, 266`); `query` returns a `CostedPMF`
pairing the sampled subset with its exact query step count. -/
structure DynamicPPSIndex (α : Type*) [DecidableEq α] where
  /-- Concrete internal data-structure state. -/
  State : Type*
  /-- Representation invariant on concrete states. -/
  Valid : State → Prop
  /-- Abstract set $\mathcal{S}$ stored in a state. -/
  elems : State → Finset α
  /-- Abstract weight function $w$ stored in a state. -/
  weight : State → α → ℝ
  /-- Stored scaling parameter $c \in (0, 1]$. -/
  paramC : State → ℝ
  /-- Actual space consumption (in words/entries) of a state. -/
  space : State → ℕ
  /-- Initialize from $(\mathcal{S}, w, c)$, returning `(state, initSteps)`. -/
  init : Finset α → (α → ℝ) → ℝ → State × ℕ
  /-- Answer a PPS query, returning `(sampledSubset, querySteps)`. -/
  query : State → CostedPMF (Finset α)
  /-- Update `change_w(v, wNew)`, returning `(nextState, steps)`. -/
  changeWeight : State → α → ℝ → State × ℕ
  /-- Update `insert(v, wNew)`, returning `(nextState, steps)`. -/
  insert : State → α → ℝ → State × ℕ
  /-- Update `delete(v)`, returning `(nextState, steps)`. -/
  delete : State → α → State × ℕ

end Papers.arxiv_2412_19415
