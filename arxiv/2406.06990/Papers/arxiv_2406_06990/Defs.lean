module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Amin Zarrabian, Parastoo Sadeghi,
   "Privacy-Utility Tradeoff Based on $\alpha$-lift", arXiv:2406.06990 (v1),
   https://arxiv.org/abs/2406.06990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Divergence
public import Papers.arxiv_2406_06990.SystemModel

import PaperLib.InformationTheory.Renyi.Monotonicity
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information Density, Lift, $\alpha$-Lift, and Rényi Divergence Bridge

Formalizes Section 2 (lines 191–215) of Zarrabian and Sadeghi (*Privacy-Utility Tradeoff Based on
$\alpha$-lift*, `arXiv:2406.06990v1`): information density $i(s, y)$, multiplicative lift $l(s, y)$,
$\alpha$-lift $\ell_\alpha(P_{S|Y=y} \Vert P_S)$ (Definition 1), order monotonicity and
$\alpha \to \infty$ limit via Rényi divergence (Remark 1), and max-lift / LIP / PML
specializations at $\alpha = \infty$ (Remark 2).

## Main declarations

- `Papers.arxiv_2406_06990.liftRatio`, `infoDensity`, `eAlphaLift`, `alphaLift`: pointwise lift,
  information density, and $\alpha$-lift for $\alpha \in (1, \infty]$ (Definition 1).
- `Papers.arxiv_2406_06990.liftRatio_condSGivenY`: Markov decomposition
  $l(s, y) = \sum_x P_{X|Y=y}(x) l(s, x)$.
- `Papers.arxiv_2406_06990.renyiDiv_eq_alphaLift`, `alphaLift_mono`, `tendsto_alphaLift_top`:
  Rényi divergence relation, $\alpha$-monotonicity, and $\alpha \to \infty$ convergence (Remark 1).
- `Papers.arxiv_2406_06990.maxDiv_eq_alphaLift_top`, `alphaLift_top_le_iff`,
  `condSGivenY_diag_eq_condXGivenY`, `alphaLift_top_diag_eq_sup`: max-lift, LIP inequality, and
  $S = X$ PML specialization (Remark 2).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2406_06990

/-! ### Information density, lift, $\alpha$-lift (Definition 1), and Remarks 1–2 -/

section LiftAndAlphaLift

variable {S : Type*}

/-- Pointwise multiplicative lift $l(s, y) = q(s) / p_S(s)$ (`V2.tex`, line 193). -/
def liftRatio (q pS : PMF S) (s : S) : ℝ := (q s).toReal / (pS s).toReal

/-- Definitional unfolding of `liftRatio`. -/
lemma liftRatio_def (q pS : PMF S) (s : S) :
    liftRatio q pS s = (q s).toReal / (pS s).toReal := rfl

/-- Pointwise information density $i(s, y) = \log(q(s) / p_S(s))$ (`V2.tex`, line 191). -/
def infoDensity (q pS : PMF S) (s : S) : ℝ := Real.log (liftRatio q pS s)

/-- Definitional unfolding of `infoDensity`. -/
lemma infoDensity_def (q pS : PMF S) (s : S) :
    infoDensity q pS s = Real.log (liftRatio q pS s) := rfl

/-- Lift is nonnegative everywhere. -/
theorem liftRatio_nonneg (q pS : PMF S) (s : S) : 0 ≤ liftRatio q pS s :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

/-- Exponential of information density recovers lift whenever $q(s) > 0$ and $p_S(s) > 0$. -/
theorem exp_infoDensity {q pS : PMF S} {s : S} (hq : q s ≠ 0) (hpS : pS s ≠ 0) :
    Real.exp (infoDensity q pS s) = liftRatio q pS s :=
  Real.exp_log (div_pos (ENNReal.toReal_pos hq (q.apply_ne_top s))
    (ENNReal.toReal_pos hpS (pS.apply_ne_top s)))

/-- Linear decomposition of lift under the Markov chain $S - X - Y$:
$l(s, y) = \sum_{x \in \mathcal{X}} P_{X|Y=y}(x)\, l(s, x)$ (`V2.tex`, line 317). -/
theorem liftRatio_condSGivenY {X Y : Type*} [Fintype X] (P_SX : PMF (S × X))
    (hX : ∀ x : X, marginalX P_SX x ≠ 0) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY P_SX M y ≠ 0) (s : S) :
    liftRatio (condSGivenY P_SX M y hy) (marginalS P_SX) s =
      ∑ x : X, (condXGivenY P_SX M y hy x).toReal *
        liftRatio (condSGivenX P_SX hX x) (marginalS P_SX) s := by
  rw [liftRatio_def, condSGivenY_eq_channelOutputPMF P_SX hX M y hy,
    toReal_channelOutputPMF_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [liftRatio_def, mul_div_assoc]

/-- Extended-real $\alpha$-lift $\ell_\alpha(q \Vert p_S) \in [0, \infty]$ (Definition 1,
`V2.tex` lines 197–206), returning $\infty$ whenever $\mathrm{supp}(q) \not\subseteq
\mathrm{supp}(p_S)$. -/
def eAlphaLift [Fintype S] (α : ℝ≥0∞) (q pS : PMF S) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (q.support ⊆ pS.support) (Classical.propDecidable _)
    (if α = ⊤ then ⨆ s : S, q s / pS s
      else (∑ s ∈ Finset.univ.filter (fun s ↦ pS s ≠ 0),
        pS s * (q s / pS s) ^ α.toReal) ^ α.toReal⁻¹)
    ⊤

/-- Definitional unfolding of `eAlphaLift`. -/
lemma eAlphaLift_def [Fintype S] (α : ℝ≥0∞) (q pS : PMF S) :
    eAlphaLift α q pS =
      @ite ℝ≥0∞ (q.support ⊆ pS.support) (Classical.propDecidable _)
        (if α = ⊤ then ⨆ s : S, q s / pS s
          else (∑ s ∈ Finset.univ.filter (fun s ↦ pS s ≠ 0),
            pS s * (q s / pS s) ^ α.toReal) ^ α.toReal⁻¹)
        ⊤ := rfl

/-- Real-valued $\alpha$-lift $\ell_\alpha(q \Vert p_S)$ (Definition 1, `V2.tex` lines 197–206). -/
def alphaLift [Fintype S] (α : ℝ≥0∞) (q pS : PMF S) : ℝ :=
  (eAlphaLift α q pS).toReal

/-- Definitional unfolding of `alphaLift`. -/
lemma alphaLift_def [Fintype S] (α : ℝ≥0∞) (q pS : PMF S) :
    alphaLift α q pS = (eAlphaLift α q pS).toReal := rfl

section AlphaLiftProps

variable [Fintype S]

private lemma eAlphaLift_top_eq_sup {q pS : PMF S} (hsub : q.support ⊆ pS.support) :
    eAlphaLift ⊤ q pS = Finset.univ.sup (fun s : S ↦ q s / pS s) := by
  classical
  rw [eAlphaLift_def, ite_eq_left hsub, ite_eq_left rfl, Finset.sup_eq_iSup]
  simp

private lemma eAlphaLift_of_ne_top {α : ℝ≥0∞} (hα : α ≠ ⊤) {q pS : PMF S}
    (hsub : q.support ⊆ pS.support) :
    eAlphaLift α q pS =
      (∑ s ∈ Finset.univ.filter (fun s ↦ pS s ≠ 0),
        pS s * (q s / pS s) ^ α.toReal) ^ α.toReal⁻¹ := by
  classical
  rw [eAlphaLift_def, ite_eq_left hsub, ite_eq_right hα]

/-- Extended-real $\alpha$-lift at $\alpha = \infty$ equals the pointwise supremum over `S` when
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$. -/
theorem eAlphaLift_top_eq_finsetSup {q pS : PMF S} (hsub : q.support ⊆ pS.support) :
    eAlphaLift ⊤ q pS = Finset.univ.sup (fun s : S ↦ q s / pS s) :=
  eAlphaLift_top_eq_sup hsub

/-- Extended-real $\alpha$-lift for $\alpha < \infty$ when
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$. -/
theorem eAlphaLift_of_ne_top_eq {α : ℝ≥0∞} (hα : α ≠ ⊤) {q pS : PMF S}
    (hsub : q.support ⊆ pS.support) :
    eAlphaLift α q pS =
      (∑ s ∈ Finset.univ.filter (fun s ↦ pS s ≠ 0),
        pS s * (q s / pS s) ^ α.toReal) ^ α.toReal⁻¹ :=
  eAlphaLift_of_ne_top hα hsub

/-- For $\alpha > 1$, `eAlphaLift α q pS` is finite if and only if
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$. -/
theorem eAlphaLift_ne_top_iff {α : ℝ≥0∞} (hα : 1 < α) {q pS : PMF S} :
    eAlphaLift α q pS ≠ ⊤ ↔ q.support ⊆ pS.support := by
  refine ⟨fun hne ↦ by
    by_contra hnot
    classical
    rw [eAlphaLift_def, ite_eq_right hnot] at hne
    exact hne rfl, fun hsub ↦ ?_⟩
  by_cases htop : α = ⊤
  · subst htop
    rw [eAlphaLift_top_eq_sup hsub, ← lt_top_iff_ne_top, Finset.sup_lt_iff ENNReal.zero_lt_top]
    intro s _
    by_cases hp0 : pS s = 0
    · have hq0 : q s = 0 := (q.apply_eq_zero_iff s).2 fun hs ↦
        (pS.mem_support_iff s).1 (hsub hs) hp0
      simp [hq0, hp0]
    · exact ENNReal.div_lt_top (q.apply_ne_top s) hp0
  · rw [eAlphaLift_of_ne_top htop hsub]
    have hα_pos : 0 < α.toReal := ENNReal.toReal_pos (zero_lt_one.trans hα).ne' htop
    refine ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hα_pos.le) ?_
    exact ne_top_of_lt <| ENNReal.sum_lt_top.mpr fun s hs ↦
      lt_top_iff_ne_top.mpr <| ENNReal.mul_ne_top (pS.apply_ne_top s)
        (ENNReal.rpow_ne_top_of_nonneg hα_pos.le
          (ENNReal.div_ne_top (q.apply_ne_top s) (Finset.mem_filter.mp hs).2))

/-- Closed-form real formula for $\alpha$-lift when $\alpha \in (1, \infty)$ and
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$. -/
theorem alphaLift_eq_sum_rpow_filter {α : ℝ≥0∞} (hα : 1 < α) (hα_top : α ≠ ⊤) {q pS : PMF S}
    (hsub : q.support ⊆ pS.support) :
    alphaLift α q pS =
      (∑ s ∈ Finset.univ.filter (fun s ↦ pS s ≠ 0),
        (pS s).toReal * (liftRatio q pS s) ^ α.toReal) ^ α.toReal⁻¹ := by
  classical
  rw [alphaLift_def, eAlphaLift_of_ne_top hα_top hsub, ← ENNReal.toReal_rpow,
    ENNReal.toReal_sum fun s hs ↦ ENNReal.mul_ne_top (pS.apply_ne_top s)
      (ENNReal.rpow_ne_top_of_nonneg (ENNReal.toReal_pos (zero_lt_one.trans hα).ne' hα_top).le
        (ENNReal.div_ne_top (q.apply_ne_top s) (Finset.mem_filter.mp hs).2))]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_div, liftRatio_def]

/-- Exact finite-sum formula from Definition 1 (`V2.tex`, line 202) when $p_S$ has full support. -/
theorem alphaLift_eq_sum_rpow {α : ℝ≥0∞} (hα : 1 < α) (hα_top : α ≠ ⊤) {q pS : PMF S}
    (hpS : ∀ s : S, pS s ≠ 0) :
    alphaLift α q pS =
      (∑ s : S, (pS s).toReal * (liftRatio q pS s) ^ α.toReal) ^ α.toReal⁻¹ := by
  have hsub : q.support ⊆ pS.support := fun s _ ↦ (pS.mem_support_iff s).2 (hpS s)
  rw [alphaLift_eq_sum_rpow_filter hα hα_top hsub]
  congr 1
  exact Finset.sum_congr (Finset.filter_true_of_mem fun s _ ↦ hpS s) fun _ _ ↦ rfl

/-- Exact max-lift formula from Definition 1 (`V2.tex`, line 203) at $\alpha = \infty$ when
$p_S$ has full support. -/
theorem alphaLift_top_eq_sup' [Nonempty S] {q pS : PMF S} (hpS : ∀ s : S, pS s ≠ 0) :
    alphaLift ⊤ q pS = Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ liftRatio q pS s) := by
  have hsub : q.support ⊆ pS.support := fun s _ ↦ (pS.mem_support_iff s).2 (hpS s)
  rw [alphaLift_def, eAlphaLift_top_eq_sup hsub]
  have hle : ∀ s : S, (q s / pS s).toReal ≤
      Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ liftRatio q pS s) := fun s ↦ by
    rw [ENNReal.toReal_div, ← liftRatio_def]
    exact Finset.le_sup' (fun s : S ↦ liftRatio q pS s) (Finset.mem_univ s)
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun s : S ↦ liftRatio q pS s)
  have htop_ne : Finset.univ.sup (fun s : S ↦ q s / pS s) ≠ ⊤ := by
    rw [← lt_top_iff_ne_top, Finset.sup_lt_iff ENNReal.zero_lt_top]
    exact fun s _ ↦ ENNReal.div_lt_top (q.apply_ne_top s) (hpS s)
  refine le_antisymm ?_ ?_
  · have hsup_le : Finset.univ.sup (fun s : S ↦ q s / pS s) ≤
        ENNReal.ofReal (Finset.univ.sup' Finset.univ_nonempty (fun s : S ↦ liftRatio q pS s)) := by
      refine Finset.sup_le fun s _ ↦ ?_
      rw [← ENNReal.ofReal_toReal (ENNReal.div_ne_top (q.apply_ne_top s) (hpS s))]
      exact ENNReal.ofReal_le_ofReal (hle s)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup_le).trans_eq
      (ENNReal.toReal_ofReal (le_trans (liftRatio_nonneg q pS s₀) (hs₀ ▸ le_rfl)))
  · rw [hs₀, liftRatio_def, ← ENNReal.toReal_div]
    exact ENNReal.toReal_mono htop_ne
      (Finset.le_sup (f := fun s : S ↦ q s / pS s) (Finset.mem_univ s₀))

/-- Self $\alpha$-lift equals $1$: $\ell_\alpha(p_S \Vert p_S) = 1$ for all $\alpha > 1$. -/
@[simp]
theorem alphaLift_self {α : ℝ≥0∞} (hα : 1 < α) (pS : PMF S) : alphaLift α pS pS = 1 := by
  by_cases htop : α = ⊤
  · subst htop
    have : Nonempty S := pS.support_nonempty.nonempty
    rw [alphaLift_def, eAlphaLift_top_eq_sup Subset.rfl]
    have hsup : Finset.univ.sup (fun s : S ↦ pS s / pS s) = 1 := by
      refine le_antisymm (Finset.sup_le fun s _ ↦ ?_) ?_
      · by_cases hs : pS s = 0
        · simp [hs]
        · rw [ENNReal.div_self hs (pS.apply_ne_top s)]
      · obtain ⟨s₀, hs₀⟩ := pS.support_nonempty
        rw [PMF.mem_support_iff] at hs₀
        calc
          (1 : ℝ≥0∞) = pS s₀ / pS s₀ := (ENNReal.div_self hs₀ (pS.apply_ne_top s₀)).symm
          _ ≤ Finset.univ.sup (fun s : S ↦ pS s / pS s) :=
            Finset.le_sup (f := fun s : S ↦ pS s / pS s) (Finset.mem_univ s₀)
    simp [hsup]
  · rw [alphaLift_eq_sum_rpow_filter hα htop Subset.rfl]
    have hsum1 : (∑ s ∈ Finset.univ.filter (fun s ↦ pS s ≠ 0),
        (pS s).toReal * (liftRatio pS pS s) ^ α.toReal) = 1 := by
      have hsub : ∀ s ∈ Finset.univ.filter (fun s ↦ pS s ≠ 0),
          (pS s).toReal * (liftRatio pS pS s) ^ α.toReal = (pS s).toReal := fun s hs ↦ by
        have hpos : (pS s).toReal ≠ 0 :=
          (ENNReal.toReal_pos (Finset.mem_filter.mp hs).2 (pS.apply_ne_top s)).ne'
        simp [liftRatio_def, div_self hpos]
      rw [Finset.sum_congr rfl hsub, Finset.sum_filter]
      have hite : (∑ x : S, if pS x ≠ 0 then (pS x).toReal else 0) = ∑ x : S, (pS x).toReal :=
        Finset.sum_congr rfl fun x _ ↦ by by_cases hx : pS x = 0 <;> simp [hx]
      rw [hite, pS.sum_toReal_eq_one]
    rw [hsum1, Real.one_rpow]

private lemma hel_eq_eAlphaLift_rpow {α : ℝ≥0∞} (hα : 1 < α) (hα_top : α ≠ ⊤)
    [MeasurableSpace S] [MeasurableSingletonClass S] {q pS : PMF S}
    (hsub : q.support ⊆ pS.support) :
    hellingerIntegral α.toReal q.toMeasure pS.toMeasure =
      (eAlphaLift α q pS) ^ α.toReal := by
  classical
  have hα_gt1 : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hα_top).2 hα
  have hα_pos : 0 < α.toReal := zero_lt_one.trans hα_gt1
  have hdom : ∀ s : S, pS.toMeasure {s} = 0 → q.toMeasure {s} = 0 := fun s hs ↦ by
    rw [pS.toMeasure_apply_singleton s (measurableSet_singleton s)] at hs
    rw [q.toMeasure_apply_singleton s (measurableSet_singleton s)]
    exact (q.apply_eq_zero_iff s).2 fun hqs ↦ (pS.mem_support_iff s).1 (hsub hqs) hs
  rw [hellingerIntegral_fintype_of_one_lt q.toMeasure hα_gt1, ite_eq_left hdom,
    eAlphaLift_of_ne_top hα_top hsub, ← ENNReal.rpow_mul, inv_mul_cancel₀ hα_pos.ne',
    ENNReal.rpow_one]
  have hfilt : Finset.univ.filter (fun s : S ↦ 0 < pS.toMeasure {s}) =
      Finset.univ.filter (fun s : S ↦ pS s ≠ 0) := by
    ext s
    rw [Finset.mem_filter, Finset.mem_filter,
      pS.toMeasure_apply_singleton s (measurableSet_singleton s), pos_iff_ne_zero]
  rw [hfilt]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs0 : pS s ≠ 0 := (Finset.mem_filter.mp hs).2
  have hstop : pS s ≠ ⊤ := pS.apply_ne_top s
  rw [q.toMeasure_apply_singleton s (measurableSet_singleton s),
    pS.toMeasure_apply_singleton s (measurableSet_singleton s)]
  calc
    q s ^ α.toReal * pS s ^ (1 - α.toReal)
        = q s ^ α.toReal * (pS s ^ (1 : ℝ) * pS s ^ (-α.toReal)) := by
          rw [← ENNReal.rpow_add 1 (-α.toReal) hs0 hstop, ← sub_eq_add_neg]
    _ = pS s * (pS s ^ (-α.toReal) * q s ^ α.toReal) := by
          rw [ENNReal.rpow_one]; ring
    _ = pS s * (q s / pS s) ^ α.toReal := by
          rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hα_pos.le,
            ENNReal.inv_rpow, ← ENNReal.rpow_neg]

/-- **Remark 1 (Rényi divergence bridge, `V2.tex` line 209)**: for $\alpha \in (1, \infty)$ and
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$,
$D_\alpha(q \Vert p_S) = \frac{\alpha}{\alpha - 1} \log \ell_\alpha(q \Vert p_S)$. -/
theorem renyiDiv_eq_alphaLift {α : ℝ≥0∞} (hα : 1 < α) (hα_top : α ≠ ⊤)
    [MeasurableSpace S] [MeasurableSingletonClass S] {q pS : PMF S}
    (hsub : q.support ⊆ pS.support) :
    renyiDiv α q.toMeasure pS.toMeasure =
      ENNReal.ofReal ((α.toReal / (α.toReal - 1)) * Real.log (alphaLift α q pS)) := by
  have hα_gt1 : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hα_top).2 hα
  have hα_pos : 0 < α.toReal := zero_lt_one.trans hα_gt1
  have hH_ge1 : 1 ≤ hellingerIntegral α.toReal q.toMeasure pS.toMeasure :=
    one_le_hellingerIntegral hα_gt1
  have hlift_ne_top : eAlphaLift α q pS ≠ ⊤ := (eAlphaLift_ne_top_iff hα).2 hsub
  have hH_eq := hel_eq_eAlphaLift_rpow hα hα_top hsub
  have hH_ne_top : hellingerIntegral α.toReal q.toMeasure pS.toMeasure ≠ ⊤ := by
    rw [hH_eq]
    exact ENNReal.rpow_ne_top_of_nonneg hα_pos.le hlift_ne_top
  have hlift_ge1 : 1 ≤ eAlphaLift α q pS := by
    by_contra hlt
    have hlt1 : eAlphaLift α q pS < 1 := lt_of_not_ge hlt
    have hpow_lt : (eAlphaLift α q pS) ^ α.toReal < 1 := by
      simpa using ENNReal.rpow_lt_rpow hlt1 hα_pos
    rw [← hH_eq] at hpow_lt
    exact not_lt_of_ge hH_ge1 hpow_lt
  have hlift_real_ge1 : 1 ≤ alphaLift α q pS := by
    rw [alphaLift_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hlift_ne_top hlift_ge1
  have hH_real_eq : (hellingerIntegral α.toReal q.toMeasure pS.toMeasure).toReal =
      (alphaLift α q pS) ^ α.toReal := by
    rw [hH_eq, ← ENNReal.toReal_rpow, alphaLift_def]
  have hH_ne0 : hellingerIntegral α.toReal q.toMeasure pS.toMeasure ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one hH_ge1).ne'
  rw [renyiDiv_of_ne (zero_lt_one.trans hα).ne' hα.ne' hα_top,
    ENNReal.log_pos_real hH_ne0 hH_ne_top, ← EReal.coe_mul, EReal.real_coe_toENNReal,
    hH_real_eq, Real.log_rpow (lt_of_lt_of_le zero_lt_one hlift_real_ge1)]
  congr 1; ring

/-- At $\alpha = \infty$, $D_\infty(q \Vert p_S) = \log \ell_\infty(q \Vert p_S)$ when
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$. -/
theorem maxDiv_eq_alphaLift_top [MeasurableSpace S] [MeasurableSingletonClass S]
    {q pS : PMF S} (hsub : q.support ⊆ pS.support) :
    maxDiv q.toMeasure pS.toMeasure = ENNReal.ofReal (Real.log (alphaLift ⊤ q pS)) := by
  have hne_top : eAlphaLift ⊤ q pS ≠ ⊤ := (eAlphaLift_ne_top_iff ENNReal.one_lt_top).2 hsub
  have h1 : 1 ≤ eAlphaLift ⊤ q pS := by
    rw [eAlphaLift_top_eq_sup hsub]
    by_contra hlt
    have hlt1 : Finset.univ.sup (fun s : S ↦ q s / pS s) < 1 := lt_of_not_ge hlt
    have hq_lt : ∀ s : S, pS s ≠ 0 → (q s).toReal < (pS s).toReal := fun s hs ↦ by
      have hdiv : q s / pS s < 1 := (Finset.le_sup (f := fun s' : S ↦ q s' / pS s')
        (Finset.mem_univ s)).trans_lt hlt1
      rw [ENNReal.div_lt_iff (Or.inl hs) (Or.inl (pS.apply_ne_top s)), one_mul] at hdiv
      exact ENNReal.toReal_strict_mono (pS.apply_ne_top s) hdiv
    have hne_filt : (Finset.univ.filter (fun s : S ↦ pS s ≠ 0)).Nonempty := by
      obtain ⟨s₀, hs₀⟩ := pS.support_nonempty
      exact ⟨s₀, Finset.mem_filter.2 ⟨Finset.mem_univ s₀, (pS.mem_support_iff s₀).1 hs₀⟩⟩
    have hsum_lt : ∑ s ∈ Finset.univ.filter (fun s : S ↦ pS s ≠ 0), (q s).toReal <
        ∑ s ∈ Finset.univ.filter (fun s : S ↦ pS s ≠ 0), (pS s).toReal :=
      Finset.sum_lt_sum_of_nonempty hne_filt fun s hs ↦ hq_lt s (Finset.mem_filter.mp hs).2
    have hsum_q_eq : ∑ s ∈ Finset.univ.filter (fun s : S ↦ pS s ≠ 0), (q s).toReal = 1 := by
      rw [← q.sum_toReal_eq_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ ↦ by
        by_cases hs : pS s = 0
        · have hq0 : q s = 0 := (q.apply_eq_zero_iff s).2 fun hqs ↦
            (pS.mem_support_iff s).1 (hsub hqs) hs
          simp [hs, hq0]
        · simp [hs]
    have hsum_p_eq : ∑ s ∈ Finset.univ.filter (fun s : S ↦ pS s ≠ 0), (pS s).toReal = 1 := by
      rw [← pS.sum_toReal_eq_one, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ ↦ by by_cases hs : pS s = 0 <;> simp [hs]
    rw [hsum_q_eq, hsum_p_eq] at hsum_lt
    exact lt_irrefl 1 hsum_lt
  have h1_real : 1 ≤ alphaLift ⊤ q pS := by
    rw [alphaLift_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hne_top h1
  have hlog_nn : 0 ≤ Real.log (alphaLift ⊤ q pS) := Real.log_nonneg h1_real
  have hexp_eq : ENNReal.ofReal (Real.exp (Real.log (alphaLift ⊤ q pS))) = eAlphaLift ⊤ q pS := by
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one h1_real), alphaLift_def,
      ENNReal.ofReal_toReal hne_top]
  refine le_antisymm ?_ ?_
  · rw [maxDiv_le_ofReal_iff hlog_nn, hexp_eq, Measure.le_iff]
    intro A _
    rw [q.toMeasure_apply_eq_tsum, smul_apply, smul_eq_mul, pS.toMeasure_apply_eq_tsum,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun s ↦ ?_
    by_cases hs : s ∈ A
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      by_cases hp0 : pS s = 0
      · have hq0 : q s = 0 := (q.apply_eq_zero_iff s).2 fun hqs ↦
          (pS.mem_support_iff s).1 (hsub hqs) hp0
        simp [hq0, hp0]
      · rw [eAlphaLift_top_eq_sup hsub]
        have hle : q s / pS s ≤ Finset.univ.sup (fun s' : S ↦ q s' / pS s') :=
          Finset.le_sup (f := fun s' : S ↦ q s' / pS s') (Finset.mem_univ s)
        rwa [ENNReal.div_le_iff_le_mul (Or.inl hp0) (Or.inl (pS.apply_ne_top s))] at hle
    · simp [hs]
  · rw [eAlphaLift_top_eq_sup hsub] at h1 hne_top
    by_contra hlt
    rw [not_le] at hlt
    have hlog_pos : 0 < Real.log (alphaLift ⊤ q pS) :=
      ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hlt)
    obtain ⟨c, hc_gt, hc_lt⟩ := exists_between hlt
    have hc_top : c ≠ ⊤ := (hc_lt.trans_le le_top).ne
    have hdom := (maxDiv_le_iff hc_top).1 hc_gt.le
    have hcr_exp_lt : Real.exp c.toReal < alphaLift ⊤ q pS := by
      rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one h1_real)]
      exact Real.exp_lt_exp.mpr ((ENNReal.ofReal_lt_ofReal_iff hlog_pos).1 (by
        rwa [ENNReal.ofReal_toReal hc_top]))
    have hsup_le : eAlphaLift ⊤ q pS ≤ EReal.exp (c : EReal) := by
      rw [eAlphaLift_top_eq_sup hsub]
      refine Finset.sup_le fun s _ ↦ ?_
      by_cases hp0 : pS s = 0
      · have hq0 : q s = 0 := (q.apply_eq_zero_iff s).2 fun hqs ↦
          (pS.mem_support_iff s).1 (hsub hqs) hp0
        simp [hq0]
      · rw [ENNReal.div_le_iff_le_mul (Or.inl hp0) (Or.inl (pS.apply_ne_top s)), mul_comm]
        have hs := hdom {s}
        simpa [smul_apply, smul_eq_mul,
          q.toMeasure_apply_singleton _ (measurableSet_singleton _),
          pS.toMeasure_apply_singleton _ (measurableSet_singleton _),
          mul_comm (EReal.exp (c : EReal)) (pS s)] using hs
    have hcoe_exp : EReal.exp (c : EReal) = ENNReal.ofReal (Real.exp c.toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hc_top, EReal.coe_ennreal_ofReal,
        max_eq_left ENNReal.toReal_nonneg, EReal.exp_coe]
    have hle_real : alphaLift ⊤ q pS ≤ Real.exp c.toReal := by
      rw [alphaLift_def, ← ENNReal.toReal_ofReal (Real.exp_pos c.toReal).le]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcoe_exp ▸ hsup_le)
    exact not_lt_of_ge hle_real hcr_exp_lt

/-- Every $\alpha$-lift is at least $1$ when $\alpha > 1$ and
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$. -/
theorem one_le_alphaLift {α : ℝ≥0∞} (hα : 1 < α) {q pS : PMF S} (hsub : q.support ⊆ pS.support) :
    1 ≤ alphaLift α q pS := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  by_cases htop : α = ⊤
  · subst htop
    have hmax := maxDiv_eq_alphaLift_top hsub
    have hlog : 0 ≤ Real.log (alphaLift ⊤ q pS) := by
      by_contra hneg; rw [not_le] at hneg
      have h0 : maxDiv q.toMeasure pS.toMeasure = 0 := by
        rw [hmax, ENNReal.ofReal_of_nonpos hneg.le]
      have hqp : q = pS := PMF.toMeasure_inj.1 (maxDiv_eq_zero_iff.1 h0)
      subst hqp; rw [alphaLift_self ENNReal.one_lt_top, Real.log_one] at hneg
      exact lt_irrefl 0 hneg
    have hpos : 0 < alphaLift ⊤ q pS := by
      by_contra hle; rw [not_lt] at hle
      have h0 : alphaLift ⊤ q pS = 0 := le_antisymm hle (by
        rw [alphaLift_def]; exact ENNReal.toReal_nonneg)
      rw [h0, Real.log_zero] at hmax
      have hmax0 : maxDiv q.toMeasure pS.toMeasure = 0 := by rw [hmax]; simp
      have hqp : q = pS := PMF.toMeasure_inj.1 (maxDiv_eq_zero_iff.1 hmax0)
      subst hqp; simp at h0
    rwa [← Real.exp_le_exp, Real.exp_zero, Real.exp_log hpos] at hlog
  · have hα_gt1 : 1 < α.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).2 hα
    have hH_ge1 : 1 ≤ hellingerIntegral α.toReal q.toMeasure pS.toMeasure :=
      one_le_hellingerIntegral hα_gt1
    have hne_top : eAlphaLift α q pS ≠ ⊤ := (eAlphaLift_ne_top_iff hα).2 hsub
    have h1 : 1 ≤ eAlphaLift α q pS := by
      by_contra hlt
      have hpow_lt : (eAlphaLift α q pS) ^ α.toReal < 1 := by
        simpa using ENNReal.rpow_lt_rpow (lt_of_not_ge hlt) (zero_lt_one.trans hα_gt1)
      rw [← hel_eq_eAlphaLift_rpow hα htop hsub] at hpow_lt
      exact not_lt_of_ge hH_ge1 hpow_lt
    rw [alphaLift_def, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hne_top h1

/-- $\ell_\alpha(q \Vert p_S) = 1$ if and only if $q = p_S$ ($\alpha > 1$,
$\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$). -/
theorem alphaLift_eq_one_iff {α : ℝ≥0∞} (hα : 1 < α) {q pS : PMF S}
    (hsub : q.support ⊆ pS.support) :
    alphaLift α q pS = 1 ↔ q = pS := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  refine ⟨fun h1 ↦ ?_, fun hqp ↦ hqp ▸ alphaLift_self hα q⟩
  by_cases htop : α = ⊤
  · subst htop
    have hdiv : maxDiv q.toMeasure pS.toMeasure = 0 := by
      rw [maxDiv_eq_alphaLift_top hsub, h1, Real.log_one, ENNReal.ofReal_zero]
    exact PMF.toMeasure_inj.1 (maxDiv_eq_zero_iff.1 hdiv)
  · have hdiv : renyiDiv α q.toMeasure pS.toMeasure = 0 := by
      rw [renyiDiv_eq_alphaLift hα htop hsub, h1, Real.log_one, mul_zero, ENNReal.ofReal_zero]
    exact PMF.toMeasure_inj.1 ((renyiDiv_eq_zero_iff (zero_lt_one.trans hα).ne').1 hdiv)

/-- **Remark 1 ($\alpha$-lift monotonicity, `V2.tex` line 209)**: $\ell_\alpha(q \Vert p_S)$ is
non-decreasing in $\alpha \in (1, \infty]$. -/
theorem alphaLift_mono {α₁ α₂ : ℝ≥0∞} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂) {q pS : PMF S}
    (hsub : q.support ⊆ pS.support) :
    alphaLift α₁ q pS ≤ alphaLift α₂ q pS := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have h1_pos : 0 < alphaLift α₁ q pS := lt_of_lt_of_le zero_lt_one (one_le_alphaLift hα₁ hsub)
  have h2_pos : 0 < alphaLift α₂ q pS :=
    lt_of_lt_of_le zero_lt_one (one_le_alphaLift (lt_of_lt_of_le hα₁ hα) hsub)
  rw [← Real.log_le_log_iff h1_pos h2_pos]
  have hr₁ : 0 ≤ Real.log (alphaLift α₁ q pS) := Real.log_nonneg (one_le_alphaLift hα₁ hsub)
  have hr₂ : 0 ≤ Real.log (alphaLift α₂ q pS) :=
    Real.log_nonneg (one_le_alphaLift (lt_of_lt_of_le hα₁ hα) hsub)
  have hdiv_mono : (renyiDiv α₁ q.toMeasure pS.toMeasure).toReal ≤
      (renyiDiv α₂ q.toMeasure pS.toMeasure).toReal := by
    have hfin₂ : renyiDiv α₂ q.toMeasure pS.toMeasure ≠ ⊤ := by
      by_cases htop₂ : α₂ = ⊤
      · subst htop₂; rw [renyiDiv_top, maxDiv_eq_alphaLift_top hsub]; exact ENNReal.ofReal_ne_top
      · rw [renyiDiv_eq_alphaLift (lt_of_lt_of_le hα₁ hα) htop₂ hsub]; exact ENNReal.ofReal_ne_top
    exact ENNReal.toReal_mono hfin₂ (renyiDiv_mono hα)
  by_cases htop₁ : α₁ = ⊤
  · have htop₂ : α₂ = ⊤ := top_le_iff.1 (htop₁ ▸ hα)
    subst htop₁ htop₂; exact le_rfl
  · have hα₁_gt1 : 1 < α₁.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop₁).2 hα₁
    have hdiv₁ : (renyiDiv α₁ q.toMeasure pS.toMeasure).toReal =
        (α₁.toReal / (α₁.toReal - 1)) * Real.log (alphaLift α₁ q pS) := by
      rw [renyiDiv_eq_alphaLift hα₁ htop₁ hsub,
        ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (zero_lt_one.trans hα₁_gt1).le
          (sub_pos.2 hα₁_gt1).le) hr₁)]
    have hlog₁ : Real.log (alphaLift α₁ q pS) =
        (1 - α₁.toReal⁻¹) * (renyiDiv α₁ q.toMeasure pS.toMeasure).toReal := by
      rw [hdiv₁]; field_simp [(zero_lt_one.trans hα₁_gt1).ne', (sub_pos.2 hα₁_gt1).ne']
    by_cases htop₂ : α₂ = ⊤
    · subst htop₂
      have hdiv₂ : (renyiDiv ⊤ q.toMeasure pS.toMeasure).toReal =
          Real.log (alphaLift ⊤ q pS) := by
        rw [renyiDiv_top, maxDiv_eq_alphaLift_top hsub, ENNReal.toReal_ofReal hr₂]
      rw [hlog₁, ← hdiv₂]
      have hcoef : 1 - α₁.toReal⁻¹ ≤ 1 :=
        sub_le_self 1 (inv_nonneg.2 (zero_lt_one.trans hα₁_gt1).le)
      calc
        (1 - α₁.toReal⁻¹) * (renyiDiv α₁ q.toMeasure pS.toMeasure).toReal
            ≤ 1 * (renyiDiv α₁ q.toMeasure pS.toMeasure).toReal :=
          mul_le_mul_of_nonneg_right hcoef ENNReal.toReal_nonneg
        _ = (renyiDiv α₁ q.toMeasure pS.toMeasure).toReal := one_mul _
        _ ≤ (renyiDiv ⊤ q.toMeasure pS.toMeasure).toReal := hdiv_mono
    · have hα₂_gt1 : 1 < α₂.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop₂).2 (lt_of_lt_of_le hα₁ hα)
      have hdiv₂ : (renyiDiv α₂ q.toMeasure pS.toMeasure).toReal =
          (α₂.toReal / (α₂.toReal - 1)) * Real.log (alphaLift α₂ q pS) := by
        rw [renyiDiv_eq_alphaLift (lt_of_lt_of_le hα₁ hα) htop₂ hsub,
          ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (zero_lt_one.trans hα₂_gt1).le
            (sub_pos.2 hα₂_gt1).le) hr₂)]
      have hlog₂ : Real.log (alphaLift α₂ q pS) =
          (1 - α₂.toReal⁻¹) * (renyiDiv α₂ q.toMeasure pS.toMeasure).toReal := by
        rw [hdiv₂]; field_simp [(zero_lt_one.trans hα₂_gt1).ne', (sub_pos.2 hα₂_gt1).ne']
      have hle_tr : α₁.toReal ≤ α₂.toReal := (ENNReal.toReal_le_toReal htop₁ htop₂).2 hα
      have hcoef_le : 1 - α₁.toReal⁻¹ ≤ 1 - α₂.toReal⁻¹ :=
        sub_le_sub_left (inv_anti₀ (zero_lt_one.trans hα₁_gt1) hle_tr) 1
      have hcoef₂_nn : 0 ≤ 1 - α₂.toReal⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ hα₂_gt1.le)
      rw [hlog₁, hlog₂]
      exact mul_le_mul hcoef_le hdiv_mono ENNReal.toReal_nonneg hcoef₂_nn

/-- Extended-real monotonicity of `eAlphaLift` in $\alpha \in (1, \infty]$. -/
theorem eAlphaLift_mono {α₁ α₂ : ℝ≥0∞} (hα₁ : 1 < α₁) (hα : α₁ ≤ α₂) (q pS : PMF S) :
    eAlphaLift α₁ q pS ≤ eAlphaLift α₂ q pS := by
  by_cases hsub : q.support ⊆ pS.support
  · rw [← ENNReal.ofReal_toReal ((eAlphaLift_ne_top_iff hα₁).2 hsub),
      ← ENNReal.ofReal_toReal ((eAlphaLift_ne_top_iff (lt_of_lt_of_le hα₁ hα)).2 hsub)]
    exact ENNReal.ofReal_le_ofReal (alphaLift_mono hα₁ hα hsub)
  · classical
    rw [eAlphaLift_def, ite_eq_right hsub, eAlphaLift_def, ite_eq_right hsub]

/-- **Infinite-order limit of $\alpha$-lift**: $\lim_{\alpha \uparrow \infty} \ell_\alpha(q \Vert
p_S) = \ell_\infty(q \Vert p_S)$ when $\mathrm{supp}(q) \subseteq \mathrm{supp}(p_S)$. -/
theorem tendsto_alphaLift_top {q pS : PMF S} (hsub : q.support ⊆ pS.support) :
    Tendsto (fun α : ℝ≥0∞ ↦ alphaLift α q pS) (nhdsWithin ⊤ (Set.Iio ⊤))
      (nhds (alphaLift ⊤ q pS)) := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have hmax_ne_top : renyiDiv ⊤ q.toMeasure pS.toMeasure ≠ ⊤ := by
    rw [renyiDiv_top, maxDiv_eq_alphaLift_top hsub]; exact ENNReal.ofReal_ne_top
  have hdiv_tend : Tendsto (fun α : ℝ≥0∞ ↦ (renyiDiv α q.toMeasure pS.toMeasure).toReal)
      (nhdsWithin ⊤ (Set.Iio ⊤)) (nhds (Real.log (alphaLift ⊤ q pS))) := by
    have hr := (ENNReal.continuousAt_toReal hmax_ne_top).tendsto.comp
      (tendsto_renyiDiv_nhdsLT_top (μ := q.toMeasure) (ν := pS.toMeasure))
    have hlog_nn : 0 ≤ Real.log (alphaLift ⊤ q pS) :=
      Real.log_nonneg (one_le_alphaLift ENNReal.one_lt_top hsub)
    change Tendsto (fun α ↦ (renyiDiv α q.toMeasure pS.toMeasure).toReal)
      (nhdsWithin ⊤ (Set.Iio ⊤)) (nhds (renyiDiv ⊤ q.toMeasure pS.toMeasure).toReal) at hr
    rwa [renyiDiv_top, maxDiv_eq_alphaLift_top hsub, ENNReal.toReal_ofReal hlog_nn] at hr
  have htoReal_top : Tendsto ENNReal.toReal (nhdsWithin ⊤ (Set.Iio ⊤)) atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [Ioo_mem_nhdsLT (ENNReal.ofReal_lt_top : ENNReal.ofReal (max b 0) < ⊤)] with
      α ⟨hgt, hlt⟩
    exact (le_max_left b 0).trans ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
      ((ENNReal.ofReal_toReal hlt.ne).symm ▸ hgt.le))
  have hcoef : Tendsto (fun α : ℝ≥0∞ ↦ 1 - α.toReal⁻¹) (nhdsWithin ⊤ (Set.Iio ⊤)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp htoReal_top)
  have hexp_lim : Tendsto (fun α : ℝ≥0∞ ↦
      Real.exp ((1 - α.toReal⁻¹) * (renyiDiv α q.toMeasure pS.toMeasure).toReal))
      (nhdsWithin ⊤ (Set.Iio ⊤)) (nhds (alphaLift ⊤ q pS)) := by
    have hlim := Real.continuous_exp.continuousAt.tendsto.comp (hcoef.mul hdiv_tend)
    change Tendsto (fun α : ℝ≥0∞ ↦
        Real.exp ((1 - α.toReal⁻¹) * (renyiDiv α q.toMeasure pS.toMeasure).toReal))
      (nhdsWithin ⊤ (Set.Iio ⊤)) (nhds (Real.exp (1 * Real.log (alphaLift ⊤ q pS)))) at hlim
    rwa [one_mul,
      Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_alphaLift ENNReal.one_lt_top hsub))] at hlim
  refine hexp_lim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (ENNReal.one_lt_top : (1 : ℝ≥0∞) < ⊤)] with α ⟨hα₁, hα_top⟩
  have hα_gt1 : 1 < α.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hα_top.ne).2 hα₁
  have hr : 0 ≤ Real.log (alphaLift α q pS) := Real.log_nonneg (one_le_alphaLift hα₁ hsub)
  rw [renyiDiv_eq_alphaLift hα₁ hα_top.ne hsub,
    ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (zero_lt_one.trans hα_gt1).le
      (sub_pos.2 hα_gt1).le) hr),
    show (1 - α.toReal⁻¹) * (α.toReal / (α.toReal - 1) * Real.log (alphaLift α q pS)) =
      Real.log (alphaLift α q pS) by
        field_simp [(zero_lt_one.trans hα_gt1).ne', (sub_pos.2 hα_gt1).ne'],
    Real.exp_log (lt_of_lt_of_le zero_lt_one (one_le_alphaLift hα₁ hsub))]

/-- **Remark 2 (max-lift / LIP upper-bound equivalence, `V2.tex` lines 212–214)**:
at $\alpha = \infty$, $\ell_\infty(q \Vert p_S) \le e^\varepsilon$ if and only if
$q(s) \le e^\varepsilon p_S(s)$ for all $s \in \mathcal{S}$. -/
theorem alphaLift_top_le_iff {q pS : PMF S} {ε : ℝ} (hsub : q.support ⊆ pS.support) :
    alphaLift ⊤ q pS ≤ Real.exp ε ↔ ∀ s : S, (q s).toReal ≤ Real.exp ε * (pS s).toReal := by
  have hne_top : eAlphaLift ⊤ q pS ≠ ⊤ := (eAlphaLift_ne_top_iff ENNReal.one_lt_top).2 hsub
  rw [alphaLift_def, ← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos ε).le,
    ENNReal.ofReal_toReal hne_top, eAlphaLift_top_eq_sup hsub, Finset.sup_le_iff]
  refine ⟨fun h s ↦ ?_, fun h s _ ↦ ?_⟩
  · have hs := h s (Finset.mem_univ s)
    by_cases hp0 : pS s = 0
    · have hq0 : q s = 0 := (q.apply_eq_zero_iff s).2 fun hqs ↦
        (pS.mem_support_iff s).1 (hsub hqs) hp0
      simp [hq0, hp0]
    · rw [ENNReal.div_le_iff_le_mul (Or.inl hp0) (Or.inl (pS.apply_ne_top s))] at hs
      have hs' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (pS.apply_ne_top s))
        hs
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos ε).le] at hs'
  · by_cases hp0 : pS s = 0
    · have hq0 : q s = 0 := (q.apply_eq_zero_iff s).2 fun hqs ↦
        (pS.mem_support_iff s).1 (hsub hqs) hp0
      simp [hq0, hp0]
    · rw [ENNReal.div_le_iff_le_mul (Or.inl hp0) (Or.inl (pS.apply_ne_top s)),
        ← ENNReal.ofReal_toReal (q.apply_ne_top s), ← ENNReal.ofReal_toReal (pS.apply_ne_top s),
        ← ENNReal.ofReal_mul (Real.exp_pos ε).le]
      exact ENNReal.ofReal_le_ofReal (h s)

end AlphaLiftProps

/-- **Remark 2 ($S = X$ PML specialization, `V2.tex` line 214)**: when $S = X$ via the diagonal
joint law $(X, X)$ (`P_X.map (fun x ↦ (x, x))`), $P_{S|Y=y} = P_{X|Y=y}$ and $\ell_\infty$
equals the max-lift $\max_x P_{X|Y=y}(x) / P_X(x)$, i.e. the exponential of pointwise maximal
leakage. -/
theorem condSGivenY_diag_eq_condXGivenY {X Y : Type*} (P_X : PMF X) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY (P_X.map fun x ↦ (x, x)) M y ≠ 0) :
    condSGivenY (P_X.map fun x ↦ (x, x)) M y hy =
      condXGivenY (P_X.map fun x ↦ (x, x)) M y hy := by
  classical
  have hdiag_X : marginalX (P_X.map fun x ↦ (x, x)) = P_X := by
    rw [marginalX_def, PMF.map_comp, show Prod.snd ∘ (fun x : X ↦ (x, x)) = id from rfl,
      PMF.map_id]
  ext x
  rw [condSGivenY_apply, condXGivenY_apply, hdiag_X, jointSY_def, jointSXY_def, PMF.map_bind,
    PMF.bind_map]
  have hrow : (fun a : X × X ↦ ((M a.2).map fun y' ↦ (a.1, a.2, y')).map
      fun z ↦ (z.1, z.2.2)) ∘ (fun x' : X ↦ (x', x')) =
      fun x' : X ↦ (M x').map fun y' ↦ (x', y') := funext fun x' ↦ by
    dsimp only [Function.comp_def]; rw [PMF.map_comp]; rfl
  rw [hrow, ← channelJointPMF_def, channelJointPMF_apply]

/-- When $S = X$ via the diagonal coupling $(X, X)$ and $P_X$ has full support, $\ell_\infty$
at output $y$ equals $\max_{x \in \mathcal{X}} P_{X|Y=y}(x) / P_X(x)$ (Remark 2, PML form). -/
theorem alphaLift_top_diag_eq_sup {X Y : Type*} [Fintype X] [Nonempty X] (P_X : PMF X)
    (hX : ∀ x : X, P_X x ≠ 0) (M : DiscreteChannel X Y)
    (y : Y) (hy : marginalY (P_X.map fun x ↦ (x, x)) M y ≠ 0) :
    alphaLift ⊤ (condSGivenY (P_X.map fun x ↦ (x, x)) M y hy)
        (marginalS (P_X.map fun x ↦ (x, x))) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun x : X ↦ liftRatio (condXGivenY (P_X.map fun x ↦ (x, x)) M y hy) P_X x) := by
  have hdiag_S : marginalS (P_X.map fun x ↦ (x, x)) = P_X := by
    rw [marginalS_def, PMF.map_comp, show Prod.fst ∘ (fun x : X ↦ (x, x)) = id from rfl,
      PMF.map_id]
  rw [condSGivenY_diag_eq_condXGivenY P_X M y hy, hdiag_S, alphaLift_top_eq_sup' hX]

end LiftAndAlphaLift

end Papers.arxiv_2406_06990

end
