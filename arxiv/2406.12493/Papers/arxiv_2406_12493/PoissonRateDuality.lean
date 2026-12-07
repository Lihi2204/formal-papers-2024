module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetan Barbet, James MacLaurin, Moshe
   Silverstein, "Large Deviations of Piecewise-Deterministic-Markov-Processes with Application
   to Stochastic Calcium Waves", arXiv:2406.12493v1, https://arxiv.org/abs/2406.12493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12493.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# Single-Channel Poisson Rate Duality and Partition Representation

Formalization of the Cramér duality and partition variational representation for the scaled
Poisson process rate functional $\mathcal{I}$ in Section 4 of Barbet, MacLaurin, and Silverstein
(`arXiv:2406.12493v1`). Lower semicontinuity and good-rate compactness are proved in
`Papers.arxiv_2406_12493.PoissonRateGoodness`.

1. **Single-channel Poisson rate functional (`poissonRateOne`,
   `poissonRate_eq_sum_poissonRateOne`)**:
   - Decomposition of the $M$-channel rate
     $\mathcal{I}(y) = \sum_{\alpha=1}^M \mathcal{I}_1(y_\alpha)$ into independent single-channel
     rate functionals.
2. **Partition variational representation (`poissonPartitionCost`,
   `poissonPartitionCost_le_poissonRateOne`, `poissonRateOne_eq_iSup_partition`)**:
   - Jensen upper bound on every finite partition $0 = t_0 < t_1 < \dots < t_n$, and converse
     duality via superlinearity of $\ell$, Stieltjes absolute continuity, Radon–Nikodym
     differentiation, and Fatou's lemma along dyadic partitions.

## Main declarations

- `poissonRateOne`, `poissonRateOne_def`, `poissonRate_eq_sum_poissonRateOne`
- `poissonPartitionCost`, `poissonPartitionCost_def`,
  `poissonPartitionCost_le_poissonRateOne`, `poissonRateOne_eq_iSup_partition`
- `mul_linear_le_mul_poissonEntropy`

## Source correspondence

- `Large-Deviations-Calcium-Channels-Final--3.tex`
  (`arXiv:2406.12493v1`):
  - Section 4 (partition variational formula for the Poisson rate functional $\mathcal{I}$).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal BigOperators ProbabilityTheory

namespace Papers.arxiv_2406_12493

/-! ### 1. Single-Channel Poisson Rate Functional $\mathcal{I}_1$ -/

/-- Single-channel Poisson rate functional $\mathcal{I}_1(y) = \int_0^\infty \ell(\dot{y}(r))\,dr$
when $y \in \tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)$ has a locally integrable derivative
$\dot{y}$, and $\infty$ otherwise. -/
def poissonRateOne (y : MonotoneCadlagHalfLine) : ℝ≥0∞ :=
  ⨅ (ydot : ℝ → ℝ) (_ : HasLocallyIntegrableDeriv y ydot),
    ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot r))

/-- Definitional expansion of `poissonRateOne`. -/
theorem poissonRateOne_def (y : MonotoneCadlagHalfLine) :
    poissonRateOne y =
      ⨅ (ydot : ℝ → ℝ) (_ : HasLocallyIntegrableDeriv y ydot),
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot r)) := by
  let _ := y.toSkorokhod
  rw [poissonRateOne]

/-- Additive decomposition $\mathcal{I}(y) = \sum_{\alpha} \mathcal{I}_1(y_\alpha)$ of the
multi-channel Poisson rate functional into single-channel functionals. -/
theorem poissonRate_eq_sum_poissonRateOne {M : ℕ} (y : Fin M → MonotoneCadlagHalfLine) :
    poissonRate y = ∑ α : Fin M, poissonRateOne (y α) := by
  refine le_antisymm ?_ ?_
  · by_cases htop : ∃ α : Fin M, poissonRateOne (y α) = ⊤
    · obtain ⟨α₀, hα₀⟩ := htop
      have hsum_top : (⊤ : ℝ≥0∞) ≤ ∑ α : Fin M, poissonRateOne (y α) := by
        rw [← hα₀]
        exact Finset.single_le_sum (f := fun α ↦ poissonRateOne (y α))
          (fun _ _ ↦ zero_le) (Finset.mem_univ α₀)
      exact le_top.trans hsum_top
    · push Not at htop
      cases M with
      | zero =>
        have h0 : poissonRate y ≤ 0 := by
          refine (iInf₂_le (fun α : Fin 0 ↦ Fin.elim0 α) (fun α : Fin 0 ↦ Fin.elim0 α)).trans_eq ?_
          simp
        exact h0.trans (by simp)
      | succ m =>
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
        let δ : ℝ≥0 := ε / ((m + 1 : ℕ) : ℝ≥0)
        have hδ : 0 < (δ : ℝ≥0∞) := by
          rw [ENNReal.coe_pos]
          positivity
        have hex : ∀ α : Fin (m + 1), ∃ ydot : ℝ → ℝ, HasLocallyIntegrableDeriv (y α) ydot ∧
            (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot r))) <
              poissonRateOne (y α) + (δ : ℝ≥0∞) := by
          intro α
          have hlt : poissonRateOne (y α) < poissonRateOne (y α) + (δ : ℝ≥0∞) :=
            ENNReal.lt_add_right (htop α) hδ.ne'
          rw [poissonRateOne_def, iInf_lt_iff] at hlt
          obtain ⟨ydot, hlt'⟩ := hlt
          rw [iInf_lt_iff] at hlt'
          obtain ⟨hydot, hval⟩ := hlt'
          exact ⟨ydot, hydot, hval⟩
        choose ydot hydot hbound using hex
        calc poissonRate y
            ≤ ∑ α : Fin (m + 1),
                ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot α r)) :=
              iInf₂_le ydot hydot
          _ ≤ ∑ α : Fin (m + 1), (poissonRateOne (y α) + (δ : ℝ≥0∞)) :=
              Finset.sum_le_sum fun α _ ↦ (hbound α).le
          _ = (∑ α : Fin (m + 1), poissonRateOne (y α)) +
                ((m + 1 : ℕ) : ℝ≥0∞) * (δ : ℝ≥0∞) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
          _ = (∑ α : Fin (m + 1), poissonRateOne (y α)) + (ε : ℝ≥0∞) := by
              congr 1
              rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul]
              congr 1
              dsimp only [δ]
              exact mul_div_cancel₀ ε (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))
  · refine le_iInf₂ fun ydot hydot ↦ ?_
    exact Finset.sum_le_sum fun α _ ↦ iInf₂_le (ydot α) (hydot α)

/-! ### 2. Partition Variational Representation of `poissonRateOne` -/

/-- Finite-partition Riemann–Stieltjes Poisson entropy functional
$\sum_{k=0}^{n-1} (t_{k+1} - t_k)\, \ell\!\left(\frac{y(t_{k+1}) - y(t_k)}{t_{k+1} - t_k}\right)$
along a grid $0 = t_0 < t_1 < \dots < t_n$. -/
def poissonPartitionCost (y : MonotoneCadlagHalfLine) (n : ℕ) (t : Fin (n + 1) → ℝ≥0) : ℝ≥0∞ :=
  ∑ k : Fin n, ENNReal.ofReal
    (((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
      poissonEntropy ((y (t k.succ) - y (t k.castSucc)) /
        ((t k.succ : ℝ) - (t k.castSucc : ℝ))))

/-- Definitional expansion of `poissonPartitionCost`. -/
theorem poissonPartitionCost_def (y : MonotoneCadlagHalfLine) (n : ℕ) (t : Fin (n + 1) → ℝ≥0) :
    poissonPartitionCost y n t =
      ∑ k : Fin n, ENNReal.ofReal
        (((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
          poissonEntropy ((y (t k.succ) - y (t k.castSucc)) /
            ((t k.succ : ℝ) - (t k.castSucc : ℝ)))) := by
  let _ := y.toSkorokhod
  rw [poissonPartitionCost]

private lemma measurable_poissonEntropy : Measurable poissonEntropy := by
  have heq : poissonEntropy = fun a : ℝ ↦
      if a ≤ 0 then (if a = 0 then (1 : ℝ) else 0) else a * Real.log a - a + 1 :=
    funext poissonEntropy_def
  rw [heq]
  refine Measurable.ite measurableSet_Iic
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const) ?_
  exact ((measurable_id.mul (Real.measurable_log)).sub measurable_id).add measurable_const

private lemma ae_nonneg_of_hasLocallyIntegrableDeriv {y : MonotoneCadlagHalfLine} {ydot : ℝ → ℝ}
    (hydot : HasLocallyIntegrableDeriv y ydot) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → 0 ≤ ydot r := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hydot.2.1] with r hr hr_pos
  have hslope := (hr 0).tendsto_slope_zero
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n ↦ by dsimp only [seq]; positivity
  have hseq_ne : ∀ n : ℕ, seq n ≠ 0 := fun n ↦ (hseq_pos n).ne'
  have hseq_lim : Tendsto seq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hseq_ne)
  have hlim := hslope.comp hseq_lim
  refine ge_of_tendsto' hlim fun n ↦ ?_
  dsimp only [Function.comp_def, slope_def_field]
  have h0 : (0 : ℝ) ≤ r := hr_pos.le
  have h1 : (0 : ℝ) ≤ r + seq n := by linarith [hseq_pos n]
  have hdiff : (∫ s in (0 : ℝ)..(r + seq n), ydot s) - (∫ s in (0 : ℝ)..r, ydot s) =
      y (Real.toNNReal (r + seq n)) - y (Real.toNNReal r) := by
    have ha := hydot.2.2 (Real.toNNReal (r + seq n))
    have hb := hydot.2.2 (Real.toNNReal r)
    rw [Real.coe_toNNReal _ h1] at ha
    rw [Real.coe_toNNReal _ h0] at hb
    linarith
  rw [hdiff, smul_eq_mul, inv_mul_eq_div]
  have hmono : y (Real.toNNReal r) ≤ y (Real.toNNReal (r + seq n)) :=
    y.monotone (Real.toNNReal_mono (by linarith [hseq_pos n]))
  exact div_nonneg (sub_nonneg.mpr hmono) (hseq_pos n).le

/-- **Jensen upper bound**: on every finite strictly increasing partition $t_0 < \dots < t_n$,
the partition Poisson entropy cost is bounded above by $\mathcal{I}_1(y)$. -/
theorem poissonPartitionCost_le_poissonRateOne (y : MonotoneCadlagHalfLine)
    {n : ℕ} {t : Fin (n + 1) → ℝ≥0} (ht : StrictMono t) :
    poissonPartitionCost y n t ≤ poissonRateOne y := by
  refine le_iInf₂ fun ydot hydot ↦ ?_
  have hloc : LocallyIntegrable ydot volume := hydot.2.1
  have hae_nn := ae_nonneg_of_hasLocallyIntegrableDeriv hydot
  by_cases hint_all : ∀ k : Fin n,
      IntegrableOn (poissonEntropy ∘ ydot) (Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ)) volume
  · have hterm : ∀ k : Fin n,
        ENNReal.ofReal (((t k.succ : ℝ) - (t k.castSucc : ℝ)) *
          poissonEntropy ((y (t k.succ) - y (t k.castSucc)) /
            ((t k.succ : ℝ) - (t k.castSucc : ℝ)))) ≤
          ∫⁻ r in Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ),
            ENNReal.ofReal (poissonEntropy (ydot r)) := by
      intro k
      let a : ℝ := (t k.castSucc : ℝ)
      let b : ℝ := (t k.succ : ℝ)
      let Δ : ℝ := b - a
      have hab : a < b := NNReal.coe_lt_coe.mpr (ht Fin.castSucc_lt_succ)
      have hΔ : 0 < Δ := sub_pos.mpr hab
      have ha0 : 0 ≤ a := NNReal.coe_nonneg _
      have hvol_ne0 : volume (Set.Ioc a b) ≠ 0 := by
        rw [Real.volume_Ioc]
        exact (ENNReal.ofReal_pos.mpr hΔ).ne'
      have hvol_real : volume.real (Set.Ioc a b) = Δ :=
        Real.volume_real_Ioc_of_le hab.le
      have hfs : ∀ᵐ r ∂volume.restrict (Set.Ioc a b), ydot r ∈ Set.Ici (0 : ℝ) := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hae_nn] with r hr hmem
        exact hr (ha0.trans_lt hmem.1)
      have hfi : IntegrableOn ydot (Set.Ioc a b) volume :=
        ((hloc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable).1
      have hjensen := convexOn_poissonEntropy.map_set_average_le continuousOn_poissonEntropy
        isClosed_Ici hvol_ne0 measure_Ioc_lt_top.ne hfs hfi (hint_all k)
      have havg_y : (⨍ r in Set.Ioc a b, ydot r) = (y (t k.succ) - y (t k.castSucc)) / Δ := by
        rw [setAverage_eq, hvol_real, smul_eq_mul, inv_mul_eq_div]
        congr 1
        rw [← intervalIntegral.integral_of_le hab.le]
        have hint0a := (hloc.integrableOn_isCompact (isCompact_uIcc (a := 0) (b :=
          a))).intervalIntegrable
        have hintab := (hloc.integrableOn_isCompact (isCompact_uIcc (a := a) (b :=
          b))).intervalIntegrable
        have hadj := intervalIntegral.integral_add_adjacent_intervals hint0a hintab
        have hya := hydot.2.2 (t k.castSucc)
        have hyb := hydot.2.2 (t k.succ)
        change y (t k.castSucc) = y 0 + ∫ s in (0 : ℝ)..a, ydot s at hya
        change y (t k.succ) = y 0 + ∫ s in (0 : ℝ)..b, ydot s at hyb
        linarith
      have havg_ent : (⨍ r in Set.Ioc a b, poissonEntropy (ydot r)) =
          (∫ r in Set.Ioc a b, poissonEntropy (ydot r)) / Δ := by
        rw [setAverage_eq, hvol_real, smul_eq_mul, inv_mul_eq_div]
      rw [havg_y, havg_ent] at hjensen
      have hmul : Δ * poissonEntropy ((y (t k.succ) - y (t k.castSucc)) / Δ) ≤
          ∫ r in Set.Ioc a b, poissonEntropy (ydot r) := by
        have := mul_le_mul_of_nonneg_left hjensen hΔ.le
        rwa [mul_div_cancel₀ _ hΔ.ne'] at this
      have hnonneg_ent : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] fun r ↦ poissonEntropy (ydot r) := by
        filter_upwards [hfs] with r hr
        exact poissonEntropy_nonneg hr
      calc ENNReal.ofReal (Δ * poissonEntropy ((y (t k.succ) - y (t k.castSucc)) / Δ))
          ≤ ENNReal.ofReal (∫ r in Set.Ioc a b, poissonEntropy (ydot r)) :=
            ENNReal.ofReal_le_ofReal hmul
        _ = ∫⁻ r in Set.Ioc a b, ENNReal.ofReal (poissonEntropy (ydot r)) :=
            ofReal_integral_eq_lintegral_ofReal (hint_all k) hnonneg_ent
    have hdisj : Pairwise (Function.onFun Disjoint fun k : Fin n ↦
        Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ)) := by
      intro i j hij
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro r hri hrj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hle : (t i.succ : ℝ) ≤ (t j.castSucc : ℝ) :=
          NNReal.coe_le_coe.mpr (ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        linarith [hri.2, hrj.1]
      · have hle : (t j.succ : ℝ) ≤ (t i.castSucc : ℝ) :=
          NNReal.coe_le_coe.mpr (ht.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        linarith [hrj.2, hri.1]
    have hsub : (⋃ k ∈ (Finset.univ : Finset (Fin n)),
        Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ)) ⊆ Set.Ioi (0 : ℝ) := by
      intro r hr
      simp only [Finset.mem_univ, Set.mem_iUnion, exists_true_left, Set.mem_Ioc] at hr
      obtain ⟨k, h1, _⟩ := hr
      exact (NNReal.coe_nonneg (t k.castSucc)).trans_lt h1
    calc poissonPartitionCost y n t
        ≤ ∑ k : Fin n, ∫⁻ r in Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ),
            ENNReal.ofReal (poissonEntropy (ydot r)) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ∫⁻ r in ⋃ k ∈ (Finset.univ : Finset (Fin n)),
            Set.Ioc (t k.castSucc : ℝ) (t k.succ : ℝ),
            ENNReal.ofReal (poissonEntropy (ydot r)) :=
          (lintegral_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
            (fun _ _ ↦ measurableSet_Ioc) _).symm
      _ ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot r)) :=
          lintegral_mono_set hsub
  · push Not at hint_all
    obtain ⟨k₀, hnot⟩ := hint_all
    let a : ℝ := (t k₀.castSucc : ℝ)
    let b : ℝ := (t k₀.succ : ℝ)
    have ha0 : 0 ≤ a := NNReal.coe_nonneg _
    have hmeas : AEMeasurable (poissonEntropy ∘ ydot) (volume.restrict (Set.Ioc a b)) :=
      (measurable_poissonEntropy.comp hydot.1).aemeasurable
    have htop_ioc : (∫⁻ r in Set.Ioc a b, ENNReal.ofReal (poissonEntropy (ydot r))) = ⊤ := by
      by_contra hne
      apply hnot
      refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      change (∫⁻ r in Set.Ioc a b, ‖poissonEntropy (ydot r)‖ₑ) < ⊤
      have hae_eq : (fun r ↦ ‖poissonEntropy (ydot r)‖ₑ) =ᵐ[volume.restrict (Set.Ioc a b)]
          fun r ↦ ENNReal.ofReal (poissonEntropy (ydot r)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae_nn] with r hmem hr
        have hnn : 0 ≤ poissonEntropy (ydot r) := poissonEntropy_nonneg (hr (ha0.trans_lt hmem.1))
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn]
      rw [lintegral_congr_ae hae_eq]
      exact lt_top_iff_ne_top.mpr hne
    have hsub : Set.Ioc a b ⊆ Set.Ioi (0 : ℝ) := fun r hr ↦ ha0.trans_lt hr.1
    have htop_ioi : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot r))) = ⊤ :=
      top_unique (htop_ioc ▸ lintegral_mono_set hsub)
    rw [htop_ioi]
    exact le_top

private lemma linear_le_poissonEntropy {B a : ℝ} (hB : 0 < B) (ha : 0 ≤ a) :
    Real.log B * a - B ≤ poissonEntropy a := by
  rcases eq_or_lt_of_le ha with rfl | hpos
  · simp only [mul_zero, zero_sub, poissonEntropy_zero]
    linarith
  · rw [poissonEntropy_of_pos hpos]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hB hpos)
    rw [Real.log_div hB.ne' hpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
    have hcancel : a * (B / a - 1) = B - a := by
      field_simp [hpos.ne']
    linarith

/-- Superlinear lower bound $\log(B) q - B \Delta \le \Delta \ell(q / \Delta)$ for $B > 0$,
$\Delta > 0$, and $q \ge 0$. -/
theorem mul_linear_le_mul_poissonEntropy {B Δ q : ℝ} (hB : 0 < B) (hΔ : 0 < Δ) (hq : 0 ≤ q) :
    Real.log B * q - B * Δ ≤ Δ * poissonEntropy (q / Δ) := by
  have h := linear_le_poissonEntropy hB (div_nonneg hq hΔ.le)
  have hmul := mul_le_mul_of_nonneg_left h hΔ.le
  have hcancel : Δ * (Real.log B * (q / Δ) - B) = Real.log B * q - B * Δ := by
    field_simp [hΔ.ne']
  linarith

private lemma exists_disjoint_Ioc_cover_finset {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    {R : ℝ} (hR : 0 < R) (ha0 : ∀ i ∈ s, 0 ≤ a i) (haR : ∀ i ∈ s, a i ≤ R)
    (hb0 : ∀ i ∈ s, 0 ≤ b i) (hbR : ∀ i ∈ s, b i ≤ R) :
    ∃ (m : ℕ) (u : Fin (m + 1) → ℝ) (J : Finset (Fin m)),
      u 0 = 0 ∧ u (Fin.last m) = R ∧ StrictMono u ∧
      (∀ j ∈ J, ∃ i ∈ s, a i ≤ u j.castSucc ∧ u j.succ ≤ b i) ∧
      (⋃ i ∈ s, Set.Ioc (a i) (b i)) ⊆ ⋃ j ∈ J, Set.Ioc (u j.castSucc) (u j.succ) ∧
      ∑ j ∈ J, (u j.succ - u j.castSucc) ≤ ∑ i ∈ s, max (b i - a i) 0 := by
  classical
  let E : Finset ℝ := insert 0 (insert R (s.image a ∪ s.image b))
  have h0E : (0 : ℝ) ∈ E := Finset.mem_insert_self 0 _
  have hRE : R ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self R _)
  have hcard2 : 2 ≤ E.card := by
    have hsub : ({0, R} : Finset ℝ) ⊆ E := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({0, R} : Finset ℝ).card := (Finset.card_pair hR.ne).symm
      _ ≤ E.card := Finset.card_le_card hsub
  let m : ℕ := E.card - 1
  have hm : E.card = m + 1 := (Nat.sub_add_cancel (by omega)).symm
  let u : Fin (m + 1) → ℝ := fun k ↦ E.orderEmbOfFin hm k
  have hu_mono : StrictMono u := (E.orderEmbOfFin hm).strictMono
  have hu_range : Set.range u = (E : Set ℝ) := E.range_orderEmbOfFin hm
  have hu_mem : ∀ k : Fin (m + 1), u k ∈ E := fun k ↦ by
    rw [← Finset.mem_coe, ← hu_range]
    exact Set.mem_range_self k
  have hE_bounds : ∀ x ∈ E, 0 ≤ x ∧ x ≤ R := by
    intro x hx
    simp only [E, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at hx
    rcases hx with rfl | rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
    · exact ⟨le_rfl, hR.le⟩
    · exact ⟨hR.le, le_rfl⟩
    · exact ⟨ha0 i hi, haR i hi⟩
    · exact ⟨hb0 i hi, hbR i hi⟩
  have hu0 : u 0 = 0 := by
    obtain ⟨k0, hk0⟩ : (0 : ℝ) ∈ Set.range u := by rw [hu_range]; exact h0E
    exact le_antisymm (hk0 ▸ hu_mono.monotone (Fin.zero_le k0)) (hE_bounds (u 0) (hu_mem 0)).1
  have huR : u (Fin.last m) = R := by
    obtain ⟨kR, hkR⟩ : R ∈ Set.range u := by rw [hu_range]; exact hRE
    exact le_antisymm (hE_bounds (u (Fin.last m)) (hu_mem (Fin.last m))).2
      (hkR ▸ hu_mono.monotone (Fin.le_last kR))
  let J : Finset (Fin m) :=
    Finset.univ.filter fun j : Fin m ↦ ∃ i ∈ s, a i ≤ u j.castSucc ∧ u j.succ ≤ b i
  have hJ_prop : ∀ j ∈ J, ∃ i ∈ s, a i ≤ u j.castSucc ∧ u j.succ ≤ b i := fun j hj ↦
    (Finset.mem_filter.mp hj).2
  have hcov : (⋃ i ∈ s, Set.Ioc (a i) (b i)) ⊆ ⋃ j ∈ J, Set.Ioc (u j.castSucc) (u j.succ) := by
    intro x hx
    simp only [Set.mem_iUnion, exists_prop, Set.mem_Ioc] at hx ⊢
    obtain ⟨i, hi, hax, hxb⟩ := hx
    have ha_mem : a i ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)))
    have hb_mem : b i ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)))
    obtain ⟨p, hp⟩ : a i ∈ Set.range u := by rw [hu_range]; exact ha_mem
    obtain ⟨q, hq⟩ : b i ∈ Set.range u := by rw [hu_range]; exact hb_mem
    let S_lt : Finset (Fin (m + 1)) := Finset.univ.filter fun k ↦ u k < x
    have h0S : (0 : Fin (m + 1)) ∈ S_lt :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hu0]; exact (ha0 i hi).trans_lt hax⟩
    let kmax : Fin (m + 1) := S_lt.max' ⟨0, h0S⟩
    have hkmax_lt : u kmax < x := (Finset.mem_filter.mp (Finset.max'_mem S_lt ⟨0, h0S⟩)).2
    have hkmax_ne_last : kmax ≠ Fin.last m := by
      intro hlast
      rw [hlast, huR] at hkmax_lt
      linarith [hxb.trans (hbR i hi)]
    let j : Fin m := kmax.castPred hkmax_ne_last
    have hj_cast : j.castSucc = kmax := Fin.castSucc_castPred kmax hkmax_ne_last
    have hx_le_succ : x ≤ u j.succ := by
      by_contra hnot
      push Not at hnot
      have hsucc_mem : j.succ ∈ S_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      have hle := Finset.le_max' S_lt j.succ hsucc_mem
      have hlt : kmax < j.succ := by
        rw [← hj_cast]
        exact Fin.castSucc_lt_succ
      exact not_lt_of_ge hle hlt
    have hp_le : p ≤ j.castSucc := by
      have hp_lt : p < j.succ := hu_mono.lt_iff_lt.mp (by rw [hp]; exact hax.trans_le hx_le_succ)
      exact Fin.le_iff_val_le_val.mpr (Nat.lt_succ_iff.mp (Fin.lt_def.mp hp_lt))
    have hq_ge : j.succ ≤ q := by
      have hlt_q : j.castSucc < q :=
        hu_mono.lt_iff_lt.mp (by rw [hq, hj_cast]; exact hkmax_lt.trans_le hxb)
      exact Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt_q))
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hi, ?_, ?_⟩⟩, ?_, hx_le_succ⟩
    · rw [← hp]; exact hu_mono.monotone hp_le
    · rw [← hq]; exact hu_mono.monotone hq_ge
    · rw [hj_cast]; exact hkmax_lt
  have hsum_le : ∑ j ∈ J, (u j.succ - u j.castSucc) ≤ ∑ i ∈ s, max (b i - a i) 0 := by
    have hdisj : Pairwise
        (Function.onFun Disjoint fun j : Fin m ↦ Set.Ioc (u j.castSucc) (u j.succ)) := by
      intro j₁ j₂ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro r hr₁ hr₂
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : u j₁.succ ≤ u j₂.castSucc :=
          hu_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        linarith [hr₁.2, hr₂.1]
      · have hle : u j₂.succ ≤ u j₁.castSucc :=
          hu_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
        linarith [hr₂.2, hr₁.1]
    have hsub_union : (⋃ j ∈ J, Set.Ioc (u j.castSucc) (u j.succ)) ⊆
        ⋃ i ∈ s, Set.Ioc (a i) (b i) := by
      intro r hr
      simp only [Set.mem_iUnion, exists_prop, Set.mem_Ioc] at hr ⊢
      obtain ⟨j, hj, hr1, hr2⟩ := hr
      obtain ⟨i, hi, hai, hbi⟩ := hJ_prop j hj
      exact ⟨i, hi, hai.trans_lt hr1, hr2.trans hbi⟩
    have hvol_eq : volume (⋃ j ∈ J, Set.Ioc (u j.castSucc) (u j.succ)) =
        ∑ j ∈ J, ENNReal.ofReal (u j.succ - u j.castSucc) := by
      rw [measure_biUnion_finset (fun j₁ _ j₂ _ hne ↦ hdisj hne) (fun _ _ ↦ measurableSet_Ioc)]
      simp [Real.volume_Ioc]
    have hvol_rhs : volume (⋃ i ∈ s, Set.Ioc (a i) (b i)) ≤
        ∑ i ∈ s, ENNReal.ofReal (max (b i - a i) 0) := by
      calc volume (⋃ i ∈ s, Set.Ioc (a i) (b i))
          ≤ ∑ i ∈ s, volume (Set.Ioc (a i) (b i)) := measure_biUnion_finset_le s _
        _ = ∑ i ∈ s, ENNReal.ofReal (max (b i - a i) 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.volume_Ioc]
            rcases le_total (b i - a i) 0 with hle | hge
            · rw [ENNReal.ofReal_eq_zero.mpr hle, max_eq_right hle, ENNReal.ofReal_zero]
            · rw [max_eq_left hge]
    have htot := hvol_eq ▸ (measure_mono hsub_union).trans hvol_rhs
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sub_nonneg.mpr (hu_mono Fin.castSucc_lt_succ).le),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ le_max_right _ _)] at htot
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ ↦ le_max_right _ _)).mp htot
  exact ⟨m, u, J, hu0, huR, hu_mono, hJ_prop, hcov, hsum_le⟩

private lemma exists_delta_sum_sub_lt {y : MonotoneCadlagHalfLine} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      poissonPartitionCost y n t ≤ ENNReal.ofReal C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (J : Finset (Fin n)),
      t 0 = 0 → StrictMono t →
      (∑ j ∈ J, ((t j.succ : ℝ) - (t j.castSucc : ℝ))) < δ →
      (∑ j ∈ J, (y (t j.succ) - y (t j.castSucc))) < ε := by
  let B : ℝ := Real.exp (2 * (C + 1) / ε)
  have hB : 0 < B := Real.exp_pos _
  have hlogB : Real.log B = 2 * (C + 1) / ε := Real.log_exp _
  have hlogB_pos : 0 < Real.log B := by rw [hlogB]; positivity
  let δ : ℝ := 1 / B
  refine ⟨δ, by positivity, fun n t J ht0 ht hsum_dt ↦ ?_⟩
  have hcost_real : ∑ j : Fin n,
      (((t j.succ : ℝ) - (t j.castSucc : ℝ)) *
        poissonEntropy ((y (t j.succ) - y (t j.castSucc)) /
          ((t j.succ : ℝ) - (t j.castSucc : ℝ)))) ≤ C := by
    have hc := hbound n t ht0 ht
    rw [poissonPartitionCost_def, ← ENNReal.ofReal_sum_of_nonneg] at hc
    · exact (ENNReal.ofReal_le_ofReal_iff hC).mp hc
    · intro j _
      have hΔ : 0 < (t j.succ : ℝ) - (t j.castSucc : ℝ) :=
        sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht Fin.castSucc_lt_succ))
      have hq : 0 ≤ y (t j.succ) - y (t j.castSucc) :=
        sub_nonneg.mpr (y.monotone (ht Fin.castSucc_lt_succ).le)
      exact mul_nonneg hΔ.le (poissonEntropy_nonneg (div_nonneg hq hΔ.le))
  have hJ_cost : ∑ j ∈ J,
      (((t j.succ : ℝ) - (t j.castSucc : ℝ)) *
        poissonEntropy ((y (t j.succ) - y (t j.castSucc)) /
          ((t j.succ : ℝ) - (t j.castSucc : ℝ)))) ≤ C := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) fun j _ _ ↦ ?_).trans
      hcost_real
    have hΔ : 0 < (t j.succ : ℝ) - (t j.castSucc : ℝ) :=
      sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht Fin.castSucc_lt_succ))
    have hq : 0 ≤ y (t j.succ) - y (t j.castSucc) :=
      sub_nonneg.mpr (y.monotone (ht Fin.castSucc_lt_succ).le)
    exact mul_nonneg hΔ.le (poissonEntropy_nonneg (div_nonneg hq hΔ.le))
  have hlin : Real.log B * (∑ j ∈ J, (y (t j.succ) - y (t j.castSucc))) -
      B * (∑ j ∈ J, ((t j.succ : ℝ) - (t j.castSucc : ℝ))) ≤ C := by
    calc Real.log B * (∑ j ∈ J, (y (t j.succ) - y (t j.castSucc))) -
            B * (∑ j ∈ J, ((t j.succ : ℝ) - (t j.castSucc : ℝ)))
        = ∑ j ∈ J, (Real.log B * (y (t j.succ) - y (t j.castSucc)) -
            B * ((t j.succ : ℝ) - (t j.castSucc : ℝ))) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ ≤ ∑ j ∈ J, (((t j.succ : ℝ) - (t j.castSucc : ℝ)) *
            poissonEntropy ((y (t j.succ) - y (t j.castSucc)) /
              ((t j.succ : ℝ) - (t j.castSucc : ℝ)))) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hΔ : 0 < (t j.succ : ℝ) - (t j.castSucc : ℝ) :=
            sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht Fin.castSucc_lt_succ))
          have hq : 0 ≤ y (t j.succ) - y (t j.castSucc) :=
            sub_nonneg.mpr (y.monotone (ht Fin.castSucc_lt_succ).le)
          exact mul_linear_le_mul_poissonEntropy hB hΔ hq
      _ ≤ C := hJ_cost
  have hB_dt : B * (∑ j ∈ J, ((t j.succ : ℝ) - (t j.castSucc : ℝ))) < 1 := by
    calc B * (∑ j ∈ J, ((t j.succ : ℝ) - (t j.castSucc : ℝ)))
        < B * δ := mul_lt_mul_of_pos_left hsum_dt hB
      _ = 1 := by dsimp only [δ]; field_simp [hB.ne']
  have hmul_lt : Real.log B * (∑ j ∈ J, (y (t j.succ) - y (t j.castSucc))) < C + 1 := by
    linarith
  have hdiv := (lt_div_iff₀' hlogB_pos).mpr hmul_lt
  have hrhs : (C + 1) / Real.log B = ε / 2 := by
    rw [hlogB]
    field_simp [hε.ne', (show 0 < C + 1 by linarith).ne']
  linarith

private def stieltjesOfHalfLine (y : MonotoneCadlagHalfLine) : StieltjesFunction ℝ where
  toFun r := y (Real.toNNReal r)
  mono' _ _ h := y.monotone (Real.toNNReal_mono h)
  right_continuous' r := by
    have hrc := continuousWithinAt_Ioi_iff_Ici.mp
      (y.toSkorokhod.isRightContinuous (Real.toNNReal r))
    exact hrc.comp continuous_real_toNNReal.continuousAt.continuousWithinAt
      fun _ hz ↦ Real.toNNReal_mono hz

private lemma stieltjesOfHalfLine_apply_of_nonpos (y : MonotoneCadlagHalfLine) {r : ℝ}
    (hr : r ≤ 0) : stieltjesOfHalfLine y r = 0 := by
  simp [stieltjesOfHalfLine, Real.toNNReal_of_nonpos hr]

private lemma stieltjesOfHalfLine_measure_absolutelyContinuous {y : MonotoneCadlagHalfLine}
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      poissonPartitionCost y n t ≤ ENNReal.ofReal C) :
    (stieltjesOfHalfLine y).measure ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun E hE_meas hE_vol ↦ ?_
  have hE_eq : E = (E ∩ Set.Iic 0) ∪ ⋃ N : ℕ, (E ∩ Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ)) := by
    ext r
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_iUnion, Set.mem_Ioc]
    constructor
    · intro hr
      rcases le_or_gt r 0 with hle | hgt
      · exact Or.inl ⟨hr, hle⟩
      · obtain ⟨N, hN⟩ := exists_nat_gt r
        exact Or.inr ⟨N, hr, hgt, hN.le.trans (by exact_mod_cast Nat.le_succ N)⟩
    · rintro (⟨hr, _⟩ | ⟨_, hr, _, _⟩) <;> exact hr
  rw [hE_eq]
  apply measure_union_null
  · have hsub : E ∩ Set.Iic 0 ⊆ ⋃ K : ℕ, Set.Ioc (-((K + 1 : ℕ) : ℝ)) 0 := by
      rintro r ⟨_, hr0⟩
      obtain ⟨K, hK⟩ := exists_nat_gt (-r)
      refine Set.mem_iUnion.mpr ⟨K, ?_, hr0⟩
      have : -((K + 1 : ℕ) : ℝ) < r := by push_cast; linarith
      exact this
    apply measure_mono_null hsub
    apply measure_iUnion_null
    intro K
    rw [StieltjesFunction.measure_Ioc,
      stieltjesOfHalfLine_apply_of_nonpos y le_rfl,
      stieltjesOfHalfLine_apply_of_nonpos y (neg_nonpos.mpr (by positivity)),
      sub_self, ENNReal.ofReal_zero]
  · apply measure_iUnion_null
    intro N
    let R : ℝ := ((N + 1 : ℕ) : ℝ)
    have hR : 0 < R := by dsimp only [R]; positivity
    let A : Set ℝ := E ∩ Set.Ioc 0 R
    have hA_vol : volume A = 0 := measure_mono_null Set.inter_subset_left hE_vol
    rw [← nonpos_iff_eq_zero]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    rw [zero_add]
    have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    obtain ⟨δ, hδ, hdelta⟩ := exists_delta_sum_sub_lt hC hbound hε_pos
    have hvol_lt : volume A < ENNReal.ofReal (δ / 2) := by
      rw [hA_vol]
      exact ENNReal.ofReal_pos.mpr (half_pos hδ)
    have hcar : (inferInstance : MeasurableSpace ℝ) ≤ StieltjesFunction.id.outer.caratheodory := by
      borelize ℝ
      exact StieltjesFunction.id.borel_le_measurable
    have hvol_eq : (volume : Measure ℝ) = StieltjesFunction.id.outer.toMeasure hcar := by
      refine Measure.ext_of_Ioc volume (StieltjesFunction.id.outer.toMeasure hcar) fun a b _ ↦ ?_
      rw [toMeasure_apply _ _ measurableSet_Ioc, Real.volume_Ioc,
        StieltjesFunction.outer_Ioc]
      rfl
    have hA_meas : MeasurableSet A := hE_meas.inter measurableSet_Ioc
    rw [hvol_eq, toMeasure_apply _ _ hA_meas] at hvol_lt
    change OuterMeasure.ofFunction StieltjesFunction.id.length StieltjesFunction.id.length_empty A <
      ENNReal.ofReal (δ / 2) at hvol_lt
    rw [OuterMeasure.ofFunction_apply] at hvol_lt
    obtain ⟨t, ht_sum⟩ := iInf_lt_iff.mp hvol_lt
    obtain ⟨ht_cov, ht_sum⟩ := iInf_lt_iff.mp ht_sum
    have hex_ab : ∀ k : ℕ, ∃ ab : ℝ × ℝ, t k ⊆ Set.Ioc ab.1 ab.2 ∧
        ENNReal.ofReal (ab.2 - ab.1) <
          StieltjesFunction.id.length (t k) + ENNReal.ofReal (δ / 2 ^ (k + 2)) := by
      intro k
      have hlen_lt : StieltjesFunction.id.length (t k) <
          StieltjesFunction.id.length (t k) + ENNReal.ofReal (δ / 2 ^ (k + 2)) :=
        ENNReal.lt_add_right
          ((le_tsum (fun n ↦ StieltjesFunction.id.length (t n)) k).trans_lt
            (ht_sum.trans ENNReal.ofReal_lt_top)).ne
          (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      rw [StieltjesFunction.length_eq] at hlen_lt
      obtain ⟨a, hlen_lt⟩ := iInf_lt_iff.mp hlen_lt
      obtain ⟨b, hlen_lt⟩ := iInf_lt_iff.mp hlen_lt
      obtain ⟨hsub_k, hval_k⟩ := iInf_lt_iff.mp hlen_lt
      have hsub_k' : t k ⊆ Set.Ioc a b := fun x hx ↦ hsub_k ⟨hx, not_isBot x⟩
      rw [← StieltjesFunction.length_eq] at hval_k
      exact ⟨(a, b), hsub_k', by simpa [StieltjesFunction.id_apply] using hval_k⟩
    choose ab hab_sub hab_len using hex_ab
    let a' : ℕ → ℝ := fun k ↦ max 0 (min R (ab k).1)
    let b' : ℕ → ℝ := fun k ↦ max 0 (min R (ab k).2)
    have hA_cov' : A ⊆ ⋃ k : ℕ, Set.Ioc (a' k) (b' k) := by
      intro r hr
      have hr_ioc : r ∈ Set.Ioc 0 R := hr.2
      obtain ⟨k, htk⟩ := Set.mem_iUnion.mp (ht_cov hr)
      have hr_ab := hab_sub k htk
      refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
      · dsimp only [a']
        exact max_lt hr_ioc.1 (min_lt_of_right_lt hr_ab.1)
      · dsimp only [b']
        exact le_max_of_le_right (le_min hr_ioc.2 hr_ab.2)
    have hprefix : ∀ K : ℕ,
        (stieltjesOfHalfLine y).measure (⋃ k ∈ Finset.range K, Set.Ioc (a' k) (b' k)) ≤
          (ε : ℝ≥0∞) := by
      intro K
      let S_pos : Finset ℕ := (Finset.range K).filter fun k ↦ a' k < b' k
      have hunion_eq : (⋃ k ∈ Finset.range K, Set.Ioc (a' k) (b' k)) =
          ⋃ k ∈ S_pos, Set.Ioc (a' k) (b' k) := by
        ext r
        simp only [S_pos, Finset.mem_filter, Set.mem_iUnion, exists_prop, Set.mem_Ioc]
        constructor
        · rintro ⟨k, hk, h1, h2⟩
          exact ⟨k, ⟨hk, h1.trans_le h2⟩, h1, h2⟩
        · rintro ⟨k, ⟨hk, _⟩, h1, h2⟩
          exact ⟨k, hk, h1, h2⟩
      rw [hunion_eq]
      obtain ⟨m, u, J, hu0, _, hu_mono, _, hcov_J, hsum_J⟩ :=
        exists_disjoint_Ioc_cover_finset S_pos a' b' hR
          (fun k _ ↦ le_max_left 0 _)
          (fun k _ ↦ max_le hR.le (min_le_left R _))
          (fun k _ ↦ le_max_left 0 _)
          (fun k _ ↦ max_le hR.le (min_le_left R _))
      have hu_nn : ∀ i : Fin (m + 1), 0 ≤ u i := fun i ↦
        hu0 ▸ hu_mono.monotone (Fin.zero_le i)
      let u_nn : Fin (m + 1) → ℝ≥0 := fun i ↦ Real.toNNReal (u i)
      have hu_nn_coe : ∀ i : Fin (m + 1), (u_nn i : ℝ) = u i := fun i ↦
        Real.coe_toNNReal (u i) (hu_nn i)
      have hu_nn_0 : u_nn 0 = 0 := by ext; simp [hu_nn_coe, hu0]
      have hu_nn_mono : StrictMono u_nn := fun i₁ i₂ hlt ↦ by
        rw [← NNReal.coe_lt_coe, hu_nn_coe, hu_nn_coe]
        exact hu_mono hlt
      have hsum_J_lt_δ : ∑ j ∈ J, ((u_nn j.succ : ℝ) - (u_nn j.castSucc : ℝ)) < δ := by
        have hlen_prefix : ∑ k ∈ S_pos, max (b' k - a' k) 0 < δ := by
          have hle_enn : ENNReal.ofReal (∑ k ∈ S_pos, max (b' k - a' k) 0) < ENNReal.ofReal δ := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ le_max_right _ _)]
            have hterm_eq : (fun k : ℕ ↦ δ / 2 ^ (k + 2)) =
                fun k : ℕ ↦ (δ / 4) * ((1 / 2 : ℝ) ^ k) := by
              ext k
              rw [pow_add, one_div, inv_pow]
              ring
            have hgeom_summ : Summable (fun k : ℕ ↦ δ / 2 ^ (k + 2)) := by
              rw [hterm_eq]
              exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
            have hgeom_enn : (∑' k : ℕ, ENNReal.ofReal (δ / 2 ^ (k + 2))) =
                ENNReal.ofReal (δ / 2) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom_summ]
              congr 1
              rw [hterm_eq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
              ring
            calc ∑ k ∈ S_pos, ENNReal.ofReal (max (b' k - a' k) 0)
                ≤ ∑ k ∈ S_pos, ENNReal.ofReal ((ab k).2 - (ab k).1) := by
                  refine Finset.sum_le_sum fun k hk ↦ ENNReal.ofReal_le_ofReal ?_
                  have hlt_k : a' k < b' k := (Finset.mem_filter.mp hk).2
                  rw [max_eq_left (sub_nonneg.mpr hlt_k.le)]
                  have hb'_le_R : b' k ≤ R := max_le hR.le (min_le_left R _)
                  have ha'_lt_R : a' k < R := hlt_k.trans_le hb'_le_R
                  have hmin_lt_R : min R (ab k).1 < R :=
                    (le_max_right 0 (min R (ab k).1)).trans_lt ha'_lt_R
                  have hab1_lt_R : (ab k).1 < R := by
                    by_contra hge
                    push Not at hge
                    rw [min_eq_left hge] at hmin_lt_R
                    exact lt_irrefl R hmin_lt_R
                  have h1 : (ab k).1 ≤ a' k := by
                    dsimp only [a']
                    rw [min_eq_right hab1_lt_R.le]
                    exact le_max_right 0 _
                  have hb'_pos : 0 < b' k := (le_max_left 0 _).trans_lt hlt_k
                  have h2 : b' k ≤ (ab k).2 := by
                    dsimp only [b'] at hb'_pos ⊢
                    have hmin_pos : 0 < min R (ab k).2 := by
                      by_contra hle
                      push Not at hle
                      rw [max_eq_left hle] at hb'_pos
                      exact lt_irrefl 0 hb'_pos
                    rw [max_eq_right hmin_pos.le]
                    exact min_le_right R _
                  linarith
              _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal ((ab k).2 - (ab k).1) :=
                  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
              _ ≤ ∑ k ∈ Finset.range K,
                    (StieltjesFunction.id.length (t k) + ENNReal.ofReal (δ / 2 ^ (k + 2))) :=
                  Finset.sum_le_sum fun k _ ↦ (hab_len k).le
              _ = (∑ k ∈ Finset.range K, StieltjesFunction.id.length (t k)) +
                    ∑ k ∈ Finset.range K, ENNReal.ofReal (δ / 2 ^ (k + 2)) :=
                  Finset.sum_add_distrib
              _ ≤ (∑' k : ℕ, StieltjesFunction.id.length (t k)) +
                    ∑' k : ℕ, ENNReal.ofReal (δ / 2 ^ (k + 2)) :=
                  add_le_add (sum_le_tsum _) (sum_le_tsum _)
              _ < ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
                  rw [hgeom_enn]
                  exact ENNReal.add_lt_add_right ENNReal.ofReal_ne_top ht_sum
              _ = ENNReal.ofReal δ := by
                  rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]
          exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hle_enn
        have heq_sum : ∑ j ∈ J, ((u_nn j.succ : ℝ) - (u_nn j.castSucc : ℝ)) =
            ∑ j ∈ J, (u j.succ - u j.castSucc) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hu_nn_coe, hu_nn_coe]
        rw [heq_sum]
        exact hsum_J.trans_lt hlen_prefix
      have hy_sum_lt := hdelta m u_nn J hu_nn_0 hu_nn_mono hsum_J_lt_δ
      calc (stieltjesOfHalfLine y).measure (⋃ k ∈ S_pos, Set.Ioc (a' k) (b' k))
          ≤ (stieltjesOfHalfLine y).measure (⋃ j ∈ J, Set.Ioc (u j.castSucc) (u j.succ)) :=
            measure_mono hcov_J
        _ ≤ ∑ j ∈ J, (stieltjesOfHalfLine y).measure (Set.Ioc (u j.castSucc) (u j.succ)) :=
            measure_biUnion_finset_le J _
        _ = ∑ j ∈ J, ENNReal.ofReal (y (u_nn j.succ) - y (u_nn j.castSucc)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [StieltjesFunction.measure_Ioc]
            rfl
        _ = ENNReal.ofReal (∑ j ∈ J, (y (u_nn j.succ) - y (u_nn j.castSucc))) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
              sub_nonneg.mpr (y.monotone (hu_nn_mono Fin.castSucc_lt_succ).le)).symm
        _ ≤ ENNReal.ofReal (ε : ℝ) := ENNReal.ofReal_le_ofReal hy_sum_lt.le
        _ = (ε : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have htend : Tendsto
        (fun K : ℕ ↦ (stieltjesOfHalfLine y).measure (⋃ k ∈ Finset.range K, Set.Ioc (a' k) (b' k)))
        atTop
        (𝓝 ((stieltjesOfHalfLine y).measure (⋃ k : ℕ, Set.Ioc (a' k) (b' k)))) := by
      have hunion_nat : (⋃ k : ℕ, Set.Ioc (a' k) (b' k)) =
          ⋃ K : ℕ, (⋃ k ∈ Finset.range K, Set.Ioc (a' k) (b' k)) := by
        ext r
        simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]
        exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, k, Nat.lt_succ_self k, hk⟩, fun ⟨_, k, _, hk⟩ ↦ ⟨k, hk⟩⟩
      rw [hunion_nat]
      exact tendsto_measure_iUnion_atTop fun _ _ hle ↦
        Set.biUnion_mono (Finset.range_mono hle) fun _ _ ↦ Set.Subset.rfl
    exact (measure_mono hA_cov').trans (le_of_tendsto' htend hprefix)

private lemma hasLocallyIntegrableDeriv_rnDeriv {y : MonotoneCadlagHalfLine}
    (hac : (stieltjesOfHalfLine y).measure ≪ volume) :
    HasLocallyIntegrableDeriv y
      (fun r : ℝ ↦ ((stieltjesOfHalfLine y).measure.rnDeriv volume r).toReal) := by
  let μ : Measure ℝ := (stieltjesOfHalfLine y).measure
  let ydot : ℝ → ℝ := fun r ↦ (μ.rnDeriv volume r).toReal
  have hmeas : Measurable ydot := (Measure.measurable_rnDeriv μ volume).ennreal_toReal
  have hwd : volume.withDensity (μ.rnDeriv volume) = μ :=
    Measure.withDensity_rnDeriv_eq μ volume hac
  have hint_ioc : ∀ a b : ℝ, IntegrableOn ydot (Set.Ioc a b) volume := by
    intro a b
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    change (∫⁻ r in Set.Ioc a b, ‖ydot r‖ₑ) < ⊤
    have hae : (fun r ↦ ‖ydot r‖ₑ) =ᵐ[volume.restrict (Set.Ioc a b)]
        fun r ↦ ENNReal.ofReal (ydot r) := by
      refine Eventually.of_forall fun r ↦ ?_
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [lintegral_congr_ae hae]
    calc (∫⁻ r in Set.Ioc a b, ENNReal.ofReal (ydot r))
        ≤ ∫⁻ r in Set.Ioc a b, μ.rnDeriv volume r :=
          lintegral_mono fun r ↦ ENNReal.ofReal_toReal_le
      _ = volume.withDensity (μ.rnDeriv volume) (Set.Ioc a b) :=
          (withDensity_apply (μ.rnDeriv volume) measurableSet_Ioc).symm
      _ = μ (Set.Ioc a b) := by rw [hwd]
      _ = ENNReal.ofReal (stieltjesOfHalfLine y b - stieltjesOfHalfLine y a) :=
          StieltjesFunction.measure_Ioc _ a b
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hloc : LocallyIntegrable ydot volume := by
    intro x
    refine ⟨Set.Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith), hint_ioc _ _⟩
  refine ⟨hmeas, hloc, fun t ↦ ?_⟩
  rw [y.map_zero, zero_add, intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have h_ofReal_eq : ENNReal.ofReal (∫ s in Set.Ioc (0 : ℝ) (t : ℝ), ydot s) =
      ENNReal.ofReal (y t) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hint_ioc 0 (t : ℝ))
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
    have hae_rn : (fun s ↦ ENNReal.ofReal (ydot s)) =ᵐ[volume] μ.rnDeriv volume := by
      filter_upwards [Measure.rnDeriv_lt_top μ volume] with s hs
      exact ENNReal.ofReal_toReal hs.ne
    rw [lintegral_congr_ae hae_rn.restrict,
      ← withDensity_apply (μ.rnDeriv volume) measurableSet_Ioc, hwd,
      StieltjesFunction.measure_Ioc]
    simp [stieltjesOfHalfLine]
  have hint_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), ydot s :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ ENNReal.toReal_nonneg
  exact ((ENNReal.ofReal_eq_ofReal_iff hint_nn (y.nonneg t)).mp h_ofReal_eq).symm

private lemma tendsto_slope_straddle {F : ℝ → ℝ} {f' r : ℝ} (hF : HasDerivAt F f' r)
    {a b : ℕ → ℝ} (ha_le : ∀ n, a n ≤ r) (hb_gt : ∀ n, r < b n)
    (ha_lim : Tendsto a atTop (𝓝 r)) (hb_lim : Tendsto b atTop (𝓝 r)) :
    Tendsto (fun n ↦ (F (b n) - F (a n)) / (b n - a n)) atTop (𝓝 f') := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hslope := Metric.tendsto_nhds.mp hF.tendsto_slope_zero ε hε
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ, hδ, hball⟩ := hslope
  have ha_close := Metric.tendsto_nhds.mp ha_lim δ hδ
  have hb_close := Metric.tendsto_nhds.mp hb_lim δ hδ
  filter_upwards [ha_close, hb_close] with n ha_d hb_d
  have hba_pos : 0 < b n - a n := sub_pos.mpr ((ha_le n).trans_lt (hb_gt n))
  have hbr_pos : 0 < b n - r := sub_pos.mpr (hb_gt n)
  have hb_slope : dist ((b n - r)⁻¹ • (F (b n) - F r)) f' < ε := by
    have h := hball (by simpa [Real.dist_eq] using hb_d) (sub_ne_zero.mpr (hb_gt n).ne')
    rwa [add_sub_cancel] at h
  rw [smul_eq_mul, inv_mul_eq_div, Real.dist_eq] at hb_slope
  rcases eq_or_lt_of_le (ha_le n) with ha_eq | ha_lt
  · rw [ha_eq]
    exact hb_slope
  · have hra_pos : 0 < r - a n := sub_pos.mpr ha_lt
    have ha_slope : dist ((a n - r)⁻¹ • (F (a n) - F r)) f' < ε := by
      have h := hball (by simpa [Real.dist_eq] using ha_d) (sub_ne_zero.mpr ha_lt.ne)
      rwa [add_sub_cancel] at h
    rw [smul_eq_mul, inv_mul_eq_div, Real.dist_eq] at ha_slope
    have ha_slope' : |(F r - F (a n)) / (r - a n) - f'| < ε := by
      have : (F (a n) - F r) / (a n - r) = (F r - F (a n)) / (r - a n) := by
        rw [← neg_sub (F r) (F (a n)), ← neg_sub r (a n), neg_div_neg_eq]
      rwa [this] at ha_slope
    let w₁ : ℝ := (b n - r) / (b n - a n)
    let w₂ : ℝ := (r - a n) / (b n - a n)
    have hw₁ : 0 ≤ w₁ := div_nonneg hbr_pos.le hba_pos.le
    have hw₂ : 0 ≤ w₂ := div_nonneg hra_pos.le hba_pos.le
    have hw_sum : w₁ + w₂ = 1 := by
      dsimp only [w₁, w₂]
      rw [← add_div, sub_add_sub_cancel, div_self hba_pos.ne']
    have hcomb : (F (b n) - F (a n)) / (b n - a n) - f' =
        w₁ * ((F (b n) - F r) / (b n - r) - f') +
          w₂ * ((F r - F (a n)) / (r - a n) - f') := by
      dsimp only [w₁, w₂]
      have h1 : (b n - r) / (b n - a n) * ((F (b n) - F r) / (b n - r)) =
          (F (b n) - F r) / (b n - a n) := by
        field_simp [hba_pos.ne', hbr_pos.ne']
      have h2 : (r - a n) / (b n - a n) * ((F r - F (a n)) / (r - a n)) =
          (F r - F (a n)) / (b n - a n) := by
        field_simp [hba_pos.ne', hra_pos.ne']
      calc (F (b n) - F (a n)) / (b n - a n) - f'
          = ((F (b n) - F r) / (b n - a n) + (F r - F (a n)) / (b n - a n)) -
              ((b n - r) / (b n - a n) + (r - a n) / (b n - a n)) * f' := by
            rw [← add_div, sub_add_sub_cancel, ← add_div, sub_add_sub_cancel,
              div_self hba_pos.ne', one_mul]
        _ = (b n - r) / (b n - a n) * ((F (b n) - F r) / (b n - r) - f') +
              (r - a n) / (b n - a n) * ((F r - F (a n)) / (r - a n) - f') := by
            rw [mul_sub, mul_sub, h1, h2]
            ring
    rw [Real.dist_eq, hcomb]
    calc |w₁ * ((F (b n) - F r) / (b n - r) - f') + w₂ * ((F r - F (a n)) / (r - a n) - f')|
        ≤ |w₁ * ((F (b n) - F r) / (b n - r) - f')| +
            |w₂ * ((F r - F (a n)) / (r - a n) - f')| := abs_add_le _ _
      _ = w₁ * |(F (b n) - F r) / (b n - r) - f'| +
            w₂ * |(F r - F (a n)) / (r - a n) - f'| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw₁, abs_of_nonneg hw₂]
      _ < w₁ * ε + w₂ * ε := by
          have hlt1 : w₁ * |(F (b n) - F r) / (b n - r) - f'| < w₁ * ε :=
            mul_lt_mul_of_pos_left hb_slope (div_pos hbr_pos hba_pos)
          have hle2 : w₂ * |(F r - F (a n)) / (r - a n) - f'| ≤ w₂ * ε :=
            mul_le_mul_of_nonneg_left ha_slope'.le hw₂
          linarith
      _ = ε := by rw [← add_mul, hw_sum, one_mul]

private lemma lintegral_poissonEntropy_le_of_partition_bound {y : MonotoneCadlagHalfLine}
    {ydot : ℝ → ℝ} (hydot : HasLocallyIntegrableDeriv y ydot) {S : ℝ≥0∞}
    (hS : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
      poissonPartitionCost y n t ≤ S) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot r))) ≤ S := by
  let dyadStep : ℕ → ℝ := fun N ↦ 1 / (2 : ℝ) ^ (N + 1)
  have hstep_pos : ∀ N : ℕ, 0 < dyadStep N := fun N ↦ by dsimp only [dyadStep]; positivity
  let dyadPt : ℕ → ℕ → ℝ≥0 := fun N k ↦
    ⟨(k : ℝ) * dyadStep N, mul_nonneg (Nat.cast_nonneg k) (hstep_pos N).le⟩
  let g : ℕ → ℝ → ℝ≥0∞ := fun N r ↦
    if 0 < r ∧ r < ((N + 1 : ℕ) : ℝ) then
      let k : ℕ := ⌊r * (2 : ℝ) ^ (N + 1)⌋₊
      ENNReal.ofReal (poissonEntropy ((y (dyadPt N (k + 1)) - y (dyadPt N k)) / dyadStep N))
    else 0
  have hg_meas : ∀ N : ℕ, Measurable (g N) := by
    intro N
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    let c : ℕ → ℝ≥0∞ := fun k ↦
      ENNReal.ofReal (poissonEntropy ((y (dyadPt N (k + 1)) - y (dyadPt N k)) / dyadStep N))
    have hcomp : (fun r : ℝ ↦ c ⌊r * (2 : ℝ) ^ (N + 1)⌋₊) =
        c ∘ fun r ↦ ⌊r * (2 : ℝ) ^ (N + 1)⌋₊ := rfl
    rw [hcomp]
    exact Measurable.comp measurable_from_nat
      (Measurable.nat_floor (measurable_id.mul measurable_const))
  have hg_int : ∀ N : ℕ, (∫⁻ r in Set.Ioi (0 : ℝ), g N r) ≤ S := by
    intro N
    let nN : ℕ := (N + 1) * 2 ^ (N + 1)
    have hnN_pos : 0 < nN := Nat.mul_pos (Nat.succ_pos N) (pow_pos (by norm_num) _)
    let tN : Fin (nN + 1) → ℝ≥0 := fun i ↦ dyadPt N i
    have htN0 : tN 0 = 0 := by ext; change ((0 : ℕ) : ℝ) * dyadStep N = 0; simp
    have htN_mono : StrictMono tN := fun i j hij ↦ by
      rw [← NNReal.coe_lt_coe]
      dsimp only [tN, dyadPt]
      exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) (hstep_pos N)
    have htN_last : (tN (Fin.last nN) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      change ((nN : ℕ) : ℝ) * dyadStep N = ((N + 1 : ℕ) : ℝ)
      dsimp only [nN, dyadStep]
      push_cast
      field_simp [(show (0 : ℝ) < (2 : ℝ) ^ (N + 1) by positivity).ne']
    have hunion_eq : Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) =
        ⋃ i ∈ (Finset.univ : Finset (Fin nN)),
          Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ) := by
      ext r
      simp only [Set.mem_Ioc, Finset.mem_univ, Set.mem_iUnion, exists_true_left]
      constructor
      · rintro ⟨hr0, hrN⟩
        let S_ge : Finset (Fin (nN + 1)) := Finset.univ.filter fun j ↦ r ≤ (tN j : ℝ)
        have hlast_mem : Fin.last nN ∈ S_ge :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, htN_last ▸ hrN⟩
        let jmin : Fin (nN + 1) := S_ge.min' ⟨Fin.last nN, hlast_mem⟩
        have hjmin_ge : r ≤ (tN jmin : ℝ) :=
          (Finset.mem_filter.mp (Finset.min'_mem S_ge ⟨Fin.last nN, hlast_mem⟩)).2
        have hjmin_ne0 : jmin ≠ 0 := by
          intro h0
          rw [h0, htN0, NNReal.coe_zero] at hjmin_ge
          linarith
        let i : Fin nN := jmin.pred hjmin_ne0
        have hi_succ : i.succ = jmin := Fin.succ_pred jmin hjmin_ne0
        have hi_cast_lt : (tN i.castSucc : ℝ) < r := by
          by_contra hnot
          push Not at hnot
          have hmem : i.castSucc ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
          have hle := Finset.min'_le S_ge i.castSucc hmem
          have hlt : i.castSucc < jmin := by
            rw [← hi_succ]
            exact Fin.castSucc_lt_succ
          exact not_lt_of_ge hle hlt
        exact ⟨i, hi_cast_lt, hi_succ ▸ hjmin_ge⟩
      · rintro ⟨i, hr1, hr2⟩
        exact ⟨(NNReal.coe_nonneg _).trans_lt hr1,
          hr2.trans (htN_last ▸ NNReal.coe_le_coe.mpr (htN_mono.monotone (Fin.le_last i.succ)))⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun i : Fin nN ↦
        Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ)) := by
      intro i j hij
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro r hri hrj
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · have hle : (tN i.succ : ℝ) ≤ (tN j.castSucc : ℝ) :=
          NNReal.coe_le_coe.mpr (htN_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        linarith [hri.2, hrj.1]
      · have hle : (tN j.succ : ℝ) ≤ (tN i.castSucc : ℝ) :=
          NNReal.coe_le_coe.mpr (htN_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
        linarith [hrj.2, hri.1]
    have hioi_eq : (∫⁻ r in Set.Ioi (0 : ℝ), g N r) =
        ∫⁻ r in Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ), g N r := by
      have hsub : Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ) ⊆ Set.Ioi (0 : ℝ) :=
        Set.Ioc_subset_Ioi_self
      symm
      rw [← Set.inter_eq_left.mpr hsub, ← setLIntegral_indicator measurableSet_Ioc]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr0 ↦ ?_
      by_cases hmem : r ∈ Set.Ioc (0 : ℝ) ((N + 1 : ℕ) : ℝ)
      · exact Set.indicator_of_mem hmem _
      · simp only [Set.indicator_of_notMem hmem, g]
        symm
        rw [ite_eq_right_iff]
        rintro ⟨_, hlt⟩
        exact (hmem ⟨hr0, hlt.le⟩).elim
    have hpiece : ∀ i : Fin nN,
        (∫⁻ r in Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ), g N r) =
          ENNReal.ofReal (((tN i.succ : ℝ) - (tN i.castSucc : ℝ)) *
            poissonEntropy ((y (tN i.succ) - y (tN i.castSucc)) /
              ((tN i.succ : ℝ) - (tN i.castSucc : ℝ)))) := by
      intro i
      have hae_ioo : ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ)),
          g N r = ENNReal.ofReal (poissonEntropy
            ((y (tN i.succ) - y (tN i.castSucc)) / dyadStep N)) := by
        have hne : ∀ᵐ r : ℝ, r ≠ (tN i.succ : ℝ) := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [hne] with r hr_ne hmem
        have hr_lt_succ : r < (tN i.succ : ℝ) := lt_of_le_of_ne hmem.2 hr_ne
        have hr_pos : 0 < r := (NNReal.coe_nonneg _).trans_lt hmem.1
        have hr_lt_N : r < ((N + 1 : ℕ) : ℝ) :=
          hr_lt_succ.trans_le (htN_last ▸ NNReal.coe_le_coe.mpr (htN_mono.monotone (Fin.le_last _)))
        have hfloor : ⌊r * (2 : ℝ) ^ (N + 1)⌋₊ = (i : ℕ) := by
          rw [Nat.floor_eq_iff (by positivity)]
          have hpow : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
          constructor
          · have h1 : (tN i.castSucc : ℝ) * (2 : ℝ) ^ (N + 1) ≤ r * (2 : ℝ) ^ (N + 1) :=
              mul_le_mul_of_nonneg_right hmem.1.le hpow.le
            have h2 : (tN i.castSucc : ℝ) * (2 : ℝ) ^ (N + 1) = (i : ℝ) := by
              change ((i.castSucc : ℕ) : ℝ) * dyadStep N * (2 : ℝ) ^ (N + 1) = (i : ℝ)
              simp only [dyadStep, Fin.val_castSucc]
              field_simp [hpow.ne']
            linarith
          · have h1 : r * (2 : ℝ) ^ (N + 1) < (tN i.succ : ℝ) * (2 : ℝ) ^ (N + 1) :=
              mul_lt_mul_of_pos_right hr_lt_succ hpow
            have h2 : (tN i.succ : ℝ) * (2 : ℝ) ^ (N + 1) = ((i : ℕ) + 1 : ℝ) := by
              change ((i.succ : ℕ) : ℝ) * dyadStep N * (2 : ℝ) ^ (N + 1) = ((i : ℕ) + 1 : ℝ)
              simp only [dyadStep, Fin.val_succ]
              push_cast
              field_simp [hpow.ne']
            linarith
        have hpt0 : dyadPt N (i : ℕ) = tN i.castSucc := rfl
        have hpt1 : dyadPt N ((i : ℕ) + 1) = tN i.succ := rfl
        simp only [g, hr_pos, hr_lt_N, and_self, ↓reduceIte, hfloor, hpt0, hpt1]
      rw [lintegral_congr_ae hae_ioo, lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioc]
      have hdiff_eq : (tN i.succ : ℝ) - (tN i.castSucc : ℝ) = dyadStep N := by
        change ((i.succ : ℕ) : ℝ) * dyadStep N - ((i.castSucc : ℕ) : ℝ) * dyadStep N = dyadStep N
        simp only [Fin.val_succ, Fin.val_castSucc]
        push_cast
        ring
      rw [hdiff_eq, mul_comm, ← ENNReal.ofReal_mul (hstep_pos N).le]
    calc (∫⁻ r in Set.Ioi (0 : ℝ), g N r)
        = ∫⁻ r in ⋃ i ∈ (Finset.univ : Finset (Fin nN)),
            Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ), g N r := by
          rw [hioi_eq, hunion_eq]
      _ = ∑ i ∈ (Finset.univ : Finset (Fin nN)),
            ∫⁻ r in Set.Ioc (tN i.castSucc : ℝ) (tN i.succ : ℝ), g N r :=
          lintegral_biUnion_finset (fun i _ j _ hij ↦ hdisj hij)
            (fun _ _ ↦ measurableSet_Ioc) _
      _ = poissonPartitionCost y nN tN :=
          Finset.sum_congr rfl fun i _ ↦ hpiece i
      _ ≤ S := hS nN tN htN0 htN_mono
  have hae_lim : ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ENNReal.ofReal (poissonEntropy (ydot r)) ≤ Filter.liminf (fun N ↦ g N r) atTop := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hydot.2.1,
      ae_nonneg_of_hasLocallyIntegrableDeriv hydot] with r hr_deriv hr_nn hr_pos
    have hr0 : 0 < r := hr_pos
    have hydot_nn : 0 ≤ ydot r := hr_nn hr0
    let a : ℕ → ℝ := fun N ↦ (⌊r * (2 : ℝ) ^ (N + 1)⌋₊ : ℝ) * dyadStep N
    let b : ℕ → ℝ := fun N ↦ ((⌊r * (2 : ℝ) ^ (N + 1)⌋₊ + 1 : ℕ) : ℝ) * dyadStep N
    have hpow_pos : ∀ N : ℕ, (0 : ℝ) < (2 : ℝ) ^ (N + 1) := fun N ↦ by positivity
    have ha_le : ∀ N : ℕ, a N ≤ r := fun N ↦ by
      dsimp only [a, dyadStep]
      rw [mul_one_div, div_le_iff₀ (hpow_pos N)]
      exact Nat.floor_le (by positivity)
    have hb_gt : ∀ N : ℕ, r < b N := fun N ↦ by
      dsimp only [b, dyadStep]
      rw [mul_one_div, lt_div_iff₀ (hpow_pos N)]
      exact_mod_cast Nat.lt_floor_add_one (r * (2 : ℝ) ^ (N + 1))
    have ha_nonneg : ∀ N : ℕ, 0 ≤ a N := fun N ↦ by dsimp only [a]; positivity
    have hb_sub_a : ∀ N : ℕ, b N - a N = dyadStep N := fun N ↦ by
      dsimp only [a, b]
      push_cast
      ring
    have hstep_lim : Tendsto dyadStep atTop (𝓝 0) := by
      have heq : dyadStep = fun N : ℕ ↦ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ N) := by
        ext N
        simp only [dyadStep, pow_succ, one_div, inv_pow]
        ring
      rw [heq]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul (1 / 2 : ℝ)
    have hb_lim : Tendsto b atTop (𝓝 r) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hstep_lim)
        (fun N ↦ (hb_gt N).le) (fun N ↦ ?_)
      linarith [ha_le N, hb_sub_a N]
    have ha_lim : Tendsto a atTop (𝓝 r) := by
      have heq : a = fun N ↦ b N - dyadStep N := funext fun N ↦ by linarith [hb_sub_a N]
      rw [heq]
      simpa using hb_lim.sub hstep_lim
    let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, ydot s
    have hslope := tendsto_slope_straddle (hr_deriv 0) ha_le hb_gt ha_lim hb_lim
    have hcont_ent : Tendsto
        (fun N ↦ ENNReal.ofReal (poissonEntropy ((F (b N) - F (a N)) / (b N - a N))))
        atTop (𝓝 (ENNReal.ofReal (poissonEntropy (ydot r)))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine (continuousOn_poissonEntropy (ydot r) hydot_nn).tendsto.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hslope
        (Eventually.of_forall fun N ↦ ?_)
      have hba_pos : 0 < b N - a N := sub_pos.mpr ((ha_le N).trans_lt (hb_gt N))
      have hF_diff : F (b N) - F (a N) =
          y (Real.toNNReal (b N)) - y (Real.toNNReal (a N)) := by
        have h1 := hydot.2.2 (Real.toNNReal (b N))
        have h2 := hydot.2.2 (Real.toNNReal (a N))
        rw [Real.coe_toNNReal _ (ha_nonneg N |>.trans (ha_le N |>.trans (hb_gt N).le))] at h1
        rw [Real.coe_toNNReal _ (ha_nonneg N)] at h2
        dsimp only [F]
        linarith
      rw [hF_diff]
      exact div_nonneg
        (sub_nonneg.mpr (y.monotone (Real.toNNReal_mono ((ha_le N).trans (hb_gt N).le))))
        hba_pos.le
    have hev_eq : ∀ᶠ N in atTop,
        g N r = ENNReal.ofReal (poissonEntropy ((F (b N) - F (a N)) / (b N - a N))) := by
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt r
      rw [Filter.eventually_atTop]
      refine ⟨N₀, fun N hN ↦ ?_⟩
      have hr_lt_N : r < ((N + 1 : ℕ) : ℝ) :=
        hN₀.trans_le (by exact_mod_cast Nat.le_succ_of_le hN)
      simp only [g, hr0, hr_lt_N, and_self, ↓reduceIte]
      congr 2
      have h1 := hydot.2.2 (dyadPt N (⌊r * (2 : ℝ) ^ (N + 1)⌋₊ + 1))
      have h2 := hydot.2.2 (dyadPt N ⌊r * (2 : ℝ) ^ (N + 1)⌋₊)
      have hb_coe : (dyadPt N (⌊r * (2 : ℝ) ^ (N + 1)⌋₊ + 1) : ℝ) = b N := rfl
      have ha_coe : (dyadPt N ⌊r * (2 : ℝ) ^ (N + 1)⌋₊ : ℝ) = a N := rfl
      rw [hb_coe] at h1
      rw [ha_coe] at h2
      dsimp only [F]
      rw [hb_sub_a N]
      congr 1
      linarith
    have hg_lim : Tendsto (fun N ↦ g N r) atTop
        (𝓝 (ENNReal.ofReal (poissonEntropy (ydot r)))) :=
      hcont_ent.congr' (hev_eq.mono fun _ h ↦ h.symm)
    exact hg_lim.liminf_eq.ge
  calc (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot r)))
      ≤ ∫⁻ r in Set.Ioi (0 : ℝ), Filter.liminf (fun N ↦ g N r) atTop :=
        lintegral_mono_ae hae_lim
    _ ≤ Filter.liminf (fun N ↦ ∫⁻ r in Set.Ioi (0 : ℝ), g N r) atTop :=
        MeasureTheory.lintegral_liminf_le hg_meas
    _ ≤ S := Filter.liminf_le_of_frequently_le' (Eventually.of_forall hg_int).frequently

/-- **Partition variational representation of $\mathcal{I}_1$**: for every
$y \in \tilde{\mathcal{D}}([0, \infty), \mathbb{R}_+)$,
$$\mathcal{I}_1(y) = \sup_{0 = t_0 < t_1 < \dots < t_n}
  \sum_{k=0}^{n-1} (t_{k+1} - t_k)\, \ell\!\left(\frac{y(t_{k+1}) - y(t_k)}{t_{k+1} -
    t_k}\right).$$ -/
theorem poissonRateOne_eq_iSup_partition (y : MonotoneCadlagHalfLine) :
    poissonRateOne y =
      ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (_ : t 0 = 0) (_ : StrictMono t),
        poissonPartitionCost y n t := by
  let S : ℝ≥0∞ :=
    ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (_ : t 0 = 0) (_ : StrictMono t),
      poissonPartitionCost y n t
  refine le_antisymm ?_ ?_
  · by_cases hS_top : S = ⊤
    · change poissonRateOne y ≤ S
      rw [hS_top]
      exact le_top
    · let C : ℝ := S.toReal
      have hC : 0 ≤ C := ENNReal.toReal_nonneg
      have hS_eq : ENNReal.ofReal C = S := ENNReal.ofReal_toReal hS_top
      have hpart : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), t 0 = 0 → StrictMono t →
          poissonPartitionCost y n t ≤ ENNReal.ofReal C := by
        intro n t ht0 ht
        rw [hS_eq]
        exact le_iSup₂_of_le n t (le_iSup₂_of_le ht0 ht le_rfl)
      have hac := stieltjesOfHalfLine_measure_absolutelyContinuous hC hpart
      let ydot : ℝ → ℝ := fun r ↦ ((stieltjesOfHalfLine y).measure.rnDeriv volume r).toReal
      have hydot := hasLocallyIntegrableDeriv_rnDeriv hac
      calc poissonRateOne y
          ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (poissonEntropy (ydot r)) :=
            iInf₂_le ydot hydot
        _ ≤ S := lintegral_poissonEntropy_le_of_partition_bound hydot fun n t ht0 ht ↦
            le_iSup₂_of_le n t (le_iSup₂_of_le ht0 ht le_rfl)
  · refine iSup_le fun n ↦ iSup_le fun t ↦ iSup_le fun _ ↦ iSup_le fun ht ↦ ?_
    exact poissonPartitionCost_le_poissonRateOne y ht

end Papers.arxiv_2406_12493
