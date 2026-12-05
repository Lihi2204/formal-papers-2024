module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Equivalence of the Empirical Risk Minimization to Regularization
   on the Family of f-Divergences", arXiv:2402.00501 (v1), https://arxiv.org/abs/2402.00501v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_00501.DivergenceExamples
public import Papers.arxiv_2402_00501.EntropyDivergences
public import Papers.arxiv_2402_00501.HellingerChiSqDivergences
public import Papers.arxiv_2402_00501.NormalizationFunction

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interval Structure of Admissible Multipliers and Permissible Regularization Sets

This module formalizes Sections IV-D and IV-E of `arXiv:2402.00501v1` (Lemmas 3 and 4,
Eqs. (23)–(24), repaired statements, and counterexamples), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_00501.lemm_fDR_kset_repaired`,
  `Papers.arxiv_2402_00501.lemm_fDR_kset_ae_repaired`,
  `Papers.arxiv_2402_00501.integrableBetaSet`,
  `Papers.arxiv_2402_00501.integrableBetaSet_mono`,
  `Papers.arxiv_2402_00501.lemm_fDR_kset_integrableBetaSet`:
  repaired Lemma 3 interval characterization of $\mathcal{B}$, $\mathcal{B}_{\mathrm{a.e.}}$, and
  the integrable multiplier set $\mathcal{B}_{\mathrm{int}}$ with the `/ λ` factor in Eq. (24).
- `Papers.arxiv_2402_00501.lemm_fDR_kset_counterexample_chiSq`:
  $\chi^2$ lower-ray counterexample to unqualified upper-ray containment in Lemma 3.
- `Papers.arxiv_2402_00501.lemm_fDR_kset_jensenShannon_omittedDiv_counterexample`:
  Jensen–Shannon counterexample showing that omitting `/ λ` in Eq. (24) yields a bounded
  integrable function while the true boundary optimal density is not $Q$-integrable.
- `Papers.arxiv_2402_00501.lemm_fDR_No_minRegF_nneg_repaired`,
  `Papers.arxiv_2402_00501.lemm_fDR_No_minRegF_nneg_counterexample`:
  repaired Lemma 4 proving $\mathcal{B} = \mathbb{R}$ and $\mathcal{A} = (0, \infty)$ under
  everywhere positive surjective $\dot{f}^{-1}$ and $Q$-a.e. bounded empirical risk, plus a KL
  counterexample showing $\mathcal{B} = \mathbb{R}$ has no finite lower endpoint.

## Source correspondence

Corresponds to `ISIT_2024a__Arxiv_V2.tex`, Section IV
(`\label{sec:analysisRegFact}`, Lemma 3 `\label{lemm_fDR_kset}`, Eqs. (23)–(24), and Lemma 4
`\label{lemm_fDR_No_minRegF_nneg}`).

## Formalization Notes

See `Papers/arxiv_2402_00501/README.md` for Sections 4 and 5 documenting the Lemma 3 / Eq. (24)
and Lemma 4 discrepancies.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_00501

variable {M : Type*} [MeasurableSpace M]

/-! ### Section IV-D: Repaired Interval Structure of $\mathcal{B}$ (Lemma 3) and Counterexamples -/

private lemma upper_ray_sandwich {B : Set ℝ} (hup : ∀ t₁ ∈ B, ∀ t₂, t₁ < t₂ → t₂ ∈ B)
    (hne : B.Nonempty) (hbdd : BddBelow B) :
    Set.Ioi (sInf B) ⊆ B ∧ B ⊆ Set.Ici (sInf B) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ csInf_le hbdd ht⟩
  obtain ⟨t₀, ht₀_mem, ht₀_lt⟩ := exists_lt_of_csInf_lt hne ht
  exact hup t₀ ht₀_mem t ht₀_lt

/-- **Repaired interval containment for $\mathcal{B}$ (`validBetaSet`)**: when $\dot{f}^{-1}$ is
positive on $(-\infty, u_{\max})$, $\lambda > 0$, and $\mathcal{B}$ is nonempty and bounded
below, $(t^\star_{Q, \boldsymbol{z}}, \infty) \subseteq \mathcal{B} \subseteq
[t^\star_{Q, \boldsymbol{z}}, \infty)$. -/
theorem lemm_fDR_kset_repaired [TopologicalSpace M] {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam u_max : ℝ} (hlam : 0 < lam)
    (hpos_iff : ∀ u : ℝ, 0 < fDerivInv u ↔ u < u_max)
    (hne : (validBetaSet Q L fDerivInv lam).Nonempty)
    (hbdd : BddBelow (validBetaSet Q L fDerivInv lam)) :
    Set.Ioi (tStar Q L fDerivInv lam) ⊆ validBetaSet Q L fDerivInv lam ∧
      validBetaSet Q L fDerivInv lam ⊆ Set.Ici (tStar Q L fDerivInv lam) := by
  rw [tStar_def]
  exact upper_ray_sandwich (fun t₁ ht₁ t₂ hlt ↦ mem_validBetaSet_iff.mpr fun θ hθ ↦ by
    have h1 := (hpos_iff _).mp (mem_validBetaSet_iff.mp ht₁ θ hθ)
    exact (hpos_iff _).mpr ((div_lt_div_of_pos_right (by linarith) hlam).trans h1)) hne hbdd

/-- **Repaired $Q$-a.e. interval containment for $\mathcal{B}_{\mathrm{a.e.}}$**. -/
theorem lemm_fDR_kset_ae_repaired {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam u_max : ℝ} (hlam : 0 < lam)
    (hpos_iff : ∀ u : ℝ, 0 < fDerivInv u ↔ u < u_max)
    (hne : (aeValidBetaSet Q L fDerivInv lam).Nonempty)
    (hbdd : BddBelow (aeValidBetaSet Q L fDerivInv lam)) :
    Set.Ioi (aeTStar Q L fDerivInv lam) ⊆ aeValidBetaSet Q L fDerivInv lam ∧
      aeValidBetaSet Q L fDerivInv lam ⊆ Set.Ici (aeTStar Q L fDerivInv lam) := by
  rw [aeTStar_def]
  exact upper_ray_sandwich (fun t₁ ht₁ t₂ hlt ↦ mem_aeValidBetaSet_iff.mpr (by
    filter_upwards [mem_aeValidBetaSet_iff.mp ht₁] with θ hθ
    exact (hpos_iff _).mpr
      ((div_lt_div_of_pos_right (by linarith) hlam).trans ((hpos_iff _).mp hθ)))) hne hbdd

/-- The integrable multiplier set $\mathcal{B}_{\mathrm{int}} =
\{t \in \mathcal{B}_{\mathrm{a.e.}} :
\theta \mapsto \dot{f}^{-1}(-(t + L(\theta))/\lambda) \text{ is } Q\text{-integrable}\}$
with the missing `/ λ` denominator and $Q$-a.e. positivity restored. -/
def integrableBetaSet (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) : Set ℝ :=
  {t : ℝ | t ∈ aeValidBetaSet Q L fDerivInv lam ∧
    Integrable (ermFDROptimalDensity L fDerivInv lam t) Q}

/-- Definitional formula for `integrableBetaSet`. -/
theorem integrableBetaSet_def (Q : Measure M) (L : M → ℝ) (fDerivInv : ℝ → ℝ) (lam : ℝ) :
    integrableBetaSet Q L fDerivInv lam =
      {t : ℝ | t ∈ aeValidBetaSet Q L fDerivInv lam ∧
        Integrable (ermFDROptimalDensity L fDerivInv lam t) Q} := by rfl

/-- Membership characterization for `integrableBetaSet`. -/
@[simp, grind =]
theorem mem_integrableBetaSet_iff {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam t : ℝ} :
    t ∈ integrableBetaSet Q L fDerivInv lam ↔
      t ∈ aeValidBetaSet Q L fDerivInv lam ∧
        Integrable (ermFDROptimalDensity L fDerivInv lam t) Q := by rfl

/-- Upward closure of `integrableBetaSet` when $\dot{f}^{-1}$ is positive and monotone on
$(-\infty, u_{\max})$. -/
theorem integrableBetaSet_mono {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam u_max t₁ t₂ : ℝ} (hlam : 0 < lam)
    (hpos_iff : ∀ u : ℝ, 0 < fDerivInv u ↔ u < u_max)
    (hmono : MonotoneOn fDerivInv (Set.Iio u_max))
    (ht₁ : t₁ ∈ integrableBetaSet Q L fDerivInv lam) (hlt : t₁ < t₂)
    (hmeas₂ : AEStronglyMeasurable (ermFDROptimalDensity L fDerivInv lam t₂) Q) :
    t₂ ∈ integrableBetaSet Q L fDerivInv lam := by
  have ht₁' := mem_integrableBetaSet_iff.mp ht₁
  have ht₁_ae := mem_aeValidBetaSet_iff.mp ht₁'.1
  have ht₂_ae : ∀ᵐ θ ∂Q, 0 < fDerivInv (-(t₂ + L θ) / lam) := by
    filter_upwards [ht₁_ae] with θ hθ
    exact (hpos_iff _).mpr
      ((div_lt_div_of_pos_right (by linarith) hlam).trans ((hpos_iff _).mp hθ))
  refine mem_integrableBetaSet_iff.mpr ⟨mem_aeValidBetaSet_iff.mpr ht₂_ae, ht₁'.2.mono' hmeas₂ ?_⟩
  filter_upwards [ht₁_ae, ht₂_ae] with θ hθ₁ hθ₂
  have h1 : -(t₁ + L θ) / lam < u_max := (hpos_iff _).mp hθ₁
  have h2 : -(t₂ + L θ) / lam < u_max := (hpos_iff _).mp hθ₂
  rw [Real.norm_of_nonneg (by rw [ermFDROptimalDensity_apply]; exact hθ₂.le),
    ermFDROptimalDensity_apply, ermFDROptimalDensity_apply]
  exact hmono h2 h1 (div_le_div_of_nonneg_right (by linarith) hlam.le)

/-- **Repaired interval sandwich and boundary integrability criterion for `integrableBetaSet`**
(repaired Lemma 3): when $\dot{f}^{-1}(u) > 0 \iff u < u_{\max}$, $\lambda > 0$,
$\mathcal{B}_{\mathrm{a.e.}}$ is nonempty and bounded below, and the optimal density is
$Q$-integrable for every $t > t^\star_{Q, \boldsymbol{z}, \mathrm{a.e.}}$, we have
$(t^\star_{\mathrm{a.e.}}, \infty) \subseteq \mathcal{B}_{\mathrm{int}} \subseteq
[t^\star_{\mathrm{a.e.}}, \infty)$, and $\mathcal{B}_{\mathrm{int}} =
[t^\star_{\mathrm{a.e.}}, \infty)$ if and only if
$t^\star_{\mathrm{a.e.}} \in \mathcal{B}_{\mathrm{a.e.}}$ and the boundary density
$\theta \mapsto \dot{f}^{-1}(-(t^\star_{\mathrm{a.e.}} + L(\theta))/\lambda)$ is
$Q$-integrable. -/
theorem lemm_fDR_kset_integrableBetaSet {Q : Measure M} {L : M → ℝ}
    {fDerivInv : ℝ → ℝ} {lam u_max : ℝ} (hlam : 0 < lam)
    (hpos_iff : ∀ u : ℝ, 0 < fDerivInv u ↔ u < u_max)
    (hne : (aeValidBetaSet Q L fDerivInv lam).Nonempty)
    (hbdd : BddBelow (aeValidBetaSet Q L fDerivInv lam))
    (hint_gt : ∀ t > aeTStar Q L fDerivInv lam,
      Integrable (ermFDROptimalDensity L fDerivInv lam t) Q) :
    (Set.Ioi (aeTStar Q L fDerivInv lam) ⊆ integrableBetaSet Q L fDerivInv lam ∧
      integrableBetaSet Q L fDerivInv lam ⊆ Set.Ici (aeTStar Q L fDerivInv lam)) ∧
    (integrableBetaSet Q L fDerivInv lam = Set.Ici (aeTStar Q L fDerivInv lam) ↔
      aeTStar Q L fDerivInv lam ∈ integrableBetaSet Q L fDerivInv lam) := by
  obtain ⟨hIoi, hIci⟩ := lemm_fDR_kset_ae_repaired hlam hpos_iff hne hbdd
  have hsub : Set.Ioi (aeTStar Q L fDerivInv lam) ⊆ integrableBetaSet Q L fDerivInv lam ∧
      integrableBetaSet Q L fDerivInv lam ⊆ Set.Ici (aeTStar Q L fDerivInv lam) :=
    ⟨fun t ht ↦ ⟨hIoi ht, hint_gt t ht⟩, fun _ ht ↦ hIci ht.1⟩
  refine ⟨hsub, ⟨fun heq ↦ ?_, fun hmem ↦ ?_⟩⟩
  · rw [heq]; exact Set.mem_Ici.mpr le_rfl
  · refine Set.Subset.antisymm hsub.2 fun t ht ↦ ?_
    rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt
    · exact hmem
    · exact hsub.1 hlt

/-- **Concrete counterexample to unqualified upper-ray containment for $\mathcal{B}$ ($\chi^2$
divergence)**: for Pearson $\chi^2$ divergence ($\dot{f}^{-1}(u) = 1 + u/2$) on $\mathbb{R}$ with
$Q = \delta_0$, $L = 0$, and $\lambda = 1$, $\mathcal{B} = (-\infty, 2)$, which is nonempty,
not bounded below, and contains no upper ray $(a, \infty)$. -/
theorem lemm_fDR_kset_counterexample_chiSq :
    let Q : Measure ℝ := Measure.dirac (0 : ℝ)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (0, 0))
    validBetaSet Q L chiSqGenDerivInv 1 = Set.Iio 2 ∧
      (validBetaSet Q L chiSqGenDerivInv 1).Nonempty ∧
      ¬ BddBelow (validBetaSet Q L chiSqGenDerivInv 1) ∧
      (∀ a : ℝ, ¬ (Set.Ioi a ⊆ validBetaSet Q L chiSqGenDerivInv 1)) := by
  intro Q L
  have hL_zero : ∀ θ : ℝ, L θ = 0 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have h0_supp : (0 : ℝ) ∈ Q.support :=
    (ae_dirac_iff Q.isClosed_support.measurableSet).mp Q.support_mem_ae
  have hB : validBetaSet Q L chiSqGenDerivInv 1 = Set.Iio 2 := by
    ext t
    simp only [mem_validBetaSet_iff, hL_zero, add_zero, div_one, chiSqGenDerivInv_apply,
      Set.mem_Iio]
    refine ⟨fun ht ↦ ?_, fun ht _ _ ↦ by linarith⟩
    linarith [ht 0 h0_supp]
  have hnbdd : ¬ BddBelow (validBetaSet Q L chiSqGenDerivInv 1) := by
    rw [hB]
    intro ⟨a, ha⟩
    have hlt : min (a - 1) 1 < 2 := lt_of_le_of_lt (min_le_right _ _) one_lt_two
    have hle := ha hlt
    linarith [min_le_left (a - 1) 1]
  have hno_ray : ∀ a : ℝ, ¬ (Set.Ioi a ⊆ validBetaSet Q L chiSqGenDerivInv 1) := by
    intro a hsub
    rw [hB] at hsub
    have hlt : max a 2 + 1 < 2 := hsub (by simp only [Set.mem_Ioi]; linarith [le_max_left a 2])
    linarith [le_max_right a 2]
  exact ⟨hB, ⟨0, by rw [hB]; norm_num⟩, hnbdd, hno_ray⟩

private lemma sInf_Ioi_eq (a : ℝ) : sInf (Set.Ioi a) = a :=
  le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦
      csInf_le ⟨a, fun _ h ↦ h.le⟩ (Set.mem_Ioi.mpr (by linarith)))
    (le_csInf ⟨a + 1, by simp⟩ fun _ h ↦ h.le)

private lemma zero_mem_support_volume_Icc :
    (0 : ℝ) ∈ (volume.restrict (Set.Icc (0 : ℝ) 1)).support := by
  rw [Measure.mem_support_iff]
  intro h
  rw [Filter.eventually_smallSets] at h
  obtain ⟨V, hV, h0⟩ := h
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV
  have hsub : Set.Ioo (0 : ℝ) (min δ 1) ⊆ Metric.ball (0 : ℝ) δ ∩ Set.Icc (0 : ℝ) 1 :=
    fun x ⟨hx0, hxm⟩ ↦
      ⟨by simpa [Real.dist_eq, abs_of_pos hx0] using lt_of_lt_of_le hxm (min_le_left _ _),
        hx0.le, (lt_of_lt_of_le hxm (min_le_right _ _)).le⟩
  have hpos : 0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball (0 : ℝ) δ) := by
    rw [Measure.restrict_apply measurableSet_ball]
    have hvol : 0 < volume (Set.Ioo (0 : ℝ) (min δ 1)) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]; exact sub_pos.mpr (lt_min hδ_pos zero_lt_one)
    exact lt_of_lt_of_le hvol (measure_mono hsub)
  exact h0 (Metric.ball (0 : ℝ) δ) hball hpos

/-- **Jensen–Shannon counterexample to omitting `/ λ` in Eq. (24)**: for Jensen–Shannon
divergence on $Q = \mathrm{vol}|_{[0,1]}$ with $L(\theta) = \theta^2$ and $\lambda = 1/2$,
$t^\star_{Q, \boldsymbol{z}} = -\frac{1}{2}\log 2$. Evaluating Eq. (24) literally without `/ λ`
yields a bounded $Q$-integrable function
$\theta \mapsto \dot{f}^{-1}(-t^\star - L(\theta))$, whereas the actual boundary optimal density
$\theta \mapsto \dot{f}^{-1}(-(t^\star + L(\theta))/\lambda) = (e^{2\theta^2} - 1)^{-1}$ is
not $Q$-integrable (`tStar ∉ integrableBetaSet`). -/
theorem lemm_fDR_kset_jensenShannon_omittedDiv_counterexample :
    let Q : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (1, 0))
    let t0 : ℝ := -(1 / 2) * Real.log 2
    validBetaSet Q L jensenShannonGenDerivInv (1 / 2) = Set.Ioi t0 ∧
      aeValidBetaSet Q L jensenShannonGenDerivInv (1 / 2) = Set.Ici t0 ∧
      tStar Q L jensenShannonGenDerivInv (1 / 2) = t0 ∧
      aeTStar Q L jensenShannonGenDerivInv (1 / 2) = t0 ∧
      Integrable (fun θ ↦ jensenShannonGenDerivInv (-t0 - L θ)) Q ∧
      ¬ Integrable (ermFDROptimalDensity L jensenShannonGenDerivInv (1 / 2) t0) Q ∧
      t0 ∉ integrableBetaSet Q L jensenShannonGenDerivInv (1 / 2) := by
  intro Q L t0
  have hL : ∀ θ : ℝ, L θ = θ ^ 2 := fun θ ↦ by simp [L, empiricalRisk_apply]
  have hB : validBetaSet Q L jensenShannonGenDerivInv (1 / 2) = Set.Ioi t0 := by
    ext t
    rw [mem_validBetaSet_iff, Set.mem_Ioi]
    constructor
    · intro ht
      have hpos := jensenShannonGenDerivInv_pos_iff.mp (ht 0 zero_mem_support_volume_Icc)
      rw [hL 0] at hpos
      dsimp [t0]
      linarith
    · intro ht θ _
      rw [jensenShannonGenDerivInv_pos_iff, hL θ]
      have hsq : 0 ≤ θ ^ 2 := sq_nonneg θ
      have h1 : -(t + θ ^ 2) / (1 / 2) ≤ -2 * t := by linarith
      dsimp [t0] at ht
      linarith
  have hB_ae : aeValidBetaSet Q L jensenShannonGenDerivInv (1 / 2) = Set.Ici t0 := by
    ext t
    rw [mem_aeValidBetaSet_iff, Set.mem_Ici]
    constructor
    · intro ht
      by_contra hlt
      push Not at hlt
      set ε := t0 - t
      have hε : 0 < ε := sub_pos.mpr hlt
      set δ := min (1 : ℝ) (√(ε / 2))
      have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by linarith))
      have hsub_Icc : Set.Ioc 0 δ ⊆ Set.Icc (0 : ℝ) 1 := fun θ hθ ↦
        ⟨hθ.1.le, hθ.2.trans (min_le_left _ _)⟩
      have hne_zero : (volume.restrict (Set.Ioc 0 δ)) ≠ 0 := by
        intro h0
        have hvol : volume (Set.Ioc 0 δ) = 0 := by
          simpa using congrArg (fun μ : Measure ℝ ↦ μ Set.univ) h0
        rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol
        linarith
      have hnb : NeBot (ae (volume.restrict (Set.Ioc 0 δ))) :=
        ⟨fun hbot ↦ hne_zero (ae_eq_bot.mp hbot)⟩
      have hrestrict_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 δ)),
          0 < jensenShannonGenDerivInv (-(t + L θ) / (1 / 2)) :=
        ae_restrict_of_ae_restrict_of_subset hsub_Icc ht
      obtain ⟨θ, hpos_θ, hθ_mem⟩ := (hrestrict_ae.and (ae_restrict_mem measurableSet_Ioc)).exists
      have hsq_ub : θ ^ 2 ≤ ε / 2 := by
        have hle_sqrt : θ ≤ √(ε / 2) := hθ_mem.2.trans (min_le_right _ _)
        calc θ ^ 2 ≤ (√(ε / 2)) ^ 2 :=
            sq_le_sq' (by linarith [hθ_mem.1, Real.sqrt_nonneg (ε / 2)]) hle_sqrt
          _ = ε / 2 := Real.sq_sqrt (by linarith)
      have hu := jensenShannonGenDerivInv_pos_iff.mp hpos_θ
      rw [hL θ] at hu
      have hu' : -2 * (t + θ ^ 2) < Real.log 2 := by
        linarith [show -(t + θ ^ 2) / (1 / 2) = -2 * (t + θ ^ 2) by ring]
      dsimp [t0, ε] at hu' hsq_ub hlt
      linarith
    · intro ht
      have h0_null : ({0} : Set ℝ)ᶜ ∈ ae volume :=
        compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))
      have hae_pos : ∀ᵐ θ ∂Q, 0 < θ := by
        have hv : ∀ᵐ θ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), θ ∈ Set.Icc (0 : ℝ) 1 ∧ θ ≠ 0 :=
          (ae_restrict_mem measurableSet_Icc).and (ae_restrict_of_ae h0_null)
        exact hv.mono fun θ ⟨hIcc, hne⟩ ↦ lt_of_le_of_ne hIcc.1 (Ne.symm hne)
      filter_upwards [hae_pos] with θ hθ
      rw [jensenShannonGenDerivInv_pos_iff, hL θ]
      have hsq : 0 < θ ^ 2 := sq_pos_of_pos hθ
      dsimp [t0] at ht
      linarith
  have htStar_eq : tStar Q L jensenShannonGenDerivInv (1 / 2) = t0 := by
    rw [tStar_def, hB, sInf_Ioi_eq]
  have haeTStar_eq : aeTStar Q L jensenShannonGenDerivInv (1 / 2) = t0 := by
    rw [aeTStar_def, hB_ae, csInf_Ici]
  have hint_printed : Integrable (fun θ ↦ jensenShannonGenDerivInv (-t0 - L θ)) Q := by
    have hcont : ContinuousOn (fun θ : ℝ ↦ jensenShannonGenDerivInv (-t0 - L θ))
        (Set.Icc 0 1) := by
      rw [show (fun θ : ℝ ↦ jensenShannonGenDerivInv (-t0 - L θ)) =
          fun θ : ℝ ↦ 1 / (2 * Real.exp (t0 + θ ^ 2) - 1) from funext fun θ ↦ by
        rw [jensenShannonGenDerivInv_apply, hL θ, show -(-t0 - θ ^ 2) = t0 + θ ^ 2 by ring]]
      refine continuousOn_const.div (by fun_prop) fun θ _ ↦ ?_
      have hexp_pos : (1 : ℝ) < 2 * Real.exp (t0 + θ ^ 2) := by
        have harg : -(1 / 2 : ℝ) * Real.log 2 ≤ t0 + θ ^ 2 := by
          dsimp [t0]; linarith [sq_nonneg θ]
        have hexp_ge : Real.exp (-(1 / 2 : ℝ) * Real.log 2) ≤ Real.exp (t0 + θ ^ 2) :=
          Real.exp_le_exp.mpr harg
        have hsq_half : (1 : ℝ) < (2 * Real.exp (-(1 / 2 : ℝ) * Real.log 2)) ^ 2 := by
          have hexp2 : Real.exp (-(1 / 2 : ℝ) * Real.log 2) ^ 2 = 1 / 2 := by
            rw [sq, ← Real.exp_add,
              show -(1 / 2 : ℝ) * Real.log 2 + -(1 / 2 : ℝ) * Real.log 2 = -Real.log 2 by ring,
              Real.exp_neg, Real.exp_log two_pos, one_div]
          nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * Real.log 2)]
        have hmul_gt : 1 < 2 * Real.exp (-(1 / 2 : ℝ) * Real.log 2) := by
          nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * Real.log 2)]
        linarith
      linarith
    exact hcont.integrableOn_Icc
  have hnot_int : ¬ Integrable (ermFDROptimalDensity L jensenShannonGenDerivInv (1 / 2) t0) Q := by
    intro hint
    set g := ermFDROptimalDensity L jensenShannonGenDerivInv (1 / 2) t0
    have hexp_bound : ∀ θ ∈ Set.Ioc (0 : ℝ) 1,
        (8 : ℝ)⁻¹ * θ⁻¹ ≤ g θ := fun θ hθ ↦ by
      have harg : -(-(t0 + L θ) / (1 / 2)) = -Real.log 2 + 2 * θ ^ 2 := by
        rw [hL θ]; dsimp [t0]; ring
      have hg_eq : g θ = 1 / (Real.exp (2 * θ ^ 2) - 1) := by
        dsimp only [g]
        rw [ermFDROptimalDensity_apply, jensenShannonGenDerivInv_apply, harg, Real.exp_add,
          Real.exp_neg, Real.exp_log two_pos]
        congr 1; ring
      have hconv : Real.exp (2 * θ ^ 2) ≤ 1 + (Real.exp 2 - 1) * θ ^ 2 := by
        have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ))
          (by nlinarith [hθ.1, hθ.2] : (0 : ℝ) ≤ 1 - θ ^ 2)
          (sq_nonneg θ) (by ring : (1 - θ ^ 2) + θ ^ 2 = 1)
        simp only [smul_eq_mul, mul_zero, Real.exp_zero, mul_one] at hc
        convert hc using 1
        · congr 1; ring
        · ring
      have hexp2_lt : Real.exp 2 - 1 < 8 := by
        have h1 : Real.exp 1 < (2.8 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        nlinarith [Real.exp_pos 1]
      have hden_pos : 0 < Real.exp (2 * θ ^ 2) - 1 :=
        sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos two_pos (sq_pos_of_pos hθ.1)))
      have hden_le : Real.exp (2 * θ ^ 2) - 1 ≤ 8 * θ := by
        calc Real.exp (2 * θ ^ 2) - 1 ≤ (Real.exp 2 - 1) * θ ^ 2 := by linarith
          _ ≤ 8 * θ ^ 2 := mul_le_mul_of_nonneg_right hexp2_lt.le (sq_nonneg θ)
          _ ≤ 8 * θ := mul_le_mul_of_nonneg_left (by nlinarith [hθ.1, hθ.2]) (by norm_num)
      rw [hg_eq, one_div, show (8 : ℝ)⁻¹ * θ⁻¹ = (8 * θ)⁻¹ by ring]
      exact inv_anti₀ hden_pos hden_le
    have hint_Ioc : IntegrableOn (fun θ : ℝ ↦ (8 : ℝ)⁻¹ * θ⁻¹) (Set.Ioc 0 1) volume := by
      have hint_g : IntegrableOn g (Set.Ioc 0 1) volume :=
        hint.mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      refine hint_g.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hg_pos : 0 < g θ := by
        dsimp only [g]
        rw [ermFDROptimalDensity_apply, jensenShannonGenDerivInv_pos_iff, hL θ]
        dsimp [t0]
        linarith [sq_pos_of_pos hθ.1]
      have hθ_pos : 0 < θ := hθ.1
      rw [Real.norm_of_nonneg (by positivity)]
      exact hexp_bound θ hθ
    have hint_inv : IntegrableOn (fun θ : ℝ ↦ θ⁻¹) (Set.Ioc 0 1) volume := by
      change Integrable (fun θ : ℝ ↦ θ⁻¹) (volume.restrict (Set.Ioc 0 1))
      simpa [mul_inv_cancel₀ (by norm_num : (8 : ℝ) ≠ 0)] using
        (hint_Ioc.const_mul (8 : ℝ))
    have hii : IntervalIntegrable (fun θ : ℝ ↦ θ⁻¹) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hint_inv
    rw [intervalIntegrable_inv_iff] at hii
    rcases hii with h01 | hnot
    · exact zero_ne_one h01
    · exact hnot (Set.left_mem_uIcc)
  have hnot_mem : t0 ∉ integrableBetaSet Q L jensenShannonGenDerivInv (1 / 2) :=
    fun h ↦ hnot_int h.2
  exact ⟨hB, hB_ae, htStar_eq, haeTStar_eq, hint_printed, hnot_int, hnot_mem⟩

/-! ### Section IV-E: Repaired Permissible Set $\mathcal{A} = (0, \infty)$ (Lemma 4) -/

/-- **Repaired sufficient conditions for $\mathcal{B} = \mathbb{R}$ and
$\mathcal{A} = (0, \infty)$** (Lemma 4): if $\dot{f}^{-1} : \mathbb{R} \to \mathbb{R}$ is
continuous, strictly increasing, everywhere strictly positive, and satisfies
$\lim_{u \to -\infty} \dot{f}^{-1}(u) = 0$ and $\lim_{u \to +\infty} \dot{f}^{-1}(u) = +\infty$,
while $L$ is $Q$-a.e. strongly measurable and $Q$-a.e. bounded, then
$\mathcal{B} = \mathcal{B}_{\mathrm{a.e.}} = \mathbb{R}$ and
$\mathcal{A} = \mathcal{A}_{\mathrm{a.e.}} = (0, \infty)$. -/
theorem lemm_fDR_No_minRegF_nneg_repaired [TopologicalSpace M] [HereditarilyLindelofSpace M]
    {Q : Measure M} [IsProbabilityMeasure Q] {L : M → ℝ} {fDerivInv : ℝ → ℝ}
    (hf_cont : Continuous fDerivInv) (hf_mono : StrictMono fDerivInv)
    (hf_pos : ∀ u : ℝ, 0 < fDerivInv u)
    (hf_bot : Tendsto fDerivInv atBot (𝓝 0))
    (hf_top : Tendsto fDerivInv atTop atTop)
    (hL_meas : AEStronglyMeasurable L Q)
    (hL_bdd : ∃ m M_ub : ℝ, ∀ᵐ θ ∂Q, m ≤ L θ ∧ L θ ≤ M_ub) :
    (∀ lam : ℝ, validBetaSet Q L fDerivInv lam = Set.univ) ∧
      (∀ lam : ℝ, aeValidBetaSet Q L fDerivInv lam = Set.univ) ∧
      permissibleLambdaSet Q L fDerivInv = Set.Ioi 0 ∧
      aePermissibleLambdaSet Q L fDerivInv = Set.Ioi 0 := by
  have hB : ∀ lam : ℝ, validBetaSet Q L fDerivInv lam = Set.univ := fun lam ↦ by
    ext t; simp [mem_validBetaSet_iff, hf_pos]
  have hB_ae : ∀ lam : ℝ, aeValidBetaSet Q L fDerivInv lam = Set.univ := fun lam ↦ by
    ext t; simp [mem_aeValidBetaSet_iff, hf_pos]
  have hA_sub : Set.Ioi 0 ⊆ permissibleLambdaSet Q L fDerivInv := by
    rcases hL_bdd with ⟨m, M_ub, hL⟩
    intro gam hgam
    rw [Set.mem_Ioi] at hgam
    rw [mem_permissibleLambdaSet_iff]
    refine ⟨hgam, ?_⟩
    have hint : ∀ t : ℝ, Integrable (ermFDROptimalDensity L fDerivInv gam t) Q := fun t ↦ by
      have hmeas : AEStronglyMeasurable (ermFDROptimalDensity L fDerivInv gam t) Q := by
        have harg : ermFDROptimalDensity L fDerivInv gam t =
            fun θ ↦ fDerivInv ((-(t + L θ)) * gam⁻¹) :=
          funext fun θ ↦ by rw [ermFDROptimalDensity_apply, div_eq_mul_inv]
        rw [harg]
        exact hf_cont.comp_aestronglyMeasurable
          ((aestronglyMeasurable_const.add hL_meas).neg.mul_const gam⁻¹)
      refine Integrable.of_bound hmeas (fDerivInv (-(t + m) / gam)) ?_
      filter_upwards [hL] with θ hm
      rw [Real.norm_eq_abs, ermFDROptimalDensity_apply, abs_of_pos (hf_pos _)]
      exact hf_mono.monotone (div_le_div_of_nonneg_right (by linarith [hm.1]) hgam.le)
    set Φ : ℝ → ℝ := fun t ↦ ∫ θ, ermFDROptimalDensity L fDerivInv gam t θ ∂Q
    have hΦ_lb : ∀ t : ℝ, fDerivInv (-(t + M_ub) / gam) ≤ Φ t := fun t ↦ by
      have hconst : ∫ _ : M, fDerivInv (-(t + M_ub) / gam) ∂Q = fDerivInv (-(t + M_ub) / gam) :=
        by simp [Measure.real]
      rw [← hconst]
      refine integral_mono_ae (integrable_const _) (hint t) ?_
      filter_upwards [hL] with θ hm
      rw [ermFDROptimalDensity_apply]
      exact hf_mono.monotone (div_le_div_of_nonneg_right (by linarith [hm.2]) hgam.le)
    have hΦ_ub : ∀ t : ℝ, Φ t ≤ fDerivInv (-(t + m) / gam) := fun t ↦ by
      have hconst : ∫ _ : M, fDerivInv (-(t + m) / gam) ∂Q = fDerivInv (-(t + m) / gam) := by
        simp [Measure.real]
      rw [← hconst]
      refine integral_mono_ae (hint t) (integrable_const _) ?_
      filter_upwards [hL] with θ hm
      rw [ermFDROptimalDensity_apply]
      exact hf_mono.monotone (div_le_div_of_nonneg_right (by linarith [hm.1]) hgam.le)
    obtain ⟨U₁, hU₁⟩ := (tendsto_atTop.mp hf_top 1).exists
    obtain ⟨U₂, hU₂⟩ := eventually_atBot.mp (hf_bot.eventually (gt_mem_nhds zero_lt_one))
    set t₁ := -gam * U₁ - M_ub
    set t₂ := max t₁ (-gam * U₂ - m)
    have ht₁₂ : t₁ ≤ t₂ := le_max_left _ _
    have hΦ_t₁ : 1 ≤ Φ t₁ := by
      have harg : -(t₁ + M_ub) / gam = U₁ := by dsimp [t₁]; field_simp [hgam.ne']; ring
      linarith [hΦ_lb t₁, harg ▸ hU₁]
    have hΦ_t₂ : Φ t₂ ≤ 1 := by
      have hle_U₂ : -(t₂ + m) / gam ≤ U₂ := by
        have hdiv : -(t₂ + m) / gam ≤ -(-gam * U₂ - m + m) / gam :=
          div_le_div_of_nonneg_right (by linarith [le_max_right t₁ (-gam * U₂ - m)]) hgam.le
        have heq : -(-gam * U₂ - m + m) / gam = U₂ := by field_simp [hgam.ne']; ring
        linarith
      exact le_trans (hΦ_ub t₂) (hU₂ _ hle_U₂).le
    have hΦ_cont : ContinuousOn Φ (Set.Icc t₁ t₂) := by
      set K := Set.Icc (-(t₂ + M_ub) / gam) (-(t₁ + m) / gam)
      have huc := Metric.uniformContinuousOn_iff.mp
        ((isCompact_Icc : IsCompact K).uniformContinuousOn_of_continuous hf_cont.continuousOn)
      rw [Metric.continuousOn_iff]
      intro s hs ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / 2) (half_pos hε)
      refine ⟨gam * δ, mul_pos hgam hδ_pos, fun s' hs' hdist ↦ ?_⟩
      have hmem_K : ∀ t ∈ Set.Icc t₁ t₂, ∀ᵐ θ ∂Q, -(t + L θ) / gam ∈ K := fun t ht ↦ by
        filter_upwards [hL] with θ hm
        exact ⟨div_le_div_of_nonneg_right (by linarith [ht.2, hm.2]) hgam.le,
          div_le_div_of_nonneg_right (by linarith [ht.1, hm.1]) hgam.le⟩
      have hpt_le : ∀ᵐ θ ∂Q,
          ‖ermFDROptimalDensity L fDerivInv gam s' θ -
            ermFDROptimalDensity L fDerivInv gam s θ‖ ≤ ε / 2 := by
        filter_upwards [hmem_K s' hs', hmem_K s hs] with θ hKs' hKs
        have hd : dist (-(s' + L θ) / gam) (-(s + L θ) / gam) < δ := by
          rw [Real.dist_eq] at hdist ⊢
          have heq : |-(s' + L θ) / gam - -(s + L θ) / gam| = |s' - s| / gam := by
            rw [show -(s' + L θ) / gam - -(s + L θ) / gam = -(s' - s) / gam by ring,
              abs_div, abs_neg, abs_of_pos hgam]
          rwa [heq, div_lt_iff₀ hgam, mul_comm]
        have hlt := hδ _ hKs' _ hKs hd
        rw [Real.dist_eq, ← Real.norm_eq_abs] at hlt
        rw [ermFDROptimalDensity_apply, ermFDROptimalDensity_apply]
        exact hlt.le
      rw [Real.dist_eq, ← Real.norm_eq_abs]
      dsimp [Φ]
      rw [← integral_sub (hint s') (hint s)]
      calc ‖∫ θ, (ermFDROptimalDensity L fDerivInv gam s' θ -
              ermFDROptimalDensity L fDerivInv gam s θ) ∂Q‖
          ≤ ∫ θ, ‖ermFDROptimalDensity L fDerivInv gam s' θ -
              ermFDROptimalDensity L fDerivInv gam s θ‖ ∂Q := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : M, (ε / 2) ∂Q :=
            integral_mono_ae ((hint s').sub (hint s)).norm (integrable_const _) hpt_le
        _ = ε / 2 := by simp [Measure.real]
        _ < ε := half_lt_self hε
    obtain ⟨t, _, ht_eq⟩ := intermediate_value_Icc' ht₁₂ hΦ_cont ⟨hΦ_t₂, hΦ_t₁⟩
    exact ⟨t, isNormalizingBeta_iff.mpr ⟨by rw [hB]; trivial, hint t, ht_eq⟩⟩
  have hA : permissibleLambdaSet Q L fDerivInv = Set.Ioi 0 :=
    Set.Subset.antisymm (permissibleLambdaSet_subset_Ioi Q L fDerivInv) hA_sub
  have hA_ae : aePermissibleLambdaSet Q L fDerivInv = Set.Ioi 0 :=
    Set.Subset.antisymm (aePermissibleLambdaSet_subset_Ioi Q L fDerivInv)
      (hA ▸ permissibleLambdaSet_subset_aePermissibleLambdaSet Q L fDerivInv)
  exact ⟨hB, hB_ae, hA, hA_ae⟩

/-- **Concrete counterexample to Lemma 4 (`lemm_fDR_No_minRegF_nneg`)**: for KL divergence
($\dot{f}^{-1}(u) = \exp(u - 1) > 0$ everywhere), with $Q = \delta_0$, $L = 0$, and $\lambda = 1$,
$\mathcal{B} = \mathbb{R}$ (`Set.univ`), which is nonempty, not bounded below, and not equal to
$(a, \infty)$ for any $a \in \mathbb{R}$. -/
theorem lemm_fDR_No_minRegF_nneg_counterexample :
    let Q : Measure ℝ := Measure.dirac (0 : ℝ)
    let L : ℝ → ℝ := empiricalRisk (fun θ x : ℝ ↦ x * θ)
      (fun y₁ y₂ ↦ (y₁ - y₂) ^ 2) (fun _ : Fin 1 ↦ (0, 0))
    (∀ u : ℝ, 0 < klGenDerivInv u) ∧
      validBetaSet Q L klGenDerivInv 1 = Set.univ ∧
      (validBetaSet Q L klGenDerivInv 1).Nonempty ∧
      ¬ BddBelow (validBetaSet Q L klGenDerivInv 1) ∧
      (∀ a : ℝ, validBetaSet Q L klGenDerivInv 1 ≠ Set.Ioi a) := by
  intro Q L
  have hB : validBetaSet Q L klGenDerivInv 1 = Set.univ := by
    ext t
    rw [mem_validBetaSet_iff]
    exact ⟨fun _ ↦ Set.mem_univ t, fun _ _ _ ↦ klGenDerivInv_pos _⟩
  have hnbdd : ¬ BddBelow (validBetaSet Q L klGenDerivInv 1) := by
    rw [hB]
    intro ⟨a, ha⟩
    have hlt := ha (Set.mem_univ (a - 1))
    linarith
  have hne_ray : ∀ a : ℝ, validBetaSet Q L klGenDerivInv 1 ≠ Set.Ioi a := fun a heq ↦ by
    have hmem : a ∈ validBetaSet Q L klGenDerivInv 1 := by rw [hB]; trivial
    rw [heq, Set.mem_Ioi] at hmem
    exact lt_irrefl a hmem
  exact ⟨fun u ↦ by rw [klGenDerivInv_apply]; exact Real.exp_pos _, hB,
    ⟨0, by rw [hB]; trivial⟩, hnbdd, hne_ray⟩

end Papers.arxiv_2402_00501
