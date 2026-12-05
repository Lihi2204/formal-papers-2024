module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christo Kurisummoottil Thomas, Walid Saad,
   "Hypergame Theory for Decentralized Resource Allocation in Multi-user Semantic
   Communications", arXiv:2409.17985 (v1), https://arxiv.org/abs/2409.17985. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17985.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw

import PaperLib.Probability.GaussianTail.MillsRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reasoning Delay Tail Bound (Lemma 1)

This module formalizes Lemma 1 from Section III-B of `arXiv:2409.17985v1` (*Hypergame Theory for
Decentralized Resource Allocation in Multi-user Semantic Communications* by Christo Kurisummoottil
Thomas and Walid Saad), proving the Gaussian two-sided tail Chernoff bound and applying it to
upper bound the reasoning success probability $P(\tau_{kj} \le \tau^{\mathrm{max}})$ under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_17985.gaussianReal_ge_le_half_exp`: one-sided Gaussian tail bound
  $P(h \ge \sigma x) \le \frac{1}{2} e^{-x^2 / 2}$ for $h \sim \mathcal{N}(0, \sigma^2)$ with
  $\sigma > 0$ and $x \ge 0$.
- `Papers.arxiv_2409_17985.gaussianReal_abs_ge_le_exp`: two-sided Gaussian tail bound
  $P(|h| \ge \sigma x) \le e^{-x^2 / 2}$ for $h \sim \mathcal{N}(0, \sigma^2)$ with
  $\sigma > 0$ and $x \ge 0$.
- `Papers.arxiv_2409_17985.SemanticNetwork.beta1`,
  `Papers.arxiv_2409_17985.SemanticNetwork.beta2`,
  `Papers.arxiv_2409_17985.SemanticNetwork.thresholdXkj`: delay decomposition terms
  $\beta_{kj}(1)$, $\beta_{kj}(2)$ and threshold $x_{kj}$ from Lemma 1.
- `Papers.arxiv_2409_17985.SemanticNetwork.reasoningDelay_eq_beta1_add_beta2_div`: exact
  decomposition $\tau_{kj}(h) = \beta_{kj}(1) + \beta_{kj}(2) / R_j(|h|)$.
- `Papers.arxiv_2409_17985.SemanticNetwork.lemma1_reasoningSuccessProb_le`: Lemma 1 upper bound
  $P(\tau_{kj} \le \tau^{\mathrm{max}}) \le e^{-x_{kj}^2 / 2}$ for $\beta_{kj}(1) <
  \tau^{\mathrm{max}}$.
- `Papers.arxiv_2409_17985.SemanticNetwork.lemma1_reasoningSuccessProb_eq_zero_of_lt`: exact
  vanishing $P(\tau_{kj} \le \tau^{\mathrm{max}}) = 0$ when $\tau^{\mathrm{max}} < \beta_{kj}(1)$.
- `Papers.arxiv_2409_17985.exampleNetwork_lemma1_nonvacuous`: concrete instantiation on
  `exampleNetwork`.
- `Papers.arxiv_2409_17985.lemma1_nontrivial_tail_witness`: strict CC-offloading witness on
  `(ℝ, gaussianReal 0 1)` with `0 < thresholdXkj` and bound `< 1`.

## Source correspondence

- `main.tex:465-482` (`Lemma1`): `SemanticNetwork.beta1`, `SemanticNetwork.beta2`,
  `SemanticNetwork.thresholdXkj`, `SemanticNetwork.reasoningSuccessProb_eq_abs_ge`,
  `SemanticNetwork.lemma1_reasoningSuccessProb_le`.
- Index typo note: `main.tex:468,477` write $P_i$ and $h_i$ for RX $j$'s power $P_j$ and
  channel coefficient $h_j$ from `eq_utility_delay` (`main.tex:359,440`); `thresholdXkj` uses
  `net.rxPower j`.
-/

public section

namespace Papers.arxiv_2409_17985

open Finset MeasureTheory ProbabilityTheory Convexity

open scoped NNReal

section GaussianTail

private theorem gaussianReal_zero_one_Ici_le {x : ℝ} (hx : 0 ≤ x) :
    (gaussianReal 0 1).real (Set.Ici x) ≤ (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 2) := by
  have : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hzero : (gaussianReal (0 : ℝ) 1).real {x} = 0 := by simp [measureReal_def]
  have hIci_le : (gaussianReal (0 : ℝ) 1).real (Set.Ici x) ≤
      (gaussianReal (0 : ℝ) 1).real (Set.Ioi x) := by
    have hsub : Set.Ici x ⊆ {x} ∪ Set.Ioi x := fun t ht ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    calc (gaussianReal (0 : ℝ) 1).real (Set.Ici x)
      _ ≤ (gaussianReal (0 : ℝ) 1).real ({x} ∪ Set.Ioi x) := measureReal_mono hsub
      _ ≤ (gaussianReal (0 : ℝ) 1).real {x} + (gaussianReal (0 : ℝ) 1).real (Set.Ioi x) :=
        measureReal_union_le _ _
      _ = (gaussianReal (0 : ℝ) 1).real (Set.Ioi x) := by rw [hzero, zero_add]
  have hIci_eq : (gaussianReal (0 : ℝ) 1).real (Set.Ici x) = gaussianQ x := by
    rw [gaussianQ_eq_measureReal_Ioi]
    exact le_antisymm hIci_le (measureReal_mono Set.Ioi_subset_Ici_self)
  rw [hIci_eq]
  exact gaussianQ_le_half_mul_exp_neg_sq_div_two hx

/-- One-sided Gaussian tail Chernoff bound: for `h ~ N(0, σ²)` with `0 < σ` and `0 ≤ x`,
`P(σ * x ≤ h) ≤ (1 / 2) * exp (-x² / 2)`. -/
theorem gaussianReal_ge_le_half_exp {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {h : ℝ | σ * x ≤ h} ≤
      (1 / 2 : ℝ) * Real.exp (-x ^ 2 / 2) := by
  have hmap : (gaussianReal (0 : ℝ) 1).map (σ * ·) =
      gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [gaussianReal_map_const_mul σ, mul_zero, mul_one]
    congr 1
  have hm : MeasurableSet {h : ℝ | σ * x ≤ h} :=
    measurableSet_le measurable_const measurable_id
  have hpre : (σ * ·) ⁻¹' {h : ℝ | σ * x ≤ h} = Set.Ici x := by
    ext z
    exact mul_le_mul_iff_right₀ hσ
  rw [← hmap, map_measureReal_apply (measurable_const_mul σ) hm, hpre]
  exact gaussianReal_zero_one_Ici_le hx

/-- Two-sided Gaussian tail Chernoff bound: for `h ~ N(0, σ²)` with `0 < σ` and `0 ≤ x`,
`P(σ * x ≤ |h|) ≤ exp (-x² / 2)`. -/
theorem gaussianReal_abs_ge_le_exp {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {h : ℝ | σ * x ≤ |h|} ≤ Real.exp (-x ^ 2 / 2) := by
  have hmap : (gaussianReal (0 : ℝ) 1).map (σ * ·) =
      gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ := by
    rw [gaussianReal_map_const_mul σ, mul_zero, mul_one]
    congr 1
  have hm : MeasurableSet {h : ℝ | σ * x ≤ |h|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hpre : (σ * ·) ⁻¹' {h : ℝ | σ * x ≤ |h|} = {z : ℝ | x ≤ |z|} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_mul, abs_of_pos hσ]
    exact mul_le_mul_iff_right₀ hσ
  have hsub : {z : ℝ | x ≤ |z|} ⊆ Set.Ici x ∪ Set.Iic (-x) := fun z hz ↦ by
    rcases le_or_gt 0 z with hz0 | hz0
    · exact Or.inl (by simpa [abs_of_nonneg hz0] using hz)
    · refine Or.inr ?_
      have habs : |z| = -z := abs_of_neg hz0
      have hz' : x ≤ -z := by simpa [habs] using hz
      exact Set.mem_Iic.mpr (by linarith)
  have hneg : (gaussianReal (0 : ℝ) 1).real (Set.Iic (-x)) =
      (gaussianReal (0 : ℝ) 1).real (Set.Ici x) := by
    have hmap_neg : (gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    calc (gaussianReal (0 : ℝ) 1).real (Set.Iic (-x))
      _ = ((gaussianReal (0 : ℝ) 1).map (fun z : ℝ ↦ -z)).real (Set.Iic (-x)) := by
        rw [hmap_neg]
      _ = (gaussianReal (0 : ℝ) 1).real ((fun z : ℝ ↦ -z) ⁻¹' Set.Iic (-x)) :=
        map_measureReal_apply measurable_neg measurableSet_Iic
      _ = (gaussianReal (0 : ℝ) 1).real (Set.Ici x) := by
        congr 1; ext z; simp
  have htail := gaussianReal_zero_one_Ici_le hx
  calc (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {h : ℝ | σ * x ≤ |h|}
    _ = (gaussianReal 0 1).real {z : ℝ | x ≤ |z|} := by
      rw [← hmap, map_measureReal_apply (measurable_const_mul σ) hm, hpre]
    _ ≤ (gaussianReal 0 1).real (Set.Ici x ∪ Set.Iic (-x)) := measureReal_mono hsub
    _ ≤ (gaussianReal 0 1).real (Set.Ici x) + (gaussianReal 0 1).real (Set.Iic (-x)) :=
      measureReal_union_le _ _
    _ = 2 * (gaussianReal 0 1).real (Set.Ici x) := by rw [hneg, two_mul]
    _ ≤ 2 * ((1 / 2 : ℝ) * Real.exp (-x ^ 2 / 2)) := by linarith
    _ = Real.exp (-x ^ 2 / 2) := by ring

end GaussianTail

namespace SemanticNetwork

variable {ιK ιJ ιD ιA ιC : Type*}

/-- Computing-only delay term $\beta_{kj}(1)$ combining local reasoning delay and CC server
processing delay (`main.tex:474`). -/
noncomputable def beta1 [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) : ℝ :=
  (∑ r : ιD, net.channelLik k j r * (πf j k).weights 1 * (net.cycles k j r / net.localCap j)) +
    (∑ r : ιD, net.channelLik k j r * (πf j k).weights 2 * (net.cycles k j r / net.ccReserved j))

/-- Definitional formula for `beta1`. -/
theorem beta1_def [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) :
    net.beta1 πf k j =
      (∑ r : ιD,
        net.channelLik k j r * (πf j k).weights 1 * (net.cycles k j r / net.localCap j)) +
      (∑ r : ιD,
        net.channelLik k j r * (πf j k).weights 2 * (net.cycles k j r / net.ccReserved j)) := by
  rfl

/-- `beta1` is nonnegative under standing nonnegativity assumptions. -/
theorem beta1_nonneg [Fintype ιD] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (hp : ∀ k j r, 0 ≤ net.channelLik k j r) (hF : ∀ k j r, 0 ≤ net.cycles k j r)
    (hFloc : ∀ j, 0 ≤ net.localCap j) (hd : ∀ j, 0 ≤ net.ccReserved j)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) :
    0 ≤ net.beta1 πf k j := by
  rw [beta1_def]
  refine add_nonneg (Finset.sum_nonneg fun r _ ↦ ?_) (Finset.sum_nonneg fun r _ ↦ ?_)
  · exact mul_nonneg (mul_nonneg (hp k j r) ((πf j k).nonneg 1))
      (div_nonneg (hF k j r) (hFloc j))
  · exact mul_nonneg (mul_nonneg (hp k j r) ((πf j k).nonneg 2))
      (div_nonneg (hF k j r) (hd j))

/-- Offloaded bit-volume coefficient $\beta_{kj}(2)$ for CC reasoning (`main.tex:474`). -/
noncomputable def beta2 [Fintype ιD] [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) : ℝ :=
  ∑ r : ιD,
    net.channelLik k j r * (πf j k).weights 2 * (net.relevance k j r * net.txExpectedBits πl k r)

/-- Definitional formula for `beta2`. -/
theorem beta2_def [Fintype ιD] [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) :
    net.beta2 πl πf k j =
      ∑ r : ιD,
        net.channelLik k j r * (πf j k).weights 2 *
          (net.relevance k j r * net.txExpectedBits πl k r) := by
  rfl

/-- `beta2` is nonnegative under standing nonnegativity assumptions. -/
theorem beta2_nonneg [Fintype ιD] [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (hp : ∀ k j r, 0 ≤ net.channelLik k j r) (hw : ∀ k j r, 0 ≤ net.relevance k j r)
    (hbits : ∀ a, 0 ≤ net.txBits a) (πl : ιK → ιD → StdSimplex ℝ ιA)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) :
    0 ≤ net.beta2 πl πf k j := by
  rw [beta2_def]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg (mul_nonneg (hp k j r) ((πf j k).nonneg 2))
      (mul_nonneg (hw k j r) (net.txExpectedBits_nonneg hbits πl k r))

/-- Exact decomposition of `reasoningDelay` into computing-only delay `beta1` and offloaded
communication delay `beta2 / linkRate` (`main.tex:474`). -/
theorem reasoningDelay_eq_beta1_add_beta2_div [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ) (h : ℝ) :
    net.reasoningDelay πl πf k j h =
      net.beta1 πf k j +
        net.beta2 πl πf k j / linkRate net.bandwidth (net.rxPower j) net.noisePSD h := by
  rw [reasoningDelay_def, beta1_def, beta2_def, Finset.sum_div]
  have hsplit :
      (∑ r : ιD, net.channelLik k j r * (πf j k).weights 2 *
        (net.relevance k j r * net.txExpectedBits πl k r /
          linkRate net.bandwidth (net.rxPower j) net.noisePSD h +
        net.cycles k j r / net.ccReserved j)) =
      (∑ r : ιD, net.channelLik k j r * (πf j k).weights 2 *
        (net.relevance k j r * net.txExpectedBits πl k r) /
          linkRate net.bandwidth (net.rxPower j) net.noisePSD h) +
      (∑ r : ιD, net.channelLik k j r * (πf j k).weights 2 *
        (net.cycles k j r / net.ccReserved j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hsplit]
  ring

/-- Normalized Gaussian tail threshold $x_{kj}$ from Lemma 1 (`main.tex:468`), using
`net.rxPower j` for the paper's `P_i` index typo. -/
noncomputable def thresholdXkj [Fintype ιD] [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) : ℝ :=
  net.noisePSD * net.bandwidth *
    ((2 : ℝ) ^ (net.beta2 πl πf k j / (net.bandwidth * (net.delayMax - net.beta1 πf k j))) - 1) /
    (net.rxPower j * net.channelScale)

/-- Definitional formula for `thresholdXkj`. -/
theorem thresholdXkj_def [Fintype ιD] [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) :
    net.thresholdXkj πl πf k j =
      net.noisePSD * net.bandwidth *
        ((2 : ℝ) ^ (net.beta2 πl πf k j /
          (net.bandwidth * (net.delayMax - net.beta1 πf k j))) - 1) /
        (net.rxPower j * net.channelScale) := by
  rfl

/-- `thresholdXkj` vanishes whenever `beta2 = 0`. -/
@[simp]
theorem thresholdXkj_eq_zero_of_beta2_eq_zero [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC) (πl : ιK → ιD → StdSimplex ℝ ιA)
    (πf : ιJ → ιK → StdSimplex ℝ (Fin 4)) (k : ιK) (j : ιJ)
    (hβ₂ : net.beta2 πl πf k j = 0) :
    net.thresholdXkj πl πf k j = 0 := by
  simp [thresholdXkj_def, hβ₂]

/-- `thresholdXkj` is nonnegative under standing positivity and `beta1 < delayMax`. -/
theorem thresholdXkj_nonneg [Fintype ιD] [Fintype ιA] (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (hB : 0 < net.bandwidth) (hP : 0 < net.rxPower j)
    (hN₀ : 0 < net.noisePSD) (hσ : 0 < net.channelScale)
    (hβ₂ : 0 ≤ net.beta2 πl πf k j) (hβ₁ : net.beta1 πf k j < net.delayMax) :
    0 ≤ net.thresholdXkj πl πf k j := by
  rw [thresholdXkj_def]
  have hexp : 0 ≤ net.beta2 πl πf k j / (net.bandwidth * (net.delayMax - net.beta1 πf k j)) :=
    div_nonneg hβ₂ (mul_pos hB (sub_pos.mpr hβ₁)).le
  have hpow : 1 ≤ (2 : ℝ) ^
      (net.beta2 πl πf k j / (net.bandwidth * (net.delayMax - net.beta1 πf k j))) :=
    Real.one_le_rpow (by norm_num) hexp
  refine div_nonneg (mul_nonneg (mul_pos hN₀ hB).le (sub_nonneg.mpr hpow))
    (mul_pos hP hσ).le

/-- Exact equivalence between the delay deadline `reasoningDelay ≤ delayMax` and the channel
magnitude threshold `σ * x_{kj} ≤ |h|` for nonzero `h` when `beta1 < delayMax`. -/
theorem reasoningDelay_le_iff_abs_ge [Fintype ιD] [Fintype ιA]
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (hB : 0 < net.bandwidth) (hP : 0 < net.rxPower j)
    (hN₀ : 0 < net.noisePSD) (hσ : 0 < net.channelScale)
    (hβ₁ : net.beta1 πf k j < net.delayMax) {h : ℝ} (hh : h ≠ 0) :
    net.reasoningDelay πl πf k j h ≤ net.delayMax ↔
      net.channelScale * net.thresholdXkj πl πf k j ≤ |h| := by
  have hR_pos : 0 < linkRate net.bandwidth (net.rxPower j) net.noisePSD h :=
    linkRate_pos hB hP hN₀ hh
  have hτ_pos : 0 < net.delayMax - net.beta1 πf k j := sub_pos.mpr hβ₁
  have harg_pos : 0 < 1 + |h| * net.rxPower j / (net.noisePSD * net.bandwidth) := by
    have : 0 < |h| * net.rxPower j / (net.noisePSD * net.bandwidth) :=
      div_pos (mul_pos (abs_pos.mpr hh) hP) (mul_pos hN₀ hB)
    linarith
  have hthresh : net.channelScale * net.thresholdXkj πl πf k j =
      net.noisePSD * net.bandwidth *
        ((2 : ℝ) ^ (net.beta2 πl πf k j /
          (net.bandwidth * (net.delayMax - net.beta1 πf k j))) - 1) /
        net.rxPower j := by
    rw [thresholdXkj_def]
    field_simp
  rw [reasoningDelay_eq_beta1_add_beta2_div, hthresh]
  calc net.beta1 πf k j +
        net.beta2 πl πf k j / linkRate net.bandwidth (net.rxPower j) net.noisePSD h ≤ net.delayMax
    _ ↔ net.beta2 πl πf k j / linkRate net.bandwidth (net.rxPower j) net.noisePSD h ≤
          net.delayMax - net.beta1 πf k j := le_sub_iff_add_le'.symm
    _ ↔ net.beta2 πl πf k j ≤
          (net.delayMax - net.beta1 πf k j) *
            linkRate net.bandwidth (net.rxPower j) net.noisePSD h := div_le_iff₀ hR_pos
    _ ↔ net.beta2 πl πf k j / (net.delayMax - net.beta1 πf k j) ≤
          linkRate net.bandwidth (net.rxPower j) net.noisePSD h := (div_le_iff₀' hτ_pos).symm
    _ ↔ net.beta2 πl πf k j / (net.delayMax - net.beta1 πf k j) ≤
          net.bandwidth *
            Real.logb 2 (1 + |h| * net.rxPower j / (net.noisePSD * net.bandwidth)) := by
        rw [linkRate_def]
    _ ↔ net.beta2 πl πf k j / (net.delayMax - net.beta1 πf k j) / net.bandwidth ≤
          Real.logb 2 (1 + |h| * net.rxPower j / (net.noisePSD * net.bandwidth)) :=
        (div_le_iff₀' hB).symm
    _ ↔ net.beta2 πl πf k j / (net.bandwidth * (net.delayMax - net.beta1 πf k j)) ≤
          Real.logb 2 (1 + |h| * net.rxPower j / (net.noisePSD * net.bandwidth)) := by
        rw [div_div, mul_comm (net.delayMax - net.beta1 πf k j) net.bandwidth]
    _ ↔ (2 : ℝ) ^ (net.beta2 πl πf k j / (net.bandwidth * (net.delayMax - net.beta1 πf k j))) ≤
          1 + |h| * net.rxPower j / (net.noisePSD * net.bandwidth) :=
        Real.le_logb_iff_rpow_le (by norm_num) harg_pos
    _ ↔ (2 : ℝ) ^ (net.beta2 πl πf k j /
            (net.bandwidth * (net.delayMax - net.beta1 πf k j))) - 1 ≤
          |h| * net.rxPower j / (net.noisePSD * net.bandwidth) := sub_le_iff_le_add'.symm
    _ ↔ net.noisePSD * net.bandwidth *
          ((2 : ℝ) ^ (net.beta2 πl πf k j /
            (net.bandwidth * (net.delayMax - net.beta1 πf k j))) - 1) ≤
          |h| * net.rxPower j := by
        rw [le_div_iff₀ (mul_pos hN₀ hB), mul_comm]
    _ ↔ net.noisePSD * net.bandwidth *
          ((2 : ℝ) ^ (net.beta2 πl πf k j /
            (net.bandwidth * (net.delayMax - net.beta1 πf k j))) - 1) / net.rxPower j ≤ |h| :=
        (div_le_iff₀ hP).symm

/-- Exact probability equality from the proof of Lemma 1 (`main.tex:477`): when `h_j` has a
centered Gaussian law with positive scale `net.channelScale` and `beta1 < delayMax`,
`P(τ_{kj} ≤ τ^{max}) = P(|h_j| ≥ σ * x_{kj})`. -/
theorem reasoningSuccessProb_eq_abs_ge [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (h_j : Ω → ℝ)
    (hLaw : HasLaw h_j
      (gaussianReal 0 ⟨net.channelScale ^ 2, sq_nonneg net.channelScale⟩) μ)
    (hStand : net.StandingAssumptions) (hβ₁ : net.beta1 πf k j < net.delayMax) :
    μ.real {ω | net.reasoningDelay πl πf k j (h_j ω) ≤ net.delayMax} =
      μ.real {ω | net.channelScale * net.thresholdXkj πl πf k j ≤ |h_j ω|} := by
  rcases (standingAssumptions_iff net).mp hStand with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hB, hP, hN₀, hσ, _, _, _, _, _, _, _, _, _, _⟩
  have hvar_ne : (⟨net.channelScale ^ 2, sq_nonneg net.channelScale⟩ : ℝ≥0) ≠ 0 := by
    intro h0
    have h0' : net.channelScale ^ 2 = 0 := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h0
    exact (sq_pos_of_pos hσ).ne' h0'
  let γ : Measure ℝ := gaussianReal 0 ⟨net.channelScale ^ 2, sq_nonneg net.channelScale⟩
  have : IsProbabilityMeasure γ := instIsProbabilityMeasureGaussianReal _ _
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal hvar_ne
  let S : Set ℝ := {h : ℝ | net.channelScale * net.thresholdXkj πl πf k j ≤ |h|}
  have hmS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have hset : {h : ℝ | net.reasoningDelay πl πf k j h ≤ net.delayMax} = {0} ∪ S := by
    ext h
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, S]
    by_cases hh : h = 0
    · subst hh
      have h0 : net.reasoningDelay πl πf k j 0 ≤ net.delayMax := by
        rw [reasoningDelay_eq_beta1_add_beta2_div]
        have hR0 : linkRate net.bandwidth (net.rxPower j) net.noisePSD 0 = 0 := by
          simp [linkRate_def]
        rw [hR0, div_zero, add_zero]
        exact hβ₁.le
      simp [h0]
    · constructor
      · intro hdel
        exact Or.inr ((net.reasoningDelay_le_iff_abs_ge πl πf k j hB (hP j) hN₀ hσ hβ₁ hh).mp
          hdel)
      · rintro (rfl | hge)
        · exact absurd rfl hh
        · exact (net.reasoningDelay_le_iff_abs_ge πl πf k j hB (hP j) hN₀ hσ hβ₁ hh).mpr hge
  have hmL : MeasurableSet {h : ℝ | net.reasoningDelay πl πf k j h ≤ net.delayMax} := by
    rw [hset]
    exact (measurableSet_singleton 0).union hmS
  have hγ0 : γ.real {0} = 0 := by simp [measureReal_def]
  have hγ_eq : γ.real ({0} ∪ S) = γ.real S := by
    refine le_antisymm ?_ (measureReal_mono Set.subset_union_right (measure_ne_top γ _))
    calc γ.real ({0} ∪ S)
      _ ≤ γ.real {0} + γ.real S := measureReal_union_le _ _
      _ = γ.real S := by rw [hγ0, zero_add]
  rw [hLaw.measureReal_eq hmL, hset, hγ_eq, ← hLaw.measureReal_eq hmS]

/-- **Lemma 1 (`main.tex:465-482`)**: Under standing assumptions and `beta1 < delayMax`, if
`h_j` is distributed as `N(0, σ²)` with `σ = net.channelScale`, then the reasoning success
probability satisfies `P(τ_{kj} ≤ τ^{max}) ≤ exp (-x_{kj}² / 2)`. -/
theorem lemma1_reasoningSuccessProb_le [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (h_j : Ω → ℝ)
    (hLaw : HasLaw h_j
      (gaussianReal 0 ⟨net.channelScale ^ 2, sq_nonneg net.channelScale⟩) μ)
    (hStand : net.StandingAssumptions) (hβ₁ : net.beta1 πf k j < net.delayMax) :
    μ.real {ω | net.reasoningDelay πl πf k j (h_j ω) ≤ net.delayMax} ≤
      Real.exp (-(net.thresholdXkj πl πf k j) ^ 2 / 2) := by
  rcases (standingAssumptions_iff net).mp hStand with
    ⟨_, _, _, _, _, _, hw, _, _, _, _, _, hB, hP, hN₀, hσ, _, _, _, _, _, _, _, hbits, hp, _⟩
  have hβ₂ : 0 ≤ net.beta2 πl πf k j :=
    net.beta2_nonneg (fun a b c ↦ (hp a b c).1) (fun a b c ↦ (hw a b c).1) hbits πl πf k j
  have hx : 0 ≤ net.thresholdXkj πl πf k j :=
    net.thresholdXkj_nonneg πl πf k j hB (hP j) hN₀ hσ hβ₂ hβ₁
  have hm : MeasurableSet {h : ℝ | net.channelScale * net.thresholdXkj πl πf k j ≤ |h|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  rw [net.reasoningSuccessProb_eq_abs_ge μ πl πf k j h_j hLaw hStand hβ₁, hLaw.measureReal_eq hm]
  exact gaussianReal_abs_ge_le_exp hσ hx

/-- Complementary regime of Lemma 1: whenever the computing-only delay `beta1` strictly exceeds
`delayMax`, reasoning never completes within the deadline and the success probability is `0`. -/
theorem lemma1_reasoningSuccessProb_eq_zero_of_lt
    [Fintype ιK] [Fintype ιJ] [Fintype ιD] [Fintype ιA]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (net : SemanticNetwork ιK ιJ ιD ιA ιC)
    (πl : ιK → ιD → StdSimplex ℝ ιA) (πf : ιJ → ιK → StdSimplex ℝ (Fin 4))
    (k : ιK) (j : ιJ) (h_j : Ω → ℝ)
    (hStand : net.StandingAssumptions) (hβ₁ : net.delayMax < net.beta1 πf k j) :
    μ.real {ω | net.reasoningDelay πl πf k j (h_j ω) ≤ net.delayMax} = 0 := by
  rcases (standingAssumptions_iff net).mp hStand with
    ⟨_, _, _, _, _, _, hw, _, _, _, _, _, hB, hP, hN₀, _, _, _, _, _, _, _, _, hbits, hp, _⟩
  have hβ₂ : 0 ≤ net.beta2 πl πf k j :=
    net.beta2_nonneg (fun a b c ↦ (hp a b c).1) (fun a b c ↦ (hw a b c).1) hbits πl πf k j
  have hempty : {ω | net.reasoningDelay πl πf k j (h_j ω) ≤ net.delayMax} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    rw [reasoningDelay_eq_beta1_add_beta2_div]
    have hR : 0 ≤ linkRate net.bandwidth (net.rxPower j) net.noisePSD (h_j ω) :=
      linkRate_nonneg hB (hP j).le hN₀ (h_j ω)
    linarith [div_nonneg hβ₂ hR]
  rw [hempty, measureReal_empty]

end SemanticNetwork

section ConcreteWitness

/-- Non-vacuity instantiation of Lemma 1 on `exampleNetwork`: under a standard Gaussian channel
scaled by `exampleNetwork.channelScale`, there exist jointly feasible TX and RX strategies
satisfying `beta1 < delayMax` and Lemma 1's exponential tail upper bound. -/
theorem exampleNetwork_lemma1_nonvacuous :
    ∃ (πl : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2))
      (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
      exampleNetwork.IsTxFeasible πl ∧ exampleNetwork.IsRxFeasible πf ∧
      exampleNetwork.beta1 πf 0 0 < exampleNetwork.delayMax ∧
      HasLaw (fun z : ℝ ↦ exampleNetwork.channelScale * z)
        (gaussianReal 0 ⟨exampleNetwork.channelScale ^ 2, sq_nonneg _⟩)
        (gaussianReal 0 1) ∧
      (gaussianReal 0 1).real
        {z : ℝ | exampleNetwork.reasoningDelay πl πf 0 0 (exampleNetwork.channelScale * z) ≤
          exampleNetwork.delayMax} ≤
        Real.exp (-(exampleNetwork.thresholdXkj πl πf 0 0) ^ 2 / 2) := by
  obtain ⟨hStand, πl, _, hTx, _⟩ := exampleNetwork_standingAssumptions
  rcases (SemanticNetwork.standingAssumptions_iff exampleNetwork).mp hStand with
    ⟨_, _, _, _, _, _, _, _, hFloc, hFcc, _, _, _, _, _, _, _, _, _, hτ, _, _, _, _, _, _⟩
  let πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 0
  have hRx : exampleNetwork.IsRxFeasible πf := by
    rw [SemanticNetwork.isRxFeasible_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [SemanticNetwork.rxLocalComputeLoad_def]
      simp [πf, StdSimplex.weights_single, (hFloc j).le]
    · rw [SemanticNetwork.rxCcComputeLoad_def]
      have hcc0 : 0 ≤ exampleNetwork.ccCap := (hFloc 0).le.trans (hFcc 0).le
      simp [πf, StdSimplex.weights_single, hcc0]
  have hβ₁ : exampleNetwork.beta1 πf 0 0 < exampleNetwork.delayMax := by
    rw [SemanticNetwork.beta1_def]
    simpa [πf, StdSimplex.weights_single] using hτ
  have hLaw : HasLaw (fun z : ℝ ↦ exampleNetwork.channelScale * z)
      (gaussianReal 0 ⟨exampleNetwork.channelScale ^ 2, sq_nonneg _⟩)
      (gaussianReal 0 1) :=
    { aemeasurable := (measurable_const_mul exampleNetwork.channelScale).aemeasurable
      map_eq := by
        rw [gaussianReal_map_const_mul, mul_zero, mul_one]
        congr 1 }
  exact ⟨πl, πf, hTx, hRx, hβ₁, hLaw,
    exampleNetwork.lemma1_reasoningSuccessProb_le (gaussianReal 0 1) πl πf 0 0
      (fun z ↦ exampleNetwork.channelScale * z) hLaw hStand hβ₁⟩

/-- Non-trivial CC-offloading witness for Lemma 1 on `(ℝ, gaussianReal 0 1)` with `id`:
there exist a standing-assumptions network, jointly feasible TX and RX strategies with
`0 < beta1 < delayMax` and `0 < beta2`, and a strictly positive threshold `0 < thresholdXkj`
so that Lemma 1 yields an upper bound strictly smaller than `1`. -/
theorem lemma1_nontrivial_tail_witness :
    ∃ (net : SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2))
      (πl : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2))
      (πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4)),
      net.StandingAssumptions ∧ net.IsTxFeasible πl ∧ net.IsRxFeasible πf ∧
      0 < net.beta1 πf 0 0 ∧ net.beta1 πf 0 0 < net.delayMax ∧
      0 < net.beta2 πl πf 0 0 ∧ 0 < net.thresholdXkj πl πf 0 0 ∧
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨net.channelScale ^ 2, sq_nonneg _⟩)
        (gaussianReal 0 1) ∧
      (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl πf 0 0 h ≤ net.delayMax} ≤
        Real.exp (-(net.thresholdXkj πl πf 0 0) ^ 2 / 2) ∧
      Real.exp (-(net.thresholdXkj πl πf 0 0) ^ 2 / 2) < 1 := by
  let net : SemanticNetwork (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 2) :=
    { relevance := fun _ _ _ ↦ 1 / 2
      cycles := fun _ _ _ ↦ 1
      localCap := fun _ ↦ 10
      ccCap := 100
      ccReserved := fun _ ↦ 20
      bandwidth := 10
      rxPower := fun _ ↦ 1
      noisePSD := 1
      channelScale := 1
      symbolPeriod := 1
      dropPenalty := 2
      failPenalty := 3
      delayMax := 10
      alpha1 := 1 / 2
      alpha2 := 1 / 2
      txBits := fun a ↦ (a.val : ℝ) + 1
      channelDist := fun _ _ _ ↦ StdSimplex.barycenter
      channelLik := fun _ _ _ ↦ 1 / 2
      modeError := fun _ _ _ _ ↦ 1 }
  let πl : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 2) := fun _ _ ↦ StdSimplex.single 0
  let πf : Fin 2 → Fin 2 → StdSimplex ℝ (Fin 4) := fun _ _ ↦ StdSimplex.single 2
  have hStand : net.StandingAssumptions := by
    rw [SemanticNetwork.standingAssumptions_iff]
    refine ⟨⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, ⟨0⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals norm_num [net]
  have hTx : net.IsTxFeasible πl := by
    rw [SemanticNetwork.isTxFeasible_iff, SemanticNetwork.networkWeightedBits_def]
    simp [net, πl, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single]
    norm_num
  have hRx : net.IsRxFeasible πf := by
    simp only [SemanticNetwork.isRxFeasible_iff, SemanticNetwork.rxLocalComputeLoad_def,
      SemanticNetwork.rxCcComputeLoad_def, net, πf, StdSimplex.weights_single]
    norm_num
  have hβ₁_pos : 0 < net.beta1 πf 0 0 := by
    rw [SemanticNetwork.beta1_def]
    simp [net, πf, StdSimplex.weights_single]
  have hβ₁_lt : net.beta1 πf 0 0 < net.delayMax := by
    rw [SemanticNetwork.beta1_def]
    simp [net, πf, StdSimplex.weights_single]
    norm_num
  have hβ₂_pos : 0 < net.beta2 πl πf 0 0 := by
    rw [SemanticNetwork.beta2_def]
    simp [net, πl, πf, SemanticNetwork.txExpectedBits_def, StdSimplex.weights_single]
  have hx_pos : 0 < net.thresholdXkj πl πf 0 0 := by
    rw [SemanticNetwork.thresholdXkj_def]
    have hpow : (1 : ℝ) <
        (2 : ℝ) ^ (net.beta2 πl πf 0 0 / (net.bandwidth * (net.delayMax - net.beta1 πf 0 0))) :=
      Real.one_lt_rpow (by norm_num)
        (div_pos hβ₂_pos (mul_pos (by norm_num [net]) (sub_pos.mpr hβ₁_lt)))
    have hnum : 0 < net.noisePSD * net.bandwidth *
        ((2 : ℝ) ^ (net.beta2 πl πf 0 0 /
          (net.bandwidth * (net.delayMax - net.beta1 πf 0 0))) - 1) :=
      mul_pos (by norm_num [net]) (sub_pos.mpr hpow)
    exact div_pos hnum (by norm_num [net])
  have hLaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ⟨net.channelScale ^ 2, sq_nonneg _⟩)
      (gaussianReal 0 1) := by
    have hvar : (⟨net.channelScale ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by
      ext
      norm_num [net]
    rw [hvar]
    exact HasLaw.id
  have hbound :
      (gaussianReal 0 1).real {h : ℝ | net.reasoningDelay πl πf 0 0 h ≤ net.delayMax} ≤
        Real.exp (-(net.thresholdXkj πl πf 0 0) ^ 2 / 2) := by
    simpa using net.lemma1_reasoningSuccessProb_le (gaussianReal 0 1) πl πf 0 0 id
      hLaw hStand hβ₁_lt
  have hlt1 : Real.exp (-(net.thresholdXkj πl πf 0 0) ^ 2 / 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hsq : 0 < (net.thresholdXkj πl πf 0 0) ^ 2 := sq_pos_of_pos hx_pos
    linarith
  exact ⟨net, πl, πf, hStand, hTx, hRx, hβ₁_pos, hβ₁_lt, hβ₂_pos, hx_pos, hLaw, hbound, hlt1⟩

end ConcreteWitness

end Papers.arxiv_2409_17985
