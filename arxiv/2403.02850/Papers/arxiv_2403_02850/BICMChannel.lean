module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gastón De Boni Rovella, Meryem Benammar,
   Tarik Benaddi, Hugo Meric, "Scalable Syndrome-based Neural Decoders for Bit-Interleaved Coded
   Modulations", arXiv:2403.02850 (v1), https://arxiv.org/abs/2403.02850. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02850.ChannelModel

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Ring

/-!
# BICM Equivalent Channel Models and Hard-Decision Factorization

This module formalizes Section II-B.1 (Lemma 1) and Part 1 of Theorem 1 (Section II-B.2 and
Appendix A) from De Boni Rovella et al. (`arXiv:2403.02850v1`) inside
`namespace Papers.«arxiv-2403.02850»`:

1. **Lemma 1 (Eqs. (4)–(5))**: marginalization of the uniform $(S, X)$ BICM mixture
   (`bicmJointSymbolMeasure_snd_snd`), single-letter and block symbol/LLR channel measures and
   densities (`bicmChannelMeasure`, `bicmChannelPDF`, `bicmLLRChannelMeasure`,
   `bicmBlockLLRMeasure`, `bicmBlockChannelPDF`, `bicmBlockLLRChannelPDF`).
2. **Theorem 1 Part 1 (Eq. (6))**: unconditional hard-decision normalization
   (`posHardDecisionProb_add_eq_one`, `posHardDecisionProb_exactDecisionRegion_add_eq_one`),
   memoryless hard-decision factorization (`bicmBlockHardDecisionMeasure_eq_pi` via
   `Measure.pi_map_pi` and `bicmHardDecisionBlockPMF_eq_prod`), and exact decision-region
   measure bridge (`posHardDecisionProb_exact_eq_measure`).

## Main declarations

- `Papers.«arxiv-2403.02850».bicmChannelMeasure`, `Papers.«arxiv-2403.02850».bicmChannelPDF`
- `Papers.«arxiv-2403.02850».bicmJointSymbolMeasure`,
  `Papers.«arxiv-2403.02850».bicmJointSymbolMeasure_snd_snd`
- `Papers.«arxiv-2403.02850».bicmLLRChannelMeasure`, `Papers.«arxiv-2403.02850».bicmBlockLLRMeasure`
- `Papers.«arxiv-2403.02850».posHardDecisionProb`, `Papers.«arxiv-2403.02850».bicmHardDecisionPMF`
- `Papers.«arxiv-2403.02850».bicmHardDecisionBlockPMF_eq_prod`,
  `Papers.«arxiv-2403.02850».bicmBlockHardDecisionMeasure_eq_pi`

## Source correspondence

From `ICMLCN_v2.tex` (`arXiv:2403.02850v1`):
- Section II-B.1, Lemma 1 (Eqs. (4)–(5)): `bicmChannelMeasure`, `bicmChannelPDF`,
  `bicmJointSymbolMeasure_snd_snd`, `bicmChannelPDF_eq_constellation_sum`,
  `bicmLLRChannelMeasure`, `bicmLLRChannelPDF`, `bicmBlockChannelPDF`,
  `bicmBlockLLRChannelPDF`.
- Section II-B.2, Theorem 1 Part 1 (Eq. (6)) & Appendix A Eqs. (20)–(24):
  `posHardDecisionProb`, `posHardDecisionProb_add_eq_one`,
  `posHardDecisionProb_exactDecisionRegion_add_eq_one`, `bicmHardDecisionPMF`,
  `bicmHardDecisionBlockPMF_eq_prod`, `bicmBlockHardDecisionMeasure_eq_pi`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators ENNReal

namespace Papers.arxiv_2403_02850

section BICMChannelModels

variable {m n : ℕ}

private lemma withDensity_finset_sum {ι α : Type*} [MeasurableSpace α] (ν : Measure α)
    (S : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ x, Measurable (f x)) :
    ν.withDensity (fun y ↦ ∑ x ∈ S, f x y) = ∑ x ∈ S, ν.withDensity (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha, ← ih]
    exact withDensity_add_left (hf a) (fun y ↦ ∑ x ∈ s, f x y)

private lemma measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α]
    (S : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ x ∈ S, μ x) A = ∑ x ∈ S, μ x A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma measure_sum_fintype_eq_finset_sum {α : Type*} [MeasurableSpace α]
    (S : Finset ℂ) (μ : ℂ → Measure α) :
    Measure.sum (fun x : S ↦ μ x.1) = ∑ x ∈ S, μ x := by
  classical
  ext A hA
  rw [Measure.sum_apply _ hA, tsum_fintype, measure_finset_sum_apply S μ A]
  exact Finset.sum_coe_sort S (fun x ↦ μ x A)

/-- Single-letter BICM symbol-averaged channel probability measure on `ℂ`. -/
noncomputable def bicmChannelMeasure (C : ConstellationLabeling m) (σSq : ℝ)
    (c : ZMod 2) : Measure ℂ :=
  (m : ℝ≥0∞)⁻¹ • Measure.sum (fun s : Fin m ↦ posChannelMeasure C σSq s c)

theorem bicmChannelMeasure_def (C : ConstellationLabeling m) (σSq : ℝ) (c : ZMod 2) :
    bicmChannelMeasure C σSq c =
      (m : ℝ≥0∞)⁻¹ • Measure.sum (fun s : Fin m ↦ posChannelMeasure C σSq s c) := rfl

instance isProbabilityMeasure_bicmChannelMeasure (C : ConstellationLabeling m) (σSq : ℝ)
    (c : ZMod 2) : IsProbabilityMeasure (bicmChannelMeasure C σSq c) where
  measure_univ := by
    rw [bicmChannelMeasure, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr C.m_pos.ne') (ENNReal.natCast_ne_top _)

/-- Single-letter BICM channel density $P_{Y|C}(y|c)$. -/
noncomputable def bicmChannelPDF (C : ConstellationLabeling m) (σSq : ℝ)
    (c : ZMod 2) (y : ℂ) : ℝ :=
  (1 / (m : ℝ)) * ∑ s : Fin m, posChannelPDF C σSq s c y

@[simp, grind =]
theorem bicmChannelPDF_def (C : ConstellationLabeling m) (σSq : ℝ) (c : ZMod 2) (y : ℂ) :
    bicmChannelPDF C σSq c y = (1 / (m : ℝ)) * ∑ s : Fin m, posChannelPDF C σSq s c y := rfl

/-- For $\sigma^2 > 0$, `bicmChannelMeasure C σSq c` has density `bicmChannelPDF C σSq c`. -/
theorem bicmChannelMeasure_eq_withDensity (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (c : ZMod 2) :
    bicmChannelMeasure C σSq c =
      volume.withDensity (fun y ↦ ENNReal.ofReal (bicmChannelPDF C σSq c y)) := by
  have hsum_meas : Measure.sum (fun s : Fin m ↦ posChannelMeasure C σSq s c) =
      ∑ s : Fin m, posChannelMeasure C σSq s c := by
    ext A hA; rw [Measure.sum_apply _ hA, tsum_fintype, measure_finset_sum_apply]
  rw [bicmChannelMeasure, hsum_meas]
  have hwd : (∑ s : Fin m, posChannelMeasure C σSq s c) =
      volume.withDensity (fun y ↦ ∑ s : Fin m, ENNReal.ofReal (posChannelPDF C σSq s c y)) := by
    rw [withDensity_finset_sum _ _ (fun s ↦ (measurable_posChannelPDF C σSq s c).ennreal_ofReal)]
    exact Finset.sum_congr rfl fun s _ ↦ posChannelMeasure_eq_withDensity C hσ s c
  have hmeas : Measurable (fun y ↦ ∑ s : Fin m, ENNReal.ofReal (posChannelPDF C σSq s c y)) :=
    Finset.measurable_sum _ fun s _ ↦ (measurable_posChannelPDF C σSq s c).ennreal_ofReal
  rw [hwd, ← withDensity_smul _ hmeas]
  refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul, bicmChannelPDF_def, one_div]
  have hnonneg : ∀ s ∈ (Finset.univ : Finset (Fin m)), 0 ≤ posChannelPDF C σSq s c y :=
    fun s _ ↦ posChannelPDF_nonneg C σSq s c y
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr C.m_pos), ENNReal.ofReal_sum_of_nonneg hnonneg]

/-- Joint BICM single-letter measure of $(S, X, Y)$ given $C = c$ where $S \sim
\mathrm{Unif}([1:m])$, $X | (C = c, S = s) \sim \mathrm{Unif}(\mathcal{X}_c^s)$, and
$Y | X = x \sim \mathcal{CN}(x, \sigma^2)$. -/
noncomputable def bicmJointSymbolMeasure (C : ConstellationLabeling m) (σSq : ℝ)
    (c : ZMod 2) : Measure (Fin m × ℂ × ℂ) :=
  (m : ℝ≥0∞)⁻¹ • Measure.sum fun s : Fin m ↦
    ((C.subconstellation s c).card : ℝ≥0∞)⁻¹ •
      Measure.sum fun x : C.subconstellation s c ↦
        (Measure.dirac s).prod
          ((Measure.dirac x.1).prod (InformationTheory.complexGaussian1D x.1 σSq))

theorem bicmJointSymbolMeasure_def (C : ConstellationLabeling m) (σSq : ℝ) (c : ZMod 2) :
    bicmJointSymbolMeasure C σSq c =
      (m : ℝ≥0∞)⁻¹ • Measure.sum fun s : Fin m ↦
        ((C.subconstellation s c).card : ℝ≥0∞)⁻¹ •
          Measure.sum fun x : C.subconstellation s c ↦
            (Measure.dirac s).prod
              ((Measure.dirac x.1).prod (InformationTheory.complexGaussian1D x.1 σSq)) := rfl

/-- Derivation of the single-letter BICM channel measure by marginalizing $(S, X)$ out of
`bicmJointSymbolMeasure`. -/
theorem bicmJointSymbolMeasure_snd_snd (C : ConstellationLabeling m) (σSq : ℝ) (c : ZMod 2) :
    (bicmJointSymbolMeasure C σSq c).map (fun p ↦ p.2.2) = bicmChannelMeasure C σSq c := by
  ext A hA
  have hmeas : Measurable (fun p : Fin m × ℂ × ℂ ↦ p.2.2) := measurable_snd.comp measurable_snd
  rw [Measure.map_apply hmeas hA, bicmJointSymbolMeasure, bicmChannelMeasure, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, Measure.sum_apply _ (hmeas hA), Measure.sum_apply _ hA]
  congr 1
  refine tsum_congr fun s ↦ ?_
  rw [smul_apply, smul_eq_mul, posChannelMeasure_def, smul_apply, smul_eq_mul,
    Measure.sum_apply _ (hmeas hA), Measure.sum_apply _ hA]
  congr 1
  refine tsum_congr fun x ↦ ?_
  have hpre : (fun p : Fin m × ℂ × ℂ ↦ p.2.2) ⁻¹' A = Set.univ ×ˢ (Set.univ ×ˢ A) := by
    ext ⟨_, _, _⟩; simp
  rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, one_mul]

/-- Constellation sum expansion $P_{Y|C}(y|c) = \frac{1}{m \, 2^{m-1}} \sum_{s=1}^m
\sum_{x \in \mathcal{X}_c^s} P_{Y|X}(y|x)$. -/
theorem bicmChannelPDF_eq_constellation_sum (C : ConstellationLabeling m) (σSq : ℝ)
    (c : ZMod 2) (y : ℂ) :
    bicmChannelPDF C σSq c y =
      (1 / ((m : ℝ) * (2 ^ (m - 1) : ℝ))) *
        ∑ s : Fin m, ∑ x ∈ C.subconstellation s c, complexGaussianPDF σSq x y := by
  rw [bicmChannelPDF_def]
  simp only [posChannelPDF_def, card_subconstellation, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]; ring

/-- Position-specific bit-LLR conditional density $P_{L|C,S}(l|c,s)$. -/
noncomputable def posLLRChannelPDF (C : ConstellationLabeling m)
    (pLGivenX : Fin m → ℂ → ℝ → ℝ) (s : Fin m) (c : ZMod 2) (l : ℝ) : ℝ :=
  (1 / ((C.subconstellation s c).card : ℝ)) *
    ∑ x ∈ C.subconstellation s c, pLGivenX s x l

@[simp, grind =]
theorem posLLRChannelPDF_def (C : ConstellationLabeling m)
    (pLGivenX : Fin m → ℂ → ℝ → ℝ) (s : Fin m) (c : ZMod 2) (l : ℝ) :
    posLLRChannelPDF C pLGivenX s c l =
      (1 / ((C.subconstellation s c).card : ℝ)) *
        ∑ x ∈ C.subconstellation s c, pLGivenX s x l := rfl

/-- Single-letter BICM bit-LLR channel density $P_{L|C}(l|c)$. -/
noncomputable def bicmLLRChannelPDF (C : ConstellationLabeling m)
    (pLGivenX : Fin m → ℂ → ℝ → ℝ) (c : ZMod 2) (l : ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ s : Fin m, posLLRChannelPDF C pLGivenX s c l

@[simp, grind =]
theorem bicmLLRChannelPDF_def (C : ConstellationLabeling m)
    (pLGivenX : Fin m → ℂ → ℝ → ℝ) (c : ZMod 2) (l : ℝ) :
    bicmLLRChannelPDF C pLGivenX c l =
      (1 / (m : ℝ)) * ∑ s : Fin m, posLLRChannelPDF C pLGivenX s c l := rfl

/-- Constellation sum expansion $P_{L|C}(l|c) = \frac{1}{m \, 2^{m-1}} \sum_{s=1}^m
\sum_{x \in \mathcal{X}_c^s} P^s_{L|X}(l|x)$. -/
theorem bicmLLRChannelPDF_eq_constellation_sum (C : ConstellationLabeling m)
    (pLGivenX : Fin m → ℂ → ℝ → ℝ) (c : ZMod 2) (l : ℝ) :
    bicmLLRChannelPDF C pLGivenX c l =
      (1 / ((m : ℝ) * (2 ^ (m - 1) : ℝ))) *
        ∑ s : Fin m, ∑ x ∈ C.subconstellation s c, pLGivenX s x l := by
  rw [bicmLLRChannelPDF]
  simp only [posLLRChannelPDF, card_subconstellation, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]; ring

/-- Concrete AWGN bit-LLR Markov kernel $P^s_{L|X}(\cdot|x)$ induced by pushing forward
`InformationTheory.complexGaussian1D x σSq` along `bitLLR C σSq s`. -/
noncomputable def awgnLLRKernel (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (x : ℂ) : Measure ℝ :=
  (InformationTheory.complexGaussian1D x σSq).map (bitLLR C σSq s)

theorem awgnLLRKernel_def (C : ConstellationLabeling m) (σSq : ℝ) (s : Fin m) (x : ℂ) :
    awgnLLRKernel C σSq s x =
      (InformationTheory.complexGaussian1D x σSq).map (bitLLR C σSq s) := rfl

instance isProbabilityMeasure_awgnLLRKernel (C : ConstellationLabeling m) (σSq : ℝ)
    (s : Fin m) (x : ℂ) : IsProbabilityMeasure (awgnLLRKernel C σSq s x) :=
  ⟨by rw [awgnLLRKernel_def, Measure.map_apply (measurable_bitLLR C σSq s) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Single-letter BICM bit-LLR conditional probability measure on `ℝ` induced by a symbol-to-LLR
transition kernel `K_L : Fin m → ℂ → Measure ℝ`. -/
noncomputable def bicmLLRChannelMeasure (C : ConstellationLabeling m)
    (K_L : Fin m → ℂ → Measure ℝ) (c : ZMod 2) : Measure ℝ :=
  (m : ℝ≥0∞)⁻¹ • Measure.sum fun s : Fin m ↦
    ((C.subconstellation s c).card : ℝ≥0∞)⁻¹ • Measure.sum fun x : C.subconstellation s c ↦
      K_L s x

theorem bicmLLRChannelMeasure_def (C : ConstellationLabeling m)
    (K_L : Fin m → ℂ → Measure ℝ) (c : ZMod 2) :
    bicmLLRChannelMeasure C K_L c =
      (m : ℝ≥0∞)⁻¹ • Measure.sum fun s : Fin m ↦
        ((C.subconstellation s c).card : ℝ≥0∞)⁻¹ •
          Measure.sum fun x : C.subconstellation s c ↦ K_L s x := rfl

instance isProbabilityMeasure_bicmLLRChannelMeasure (C : ConstellationLabeling m)
    (K_L : Fin m → ℂ → Measure ℝ) [∀ s x, IsProbabilityMeasure (K_L s x)] (c : ZMod 2) :
    IsProbabilityMeasure (bicmLLRChannelMeasure C K_L c) where
  measure_univ := by
    rw [bicmLLRChannelMeasure, smul_apply, smul_eq_mul,
      Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hterm : ∀ s : Fin m, (((C.subconstellation s c).card : ℝ≥0∞)⁻¹ •
        Measure.sum fun x : C.subconstellation s c ↦ K_L s x.1) Set.univ = 1 := fun s ↦ by
      rw [smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        mul_one]
      exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (card_subconstellation_pos C s c).ne')
        (ENNReal.natCast_ne_top _)
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr C.m_pos.ne') (ENNReal.natCast_ne_top _)

/-- Under `awgnLLRKernel C σSq`, the BICM bit-LLR measure equals the pushforward of
`bicmJointSymbolMeasure C σSq c` by `(s, x, y) ↦ bitLLR C σSq s y`. -/
theorem bicmLLRChannelMeasure_awgn_eq_map (C : ConstellationLabeling m) (σSq : ℝ) (c : ZMod 2) :
    bicmLLRChannelMeasure C (awgnLLRKernel C σSq) c =
      (bicmJointSymbolMeasure C σSq c).map (fun p ↦ bitLLR C σSq p.1 p.2.2) := by
  classical
  have hfn : (fun p : Fin m × ℂ × ℂ ↦ bitLLR C σSq p.1 p.2.2) =
      fun p ↦ ∑ s : Fin m, if p.1 = s then bitLLR C σSq s p.2.2 else 0 := by
    ext ⟨s', x', y'⟩; simp
  have hmeas : Measurable (fun p : Fin m × ℂ × ℂ ↦ bitLLR C σSq p.1 p.2.2) := by
    rw [hfn]
    refine Finset.measurable_sum _ fun s _ ↦ Measurable.ite ?_ ?_ measurable_const
    · exact measurable_fst (measurableSet_singleton s)
    · exact (measurable_bitLLR C σSq s).comp (measurable_snd.comp measurable_snd)
  ext A hA
  rw [Measure.map_apply hmeas hA, bicmLLRChannelMeasure, bicmJointSymbolMeasure, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, Measure.sum_apply _ hA, Measure.sum_apply _ (hmeas hA)]
  congr 1
  refine tsum_congr fun s ↦ ?_
  rw [smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, Measure.sum_apply _ hA,
    Measure.sum_apply _ (hmeas hA)]
  congr 1
  refine tsum_congr fun x ↦ ?_
  rw [awgnLLRKernel, Measure.map_apply (measurable_bitLLR C σSq s) hA,
    Measure.prod_apply (hmeas hA), lintegral_dirac' _ (measurable_measure_prodMk_left (hmeas hA)),
    Measure.prod_apply ((hmeas hA).preimage measurable_prodMk_left),
    lintegral_dirac' _ (measurable_measure_prodMk_left
      ((hmeas hA).preimage measurable_prodMk_left))]
  rfl

/-- Memoryless $n$-bit block BICM bit-LLR channel measure
$P_{\boldsymbol{L}|\boldsymbol{C}}(\cdot|\boldsymbol{c}) =
\bigotimes_{i=1}^n P_{L|C}(\cdot|c_i)$. -/
noncomputable def bicmBlockLLRMeasure (C : ConstellationLabeling m)
    (K_L : Fin m → ℂ → Measure ℝ) (c : Fin n → ZMod 2) : Measure (Fin n → ℝ) :=
  Measure.pi fun i ↦ bicmLLRChannelMeasure C K_L (c i)

theorem bicmBlockLLRMeasure_def (C : ConstellationLabeling m)
    (K_L : Fin m → ℂ → Measure ℝ) (c : Fin n → ZMod 2) :
    bicmBlockLLRMeasure C K_L c = Measure.pi fun i ↦ bicmLLRChannelMeasure C K_L (c i) := rfl

/-- Memoryless $n$-bit block BICM symbol channel density. -/
noncomputable def bicmBlockChannelPDF {ι : Type*} (C : ConstellationLabeling m) (σSq : ℝ)
    (idx : Fin n → ι) (c : Fin n → ZMod 2) (y : ι → ℂ) : ℝ :=
  ∏ i : Fin n, bicmChannelPDF C σSq (c i) (y (idx i))

theorem bicmBlockChannelPDF_def {ι : Type*} (C : ConstellationLabeling m) (σSq : ℝ)
    (idx : Fin n → ι) (c : Fin n → ZMod 2) (y : ι → ℂ) :
    bicmBlockChannelPDF C σSq idx c y =
      ∏ i : Fin n, bicmChannelPDF C σSq (c i) (y (idx i)) := rfl

/-- Memoryless $n$-bit block BICM bit-LLR channel density. -/
noncomputable def bicmBlockLLRChannelPDF (C : ConstellationLabeling m)
    (pLGivenX : Fin m → ℂ → ℝ → ℝ) (c : Fin n → ZMod 2) (l : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, bicmLLRChannelPDF C pLGivenX (c i) (l i)

theorem bicmBlockLLRChannelPDF_def (C : ConstellationLabeling m)
    (pLGivenX : Fin m → ℂ → ℝ → ℝ) (c : Fin n → ZMod 2) (l : Fin n → ℝ) :
    bicmBlockLLRChannelPDF C pLGivenX c l =
      ∏ i : Fin n, bicmLLRChannelPDF C pLGivenX (c i) (l i) := rfl

/-- Pushing forward `bicmBlockLLRMeasure C K_L c` by $\boldsymbol{l} \mapsto \boldsymbol{l}^b$
yields the memoryless product binary channel measure $\bigotimes_{i=1}^n P_{L^b|C}(\cdot|c_i)$
via `Measure.pi_map_pi`. -/
theorem bicmBlockHardDecisionMeasure_eq_pi (C : ConstellationLabeling m)
    (K_L : Fin m → ℂ → Measure ℝ) [∀ s x, IsProbabilityMeasure (K_L s x)]
    (c : Fin n → ZMod 2) :
    (bicmBlockLLRMeasure C K_L c).map vecHardDecision =
      Measure.pi fun i ↦ (bicmLLRChannelMeasure C K_L (c i)).map llrHardDecision := by
  exact Measure.pi_map_pi (fun _ ↦ measurable_llrHardDecision.aemeasurable)

/-- Position-specific conditional probability $P_{L^b|C,S}(b|c,s)$ under decision regions
`region s b`. -/
noncomputable def posHardDecisionProb (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (s : Fin m) (c b : ZMod 2) : ℝ :=
  (1 / ((C.subconstellation s c).card : ℝ)) *
    ∑ x ∈ C.subconstellation s c, ∫ y in region s b, complexGaussianPDF σSq x y

@[simp, grind =]
theorem posHardDecisionProb_def (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (s : Fin m) (c b : ZMod 2) :
    posHardDecisionProb C σSq region s c b =
      (1 / ((C.subconstellation s c).card : ℝ)) *
        ∑ x ∈ C.subconstellation s c, ∫ y in region s b, complexGaussianPDF σSq x y := rfl

/-- Unconditional normalization: whenever `0 < σSq` and `region s 0`, `region s 1` form a
measurable `volume`-a.e. partition of `ℂ`, the hard-decision probabilities sum to `1`. -/
theorem posHardDecisionProb_add_eq_one (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq)
    (region : Fin m → ZMod 2 → Set ℂ) (s : Fin m) (c : ZMod 2)
    (hm0 : MeasurableSet (region s 0)) (hm1 : MeasurableSet (region s 1))
    (hDisj : AEDisjoint volume (region s 0) (region s 1))
    (hCov : (region s 0 ∪ region s 1 : Set ℂ) =ᵐ[volume] Set.univ) :
    posHardDecisionProb C σSq region s c 0 + posHardDecisionProb C σSq region s c 1 = 1 := by
  rw [posHardDecisionProb_def, posHardDecisionProb_def, ← mul_add, ← Finset.sum_add_distrib]
  have hdisj_ae : ∀ᵐ y ∂volume, y ∉ region s 0 ∩ region s 1 :=
    compl_mem_ae_iff.mpr hDisj
  have hcov_ae : ∀ᵐ y ∂volume, y ∈ region s 0 ∪ region s 1 := by
    have h := compl_mem_ae_iff.mpr (ae_eq_univ.mp hCov)
    rwa [compl_compl] at h
  have hint : ∀ x ∈ C.subconstellation s c,
      (∫ y in region s 0, complexGaussianPDF σSq x y) +
        (∫ y in region s 1, complexGaussianPDF σSq x y) = 1 := fun x _ ↦ by
    have hI := integrable_complexGaussianPDF σSq x
    have hAE : (fun y ↦ (region s 0).indicator (complexGaussianPDF σSq x) y +
        (region s 1).indicator (complexGaussianPDF σSq x) y) =ᵐ[volume]
        complexGaussianPDF σSq x := by
      filter_upwards [hdisj_ae, hcov_ae] with y hy_disj hy_cov
      rcases hy_cov with h0 | h1
      · have hn1 : y ∉ region s 1 := fun h1' ↦ hy_disj ⟨h0, h1'⟩
        simp [Set.indicator_of_mem h0, Set.indicator_of_notMem hn1]
      · have hn0 : y ∉ region s 0 := fun h0' ↦ hy_disj ⟨h0', h1⟩
        simp [Set.indicator_of_notMem hn0, Set.indicator_of_mem h1]
    rw [← integral_indicator hm0, ← integral_indicator hm1,
      ← integral_add (hI.indicator hm0) (hI.indicator hm1),
      integral_congr_ae hAE, integral_complexGaussianPDF_eq_one hσ x]
  rw [Finset.sum_congr rfl hint, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (card_subconstellation_pos C s c).ne')

/-- Normalization discharged unconditionally for `exactDecisionRegion`. -/
theorem posHardDecisionProb_exactDecisionRegion_add_eq_one (C : ConstellationLabeling m)
    {σSq : ℝ} (hσ : 0 < σSq) (s : Fin m) (c : ZMod 2) :
    posHardDecisionProb C σSq (exactDecisionRegion C σSq) s c 0 +
      posHardDecisionProb C σSq (exactDecisionRegion C σSq) s c 1 = 1 := by
  refine posHardDecisionProb_add_eq_one C hσ (exactDecisionRegion C σSq) s c
    (measurableSet_exactDecisionRegion C σSq s 0)
    (measurableSet_exactDecisionRegion C σSq s 1) ?_ ?_
  · refine Disjoint.aedisjoint ?_
    rw [Set.disjoint_left]; intro y hy0 hy1; exact zero_ne_one (hy0.symm.trans hy1)
  · refine ae_of_all _ fun y ↦ ?_
    refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
    by_cases hy : bitLLR C σSq s y < 0
    · exact Or.inr ((llrHardDecision_eq_one_iff _).mpr hy)
    · exact Or.inl ((llrHardDecision_eq_zero_iff _).mpr (not_lt.mp hy))

/-- Single-letter BICM binary hard-decision transition probability $P_{L^b|C}(b|c)$. -/
noncomputable def bicmHardDecisionPMF (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (c b : ZMod 2) : ℝ :=
  (1 / (m : ℝ)) * ∑ s : Fin m, posHardDecisionProb C σSq region s c b

@[simp, grind =]
theorem bicmHardDecisionPMF_def (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (c b : ZMod 2) :
    bicmHardDecisionPMF C σSq region c b =
      (1 / (m : ℝ)) * ∑ s : Fin m, posHardDecisionProb C σSq region s c b := rfl

theorem bicmHardDecisionPMF_eq_constellation_sum (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (c b : ZMod 2) :
    bicmHardDecisionPMF C σSq region c b =
      (1 / ((m : ℝ) * (2 ^ (m - 1) : ℝ))) *
        ∑ s : Fin m, ∑ x ∈ C.subconstellation s c,
          ∫ y in region s b, complexGaussianPDF σSq x y := by
  rw [bicmHardDecisionPMF_def]
  simp only [posHardDecisionProb_def, card_subconstellation, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]; ring

theorem posHardDecisionProb_zero_zero_eq_one_one (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (s : Fin m)
    (h : (∑ x ∈ C.subconstellation s 0, ∫ y in region s 0, complexGaussianPDF σSq x y) =
      ∑ x ∈ C.subconstellation s 1, ∫ y in region s 1, complexGaussianPDF σSq x y) :
    posHardDecisionProb C σSq region s 0 0 = posHardDecisionProb C σSq region s 1 1 := by
  rw [posHardDecisionProb_def, posHardDecisionProb_def, card_subconstellation_zero_eq_one C s, h]

theorem bicmHardDecisionPMF_zero_zero_eq_one_one (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ)
    (h : ∀ s : Fin m,
      (∑ x ∈ C.subconstellation s 0, ∫ y in region s 0, complexGaussianPDF σSq x y) =
        ∑ x ∈ C.subconstellation s 1, ∫ y in region s 1, complexGaussianPDF σSq x y) :
    bicmHardDecisionPMF C σSq region 0 0 = bicmHardDecisionPMF C σSq region 1 1 := by
  rw [bicmHardDecisionPMF_def, bicmHardDecisionPMF_def]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ posHardDecisionProb_zero_zero_eq_one_one C σSq region s (h s)

/-- $n$-bit block BICM hard-decision conditional probability distribution. -/
noncomputable def bicmHardDecisionBlockPMF (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (c lb : Fin n → ZMod 2) : ℝ :=
  ∑ s : Fin n → Fin m,
    ∏ i : Fin n, ((1 / (m : ℝ)) * posHardDecisionProb C σSq region (s i) (c i) (lb i))

@[simp, grind =]
theorem bicmHardDecisionBlockPMF_def (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (c lb : Fin n → ZMod 2) :
    bicmHardDecisionBlockPMF C σSq region c lb =
      ∑ s : Fin n → Fin m,
        ∏ i : Fin n, ((1 / (m : ℝ)) * posHardDecisionProb C σSq region (s i) (c i) (lb i)) := rfl

/-- Product factorization of the $n$-bit block BICM hard-decision conditional probability
$P_{\boldsymbol{L}^b|\boldsymbol{C}}(\boldsymbol{l}^b|\boldsymbol{c}) =
\prod_{i=1}^n P_{L^b|C}(l_i^b|c_i)$. -/
theorem bicmHardDecisionBlockPMF_eq_prod (C : ConstellationLabeling m) (σSq : ℝ)
    (region : Fin m → ZMod 2 → Set ℂ) (c lb : Fin n → ZMod 2) :
    bicmHardDecisionBlockPMF C σSq region c lb =
      ∏ i : Fin n, bicmHardDecisionPMF C σSq region (c i) (lb i) := by
  simp_rw [bicmHardDecisionBlockPMF_def, bicmHardDecisionPMF_def, Finset.mul_sum]
  exact (Fintype.prod_sum (fun i s ↦
    (1 / (m : ℝ)) * posHardDecisionProb C σSq region s (c i) (lb i))).symm

/-- Bridge between `posHardDecisionProb` under `exactDecisionRegion` and the probability assigned
by `(posChannelMeasure C σSq s c).map (bitLLR C σSq s)` to `{l | llrHardDecision l = b}`. -/
theorem posHardDecisionProb_exact_eq_measure (C : ConstellationLabeling m) {σSq : ℝ} (hσ : 0 < σSq)
    (s : Fin m) (c b : ZMod 2) :
    ENNReal.ofReal (posHardDecisionProb C σSq (exactDecisionRegion C σSq) s c b) =
      ((posChannelMeasure C σSq s c).map (bitLLR C σSq s)).map llrHardDecision {b} := by
  rw [Measure.map_apply measurable_llrHardDecision (measurableSet_singleton b),
    Measure.map_apply (measurable_bitLLR C σSq s)
      (measurable_llrHardDecision (measurableSet_singleton b))]
  have hpre : bitLLR C σSq s ⁻¹' (llrHardDecision ⁻¹' {b}) = exactDecisionRegion C σSq s b := rfl
  rw [hpre, posChannelMeasure_def, smul_apply, smul_eq_mul,
    measure_sum_fintype_eq_finset_sum (C.subconstellation s c)
      (fun x ↦ InformationTheory.complexGaussian1D x σSq),
    measure_finset_sum_apply]
  have hterm : (∑ x ∈ C.subconstellation s c,
      InformationTheory.complexGaussian1D x σSq (exactDecisionRegion C σSq s b)) =
      ∑ x ∈ C.subconstellation s c,
        ENNReal.ofReal (∫ y in exactDecisionRegion C σSq s b, complexGaussianPDF σSq x y) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← complexGaussian1D_real_apply hσ x (measurableSet_exactDecisionRegion C σSq s b),
      Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hterm, posHardDecisionProb_def, one_div,
    ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (card_subconstellation_pos C s c)),
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ integral_nonneg fun _ ↦
      complexGaussianPDF_nonneg σSq x _]

end BICMChannelModels

end Papers.arxiv_2403_02850
