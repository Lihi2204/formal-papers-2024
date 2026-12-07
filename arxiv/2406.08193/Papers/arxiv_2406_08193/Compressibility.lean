module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Minimal Communication-Cost Statistical Learning", arXiv:2406.08193 (v1),
   https://arxiv.org/abs/2406.08193v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.SubSigma
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2406_08193.ImportanceSampling

/-!
# Variable-Size Compressibility, KL Neighborhoods, and ORC Distortion Bounds

This module formalizes the KL neighborhood $\mathcal{G}_\delta(W)$, the variable-size prefix
codebook restriction $[N_W]$, infinite stream codebooks $Q^{\otimes \mathbb{N}}$, and the two
compressibility distortion inequalities of Theorem 1 Part ii (Section III, lines 145–154, Remark 3
line 170; Section V Part ii, lines 295–326) of `arXiv:2406.08193v1`:

* **KL neighborhood $\mathcal{G}_\delta(W)$ and event conditioning**: `klBall`, data-processing
  projection `snd_mem_klBall_of_klDiv_le`, conditional relative-entropy bound
  `klDiv_cond_le_of_measureReal_ge`, and joint event conditioning
  `cond_snd_mem_klBall_of_measureReal_ge` showing that conditioning $P_{S,W}$ on any measurable
  event of probability at least $\delta$ produces a $W$-marginal in $\mathcal{G}_\delta(W)$ and an
  $S$-marginal within KL divergence $\log(1/\delta)$ of $\mu^{\otimes n}$.
* **ORC distortion functionals**: joint RMS distortion `jointQuantizationRMS`
  ($\varepsilon_{\nu_W}$), $\nu_W$-averaged distortion `orcDistortionTerm`, and supremum envelope
  `orcDistortionEnvelope` ($\varepsilon_\delta$).
* **Variable-size prefix & stream codebooks and distortion inequalities**: prefix counts
  `orcPrefixSize` ($\min(N, \max(1, \lfloor e^{L_w+t}\rfloor))$), `orcCeilPrefixSize`
  ($\min(N, \lceil e^{L_w+t}\rceil)$), and `orcStreamSize` ($\lceil e^{L_w+t}\rceil$), finite and
  infinite stream codebook projections `prefixCodebook` and `streamPrefix` under
  `streamCodebookMeasure` ($Q^{\otimes \mathbb{N}}$), Remark 3 zero-precision specializations
  `expectedGenSqGap_noPrecision` and `mrcExpectedPrecisionNorm_noPrecision`, the first distortion
  inequality `integral_integral_expectedGenSqGap_le` (lines 146, 305–312), the exact algebraic
  balancing identity `orcBalancing_identity` (lines 319–322), the two Cauchy–Schwarz steps
  `orcDistortion_cauchy_schwarz_bound` (lines 322–324), the second distortion inequality
  `orcDistortion_integrated_bound` (lines 147, 315–326), the connected chain
  `compressibility_distortion_chain`, and their variable-size prefix and stream-prefix extensions
  `orcDistortion_variablePrefix_bound`, `compressibility_variablePrefix_distortion_chain`,
  `orcDistortion_ceilPrefix_bound`, `orcDistortion_streamPrefix_bound`,
  `compressibility_ceilPrefix_distortion_chain`, and
  `compressibility_streamPrefix_distortion_chain`.

## Main declarations

* `Papers.arxiv_2406_08193.klBall`
* `Papers.arxiv_2406_08193.snd_mem_klBall_of_klDiv_le`
* `Papers.arxiv_2406_08193.cond_snd_mem_klBall_of_measureReal_ge`
* `Papers.arxiv_2406_08193.jointQuantizationRMS`
* `Papers.arxiv_2406_08193.orcDistortionTerm`
* `Papers.arxiv_2406_08193.orcDistortionEnvelope`
* `Papers.arxiv_2406_08193.orcPrefixSize`
* `Papers.arxiv_2406_08193.orcCeilPrefixSize`
* `Papers.arxiv_2406_08193.orcStreamSize`
* `Papers.arxiv_2406_08193.streamCodebookMeasure`
* `Papers.arxiv_2406_08193.streamPrefix`
* `Papers.arxiv_2406_08193.measurePreserving_streamPrefix`
* `Papers.arxiv_2406_08193.prefixCodebook`
* `Papers.arxiv_2406_08193.expectedGenSqGap`
* `Papers.arxiv_2406_08193.mrcExpectedPrecisionNorm`
* `Papers.arxiv_2406_08193.integral_integral_expectedGenSqGap_le`
* `Papers.arxiv_2406_08193.orcBalancing_identity`
* `Papers.arxiv_2406_08193.orcDistortion_cauchy_schwarz_bound`
* `Papers.arxiv_2406_08193.orcDistortion_integrated_bound`
* `Papers.arxiv_2406_08193.compressibility_distortion_chain`
* `Papers.arxiv_2406_08193.orcDistortion_variablePrefix_bound`
* `Papers.arxiv_2406_08193.compressibility_variablePrefix_distortion_chain`
* `Papers.arxiv_2406_08193.orcDistortion_ceilPrefix_bound`
* `Papers.arxiv_2406_08193.orcDistortion_streamPrefix_bound`
* `Papers.arxiv_2406_08193.compressibility_ceilPrefix_distortion_chain`
* `Papers.arxiv_2406_08193.compressibility_streamPrefix_distortion_chain`

## Source correspondence

* `main.tex`, Section III Theorem 1 Part ii (lines 145–154),
  Remark 3 (line 170), and Section V Part ii (lines 295–326).

## Formalization notes

* On lines 319–325, substituting Eq. (17) into line 317 carries the mean
  quantization distance term $+4\mathfrak{L}\mathbb{E}_{\nu_W}[\mathfrak{I}(W)]$ alongside
  `orcDistortionTerm` whenever $\mathfrak{I}(W) > 0$; see `Papers/arxiv_2406_08193/README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_08193

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal NNReal ProbabilityTheory Papers.arxiv_2406_08193

/-! ### 1. KL Neighborhood $\mathcal{G}_\delta(P_W)$, Conditioning, and ORC Distortion Envelope -/

section KLBallAndDistortion

variable {Z W : Type*} [MeasurableSpace W]

/-- The KL neighborhood $\mathcal{G}_\delta(W)$ (`main.tex`, Theorem 1 Part ii, line 149). -/
def klBall (P_W : Measure W) (δ : ℝ) : Set (Measure W) :=
  {ν : Measure W | IsProbabilityMeasure ν ∧ klDiv ν P_W ≤ ENNReal.ofReal (Real.log (1 / δ))}

/-- Membership characterization for `klBall`. -/
@[simp, grind =]
theorem mem_klBall_iff {P_W : Measure W} {δ : ℝ} {ν : Measure W} :
    ν ∈ klBall P_W δ ↔ IsProbabilityMeasure ν ∧ klDiv ν P_W ≤ ENNReal.ofReal (Real.log (1 / δ)) :=
  Iff.rfl

/-- Every probability measure $P_W$ belongs to its own KL neighborhood $\mathcal{G}_\delta(P_W)$. -/
theorem self_mem_klBall (P_W : Measure W) [IsProbabilityMeasure P_W] (δ : ℝ) :
    P_W ∈ klBall P_W δ :=
  ⟨inferInstance, by simp⟩

/-- Data-processing inequality for `klBall` on the $W$-marginal (`main.tex`, lines 295–302). -/
theorem snd_mem_klBall_of_klDiv_le [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (n : ℕ) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S]
    (ν_SW : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure ν_SW] {δ : ℝ}
    (hkl : klDiv ν_SW (jointSampleModelMeasure μ n P_W_S) ≤ ENNReal.ofReal (Real.log (1 / δ))) :
    ν_SW.snd ∈ klBall (marginalModelMeasure μ n P_W_S) δ := by
  refine ⟨inferInstance, ?_⟩
  rw [← snd_jointSampleModelMeasure μ n P_W_S, Measure.snd, Measure.snd]
  exact (klDiv_map_le ν_SW (jointSampleModelMeasure μ n P_W_S) measurable_snd).trans hkl

/-- Conditioning a probability measure $P$ on a measurable event $E$ with $P(E) \ge \delta > 0$
yields $D_{\mathrm{KL}}(P[\cdot \mid E] \| P) \le \log(1 / \delta)$. -/
theorem klDiv_cond_le_of_measureReal_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {E : Set Ω} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ)
    (hPE : δ ≤ P.real E) :
    klDiv (P[|E]) P ≤ ENNReal.ofReal (Real.log (1 / δ)) := by
  have hPE_pos : 0 < P.real E := hδ.trans_le hPE
  have hPE_ne : P E ≠ 0 := by
    intro h0
    simp [measureReal_def, h0] at hPE_pos
  have hfin : klDiv (P[|E]) P ≠ ∞ :=
    InformationTheory.klDiv_cond_ne_top hE hPE_ne (by simp)
  have hle := InformationTheory.toReal_klDiv_cond_le (ν := P) (μ := P) hE hPE_ne (by simp)
  simp only [klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero,
    div_self hPE_pos.ne', add_sub_cancel_right] at hle
  have hlog : -Real.log (P.real E) ≤ Real.log (1 / δ) := by
    rw [one_div, Real.log_inv]
    exact neg_le_neg (Real.log_le_log hδ hPE)
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (hle.trans hlog)

/-- Conditioning $P_{S,W}$ on any measurable event $E$ of probability at least $\delta > 0$
produces a $W$-marginal in $\mathcal{G}_\delta(W)$ and an $S$-marginal within KL divergence
$\log(1 / \delta)$ of $\mu^{\otimes n}$. -/
theorem cond_snd_mem_klBall_of_measureReal_ge [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] (n : ℕ) (P_W_S : Kernel (Fin n → Z) W) [IsMarkovKernel P_W_S]
    {E : Set ((Fin n → Z) × W)} (hE : MeasurableSet E) {δ : ℝ} (hδ : 0 < δ)
    (hPE : δ ≤ (jointSampleModelMeasure μ n P_W_S).real E) :
    ((jointSampleModelMeasure μ n P_W_S)[|E]).snd ∈ klBall (marginalModelMeasure μ n P_W_S) δ ∧
      klDiv ((jointSampleModelMeasure μ n P_W_S)[|E]).fst (sampleMeasure μ n) ≤
        ENNReal.ofReal (Real.log (1 / δ)) := by
  set P_SW := jointSampleModelMeasure μ n P_W_S
  have hPE_pos : 0 < P_SW.real E := hδ.trans_le hPE
  have hPE_ne : P_SW E ≠ 0 := by
    intro h0; simp [measureReal_def, h0] at hPE_pos
  have : IsProbabilityMeasure (P_SW[|E]) := cond_isProbabilityMeasure hPE_ne
  have hkl := klDiv_cond_le_of_measureReal_ge P_SW hE hδ hPE
  refine ⟨snd_mem_klBall_of_klDiv_le μ n P_W_S (P_SW[|E]) hkl, ?_⟩
  have hfst : P_SW.fst = sampleMeasure μ n := by
    dsimp only [P_SW]
    rw [jointSampleModelMeasure_def, Measure.fst_compProd]
  rw [← hfst, Measure.fst, Measure.fst]
  exact (klDiv_map_le (P_SW[|E]) P_SW measurable_fst).trans hkl

variable [NormedAddCommGroup W]

/-- Joint RMS quantization distortion $\varepsilon_{\nu_W}$ (`main.tex`, line 153). -/
def jointQuantizationRMS (P : Kernel W W) (ν_W : Measure W) : ℝ :=
  Real.sqrt (∫ w, quantizationRMS P w ^ 2 ∂ν_W)

/-- Definitional unfolding of `jointQuantizationRMS`. -/
theorem jointQuantizationRMS_def (P : Kernel W W) (ν_W : Measure W) :
    jointQuantizationRMS P ν_W = Real.sqrt (∫ w, quantizationRMS P w ^ 2 ∂ν_W) := by rfl

/-- `jointQuantizationRMS` is nonnegative. -/
theorem jointQuantizationRMS_nonneg (P : Kernel W W) (ν_W : Measure W) :
    0 ≤ jointQuantizationRMS P ν_W :=
  Real.sqrt_nonneg _

/-- Cauchy–Schwarz bound $\mathbb{E}_{\nu_W}[\sigma_{0,W}] \le \varepsilon_{\nu_W}$ (line 324). -/
theorem integral_quantizationRMS_le_jointQuantizationRMS (P : Kernel W W) (ν_W : Measure W)
    [IsProbabilityMeasure ν_W] (h2 : MemLp (quantizationRMS P) 2 ν_W) :
    ∫ w, quantizationRMS P w ∂ν_W ≤ jointQuantizationRMS P ν_W := by
  rw [jointQuantizationRMS, ← Real.sqrt_sq (integral_nonneg fun w ↦ quantizationRMS_nonneg P w)]
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq h2
    (memLp_const (1 : ℝ) (μ := ν_W))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
  exact Real.sqrt_le_sqrt hcs

/-- The $\nu_W$-averaged ORC distortion functional (`main.tex`, lines 152 and 182). -/
def orcDistortionTerm (P : Kernel W W) (Q : Measure W) (L t : ℝ) (ν_W : Measure W) : ℝ :=
  2 * (∫ w, orcErrorParam P Q t w ∂ν_W) +
    8 * Real.sqrt (L * jointQuantizationRMS P ν_W * ∫ w, orcErrorParam P Q t w ∂ν_W)

/-- Definitional unfolding of `orcDistortionTerm`. -/
theorem orcDistortionTerm_def (P : Kernel W W) (Q : Measure W) (L t : ℝ) (ν_W : Measure W) :
    orcDistortionTerm P Q L t ν_W = 2 * (∫ w, orcErrorParam P Q t w ∂ν_W) +
      8 * Real.sqrt (L * jointQuantizationRMS P ν_W * ∫ w, orcErrorParam P Q t w ∂ν_W) := by rfl

/-- `orcDistortionTerm` is nonnegative. -/
theorem orcDistortionTerm_nonneg (P : Kernel W W) (Q : Measure W) (L t : ℝ) (ν_W : Measure W) :
    0 ≤ orcDistortionTerm P Q L t ν_W := by
  rw [orcDistortionTerm]
  have : 0 ≤ ∫ w, orcErrorParam P Q t w ∂ν_W :=
    integral_nonneg fun w ↦ (orcErrorParam_pos P Q t w).le
  positivity

/-- Worst-case ORC distortion envelope $\varepsilon_\delta$ (`main.tex`, lines 151–152). -/
def orcDistortionEnvelope (P : Kernel W W) (Q P_W : Measure W) (L t δ : ℝ) : ℝ :=
  sSup (orcDistortionTerm P Q L t '' klBall P_W δ)

/-- Definitional unfolding of `orcDistortionEnvelope`. -/
theorem orcDistortionEnvelope_def (P : Kernel W W) (Q P_W : Measure W) (L t δ : ℝ) :
    orcDistortionEnvelope P Q P_W L t δ = sSup (orcDistortionTerm P Q L t '' klBall P_W δ) := by
  rfl

/-- For $\nu_W \in \mathcal{G}_\delta(W)$, `orcDistortionTerm ≤ orcDistortionEnvelope`. -/
theorem orcDistortionTerm_le_orcDistortionEnvelope (P : Kernel W W) (Q P_W : Measure W)
    (L t δ : ℝ) {ν_W : Measure W} (hν : ν_W ∈ klBall P_W δ)
    (hbdd : BddAbove (orcDistortionTerm P Q L t '' klBall P_W δ)) :
    orcDistortionTerm P Q L t ν_W ≤ orcDistortionEnvelope P Q P_W L t δ :=
  le_csSup hbdd ⟨ν_W, hν, rfl⟩

end KLBallAndDistortion

/-! ### 2. Variable-Size Prefix Codebook and Both Compressibility Distortion Inequalities -/

section CompressibilityDistortion

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]

/-- Integer prefix codebook count $M_w \coloneqq \min(N, \max(1, \lfloor e^{L_w + t} \rfloor))$
implementing $n \le N_W$ in Eq. (10) (`main.tex`, lines 238, 242, 254). -/
def orcPrefixSize (P : Kernel W W) (Q : Measure W) (t : ℝ) (N : ℕ) (w : W) : ℕ :=
  min N (max 1 ⌊orcCodebookScale P Q t w⌋₊)

/-- Definitional unfolding of `orcPrefixSize`. -/
theorem orcPrefixSize_def (P : Kernel W W) (Q : Measure W) (t : ℝ) (N : ℕ) (w : W) :
    orcPrefixSize P Q t N w = min N (max 1 ⌊orcCodebookScale P Q t w⌋₊) := by rfl

/-- For $N \ge 1$, `1 ≤ orcPrefixSize P Q t N w`. -/
theorem one_le_orcPrefixSize (P : Kernel W W) (Q : Measure W) (t : ℝ) {N : ℕ} (hN : 1 ≤ N)
    (w : W) : 1 ≤ orcPrefixSize P Q t N w :=
  le_min hN (le_max_left 1 _)

/-- `orcPrefixSize P Q t N w ≤ N`. -/
theorem orcPrefixSize_le (P : Kernel W W) (Q : Measure W) (t : ℝ) (N : ℕ) (w : W) :
    orcPrefixSize P Q t N w ≤ N :=
  min_le_left N _

/-- Logarithmic rate bound $\log(M_w) \le D_{\mathrm{KL}}(P_{\hat{W}|W=w} \| Q) + t$ for $t \ge 0$
(`main.tex`, Section V Part ii, line 299). -/
theorem log_orcPrefixSize_le (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    (w : W) : Real.log (orcPrefixSize P Q t N w : ℝ) ≤ pointwiseKL P Q w + t := by
  have hsum_nn : 0 ≤ pointwiseKL P Q w + t := add_nonneg (pointwiseKL_nonneg P Q w) ht
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [orcPrefixSize, hsum_nn]
  · have hone_le_exp : ((1 : ℕ) : ℝ) ≤ orcCodebookScale P Q t w := by
      rw [Nat.cast_one, orcCodebookScale_def]
      exact Real.one_le_exp hsum_nn
    have hone_le_fl : 1 ≤ ⌊orcCodebookScale P Q t w⌋₊ := Nat.le_floor hone_le_exp
    have hpos : 0 < (orcPrefixSize P Q t N w : ℝ) :=
      Nat.cast_pos.mpr (one_le_orcPrefixSize P Q t hN w)
    have hle_scale : (orcPrefixSize P Q t N w : ℝ) ≤ orcCodebookScale P Q t w := by
      calc (orcPrefixSize P Q t N w : ℝ)
          ≤ (max 1 ⌊orcCodebookScale P Q t w⌋₊ : ℕ) :=
            Nat.cast_le.mpr (min_le_right _ _)
        _ = (⌊orcCodebookScale P Q t w⌋₊ : ℝ) := by rw [max_eq_right hone_le_fl]
        _ ≤ orcCodebookScale P Q t w := Nat.floor_le (orcCodebookScale_pos P Q t w).le
    exact (Real.log_le_log hpos hle_scale).trans_eq (by rw [orcCodebookScale_def, Real.log_exp])

/-- Prefix restriction of an $N$-element codebook $c : \mathrm{Fin}\, N \to W$ to its first
$M \le N$ entries. -/
def prefixCodebook {M N : ℕ} (hMN : M ≤ N) (c : Fin N → W) : Fin M → W :=
  fun i ↦ c (Fin.castLE hMN i)

omit [MeasurableSpace W] in
/-- Coordinate evaluation of `prefixCodebook`. -/
@[simp, grind =]
theorem prefixCodebook_apply {M N : ℕ} (hMN : M ≤ N) (c : Fin N → W) (i : Fin M) :
    prefixCodebook hMN c i = c (Fin.castLE hMN i) := by rfl

/-- Prefix restriction `prefixCodebook hMN` preserves the i.i.d. codebook measure. -/
theorem measurePreserving_prefixCodebook {M N : ℕ} (hMN : M ≤ N) (Q : Measure W)
    [IsProbabilityMeasure Q] :
    MeasurePreserving (prefixCodebook (W := W) hMN)
      (codebookMeasure Q N) (codebookMeasure Q M) := by
  have hm : Measurable (prefixCodebook (W := W) hMN) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hMN i)
  refine ⟨hm, ?_⟩
  rw [codebookMeasure_def, codebookMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : Fin N → Set W := fun j ↦ if hj : (j : ℕ) < M then s ⟨j, hj⟩ else Set.univ
  have hpre : prefixCodebook (W := W) hMN ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
    ext c
    simp only [Set.mem_preimage, Set.mem_univ_pi, prefixCodebook_apply, t]
    refine ⟨fun hc j ↦ ?_, fun hc i ↦ ?_⟩
    · split_ifs with hj
      · simpa using hc ⟨j, hj⟩
      · trivial
    · simpa [i.isLt] using hc (Fin.castLE hMN i)
  rw [hpre, Measure.pi_pi]
  have hsplit : (Finset.univ : Finset (Fin N)) =
      Finset.univ.image (Fin.castLE hMN) ∪
        Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < M) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, true_and,
      true_iff]
    exact if hj : (j : ℕ) < M then Or.inl ⟨⟨j, hj⟩, Fin.ext rfl⟩ else Or.inr hj
  have hdisj : Disjoint (Finset.univ.image (Fin.castLE hMN))
      (Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < M)) := by
    rw [Finset.disjoint_left]
    intro j hmem1 hmem2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem1
    have hi := i.isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE] at hmem2
    exact hmem2 hi
  rw [hsplit, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ Fin.castLE_injective hMN h)]
  have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ (j : ℕ) < M), Q (t j) = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp [t, hj]
  rw [h1, mul_one]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [t, i.isLt]

/-- Marginal expectation of any coordinate of `prefixCodebook` under `codebookMeasure Q N`. -/
theorem integral_eval_prefixCodebook {M N : ℕ} (hMN : M ≤ N) (Q : Measure W)
    [IsProbabilityMeasure Q] (i : Fin M) {g : W → ℝ} (hg : AEStronglyMeasurable g Q) :
    ∫ c : Fin N → W, g (prefixCodebook hMN c i) ∂codebookMeasure Q N = ∫ x, g x ∂Q :=
  integral_eval_codebookMeasure Q (Fin.castLE hMN i) hg

/-- Ceiling-clipped prefix codebook count $\min(N, \lceil e^{L_w + t} \rceil)$ implementing
$n \le N_W$ (`main.tex`, lines 238, 242, 254). -/
def orcCeilPrefixSize (P : Kernel W W) (Q : Measure W) (t : ℝ) (N : ℕ) (w : W) : ℕ :=
  min N ⌈orcCodebookScale P Q t w⌉₊

/-- Definitional unfolding of `orcCeilPrefixSize`. -/
theorem orcCeilPrefixSize_def (P : Kernel W W) (Q : Measure W) (t : ℝ) (N : ℕ) (w : W) :
    orcCeilPrefixSize P Q t N w = min N ⌈orcCodebookScale P Q t w⌉₊ := by rfl

/-- For $t \ge 0$ and $N \ge 1$, `1 ≤ orcCeilPrefixSize P Q t N w`. -/
theorem one_le_orcCeilPrefixSize (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht : 0 ≤ t) {N : ℕ}
    (hN : 1 ≤ N) (w : W) : 1 ≤ orcCeilPrefixSize P Q t N w := by
  have hpos : 0 < orcCodebookScale P Q t w := by
    rw [orcCodebookScale_def]
    exact lt_of_lt_of_le zero_lt_one (Real.one_le_exp (add_nonneg (pointwiseKL_nonneg P Q w) ht))
  exact le_min hN (Nat.ceil_pos.mpr hpos)

/-- `orcCeilPrefixSize P Q t N w ≤ N`. -/
theorem orcCeilPrefixSize_le (P : Kernel W W) (Q : Measure W) (t : ℝ) (N : ℕ) (w : W) :
    orcCeilPrefixSize P Q t N w ≤ N :=
  min_le_left N _

/-- When $e^{L_w + t} \le N$, `orcCodebookScale P Q t w ≤ orcCeilPrefixSize P Q t N w`. -/
theorem orcCodebookScale_le_orcCeilPrefixSize (P : Kernel W W) (Q : Measure W) (t : ℝ) {N : ℕ}
    (w : W) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) :
    orcCodebookScale P Q t w ≤ (orcCeilPrefixSize P Q t N w : ℝ) := by
  have hceil : ⌈orcCodebookScale P Q t w⌉₊ ≤ N := Nat.ceil_le.mpr hscale
  rw [orcCeilPrefixSize, min_eq_right hceil]
  exact Nat.le_ceil _

/-- Unclipped stream codebook size $\lceil e^{L_w + t} \rceil$ (`main.tex`, line 238). -/
def orcStreamSize (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) : ℕ :=
  ⌈orcCodebookScale P Q t w⌉₊

/-- Definitional unfolding of `orcStreamSize`. -/
theorem orcStreamSize_def (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) :
    orcStreamSize P Q t w = ⌈orcCodebookScale P Q t w⌉₊ := by rfl

/-- For all $t \in \mathbb{R}$, `1 ≤ orcStreamSize P Q t w`. -/
theorem one_le_orcStreamSize (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) :
    1 ≤ orcStreamSize P Q t w :=
  Nat.ceil_pos.mpr (orcCodebookScale_pos P Q t w)

/-- Unconditionally, `orcCodebookScale P Q t w ≤ orcStreamSize P Q t w`. -/
theorem orcCodebookScale_le_orcStreamSize (P : Kernel W W) (Q : Measure W) (t : ℝ) (w : W) :
    orcCodebookScale P Q t w ≤ (orcStreamSize P Q t w : ℝ) :=
  Nat.le_ceil _

/-- Logarithmic rate bound $\log(\lceil e^{L_w + t} \rceil) \le L_w + t + \log 2$ for $t \ge 0$. -/
theorem log_orcStreamSize_le (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht : 0 ≤ t) (w : W) :
    Real.log (orcStreamSize P Q t w : ℝ) ≤ pointwiseKL P Q w + t + Real.log 2 := by
  have hsum_nn : 0 ≤ pointwiseKL P Q w + t := add_nonneg (pointwiseKL_nonneg P Q w) ht
  have hone_le : 1 ≤ orcCodebookScale P Q t w := by
    rw [orcCodebookScale_def]; exact Real.one_le_exp hsum_nn
  have hpos : 0 < (orcStreamSize P Q t w : ℝ) :=
    Nat.cast_pos.mpr (one_le_orcStreamSize P Q t w)
  have hceil_le : (orcStreamSize P Q t w : ℝ) ≤ 2 * orcCodebookScale P Q t w := by
    have hlt := Nat.ceil_lt_add_one (orcCodebookScale_pos P Q t w).le
    change (orcStreamSize P Q t w : ℝ) < orcCodebookScale P Q t w + 1 at hlt
    linarith
  calc Real.log (orcStreamSize P Q t w : ℝ)
      ≤ Real.log (2 * orcCodebookScale P Q t w) := Real.log_le_log hpos hceil_le
    _ = Real.log 2 + Real.log (orcCodebookScale P Q t w) :=
        Real.log_mul two_ne_zero (orcCodebookScale_pos P Q t w).ne'
    _ = pointwiseKL P Q w + t + Real.log 2 := by
        rw [orcCodebookScale_def, Real.log_exp]; ring

/-- Logarithmic rate bound $\log(\min(N, \lceil e^{L_w + t} \rceil)) \le L_w + t + \log 2$ for
$t \ge 0$. -/
theorem log_orcCeilPrefixSize_le (P : Kernel W W) (Q : Measure W) {t : ℝ} (ht : 0 ≤ t) (N : ℕ)
    (w : W) : Real.log (orcCeilPrefixSize P Q t N w : ℝ) ≤ pointwiseKL P Q w + t + Real.log 2 := by
  have hsum_nn : 0 ≤ pointwiseKL P Q w + t := add_nonneg (pointwiseKL_nonneg P Q w) ht
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [orcCeilPrefixSize, Nat.zero_min, Nat.cast_zero, Real.log_zero]
    linarith
  · have hpos : 0 < (orcCeilPrefixSize P Q t N w : ℝ) :=
      Nat.cast_pos.mpr (one_le_orcCeilPrefixSize P Q ht hN w)
    have hle : (orcCeilPrefixSize P Q t N w : ℝ) ≤ (orcStreamSize P Q t w : ℝ) :=
      Nat.cast_le.mpr (min_le_right _ _)
    exact (Real.log_le_log hpos hle).trans (log_orcStreamSize_le P Q ht w)

/-- Infinite i.i.d. codebook stream distribution $Q^{\otimes \mathbb{N}}$ on $\mathbb{N} \to W$. -/
def streamCodebookMeasure (Q : Measure W) : Measure (ℕ → W) :=
  Measure.infinitePi fun _ : ℕ ↦ Q

/-- Definitional unfolding of `streamCodebookMeasure`. -/
theorem streamCodebookMeasure_def (Q : Measure W) :
    streamCodebookMeasure Q = Measure.infinitePi (fun _ : ℕ ↦ Q) := by rfl

/-- `streamCodebookMeasure Q` is a probability measure whenever `Q` is. -/
scoped instance isProbabilityMeasure_streamCodebookMeasure (Q : Measure W)
    [IsProbabilityMeasure Q] : IsProbabilityMeasure (streamCodebookMeasure Q) := by
  rw [streamCodebookMeasure_def]
  infer_instance

/-- Prefix projection of an infinite codebook stream $c : \mathbb{N} \to W$ to its first $m$
codewords. -/
def streamPrefix (m : ℕ) (c : ℕ → W) : Fin m → W :=
  fun i ↦ c i

omit [MeasurableSpace W] in
/-- Coordinate evaluation of `streamPrefix`. -/
@[simp, grind =]
theorem streamPrefix_apply (m : ℕ) (c : ℕ → W) (i : Fin m) :
    streamPrefix m c i = c i := by rfl

/-- Prefix projection `streamPrefix m` pushes `streamCodebookMeasure Q` forward to
`codebookMeasure Q m`. -/
theorem measurePreserving_streamPrefix (m : ℕ) (Q : Measure W) [IsProbabilityMeasure Q] :
    MeasurePreserving (streamPrefix (W := W) m) (streamCodebookMeasure Q)
      (codebookMeasure Q m) := by
  have hm : Measurable (streamPrefix (W := W) m) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (i : ℕ)
  refine ⟨hm, ?_⟩
  rw [streamCodebookMeasure_def, codebookMeasure_def]
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let t : ℕ → Set W := fun j ↦ if hj : j < m then s ⟨j, hj⟩ else Set.univ
  have hpre : streamPrefix (W := W) m ⁻¹' Set.pi Set.univ s =
      Set.pi (Finset.range m : Set ℕ) t := by
    ext c
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Finset.mem_coe,
      Finset.mem_range, streamPrefix_apply, t]
    refine ⟨fun hc j hj ↦ ?_, fun hc i ↦ ?_⟩
    · rw [dite_eq_left hj]
      exact hc ⟨j, hj⟩
    · have hi := hc (i : ℕ) i.isLt
      rwa [dite_eq_left i.isLt] at hi
  have ht_meas : ∀ j ∈ Finset.range m, MeasurableSet (t j) := fun j hj ↦ by
    simp only [Finset.mem_range] at hj
    dsimp only [t]
    rw [dite_eq_left hj]
    exact hs ⟨j, hj⟩
  rw [hpre, Measure.infinitePi_pi _ ht_meas]
  refine (Finset.prod_bij (fun (i : Fin m) _ ↦ (i : ℕ))
    (fun i _ ↦ Finset.mem_range.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ ?_).symm
  dsimp only [t]
  rw [dite_eq_left i.isLt]

/-- Expectation of a finite-prefix observable under `streamCodebookMeasure Q` equals its
expectation under `codebookMeasure Q m`. -/
theorem integral_streamPrefix_eq_codebookMeasure {m : ℕ} (Q : Measure W) [IsProbabilityMeasure Q]
    {g : (Fin m → W) → ℝ} (hg : AEStronglyMeasurable g (codebookMeasure Q m)) :
    ∫ c : ℕ → W, g (streamPrefix m c) ∂streamCodebookMeasure Q =
      ∫ c' : Fin m → W, g c' ∂codebookMeasure Q m := by
  have hpres := measurePreserving_streamPrefix (W := W) m Q
  rw [← hpres.map_eq,
    integral_map hpres.measurable.aemeasurable (by rw [hpres.map_eq]; exact hg)]

variable [NormedAddCommGroup W]

/-- Encoder-averaged squared generalization error gap (`main.tex`, lines 301 and 305). -/
def expectedGenSqGap {n N : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W) (c : Fin N → W) : ℝ :=
  mrcExpectation P Q w c
    (fun k ↦ genError μ ℓ s (decodeModel c k (W_e w c k)) ^ 2 - genError μ ℓ s (c k) ^ 2)

/-- Definitional unfolding of `expectedGenSqGap`. -/
theorem expectedGenSqGap_def {n N : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ) (P : Kernel W W)
    (Q : Measure W) (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W)
    (c : Fin N → W) :
    expectedGenSqGap μ ℓ P Q W_e s w c = mrcExpectation P Q w c
      (fun k ↦ genError μ ℓ s (decodeModel c k (W_e w c k)) ^ 2 - genError μ ℓ s (c k) ^ 2) := by
  rfl

/-- Encoder-averaged precision norm $\mathbb{E}_K[\|W_\epsilon\|]$ (`main.tex`, lines 146, 306). -/
def mrcExpectedPrecisionNorm {N : ℕ} (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (w : W) (c : Fin N → W) : ℝ :=
  mrcExpectation P Q w c (fun k ↦ ‖W_e w c k‖)

/-- Definitional unfolding of `mrcExpectedPrecisionNorm`. -/
theorem mrcExpectedPrecisionNorm_def {N : ℕ} (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (w : W) (c : Fin N → W) :
    mrcExpectedPrecisionNorm P Q W_e w c = mrcExpectation P Q w c (fun k ↦ ‖W_e w c k‖) := by rfl

/-- `mrcExpectedPrecisionNorm` is nonnegative everywhere. -/
theorem mrcExpectedPrecisionNorm_nonneg {N : ℕ} (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (w : W) (c : Fin N → W) :
    0 ≤ mrcExpectedPrecisionNorm P Q W_e w c := by
  rw [mrcExpectedPrecisionNorm, mrcExpectation_def]
  exact div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _)
    (rnDensity_nonneg P Q w (c i))) (Finset.sum_nonneg fun i _ ↦ rnDensity_nonneg P Q w (c i))

/-- **Remark 3 for `expectedGenSqGap`** (`main.tex`, line 170): vanishes for `noPrecision`. -/
@[simp, grind =]
theorem expectedGenSqGap_noPrecision {n N : ℕ} (μ : Measure Z) (ℓ : Z → W → ℝ)
    (P : Kernel W W) (Q : Measure W) (s : Fin n → Z) (w : W) (c : Fin N → W) :
    expectedGenSqGap μ ℓ P Q noPrecision s w c = 0 := by
  simpa [expectedGenSqGap] using mrcExpectation_const_mul P Q w c 0 (fun _ ↦ 0)

/-- **Remark 3 for `mrcExpectedPrecisionNorm`** (`main.tex`, line 170): vanishes for
`noPrecision`. -/
@[simp, grind =]
theorem mrcExpectedPrecisionNorm_noPrecision {N : ℕ} (P : Kernel W W)
    (Q : Measure W) (w : W) (c : Fin N → W) : mrcExpectedPrecisionNorm P Q noPrecision w c = 0 := by
  simpa [mrcExpectedPrecisionNorm] using mrcExpectation_const_mul P Q w c 0 (fun _ ↦ 0)

/-- Uniform upper bound `expectedGenSqGap ≤ 1` (`main.tex`, step `(a)`, line 306). -/
theorem expectedGenSqGap_le_one (μ : Measure Z) [IsProbabilityMeasure μ] {n N : ℕ} {ℓ : Z → W → ℝ}
    (hℓ : IsUnitBoundedLoss ℓ) (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W) (c : Fin N → W) :
    expectedGenSqGap μ ℓ P Q W_e s w c ≤ 1 := by
  by_cases hsum : ∑ i : Fin N, rnDensity P Q w (c i) = 0
  · rw [expectedGenSqGap, mrcExpectation_def]; simp [hsum]
  · exact (mrcExpectation_mono P Q w c fun k ↦
      sq_genError_decodeModel_sub_sq_le_one hℓ s c k (W_e w c k)).trans_eq
      (mrcExpectation_const P Q w c 1 hsum)

/-- Lipschitz bound `expectedGenSqGap ≤ 4 * L * mrcExpectedPrecisionNorm` (step `(b)`, line 307). -/
theorem expectedGenSqGap_le_four_mul_mrcExpectedPrecisionNorm (μ : Measure Z)
    [IsProbabilityMeasure μ] {n N : ℕ} {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ) (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W) (c : Fin N → W) :
    expectedGenSqGap μ ℓ P Q W_e s w c ≤ 4 * L * mrcExpectedPrecisionNorm P Q W_e w c := by
  refine (mrcExpectation_mono P Q w c fun k ↦
    sq_genError_decodeModel_sub_sq_le hℓ hL hL_nn s c k (W_e w c k)
      (hℓ_int _) (hℓ_int _)).trans_eq ?_
  rw [mrcExpectation_const_mul, mrcExpectedPrecisionNorm]

/-- Pointwise threshold splitting bound for steps `(a)` and `(b)` (`main.tex`, lines 305–308). -/
theorem expectedGenSqGap_le_indicator_add_four_mul (μ : Measure Z) [IsProbabilityMeasure μ]
    {n N : ℕ} {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ) (P : Kernel W W) (Q : Measure W)
    (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W) {α_w : ℝ} (hα : 0 ≤ α_w)
    (c : Fin N → W) :
    expectedGenSqGap μ ℓ P Q W_e s w c ≤
      {c' : Fin N → W | α_w < mrcExpectedPrecisionNorm P Q W_e w c'}.indicator
        (fun _ ↦ (1 : ℝ)) c + 4 * L * α_w := by
  by_cases hgt : α_w < mrcExpectedPrecisionNorm P Q W_e w c
  · rw [indicator_of_mem hgt]
    linarith [expectedGenSqGap_le_one μ hℓ P Q W_e s w c, mul_nonneg hL_nn hα]
  · rw [indicator_of_notMem hgt, zero_add]
    exact (expectedGenSqGap_le_four_mul_mrcExpectedPrecisionNorm μ hℓ hL hL_nn hℓ_int P Q W_e s w
      c).trans (mul_le_mul_of_nonneg_left (not_lt.mp hgt) (by positivity))

/-- Codebook-averaged distortion bound at fixed $w \in \mathcal{W}$ (`main.tex`, lines 305–308). -/
theorem integral_expectedGenSqGap_codebookMeasure_le (μ : Measure Z) [IsProbabilityMeasure μ]
    {n N : ℕ} {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_nn : 0 ≤ L)
    (hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ) (P : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] (W_e : W → (Fin N → W) → Fin N → W) (s : Fin n → Z) (w : W)
    {α_w : ℝ} (hα : 0 ≤ α_w)
    (hgap_int : Integrable (expectedGenSqGap μ ℓ P Q W_e s w) (codebookMeasure Q N))
    (hmeas : MeasurableSet {c : Fin N → W | α_w < mrcExpectedPrecisionNorm P Q W_e w c}) :
    ∫ c, expectedGenSqGap μ ℓ P Q W_e s w c ∂codebookMeasure Q N ≤
      (codebookMeasure Q N).real {c : Fin N → W | α_w < mrcExpectedPrecisionNorm P Q W_e w c} +
        4 * L * α_w := by
  set S_α := {c : Fin N → W | α_w < mrcExpectedPrecisionNorm P Q W_e w c}
  have hind_int : Integrable (S_α.indicator fun _ ↦ (1 : ℝ)) (codebookMeasure Q N) :=
    (integrable_const (1 : ℝ)).indicator hmeas
  have hle := integral_mono hgap_int (hind_int.add (integrable_const _)) fun c ↦
    expectedGenSqGap_le_indicator_add_four_mul μ hℓ hL hL_nn hℓ_int P Q W_e s w hα c
  rwa [Pi.add_def, integral_add hind_int (integrable_const _), integral_indicator_const 1 hmeas,
    smul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] at hle

/-- **First Compressibility Distortion Inequality** (`main.tex`, line 146 and lines 305–312). -/
theorem integral_integral_expectedGenSqGap_le (μ : Measure Z) [IsProbabilityMeasure μ] {n N : ℕ}
    {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ) (hL : IsHypothesisLipschitzLoss ℓ L)
    (hL_nn : 0 ≤ L) (hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ) (P : Kernel W W)
    (Q ν_W : Measure W) [IsProbabilityMeasure Q] (W_e : W → (Fin N → W) → Fin N → W)
    (s : Fin n → Z) {α : W → ℝ} (hα : ∀ w, 0 ≤ α w)
    (hgap_int : ∀ w, Integrable (expectedGenSqGap μ ℓ P Q W_e s w) (codebookMeasure Q N))
    (hmeas : ∀ w, MeasurableSet {c : Fin N → W | α w < mrcExpectedPrecisionNorm P Q W_e w c})
    (hlhs_int : Integrable (fun w ↦ ∫ c, expectedGenSqGap μ ℓ P Q W_e s w c
      ∂codebookMeasure Q N) ν_W)
    (hrhs_int : Integrable (fun w ↦ (codebookMeasure Q N).real
      {c : Fin N → W | α w < mrcExpectedPrecisionNorm P Q W_e w c} + 4 * L * α w) ν_W) :
    ∫ w, (∫ c, expectedGenSqGap μ ℓ P Q W_e s w c ∂codebookMeasure Q N) ∂ν_W ≤
      ∫ w, ((codebookMeasure Q N).real
        {c : Fin N → W | α w < mrcExpectedPrecisionNorm P Q W_e w c} + 4 * L * α w) ∂ν_W :=
  integral_mono hlhs_int hrhs_int fun w ↦
    integral_expectedGenSqGap_codebookMeasure_le μ hℓ hL hL_nn hℓ_int P Q W_e s w (hα w)
      (hgap_int w) (hmeas w)

/-- Under `IsValidPrecision W_e`, $\mathbb{E}_K[\|W_\epsilon\|] \le
\mathbb{E}_K[\|W - \tilde{W}_{\mathbf{U}}[K]\|]$ (`main.tex`, line 315). -/
theorem mrcExpectedPrecisionNorm_le_mrcExpectedDist {N : ℕ} (P : Kernel W W) (Q : Measure W)
    {W_e : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_e) (w : W) (c : Fin N → W) :
    mrcExpectedPrecisionNorm P Q W_e w c ≤ mrcExpectedDist P Q w c := by
  rw [mrcExpectedPrecisionNorm, mrcExpectedDist_def]
  exact mrcExpectation_mono P Q w c fun k ↦ (isValidPrecision_iff.mp hW_eps w c k).1

/-- Tail probability comparison under `IsValidPrecision` (`main.tex`, lines 315–318). -/
theorem prob_mrcExpectedPrecisionNorm_gt_le_prob_mrcExpectedDist_gt {N : ℕ} (P : Kernel W W)
    (Q : Measure W) [IsProbabilityMeasure Q] {W_e : W → (Fin N → W) → Fin N → W}
    (hW_eps : IsValidPrecision W_e) (w : W) (α_w : ℝ) :
    (codebookMeasure Q N).real {c : Fin N → W | α_w < mrcExpectedPrecisionNorm P Q W_e w c} ≤
      (codebookMeasure Q N).real {c : Fin N → W | α_w < mrcExpectedDist P Q w c} :=
  measureReal_mono fun c (hc : α_w < _) ↦ hc.trans_le
    (mrcExpectedPrecisionNorm_le_mrcExpectedDist P Q hW_eps w c)

/-- Balancing parameter $\epsilon_w$ (`main.tex`, line 319). -/
def orcBalancingEps (P : Kernel W W) (Q : Measure W) (L t : ℝ) (w : W) : ℝ :=
  Real.sqrt (orcErrorParam P Q t w) /
    (Real.sqrt (orcErrorParam P Q t w) + Real.sqrt (4 * L * quantizationRMS P w))

/-- Definitional unfolding of `orcBalancingEps`. -/
theorem orcBalancingEps_def (P : Kernel W W) (Q : Measure W) (L t : ℝ) (w : W) :
    orcBalancingEps P Q L t w = Real.sqrt (orcErrorParam P Q t w) /
      (Real.sqrt (orcErrorParam P Q t w) + Real.sqrt (4 * L * quantizationRMS P w)) := by rfl

/-- `orcBalancingEps` is strictly positive for all $w \in \mathcal{W}$. -/
theorem orcBalancingEps_pos (P : Kernel W W) (Q : Measure W) (L t : ℝ) (w : W) :
    0 < orcBalancingEps P Q L t w := by
  rw [orcBalancingEps]
  have hb := Real.sqrt_pos.mpr (orcErrorParam_pos P Q t w)
  exact div_pos hb (add_pos_of_pos_of_nonneg hb (Real.sqrt_nonneg _))

/-- `orcBalancingEps` is at most $1$. -/
theorem orcBalancingEps_le_one (P : Kernel W W) (Q : Measure W) (L t : ℝ) (w : W) :
    orcBalancingEps P Q L t w ≤ 1 := by
  rw [orcBalancingEps]
  have hb := Real.sqrt_pos.mpr (orcErrorParam_pos P Q t w)
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (by positivity)

/-- When $\mathfrak{L} > 0$ and $\sigma_{0,w} > 0$, `orcBalancingEps P Q L t w < 1`. -/
theorem orcBalancingEps_lt_one (P : Kernel W W) (Q : Measure W) {L : ℝ} (hL : 0 < L) (t : ℝ)
    {w : W} (hσ : 0 < quantizationRMS P w) : orcBalancingEps P Q L t w < 1 := by
  rw [orcBalancingEps]
  have hb := Real.sqrt_pos.mpr (orcErrorParam_pos P Q t w)
  have hy : 0 < Real.sqrt (4 * L * quantizationRMS P w) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_one (by linarith)]
  linarith

/-- **Exact algebraic balancing identity** (`main.tex`, Section V Part ii, lines 319–322). -/
theorem orcBalancing_identity (P : Kernel W W) (Q : Measure W) {L : ℝ} (hL_nn : 0 ≤ L) (t : ℝ)
    (w : W) :
    2 * (orcErrorParam P Q t w / orcBalancingEps P Q L t w) +
      8 * L * (quantizationRMS P w * orcBalancingEps P Q L t w /
        (1 - orcBalancingEps P Q L t w)) =
      2 * orcErrorParam P Q t w +
        8 * Real.sqrt (L * orcErrorParam P Q t w * quantizationRMS P w) := by
  set b := orcErrorParam P Q t w
  set σ := quantizationRMS P w
  set x := Real.sqrt b
  set y := Real.sqrt (4 * L * σ)
  have hb_pos : 0 < b := orcErrorParam_pos P Q t w
  have hσ_nn : 0 ≤ σ := quantizationRMS_nonneg P w
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hb_pos
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = b := Real.sq_sqrt hb_pos.le
  have hy_sq : y ^ 2 = 4 * L * σ := Real.sq_sqrt (by positivity)
  have hxy_sqrt : x * y = 2 * Real.sqrt (L * b * σ) := by
    dsimp [x, y]
    rw [← Real.sqrt_mul hb_pos.le,
      show b * (4 * L * σ) = (2 : ℝ) ^ 2 * (L * b * σ) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  change 2 * (b / (x / (x + y))) + 8 * L * (σ * (x / (x + y)) / (1 - x / (x + y))) =
    2 * b + 8 * Real.sqrt (L * b * σ)
  rcases eq_or_lt_of_le hy_nn with hy0 | hy_pos
  · have hxy0 : Real.sqrt (L * b * σ) = 0 := by
      linarith [show 2 * Real.sqrt (L * b * σ) = 0 by rw [← hxy_sqrt, ← hy0, mul_zero]]
    simp [← hy0, hx_pos.ne', hxy0]
  · have hsum_ne : x + y ≠ 0 := (add_pos hx_pos hy_pos).ne'
    have hx_ne : x ≠ 0 := hx_pos.ne'
    have hy_ne : y ≠ 0 := hy_pos.ne'
    have h1 : 2 * (b / (x / (x + y))) = 2 * b + 2 * (x * y) := by rw [← hx_sq]; field_simp
    have h2 : 8 * L * (σ * (x / (x + y)) / (1 - x / (x + y))) = 2 * (x * y) := by
      rw [show 1 - x / (x + y) = y / (x + y) by field_simp; ring,
        show 8 * L * (σ * (x / (x + y)) / (y / (x + y))) =
          2 * (4 * L * σ) * ((x / (x + y)) / (y / (x + y))) by ring, ← hy_sq]
      field_simp
    rw [h1, h2, hxy_sqrt]; ring

variable [OpensMeasurableSpace W]

private theorem prob_mrcExpectedDist_pos_eq_zero {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W)
    (Q : Measure W) {t : ℝ} (ht : 0 ≤ t) (w : W) [IsProbabilityMeasure (P w)]
    [IsProbabilityMeasure Q] (hac : P w ≪ Q) (hscale : orcCodebookScale P Q t w ≤ (N : ℝ))
    (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) (h0 : 0 = quantizationRMS P w) :
    (codebookMeasure Q N).real {c : Fin N → W | 0 < mrcExpectedDist P Q w c} = 0 := by
  have hI0 : quantizationMeanDist P w = 0 :=
    le_antisymm ((quantizationMeanDist_le_quantizationRMS P w h2).trans_eq h0.symm)
      (quantizationMeanDist_nonneg P w)
  have hclaim := claim_empiricalWeightedDist_l1_bound hN P Q ht w hac hscale h2
  rw [← h0, zero_mul] at hclaim
  have hg := (integrable_mul_rnDensity_iff P Q w hac).mpr
    (memLp_one_iff_integrable.mp (h2.mono_exponent one_le_two))
  have havg : Integrable (fun c : Fin N → W ↦ empiricalWeightedDist P Q w c)
      (codebookMeasure Q N) := by
    simp_rw [empiricalWeightedDist_def]
    exact Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦ by
      rw [codebookMeasure_def]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin N ↦ Q)
        i).integrable_comp_of_integrable hg) _
  have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _)
    ((havg.sub (integrable_const _)).norm)).mp
    (le_antisymm hclaim (integral_nonneg fun _ ↦ abs_nonneg _))
  have hnull : codebookMeasure Q N {c : Fin N → W | 0 < mrcExpectedDist P Q w c} = 0 := by
    refine measure_mono_null (fun c (hc : 0 < mrcExpectedDist P Q w c) ↦ ?_) (ae_iff.mp hae)
    rw [mrcExpectedDist_eq_div hN P Q w c] at hc
    intro (hzero : |empiricalWeightedDist P Q w c - quantizationMeanDist P w| = 0)
    rw [hI0, sub_zero, abs_eq_zero] at hzero
    rw [hzero, zero_div] at hc
    exact lt_irrefl 0 hc
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- Tail bound form of repaired Eq. (17) (`main.tex`, Section V Part i, line 290). -/
theorem prob_mrcExpectedDist_gt_le {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W)
    {t ε_w : ℝ} (ht : 0 ≤ t) (hε_pos : 0 < ε_w) (hε_lt : ε_w < 1) (w : W)
    [IsProbabilityMeasure (P w)] [IsProbabilityMeasure Q] (hac : P w ≪ Q)
    (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) :
    (codebookMeasure Q N).real {c : Fin N → W |
      quantizationMeanDist P w + 2 * quantizationRMS P w * ε_w / (1 - ε_w) <
        mrcExpectedDist P Q w c} ≤ 2 * (orcErrorParam P Q t w / ε_w) := by
  rcases eq_or_lt_of_le (quantizationRMS_nonneg P w) with h0 | hpos
  · have hnn : 0 ≤ quantizationMeanDist P w + 2 * quantizationRMS P w * ε_w / (1 - ε_w) := by
      have := quantizationMeanDist_nonneg P w; rw [← h0]; positivity
    have hsub0 : {c : Fin N → W | quantizationMeanDist P w + 2 * quantizationRMS P w * ε_w /
        (1 - ε_w) < mrcExpectedDist P Q w c} ⊆
        {c : Fin N → W | 0 < mrcExpectedDist P Q w c} := fun _ hc ↦ hnn.trans_lt hc
    have h0' := (measureReal_mono hsub0).trans_eq
      (prob_mrcExpectedDist_pos_eq_zero hN P Q ht w hac hscale h2 h0)
    exact h0'.trans (by have := orcErrorParam_pos P Q t w; positivity)
  · let E₁ : Set (Fin N → W) := {c | quantizationRMS P w * ε_w <
      |empiricalWeightedDist P Q w c - quantizationMeanDist P w|}
    let E₂ : Set (Fin N → W) := {c | ε_w < |empiricalWeightMean P Q w c - 1|}
    have hsub : {c : Fin N → W | quantizationMeanDist P w + 2 * quantizationRMS P w * ε_w /
        (1 - ε_w) < mrcExpectedDist P Q w c} ⊆ E₁ ∪ E₂ := fun c hc ↦ by
      by_contra hnot
      rcases not_or.mp hnot with ⟨h1, h2_not⟩
      simp only [E₁, E₂, mem_ofPred_eq, not_lt] at h1 h2_not hc
      have hrat := mrcExpectedDist_le_add_div hN P Q w c h1 h2_not hε_lt
      have hmean_le := quantizationMeanDist_le_quantizationRMS P w h2
      have hnum : quantizationRMS P w * ε_w + quantizationMeanDist P w * ε_w ≤
          2 * quantizationRMS P w * ε_w := by nlinarith
      linarith [div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 1 - ε_w)]
    have hp1 := (prob_empiricalWeightedDist_sub_gt_le hN P Q ht (mul_pos hpos hε_pos) w hac hscale
      h2).trans_eq (mul_div_mul_left _ _ hpos.ne')
    have hp2 := prob_empiricalWeightMean_sub_one_gt_le hN P Q ht hε_pos w hac hscale
    exact (measureReal_mono hsub).trans ((measureReal_union_le E₁ E₂).trans (by linarith))

/-- Balanced distortion threshold $\alpha_w$ (`main.tex`, line 319). -/
def orcBalancingThreshold (P : Kernel W W) (Q : Measure W) (L t : ℝ) (w : W) : ℝ :=
  quantizationMeanDist P w +
    2 * quantizationRMS P w * orcBalancingEps P Q L t w / (1 - orcBalancingEps P Q L t w)

omit [OpensMeasurableSpace W] in
/-- Definitional unfolding of `orcBalancingThreshold`. -/
theorem orcBalancingThreshold_def (P : Kernel W W) (Q : Measure W) (L t : ℝ) (w : W) :
    orcBalancingThreshold P Q L t w = quantizationMeanDist P w +
      2 * quantizationRMS P w * orcBalancingEps P Q L t w /
        (1 - orcBalancingEps P Q L t w) := by rfl

omit [OpensMeasurableSpace W] in
/-- `orcBalancingThreshold` is nonnegative everywhere. -/
theorem orcBalancingThreshold_nonneg (P : Kernel W W) (Q : Measure W) (L t : ℝ) (w : W) :
    0 ≤ orcBalancingThreshold P Q L t w := by
  rw [orcBalancingThreshold]
  have h1 := quantizationMeanDist_nonneg P w
  have h2 := quantizationRMS_nonneg P w
  have h3 := (orcBalancingEps_pos P Q L t w).le
  have h4 := sub_nonneg.mpr (orcBalancingEps_le_one P Q L t w)
  positivity

/-- Pointwise bound at $w \in \mathcal{W}$ for the second distortion inequality (lines 315–322). -/
theorem orcDistortion_pointwise_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) (Q : Measure W)
    [IsProbabilityMeasure Q] {W_e : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_e)
    {L t : ℝ} (hL_pos : 0 < L) (ht : 0 ≤ t) (w : W) [IsProbabilityMeasure (P w)] (hac : P w ≪ Q)
    (hscale : orcCodebookScale P Q t w ≤ (N : ℝ)) (h2 : MemLp (fun x ↦ ‖w - x‖) 2 (P w)) :
    (codebookMeasure Q N).real {c : Fin N → W |
      orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q W_e w c} +
      4 * L * orcBalancingThreshold P Q L t w ≤
      2 * orcErrorParam P Q t w +
        8 * Real.sqrt (L * orcErrorParam P Q t w * quantizationRMS P w) +
        4 * L * quantizationMeanDist P w := by
  have hprob_le := prob_mrcExpectedPrecisionNorm_gt_le_prob_mrcExpectedDist_gt P Q hW_eps w
    (orcBalancingThreshold P Q L t w)
  rcases eq_or_lt_of_le (quantizationRMS_nonneg P w) with hσ0 | hσ_pos
  · have hI0 : quantizationMeanDist P w = 0 :=
      le_antisymm ((quantizationMeanDist_le_quantizationRMS P w h2).trans_eq hσ0.symm)
        (quantizationMeanDist_nonneg P w)
    have hα0 : orcBalancingThreshold P Q L t w = 0 := by
      simp [orcBalancingThreshold, hI0, ← hσ0]
    have hreal0 : (codebookMeasure Q N).real {c : Fin N → W |
        orcBalancingThreshold P Q L t w < mrcExpectedDist P Q w c} = 0 := by
      rw [hα0]; exact prob_mrcExpectedDist_pos_eq_zero hN P Q ht w hac hscale h2 hσ0
    rw [le_antisymm (hprob_le.trans_eq hreal0) measureReal_nonneg]
    simp only [hα0, hI0, ← hσ0, mul_zero, Real.sqrt_zero, add_zero]
    linarith [orcErrorParam_pos P Q t w]
  · have htail := prob_mrcExpectedDist_gt_le hN P Q ht (orcBalancingEps_pos P Q L t w)
      (orcBalancingEps_lt_one P Q hL_pos t hσ_pos) w hac hscale h2
    rw [← orcBalancingThreshold] at htail
    have hbal := orcBalancing_identity P Q hL_pos.le t w
    linarith [show 4 * L * orcBalancingThreshold P Q L t w =
      4 * L * quantizationMeanDist P w +
        8 * L * (quantizationRMS P w * orcBalancingEps P Q L t w /
          (1 - orcBalancingEps P Q L t w)) by rw [orcBalancingThreshold]; ring]

omit [OpensMeasurableSpace W] in
private theorem cs_sqrt_orc_rms (P : Kernel W W) (Q ν_W : Measure W) [IsProbabilityMeasure ν_W]
    (t : ℝ) (hb_int : Integrable (orcErrorParam P Q t) ν_W)
    (hσ2 : MemLp (quantizationRMS P) 2 ν_W) :
    Integrable (fun w ↦ Real.sqrt (orcErrorParam P Q t w * quantizationRMS P w)) ν_W ∧
      ∫ w, Real.sqrt (orcErrorParam P Q t w * quantizationRMS P w) ∂ν_W ≤
        Real.sqrt ((∫ w, orcErrorParam P Q t w ∂ν_W) * (∫ w, quantizationRMS P w ∂ν_W)) := by
  have hσ_int := memLp_one_iff_integrable.mp (hσ2.mono_exponent one_le_two)
  have hb_s2 : MemLp (fun w ↦ Real.sqrt (orcErrorParam P Q t w)) 2 ν_W :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hb_int.aestronglyMeasurable)).mpr
      (hb_int.congr (ae_of_all _ fun w ↦ (Real.sq_sqrt (orcErrorParam_pos P Q t w).le).symm))
  have hσ_s2 : MemLp (fun w ↦ Real.sqrt (quantizationRMS P w)) 2 ν_W :=
    (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable
      hσ_int.aestronglyMeasurable)).mpr
      (hσ_int.congr (ae_of_all _ fun w ↦ (Real.sq_sqrt (quantizationRMS_nonneg P w)).symm))
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hb_s2 hσ_s2
  simp_rw [fun w ↦ Real.sq_sqrt (orcErrorParam_pos P Q t w).le,
    fun w ↦ Real.sq_sqrt (quantizationRMS_nonneg P w),
    fun w ↦ (Real.sqrt_mul (orcErrorParam_pos P Q t w).le _).symm] at hcs
  refine ⟨(hb_s2.integrable_mul hσ_s2).congr
    (ae_of_all _ fun w ↦ (Real.sqrt_mul (orcErrorParam_pos P Q t w).le _).symm), ?_⟩
  rw [← Real.sqrt_sq (integral_nonneg fun _ ↦ Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt hcs

omit [OpensMeasurableSpace W] in
/-- **Two Cauchy–Schwarz steps for the ORC distortion bound** (`main.tex`, lines 322–324). -/
theorem orcDistortion_cauchy_schwarz_bound (P : Kernel W W) (Q ν_W : Measure W)
    [IsProbabilityMeasure ν_W] {L : ℝ} (hL_nn : 0 ≤ L) (t : ℝ)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W) :
    2 * (∫ w, orcErrorParam P Q t w ∂ν_W) +
      8 * Real.sqrt L * (∫ w, Real.sqrt (orcErrorParam P Q t w * quantizationRMS P w) ∂ν_W) ≤
      2 * (∫ w, orcErrorParam P Q t w ∂ν_W) +
        8 * Real.sqrt L * Real.sqrt ((∫ w, orcErrorParam P Q t w ∂ν_W) *
          (∫ w, quantizationRMS P w ∂ν_W)) ∧
    2 * (∫ w, orcErrorParam P Q t w ∂ν_W) +
      8 * Real.sqrt L * Real.sqrt ((∫ w, orcErrorParam P Q t w ∂ν_W) *
        (∫ w, quantizationRMS P w ∂ν_W)) ≤
      orcDistortionTerm P Q L t ν_W := by
  have hstep1 := (cs_sqrt_orc_rms P Q ν_W t hb_int hσ2).2
  have hstep2 := integral_quantizationRMS_le_jointQuantizationRMS P ν_W hσ2
  have hb_int_nn : 0 ≤ ∫ w, orcErrorParam P Q t w ∂ν_W :=
    integral_nonneg fun w ↦ (orcErrorParam_pos P Q t w).le
  refine ⟨by linarith [mul_le_mul_of_nonneg_left hstep1 (by positivity : 0 ≤ 8 * Real.sqrt L)], ?_⟩
  rw [orcDistortionTerm]
  have hrad : Real.sqrt L * Real.sqrt ((∫ w, orcErrorParam P Q t w ∂ν_W) *
      (∫ w, quantizationRMS P w ∂ν_W)) ≤
      Real.sqrt (L * jointQuantizationRMS P ν_W * ∫ w, orcErrorParam P Q t w ∂ν_W) := by
    rw [← Real.sqrt_mul hL_nn]
    refine Real.sqrt_le_sqrt ?_
    calc L * ((∫ w, orcErrorParam P Q t w ∂ν_W) * (∫ w, quantizationRMS P w ∂ν_W))
        ≤ L * ((∫ w, orcErrorParam P Q t w ∂ν_W) * jointQuantizationRMS P ν_W) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 hb_int_nn) hL_nn
      _ = L * jointQuantizationRMS P ν_W * ∫ w, orcErrorParam P Q t w ∂ν_W := by ring
  linarith

/-- **Second Compressibility Distortion Inequality** (`main.tex`, line 147 and lines 315–326). -/
theorem orcDistortion_integrated_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) [IsMarkovKernel P]
    (Q ν_W : Measure W) [IsProbabilityMeasure Q] [IsProbabilityMeasure ν_W]
    {W_e : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_e) {L t : ℝ} (hL_pos : 0 < L)
    (ht : 0 ≤ t) (hac : ∀ᵐ w ∂ν_W, P w ≪ Q)
    (hscale : ∀ᵐ w ∂ν_W, orcCodebookScale P Q t w ≤ (N : ℝ))
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w))
    (hlhs_int : Integrable (fun w ↦ (codebookMeasure Q N).real
      {c : Fin N → W | orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q W_e w c} +
      4 * L * orcBalancingThreshold P Q L t w) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W) :
    ∫ w, ((codebookMeasure Q N).real
      {c : Fin N → W | orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q W_e w c} +
      4 * L * orcBalancingThreshold P Q L t w) ∂ν_W ≤
      orcDistortionTerm P Q L t ν_W + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W := by
  have hprod_int := (cs_sqrt_orc_rms P Q ν_W t hb_int hσ2).1
  have hrhs_int : Integrable (fun w ↦ 2 * orcErrorParam P Q t w +
      (8 * Real.sqrt L) * Real.sqrt (orcErrorParam P Q t w * quantizationRMS P w) +
      4 * L * quantizationMeanDist P w) ν_W :=
    ((hb_int.const_mul 2).fun_add (hprod_int.const_mul (8 * Real.sqrt L))).fun_add
      (hI_int.const_mul (4 * L))
  have hae : ∀ᵐ w ∂ν_W, (codebookMeasure Q N).real
      {c : Fin N → W | orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q W_e w c} +
      4 * L * orcBalancingThreshold P Q L t w ≤
      2 * orcErrorParam P Q t w +
        (8 * Real.sqrt L) * Real.sqrt (orcErrorParam P Q t w * quantizationRMS P w) +
        4 * L * quantizationMeanDist P w := by
    filter_upwards [hac, hscale, h2] with w hw_ac hw_scale hw2
    have hpt := orcDistortion_pointwise_bound hN P Q hW_eps hL_pos ht w hw_ac hw_scale hw2
    rwa [mul_assoc L, Real.sqrt_mul hL_pos.le, ← mul_assoc 8] at hpt
  have hmono := integral_mono_ae hlhs_int hrhs_int hae
  rw [integral_add ((hb_int.const_mul 2).fun_add (hprod_int.const_mul (8 * Real.sqrt L)))
      (hI_int.const_mul (4 * L)),
    integral_add (hb_int.const_mul 2) (hprod_int.const_mul (8 * Real.sqrt L)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hcs := orcDistortion_cauchy_schwarz_bound P Q ν_W hL_pos.le t hb_int hσ2
  linarith [hcs.1, hcs.2]

/-- **Connected Compressibility Distortion Chain** (`main.tex`, lines 146–148 and 305–326):
for every $\nu_W \in \mathcal{G}_\delta(P_W)$, the $(\nu_W \otimes Q^{\otimes N})$-averaged
squared generalization gap is bounded by the balanced threshold functional and hence by
`orcDistortionEnvelope P Q P_W L t δ + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W`. -/
theorem compressibility_distortion_chain (μ : Measure Z) [IsProbabilityMeasure μ] {n N : ℕ}
    (hN : 1 ≤ N) {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_pos : 0 < L)
    (hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ)
    (P : Kernel W W) [IsMarkovKernel P] (Q P_W ν_W : Measure W) [IsProbabilityMeasure Q]
    {t δ : ℝ} (ht : 0 ≤ t) (hν : ν_W ∈ klBall P_W δ)
    (hbdd : BddAbove (orcDistortionTerm P Q L t '' klBall P_W δ))
    {W_e : W → (Fin N → W) → Fin N → W} (hW_eps : IsValidPrecision W_e)
    (hac : ∀ᵐ w ∂ν_W, P w ≪ Q) (hscale : ∀ᵐ w ∂ν_W, orcCodebookScale P Q t w ≤ (N : ℝ))
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w)) (s : Fin n → Z)
    (hgap_int : ∀ w, Integrable (expectedGenSqGap μ ℓ P Q W_e s w) (codebookMeasure Q N))
    (hmeas : ∀ w, MeasurableSet {c : Fin N → W |
      orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q W_e w c})
    (hlhs_int : Integrable (fun w ↦ ∫ c, expectedGenSqGap μ ℓ P Q W_e s w c
      ∂codebookMeasure Q N) ν_W)
    (hmid_int : Integrable (fun w ↦ (codebookMeasure Q N).real
      {c : Fin N → W | orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q W_e w c} +
      4 * L * orcBalancingThreshold P Q L t w) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W) :
    ∫ w, (∫ c, expectedGenSqGap μ ℓ P Q W_e s w c ∂codebookMeasure Q N) ∂ν_W ≤
      orcDistortionEnvelope P Q P_W L t δ + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W := by
  have : IsProbabilityMeasure ν_W := hν.1
  have h1 := integral_integral_expectedGenSqGap_le μ hℓ hL hL_pos.le hℓ_int P Q ν_W W_e s
    (orcBalancingThreshold_nonneg P Q L t) hgap_int hmeas hlhs_int hmid_int
  have h2_bd := orcDistortion_integrated_bound hN P Q ν_W hW_eps hL_pos ht hac hscale h2 hmid_int
    hb_int hσ2 hI_int
  have h3 := orcDistortionTerm_le_orcDistortionEnvelope P Q P_W L t δ hν hbdd
  linarith

/-- **Variable-Size Second Compressibility Distortion Inequality** (`main.tex`, line 147 and
lines 315–326) for an arbitrary pointwise codebook size map `M : W → ℕ`. -/
theorem orcDistortion_variablePrefix_bound (M : W → ℕ) (P : Kernel W W) [IsMarkovKernel P]
    (Q ν_W : Measure W) [IsProbabilityMeasure Q] [IsProbabilityMeasure ν_W]
    {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W} (hW_eps : ∀ m, IsValidPrecision (W_e m))
    {L t : ℝ} (hL_pos : 0 < L) (ht : 0 ≤ t) (hac : ∀ᵐ w ∂ν_W, P w ≪ Q)
    (hM_ge : ∀ᵐ w ∂ν_W, 1 ≤ M w)
    (hM_scale : ∀ᵐ w ∂ν_W, orcCodebookScale P Q t w ≤ (M w : ℝ))
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w))
    (hlhs_int : Integrable (fun w ↦ (codebookMeasure Q (M w)).real
      {c' : Fin (M w) → W |
        orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q (W_e (M w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W) :
    ∫ w, ((codebookMeasure Q (M w)).real
      {c' : Fin (M w) → W |
        orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q (W_e (M w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ∂ν_W ≤
      orcDistortionTerm P Q L t ν_W + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W := by
  have hprod_int := (cs_sqrt_orc_rms P Q ν_W t hb_int hσ2).1
  have hrhs_int : Integrable (fun w ↦ 2 * orcErrorParam P Q t w +
      (8 * Real.sqrt L) * Real.sqrt (orcErrorParam P Q t w * quantizationRMS P w) +
      4 * L * quantizationMeanDist P w) ν_W :=
    ((hb_int.const_mul 2).fun_add (hprod_int.const_mul (8 * Real.sqrt L))).fun_add
      (hI_int.const_mul (4 * L))
  have hae : ∀ᵐ w ∂ν_W, (codebookMeasure Q (M w)).real
      {c' : Fin (M w) → W |
        orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q (W_e (M w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w ≤
      2 * orcErrorParam P Q t w +
        (8 * Real.sqrt L) * Real.sqrt (orcErrorParam P Q t w * quantizationRMS P w) +
        4 * L * quantizationMeanDist P w := by
    filter_upwards [hac, hM_ge, hM_scale, h2] with w hw_ac hw_ge hw_scale hw2
    have hpt := orcDistortion_pointwise_bound hw_ge P Q (hW_eps (M w)) hL_pos ht w hw_ac
      hw_scale hw2
    rwa [mul_assoc L, Real.sqrt_mul hL_pos.le, ← mul_assoc 8] at hpt
  have hmono := integral_mono_ae hlhs_int hrhs_int hae
  rw [integral_add ((hb_int.const_mul 2).fun_add (hprod_int.const_mul (8 * Real.sqrt L)))
      (hI_int.const_mul (4 * L)),
    integral_add (hb_int.const_mul 2) (hprod_int.const_mul (8 * Real.sqrt L)),
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono
  have hcs := orcDistortion_cauchy_schwarz_bound P Q ν_W hL_pos.le t hb_int hσ2
  linarith [hcs.1, hcs.2]

/-- **Variable-Size Connected Compressibility Distortion Chain** (`main.tex`, lines 146–148 and
305–326) for an arbitrary pointwise codebook size map `M : W → ℕ`. -/
theorem compressibility_variablePrefix_distortion_chain (μ : Measure Z) [IsProbabilityMeasure μ]
    {n : ℕ} (M : W → ℕ) {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_pos : 0 < L)
    (hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ)
    (P : Kernel W W) [IsMarkovKernel P] (Q P_W ν_W : Measure W) [IsProbabilityMeasure Q]
    {t δ : ℝ} (ht : 0 ≤ t) (hν : ν_W ∈ klBall P_W δ)
    (hbdd : BddAbove (orcDistortionTerm P Q L t '' klBall P_W δ))
    {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W} (hW_eps : ∀ m, IsValidPrecision (W_e m))
    (hac : ∀ᵐ w ∂ν_W, P w ≪ Q) (hM_ge : ∀ᵐ w ∂ν_W, 1 ≤ M w)
    (hM_scale : ∀ᵐ w ∂ν_W, orcCodebookScale P Q t w ≤ (M w : ℝ))
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w)) (s : Fin n → Z)
    (hgap_int : ∀ w, Integrable (expectedGenSqGap μ ℓ P Q (W_e (M w)) s w)
      (codebookMeasure Q (M w)))
    (hmeas : ∀ w, MeasurableSet {c' : Fin (M w) → W |
      orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q (W_e (M w)) w c'})
    (hlhs_int : Integrable (fun w ↦ ∫ c' : Fin (M w) → W,
      expectedGenSqGap μ ℓ P Q (W_e (M w)) s w c' ∂codebookMeasure Q (M w)) ν_W)
    (hmid_int : Integrable (fun w ↦ (codebookMeasure Q (M w)).real {c' : Fin (M w) → W |
        orcBalancingThreshold P Q L t w < mrcExpectedPrecisionNorm P Q (W_e (M w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W) :
    ∫ w, (∫ c' : Fin (M w) → W,
      expectedGenSqGap μ ℓ P Q (W_e (M w)) s w c' ∂codebookMeasure Q (M w)) ∂ν_W ≤
      orcDistortionEnvelope P Q P_W L t δ + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W := by
  have : IsProbabilityMeasure ν_W := hν.1
  have h1 := integral_mono hlhs_int hmid_int fun w ↦
    integral_expectedGenSqGap_codebookMeasure_le μ hℓ hL hL_pos.le hℓ_int P Q (W_e (M w)) s w
      (orcBalancingThreshold_nonneg P Q L t w) (hgap_int w) (hmeas w)
  have h2_bd := orcDistortion_variablePrefix_bound M P Q ν_W hW_eps hL_pos ht hac hM_ge
    hM_scale h2 hmid_int hb_int hσ2 hI_int
  have h3 := orcDistortionTerm_le_orcDistortionEnvelope P Q P_W L t δ hν hbdd
  linarith

/-- **Ceiling-Clipped Prefix Second Compressibility Distortion Inequality** for
`M = orcCeilPrefixSize P Q t N`. -/
theorem orcDistortion_ceilPrefix_bound {N : ℕ} (hN : 1 ≤ N) (P : Kernel W W) [IsMarkovKernel P]
    (Q ν_W : Measure W) [IsProbabilityMeasure Q] [IsProbabilityMeasure ν_W]
    {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W} (hW_eps : ∀ m, IsValidPrecision (W_e m))
    {L t : ℝ} (hL_pos : 0 < L) (ht : 0 ≤ t) (hac : ∀ᵐ w ∂ν_W, P w ≪ Q)
    (hscale : ∀ᵐ w ∂ν_W, orcCodebookScale P Q t w ≤ (N : ℝ))
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w))
    (hlhs_int : Integrable (fun w ↦ (codebookMeasure Q (orcCeilPrefixSize P Q t N w)).real
      {c' : Fin (orcCeilPrefixSize P Q t N w) → W |
        orcBalancingThreshold P Q L t w <
          mrcExpectedPrecisionNorm P Q (W_e (orcCeilPrefixSize P Q t N w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W) :
    ∫ w, ((codebookMeasure Q (orcCeilPrefixSize P Q t N w)).real
      {c' : Fin (orcCeilPrefixSize P Q t N w) → W |
        orcBalancingThreshold P Q L t w <
          mrcExpectedPrecisionNorm P Q (W_e (orcCeilPrefixSize P Q t N w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ∂ν_W ≤
      orcDistortionTerm P Q L t ν_W + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W :=
  orcDistortion_variablePrefix_bound (orcCeilPrefixSize P Q t N) P Q ν_W hW_eps hL_pos ht hac
    (ae_of_all _ fun w ↦ one_le_orcCeilPrefixSize P Q ht hN w)
    (hscale.mono fun w hw ↦ orcCodebookScale_le_orcCeilPrefixSize P Q t w hw)
    h2 hlhs_int hb_int hσ2 hI_int

/-- **Unclipped Stream-Prefix Second Compressibility Distortion Inequality** for
`M = orcStreamSize P Q t` (with no finite ceiling `N` hypothesis). -/
theorem orcDistortion_streamPrefix_bound (P : Kernel W W) [IsMarkovKernel P]
    (Q ν_W : Measure W) [IsProbabilityMeasure Q] [IsProbabilityMeasure ν_W]
    {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W} (hW_eps : ∀ m, IsValidPrecision (W_e m))
    {L t : ℝ} (hL_pos : 0 < L) (ht : 0 ≤ t) (hac : ∀ᵐ w ∂ν_W, P w ≪ Q)
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w))
    (hlhs_int : Integrable (fun w ↦ (codebookMeasure Q (orcStreamSize P Q t w)).real
      {c' : Fin (orcStreamSize P Q t w) → W |
        orcBalancingThreshold P Q L t w <
          mrcExpectedPrecisionNorm P Q (W_e (orcStreamSize P Q t w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W) :
    ∫ w, ((codebookMeasure Q (orcStreamSize P Q t w)).real
      {c' : Fin (orcStreamSize P Q t w) → W |
        orcBalancingThreshold P Q L t w <
          mrcExpectedPrecisionNorm P Q (W_e (orcStreamSize P Q t w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ∂ν_W ≤
      orcDistortionTerm P Q L t ν_W + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W :=
  orcDistortion_variablePrefix_bound (orcStreamSize P Q t) P Q ν_W hW_eps hL_pos ht hac
    (ae_of_all _ fun w ↦ one_le_orcStreamSize P Q t w)
    (ae_of_all _ fun w ↦ orcCodebookScale_le_orcStreamSize P Q t w)
    h2 hlhs_int hb_int hσ2 hI_int

/-- **Ceiling-Clipped Connected Compressibility Distortion Chain** for
`M = orcCeilPrefixSize P Q t N`. -/
theorem compressibility_ceilPrefix_distortion_chain (μ : Measure Z) [IsProbabilityMeasure μ]
    {n N : ℕ} (hN : 1 ≤ N) {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_pos : 0 < L)
    (hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ)
    (P : Kernel W W) [IsMarkovKernel P] (Q P_W ν_W : Measure W) [IsProbabilityMeasure Q]
    {t δ : ℝ} (ht : 0 ≤ t) (hν : ν_W ∈ klBall P_W δ)
    (hbdd : BddAbove (orcDistortionTerm P Q L t '' klBall P_W δ))
    {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W} (hW_eps : ∀ m, IsValidPrecision (W_e m))
    (hac : ∀ᵐ w ∂ν_W, P w ≪ Q) (hscale : ∀ᵐ w ∂ν_W, orcCodebookScale P Q t w ≤ (N : ℝ))
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w)) (s : Fin n → Z)
    (hgap_int : ∀ w, Integrable
      (expectedGenSqGap μ ℓ P Q (W_e (orcCeilPrefixSize P Q t N w)) s w)
      (codebookMeasure Q (orcCeilPrefixSize P Q t N w)))
    (hmeas : ∀ w, MeasurableSet {c' : Fin (orcCeilPrefixSize P Q t N w) → W |
      orcBalancingThreshold P Q L t w <
        mrcExpectedPrecisionNorm P Q (W_e (orcCeilPrefixSize P Q t N w)) w c'})
    (hlhs_int : Integrable (fun w ↦ ∫ c' : Fin (orcCeilPrefixSize P Q t N w) → W,
      expectedGenSqGap μ ℓ P Q (W_e (orcCeilPrefixSize P Q t N w)) s w c'
        ∂codebookMeasure Q (orcCeilPrefixSize P Q t N w)) ν_W)
    (hmid_int : Integrable (fun w ↦ (codebookMeasure Q (orcCeilPrefixSize P Q t N w)).real
      {c' : Fin (orcCeilPrefixSize P Q t N w) → W |
        orcBalancingThreshold P Q L t w <
          mrcExpectedPrecisionNorm P Q (W_e (orcCeilPrefixSize P Q t N w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W) :
    ∫ w, (∫ c' : Fin (orcCeilPrefixSize P Q t N w) → W,
      expectedGenSqGap μ ℓ P Q (W_e (orcCeilPrefixSize P Q t N w)) s w c'
        ∂codebookMeasure Q (orcCeilPrefixSize P Q t N w)) ∂ν_W ≤
      orcDistortionEnvelope P Q P_W L t δ + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W :=
  compressibility_variablePrefix_distortion_chain μ (orcCeilPrefixSize P Q t N) hℓ hL hL_pos
    hℓ_int P Q P_W ν_W ht hν hbdd hW_eps hac
    (ae_of_all _ fun w ↦ one_le_orcCeilPrefixSize P Q ht hN w)
    (hscale.mono fun w hw ↦ orcCodebookScale_le_orcCeilPrefixSize P Q t w hw)
    h2 s hgap_int hmeas hlhs_int hmid_int hb_int hσ2 hI_int

/-- **Unclipped Stream-Prefix Connected Compressibility Distortion Chain** for
`M = orcStreamSize P Q t` (with no finite ceiling `N` hypothesis). -/
theorem compressibility_streamPrefix_distortion_chain (μ : Measure Z) [IsProbabilityMeasure μ]
    {n : ℕ} {ℓ : Z → W → ℝ} {L : ℝ} (hℓ : IsUnitBoundedLoss ℓ)
    (hL : IsHypothesisLipschitzLoss ℓ L) (hL_pos : 0 < L)
    (hℓ_int : ∀ w' : W, Integrable (fun z ↦ ℓ z w') μ)
    (P : Kernel W W) [IsMarkovKernel P] (Q P_W ν_W : Measure W) [IsProbabilityMeasure Q]
    {t δ : ℝ} (ht : 0 ≤ t) (hν : ν_W ∈ klBall P_W δ)
    (hbdd : BddAbove (orcDistortionTerm P Q L t '' klBall P_W δ))
    {W_e : ∀ m : ℕ, W → (Fin m → W) → Fin m → W} (hW_eps : ∀ m, IsValidPrecision (W_e m))
    (hac : ∀ᵐ w ∂ν_W, P w ≪ Q)
    (h2 : ∀ᵐ w ∂ν_W, MemLp (fun x ↦ ‖w - x‖) 2 (P w)) (s : Fin n → Z)
    (hgap_int : ∀ w, Integrable
      (expectedGenSqGap μ ℓ P Q (W_e (orcStreamSize P Q t w)) s w)
      (codebookMeasure Q (orcStreamSize P Q t w)))
    (hmeas : ∀ w, MeasurableSet {c' : Fin (orcStreamSize P Q t w) → W |
      orcBalancingThreshold P Q L t w <
        mrcExpectedPrecisionNorm P Q (W_e (orcStreamSize P Q t w)) w c'})
    (hlhs_int : Integrable (fun w ↦ ∫ c' : Fin (orcStreamSize P Q t w) → W,
      expectedGenSqGap μ ℓ P Q (W_e (orcStreamSize P Q t w)) s w c'
        ∂codebookMeasure Q (orcStreamSize P Q t w)) ν_W)
    (hmid_int : Integrable (fun w ↦ (codebookMeasure Q (orcStreamSize P Q t w)).real
      {c' : Fin (orcStreamSize P Q t w) → W |
        orcBalancingThreshold P Q L t w <
          mrcExpectedPrecisionNorm P Q (W_e (orcStreamSize P Q t w)) w c'} +
      4 * L * orcBalancingThreshold P Q L t w) ν_W)
    (hb_int : Integrable (orcErrorParam P Q t) ν_W) (hσ2 : MemLp (quantizationRMS P) 2 ν_W)
    (hI_int : Integrable (quantizationMeanDist P) ν_W) :
    ∫ w, (∫ c' : Fin (orcStreamSize P Q t w) → W,
      expectedGenSqGap μ ℓ P Q (W_e (orcStreamSize P Q t w)) s w c'
        ∂codebookMeasure Q (orcStreamSize P Q t w)) ∂ν_W ≤
      orcDistortionEnvelope P Q P_W L t δ + 4 * L * ∫ w, quantizationMeanDist P w ∂ν_W :=
  compressibility_variablePrefix_distortion_chain μ (orcStreamSize P Q t) hℓ hL hL_pos
    hℓ_int P Q P_W ν_W ht hν hbdd hW_eps hac
    (ae_of_all _ fun w ↦ one_le_orcStreamSize P Q t w)
    (ae_of_all _ fun w ↦ orcCodebookScale_le_orcStreamSize P Q t w)
    h2 s hgap_int hmeas hlhs_int hmid_int hb_int hσ2 hI_int

end CompressibilityDistortion

end Papers.arxiv_2406_08193
