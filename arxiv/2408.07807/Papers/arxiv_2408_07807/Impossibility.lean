module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadaf ul Zuhra, Samir M. Perlaza, H.
   Vincent Poor, Mikael Skoglund, "Simultaneous Information and Energy Transmission with Short
   Packets and Finite Constellations", arXiv:2408.07807 (v1), https://arxiv.org/abs/2408.07807.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2408_07807.Defs
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Necessary Conditions and Converse Bounds for Short-Packet SIET

Converse bounds on decoding error probability (DEP), information rate, energy outage probability
(EOP), and harvested energy requirement for `arXiv:2408.07807v1` (Section 3, Appendices A, C, E).
Source labels: `impossibility.tex` (`TheoremImpossibility`, `EqImpossibility`, `EqeImp`, `EqRbound`,
`EqdImp`, `EqBImp`, `EqNeighbor`, `EqMAPregion`, `LemmaB`, `EqUniqueLevels`, `LemmaBnew`,
`EqConverseB`, `CorRUpperBoundRelax`, `EqCorRUpperBoundRelax`) and `impossibility_proofs.tex`
(`LemmaImpossibleDEP`–`Eqjplus`). Errata repairs: `impossibility_dep_lower` ($M \ge 2$) vs.
`impossibility_dep_two` ($M = 2$); $\delta < 1$ in `impossibility_energy_upper` and
`strictEnergyQuantileIdx`; $P_{\mathscr{C}}(x) > 0$ on $\mathcal{X}$ in
`infoRate_le_entropy_relaxation`.
-/

public section
noncomputable section
namespace Papers.arxiv_2408_07807

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal

/-! ### MAP Decoding, Pairwise AWGN Tail Probabilities, and DEP Converse -/

/-- Maximum a posteriori (MAP) decoding region under a uniform message prior. -/
def mapDecodingRegion {n M : ℕ} (σ : ℝ) (u : Fin M → Fin n → ℂ) (i : Fin M) : Set (Fin n → ℂ) :=
  {y | ∀ j : Fin M, awgnBlockPDF σ (u j) y ≤ awgnBlockPDF σ (u i) y}
@[simp] theorem mem_mapDecodingRegion {n M : ℕ} (σ : ℝ) (u : Fin M → Fin n → ℂ) (i : Fin M)
    (y : Fin n → ℂ) :
    y ∈ mapDecodingRegion σ u i ↔ ∀ j, awgnBlockPDF σ (u j) y ≤ awgnBlockPDF σ (u i) y := by
  rfl
private lemma awgnBlockPDF_eq_pow_mul_exp {n : ℕ} (σ : ℝ) (ν y : Fin n → ℂ) :
    awgnBlockPDF σ ν y = ((Real.pi * σ ^ 2)⁻¹) ^ n * exp (-(∑ m, ‖y m - ν m‖ ^ 2) / σ ^ 2) := by
  rw [awgnBlockPDF_def]; simp_rw [awgnSymbolPDF_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← exp_sum]
  congr 2; simp [neg_div, Finset.sum_div, Finset.sum_neg_distrib]

/-- For $\sigma > 0$, comparing `awgnBlockPDF` values reverses squared Euclidean distances. -/
theorem awgnBlockPDF_le_awgnBlockPDF_iff {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (u v y : Fin n → ℂ) :
    awgnBlockPDF σ v y ≤ awgnBlockPDF σ u y ↔ ∑ m, ‖y m - u m‖ ^ 2 ≤ ∑ m, ‖y m - v m‖ ^ 2 := by
  have hc : 0 < ((Real.pi * σ ^ 2)⁻¹) ^ n := by positivity
  rw [awgnBlockPDF_eq_pow_mul_exp, awgnBlockPDF_eq_pow_mul_exp, mul_le_mul_iff_right₀ hc,
    Real.exp_le_exp, div_le_div_iff_of_pos_right (sq_pos_of_pos hσ), neg_le_neg_iff]
private lemma awgnBlockPDF_lt_awgnBlockPDF_iff {n : ℕ} {σ : ℝ} (hσ : 0 < σ) (u v y : Fin n → ℂ) :
    awgnBlockPDF σ u y < awgnBlockPDF σ v y ↔ ∑ m, ‖y m - v m‖ ^ 2 < ∑ m, ‖y m - u m‖ ^ 2 := by
  rw [← not_le, awgnBlockPDF_le_awgnBlockPDF_iff hσ, not_le]

/-- Likelihood-ratio characterization of `mapDecodingRegion` for $\sigma > 0$. -/
theorem mem_mapDecodingRegion_iff_div_ge_one {n M : ℕ} {σ : ℝ} (hσ : 0 < σ) (u : Fin M → Fin n → ℂ)
    (i : Fin M) (y : Fin n → ℂ) :
    y ∈ mapDecodingRegion σ u i ↔ ∀ j, 1 ≤ awgnBlockPDF σ (u i) y / awgnBlockPDF σ (u j) y := by
  simp_rw [mem_mapDecodingRegion, one_le_div (awgnBlockPDF_pos hσ _ y)]

/-- Minimum-Euclidean-distance characterization of `mapDecodingRegion` for $\sigma > 0$. -/
theorem mem_mapDecodingRegion_iff_dist_sq_le {n M : ℕ} {σ : ℝ} (hσ : 0 < σ) (u : Fin M → Fin n → ℂ)
    (i : Fin M) (y : Fin n → ℂ) :
    y ∈ mapDecodingRegion σ u i ↔ ∀ j, ∑ m, ‖y m - u i m‖ ^ 2 ≤ ∑ m, ‖y m - u j m‖ ^ 2 := by
  simp_rw [mem_mapDecodingRegion, awgnBlockPDF_le_awgnBlockPDF_iff hσ]

private def awgnLinearProj {n : ℕ} (u v y : Fin n → ℂ) : ℝ :=
  (((Matrix.of fun _ : Unit ↦ fun m : Fin n ↦ star (v m - u m)) *ᵥ y) ()).re -
    (((Matrix.of fun _ : Unit ↦ fun m : Fin n ↦ star (v m - u m)) *ᵥ u) ()).re
private lemma measurable_awgnLinearProj {n : ℕ} (u v : Fin n → ℂ) :
    Measurable (awgnLinearProj u v) := by unfold awgnLinearProj; fun_prop
private lemma dist_sq_sub_eq_two_mul_proj {n : ℕ} (u v y : Fin n → ℂ) :
    (∑ m, ‖y m - v m‖ ^ 2) - (∑ m, ‖y m - u m‖ ^ 2) =
      (∑ m, ‖u m - v m‖ ^ 2) - 2 * awgnLinearProj u v y := by
  rw [awgnLinearProj, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simp only [Matrix.of_apply, Complex.re_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, RCLike.star_def, Complex.conj_re,
    Complex.conj_im, Complex.mul_re, Complex.sub_re, Complex.sub_im]; ring
private lemma map_awgnLinearProj_eq_gaussianReal {n : ℕ} (σ : ℝ) (u v : Fin n → ℂ) :
    (awgnChannelMeasure σ u).map (awgnLinearProj u v) =
      gaussianReal 0 ((σ ^ 2 * ∑ m, ‖u m - v m‖ ^ 2) / 2).toNNReal := by
  let L : Matrix Unit (Fin n) ℂ := Matrix.of fun _ m ↦ star (v m - u m)
  let D : ℝ := ∑ m, ‖u m - v m‖ ^ 2
  have hcov : L * awgnCovMatrix n σ * Lᴴ = (σ ^ 2 * D : ℝ) • (1 : Matrix Unit Unit ℂ) := by
    rw [awgnCovMatrix_def, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]; ext ⟨⟩ ⟨⟩
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply_eq, Matrix.conjTranspose_apply,
      Matrix.of_apply, L]
    have hterm : ∀ m, star (v m - u m) * star (star (v m - u m)) = ((‖u m - v m‖ ^ 2 : ℝ) : ℂ) :=
      fun m ↦ by rw [star_star, RCLike.star_def, Complex.conj_mul', norm_sub_rev]; norm_cast
    simp_rw [hterm, ← Complex.ofReal_sum]
    rw [Complex.real_smul, smul_eq_mul, mul_one, ← Complex.ofReal_mul]
  have hPSD : (L * awgnCovMatrix n σ * Lᴴ).PosSemidef := hcov ▸ Matrix.PosDef.one.posSemidef.smul
    (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  let f₁ : (Fin n → ℂ) → (Unit → ℂ) := fun z ↦ L *ᵥ z + 0
  let f₂ : (Unit → ℂ) → ℝ × ℝ :=
    fun w ↦ ((w ()).re - ((L *ᵥ u + 0) ()).re, (w ()).im - ((L *ᵥ u + 0) ()).im)
  have hmap1 := TauCeti.Probability.map_affine_properComplexGaussianMeasure u
    (posSemidef_awgnCovMatrix n σ) L 0
  have hmap2 :=
    TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure (L *ᵥ u + 0) hPSD ()
  have hentry : ((L * awgnCovMatrix n σ * Lᴴ) () ()).re = σ ^ 2 * D := by
    rw [hcov, Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one, Complex.ofReal_re]
  rw [hentry] at hmap2
  have hcomp : Prod.fst ∘ f₂ ∘ f₁ = awgnLinearProj u v := by ext y; simp [f₁, f₂, awgnLinearProj, L]
  have hf1 : Measurable f₁ := by fun_prop
  have hf2 : Measurable f₂ := by fun_prop
  rw [awgnChannelMeasure_def, ← hcomp, ← Measure.map_map measurable_fst (hf2.comp hf1),
    ← Measure.map_map hf2 hf1, hmap1, hmap2, Measure.map_fst_prod]; simp [D]
private lemma dist_sq_lt_preimage {n : ℕ} (u v : Fin n → ℂ) :
    {y : Fin n → ℂ | ∑ m, ‖y m - v m‖ ^ 2 < ∑ m, ‖y m - u m‖ ^ 2} =
      awgnLinearProj u v ⁻¹' Set.Ioi ((∑ m, ‖u m - v m‖ ^ 2) / 2) := by
  ext y; have hid := dist_sq_sub_eq_two_mul_proj u v y
  change (∑ m, ‖y m - v m‖ ^ 2 < ∑ m, ‖y m - u m‖ ^ 2) ↔ (∑ m, ‖u m - v m‖ ^ 2) / 2 < _
  constructor <;> intro h <;> linarith
private lemma sum_norm_sub_sq_pos {n : ℕ} {u v : Fin n → ℂ} (huv : u ≠ v) :
    0 < ∑ m, ‖u m - v m‖ ^ 2 := by
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp huv
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_sub_pos_iff.mpr hm₀)) (Finset.single_le_sum
    (f := fun m ↦ ‖u m - v m‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m₀))

/-- Exact AWGN probability of strict Euclidean proximity to $\boldsymbol{v} \ne \boldsymbol{u}$. -/
theorem awgnChannelMeasure_real_dist_sq_lt {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {u v : Fin n → ℂ}
    (huv : u ≠ v) :
    (awgnChannelMeasure σ u).real {y | ∑ m, ‖y m - v m‖ ^ 2 < ∑ m, ‖y m - u m‖ ^ 2} =
      gaussianQ (Real.sqrt ((∑ m, ‖u m - v m‖ ^ 2) / (2 * σ ^ 2))) := by
  let D : ℝ := ∑ m, ‖u m - v m‖ ^ 2; have hD : 0 < D := sum_norm_sub_sq_pos huv
  have hnn : 0 ≤ (σ ^ 2 * D) / 2 := by positivity
  have hv₀ : ((σ ^ 2 * D) / 2).toNNReal ≠ 0 := by
    simp only [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have hdiv : (0 - D / 2) / Real.sqrt ((((σ ^ 2 * D) / 2).toNNReal : ℝ)) =
      -Real.sqrt (D / (2 * σ ^ 2)) := by
    have hlhs : 0 ≤ (D / 2) / Real.sqrt ((σ ^ 2 * D) / 2) := by positivity
    rw [Real.coe_toNNReal _ hnn, zero_sub, neg_div, ← Real.sqrt_sq hlhs, div_pow, Real.sq_sqrt hnn]
    congr 2; field_simp [hσ.ne', hD.ne']
  rw [dist_sq_lt_preimage, ← map_measureReal_apply (measurable_awgnLinearProj u v)
    measurableSet_Ioi, map_awgnLinearProj_eq_gaussianReal σ u v,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf 0 hv₀ _, hdiv, gaussianQ_eq_cdf_neg]

/-- Exact AWGN probability of Euclidean proximity to $\boldsymbol{v} \ne \boldsymbol{u}$ ($\le$). -/
theorem awgnChannelMeasure_real_dist_sq_le {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {u v : Fin n → ℂ}
    (huv : u ≠ v) :
    (awgnChannelMeasure σ u).real {y | ∑ m, ‖y m - v m‖ ^ 2 ≤ ∑ m, ‖y m - u m‖ ^ 2} =
      gaussianQ (Real.sqrt ((∑ m, ‖u m - v m‖ ^ 2) / (2 * σ ^ 2))) := by
  let D : ℝ := ∑ m, ‖u m - v m‖ ^ 2; have hD : 0 < D := sum_norm_sub_sq_pos huv
  have hset : {y : Fin n → ℂ | ∑ m, ‖y m - v m‖ ^ 2 ≤ ∑ m, ‖y m - u m‖ ^ 2} =
      awgnLinearProj u v ⁻¹' Set.Ici (D / 2) := by
    ext y; have hid := dist_sq_sub_eq_two_mul_proj u v y
    change (∑ m, ‖y m - v m‖ ^ 2 ≤ ∑ m, ‖y m - u m‖ ^ 2) ↔ D / 2 ≤ awgnLinearProj u v y
    dsimp only [D] at *; constructor <;> intro h <;> linarith
  let v₀ : ℝ≥0 := ((σ ^ 2 * D) / 2).toNNReal
  have hv₀ : v₀ ≠ 0 := by simp only [v₀, ne_eq, Real.toNNReal_eq_zero, not_le]; positivity
  have _ := nullSingletonClass_gaussianReal (μ := 0) hv₀
  rw [← awgnChannelMeasure_real_dist_sq_lt hσ huv, hset, dist_sq_lt_preimage,
    ← map_measureReal_apply (measurable_awgnLinearProj u v) measurableSet_Ici,
    ← map_measureReal_apply (measurable_awgnLinearProj u v) measurableSet_Ioi,
    map_awgnLinearProj_eq_gaussianReal σ u v, ← Set.Ioi_union_left,
    measureReal_union (Set.disjoint_singleton_right.mpr (lt_irrefl _)) (measurableSet_singleton _)]
  simp [Measure.real, measure_singleton, D]

private lemma setIntegral_inter_add_le {n : ℕ} {D₁ D₂ S : Set (Fin n → ℂ)} {f₁ f₂ : (Fin n → ℂ) → ℝ}
    (hD₁ : MeasurableSet D₁) (hD₂ : MeasurableSet D₂) (hS : MeasurableSet S)
    (hDisj : Disjoint D₁ D₂) (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (hnn₂ : ∀ y, 0 ≤ f₂ y)
    (hle : ∀ y ∈ D₁ ∩ S, f₁ y ≤ f₂ y) :
    (∫ y in D₁ ∩ S, f₁ y) + (∫ y in D₂ ∩ S, f₂ y) ≤ ∫ y in S, f₂ y := by
  have h1 := setIntegral_mono_on hf₁.integrableOn hf₂.integrableOn (hD₁.inter hS) hle
  have h2 := (setIntegral_union (hDisj.inter_left S |>.inter_right S) (hD₂.inter hS)
    hf₂.integrableOn hf₂.integrableOn).symm
  have h3 := setIntegral_mono_set hf₂.integrableOn (Filter.Eventually.of_forall hnn₂)
    (Filter.Eventually.of_forall fun _ (hy : _ ∈ (D₁ ∩ S) ∪ (D₂ ∩ S)) ↦ hy.elim And.right And.right)
  linarith

/-- Pairwise Neyman–Pearson lower bound on `messageDEP σ C i + messageDEP σ C j` for $i \ne j$. -/
theorem two_mul_gaussianQ_le_messageDEP_add {n M : ℕ} {X : Finset ℂ} {σ : ℝ} (hσ : 0 < σ)
    (C : NMXCode n M X) {i j : Fin M} (hij : i ≠ j) :
    2 * gaussianQ (Real.sqrt ((∑ m, ‖C.codeword i m - C.codeword j m‖ ^ 2) / (2 * σ ^ 2))) ≤
      messageDEP σ C i + messageDEP σ C j := by
  let H : Set (Fin n → ℂ) := {y | ∑ m, ‖y m - C.codeword j m‖ ^ 2 < ∑ m, ‖y m - C.codeword i m‖ ^ 2}
  have hH : MeasurableSet H := measurableSet_lt (by fun_prop) (by fun_prop)
  have hDi := C.measurableSet_decodingRegion i; have hDj := C.measurableSet_decodingRegion j
  have hDisj := C.disjoint_decodingRegion hij
  have hfi := integrable_awgnBlockPDF hσ (C.codeword i)
  have hfj := integrable_awgnBlockPDF hσ (C.codeword j)
  have hsplit : ∀ (D : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℝ), MeasurableSet D → Integrable f →
      ∫ y in D, f y = (∫ y in D ∩ H, f y) + ∫ y in D ∩ Hᶜ, f y := fun D f hD hf ↦ by
    rw [← setIntegral_union (disjoint_compl_right.inter_left' _ |>.inter_right' _)
      (hD.inter hH.compl) hf.integrableOn hf.integrableOn, Set.inter_union_compl]
  have hle_H := setIntegral_inter_add_le hDi hDj hH hDisj hfi hfj (awgnBlockPDF_nonneg σ _)
    fun y hy ↦ ((awgnBlockPDF_lt_awgnBlockPDF_iff hσ _ _ y).mpr hy.2).le
  have hle_Hc := setIntegral_inter_add_le hDj hDi hH.compl hDisj.symm hfj hfi
    (awgnBlockPDF_nonneg σ _) fun y hy ↦
      (awgnBlockPDF_le_awgnBlockPDF_iff hσ _ _ y).mpr (not_lt.mp hy.2)
  have htot_i := (integral_add_compl hH hfi).trans (integral_awgnBlockPDF_eq_one hσ (C.codeword i))
  have htot_j := (integral_add_compl hH hfj).trans (integral_awgnBlockPDF_eq_one hσ (C.codeword j))
  have hp_i : ∫ y in H, awgnBlockPDF σ (C.codeword i) y =
      gaussianQ (Real.sqrt ((∑ m, ‖C.codeword i m - C.codeword j m‖ ^ 2) / (2 * σ ^ 2))) := by
    rw [← awgnChannelMeasure_real_apply hσ,
      awgnChannelMeasure_real_dist_sq_lt hσ (C.codeword_injective.ne hij)]
  have hp_j : ∫ y in Hᶜ, awgnBlockPDF σ (C.codeword j) y =
      gaussianQ (Real.sqrt ((∑ m, ‖C.codeword i m - C.codeword j m‖ ^ 2) / (2 * σ ^ 2))) := by
    have hHc : Hᶜ = {y | ∑ m, ‖y m - C.codeword i m‖ ^ 2 ≤ ∑ m, ‖y m - C.codeword j m‖ ^ 2} := by
      ext y; simp [H, not_lt]
    rw [← awgnChannelMeasure_real_apply hσ, hHc,
      awgnChannelMeasure_real_dist_sq_le hσ (C.codeword_injective.ne hij.symm)]
    simp_rw [norm_sub_rev (C.codeword j _) (C.codeword i _)]
  rw [messageDEP_def, messageDEP_def, hsplit _ _ hDi hfi, hsplit _ _ hDj hfj]; linarith

/-- Selector assigning to each $x \in \mathcal{X}$ a farthest distinct symbol in $\mathcal{X}$. -/
def IsFarthestNeighbor (X : Finset ℂ) (xBar : ℂ → ℂ) : Prop :=
  ∀ x ∈ X, xBar x ∈ X.erase x ∧ ∀ x' ∈ X.erase x, ‖x - x'‖ ≤ ‖x - xBar x‖
lemma isFarthestNeighbor_def (X : Finset ℂ) (xBar : ℂ → ℂ) : IsFarthestNeighbor X xBar =
    (∀ x ∈ X, xBar x ∈ X.erase x ∧ ∀ x' ∈ X.erase x, ‖x - x'‖ ≤ ‖x - xBar x‖) := by rfl
@[simp] theorem isFarthestNeighbor_iff (X : Finset ℂ) (xBar : ℂ → ℂ) : IsFarthestNeighbor X xBar ↔
    ∀ x ∈ X, xBar x ∈ X.erase x ∧ ∀ x' ∈ X.erase x, ‖x - x'‖ ≤ ‖x - xBar x‖ := by rfl

/-- Existence of a farthest-neighbor selector when $|\mathcal{X}| \ge 2$. -/
theorem exists_isFarthestNeighbor {X : Finset ℂ} (hX : 2 ≤ X.card) :
    ∃ xBar : ℂ → ℂ, IsFarthestNeighbor X xBar := by
  classical
  have hne : ∀ {x : ℂ}, x ∈ X → (X.erase x).Nonempty := fun hx ↦ by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hx]; omega
  refine ⟨fun x ↦ if hx : x ∈ X then
    ((X.erase x).exists_max_image (fun x' ↦ ‖x - x'‖) (hne hx)).choose else 0, fun x hx ↦ ?_⟩
  simp only [hx, ↓reduceDIte]
  exact ((X.erase x).exists_max_image (fun x' ↦ ‖x - x'‖) (hne hx)).choose_spec

/-- Lower bound on `avgDEP` of any constant-composition code with $M \ge 2$. -/
theorem gaussianQ_le_avgDEP {n M : ℕ} {X : Finset ℂ} {σ : ℝ} {C : NMXCode n M X} {xBar : ℂ → ℂ}
    (hn : 0 < n) (hM : 2 ≤ M) (hσ : 0 < σ) (hcc : IsConstantComposition C)
    (hxBar : IsFarthestNeighbor X xBar) :
    gaussianQ (Real.sqrt ((∑ x ∈ X, (n : ℝ) * codeType C x * ‖x - xBar x‖ ^ 2) / (2 * σ ^ 2))) ≤
      avgDEP σ C := by
  let q := gaussianQ
    (Real.sqrt ((∑ x ∈ X, (n : ℝ) * codeType C x * ‖x - xBar x‖ ^ 2) / (2 * σ ^ 2)))
  have hcc' := (isConstantComposition_iff C).mp hcc
  have hpair : ∀ i : Fin M, ∀ j ∈ Finset.univ.erase i,
      2 * q ≤ messageDEP σ C i + messageDEP σ C j := fun i j hj ↦ by
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hdist : ∑ m, ‖C.codeword i m - C.codeword j m‖ ^ 2 ≤
        ∑ x ∈ X, (n : ℝ) * codeType C x * ‖x - xBar x‖ ^ 2 := by
      calc ∑ m, ‖C.codeword i m - C.codeword j m‖ ^ 2
        _ ≤ ∑ m, ‖C.codeword i m - xBar (C.codeword i m)‖ ^ 2 := Finset.sum_le_sum fun m _ ↦ by
            have hle : ‖C.codeword i m - C.codeword j m‖ ≤
                ‖C.codeword i m - xBar (C.codeword i m)‖ := by
              by_cases heq : C.codeword j m = C.codeword i m
              · rw [heq, sub_self, norm_zero]; exact norm_nonneg _
              · exact (hxBar _ (C.codeword_mem i m)).2 _
                  (Finset.mem_erase.mpr ⟨heq, C.codeword_mem j m⟩)
            exact sq_le_sq' (by linarith [norm_nonneg (C.codeword i m - C.codeword j m)]) hle
        _ = ∑ x ∈ X, (n : ℝ) * codewordType C i x * ‖x - xBar x‖ ^ 2 :=
            sum_codeword_eq_sum_type hn C i (fun x ↦ ‖x - xBar x‖ ^ 2)
        _ = ∑ x ∈ X, (n : ℝ) * codeType C x * ‖x - xBar x‖ ^ 2 :=
            Finset.sum_congr rfl fun x hx ↦ by rw [hcc' i x hx]
    have hq_le := antitone_gaussianQ
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hdist (by positivity : 0 ≤ 2 * σ ^ 2)))
    linarith [two_mul_gaussianQ_le_messageDEP_add hσ C hij]
  have hsum_pair := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Finset.sum_le_sum (hpair i)
  have hcard : ∀ k : Fin M, ((Finset.univ.erase k).card : ℝ) = (M : ℝ) - 1 := fun k ↦ by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hlhs : ∑ i : Fin M, ∑ _j ∈ Finset.univ.erase i, (2 * q) =
      (M : ℝ) * ((M : ℝ) - 1) * (2 * q) := by
    simp only [Finset.sum_const, nsmul_eq_mul, hcard, Finset.card_univ, Fintype.card_fin]; ring
  have herase : ∀ i : Fin M, ∑ j ∈ Finset.univ.erase i, messageDEP σ C j =
      (∑ j, messageDEP σ C j) - messageDEP σ C i := fun i ↦
    eq_sub_of_add_eq (Finset.sum_erase_add Finset.univ _ (Finset.mem_univ i))
  have hrhs : ∑ i : Fin M, ∑ j ∈ Finset.univ.erase i, (messageDEP σ C i + messageDEP σ C j) =
      2 * ((M : ℝ) - 1) * (M : ℝ) * avgDEP σ C := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, herase]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, avgDEP_def]
    field_simp [Nat.cast_ne_zero.mpr (by omega : M ≠ 0)]; ring
  rw [hlhs, hrhs] at hsum_pair
  have hM_gt1 : (0 : ℝ) < (M : ℝ) - 1 := by
    linarith [show (1 : ℝ) < M by exact_mod_cast (by omega : 1 < M)]
  exact le_of_mul_le_mul_left (by linarith :
    2 * ((M : ℝ) - 1) * (M : ℝ) * q ≤ 2 * ((M : ℝ) - 1) * (M : ℝ) * avgDEP σ C) (by positivity)

/-- Necessary condition on $\epsilon$ for any constant-composition code with $M \ge 2$. -/
theorem impossibility_dep_lower {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ} {C : NMXCode n M X}
    {xBar : ℂ → ℂ} (hn : 0 < n) (hM : 2 ≤ M) (hσ : 0 < σ) (hcc : IsConstantComposition C)
    (hxBar : IsFarthestNeighbor X xBar) (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) :
    gaussianQ (Real.sqrt ((∑ x ∈ X, (n : ℝ) * codeType C x * ‖x - xBar x‖ ^ 2) / (2 * σ ^ 2))) ≤
      ε :=
  (gaussianQ_le_avgDEP hn hM hσ hcc hxBar).trans ((isNMEDCode_iff σ k₁ k₂ C ε B δ).mp hNMED).1

/-- Literal $(M - 1) Q(\cdots) \le \epsilon$ lower bound when $M = 2$. -/
theorem impossibility_dep_two {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ} {C : NMXCode n M X}
    {xBar : ℂ → ℂ} (hn : 0 < n) (hM : M = 2) (hσ : 0 < σ) (hcc : IsConstantComposition C)
    (hxBar : IsFarthestNeighbor X xBar) (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) :
    ((M : ℝ) - 1) * gaussianQ
      (Real.sqrt ((∑ x ∈ X, (n : ℝ) * codeType C x * ‖x - xBar x‖ ^ 2) / (2 * σ ^ 2))) ≤ ε := by
  have hle := impossibility_dep_lower hn (by omega) hσ hcc hxBar hNMED
  subst hM; norm_num; exact hle

/-! ### Multinomial Codeword Counting and Information Rate Upper Bound -/

private def typedWordsAux {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Finset ℂ) (c : ℂ → ℕ) :
    Finset (ι → ℂ) :=
  (Fintype.piFinset fun _ : ι ↦ X).filter fun w ↦
    ∀ x ∈ X, (Finset.univ.filter fun m : ι ↦ w m = x).card = c x
private lemma card_filter_compl_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Finset ι} {a x : ℂ}
    {w : ι → ℂ} (hwA : (Finset.univ.filter fun m : ι ↦ w m = a) = A) (hxa : x ≠ a) :
    (Finset.univ.filter fun m : ↥(Aᶜ : Finset ι) ↦ w m.1 = x).card =
      (Finset.univ.filter fun m : ι ↦ w m = x).card :=
  Finset.card_bij (fun m _ ↦ m.1)
    (fun _ hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun m hm ↦ by
      have hwx : w m = x := (Finset.mem_filter.mp hm).2
      have hmA : m ∉ A := fun h ↦ by
        rw [← hwA, Finset.mem_filter] at h; exact hxa (hwx.symm.trans h.2)
      exact ⟨⟨m, Finset.mem_compl.mpr hmA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwx⟩, rfl⟩
private lemma card_typedWordsAux {ι : Type*} [Fintype ι] [DecidableEq ι] (X : Finset ℂ) (c : ℂ → ℕ)
    (hc : ∑ x ∈ X, c x = Fintype.card ι) :
    (typedWordsAux (ι := ι) X c).card = Nat.multinomial X c := by
  induction X using Finset.cons_induction generalizing ι with
  | empty =>
    simp only [Finset.sum_empty, eq_comm, Fintype.card_eq_zero_iff] at hc
    rw [Nat.multinomial_empty]; refine Finset.card_eq_one.mpr ⟨isEmptyElim, ?_⟩
    ext w; have hw : w = isEmptyElim := funext fun m ↦ hc.elim m; subst hw
    simp only [typedWordsAux, Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty,
      Finset.mem_singleton]
    exact iff_of_true ⟨fun m ↦ hc.elim m, fun _ h ↦ h.elim⟩ trivial
  | cons a s ha ih =>
    rw [Finset.cons_eq_insert] at hc ⊢; rw [Finset.sum_insert ha] at hc
    rw [Nat.multinomial_insert ha]
    let P : Finset (Finset ι) := Finset.powersetCard (c a) Finset.univ
    have hmaps : ∀ w ∈ typedWordsAux (ι := ι) (insert a s) c,
        (Finset.univ.filter fun m : ι ↦ w m = a) ∈ P := fun w hw ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_filter.mp hw).2 a (Finset.mem_insert_self a s)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfib : ∀ A ∈ P, ((typedWordsAux (ι := ι) (insert a s) c).filter
        (fun w ↦ (Finset.univ.filter fun m : ι ↦ w m = a) = A)).card = Nat.multinomial s c :=
      fun A hA ↦ by
        have hA_card : A.card = c a := (Finset.mem_powersetCard.mp hA).2
        rw [← ih (ι := ↥(Aᶜ : Finset ι))
          (by rw [Fintype.card_coe, Finset.card_compl, hA_card]; omega)]
        refine Finset.card_bij (fun w _ ↦ fun m : ↥(Aᶜ : Finset ι) ↦ w m.1) ?_ ?_ ?_
        · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hw0, hwA⟩
          rcases Finset.mem_filter.mp hw0 with ⟨hwX, hwc⟩
          rw [typedWordsAux, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun m ↦ Finset.mem_of_mem_insert_of_ne (Fintype.mem_piFinset.mp hwX m.1) fun hwa ↦
            Finset.mem_compl.mp m.2 ((Finset.ext_iff.mp hwA m.1).mp
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwa⟩)), fun x hx ↦ ?_⟩
          rw [card_filter_compl_eq hwA (ne_of_mem_of_not_mem hx ha)]
          exact hwc x (Finset.mem_insert_of_mem hx)
        · intro w₁ hw₁ w₂ hw₂ hres; ext m; by_cases hm : m ∈ A
          · have h1 := (Finset.ext_iff.mp (Finset.mem_filter.mp hw₁).2 m).mpr hm
            have h2 := (Finset.ext_iff.mp (Finset.mem_filter.mp hw₂).2 m).mpr hm
            exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
          · exact congrFun hres ⟨m, Finset.mem_compl.mpr hm⟩
        · intro u hu; rcases Finset.mem_filter.mp hu with ⟨huS, huc⟩
          let w : ι → ℂ := fun m ↦ if hm : m ∈ A then a else u ⟨m, Finset.mem_compl.mpr hm⟩
          have hw_sub : ∀ m : ↥(Aᶜ : Finset ι), w m.1 = u m :=
            fun m ↦ by simp [w, Finset.mem_compl.mp m.2]
          have hwA : (Finset.univ.filter fun m : ι ↦ w m = a) = A := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
            split_ifs with hm <;> simp [hm, ne_of_mem_of_not_mem (Fintype.mem_piFinset.mp huS _) ha]
          refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun m ↦ ?_, fun x hx ↦ ?_⟩, hwA⟩, funext hw_sub⟩
          · dsimp only [w]; split_ifs with hm
            · exact Finset.mem_insert_self a s
            · exact Finset.mem_insert_of_mem (Fintype.mem_piFinset.mp huS _)
          · rcases Finset.mem_insert.mp hx with rfl | hxs
            · rw [hwA, hA_card]
            · rw [← card_filter_compl_eq hwA (ne_of_mem_of_not_mem hxs ha)]
              simp_rw [hw_sub]; exact huc x hxs
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
    simp only [P, Finset.card_powersetCard, Finset.card_univ, ← hc]

/-- Finite set of length-$n$ words over $\mathcal{X}$ with symbol occurrence counts $c$. -/
def constantCompositionWords (n : ℕ) (X : Finset ℂ) (c : ℂ → ℕ) : Finset (Fin n → ℂ) :=
  (Fintype.piFinset fun _ : Fin n ↦ X).filter fun w ↦
    ∀ x ∈ X, (Finset.univ.filter fun m : Fin n ↦ w m = x).card = c x
@[simp] theorem mem_constantCompositionWords {n : ℕ} {X : Finset ℂ} {c : ℂ → ℕ} {w : Fin n → ℂ} :
    w ∈ constantCompositionWords n X c ↔ (∀ m, w m ∈ X) ∧
      ∀ x ∈ X, (Finset.univ.filter fun m : Fin n ↦ w m = x).card = c x := by
  simp [constantCompositionWords, Fintype.mem_piFinset]

/-- Exact multinomial cardinality of `constantCompositionWords n X c`. -/
theorem card_constantComposition_words {n : ℕ} (X : Finset ℂ) (c : ℂ → ℕ)
    (hc : ∑ x ∈ X, c x = n) : (constantCompositionWords n X c).card = Nat.multinomial X c := by
  simpa [constantCompositionWords, typedWordsAux] using
    card_typedWordsAux (ι := Fin n) X c (hc.trans (Fintype.card_fin n).symm)
private lemma card_le_multinomial_aux {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    {C : NMXCode n M X} (hcc : IsConstantComposition C) :
    M ≤ Nat.multinomial X (fun x ↦ ⌊(n : ℝ) * codeType C x⌋₊) ∧
      (∏ x ∈ X, (⌊(n : ℝ) * codeType C x⌋₊).factorial) *
        Nat.multinomial X (fun x ↦ ⌊(n : ℝ) * codeType C x⌋₊) = n.factorial := by
  let c : ℂ → ℕ := fun x ↦ ⌊(n : ℝ) * codeType C x⌋₊
  have hc_sum : ∑ x ∈ X, c x = n :=
    (Finset.sum_congr rfl fun x hx ↦ floor_mul_codeType_eq_count hn hcc ⟨0, hM⟩ hx).trans
      (sum_codewordSymbolCount C ⟨0, hM⟩)
  have hsub : Finset.univ.image C.codeword ⊆ constantCompositionWords n X c := fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨i, _, rfl⟩
    exact mem_constantCompositionWords.mpr ⟨C.codeword_mem i, fun x hx ↦
      (codewordSymbolCount_def C i x).symm.trans (floor_mul_codeType_eq_count hn hcc i hx).symm⟩
  refine ⟨?_, (Nat.multinomial_spec X c).trans (congrArg Nat.factorial hc_sum)⟩
  change M ≤ Nat.multinomial X c
  rw [← Fintype.card_fin M, ← Finset.card_univ, ← Finset.card_image_of_injective _
    C.codeword_injective, ← card_constantComposition_words X c hc_sum]
  exact Finset.card_le_card hsub

/-- Multinomial upper bound on codeword count $M$ of any constant-composition code. -/
theorem card_le_multinomial_constantComposition {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    {C : NMXCode n M X} (hcc : IsConstantComposition C) :
    M ≤ n.factorial / ∏ x ∈ X, (⌊(n : ℝ) * codeType C x⌋₊).factorial := by
  obtain ⟨hle, hspec⟩ := card_le_multinomial_aux hn hM hcc
  rwa [← hspec, Nat.mul_div_cancel_left _ (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)]

/-- Multinomial information rate upper bound for any constant-composition code with $n, M > 0$. -/
theorem infoRate_le_multinomial_logb {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    {C : NMXCode n M X} (hcc : IsConstantComposition C) :
    infoRate C ≤ (1 / (n : ℝ)) * logb 2
      ((n.factorial : ℝ) / ∏ x ∈ X, ((⌊(n : ℝ) * codeType C x⌋₊).factorial : ℝ)) := by
  obtain ⟨hle, hspec⟩ := card_le_multinomial_aux hn hM hcc
  have hcast : (∏ x ∈ X, ((⌊(n : ℝ) * codeType C x⌋₊).factorial : ℝ)) *
      (Nat.multinomial X (fun x ↦ ⌊(n : ℝ) * codeType C x⌋₊) : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hspec
  have hne : (∏ x ∈ X, ((⌊(n : ℝ) * codeType C x⌋₊).factorial : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  rw [infoRate_def, one_div_mul_eq_div, ← hcast, mul_div_cancel_left₀ _ hne]
  exact div_le_div_of_nonneg_right
    (logb_le_logb_of_le one_lt_two (Nat.cast_pos.mpr hM) (by exact_mod_cast hle))
    (Nat.cast_nonneg n)

/-! ### Constant-Composition EOP, Harvested Energy Bound, and Joint Converse Theorem -/

/-- Constant-composition `eop` identity ($n, M > 0$). -/
theorem eop_eq_ite_of_isConstantComposition {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    (k₁ k₂ : ℝ) {C : NMXCode n M X} (hcc : IsConstantComposition C) (B : ℝ) :
    eop k₁ k₂ C B = if constCompEnergy k₁ k₂ C < B then 1 else 0 := by
  rw [eop_def]; simp_rw [codewordEnergy_eq_constCompEnergy hn k₁ k₂ hcc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hM.ne')]

/-- Constant-composition EOP bound $\mathbf{1}_{\{e_{\mathscr{C}} < B\}} \le \delta$. -/
theorem impossibility_eop_lower {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ} (hn : 0 < n)
    (hM : 0 < M) {C : NMXCode n M X} (hcc : IsConstantComposition C)
    (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) :
    (if constCompEnergy k₁ k₂ C < B then (1 : ℝ) else 0) ≤ δ := by
  rw [← eop_eq_ite_of_isConstantComposition hn hM k₁ k₂ hcc B]
  exact ((isNMEDCode_iff σ k₁ k₂ C ε B δ).mp hNMED).2

/-- Necessary condition $B \le e_{\mathscr{C}}$ for constant-composition codes when $\delta < 1$. -/
theorem impossibility_energy_upper {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ} (hn : 0 < n)
    (hM : 0 < M) {C : NMXCode n M X} (hcc : IsConstantComposition C)
    (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) (hδ : δ < 1) : B ≤ constCompEnergy k₁ k₂ C := by
  have h := impossibility_eop_lower hn hM hcc hNMED
  split_ifs at h with hlt; · linarith
  exact not_lt.mp hlt

/-- Joint four-part converse for constant-composition codes ($M \ge 2$, $\delta < 1$). -/
theorem impossibility_theorem {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ} {C : NMXCode n M X}
    {xBar : ℂ → ℂ} (hn : 0 < n) (hM : 2 ≤ M) (hσ : 0 < σ) (hδ : δ < 1)
    (hcc : IsConstantComposition C) (hxBar : IsFarthestNeighbor X xBar)
    (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) :
    gaussianQ (Real.sqrt ((∑ x ∈ X, (n : ℝ) * codeType C x * ‖x - xBar x‖ ^ 2) / (2 * σ ^ 2))) ≤
        ε ∧
      infoRate C ≤ (1 / (n : ℝ)) * logb 2
        ((n.factorial : ℝ) / ∏ x ∈ X, ((⌊(n : ℝ) * codeType C x⌋₊).factorial : ℝ)) ∧
      (if constCompEnergy k₁ k₂ C < B then (1 : ℝ) else 0) ≤ δ ∧ B ≤ constCompEnergy k₁ k₂ C :=
  ⟨impossibility_dep_lower hn hM hσ hcc hxBar hNMED, infoRate_le_multinomial_logb hn (by omega) hcc,
    impossibility_eop_lower hn (by omega) hcc hNMED,
    impossibility_energy_upper hn (by omega) hcc hNMED hδ⟩

/-- Joint four-part converse with $(M - 1) Q(\cdots) \le \epsilon$ when $M = 2$. -/
theorem impossibility_theorem_two {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ} {C : NMXCode n M X}
    {xBar : ℂ → ℂ} (hn : 0 < n) (hM : M = 2) (hσ : 0 < σ) (hδ : δ < 1)
    (hcc : IsConstantComposition C) (hxBar : IsFarthestNeighbor X xBar)
    (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) :
    ((M : ℝ) - 1) * gaussianQ
        (Real.sqrt ((∑ x ∈ X, (n : ℝ) * codeType C x * ‖x - xBar x‖ ^ 2) / (2 * σ ^ 2))) ≤ ε ∧
      infoRate C ≤ (1 / (n : ℝ)) * logb 2
        ((n.factorial : ℝ) / ∏ x ∈ X, ((⌊(n : ℝ) * codeType C x⌋₊).factorial : ℝ)) ∧
      (if constCompEnergy k₁ k₂ C < B then (1 : ℝ) else 0) ≤ δ ∧ B ≤ constCompEnergy k₁ k₂ C :=
  ⟨impossibility_dep_two hn hM hσ hcc hxBar hNMED, infoRate_le_multinomial_logb hn (by omega) hcc,
    impossibility_eop_lower hn (by omega) hcc hNMED,
    impossibility_energy_upper hn (by omega) hcc hNMED hδ⟩

/-! ### General EOP Lower Bound and Sorted Unique Energy Quantiles -/

/-- General EOP lower bound $\frac{1}{M} \sum_{i=1}^M \mathbf{1}_{\{e_i < B\}} \le \delta$. -/
theorem lemma_eop_lower {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ} {C : NMXCode n M X}
    (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) :
    (∑ i : Fin M, if codewordEnergy k₁ k₂ C i < B then (1 : ℝ) else 0) / (M : ℝ) ≤ δ := by
  rw [← eop_def]; exact ((isNMEDCode_iff σ k₁ k₂ C ε B δ).mp hNMED).2

/-- Finite set of distinct per-codeword harvested energies of code $\mathscr{C}$. -/
def uniqueEnergies {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) : Finset ℝ :=
  Finset.univ.image (codewordEnergy k₁ k₂ C)

/-- Number $M' \le M$ of distinct harvested codeword energy levels of code $\mathscr{C}$. -/
def uniqueEnergyCount {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) : ℕ :=
  (uniqueEnergies k₁ k₂ C).card

/-- Strict positivity $0 < M'$ of the unique energy count when $M > 0$. -/
theorem uniqueEnergyCount_pos {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X)
    (hM : 0 < M) : 0 < uniqueEnergyCount k₁ k₂ C :=
  Finset.card_pos.mpr ⟨codewordEnergy k₁ k₂ C ⟨0, hM⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Strictly increasing enumeration of the unique harvested energy levels of $\mathscr{C}$. -/
def sortedEnergy {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) :
    Fin (uniqueEnergyCount k₁ k₂ C) ↪o ℝ := (uniqueEnergies k₁ k₂ C).orderEmbOfFin rfl

/-- Strict monotonicity of `sortedEnergy`. -/
theorem sortedEnergy_strictMono {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) :
    StrictMono (sortedEnergy k₁ k₂ C) := (sortedEnergy k₁ k₂ C).strictMono

/-- Every codeword energy $e_i$ equals one of the sorted unique energy levels $\bar{e}_j$. -/
theorem exists_sortedEnergy_eq {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X)
    (i : Fin M) :
    ∃ j : Fin (uniqueEnergyCount k₁ k₂ C), codewordEnergy k₁ k₂ C i = sortedEnergy k₁ k₂ C j := by
  have hmem : codewordEnergy k₁ k₂ C i ∈ (uniqueEnergies k₁ k₂ C : Set ℝ) :=
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [← Finset.range_orderEmbOfFin (uniqueEnergies k₁ k₂ C) rfl] at hmem
  rcases hmem with ⟨j, hj⟩; exact ⟨j, hj.symm⟩

/-- Strict positivity $0 < \bar{e}_j$ when $k_1, k_2 > 0$ and every codeword is nonzero. -/
theorem sortedEnergy_pos {n M : ℕ} {X : Finset ℂ} {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {C : NMXCode n M X} (hnz : ∀ i, ∃ m, C.codeword i m ≠ 0) (j : Fin (uniqueEnergyCount k₁ k₂ C)) :
    0 < sortedEnergy k₁ k₂ C j := by
  have hmem : sortedEnergy k₁ k₂ C j ∈ uniqueEnergies k₁ k₂ C :=
    Finset.orderEmbOfFin_mem (uniqueEnergies k₁ k₂ C) rfl j
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  rw [← hi, codewordEnergy_def]; obtain ⟨m, hm⟩ := hnz i
  have hsq : 0 < ∑ m', ‖C.codeword i m'‖ ^ 2 := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hm))
    (Finset.single_le_sum (f := fun m' ↦ ‖C.codeword i m'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ m))
  have hpow4 : 0 ≤ ∑ m', ‖C.codeword i m'‖ ^ 4 := Finset.sum_nonneg fun _ _ ↦ by positivity
  positivity

/-- Cumulative fraction of codewords harvesting energy in $\{\bar{e}_0, \dots, \bar{e}_j\}$. -/
def energyCumProb {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X)
    (j : Fin (uniqueEnergyCount k₁ k₂ C)) : ℝ :=
  (∑ k ∈ Finset.univ.filter (· ≤ j),
    ∑ i, if codewordEnergy k₁ k₂ C i = sortedEnergy k₁ k₂ C k then (1 : ℝ) else 0) / (M : ℝ)

/-- Cumulative energy mass up to $j$ equals the fraction of codewords with $e_i \le \bar{e}_j$. -/
theorem energyCumProb_eq_sum_le {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X)
    (j : Fin (uniqueEnergyCount k₁ k₂ C)) : energyCumProb k₁ k₂ C j =
      (∑ i, if codewordEnergy k₁ k₂ C i ≤ sortedEnergy k₁ k₂ C j then (1 : ℝ) else 0) /
        (M : ℝ) := by
  rw [energyCumProb, Finset.sum_comm]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨k₀, hk₀⟩ := exists_sortedEnergy_eq k₁ k₂ C i
  have hinj : ∀ k, codewordEnergy k₁ k₂ C i = sortedEnergy k₁ k₂ C k ↔ k = k₀ := fun k ↦ by
    rw [hk₀, (sortedEnergy k₁ k₂ C).eq_iff_eq, eq_comm]
  simp_rw [hinj, hk₀, (sortedEnergy k₁ k₂ C).le_iff_le]
  rw [Finset.sum_ite_eq' (Finset.univ.filter (· ≤ j)) k₀]; simp

/-- Nonemptiness of indices $j$ with `δ < energyCumProb k₁ k₂ C j` when $M > 0$ and $\delta < 1$. -/
theorem strictEnergyQuantileSet_nonempty {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X)
    {δ : ℝ} (hM : 0 < M) (hδ : δ < 1) :
    (Finset.univ.filter fun j : Fin (uniqueEnergyCount k₁ k₂ C) ↦
      δ < energyCumProb k₁ k₂ C j).Nonempty := by
  let jmax : Fin (uniqueEnergyCount k₁ k₂ C) :=
    ⟨uniqueEnergyCount k₁ k₂ C - 1, Nat.sub_lt (uniqueEnergyCount_pos k₁ k₂ C hM) Nat.zero_lt_one⟩
  refine ⟨jmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have hterm : ∀ i : Fin M,
      (if codewordEnergy k₁ k₂ C i ≤ sortedEnergy k₁ k₂ C jmax then (1 : ℝ) else 0) = 1 := fun i ↦
    ite_eq_left <| by
      obtain ⟨k, hk⟩ := exists_sortedEnergy_eq k₁ k₂ C i
      rw [hk, (sortedEnergy k₁ k₂ C).le_iff_le]; exact Fin.le_def.mpr (Nat.le_sub_one_of_lt k.2)
  rw [energyCumProb_eq_sum_le]; simp_rw [hterm]
  simpa [div_self (Nat.cast_ne_zero.mpr hM.ne' : (M : ℝ) ≠ 0)] using hδ

/-- Minimal sorted energy index $j^+$ with `δ < energyCumProb k₁ k₂ C j` ($M > 0$, $\delta < 1$). -/
def strictEnergyQuantileIdx {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ) (C : NMXCode n M X) {δ : ℝ}
    (hM : 0 < M) (hδ : δ < 1) : Fin (uniqueEnergyCount k₁ k₂ C) :=
  (Finset.univ.filter fun j ↦ δ < energyCumProb k₁ k₂ C j).min'
    (strictEnergyQuantileSet_nonempty k₁ k₂ C hM hδ)

/-- Quantile upper bound $B \le \bar{e}_{j^+}$ when $M > 0$ and $\delta < 1$. -/
theorem energy_le_sortedEnergy_strictQuantile {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ}
    {C : NMXCode n M X} (hM : 0 < M) (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) (hδ : δ < 1) :
    B ≤ sortedEnergy k₁ k₂ C (strictEnergyQuantileIdx k₁ k₂ C hM hδ) := by
  let jplus := strictEnergyQuantileIdx k₁ k₂ C hM hδ
  have hjmem := Finset.min'_mem (Finset.univ.filter fun j ↦ δ < energyCumProb k₁ k₂ C j)
    (strictEnergyQuantileSet_nonempty k₁ k₂ C hM hδ)
  have hgt : δ < energyCumProb k₁ k₂ C jplus := (Finset.mem_filter.mp hjmem).2
  by_contra hlt; push Not at hlt
  have hterm : ∀ i : Fin M,
      (if codewordEnergy k₁ k₂ C i ≤ sortedEnergy k₁ k₂ C jplus then (1 : ℝ) else 0) ≤
        if codewordEnergy k₁ k₂ C i < B then (1 : ℝ) else 0 := fun i ↦ by
    split_ifs with h1 h2; · exact le_rfl
    · exact absurd (h1.trans_lt hlt) h2
    · exact zero_le_one
    · exact le_rfl
  have hle_eop : energyCumProb k₁ k₂ C jplus ≤ eop k₁ k₂ C B := by
    rw [energyCumProb_eq_sum_le, eop_def]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hterm i) (Nat.cast_nonneg M)
  linarith [((isNMEDCode_iff σ k₁ k₂ C ε B δ).mp hNMED).2]

/-- Coincidence of non-strict and strict quantile indices at $0$ when $\delta \le 0$ and $M > 0$. -/
theorem nonStrictEnergyQuantile_eq_zero_of_nonpos {n M : ℕ} {X : Finset ℂ} (k₁ k₂ : ℝ)
    (C : NMXCode n M X) {δ : ℝ} (hM : 0 < M) (hδ : δ ≤ 0) :
    ∃ hne : (Finset.univ.filter fun j : Fin (uniqueEnergyCount k₁ k₂ C) ↦
        δ ≤ energyCumProb k₁ k₂ C j).Nonempty,
      (Finset.univ.filter fun j ↦ δ ≤ energyCumProb k₁ k₂ C j).min' hne =
        ⟨0, uniqueEnergyCount_pos k₁ k₂ C hM⟩ ∧
      strictEnergyQuantileIdx k₁ k₂ C hM (hδ.trans_lt zero_lt_one) =
        ⟨0, uniqueEnergyCount_pos k₁ k₂ C hM⟩ := by
  let j₀ : Fin (uniqueEnergyCount k₁ k₂ C) := ⟨0, uniqueEnergyCount_pos k₁ k₂ C hM⟩
  have hj₀_mem : sortedEnergy k₁ k₂ C j₀ ∈ uniqueEnergies k₁ k₂ C :=
    Finset.orderEmbOfFin_mem (uniqueEnergies k₁ k₂ C) rfl j₀
  rcases Finset.mem_image.mp hj₀_mem with ⟨i₀, _, hi₀⟩
  have hpos : 0 < energyCumProb k₁ k₂ C j₀ := by
    rw [energyCumProb_eq_sum_le]
    exact div_pos (lt_of_lt_of_le (by simp [hi₀]) (Finset.single_le_sum
      (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀))) (Nat.cast_pos.mpr hM)
  have hmem_le : j₀ ∈ Finset.univ.filter fun j ↦ δ ≤ energyCumProb k₁ k₂ C j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ.trans hpos.le⟩
  have hmem_lt : j₀ ∈ Finset.univ.filter fun j ↦ δ < energyCumProb k₁ k₂ C j :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hδ.trans_lt hpos⟩
  exact ⟨⟨j₀, hmem_le⟩, le_antisymm (Finset.min'_le _ j₀ hmem_le) (Fin.le_def.mpr (Nat.zero_le _)),
    le_antisymm (Finset.min'_le _ j₀ hmem_lt) (Fin.le_def.mpr (Nat.zero_le _))⟩

/-- Minimum harvested energy bound $B \le \bar{e}_0$ when $\delta \le 0$ and $M > 0$. -/
theorem energy_le_sortedEnergy_zero_of_nonpos {n M : ℕ} {X : Finset ℂ} {σ k₁ k₂ ε B δ : ℝ}
    {C : NMXCode n M X} (hM : 0 < M) (hNMED : IsNMEDCode σ k₁ k₂ C ε B δ) (hδ : δ ≤ 0) :
    B ≤ sortedEnergy k₁ k₂ C ⟨0, uniqueEnergyCount_pos k₁ k₂ C hM⟩ := by
  obtain ⟨_, _, hidx⟩ := nonStrictEnergyQuantile_eq_zero_of_nonpos k₁ k₂ C hM hδ
  rw [← hidx]; exact energy_le_sortedEnergy_strictQuantile hM hNMED (hδ.trans_lt zero_lt_one)

/-! ### Code-Type Entropy and Robbins–Stirling Information Rate Relaxation -/

/-- Base-$2$ Shannon entropy $H(P_{\mathscr{C}})$ (in bits) of the empirical code type. -/
def codeEntropyBits {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M) (C : NMXCode n M X) : ℝ :=
  InformationTheory.pmfEntropyBase 2 (codeTypePMF hn hM C)

/-- Explicit sum formula for `codeEntropyBits`. -/
theorem codeEntropyBits_eq_sum {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    (C : NMXCode n M X) :
    codeEntropyBits hn hM C = - ∑ x ∈ X, codeType C x * logb 2 (codeType C x) := by
  rw [codeEntropyBits, InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat]
  simp_rw [toReal_codeTypePMF_apply]
  rw [Finset.sum_coe_sort X (fun x ↦ negMulLog (codeType C x)), Finset.sum_div,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [negMulLog_def, Real.logb]; ring

/-- Uniform upper bound $H(P_{\mathscr{C}}) \le \log_2 |\mathcal{X}|$ on `codeEntropyBits`. -/
theorem codeEntropyBits_le_logb_card {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    (C : NMXCode n M X) : codeEntropyBits hn hM C ≤ logb 2 (X.card : ℝ) := by
  rw [codeEntropyBits, InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
    ← InformationTheory.pmfShannonEntropyReal_def, Real.logb]
  have hle := InformationTheory.pmfShannonEntropyReal_le_log_card (codeTypePMF hn hM C)
  rw [Fintype.card_coe] at hle; exact div_le_div_of_nonneg_right hle (log_pos one_lt_two).le

/-- `codeEntropyBits` attains $\log_2 |\mathcal{X}|$ iff $P_{\mathscr{C}}$ is uniform. -/
theorem codeEntropyBits_eq_logb_card_iff {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    (C : NMXCode n M X) :
    codeEntropyBits hn hM C = logb 2 (X.card : ℝ) ↔ ∀ x ∈ X, codeType C x = 1 / (X.card : ℝ) := by
  have hne : Nonempty X := ⟨⟨C.codeword ⟨0, hM⟩ ⟨0, hn⟩, C.codeword_mem _ _⟩⟩
  have hiff := InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (p := codeTypePMF hn hM C)
  rw [Fintype.card_coe] at hiff
  rw [codeEntropyBits, InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat,
    ← InformationTheory.pmfShannonEntropyReal_def, Real.logb,
    div_left_inj₀ (log_pos one_lt_two).ne', hiff]
  constructor
  · intro hunif x hx; simpa [PMF.uniformFintype_apply, Fintype.card_coe, one_div] using
      congrArg ENNReal.toReal (PMF.ext_iff.mp hunif ⟨x, hx⟩)
  · intro hunif; ext ⟨x, hx⟩; rw [PMF.uniformFintype_apply]
    exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))).mp
      (by simp [hunif x hx, Fintype.card_coe, one_div])

/-- Robbins–Stirling upper bound relaxing the multinomial rate bound ($P_{\mathscr{C}}(x) > 0$). -/
theorem infoRate_le_entropy_relaxation {n M : ℕ} {X : Finset ℂ} (hn : 0 < n) (hM : 0 < M)
    {C : NMXCode n M X} (hcc : IsConstantComposition C) (hpos : ∀ x ∈ X, 0 < codeType C x) :
    infoRate C ≤ codeEntropyBits hn hM C +
      (1 / (n : ℝ) ^ 2) * (1 / 12 - ∑ x ∈ X, 1 / (12 * codeType C x + 1)) +
      (1 / (n : ℝ)) * (logb 2 (Real.sqrt (2 * Real.pi)) -
        ∑ x ∈ X, logb 2 (Real.sqrt (2 * Real.pi * codeType C x))) -
      (logb 2 (n : ℝ) / (n : ℝ)) * (((X.card : ℝ) - 1) / 2) := by
  let p : ℂ → ℝ := codeType C; have hn_pos : (0 : ℝ) < n := by positivity
  have hXcard_pos : 1 ≤ X.card :=
    Finset.card_pos.mpr ⟨C.codeword ⟨0, hM⟩ ⟨0, hn⟩, C.codeword_mem _ _⟩
  rcases eq_or_lt_of_le hXcard_pos with hcard1 | hX2
  · obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hcard1.symm
    have hp1 : codeType C x₀ = 1 := by simpa using sum_codeType hn hM C
    have hM1 : M = 1 := by
      have hle : M ≤ 1 := by
        simpa using Fintype.card_le_one_iff.mpr fun i j : Fin M ↦ C.codeword_injective
          (funext fun m ↦ (Finset.mem_singleton.mp (C.codeword_mem i m)).trans
            (Finset.mem_singleton.mp (C.codeword_mem j m)).symm)
      omega
    subst hM1; rw [infoRate_def, codeEntropyBits_eq_sum]
    simp only [Nat.cast_one, logb_one, zero_div, Finset.sum_singleton, Finset.card_singleton, hp1,
      mul_one, neg_zero, sub_self, mul_zero, add_zero, sub_zero]
    have : (0 : ℝ) ≤ (1 : ℝ) / 12 - 1 / (12 + 1) := by norm_num
    positivity
  · let c : ℂ → ℕ := fun x ↦ ⌊(n : ℝ) * p x⌋₊
    have hc_cast : ∀ x ∈ X, ((c x : ℕ) : ℝ) = (n : ℝ) * p x :=
      fun x hx ↦ cast_floor_mul_codeType hn hM hcc hx
    have hc_ge1 : ∀ x ∈ X, 1 ≤ c x := fun x hx ↦ by
      exact_mod_cast (hc_cast x hx).symm ▸ mul_pos hn_pos (hpos x hx)
    have hlog2_pos : 0 < log 2 := log_pos one_lt_two
    have hlog2_lt1 : log 2 < 1 := by
      simpa using log_lt_log two_pos
        (by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)] : (2 : ℝ) < exp 1)
    have hprod_pos : 0 < ∏ x ∈ X, ((c x).factorial : ℝ) :=
      Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hrate_mult := infoRate_le_multinomial_logb hn hM hcc
    have hlog_div : logb 2 ((n.factorial : ℝ) / ∏ x ∈ X, ((c x).factorial : ℝ)) =
        (log (n.factorial : ℝ) - ∑ x ∈ X, log ((c x).factorial : ℝ)) / log 2 := by
      rw [Real.logb, log_div (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne') hprod_pos.ne',
        log_prod fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne']
    have hstirl_n : log (n.factorial : ℝ) ≤ (n : ℝ) * log n - n +
        log (Real.sqrt (2 * Real.pi)) + log n / 2 + 1 / (12 * (n : ℝ)) := by
      have hrem := (robbinsRem_lt_one_div_twelve_mul hn).le
      rw [robbinsRem_def, log_mul (by positivity) hn_pos.ne', add_div,
        ← log_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)] at hrem; linarith
    have hstirl_x : ∀ x ∈ X, (n : ℝ) * p x * log n + (n : ℝ) * (p x * log (p x)) - (n : ℝ) * p x +
        log (Real.sqrt (2 * Real.pi * p x)) + log n / 2 + 1 / (12 * (n : ℝ) * p x + 1) ≤
        log ((c x).factorial : ℝ) := fun x hx ↦ by
      have hpx : 0 < p x := hpos x hx
      have hrem := (one_div_twelve_mul_add_one_lt_robbinsRem (hc_ge1 x hx)).le
      rw [robbinsRem_def, hc_cast x hx, log_mul hn_pos.ne' hpx.ne',
        show 2 * Real.pi * ((n : ℝ) * p x) = (2 * Real.pi * p x) * n by ring,
        log_mul (by positivity) hn_pos.ne', add_div, ← log_sqrt (by positivity),
        show 12 * ((n : ℝ) * p x) + 1 = 12 * (n : ℝ) * p x + 1 by ring] at hrem; linarith
    have hsum_x := Finset.sum_le_sum hstirl_x
    have hsum_p : ∑ x ∈ X, p x = 1 := sum_codeType hn hM C
    have ha : ∑ x ∈ X, (n : ℝ) * p x * log n = (n : ℝ) * log n := by
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hsum_p, one_mul]
    have hb : ∑ x ∈ X, (n : ℝ) * p x = (n : ℝ) := by rw [← Finset.mul_sum, hsum_p, mul_one]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ha,
      hb, ← Finset.mul_sum] at hsum_x
    let Δ : ℝ := 1 / (12 * (n : ℝ)) - ∑ x ∈ X, 1 / (12 * (n : ℝ) * p x + 1)
    have hΔ_neg : Δ < 0 := by
      have hX2' : (2 : ℝ) ≤ X.card := by exact_mod_cast (show 2 ≤ X.card from hX2)
      have hterm_ge : ∀ x ∈ X, 1 / (12 * (n : ℝ) + 1) ≤ 1 / (12 * (n : ℝ) * p x + 1) :=
        fun x hx ↦ one_div_le_one_div_of_le (by have := hpos x hx; positivity) (by
          nlinarith [(Finset.single_le_sum (fun y _ ↦ codeType_nonneg C y) hx).trans_eq hsum_p])
      have hsum_ge : 2 / (12 * (n : ℝ) + 1) ≤ ∑ x ∈ X, 1 / (12 * (n : ℝ) * p x + 1) :=
        (div_le_div_of_nonneg_right hX2' (by positivity)).trans
          (by simpa [div_eq_mul_inv] using Finset.sum_le_sum hterm_ge)
      have hfrac : 1 / (12 * (n : ℝ)) < 2 / (12 * (n : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
      dsimp only [Δ]; linarith
    have hΔ_log : Δ / ((n : ℝ) * log 2) ≤ Δ / (n : ℝ) := by
      have h1 : 1 ≤ (log 2)⁻¹ := (one_le_inv₀ hlog2_pos).mpr hlog2_lt1.le
      have h2 : Δ / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hΔ_neg.le hn_pos.le
      rw [show Δ / ((n : ℝ) * log 2) = (log 2)⁻¹ * (Δ / (n : ℝ)) by ring]; nlinarith
    have hΔ_n2 : Δ / (n : ℝ) ≤ (1 / (n : ℝ) ^ 2) * (1 / 12 - ∑ x ∈ X, 1 / (12 * p x + 1)) := by
      have hsum_n := Finset.sum_le_sum fun x (hx : x ∈ X) ↦
        one_div_le_one_div_of_le (by have := hpos x hx; positivity) (by
          have := hpos x hx; have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          nlinarith [sq_nonneg ((n : ℝ) - 1)] :
          (n : ℝ) * (12 * (n : ℝ) * p x + 1) ≤ (n : ℝ) ^ 2 * (12 * p x + 1))
      have hlhs_eq : Δ / (n : ℝ) =
          1 / (12 * (n : ℝ) ^ 2) - ∑ x ∈ X, 1 / ((n : ℝ) * (12 * (n : ℝ) * p x + 1)) := by
        dsimp only [Δ]; rw [sub_div, Finset.sum_div]; congr 1; · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_div, mul_comm _ (n : ℝ)]
      have hrhs_eq : (1 / (n : ℝ) ^ 2) * (1 / 12 - ∑ x ∈ X, 1 / (12 * p x + 1)) =
          1 / (12 * (n : ℝ) ^ 2) - ∑ x ∈ X, 1 / ((n : ℝ) ^ 2 * (12 * p x + 1)) := by
        rw [mul_sub, Finset.mul_sum]; congr 1; · ring
        · exact Finset.sum_congr rfl fun _ _ ↦ one_div_mul_one_div _ _
      linarith
    have hdiff_le : log (n.factorial : ℝ) - ∑ x ∈ X, log ((c x).factorial : ℝ) ≤
        -(n : ℝ) * (∑ x ∈ X, p x * log (p x)) + (log (Real.sqrt (2 * Real.pi)) -
          ∑ x ∈ X, log (Real.sqrt (2 * Real.pi * p x))) - log n * (((X.card : ℝ) - 1) / 2) + Δ := by
      dsimp only [Δ]; linarith
    have hdiv_step : (1 / (n : ℝ)) *
        ((log (n.factorial : ℝ) - ∑ x ∈ X, log ((c x).factorial : ℝ)) / log 2) ≤
        codeEntropyBits hn hM C + (1 / (n : ℝ)) * (logb 2 (Real.sqrt (2 * Real.pi)) -
          ∑ x ∈ X, logb 2 (Real.sqrt (2 * Real.pi * p x))) -
          (logb 2 (n : ℝ) / (n : ℝ)) * (((X.card : ℝ) - 1) / 2) + Δ / ((n : ℝ) * log 2) := by
      rw [show (1 / (n : ℝ)) * ((log (n.factorial : ℝ) -
          ∑ x ∈ X, log ((c x).factorial : ℝ)) / log 2) =
          (log (n.factorial : ℝ) - ∑ x ∈ X, log ((c x).factorial : ℝ)) / ((n : ℝ) * log 2) by ring]
      refine (div_le_div_of_nonneg_right hdiff_le (mul_pos hn_pos hlog2_pos).le).trans_eq ?_
      rw [codeEntropyBits_eq_sum]; dsimp only [p]; simp only [Real.logb, ← Finset.sum_div]
      have hsum_log : (∑ x ∈ X, codeType C x * (log (codeType C x) / log 2)) =
          (∑ x ∈ X, codeType C x * log (codeType C x)) / log 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_div_assoc _ _ _).symm
      rw [hsum_log]; field_simp [hn_pos.ne', hlog2_pos.ne']
    rw [show (∏ x ∈ X, ((⌊(n : ℝ) * codeType C x⌋₊).factorial : ℝ)) =
      ∏ x ∈ X, ((c x).factorial : ℝ) from rfl, hlog_div] at hrate_mult
    dsimp only [p] at hdiv_step hΔ_n2; linarith

end Papers.arxiv_2408_07807
end
