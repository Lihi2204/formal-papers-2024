module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bernard Akwei, Bobita Atkins, Rachel Bailey, Ashka Dalal, Natalie Dinin, Jonathan Kerby-White,
Tess McGuinness, Tonya Patricks, Luke Rogers, Genevieve Romanelli, Yiheng Su, Alexander Teplyaev,
"Convergence, optimization and stability of singular eigenmaps", arXiv:2406.19510v2 (2024-08-06),
https://arxiv.org/abs/2406.19510. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.EuclideanMoran
public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.EuclideanSimilitude
public import Papers.arxiv_2406_19510.Fractals
public import Papers.arxiv_2406_19510.MetricSpaces

/-!
# Self-Similar Fractals Under the Open Set Condition and the Sierpiński Carpet

Well-spaced cell approximations (Section 6.1) and random
sampling spectral convergence (Section 6.2) for Euclidean self-similar fractals satisfying the
Open Set Condition (`Dynamics.SatisfiesOSC`), together with a non-p.c.f. instantiation on the
Sierpiński carpet (`sierpinskiCarpetIFS`, `sierpinskiCarpet`, `sierpinskiCarpetMeasure`), under
standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_19510

/-! ### 1. Euclidean Open Set Condition Cell Measures and Spectral Convergence -/

section EuclideanOSCFractals

open Dynamics MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

private lemma rpow_similarityDim_const_eq_inv_card {Sigma : Type*} [Fintype Sigma] [Nonempty Sigma]
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) :
    r₀ ^ similarityDim (fun _ : Sigma ↦ r₀) = (Fintype.card Sigma : ℝ)⁻¹ := by
  have hsum := sum_rpow_similarityDim_eq_one (ι := Sigma) (r := fun _ ↦ r₀)
    (fun _ ↦ hr₀) (fun _ ↦ hr₁)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

private lemma wordProd_rpow_similarityDim_const {Sigma : Type*} [Fintype Sigma] [Nonempty Sigma]
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₁ : r₀ < 1) (w : Word Sigma) :
    (wordProd (fun _ : Sigma ↦ r₀) w) ^ similarityDim (fun _ : Sigma ↦ r₀) =
      ((Fintype.card Sigma : ℝ)⁻¹) ^ w.length := by
  rw [wordProd_const, ← Real.rpow_natCast, ← Real.rpow_mul hr₀.le, mul_comm,
    Real.rpow_mul hr₀.le, rpow_similarityDim_const_eq_inv_card hr₀ hr₁, Real.rpow_natCast]

private lemma hausdorffMeasure_wordMap_image_euclidean {Sigma : Type*} {d : ℕ} {r : Sigma → ℝ}
    {F : Sigma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : Sigma, IsContractingSimilarity (r i) (F i))
    {s : ℝ} (hs : 0 ≤ s) (w : Word Sigma) (A : Set (EuclideanSpace ℝ (Fin d))) :
    μH[s] (wordMap F w '' A) = ENNReal.ofReal ((wordProd r w) ^ s) * μH[s] A := by
  let rw : ℝ := wordProd r w
  have hrw : 0 < rw := wordProd_pos (fun i ↦ (hsim i).pos) w
  have hle1 : μH[s] (wordMap F w '' A) ≤ ENNReal.ofReal (rw ^ s) * μH[s] A := by
    let K : ℝ≥0 := Real.toNNReal rw
    have hK : (K : ℝ) = rw := Real.coe_toNNReal rw hrw.le
    have h1 := (LipschitzWith.of_dist_le_mul (f := wordMap F w) (K := K) fun x y ↦ by
      rw [IsContractingSimilarity.dist_wordMap_euclidean hsim w, hK]
    ).hausdorffMeasure_image_le hs A
    rwa [← ENNReal.ofReal_coe_nnreal, hK, ENNReal.ofReal_rpow_of_pos hrw] at h1
  have hle2 : ENNReal.ofReal (rw ^ s) * μH[s] A ≤ μH[s] (wordMap F w '' A) := by
    let Kinv : ℝ≥0 := Real.toNNReal rw⁻¹
    have hKinv : (Kinv : ℝ) = rw⁻¹ := Real.coe_toNNReal rw⁻¹ (inv_nonneg.mpr hrw.le)
    have h2 := (AntilipschitzWith.of_le_mul_dist (f := wordMap F w) (K := Kinv) fun x y ↦ by
      rw [IsContractingSimilarity.dist_wordMap_euclidean hsim w, hKinv]
      change dist x y ≤ rw⁻¹ * (rw * dist x y)
      rw [← mul_assoc, inv_mul_cancel₀ hrw.ne', one_mul]).le_hausdorffMeasure_image hs A
    rw [← ENNReal.ofReal_coe_nnreal, hKinv, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hrw),
      Real.inv_rpow hrw.le, ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hrw s)] at h2
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ENNReal.ofReal (rw ^ s))
    rwa [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos hrw s)).ne' ENNReal.ofReal_ne_top, one_mul] at hmul
  exact le_antisymm hle1 hle2

/-- For a uniform-ratio Euclidean contracting-similarity IFS, the natural self-similar measure
at the similarity dimension is a probability measure. -/
theorem isProbabilityMeasure_euclideanSelfSimilarMeasure_uniform
    {Sigma : Type*} [Fintype Sigma] [Nonempty Sigma] {d : ℕ} {r₀ : ℝ}
    {F : Sigma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : Sigma, IsContractingSimilarity r₀ (F i)) :
    IsProbabilityMeasure
      (euclideanSelfSimilarMeasure F (fun _ ↦ r₀) (similarityDim (fun _ : Sigma ↦ r₀))) := by
  obtain ⟨i₀⟩ := ‹Nonempty Sigma›
  exact isProbabilityMeasure_euclideanSelfSimilarMeasure hsim
    (sum_rpow_similarityDim_eq_one (fun _ ↦ (hsim i₀).pos) (fun _ ↦ (hsim i₀).lt_one))

/-- Under the Open Set Condition on `ℝ^d`, distinct equal-length cells of a uniform-ratio
contracting-similarity IFS intersect in `μ`-measure zero for the uniform self-similar measure
`μ = euclideanSelfSimilarMeasure F (fun _ ↦ r₀) (similarityDim (fun _ ↦ r₀))`. -/
theorem euclideanSelfSimilarMeasure_ifsCell_inter_eq_zero_of_satisfiesOSC
    {Sigma : Type*} [Fintype Sigma] [Nonempty Sigma] {d : ℕ} {r₀ : ℝ}
    {F : Sigma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : Sigma, IsContractingSimilarity r₀ (F i))
    (hosc : SatisfiesOSC F) {w₁ w₂ : Word Sigma} (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d)))
    euclideanSelfSimilarMeasure F (fun _ ↦ r₀) (similarityDim (fun _ : Sigma ↦ r₀))
      (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0 := by
  intro K
  classical
  obtain ⟨i₀⟩ := ‹Nonempty Sigma›
  have hr₀ : 0 < r₀ := (hsim i₀).pos; have hr₁ : r₀ < 1 := (hsim i₀).lt_one
  let s : ℝ := similarityDim (fun _ : Sigma ↦ r₀); have hs0 : 0 ≤ s := similarityDim_nonneg _
  let m : ℕ := w₁.length; let W : Finset (Word Sigma) := wordsOfLengthFinset Sigma m
  have hw₁_mem : w₁ ∈ W := mem_wordsOfLengthFinset_iff.mpr rfl
  have hw₂_mem : w₂ ∈ W := mem_wordsOfLengthFinset_iff.mpr hlen.symm
  have hπ := isCodingMap_euclideanCodingMap hsim
  have hcov : K = ⋃ w ∈ W, ifsCell F K w := by
    dsimp only [K]
    simpa [W, coe_wordsOfLengthFinset] using attractor_eq_iUnion_ifsCell hπ.attractor_eq_iUnion m
  have hsum_H : ∑ w ∈ W, μH[s] (ifsCell F K w) = μH[s] K := by
    have hN_pos : (0 : ℝ) < Fintype.card Sigma := Nat.cast_pos.mpr Fintype.card_pos
    rw [Finset.sum_congr rfl (fun w hw ↦ by
        rw [ifsCell_def, hausdorffMeasure_wordMap_image_euclidean hsim hs0 w K,
          wordProd_rpow_similarityDim_const hr₀ hr₁ w, mem_wordsOfLengthFinset_iff.mp hw]),
      Finset.sum_const, card_wordsOfLengthFinset, nsmul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
      inv_pow, mul_inv_cancel₀ (pow_ne_zero m hN_pos.ne'), ENNReal.ofReal_one, one_mul]
  have hsub_cov : K ⊆ (ifsCell F K w₁ ∪ ifsCell F K w₂) ∪
      ⋃ w ∈ (W.erase w₁).erase w₂, ifsCell F K w := fun x hx ↦ by
    rcases Set.mem_iUnion₂.mp (hcov ▸ hx) with ⟨w, hw, hxw⟩
    by_cases h1 : w = w₁; · subst h1; exact Or.inl (Or.inl hxw)
    · by_cases h2 : w = w₂; · subst h2; exact Or.inl (Or.inr hxw)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨w,
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hw⟩⟩, hxw⟩)
  have hadd_inter := measure_union_add_inter (μ := μH[s]) (s := ifsCell F K w₁)
    (t := ifsCell F K w₂)
    (isCompact_ifsCell (isHyperbolicIFSWith_of_isContractingSimilarity hsim).continuous
      (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
      w₂).isClosed.measurableSet
  have hle_sum : μH[s] K + μH[s] (ifsCell F K w₁ ∩ ifsCell F K w₂) ≤ μH[s] K := by
    have hsplit : ∑ w ∈ W, μH[s] (ifsCell F K w) = μH[s] (ifsCell F K w₁) +
        μH[s] (ifsCell F K w₂) + ∑ w ∈ (W.erase w₁).erase w₂, μH[s] (ifsCell F K w) := by
      rw [← Finset.add_sum_erase W _ hw₁_mem, ← Finset.add_sum_erase (W.erase w₁) _
        (Finset.mem_erase.mpr ⟨hne.symm, hw₂_mem⟩), ← add_assoc]
    calc μH[s] K + μH[s] (ifsCell F K w₁ ∩ ifsCell F K w₂)
        ≤ (μH[s] (ifsCell F K w₁ ∪ ifsCell F K w₂) +
            ∑ w ∈ (W.erase w₁).erase w₂, μH[s] (ifsCell F K w)) +
            μH[s] (ifsCell F K w₁ ∩ ifsCell F K w₂) := by
          gcongr
          exact (measure_mono hsub_cov).trans
            ((measure_union_le _ _).trans (by gcongr; exact measure_biUnion_finset_le _ _))
      _ = (μH[s] (ifsCell F K w₁ ∪ ifsCell F K w₂) + μH[s] (ifsCell F K w₁ ∩ ifsCell F K w₂)) +
            ∑ w ∈ (W.erase w₁).erase w₂, μH[s] (ifsCell F K w) := by ac_rfl
      _ = μH[s] K := by rw [hadd_inter, ← hsplit, hsum_H]
  have hH_lt : μH[s] K ≠ ⊤ := by
    dsimp only [K, s]
    exact (hausdorffMeasure_attractor_pos_and_lt_top_of_satisfiesOSC hsim hosc).2.ne
  have hH_zero : μH[s] (ifsCell F K w₁ ∩ ifsCell F K w₂) = 0 := by
    by_contra hne0
    have hlt := ENNReal.add_lt_add_left hH_lt (pos_iff_ne_zero.mpr hne0)
    rw [add_zero] at hlt
    exact hlt.not_ge hle_sum
  obtain ⟨_, c₂, hAR⟩ := isAhlforsRegularUpTo_euclideanSelfSimilarMeasure hsim hosc one_pos
  have hsub_K : ifsCell F K w₁ ∩ ifsCell F K w₂ ⊆
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) :=
    Set.inter_subset_left.trans (ifsCell_subset_of_mapsTo hπ.image_subset w₁)
  have hle_H := hAR.measure_le_hausdorffMeasure hsub_K
  dsimp only [K, s] at hH_zero ⊢
  rw [hH_zero, mul_zero] at hle_H
  exact le_antisymm hle_H bot_le

/-- Under the Open Set Condition on `ℝ^d`, every `m`-cell has exact measure `|Sigma|⁻¹ ^ m`
under the uniform Euclidean self-similar measure. -/
theorem euclideanSelfSimilarMeasure_ifsCell_of_satisfiesOSC
    {Sigma : Type*} [Fintype Sigma] [Nonempty Sigma] {d : ℕ} {r₀ : ℝ}
    {F : Sigma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : Sigma, IsContractingSimilarity r₀ (F i))
    (hosc : SatisfiesOSC F) (w : Word Sigma) :
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d)))
    (euclideanSelfSimilarMeasure F (fun _ ↦ r₀) (similarityDim (fun _ : Sigma ↦ r₀))).real
      (ifsCell F K w) = (Fintype.card Sigma : ℝ)⁻¹ ^ w.length := by
  intro K; obtain ⟨i₀⟩ := ‹Nonempty Sigma›
  have hr₀ : 0 < r₀ := (hsim i₀).pos; have hr₁ : r₀ < 1 := (hsim i₀).lt_one
  let s : ℝ := similarityDim (fun _ : Sigma ↦ r₀)
  let μ := euclideanSelfSimilarMeasure F (fun _ ↦ r₀) s
  have hsum : ∑ i : Sigma, ((fun _ : Sigma ↦ r₀) i) ^ s = 1 :=
    sum_rpow_similarityDim_eq_one (fun _ ↦ hr₀) (fun _ ↦ hr₁)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_euclideanSelfSimilarMeasure_uniform hsim
  let m : ℕ := w.length; let W : Finset (Word Sigma) := wordsOfLengthFinset Sigma m
  have hw_mem : w ∈ W := mem_wordsOfLengthFinset_iff.mpr rfl
  have hπ := isCodingMap_euclideanCodingMap hsim
  have hμK : μ K = 1 := (prob_compl_eq_zero_iff (μ := μ)
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact.isClosed.measurableSet
    ).mp (euclideanSelfSimilarMeasure_attractor_compl hsim s)
  have hcov : K = ⋃ u : W, ifsCell F K u.1 := by
    have h1 : K = ⋃ u ∈ W, ifsCell F K u := by
      dsimp only [K]
      simpa [W, coe_wordsOfLengthFinset] using attractor_eq_iUnion_ifsCell hπ.attractor_eq_iUnion m
    ext x; conv_lhs => rw [h1]
    simp
  have hrest := Measure.restrict_iUnion_apply_ae
    (fun u₁ u₂ (hne : u₁ ≠ u₂) ↦ euclideanSelfSimilarMeasure_ifsCell_inter_eq_zero_of_satisfiesOSC
      hsim hosc ((mem_wordsOfLengthFinset_iff.mp u₁.2).trans
      (mem_wordsOfLengthFinset_iff.mp u₂.2).symm) (fun h ↦ hne (Subtype.ext h)))
    (fun u : W ↦ (isCompact_ifsCell
      (isHyperbolicIFSWith_of_isContractingSimilarity hsim).continuous
      (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
      u.1).isClosed.nullMeasurableSet) MeasurableSet.univ
  have hsum_cells : ∑ u ∈ W, μ (ifsCell F K u) = 1 := by
    have h1 : μ K = ∑ u : W, μ (ifsCell F K u.1) := by
      conv_lhs => rw [hcov]
      dsimp only [K]
      simpa [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype] using hrest
    rw [← Finset.sum_coe_sort W (fun u ↦ μ (ifsCell F K u)), ← h1, hμK]
  let c : ℝ≥0∞ := ENNReal.ofReal (((Fintype.card Sigma : ℝ)⁻¹) ^ m)
  have hge : ∀ u ∈ W, c ≤ μ (ifsCell F K u) := fun u hu ↦ by
    have h1 := euclideanSelfSimilarMeasure_wordMap_image_ge hsim hsum u
    rwa [wordProd_rpow_similarityDim_const hr₀ hr₁ u, mem_wordsOfLengthFinset_iff.mp hu] at h1
  have hN_pos : (0 : ℝ) < Fintype.card Sigma := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_c : ∑ _u ∈ W, c = 1 := by
    rw [Finset.sum_const, card_wordsOfLengthFinset, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero m hN_pos.ne'), ENNReal.ofReal_one]
  have hcw_eq : μ (ifsCell F K w) = c := le_antisymm (by
    classical
    by_contra hlt; push Not at hlt
    have hrest_le : ∑ u ∈ W.erase w, c ≤ ∑ u ∈ W.erase w, μ (ifsCell F K u) :=
      Finset.sum_le_sum fun u hu ↦ hge u (Finset.mem_of_mem_erase hu)
    have hrest_ne_top : ∑ _u ∈ W.erase w, c ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top
        ((Finset.sum_le_sum_of_subset (Finset.erase_subset w W)).trans_eq hsum_c)
    have hstrict := ENNReal.add_lt_add_of_lt_of_le hrest_ne_top hlt hrest_le
    rw [Finset.add_sum_erase W (fun _ ↦ c) hw_mem, hsum_c,
      Finset.add_sum_erase W (fun u ↦ μ (ifsCell F K u)) hw_mem, hsum_cells] at hstrict
    exact lt_irrefl 1 hstrict) (hge w hw_mem)
  rw [Measure.real, hcw_eq, ENNReal.toReal_ofReal (by positivity)]

/-- **Section 6.1 Proposition under the Open Set
Condition**: on any self-similar attractor `K ⊆ ℝ^d` of a uniform-ratio contracting similarity
IFS satisfying `Dynamics.SatisfiesOSC F` with `1 ≤ Metric.ediam K`, there exist well-spaced sample
points achieving the oscillation and Hölder bounds against the uniform self-similar measure. -/
theorem exists_averaging_and_graphLaplacian_approx_of_euclideanOSC
    {Sigma : Type*} [Fintype Sigma] [Nonempty Sigma] {d : ℕ} {r₀ : ℝ}
    {F : Sigma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : Sigma, IsContractingSimilarity r₀ (F i))
    (hosc : SatisfiesOSC F)
    (hdiam : 1 ≤ Metric.ediam
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))))
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    let K : Set (EuclideanSpace ℝ (Fin d)) :=
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d)))
    let μ : Measure (EuclideanSpace ℝ (Fin d)) :=
      euclideanSelfSimilarMeasure F (fun _ ↦ r₀) (similarityDim (fun _ : Sigma ↦ r₀))
    ∃ (N : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
      (S : EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ K, x ∈ N x) ∧ (∀ x ∈ K, N x ⊆ Metric.ball x ε) ∧
      (∀ x, Metric.ediam (N x) ≤ ENNReal.ofReal ε) ∧
      (∀ x, 0 < μ (N x) ∧ μ (N x) < ⊤) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin n), S x j ∈ K) ∧
      (∀ x ∈ K, ∀ j : Fin n, dist x (S x j) < ε) ∧
      (∀ x, Function.Injective (S x)) ∧
      (∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        x ∈ K → IntegrableOn f (N x) μ →
        BddAbove {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|} →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          sSup {r : ℝ | ∃ a ∈ K, ∃ b ∈ K, dist a b < ε / n ∧ r = |f a - f b|}) ∧
      (∀ (f : EuclideanSpace ℝ (Fin d) → ℝ) (C α : ℝ) (x : EuclideanSpace ℝ (Fin d)),
        x ∈ K → 0 ≤ C → 0 ≤ α → IntegrableOn f (N x) μ →
        (∀ a ∈ K, ∀ b ∈ K, |f a - f b| ≤ C * dist a b ^ α) →
        |averagingLaplacianSet μ N f x - ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          C * (ε / n) ^ α) :=
  exists_averaging_and_graphLaplacian_approx_of_disjointCells
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim)
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).continuous
    (isCodingMap_euclideanCodingMap hsim)
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
    hdiam (isProbabilityMeasure_euclideanSelfSimilarMeasure_uniform hsim)
    (euclideanSelfSimilarMeasure_attractor_compl hsim _)
    (euclideanSelfSimilarMeasure_ifsCell_of_satisfiesOSC hsim hosc)
    (fun _ _ hlen hne ↦
      euclideanSelfSimilarMeasure_ifsCell_inter_eq_zero_of_satisfiesOSC hsim hosc hlen hne)
    hε hn

/-- **Section 6.2 random graph Laplacian spectral convergence under the Open Set Condition**:
for i.i.d. samples from the uniform Euclidean self-similar measure of a contracting similarity
IFS satisfying `Dynamics.SatisfiesOSC F`, the ordered eigenvalues of `cellUnnormGraphLapMatrix` and
`cellNormGraphLapMatrix` converge almost surely to `0` (multiplicity `|Sigma|^m`) and `-1`. -/
theorem tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae_of_euclideanOSC
    {Sigma : Type*} [Fintype Sigma] [Nonempty Sigma] {d : ℕ} {r₀ : ℝ}
    {F : Sigma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : Sigma, IsContractingSimilarity r₀ (F i))
    (hosc : SatisfiesOSC F)
    (hindep : iIndepFun Y P)
    (hY_law : ∀ j : ℕ, HasLaw (Y j)
      (euclideanSelfSimilarMeasure F (fun _ ↦ r₀) (similarityDim (fun _ : Sigma ↦ r₀))) P)
    (m : ℕ) :
    ∀ᵐ ω ∂P,
      let K : Set (EuclideanSpace ℝ (Fin d)) :=
        ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d)))
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        let S : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ Y j.1 ω
        let hLu := isHermitian_cellUnnormGraphLapMatrix F K m S
        (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < Fintype.card Sigma ^ m →
          hLu.eigenvalues₀ k = 0) ∧
        (∀ k : Fin (Fintype.card (Fin n)), Fintype.card Sigma ^ m ≤ (k : ℕ) →
          |hLu.eigenvalues₀ k - (-1)| < ε)) ∧
      (∀ᶠ n : ℕ in atTop,
        let S : Fin n → EuclideanSpace ℝ (Fin d) := fun j ↦ Y j.1 ω
        let hLn := isHermitian_cellNormGraphLapMatrix F K m S
        ∀ k : Fin (Fintype.card (Fin n)),
          hLn.eigenvalues₀ k = if (k : ℕ) < Fintype.card Sigma ^ m then 0 else -1) :=
  tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae_of_disjointCells
    (isProbabilityMeasure_euclideanSelfSimilarMeasure_uniform hsim)
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).continuous
    (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
    (euclideanSelfSimilarMeasure_attractor_compl hsim _)
    (euclideanSelfSimilarMeasure_ifsCell_of_satisfiesOSC hsim hosc)
    (fun _ _ hlen hne ↦
      euclideanSelfSimilarMeasure_ifsCell_inter_eq_zero_of_satisfiesOSC hsim hosc hlen hne)
    hindep hY_law m

end EuclideanOSCFractals

/-! ### 2. Sierpiński Carpet (Non-P.C.F. Self-Similar Fractal) -/

section SierpinskiCarpet

open Dynamics MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology ENNReal NNReal

/-- The 8-element index alphabet `{p : Fin 3 × Fin 3 // p ≠ (1, 1)}` of the Sierpiński carpet. -/
abbrev SierpinskiCarpetIndex := {p : Fin 3 × Fin 3 // p ≠ (1, 1)}

local instance instNonemptySierpinskiCarpetIndex : Nonempty SierpinskiCarpetIndex :=
  ⟨⟨(0, 0), by decide⟩⟩

/-- The 8 contracting similarity maps `φ_p(x) = (1/3) x + (p.1/3, p.2/3)` of the Sierpiński
carpet on `ℝ²`. -/
def sierpinskiCarpetIFS (i : SierpinskiCarpetIndex) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (3 : ℝ)⁻¹ • x + WithLp.toLp 2 fun k : Fin 2 ↦
    if k = 0 then ((i.1.1 : ℕ) : ℝ) / 3 else ((i.1.2 : ℕ) : ℝ) / 3

lemma sierpinskiCarpetIFS_def (i : SierpinskiCarpetIndex) (x : EuclideanSpace ℝ (Fin 2)) :
    sierpinskiCarpetIFS i x =
      (3 : ℝ)⁻¹ • x + WithLp.toLp 2 fun k : Fin 2 ↦
        if k = 0 then ((i.1.1 : ℕ) : ℝ) / 3 else ((i.1.2 : ℕ) : ℝ) / 3 := rfl

@[simp, grind =]
lemma sierpinskiCarpetIFS_apply (i : SierpinskiCarpetIndex) (x : EuclideanSpace ℝ (Fin 2))
    (k : Fin 2) :
    sierpinskiCarpetIFS i x k =
      (3 : ℝ)⁻¹ * x k + if k = 0 then ((i.1.1 : ℕ) : ℝ) / 3 else ((i.1.2 : ℕ) : ℝ) / 3 := rfl

/-- Each branch of `sierpinskiCarpetIFS` is a contracting similarity of ratio `1 / 3`. -/
theorem isContractingSimilarity_sierpinskiCarpetIFS (i : SierpinskiCarpetIndex) :
    IsContractingSimilarity ((3 : ℝ)⁻¹) (sierpinskiCarpetIFS i) := by
  rw [isContractingSimilarity_iff_exists_linearIsometryEquiv]
  exact ⟨by norm_num, by norm_num, LinearIsometryEquiv.refl ℝ _, _, fun _ ↦ rfl⟩

/-- The Sierpiński carpet `SC ⊆ ℝ²`, the compact attractor of `sierpinskiCarpetIFS`. -/
def sierpinskiCarpet : Set (EuclideanSpace ℝ (Fin 2)) :=
  ((isHyperbolicIFSWith_of_isContractingSimilarity
      isContractingSimilarity_sierpinskiCarpetIFS).attractor :
    Set (EuclideanSpace ℝ (Fin 2)))

lemma sierpinskiCarpet_def :
    sierpinskiCarpet =
      ((isHyperbolicIFSWith_of_isContractingSimilarity
          isContractingSimilarity_sierpinskiCarpetIFS).attractor :
        Set (EuclideanSpace ℝ (Fin 2))) := rfl

/-- Uniform self-similar measure on the Sierpiński carpet at its similarity dimension. -/
def sierpinskiCarpetMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  euclideanSelfSimilarMeasure sierpinskiCarpetIFS (fun _ ↦ (3 : ℝ)⁻¹)
    (similarityDim (fun _ : SierpinskiCarpetIndex ↦ (3 : ℝ)⁻¹))

lemma sierpinskiCarpetMeasure_def :
    sierpinskiCarpetMeasure =
      euclideanSelfSimilarMeasure sierpinskiCarpetIFS (fun _ ↦ (3 : ℝ)⁻¹)
        (similarityDim (fun _ : SierpinskiCarpetIndex ↦ (3 : ℝ)⁻¹)) := rfl

/-- `sierpinskiCarpetIFS` satisfies the Open Set Condition on `ℝ²`, witnessed by the open unit
square `(0, 1)²`. -/
theorem satisfiesOSC_sierpinskiCarpetIFS : SatisfiesOSC sierpinskiCarpetIFS := by
  rw [satisfiesOSC_iff_exists_isOpen_nonempty isContractingSimilarity_sierpinskiCarpetIFS]
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k : Fin 2, 0 < x k ∧ x k < 1}
  have hU_open : IsOpen U := by
    rw [show U = ⋂ k : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x k) ⁻¹' Ioo (0 : ℝ) 1 by
      ext x; simp [U]]
    exact isOpen_iInter_of_finite fun k ↦ isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ k)
  refine ⟨U, hU_open, ⟨!₂[1 / 2, 1 / 2], fun k ↦ by fin_cases k <;> simp <;> norm_num⟩,
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ k
    obtain ⟨hx0, hx1⟩ := hx k; rw [sierpinskiCarpetIFS_apply]; split_ifs
    · have ha0 : (0 : ℝ) ≤ (i.1.1 : ℕ) := Nat.cast_nonneg _
      have ha2 : ((i.1.1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.1.1.isLt
      exact ⟨by linarith, by linarith⟩
    · have hb0 : (0 : ℝ) ≤ (i.1.2 : ℕ) := Nat.cast_nonneg _
      have hb2 : ((i.1.2 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.1.2.isLt
      exact ⟨by linarith, by linarith⟩
  · dsimp only; rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hfin3 : ∀ (a b : Fin 3) (u v : ℝ), 0 < u → u < 1 → 0 < v → v < 1 →
        (3 : ℝ)⁻¹ * u + (a : ℕ) / 3 = (3 : ℝ)⁻¹ * v + (b : ℕ) / 3 → a = b := by
      intro a b u v hu0 hu1 hv0 hv1 heq
      have hdiff : ((a : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
        by_contra hne
        have hne' : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hne (by exact_mod_cast h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have hle : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · have hle : ((b : ℕ) : ℝ) + 1 ≤ ((a : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      exact Fin.ext (Nat.cast_injective hdiff)
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hxy
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hxy
    simp only [sierpinskiCarpetIFS_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h0 h1
    exact hij (Subtype.ext (Prod.ext (hfin3 _ _ _ _ (hx 0).1 (hx 0).2 (hy 0).1 (hy 0).2 h0.symm)
      (hfin3 _ _ _ _ (hx 1).1 (hx 1).2 (hy 1).1 (hy 1).2 h1.symm)))

private lemma wordMap_sierpinskiCarpetIFS_affine (w : Word SierpinskiCarpetIndex)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wordMap sierpinskiCarpetIFS w x =
      ((3 : ℝ)⁻¹ ^ w.length) • x + wordMap sierpinskiCarpetIFS w 0 := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [wordMap_cons, Function.comp_apply, ih]; ext k
    simp only [Function.comp_apply, sierpinskiCarpetIFS_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, List.length_cons, pow_succ']; ring

private lemma euclideanCodingMap_sierpinskiCarpetIFS_coord
    (ω : ℕ → SierpinskiCarpetIndex) (k : Fin 2) :
    euclideanCodingMap sierpinskiCarpetIFS ω k =
      ∑' n : ℕ, (3 : ℝ)⁻¹ ^ n *
        if k = 0 then ((ω n).1.1.val : ℝ) / 3 else ((ω n).1.2.val : ℝ) / 3 := by
  let f : ℕ → ℝ := fun n ↦ (3 : ℝ)⁻¹ ^ n *
    if k = 0 then ((ω n).1.1.val : ℝ) / 3 else ((ω n).1.2.val : ℝ) / 3
  have hsum : Summable f :=
    Summable.of_nonneg_of_le (fun n ↦ by dsimp [f]; split_ifs <;> positivity)
    (fun n ↦ mul_le_mul_of_nonneg_left (by
      split_ifs
      · have hle : ((ω n).1.1.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (ω n).1.1.isLt
        linarith
      · have hle : ((ω n).1.2.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ (ω n).1.2.isLt
        linarith) (by positivity))
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 : ℝ)⁻¹ < 1)).mul_right 1)
  have hpart : ∀ n : ℕ,
      wordMap sierpinskiCarpetIFS (seqRestrict ω n) 0 k = ∑ j ∈ Finset.range n, f j := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton,
        wordMap_sierpinskiCarpetIFS_affine, length_seqRestrict, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, ih, Finset.sum_range_succ, add_comm]
      simp [f, sierpinskiCarpetIFS_apply]
  have ht_eval := (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto _ |>.comp
    (tendsto_wordMap_zero_euclideanCodingMap isContractingSimilarity_sierpinskiCarpetIFS ω)
  rw [show ((EuclideanSpace.proj (𝕜 := ℝ) k) ∘
      fun n : ℕ ↦ wordMap sierpinskiCarpetIFS (seqRestrict ω n) 0) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range n, f j from funext hpart] at ht_eval
  exact tendsto_nhds_unique ht_eval hsum.hasSum.tendsto_sum_nat

private lemma one_le_ediam_sierpinskiCarpet : 1 ≤ Metric.ediam sierpinskiCarpet := by
  let a₀ : SierpinskiCarpetIndex := ⟨(0, 0), by decide⟩
  let b₀ : SierpinskiCarpetIndex := ⟨(2, 0), by decide⟩
  have hp₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ sierpinskiCarpet := by
    rw [sierpinskiCarpet_def, ← range_euclideanCodingMap_eq_attractor
      isContractingSimilarity_sierpinskiCarpetIFS]
    refine ⟨fun _ ↦ a₀, ?_⟩; ext k; rw [euclideanCodingMap_sierpinskiCarpetIFS_coord]
    fin_cases k <;> simp [a₀]
  have hp₁ : (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ sierpinskiCarpet := by
    rw [sierpinskiCarpet_def, ← range_euclideanCodingMap_eq_attractor
      isContractingSimilarity_sierpinskiCarpetIFS]
    refine ⟨fun _ ↦ b₀, ?_⟩; ext k; rw [euclideanCodingMap_sierpinskiCarpetIFS_coord]
    fin_cases k
    · simp only [b₀, Fin.zero_eta, ↓reduceIte, Fin.val_two, Nat.cast_ofNat, Matrix.cons_val_zero]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    · simp [b₀]
  have hcomp : IsCompact sierpinskiCarpet := (isHyperbolicIFSWith_of_isContractingSimilarity
    isContractingSimilarity_sierpinskiCarpetIFS).attractor.isCompact
  have hdist1 : dist (0 : EuclideanSpace ℝ (Fin 2)) !₂[1, 0] = 1 := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; simp
  rw [← ENNReal.ofReal_toReal hcomp.isBounded.ediam_ne_top, ← Metric.diam]
  exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
    (hdist1 ▸ Metric.dist_le_diam_of_mem hcomp.isBounded hp₀ hp₁)

/-- The Sierpiński carpet is **not** post-critically finite: for every coding map `π`, its
boundary `ifsBoundary sierpinskiCarpetIFS sierpinskiCarpet π` contains the infinite sequence
`x_n = (1, 2 * (1 / 3) ^ (n + 1))`. -/
theorem not_isPcfIFS_sierpinskiCarpetIFS :
    ¬ ∃ (r : ℝ≥0) (π : (ℕ → SierpinskiCarpetIndex) → EuclideanSpace ℝ (Fin 2)),
      IsPcfIFS r sierpinskiCarpetIFS sierpinskiCarpet π := by
  rintro ⟨r, π, hpcf⟩
  have hπ_eq : π = euclideanCodingMap sierpinskiCarpetIFS := hpcf.isCodingMap.eq_of_isCodingMap
    (isCodingMap_euclideanCodingMap isContractingSimilarity_sierpinskiCarpetIFS)
  let a₀ : SierpinskiCarpetIndex := ⟨(0, 0), by decide⟩
  let a₂ : SierpinskiCarpetIndex := ⟨(0, 2), by decide⟩
  let b₀ : SierpinskiCarpetIndex := ⟨(2, 0), by decide⟩
  let b₂ : SierpinskiCarpetIndex := ⟨(2, 2), by decide⟩
  let i₀ : SierpinskiCarpetIndex := ⟨(1, 0), by decide⟩
  let j₀ : SierpinskiCarpetIndex := ⟨(2, 0), by decide⟩
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦ !₂[1, 2 * (1 / 3 : ℝ) ^ (n + 1)]
  have hx_inj : Function.Injective x := fun m n hmn ↦ by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hmn
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    have hpow : (1 / 3 : ℝ) ^ (m + 1) = (1 / 3 : ℝ) ^ (n + 1) := by linarith
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (Nat.add_lt_add_right hlt 1)).ne' hpow
    · exact (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
        (Nat.add_lt_add_right hgt 1)).ne hpow
  have hx_mem : ∀ n : ℕ, x n ∈ ifsBoundary sierpinskiCarpetIFS sierpinskiCarpet π := fun n ↦ by
    let ω : ℕ → SierpinskiCarpetIndex := fun k ↦ if k = n then b₂ else b₀
    let ω' : ℕ → SierpinskiCarpetIndex := fun k ↦ if k = n then a₂ else a₀
    have hω_val : euclideanCodingMap sierpinskiCarpetIFS ω = x n := by
      ext k; rw [euclideanCodingMap_sierpinskiCarpetIFS_coord]; fin_cases k <;> dsimp only
      · simp only [Fin.zero_eta, ↓reduceIte]
        rw [show (fun m : ℕ ↦ (3 : ℝ)⁻¹ ^ m * (((ω m).1.1.val : ℝ) / 3)) =
            fun m : ℕ ↦ (3 : ℝ)⁻¹ ^ m * (2 / 3 : ℝ) from
          funext fun m ↦ by dsimp [ω]; split_ifs <;> simp [b₀, b₂], tsum_mul_right,
          tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        simp [x]; norm_num
      · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [show (fun m : ℕ ↦ (3 : ℝ)⁻¹ ^ m * (((ω m).1.2.val : ℝ) / 3)) =
            fun m : ℕ ↦ if m = n then (3 : ℝ)⁻¹ ^ n * (2 / 3 : ℝ) else 0 from
          funext fun m ↦ by dsimp [ω]; split_ifs with hmn <;> simp [hmn, b₀, b₂],
          tsum_ite_eq]
        simp [x, pow_succ']; ring
    have hω'_val : euclideanCodingMap sierpinskiCarpetIFS ω' =
        !₂[0, 2 * (1 / 3 : ℝ) ^ (n + 1)] := by
      ext k; rw [euclideanCodingMap_sierpinskiCarpetIFS_coord]; fin_cases k <;> dsimp only
      · simp only [Fin.zero_eta, ↓reduceIte]
        rw [show (fun m : ℕ ↦ (3 : ℝ)⁻¹ ^ m * (((ω' m).1.1.val : ℝ) / 3)) = fun _ ↦ 0 from
          funext fun m ↦ by dsimp [ω']; split_ifs <;> simp [a₀, a₂], tsum_zero]
        simp
      · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
        rw [show (fun m : ℕ ↦ (3 : ℝ)⁻¹ ^ m * (((ω' m).1.2.val : ℝ) / 3)) =
            fun m : ℕ ↦ if m = n then (3 : ℝ)⁻¹ ^ n * (2 / 3 : ℝ) else 0 from
          funext fun m ↦ by dsimp [ω']; split_ifs with hmn <;> simp [hmn, a₀, a₂],
          tsum_ite_eq]
        simp [pow_succ']; ring
    have hcrit : seqPrepend i₀ ω ∈ criticalSet sierpinskiCarpetIFS sierpinskiCarpet π := by
      rw [mem_criticalSet_iff, hπ_eq, euclideanCodingMap_seqPrepend
        isContractingSimilarity_sierpinskiCarpetIFS, mem_criticalOverlap_iff]
      refine ⟨i₀, j₀, by decide,
        ⟨x n, hω_val ▸ hπ_eq ▸ hpcf.isCodingMap.mem_attractor ω,
          congrArg (sierpinskiCarpetIFS i₀) hω_val.symm⟩,
        ⟨!₂[0, 2 * (1 / 3 : ℝ) ^ (n + 1)],
          hω'_val ▸ hπ_eq ▸ hpcf.isCodingMap.mem_attractor ω', ?_⟩⟩
      rw [hω_val]
      ext k; fin_cases k <;> simp [sierpinskiCarpetIFS_apply, i₀, j₀, x]; norm_num
    exact ⟨ω, mem_postCriticalSet_iff.mpr ⟨0, seqPrepend i₀ ω, hcrit, rfl⟩,
      by rw [hπ_eq, hω_val]⟩
  exact (Set.infinite_range_of_injective hx_inj)
    (hpcf.finite_ifsBoundary.subset (Set.range_subset_iff.mpr hx_mem))

/-- **Section 6.1 well-spaced cell approximation on the Sierpiński carpet**: for every `ε > 0`
and `n ≥ 1`, there exist cell-union neighborhoods `N` and injective sample maps `S` on
`sierpinskiCarpet` achieving the oscillation and Hölder bounds against `sierpinskiCarpetMeasure`. -/
theorem exists_averaging_and_graphLaplacian_approx_sierpinskiCarpet
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ (N : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (S : EuclideanSpace ℝ (Fin 2) → Fin n → EuclideanSpace ℝ (Fin 2)),
      (∀ x ∈ sierpinskiCarpet, x ∈ N x) ∧
      (∀ x ∈ sierpinskiCarpet, N x ⊆ Metric.ball x ε) ∧
      (∀ x, Metric.ediam (N x) ≤ ENNReal.ofReal ε) ∧
      (∀ x, 0 < sierpinskiCarpetMeasure (N x) ∧ sierpinskiCarpetMeasure (N x) < ⊤) ∧
      (∀ (x : EuclideanSpace ℝ (Fin 2)) (j : Fin n), S x j ∈ sierpinskiCarpet) ∧
      (∀ x ∈ sierpinskiCarpet, ∀ j : Fin n, dist x (S x j) < ε) ∧
      (∀ x, Function.Injective (S x)) ∧
      (∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ sierpinskiCarpet → IntegrableOn f (N x) sierpinskiCarpetMeasure →
        BddAbove {r : ℝ | ∃ a ∈ sierpinskiCarpet, ∃ b ∈ sierpinskiCarpet,
          dist a b < ε / n ∧ r = |f a - f b|} →
        |averagingLaplacianSet sierpinskiCarpetMeasure N f x -
            ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤
          sSup {r : ℝ | ∃ a ∈ sierpinskiCarpet, ∃ b ∈ sierpinskiCarpet,
            dist a b < ε / n ∧ r = |f a - f b|}) ∧
      (∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (C α : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ sierpinskiCarpet → 0 ≤ C → 0 ≤ α → IntegrableOn f (N x) sierpinskiCarpetMeasure →
        (∀ a ∈ sierpinskiCarpet, ∀ b ∈ sierpinskiCarpet, |f a - f b| ≤ C * dist a b ^ α) →
        |averagingLaplacianSet sierpinskiCarpetMeasure N f x -
            ((n : ℝ)⁻¹ * ∑ j : Fin n, (f (S x j) - f x))| ≤ C * (ε / n) ^ α) := by
  have hdiam := one_le_ediam_sierpinskiCarpet
  rw [sierpinskiCarpet_def] at hdiam
  rw [sierpinskiCarpet_def, sierpinskiCarpetMeasure_def]
  exact exists_averaging_and_graphLaplacian_approx_of_euclideanOSC
    isContractingSimilarity_sierpinskiCarpetIFS satisfiesOSC_sierpinskiCarpetIFS
    hdiam hε hn

/-- **Section 6.2 random graph Laplacian spectral convergence on the Sierpiński carpet**:
for i.i.d. samples from `sierpinskiCarpetMeasure`, the ordered eigenvalues of
`cellUnnormGraphLapMatrix` and `cellNormGraphLapMatrix` converge almost surely to `0`
(multiplicity `8^m`) and `-1`. -/
theorem tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae_sierpinskiCarpet
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hindep : iIndepFun Y P)
    (hY_law : ∀ j : ℕ, HasLaw (Y j) sierpinskiCarpetMeasure P)
    (m : ℕ) :
    ∀ᵐ ω ∂P,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        let S : Fin n → EuclideanSpace ℝ (Fin 2) := fun j ↦ Y j.1 ω
        let hLu := isHermitian_cellUnnormGraphLapMatrix sierpinskiCarpetIFS sierpinskiCarpet m S
        (∀ k : Fin (Fintype.card (Fin n)), (k : ℕ) < Fintype.card SierpinskiCarpetIndex ^ m →
          hLu.eigenvalues₀ k = 0) ∧
        (∀ k : Fin (Fintype.card (Fin n)), Fintype.card SierpinskiCarpetIndex ^ m ≤ (k : ℕ) →
          |hLu.eigenvalues₀ k - (-1)| < ε)) ∧
      (∀ᶠ n : ℕ in atTop,
        let S : Fin n → EuclideanSpace ℝ (Fin 2) := fun j ↦ Y j.1 ω
        let hLn := isHermitian_cellNormGraphLapMatrix sierpinskiCarpetIFS sierpinskiCarpet m S
        ∀ k : Fin (Fintype.card (Fin n)),
          hLn.eigenvalues₀ k =
            if (k : ℕ) < Fintype.card SierpinskiCarpetIndex ^ m then 0 else -1) := by
  rw [sierpinskiCarpet_def]
  rw [sierpinskiCarpetMeasure_def] at hY_law
  exact tendsto_eigenvalues₀_cellRandomGraphLaplacian_ae_of_euclideanOSC
    isContractingSimilarity_sierpinskiCarpetIFS satisfiesOSC_sierpinskiCarpetIFS
    hindep hY_law m

end SierpinskiCarpet

end Papers.arxiv_2406_19510

end
