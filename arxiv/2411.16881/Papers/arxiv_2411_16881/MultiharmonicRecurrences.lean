module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Axinn, Calvin Osborne, Kasso A.
   Okoudjou, Olivia Rigatti, Helen Shi, "Orthogonal Polynomials on Bubble-Diamond Fractals",
   arXiv:2411.16881v1, https://arxiv.org/abs/2411.16881. Copyright (c) 2025 Elena Axinn, Calvin
   Osborne, Kasso A. Okoudjou, Olivia Rigatti, Helen Shi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16881.Multiharmonic

/-!
# Reflection Symmetry and Inner-Product Recurrence (`Theorem prop:recinner`)

This module formalizes the reflection symmetry of the multiharmonic basis $\{f_{jk}\}$ and
Theorem `prop:recinner` (`\eqref{recajbj}`) in Section 3.1 of Axinn, Osborne, Okoudjou, Rigatti,
and Shi (`arXiv:2411.16881`), establishing the coupled recurrence for the basis inner products
$a_j = I(j1, 01)$ and $b_j = I(j1, 02)$:
$$\frac{(b+2)^{j+1}(2b+1)^{j+1}}{b^j} a_j = \nu_1 a_j + \nu_2 b_j +
  (b+1) \sum_{\ell=0}^{j-1} \left(\frac{(b+2)(2b+1)}{b}\right)^{2(j-\ell)}
    (a_\ell + b_\ell)\bigl((b+1) p_{j-\ell} + b q_{j-\ell}\bigr),$$
$$\frac{(b+2)^{j+1}(2b+1)^{j+1}}{b^j} b_j = \upsilon_1 a_j + \upsilon_2 b_j +
  (b+1) \sum_{\ell=0}^{j-1} \left(\frac{(b+2)(2b+1)}{b}\right)^{2(j-\ell)}
    (a_\ell + b_\ell)\bigl(b p_{j-\ell} + (b+1) q_{j-\ell}\bigr).$$
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-! ### Reflection Symmetry of the Multiharmonic Basis and Inner Products -/

theorem energyForm_reflectStar {b : ℕ} (hb : 1 ≤ b) (f g : BDVertexStar b → ℝ) :
    energyForm b (f ∘ reflectStar b) (g ∘ reflectStar b) = energyForm b f g := by
  rw [energyForm_def, energyForm_def]
  have h1 : (f ∘ reflectStar b) + (g ∘ reflectStar b) = (f + g) ∘ reflectStar b := rfl
  have h2 : (f ∘ reflectStar b) - (g ∘ reflectStar b) = (f - g) ∘ reflectStar b := rfl
  rw [h1, h2, graphEnergy_reflectStar hb, graphEnergy_reflectStar hb]

theorem integral_comp_reflectFractal {b : ℕ} (hb : 1 ≤ b)
    {φ : BubbleDiamondFractal b → ℝ} (hφ : Continuous φ) :
    ∫ x, φ (reflectFractal b x) ∂(selfSimilarMeasure b) =
      ∫ x, φ x ∂(selfSimilarMeasure b) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) :=
    isProbabilityMeasure_selfSimilarMeasure hb
  have hmeas : ∫ x, φ x ∂(selfSimilarMeasure b) =
      ∫ x, φ x ∂(Measure.map (reflectFractal b) (selfSimilarMeasure b)) := by
    rw [selfSimilarMeasure_map_reflect hb]
  rw [hmeas, integral_map (reflectFractal_isometry hb).continuous.measurable.aemeasurable
    hφ.aestronglyMeasurable]

theorem greenOperator_reflect {b : ℕ} (hb : 1 ≤ b)
    {f : BubbleDiamondFractal b → ℝ} (hf : Continuous f) (p : BubbleDiamondFractal b) :
    greenOperator b f (reflectFractal b p) =
      greenOperator b (fun x ↦ f (reflectFractal b x)) p := by
  have hf_ref : Continuous (fun x ↦ f (reflectFractal b x)) :=
    hf.comp (reflectFractal_isometry hb).continuous
  have hfe_ref : ∀ {v : BDVertexStar b → ℝ},
      HasFiniteEnergy b v → HasFiniteEnergy b (v ∘ reflectStar b) := by
    intro v ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    have h1 := hM (Set.mem_range_self ℓ)
    rw [energySeq_def] at h1 ⊢
    change graphEnergyLevel b ℓ ((fun w ↦ v (toVertexStar b ℓ w)) ∘ reflectVertex b ℓ) ≤ M
    rw [graphEnergyLevel_reflectVertex hb ℓ]
    exact h1
  have hsolve1 := dirichlet_solver hb hf
  have hsolve2 := dirichlet_solver hb hf_ref
  have hu_lap : HasWeakLaplacian b (fun x ↦ greenOperator b f (reflectFractal b x))
      (fun x ↦ f (reflectFractal b x)) := by
    refine ⟨⟨(continuous_greenOperator hb hf).comp (reflectFractal_isometry hb).continuous, ?_⟩,
      hf_ref, fun g hg hq1 hq2 ↦ ?_⟩
    · have hres : restrictStar (fun x ↦ greenOperator b f (reflectFractal b x)) =
          restrictStar (greenOperator b f) ∘ reflectStar b := by
        ext q
        rw [restrictStar_def, restrictStar_def]
        dsimp only [Function.comp_apply]
        rw [reflectFractal_coe hb]
      rw [hres]
      exact hfe_ref hsolve1.1.1.2
    · have hg'_dom : InEnergyDom b (fun x ↦ g (reflectFractal b x)) := by
        refine ⟨hg.1.comp (reflectFractal_isometry hb).continuous, ?_⟩
        have hres : restrictStar (fun x ↦ g (reflectFractal b x)) =
            restrictStar g ∘ reflectStar b := by
          ext q
          rw [restrictStar_def, restrictStar_def]
          dsimp only [Function.comp_apply]
          rw [reflectFractal_coe hb]
        rw [hres]
        exact hfe_ref hg.2
      have hq2' : reflectFractal b (q2Fractal b) = q1Fractal b := by
        rw [← reflectFractal_q1 hb, reflectFractal_involutive hb]
      have hg'_q1 : g (reflectFractal b (q1Fractal b)) = 0 :=
        (congrArg g (reflectFractal_q1 hb)).trans hq2
      have hg'_q2 : g (reflectFractal b (q2Fractal b)) = 0 :=
        (congrArg g hq2').trans hq1
      have hpair := hsolve1.1.2.2 (fun x ↦ g (reflectFractal b x)) hg'_dom hg'_q1 hg'_q2
      have hres_u : restrictStar (fun x ↦ greenOperator b f (reflectFractal b x)) =
          restrictStar (greenOperator b f) ∘ reflectStar b := by
        ext q; rw [restrictStar_def, restrictStar_def]; dsimp only [Function.comp_apply]
        rw [reflectFractal_coe hb]
      have hres_g : restrictStar (fun x ↦ g (reflectFractal b x)) =
          restrictStar g ∘ reflectStar b := by
        ext q; rw [restrictStar_def, restrictStar_def]; dsimp only [Function.comp_apply]
        rw [reflectFractal_coe hb]
      have he_eq : energyForm b (restrictStar (fun x ↦ greenOperator b f (reflectFractal b x)))
            (restrictStar g) =
          energyForm b (restrictStar (greenOperator b f))
            (restrictStar (fun x ↦ g (reflectFractal b x))) := by
        rw [hres_u, hres_g]
        have hg_inv : restrictStar g = (restrictStar g ∘ reflectStar b) ∘ reflectStar b := by
          ext q; dsimp only [Function.comp_apply]; rw [reflectStar_involutive b]
        conv_lhs => rw [hg_inv]
        exact energyForm_reflectStar hb (restrictStar (greenOperator b f))
          (restrictStar g ∘ reflectStar b)
      have hint_eq :
          (∫ p, f p * (fun x ↦ g (reflectFractal b x)) p ∂(selfSimilarMeasure b)) =
          (∫ p, (fun x ↦ f (reflectFractal b x)) p * g p ∂(selfSimilarMeasure b)) := by
        have h1 : (fun p ↦ f p * (fun x ↦ g (reflectFractal b x)) p) =
            fun p ↦ (fun x ↦ f (reflectFractal b x) * g x) (reflectFractal b p) := by
          ext x; dsimp only; rw [reflectFractal_involutive hb]
        have h2 : (fun p ↦ (fun x ↦ f (reflectFractal b x)) p * g p) =
            fun x ↦ f (reflectFractal b x) * g x := rfl
        rw [h1, h2]
        exact integral_comp_reflectFractal hb
          ((hf.comp (reflectFractal_isometry hb).continuous).mul hg.1)
      exact he_eq.trans (hpair.trans (congrArg Neg.neg hint_eq))
  have hu_q1 : greenOperator b f (reflectFractal b (q1Fractal b)) = 0 :=
    (congrArg (greenOperator b f) (reflectFractal_q1 hb)).trans (greenOperator_q2 hb f)
  have hu_q2 : greenOperator b f (reflectFractal b (q2Fractal b)) = 0 := by
    have hq2' : reflectFractal b (q2Fractal b) = q1Fractal b := by
      rw [← reflectFractal_q1 hb, reflectFractal_involutive hb]
    exact (congrArg (greenOperator b f) hq2').trans (greenOperator_q1 hb f)
  have heq : (fun x ↦ greenOperator b f (reflectFractal b x)) =
      greenOperator b (fun x ↦ f (reflectFractal b x)) :=
    dirichlet_unique hb hu_lap hsolve2.1
      (hu_q1.trans (greenOperator_q1 hb _).symm)
      (hu_q2.trans (greenOperator_q2 hb _).symm)
  exact congrFun heq p

/-- Reflection symmetry of the multiharmonic basis: $f_{j,0}(\sigma p) = f_{j,1}(p)$ and
$f_{j,1}(\sigma p) = f_{j,0}(p)$. -/
theorem multiharmonicBasis_reflect {b : ℕ} (hb : 1 ≤ b) :
    (j : ℕ) → (k : Fin 2) → (p : BubbleDiamondFractal b) →
      multiharmonicBasis b j k (reflectFractal b p) =
        multiharmonicBasis b j (if k = 0 then 1 else 0) p
  | 0, ⟨0, _⟩, p => (harmonicBasis02_eq_reflect hb p).symm
  | 0, ⟨1, _⟩, p => by
      change harmonicBasis02 b (reflectFractal b p) = harmonicBasis01 b p
      rw [harmonicBasis02_eq_reflect hb, reflectFractal_involutive hb]
  | j + 1, k, p => by
      have ih_fun : (fun x ↦ multiharmonicBasis b j k (reflectFractal b x)) =
          multiharmonicBasis b j (if k = 0 then 1 else 0) :=
        funext (multiharmonicBasis_reflect hb j k)
      change greenOperator b (multiharmonicBasis b j k) (reflectFractal b p) =
        greenOperator b (multiharmonicBasis b j (if k = 0 then 1 else 0)) p
      rw [greenOperator_reflect hb (continuous_multiharmonicBasis hb j k) p, ih_fun]

/-- Reflection invariance of $I(jk, j'k')$: swapping boundary indices $0 \leftrightarrow 1$
simultaneously leaves the inner product unchanged. -/
theorem multiharmonicInner_swap {b : ℕ} (hb : 1 ≤ b) (j j' : ℕ) (k k' : Fin 2) :
    multiharmonicInner b j k j' k' =
      multiharmonicInner b j (if k = 0 then 1 else 0) j' (if k' = 0 then 1 else 0) := by
  have hcont : Continuous (fun p ↦ multiharmonicBasis b j k p * multiharmonicBasis b j' k' p) :=
    (continuous_multiharmonicBasis hb j k).mul (continuous_multiharmonicBasis hb j' k')
  rw [multiharmonicInner_def, multiharmonicInner_def, ← integral_comp_reflectFractal hb hcont]
  congr 1
  ext p
  rw [multiharmonicBasis_reflect hb j k p, multiharmonicBasis_reflect hb j' k' p]

theorem multiharmonicInner_diag_symm {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    multiharmonicInner b j 1 0 1 = polyInnerA b j := by
  rw [polyInnerA_def]
  exact (multiharmonicInner_swap hb j 0 0 0).symm

theorem multiharmonicInner_offdiag_symm {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    multiharmonicInner b j 1 0 0 = polyInnerB b j := by
  rw [polyInnerB_def]
  exact (multiharmonicInner_swap hb j 0 0 1).symm

/-- Junction values of $f_{\ell 2}$ relate to $p_\ell, q_\ell$ by reflection:
$(r/(b+2))^\ell f_{\ell 2}(p_1) = q_\ell$ and $(r/(b+2))^\ell f_{\ell 2}(p_2) = p_\ell$. -/
theorem polyCellQ_eq_basis1_p1 {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ) :
    (laplacianScale b) ^ ℓ *
      multiharmonicBasis b ℓ 1 (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) =
      polyCellQ b ℓ := by
  rw [polyCellQ_def]
  congr 1
  have href : (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) =
      reflectFractal b (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) := by
    rw [reflectFractal_coe hb, reflectStar_toVertexStar]
    congr 2
    change cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0) =
      reflectVertex b (0 + 1) (cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0))
    rw [reflectVertex_cellMap, reflectVertex_q1, reflectCell_right]
  rw [href, multiharmonicBasis_reflect hb ℓ 1]
  rfl

theorem polyCellP_eq_basis1_p2 {b : ℕ} (hb : 1 ≤ b) (ℓ : ℕ) :
    (laplacianScale b) ^ ℓ *
      multiharmonicBasis b ℓ 1 (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) =
      polyCellP b ℓ := by
  rw [polyCellP_def]
  congr 1
  have href : (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) =
      reflectFractal b (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) := by
    rw [reflectFractal_coe hb, reflectStar_toVertexStar]
    congr 2
    change cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0) =
      reflectVertex b (0 + 1) (cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0))
    rw [reflectVertex_cellMap, reflectVertex_q2, reflectCell_left]
  rw [href, multiharmonicBasis_reflect hb ℓ 1]
  rfl

/-! ### Self-Similar Inner-Product Expansion for $a_j$ and $b_j$ (`Theorem prop:recinner`) -/

/-- Recursive coefficient $\nu_1(b) = (2b^3 + 8b^2 + 7b + 2)/(2b + 1)$
in Theorem `prop:recinner`. -/
def recCoeffNu1 (b : ℕ) : ℝ :=
  (2 * (b : ℝ) ^ 3 + 8 * (b : ℝ) ^ 2 + 7 * (b : ℝ) + 2) / (2 * (b : ℝ) + 1)

theorem recCoeffNu1_def (b : ℕ) :
    recCoeffNu1 b = (2 * (b : ℝ) ^ 3 + 8 * (b : ℝ) ^ 2 + 7 * (b : ℝ) + 2) / (2 * (b : ℝ) + 1) :=
  rfl

/-- Recursive coefficient $\nu_2(b) = (2b^3 + 6b^2 + 6b + 2)/(2b + 1)$
in Theorem `prop:recinner`. -/
def recCoeffNu2 (b : ℕ) : ℝ :=
  (2 * (b : ℝ) ^ 3 + 6 * (b : ℝ) ^ 2 + 6 * (b : ℝ) + 2) / (2 * (b : ℝ) + 1)

theorem recCoeffNu2_def (b : ℕ) :
    recCoeffNu2 b = (2 * (b : ℝ) ^ 3 + 6 * (b : ℝ) ^ 2 + 6 * (b : ℝ) + 2) / (2 * (b : ℝ) + 1) :=
  rfl

/-- Recursive coefficient $\upsilon_1(b) = (2b^3 + 4b^2 + 2b)/(2b + 1)$
in Theorem `prop:recinner`. -/
def recCoeffUpsilon1 (b : ℕ) : ℝ :=
  (2 * (b : ℝ) ^ 3 + 4 * (b : ℝ) ^ 2 + 2 * (b : ℝ)) / (2 * (b : ℝ) + 1)

theorem recCoeffUpsilon1_def (b : ℕ) :
    recCoeffUpsilon1 b =
      (2 * (b : ℝ) ^ 3 + 4 * (b : ℝ) ^ 2 + 2 * (b : ℝ)) / (2 * (b : ℝ) + 1) :=
  rfl

/-- Recursive coefficient $\upsilon_2(b) = (2b^3 + 6b^2 + 3b)/(2b + 1)$
in Theorem `prop:recinner`. -/
def recCoeffUpsilon2 (b : ℕ) : ℝ :=
  (2 * (b : ℝ) ^ 3 + 6 * (b : ℝ) ^ 2 + 3 * (b : ℝ)) / (2 * (b : ℝ) + 1)

theorem recCoeffUpsilon2_def (b : ℕ) :
    recCoeffUpsilon2 b =
      (2 * (b : ℝ) ^ 3 + 6 * (b : ℝ) ^ 2 + 3 * (b : ℝ)) / (2 * (b : ℝ) + 1) :=
  rfl

theorem integral_add_bd {b : ℕ} {f g : BubbleDiamondFractal b → ℝ}
    (hf : Integrable f (selfSimilarMeasure b)) (hg : Integrable g (selfSimilarMeasure b)) :
    ∫ x, (f x + g x) ∂(selfSimilarMeasure b) =
      (∫ x, f x ∂(selfSimilarMeasure b)) + ∫ x, g x ∂(selfSimilarMeasure b) :=
  integral_add hf hg

private theorem integrable_finset_sum_bd {b : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BubbleDiamondFractal b → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (selfSimilarMeasure b)) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) (selfSimilarMeasure b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem integral_finset_sum_bd {b : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → BubbleDiamondFractal b → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) (selfSimilarMeasure b)) :
    ∫ x, (∑ i ∈ s, f i x) ∂(selfSimilarMeasure b) =
      ∑ i ∈ s, ∫ x, f i x ∂(selfSimilarMeasure b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add_bd (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_bd s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Self-similarity identity for $(b + 2)(2b + 1) I(j1, 0n)$ ($n \in \mathrm{Fin}\,2$, $j \ge 1$):
expands the inner product over the $b + 2$ cells using `multiharmonicBasis_cell_scaling`. -/
theorem polyInner_selfSimilar_expand {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (n : Fin 2) :
    ((b : ℝ) + 2) * (2 * (b : ℝ) + 1) * multiharmonicInner b j 0 0 n =
      (∑ ℓ ∈ Finset.range j,
        (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ)) *
          (if n = 0 then
            ((b : ℝ) + 1) * (polyInnerA b ℓ + polyInnerB b ℓ) *
              (((b : ℝ) + 1) * polyCellP b (j - ℓ) + (b : ℝ) * polyCellQ b (j - ℓ))
          else
            ((b : ℝ) + 1) * (polyInnerA b ℓ + polyInnerB b ℓ) *
              ((b : ℝ) * polyCellP b (j - ℓ) + ((b : ℝ) + 1) * polyCellQ b (j - ℓ)))) +
      (laplacianScale b) ^ j *
        (if n = 0 then recCoeffNu1 b * polyInnerA b j + recCoeffNu2 b * polyInnerB b j
         else recCoeffUpsilon1 b * polyInnerA b j + recCoeffUpsilon2 b * polyInnerB b j) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) :=
    isProbabilityMeasure_selfSimilarMeasure hb
  have h2b1_ne : (2 * (b : ℝ) + 1) ≠ 0 := by positivity
  have hb2_ne : ((b : ℝ) + 2) ≠ 0 := by positivity
  have hscale_ne : laplacianScale b ≠ 0 := by
    rw [laplacianScale_def, renormConst_def, measureWeight_def]
    positivity
  let φ : ContinuousMap (BubbleDiamondFractal b) ℝ :=
    ⟨fun p ↦ multiharmonicBasis b j 0 p * multiharmonicBasis b 0 n p,
      (continuous_multiharmonicBasis hb j 0).mul (continuous_multiharmonicBasis hb 0 n)⟩
  have hmeas : ((b : ℝ) + 2) * multiharmonicInner b j 0 0 n =
      ∑ i : Fin (b + 2), ∫ z, φ (fractalCellMap b i z) ∂(selfSimilarMeasure b) := by
    have hw := selfSimilarMeasure_word_integral hb φ 1
    rw [pow_one] at hw
    have hinner : multiharmonicInner b j 0 0 n = ∫ p, φ p ∂(selfSimilarMeasure b) := rfl
    rw [hinner, hw]
    have hsum_eq : (∑ w : Fin 1 → Fin (b + 2),
        ∫ z, φ (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b)) =
        ∑ i : Fin (b + 2), ∫ z, φ (fractalCellMap b i z) ∂(selfSimilarMeasure b) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (b + 2))) _ _ fun w ↦ ?_
      have hlist : List.ofFn w = [w 0] := by simp
      rw [fractalCellMap_def, hlist]
      rfl
    rw [hsum_eq]
    field_simp [hb2_ne]
  have hcell : ∀ i : Fin (b + 2),
      ∫ z, φ (fractalCellMap b i z) ∂(selfSimilarMeasure b) =
        ∑ ℓ ∈ Finset.range (j + 1),
          (laplacianScale b) ^ ℓ *
            ((multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q1Fractal b)) +
              multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q2Fractal b))) *
              polyInnerA b ℓ +
             (multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q2Fractal b)) +
              multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q1Fractal b))) *
              polyInnerB b ℓ) := by
    intro i
    have hsc1 := multiharmonicBasis_cell_scaling hb i j 0
    have hsc2 := multiharmonicBasis_cell_scaling hb i 0 n
    rw [Finset.sum_range_one] at hsc2
    simp only [pow_zero, one_mul, Nat.sub_zero] at hsc2
    have hfun : (fun z ↦ φ (fractalCellMap b i z)) = fun z ↦
        ∑ ℓ ∈ Finset.range (j + 1),
          (laplacianScale b) ^ ℓ *
            ((multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q1Fractal b))) *
              (multiharmonicBasis b ℓ 0 z * multiharmonicBasis b 0 0 z) +
             (multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q2Fractal b))) *
              (multiharmonicBasis b ℓ 0 z * multiharmonicBasis b 0 1 z) +
             (multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q1Fractal b))) *
              (multiharmonicBasis b ℓ 1 z * multiharmonicBasis b 0 0 z) +
             (multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q2Fractal b))) *
              (multiharmonicBasis b ℓ 1 z * multiharmonicBasis b 0 1 z)) := by
      ext z
      dsimp only [φ, ContinuousMap.coe_mk]
      have hz1 := congrFun hsc1 z
      have hz2 := congrFun hsc2 z
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz1 hz2
      rw [hz1, hz2, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun, integral_finset_sum_bd]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hi00 : Integrable (fun z ↦ multiharmonicBasis b ℓ 0 z * multiharmonicBasis b 0 0 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb ℓ 0).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi01 : Integrable (fun z ↦ multiharmonicBasis b ℓ 0 z * multiharmonicBasis b 0 1 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb ℓ 0).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi10 : Integrable (fun z ↦ multiharmonicBasis b ℓ 1 z * multiharmonicBasis b 0 0 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb ℓ 1).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi11 : Integrable (fun z ↦ multiharmonicBasis b ℓ 1 z * multiharmonicBasis b 0 1 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb ℓ 1).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_const_mul, integral_add_bd, integral_add_bd, integral_add_bd,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      · change (laplacianScale b) ^ ℓ *
          (_ * multiharmonicInner b ℓ 0 0 0 + _ * multiharmonicInner b ℓ 0 0 1 +
           _ * multiharmonicInner b ℓ 1 0 0 + _ * multiharmonicInner b ℓ 1 0 1) = _
        rw [multiharmonicInner_diag_symm hb ℓ, multiharmonicInner_offdiag_symm hb ℓ]
        change (laplacianScale b) ^ ℓ *
          (_ * polyInnerA b ℓ + _ * polyInnerB b ℓ +
           _ * polyInnerB b ℓ + _ * polyInnerA b ℓ) = _
        ring
      · exact hi00.const_mul _
      · exact hi01.const_mul _
      · exact (hi00.const_mul _).add (hi01.const_mul _)
      · exact hi10.const_mul _
      · exact ((hi00.const_mul _).add (hi01.const_mul _)).add (hi10.const_mul _)
      · exact hi11.const_mul _
    · intro ℓ _
      exact (((continuous_const.mul ((continuous_multiharmonicBasis hb ℓ 0).mul
          (continuous_multiharmonicBasis hb 0 0))).add
        (continuous_const.mul ((continuous_multiharmonicBasis hb ℓ 0).mul
          (continuous_multiharmonicBasis hb 0 1)))).add
        (continuous_const.mul ((continuous_multiharmonicBasis hb ℓ 1).mul
          (continuous_multiharmonicBasis hb 0 0)))).add
        (continuous_const.mul ((continuous_multiharmonicBasis hb ℓ 1).mul
          (continuous_multiharmonicBasis hb 0 1))) |>.const_smul
        ((laplacianScale b) ^ ℓ) |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have huniv : (Finset.univ : Finset (Fin (b + 2))) =
      insert ⟨b + 1, by omega⟩
        (insert ⟨b, by omega⟩
          (Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b))) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff,
      Fin.ext_iff]
    omega
  have hcard : (Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b)).card = b := by
    have hbij : Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b) =
        (Finset.univ : Finset (Fin b)).image (fun k ↦ ⟨k.val, by omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨⟨i.val, h⟩, rfl⟩, fun ⟨k, he⟩ ↦ he ▸ k.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_fin]
  have hb_ne_b1 : b ≠ b + 1 := Nat.ne_of_lt (Nat.lt_succ_self b)
  have hb1_ne_b : b + 1 ≠ b := hb_ne_b1.symm
  have hsum_cells : (2 * (b : ℝ) + 1) *
      ∑ i : Fin (b + 2), ∫ z, φ (fractalCellMap b i z) ∂(selfSimilarMeasure b) =
      (∑ ℓ ∈ Finset.range j,
        (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ)) *
          (if n = 0 then
            ((b : ℝ) + 1) * (polyInnerA b ℓ + polyInnerB b ℓ) *
              (((b : ℝ) + 1) * polyCellP b (j - ℓ) + (b : ℝ) * polyCellQ b (j - ℓ))
          else
            ((b : ℝ) + 1) * (polyInnerA b ℓ + polyInnerB b ℓ) *
              ((b : ℝ) * polyCellP b (j - ℓ) + ((b : ℝ) + 1) * polyCellQ b (j - ℓ)))) +
      (laplacianScale b) ^ j *
        (if n = 0 then recCoeffNu1 b * polyInnerA b j + recCoeffNu2 b * polyInnerB b j
         else recCoeffUpsilon1 b * polyInnerA b j + recCoeffUpsilon2 b * polyInnerB b j) := by
    simp_rw [hcell]
    rw [Finset.sum_comm, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hℓ_lt : ℓ < j := Finset.mem_range.mp hℓ
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - ℓ ≠ 0)
      have hsc_inv : (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ)) *
          (laplacianScale b) ^ (j - ℓ) = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hscale_ne)]
      have hleft_q1 : multiharmonicBasis b (j - ℓ) 0
          (fractalCellMap b ⟨b, by omega⟩ (q1Fractal b)) = 0 := by
        rw [fractalCellMap_q1_val hb ⟨b, by omega⟩ (multiharmonicBasis b (j - ℓ) 0)]
        simp only [↓reduceIte, hd, multiharmonicBasis_succ_q1 hb]
      have hleft_q2 : multiharmonicBasis b (j - ℓ) 0
          (fractalCellMap b ⟨b, by omega⟩ (q2Fractal b)) =
          (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ)) * polyCellP b (j - ℓ) := by
        rw [fractalCellMap_q2_val hb ⟨b, by omega⟩ (multiharmonicBasis b (j - ℓ) 0)]
        simp only [hb_ne_b1, ↓reduceIte]
        rw [polyCellP_def, ← mul_assoc, hsc_inv, one_mul]
      have hright_q1 : multiharmonicBasis b (j - ℓ) 0
          (fractalCellMap b ⟨b + 1, by omega⟩ (q1Fractal b)) =
          (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ)) * polyCellQ b (j - ℓ) := by
        rw [fractalCellMap_q1_val hb ⟨b + 1, by omega⟩ (multiharmonicBasis b (j - ℓ) 0)]
        simp only [hb1_ne_b, ↓reduceIte]
        rw [polyCellQ_def, ← mul_assoc, hsc_inv, one_mul]
      have hright_q2 : multiharmonicBasis b (j - ℓ) 0
          (fractalCellMap b ⟨b + 1, by omega⟩ (q2Fractal b)) = 0 := by
        rw [fractalCellMap_q2_val hb ⟨b + 1, by omega⟩ (multiharmonicBasis b (j - ℓ) 0)]
        simp only [↓reduceIte, hd, multiharmonicBasis_succ_q2 hb]
      have hmid_q1 : ∀ i : Fin (b + 2), i.val < b →
          multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q1Fractal b)) =
            (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ)) * polyCellP b (j - ℓ) := fun i hi ↦ by
        rw [fractalCellMap_q1_val hb i (multiharmonicBasis b (j - ℓ) 0)]
        simp only [Nat.ne_of_lt hi, Nat.ne_of_lt (by omega : i.val < b + 1), ↓reduceIte]
        rw [polyCellP_def, ← mul_assoc, hsc_inv, one_mul]
      have hmid_q2 : ∀ i : Fin (b + 2), i.val < b →
          multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q2Fractal b)) =
            (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ)) * polyCellQ b (j - ℓ) := fun i hi ↦ by
        rw [fractalCellMap_q2_val hb i (multiharmonicBasis b (j - ℓ) 0)]
        simp only [Nat.ne_of_lt hi, Nat.ne_of_lt (by omega : i.val < b + 1), ↓reduceIte]
        rw [polyCellQ_def, ← mul_assoc, hsc_inv, one_mul]
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hmid_sum : ∀ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
          (laplacianScale b) ^ ℓ *
            ((multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q1Fractal b)) +
              multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q2Fractal b))) *
              polyInnerA b ℓ +
             (multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q2Fractal b)) +
              multiharmonicBasis b (j - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q1Fractal b))) *
              polyInnerB b ℓ) =
          (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ)) *
            (if n = 0 then
              (((b : ℝ) + 1) * polyInnerA b ℓ + (b : ℝ) * polyInnerB b ℓ) * polyCellP b (j - ℓ) +
              ((b : ℝ) * polyInnerA b ℓ + ((b : ℝ) + 1) * polyInnerB b ℓ) * polyCellQ b (j - ℓ)
            else
              ((b : ℝ) * polyInnerA b ℓ + ((b : ℝ) + 1) * polyInnerB b ℓ) * polyCellP b (j - ℓ) +
              (((b : ℝ) + 1) * polyInnerA b ℓ + (b : ℝ) * polyInnerB b ℓ) * polyCellQ b (j - ℓ)) /
            (2 * (b : ℝ) + 1) := by
        intro i hi
        have hilt : i.val < b := (Finset.mem_filter.mp hi).2
        have h0_1 := multiharmonicBasis_zero_cell_matrix hb i n 0
        have h0_2 := multiharmonicBasis_zero_cell_matrix hb i n 1
        simp only [one_ne_zero, ↓reduceIte] at h0_1 h0_2
        rw [hmid_q1 i hilt, hmid_q2 i hilt, h0_1, h0_2]
        fin_cases n <;>
          simp [Fin.sum_univ_two, harmonicExtMatrix_def, Nat.ne_of_lt hilt,
            Nat.ne_of_lt (by omega : i.val < b + 1),
            multiharmonicBasis_zero_q1 hb, multiharmonicBasis_zero_q2 hb, renormConst_def] <;>
          field_simp [h2b1_ne] <;> ring
      rw [Finset.sum_congr rfl hmid_sum, Finset.sum_const, hcard, nsmul_eq_mul]
      have h0_L0 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ n 0
      have h0_L1 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ n 1
      have h0_R0 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ n 0
      have h0_R1 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ n 1
      simp only [one_ne_zero, ↓reduceIte] at h0_L0 h0_L1 h0_R0 h0_R1
      rw [hleft_q1, hleft_q2, hright_q1, hright_q2, h0_L0, h0_L1, h0_R0, h0_R1]
      fin_cases n <;>
        simp [Fin.sum_univ_two, harmonicExtMatrix_def, multiharmonicBasis_zero_q1 hb,
          multiharmonicBasis_zero_q2 hb, renormConst_def] <;>
        field_simp [h2b1_ne] <;> ring
    · simp only [Nat.sub_self]
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hmid_tail : ∀ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
          (laplacianScale b) ^ j *
            ((multiharmonicBasis b 0 0 (fractalCellMap b i (q1Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q1Fractal b)) +
              multiharmonicBasis b 0 0 (fractalCellMap b i (q2Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q2Fractal b))) *
              polyInnerA b j +
             (multiharmonicBasis b 0 0 (fractalCellMap b i (q1Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q2Fractal b)) +
              multiharmonicBasis b 0 0 (fractalCellMap b i (q2Fractal b)) *
                multiharmonicBasis b 0 n (fractalCellMap b i (q1Fractal b))) *
              polyInnerB b j) =
          (laplacianScale b) ^ j *
            ((if n = 0 then
                (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) ^ 2 + ((b : ℝ) / (2 * (b : ℝ) + 1)) ^ 2
              else
                2 * (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * ((b : ℝ) / (2 * (b : ℝ) + 1))) *
              polyInnerA b j +
             (if n = 0 then
                2 * (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * ((b : ℝ) / (2 * (b : ℝ) + 1))
              else
                (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) ^ 2 + ((b : ℝ) / (2 * (b : ℝ) + 1)) ^ 2) *
              polyInnerB b j) := by
        intro i hi
        have hilt : i.val < b := (Finset.mem_filter.mp hi).2
        have ha1 := multiharmonicBasis_zero_cell_matrix hb i 0 0
        have ha2 := multiharmonicBasis_zero_cell_matrix hb i 0 1
        have hb1 := multiharmonicBasis_zero_cell_matrix hb i n 0
        have hb2 := multiharmonicBasis_zero_cell_matrix hb i n 1
        simp only [one_ne_zero, ↓reduceIte] at ha1 ha2 hb1 hb2
        rw [ha1, ha2, hb1, hb2]
        congr 1
        fin_cases n <;>
          simp [Fin.sum_univ_two, harmonicExtMatrix_def, Nat.ne_of_lt hilt,
            Nat.ne_of_lt (by omega : i.val < b + 1),
            multiharmonicBasis_zero_q1 hb, multiharmonicBasis_zero_q2 hb, renormConst_def] <;>
          ring
      rw [Finset.sum_congr rfl hmid_tail, Finset.sum_const, hcard, nsmul_eq_mul]
      have hL00 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ 0 0
      have hL01 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ 0 1
      have hLn0 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ n 0
      have hLn1 := multiharmonicBasis_zero_cell_matrix hb ⟨b, by omega⟩ n 1
      have hR00 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ 0 0
      have hR01 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ 0 1
      have hRn0 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ n 0
      have hRn1 := multiharmonicBasis_zero_cell_matrix hb ⟨b + 1, by omega⟩ n 1
      simp only [one_ne_zero, ↓reduceIte] at hL00 hL01 hLn0 hLn1 hR00 hR01 hRn0 hRn1
      rw [hL00, hL01, hLn0, hLn1, hR00, hR01, hRn0, hRn1]
      unfold recCoeffNu1 recCoeffNu2 recCoeffUpsilon1 recCoeffUpsilon2
      fin_cases n <;>
        simp [Fin.sum_univ_two, harmonicExtMatrix_def, multiharmonicBasis_zero_q1 hb,
          multiharmonicBasis_zero_q2 hb, renormConst_def] <;>
        field_simp [h2b1_ne] <;> ring
  calc
    ((b : ℝ) + 2) * (2 * (b : ℝ) + 1) * multiharmonicInner b j 0 0 n =
        (2 * (b : ℝ) + 1) * (((b : ℝ) + 2) * multiharmonicInner b j 0 0 n) := by ring
    _ = _ := by rw [hmeas, hsum_cells]

/-- **Theorem 3.3** (`Theorem prop:recinner`, `Equation \eqref{recajbj}`):
for any $j > 0$, the inner products $a_j = I(j1, 01)$ and $b_j = I(j1, 02)$ satisfy
$$\frac{(b+2)^{j+1}(2b+1)^{j+1}}{b^j} a_j = \nu_1 a_j + \nu_2 b_j +
  (b+1) \sum_{\ell=0}^{j-1} \left(\frac{(b+2)(2b+1)}{b}\right)^{2(j-\ell)}
    (a_\ell + b_\ell)\bigl((b+1)p_{j-\ell} + b q_{j-\ell}\bigr),$$
$$\frac{(b+2)^{j+1}(2b+1)^{j+1}}{b^j} b_j = \upsilon_1 a_j + \upsilon_2 b_j +
  (b+1) \sum_{\ell=0}^{j-1} \left(\frac{(b+2)(2b+1)}{b}\right)^{2(j-\ell)}
    (a_\ell + b_\ell)\bigl(b p_{j-\ell} + (b+1)q_{j-\ell}\bigr).$$ -/
theorem polyInnerAB_recurrence {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (hj : 1 ≤ j) :
    (((b : ℝ) + 2) ^ (j + 1) * (2 * (b : ℝ) + 1) ^ (j + 1) / (b : ℝ) ^ j) * polyInnerA b j =
      recCoeffNu1 b * polyInnerA b j + recCoeffNu2 b * polyInnerB b j +
        ((b : ℝ) + 1) * ∑ ℓ ∈ Finset.range j,
          (((b : ℝ) + 2) * (2 * (b : ℝ) + 1) / (b : ℝ)) ^ (2 * (j - ℓ)) *
            ((polyInnerA b ℓ + polyInnerB b ℓ) *
              (((b : ℝ) + 1) * polyCellP b (j - ℓ) + (b : ℝ) * polyCellQ b (j - ℓ))) ∧
    (((b : ℝ) + 2) ^ (j + 1) * (2 * (b : ℝ) + 1) ^ (j + 1) / (b : ℝ) ^ j) * polyInnerB b j =
      recCoeffUpsilon1 b * polyInnerA b j + recCoeffUpsilon2 b * polyInnerB b j +
        ((b : ℝ) + 1) * ∑ ℓ ∈ Finset.range j,
          (((b : ℝ) + 2) * (2 * (b : ℝ) + 1) / (b : ℝ)) ^ (2 * (j - ℓ)) *
            ((polyInnerA b ℓ + polyInnerB b ℓ) *
              ((b : ℝ) * polyCellP b (j - ℓ) + ((b : ℝ) + 1) * polyCellQ b (j - ℓ))) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have h2b1_pos : (0 : ℝ) < 2 * (b : ℝ) + 1 := by positivity
  have hb2_pos : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have hscale_pos : 0 < laplacianScale b := by
    rw [laplacianScale_def, renormConst_def, measureWeight_def]
    positivity
  have hscale_inv : (laplacianScale b) ^ (-(j : ℤ)) =
      (((b : ℝ) + 2) * (2 * (b : ℝ) + 1) / (b : ℝ)) ^ j := by
    rw [laplacianScale_def, renormConst_def, measureWeight_def]
    rw [zpow_neg, zpow_natCast, div_pow, mul_pow]
    field_simp [hb_pos.ne', h2b1_pos.ne', hb2_pos.ne']
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp [hb_pos.ne', h2b1_pos.ne', hb2_pos.ne']
  have hterm_scale : ∀ ℓ ∈ Finset.range j,
      (laplacianScale b) ^ (-(j : ℤ)) *
        ((laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - ℓ : ℕ) : ℤ))) =
      (((b : ℝ) + 2) * (2 * (b : ℝ) + 1) / (b : ℝ)) ^ (2 * (j - ℓ)) := by
    intro ℓ hℓ
    have hℓ_le : ℓ ≤ j := (Finset.mem_range.mp hℓ).le
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have hpow : (laplacianScale b) ^ j = (laplacianScale b) ^ (j - ℓ) * (laplacianScale b) ^ ℓ := by
      rw [← pow_add, Nat.sub_add_cancel hℓ_le]
    rw [hpow]
    have hsl : (laplacianScale b)⁻¹ = ((b : ℝ) + 2) * (2 * (b : ℝ) + 1) / (b : ℝ) := by
      rw [laplacianScale_def, renormConst_def, measureWeight_def]
      field_simp [hb_pos.ne', h2b1_pos.ne', hb2_pos.ne']
    have h1 : ((laplacianScale b) ^ (j - ℓ) * (laplacianScale b) ^ ℓ)⁻¹ *
        ((laplacianScale b) ^ ℓ * ((laplacianScale b) ^ (j - ℓ))⁻¹) =
        ((laplacianScale b)⁻¹) ^ (2 * (j - ℓ)) := by
      rw [pow_mul, sq, ← inv_pow]
      field_simp [hscale_pos.ne']
      rw [← mul_pow]
      congr 1
      field_simp [hscale_pos.ne']
    rw [h1, hsl]
  have hexp0 := polyInner_selfSimilar_expand hb j 0
  have hexp1 := polyInner_selfSimilar_expand hb j 1
  simp only [↓reduceIte, one_ne_zero] at hexp0 hexp1
  change ((b : ℝ) + 2) * (2 * (b : ℝ) + 1) * polyInnerA b j = _ at hexp0
  change ((b : ℝ) + 2) * (2 * (b : ℝ) + 1) * polyInnerB b j = _ at hexp1
  have hlhs_eq : (laplacianScale b) ^ (-(j : ℤ)) * (((b : ℝ) + 2) * (2 * (b : ℝ) + 1)) =
      ((b : ℝ) + 2) ^ (j + 1) * (2 * (b : ℝ) + 1) ^ (j + 1) / (b : ℝ) ^ j := by
    rw [hscale_inv, div_pow, mul_pow, pow_succ', pow_succ']
    field_simp [hb_pos.ne', hj_pos.ne']
  rw [zpow_neg, zpow_natCast] at hterm_scale
  refine ⟨?_, ?_⟩
  · have hmul := congrArg (fun x ↦ (laplacianScale b) ^ (-(j : ℤ)) * x) hexp0
    rw [← mul_assoc, hlhs_eq, mul_add, Finset.mul_sum,
      ← mul_assoc _ ((laplacianScale b) ^ j),
      zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hscale_pos.ne'), one_mul] at hmul
    rw [hmul, add_comm (∑ i ∈ Finset.range j, _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [← mul_assoc, hterm_scale ℓ hℓ]
    ring
  · have hmul := congrArg (fun x ↦ (laplacianScale b) ^ (-(j : ℤ)) * x) hexp1
    rw [← mul_assoc, hlhs_eq, mul_add, Finset.mul_sum,
      ← mul_assoc _ ((laplacianScale b) ^ j),
      zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hscale_pos.ne'), one_mul] at hmul
    rw [hmul, add_comm (∑ i ∈ Finset.range j, _), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [← mul_assoc, hterm_scale ℓ hℓ]
    ring

end Papers.arxiv_2411_16881
