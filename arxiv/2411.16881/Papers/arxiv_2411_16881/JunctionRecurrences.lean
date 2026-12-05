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

public import Papers.arxiv_2411_16881.MultiharmonicRecurrences

/-!
# Junction Evaluation Recurrence (`Theorem recurvaluesgraphs`)

This module formalizes Theorem `recurvaluesgraphs` (`\eqref{recpjqj}`) in Section 3.1 of
Axinn, Osborne, Okoudjou, Rigatti, and Shi (`arXiv:2411.16881`), establishing the coupled
recurrence for the scaled interior junction evaluations
$p_j = (r/(b+2))^j f_{j1}(p_1)$ and $q_j = (r/(b+2))^j f_{j1}(p_2)$:
$$(2b + 1) p_j = -\sum_{\ell=0}^{j-1} \left(\frac{r}{b+2}\right)^{2(\ell+1)}
  \Bigl[p_{j-\ell-1}\bigl((b+1)^2 a_\ell + b^2 b_\ell\bigr) +
    b(b+1) q_{j-\ell-1}(a_\ell + b_\ell)\Bigr] -
  \left(\frac{r}{b+2}\right)^{j+1} (b + 1) b_{j-1},$$
$$(2b + 1) q_j = -\sum_{\ell=0}^{j-1} \left(\frac{r}{b+2}\right)^{2(\ell+1)}
  \Bigl[b(b+1) p_{j-\ell-1}(a_\ell + b_\ell) +
    q_{j-\ell-1}\bigl((b+1)^2 a_\ell + b^2 b_\ell\bigr)\Bigr] -
  \left(\frac{r}{b+2}\right)^{j+1} b b_{j-1}.$$
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-! ### Level-1 Tent Pairings and Junction Recurrence (`Theorem recurvaluesgraphs`) -/

/-- Weak-Laplacian pairing of $f_{j1}$ ($j \ge 1$) against the level-1 interior tent functions
$\psi_{p_1}^{(1)}$ and $\psi_{p_2}^{(1)}$ yields the $2 \times 2$ system relating
$(f_{j1}(p_1), f_{j1}(p_2))$ to $\int_{K_b} f_{(j-1)1} \psi_{p_i}^{(1)}\,d\mu$. -/
theorem multiharmonicBasis_inner_tent1 {b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    ∫ p, multiharmonicBasis b j 0 p *
        tentFunction b 1 (innerLeftVertex b 0) p ∂(selfSimilarMeasure b) =
      (renormConst b)⁻¹ *
        (-((b : ℝ) + 1) *
            multiharmonicBasis b (j + 1) 0
              (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) +
          (b : ℝ) *
            multiharmonicBasis b (j + 1) 0
              (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b)) ∧
    ∫ p, multiharmonicBasis b j 0 p *
        tentFunction b 1 (innerRightVertex b 0) p ∂(selfSimilarMeasure b) =
      (renormConst b)⁻¹ *
        ((b : ℝ) *
            multiharmonicBasis b (j + 1) 0
              (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) -
          ((b : ℝ) + 1) *
            multiharmonicBasis b (j + 1) 0
              (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b)) := by
  have hL1 : innerLeftVertex b 0 ≠ q1Vertex b 1 := by
    intro h
    exact q1Vertex_ne_q2Vertex b 0 (cellMap_injective b 0 ⟨b, by omega⟩ h.symm)
  have hR2 : innerRightVertex b 0 ≠ q2Vertex b 1 := by
    intro h
    exact q1Vertex_ne_q2Vertex b 0 (cellMap_injective b 0 ⟨b + 1, by omega⟩ h)
  have hL2 : innerLeftVertex b 0 ≠ q2Vertex b 1 := by
    intro h
    have hrel := Quotient.exact h
    rcases hrel with h1 | ⟨_, hL⟩ | ⟨hR, _⟩
    · have h1' := congrArg Fin.val (Prod.mk.inj h1).1; simp at h1'
    · rcases hL with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · exact q1Vertex_ne_q2Vertex b 0 h2.symm
    · rcases hR with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp at h1
      · simp at h1
  have hR1 : innerRightVertex b 0 ≠ q1Vertex b 1 := by
    intro h
    have hrel := Quotient.exact h
    rcases hrel with h1 | ⟨_, hL⟩ | ⟨_, hR⟩
    · have h1' := congrArg Fin.val (Prod.mk.inj h1).1; simp at h1'
    · rcases hL with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact q1Vertex_ne_q2Vertex b 0 h2
      · simp at h1
    · rcases hR with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp at h1
      · simp at h1
  have hu := hasWeakLaplacian_multiharmonicBasis_succ hb j 0
  have hq1 : restrictStar (multiharmonicBasis b (j + 1) 0)
      (toVertexStar b 1 (q1Vertex b 1)) = 0 := by
    change multiharmonicBasis b (j + 1) 0
      (toVertexStar b 1 (q1Vertex b 1) : BubbleDiamondFractal b) = 0
    rw [toVertexStar_q1Vertex]
    exact multiharmonicBasis_succ_q1 hb j 0
  have hq2 : restrictStar (multiharmonicBasis b (j + 1) 0)
      (toVertexStar b 1 (q2Vertex b 1)) = 0 := by
    change multiharmonicBasis b (j + 1) 0
      (toVertexStar b 1 (q2Vertex b 1) : BubbleDiamondFractal b) = 0
    rw [toVertexStar_q2Vertex]
    exact multiharmonicBasis_succ_q2 hb j 0
  have hpairL := hu.2.2 (tentFunction b 1 (innerLeftVertex b 0))
    (tentFunction_inEnergyDom hb 1 _)
    (tentFunction_q1Fractal_eq_zero hb 1 hL1)
    (tentFunction_q2Fractal_eq_zero hb 1 hL2)
  have hpairR := hu.2.2 (tentFunction b 1 (innerRightVertex b 0))
    (tentFunction_inEnergyDom hb 1 _)
    (tentFunction_q1Fractal_eq_zero hb 1 hR1)
    (tentFunction_q2Fractal_eq_zero hb 1 hR2)
  have heL := energyForm_tentFunction hb 1 (innerLeftVertex b 0) hu.1.2
  have heR := energyForm_tentFunction hb 1 (innerRightVertex b 0) hu.1.2
  rw [← restrictStar_tentFunction hb 1 _, energyForm_symm] at heL heR
  have hcard : (Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b)).card = b := by
    have hbij : Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b) =
        (Finset.univ : Finset (Fin b)).image (fun k ↦ ⟨k.val, by omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
      exact ⟨fun h ↦ ⟨⟨i.val, h⟩, rfl⟩, fun ⟨k, he⟩ ↦ he ▸ k.isLt⟩
    rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_fin]
  have hglL : (bdDeg b 1 (innerLeftVertex b 0) : ℝ) *
      graphLaplacian b 1 (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
        (innerLeftVertex b 0) =
      -((b : ℝ) + 1) *
          multiharmonicBasis b (j + 1) 0
            (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) +
        (b : ℝ) *
          multiharmonicBasis b (j + 1) 0
            (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) := by
    rw [bdDeg_interior b 1 _ hL1 hL2, graphLaplacian_def, bdDeg_interior b 1 _ hL1 hL2]
    have hb1_ne : ((b : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ hb1_ne]
    have he_eq : (Finset.univ.filter (fun e : BDEdge b 1 ↦
        bdSrc b 1 e = innerLeftVertex b 0 ∨ bdDst b 1 e = innerLeftVertex b 0)).sum
        (fun e ↦ (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
          (bdOtherEnd b 1 e (innerLeftVertex b 0))) =
        (b : ℝ) * multiharmonicBasis b (j + 1) 0
          (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) := by
      have hbij := Equiv.sum_comp (edgeFunEquiv b 1).symm
        (fun e : BDEdge b 1 ↦
          if bdSrc b 1 e = innerLeftVertex b 0 ∨ bdDst b 1 e = innerLeftVertex b 0 then
            (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
              (bdOtherEnd b 1 e (innerLeftVertex b 0))
          else 0)
      rw [Finset.sum_filter, ← hbij]
      have hfin := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (b + 2)))
        (fun w : Fin 1 → Fin (b + 2) ↦
          if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = innerLeftVertex b 0 ∨
              bdDst b 1 ((edgeFunEquiv b 1).symm w) = innerLeftVertex b 0 then
            (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
              (bdOtherEnd b 1 ((edgeFunEquiv b 1).symm w) (innerLeftVertex b 0))
          else 0)
        (fun i : Fin (b + 2) ↦
          if i.val < b then
            multiharmonicBasis b (j + 1) 0
              (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b)
          else 0)
        fun w ↦ by
          set i := w 0
          change (if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = innerLeftVertex b 0 ∨
              bdDst b 1 ((edgeFunEquiv b 1).symm w) = innerLeftVertex b 0 then
            restrictStar (multiharmonicBasis b (j + 1) 0)
              (toVertexStar b 1 (bdOtherEnd b 1 ((edgeFunEquiv b 1).symm w) (innerLeftVertex b 0)))
          else 0) =
            if i.val < b then
              multiharmonicBasis b (j + 1) 0
                (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b)
            else 0
          have he_src : bdSrc b 1 ((edgeFunEquiv b 1).symm w) = cellMap b 0 i (q1Vertex b 0) := rfl
          have he_dst : bdDst b 1 ((edgeFunEquiv b 1).symm w) = cellMap b 0 i (q2Vertex b 0) := rfl
          by_cases hib : i.val = b
          · have hi : i = ⟨b, by omega⟩ := Fin.ext hib
            have hs : bdSrc b 1 ((edgeFunEquiv b 1).symm w) = q1Vertex b 1 := by
              rw [he_src, hi]; rfl
            have hd : bdDst b 1 ((edgeFunEquiv b 1).symm w) = innerLeftVertex b 0 := by
              rw [he_dst, hi]; rfl
            have hoth : bdOtherEnd b 1 ((edgeFunEquiv b 1).symm w) (innerLeftVertex b 0) =
                q1Vertex b 1 := by
              simp only [bdOtherEnd_def, hs, hL1.symm, ↓reduceIte]
            simp [hs, hd, hoth, hib, -toVertexStar_q1Vertex, hq1]
          · by_cases hilt : i.val < b
            · have hs : bdSrc b 1 ((edgeFunEquiv b 1).symm w) = innerLeftVertex b 0 := by
                rw [he_src]; exact cellMap_middle_q1 b 0 i hilt
              have hd : bdDst b 1 ((edgeFunEquiv b 1).symm w) = innerRightVertex b 0 := by
                rw [he_dst]; exact cellMap_middle_q2 b 0 i hilt
              have hoth : bdOtherEnd b 1 ((edgeFunEquiv b 1).symm w) (innerLeftVertex b 0) =
                  innerRightVertex b 0 := by
                simp only [bdOtherEnd_def, hs, hd, ↓reduceIte]
              simp [hs, hd, hoth, hilt, restrictStar_def]
            · have hib1 : i.val = b + 1 := by have := i.2; omega
              have hi : i = ⟨b + 1, by omega⟩ := Fin.ext hib1
              have hs : bdSrc b 1 ((edgeFunEquiv b 1).symm w) = innerRightVertex b 0 := by
                rw [he_src, hi]; rfl
              have hd : bdDst b 1 ((edgeFunEquiv b 1).symm w) = q2Vertex b 1 := by
                rw [he_dst, hi]; rfl
              simp only [hs, hd, hL2.symm, hilt, (innerLeftVertex_ne_innerRightVertex b 0).symm,
                or_self, ↓reduceIte]
      rw [hfin, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [he_eq, restrictStar_def]
    dsimp only [Function.comp_apply]
    ring
  have hglR : (bdDeg b 1 (innerRightVertex b 0) : ℝ) *
      graphLaplacian b 1 (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
        (innerRightVertex b 0) =
      (b : ℝ) *
          multiharmonicBasis b (j + 1) 0
            (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) -
        ((b : ℝ) + 1) *
          multiharmonicBasis b (j + 1) 0
            (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) := by
    rw [bdDeg_interior b 1 _ hR1 hR2, graphLaplacian_def, bdDeg_interior b 1 _ hR1 hR2]
    have hb1_ne : ((b : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ hb1_ne]
    have he_eq : (Finset.univ.filter (fun e : BDEdge b 1 ↦
        bdSrc b 1 e = innerRightVertex b 0 ∨ bdDst b 1 e = innerRightVertex b 0)).sum
        (fun e ↦ (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
          (bdOtherEnd b 1 e (innerRightVertex b 0))) =
        (b : ℝ) * multiharmonicBasis b (j + 1) 0
          (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) := by
      have hbij := Equiv.sum_comp (edgeFunEquiv b 1).symm
        (fun e : BDEdge b 1 ↦
          if bdSrc b 1 e = innerRightVertex b 0 ∨ bdDst b 1 e = innerRightVertex b 0 then
            (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
              (bdOtherEnd b 1 e (innerRightVertex b 0))
          else 0)
      rw [Finset.sum_filter, ← hbij]
      have hfin := Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (b + 2)))
        (fun w : Fin 1 → Fin (b + 2) ↦
          if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = innerRightVertex b 0 ∨
              bdDst b 1 ((edgeFunEquiv b 1).symm w) = innerRightVertex b 0 then
            (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
              (bdOtherEnd b 1 ((edgeFunEquiv b 1).symm w) (innerRightVertex b 0))
          else 0)
        (fun i : Fin (b + 2) ↦
          if i.val < b then
            multiharmonicBasis b (j + 1) 0
              (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b)
          else 0)
        fun w ↦ by
          set i := w 0
          change (if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = innerRightVertex b 0 ∨
              bdDst b 1 ((edgeFunEquiv b 1).symm w) = innerRightVertex b 0 then
            restrictStar (multiharmonicBasis b (j + 1) 0)
              (toVertexStar b 1 (bdOtherEnd b 1 ((edgeFunEquiv b 1).symm w) (innerRightVertex b 0)))
          else 0) =
            if i.val < b then
              multiharmonicBasis b (j + 1) 0
                (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b)
            else 0
          have he_src : bdSrc b 1 ((edgeFunEquiv b 1).symm w) = cellMap b 0 i (q1Vertex b 0) := rfl
          have he_dst : bdDst b 1 ((edgeFunEquiv b 1).symm w) = cellMap b 0 i (q2Vertex b 0) := rfl
          by_cases hib1 : i.val = b + 1
          · have hi : i = ⟨b + 1, by omega⟩ := Fin.ext hib1
            have hs : bdSrc b 1 ((edgeFunEquiv b 1).symm w) = innerRightVertex b 0 := by
              rw [he_src, hi]; rfl
            have hd : bdDst b 1 ((edgeFunEquiv b 1).symm w) = q2Vertex b 1 := by
              rw [he_dst, hi]; rfl
            have hoth : bdOtherEnd b 1 ((edgeFunEquiv b 1).symm w) (innerRightVertex b 0) =
                q2Vertex b 1 := by
              simp only [bdOtherEnd_def, hs, hd, ↓reduceIte]
            simp [hs, hd, hoth, hib1, -toVertexStar_q2Vertex, hq2]
          · by_cases hilt : i.val < b
            · have hs : bdSrc b 1 ((edgeFunEquiv b 1).symm w) = innerLeftVertex b 0 := by
                rw [he_src]; exact cellMap_middle_q1 b 0 i hilt
              have hd : bdDst b 1 ((edgeFunEquiv b 1).symm w) = innerRightVertex b 0 := by
                rw [he_dst]; exact cellMap_middle_q2 b 0 i hilt
              have hoth : bdOtherEnd b 1 ((edgeFunEquiv b 1).symm w) (innerRightVertex b 0) =
                  innerLeftVertex b 0 := by
                simp only [bdOtherEnd_def, hs, innerLeftVertex_ne_innerRightVertex b 0, ↓reduceIte]
              simp [hs, hd, hoth, hilt, restrictStar_def]
            · have hib : i.val = b := by have := i.2; omega
              have hi : i = ⟨b, by omega⟩ := Fin.ext hib
              have hs : bdSrc b 1 ((edgeFunEquiv b 1).symm w) = q1Vertex b 1 := by
                rw [he_src, hi]; rfl
              have hd : bdDst b 1 ((edgeFunEquiv b 1).symm w) = innerLeftVertex b 0 := by
                rw [he_dst, hi]; rfl
              simp only [hs, hd, hR1.symm, innerLeftVertex_ne_innerRightVertex b 0, hilt,
                or_self, ↓reduceIte]
      rw [hfin, ← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [he_eq, restrictStar_def]
    dsimp only [Function.comp_apply]
  simp only [Nat.cast_one, zpow_neg_one] at heL heR
  refine ⟨?_, ?_⟩
  · have hL1' : energyForm b (restrictStar (multiharmonicBasis b (j + 1) 0))
        (restrictStar (tentFunction b 1 (innerLeftVertex b 0))) =
        -((renormConst b)⁻¹ *
          ((bdDeg b 1 (innerLeftVertex b 0) : ℝ) *
            graphLaplacian b 1
              (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
              (innerLeftVertex b 0))) := by
      rw [heL]; ring
    rw [hglL] at hL1'
    linarith [hpairL, hL1']
  · have hR1' : energyForm b (restrictStar (multiharmonicBasis b (j + 1) 0))
        (restrictStar (tentFunction b 1 (innerRightVertex b 0))) =
        -((renormConst b)⁻¹ *
          ((bdDeg b 1 (innerRightVertex b 0) : ℝ) *
            graphLaplacian b 1
              (restrictStar (multiharmonicBasis b (j + 1) 0) ∘ toVertexStar b 1)
              (innerRightVertex b 0))) := by
      rw [heR]; ring
    rw [hglR] at hR1'
    linarith [hpairR, hR1']

/-- Self-similarity expansion of $(b + 2) \int_{K_b} f_{(j-1)1} \psi_{p_i}^{(1)}\,d\mu$
($j \ge 1$) in terms of $a_\ell, b_\ell, p_{j-\ell-1}, q_{j-\ell-1}$. -/
theorem multiharmonicBasis_inner_tent1_expand {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (hj : 1 ≤ j) :
    ((b : ℝ) + 2) *
        ∫ p, multiharmonicBasis b (j - 1) 0 p *
          tentFunction b 1 (innerLeftVertex b 0) p ∂(selfSimilarMeasure b) =
      (laplacianScale b) ^ (j - 1) * polyInnerB b (j - 1) +
        ∑ ℓ ∈ Finset.range j,
          (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
            (((b : ℝ) + 1) * polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
             (b : ℝ) * polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ) ∧
    ((b : ℝ) + 2) *
        ∫ p, multiharmonicBasis b (j - 1) 0 p *
          tentFunction b 1 (innerRightVertex b 0) p ∂(selfSimilarMeasure b) =
      ∑ ℓ ∈ Finset.range j,
        (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
          ((b : ℝ) * polyCellP b (j - 1 - ℓ) * polyInnerB b ℓ +
           ((b : ℝ) + 1) * polyCellQ b (j - 1 - ℓ) * polyInnerA b ℓ) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) :=
    isProbabilityMeasure_selfSimilarMeasure hb
  have hb2_ne : ((b : ℝ) + 2) ≠ 0 := by positivity
  have hscale_ne : laplacianScale b ≠ 0 := by
    rw [laplacianScale_def, renormConst_def, measureWeight_def]
    positivity
  let k := j - 1
  have hk_succ : k + 1 = j := Nat.sub_add_cancel hj
  have hb_ne_b1 : b ≠ b + 1 := Nat.ne_of_lt (Nat.lt_succ_self b)
  have hb1_ne_b : b + 1 ≠ b := hb_ne_b1.symm
  have hcell_pair : ∀ (x : BDVertex b 1) (e : BDEdge b 1),
      ∫ z, multiharmonicBasis b k 0 (wordMap b (edgeWord b 1 e) z) *
          tentFunction b 1 x (wordMap b (edgeWord b 1 e) z) ∂(selfSimilarMeasure b) =
        ∑ ℓ ∈ Finset.range (k + 1),
          (laplacianScale b) ^ ℓ *
            ((if bdSrc b 1 e = x then (1 : ℝ) else 0) *
                (multiharmonicBasis b (k - ℓ) 0 (wordMap b (edgeWord b 1 e) (q1Fractal b)) *
                    polyInnerA b ℓ +
                  multiharmonicBasis b (k - ℓ) 0 (wordMap b (edgeWord b 1 e) (q2Fractal b)) *
                    polyInnerB b ℓ) +
              (if bdDst b 1 e = x then (1 : ℝ) else 0) *
                (multiharmonicBasis b (k - ℓ) 0 (wordMap b (edgeWord b 1 e) (q1Fractal b)) *
                    polyInnerB b ℓ +
                  multiharmonicBasis b (k - ℓ) 0 (wordMap b (edgeWord b 1 e) (q2Fractal b)) *
                    polyInnerA b ℓ)) := by
    intro x e
    obtain ⟨w, rfl⟩ := (edgeFunEquiv b 1).symm.surjective e
    have hword_eq : edgeWord b 1 ((edgeFunEquiv b 1).symm w) = [w 0] := by
      rw [edgeWord_eq_ofFn]
      simp
    set i := w 0
    have hsc := multiharmonicBasis_cell_scaling hb i k 0
    have htent : ∀ z, tentFunction b 1 x (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) z) =
        (if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
          multiharmonicBasis b 0 0 z +
        (if bdDst b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
          multiharmonicBasis b 0 1 z := fun z ↦ by
      rw [tentFunction_def, multiharmonicBasis_zero_zero, multiharmonicBasis_zero_one,
        harmonicExtStar_wordMap hb 1 (fun y ↦ if y = x then 1 else 0)]
    have hfun : (fun z ↦ multiharmonicBasis b k 0
          (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) z) *
          tentFunction b 1 x (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) z)) =
        fun z ↦ ∑ ℓ ∈ Finset.range (k + 1),
          (laplacianScale b) ^ ℓ *
            (((if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
                multiharmonicBasis b (k - ℓ) 0
                  (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q1Fractal b))) *
              (multiharmonicBasis b ℓ 0 z * multiharmonicBasis b 0 0 z) +
             ((if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
                multiharmonicBasis b (k - ℓ) 0
                  (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q2Fractal b))) *
              (multiharmonicBasis b ℓ 1 z * multiharmonicBasis b 0 0 z) +
             ((if bdDst b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
                multiharmonicBasis b (k - ℓ) 0
                  (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q1Fractal b))) *
              (multiharmonicBasis b ℓ 0 z * multiharmonicBasis b 0 1 z) +
             ((if bdDst b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
                multiharmonicBasis b (k - ℓ) 0
                  (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q2Fractal b))) *
              (multiharmonicBasis b ℓ 1 z * multiharmonicBasis b 0 1 z)) := by
      ext z
      rw [htent z, hword_eq]
      have hz := congrFun hsc z
      change multiharmonicBasis b k 0 (fractalCellMap b i z) * _ = _
      rw [hz, Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      change _ = (laplacianScale b) ^ ℓ *
        ((_ * multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b))) * _ +
         (_ * multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b))) * _ +
         (_ * multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b))) * _ +
         (_ * multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b))) * _)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfun, integral_finset_sum_bd]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hi00 : Integrable (fun z ↦ multiharmonicBasis b ℓ 0 z * multiharmonicBasis b 0 0 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb ℓ 0).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi10 : Integrable (fun z ↦ multiharmonicBasis b ℓ 1 z * multiharmonicBasis b 0 0 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb ℓ 1).mul
          (continuous_multiharmonicBasis hb 0 0)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi01 : Integrable (fun z ↦ multiharmonicBasis b ℓ 0 z * multiharmonicBasis b 0 1 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb ℓ 0).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi11 : Integrable (fun z ↦ multiharmonicBasis b ℓ 1 z * multiharmonicBasis b 0 1 z)
          (selfSimilarMeasure b) :=
        ((continuous_multiharmonicBasis hb ℓ 1).mul
          (continuous_multiharmonicBasis hb 0 1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have ha12 : Integrable (fun a ↦
          ((if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
              multiharmonicBasis b (k - ℓ) 0
                (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q1Fractal b))) *
            (multiharmonicBasis b ℓ 0 a * multiharmonicBasis b 0 0 a) +
          ((if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
              multiharmonicBasis b (k - ℓ) 0
                (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q2Fractal b))) *
            (multiharmonicBasis b ℓ 1 a * multiharmonicBasis b 0 0 a))
          (selfSimilarMeasure b) := (hi00.const_mul _).add (hi10.const_mul _)
      have ha123 : Integrable (fun a ↦
          ((if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
              multiharmonicBasis b (k - ℓ) 0
                (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q1Fractal b))) *
            (multiharmonicBasis b ℓ 0 a * multiharmonicBasis b 0 0 a) +
          ((if bdSrc b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
              multiharmonicBasis b (k - ℓ) 0
                (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q2Fractal b))) *
            (multiharmonicBasis b ℓ 1 a * multiharmonicBasis b 0 0 a) +
          ((if bdDst b 1 ((edgeFunEquiv b 1).symm w) = x then (1 : ℝ) else 0) *
              multiharmonicBasis b (k - ℓ) 0
                (wordMap b (edgeWord b 1 ((edgeFunEquiv b 1).symm w)) (q1Fractal b))) *
            (multiharmonicBasis b ℓ 0 a * multiharmonicBasis b 0 1 a))
          (selfSimilarMeasure b) := ha12.add (hi01.const_mul _)
      rw [integral_const_mul,
        MeasureTheory.integral_add ha123 (hi11.const_mul _),
        MeasureTheory.integral_add ha12 (hi01.const_mul _),
        MeasureTheory.integral_add (hi00.const_mul _) (hi10.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      change (laplacianScale b) ^ ℓ *
        (_ * multiharmonicInner b ℓ 0 0 0 + _ * multiharmonicInner b ℓ 1 0 0 +
         _ * multiharmonicInner b ℓ 0 0 1 + _ * multiharmonicInner b ℓ 1 0 1) = _
      rw [multiharmonicInner_diag_symm hb ℓ, multiharmonicInner_offdiag_symm hb ℓ]
      change (laplacianScale b) ^ ℓ *
        (_ * polyInnerA b ℓ + _ * polyInnerB b ℓ +
         _ * polyInnerB b ℓ + _ * polyInnerA b ℓ) = _
      ring
    · intro ℓ _
      exact (((continuous_const.mul ((continuous_multiharmonicBasis hb ℓ 0).mul
          (continuous_multiharmonicBasis hb 0 0))).add
        (continuous_const.mul ((continuous_multiharmonicBasis hb ℓ 1).mul
          (continuous_multiharmonicBasis hb 0 0)))).add
        (continuous_const.mul ((continuous_multiharmonicBasis hb ℓ 0).mul
          (continuous_multiharmonicBasis hb 0 1)))).add
        (continuous_const.mul ((continuous_multiharmonicBasis hb ℓ 1).mul
          (continuous_multiharmonicBasis hb 0 1))) |>.const_smul
        ((laplacianScale b) ^ ℓ) |>.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hmeas_x : ∀ x : BDVertex b 1,
      ((b : ℝ) + 2) *
          ∫ p, multiharmonicBasis b k 0 p * tentFunction b 1 x p ∂(selfSimilarMeasure b) =
        ∑ i : Fin (b + 2),
          ∑ ℓ ∈ Finset.range (k + 1),
            (laplacianScale b) ^ ℓ *
              ((if cellMap b 0 i (q1Vertex b 0) = x then (1 : ℝ) else 0) *
                  (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                      polyInnerA b ℓ +
                    multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                      polyInnerB b ℓ) +
                (if cellMap b 0 i (q2Vertex b 0) = x then (1 : ℝ) else 0) *
                  (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                      polyInnerB b ℓ +
                    multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                      polyInnerA b ℓ)) := by
    intro x
    let φ : ContinuousMap (BubbleDiamondFractal b) ℝ :=
      ⟨fun p ↦ multiharmonicBasis b k 0 p * tentFunction b 1 x p,
        (continuous_multiharmonicBasis hb k 0).mul (tentFunction_continuous b 1 x)⟩
    have hw := selfSimilarMeasure_word_integral hb φ 1
    rw [pow_one] at hw
    have h1 : ∫ p, multiharmonicBasis b k 0 p * tentFunction b 1 x p ∂(selfSimilarMeasure b) =
        ∫ p, φ p ∂(selfSimilarMeasure b) := rfl
    rw [h1, hw]
    have hsum_eq : (∑ w : Fin 1 → Fin (b + 2),
        ∫ z, φ (wordMap b (List.ofFn w) z) ∂(selfSimilarMeasure b)) =
        ∑ i : Fin (b + 2),
          ∑ ℓ ∈ Finset.range (k + 1),
            (laplacianScale b) ^ ℓ *
              ((if cellMap b 0 i (q1Vertex b 0) = x then (1 : ℝ) else 0) *
                  (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                      polyInnerA b ℓ +
                    multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                      polyInnerB b ℓ) +
                (if cellMap b 0 i (q2Vertex b 0) = x then (1 : ℝ) else 0) *
                  (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                      polyInnerB b ℓ +
                    multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                      polyInnerA b ℓ)) := by
      refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (b + 2))) _ _ fun w ↦ ?_
      set e := (edgeFunEquiv b 1).symm w
      have hwe : edgeWord b 1 e = List.ofFn w := edgeWord_eq_ofFn b 1 e
      have hlist : List.ofFn w = [w 0] := by simp
      have hcp := hcell_pair x e
      dsimp only [φ, ContinuousMap.coe_mk]
      rw [← hwe, hcp]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hwm : wordMap b (edgeWord b 1 e) = fractalCellMap b (w 0) := by
        rw [hwe, hlist]; rfl
      rw [hwm]
      rfl
    rw [hsum_eq]
    field_simp [hb2_ne]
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
  have hL_ne_q1 : innerLeftVertex b 0 ≠ q1Vertex b 1 := by
    intro h; exact q1Vertex_ne_q2Vertex b 0 (cellMap_injective b 0 ⟨b, by omega⟩ h.symm)
  have hR_ne_q2 : innerRightVertex b 0 ≠ q2Vertex b 1 := by
    intro h; exact q1Vertex_ne_q2Vertex b 0 (cellMap_injective b 0 ⟨b + 1, by omega⟩ h)
  have hq1_ne_R : q1Vertex b 1 ≠ innerRightVertex b 0 := by
    intro h
    have hrel := Quotient.exact h.symm
    rcases hrel with h1 | ⟨_, hL⟩ | ⟨_, hR⟩
    · have h1' := congrArg Fin.val (Prod.mk.inj h1).1; simp at h1'
    · rcases hL with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact q1Vertex_ne_q2Vertex b 0 h2
      · simp at h1
    · rcases hR with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp at h1
      · simp at h1
  have hq2_ne_L : q2Vertex b 1 ≠ innerLeftVertex b 0 := by
    intro h
    have hrel := Quotient.exact h.symm
    rcases hrel with h1 | ⟨_, hL⟩ | ⟨hR, _⟩
    · have h1' := congrArg Fin.val (Prod.mk.inj h1).1; simp at h1'
    · rcases hL with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · exact q1Vertex_ne_q2Vertex b 0 h2.symm
    · rcases hR with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp at h1
      · simp at h1
  refine ⟨?_, ?_⟩
  · rw [hmeas_x (innerLeftVertex b 0), Finset.sum_comm, hk_succ]
    have hterm_L : ∀ ℓ ∈ Finset.range j,
        (∑ i : Fin (b + 2),
          (laplacianScale b) ^ ℓ *
            ((if cellMap b 0 i (q1Vertex b 0) = innerLeftVertex b 0 then (1 : ℝ) else 0) *
                (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                    polyInnerA b ℓ +
                  multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                    polyInnerB b ℓ) +
              (if cellMap b 0 i (q2Vertex b 0) = innerLeftVertex b 0 then (1 : ℝ) else 0) *
                (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                    polyInnerB b ℓ +
                  multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                    polyInnerA b ℓ))) =
        (if ℓ = k then (laplacianScale b) ^ k * polyInnerB b k else 0) +
          (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
            (((b : ℝ) + 1) * polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
             (b : ℝ) * polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ) := by
      intro ℓ hℓ
      have hℓ_lt : ℓ < j := Finset.mem_range.mp hℓ
      have hkℓ : k - ℓ = j - 1 - ℓ := rfl
      have hsc_inv : (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
          (laplacianScale b) ^ (j - 1 - ℓ) = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hscale_ne)]
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hmid : ∀ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
          (laplacianScale b) ^ ℓ *
            ((if cellMap b 0 i (q1Vertex b 0) = innerLeftVertex b 0 then (1 : ℝ) else 0) *
                (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                    polyInnerA b ℓ +
                  multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                    polyInnerB b ℓ) +
              (if cellMap b 0 i (q2Vertex b 0) = innerLeftVertex b 0 then (1 : ℝ) else 0) *
                (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                    polyInnerB b ℓ +
                  multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                    polyInnerA b ℓ)) =
          (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
            (polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
             polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ) := by
        intro i hi
        have hilt : i.val < b := (Finset.mem_filter.mp hi).2
        have hc1 : cellMap b 0 i (q1Vertex b 0) = innerLeftVertex b 0 :=
          cellMap_middle_q1 b 0 i hilt
        have hc2 : cellMap b 0 i (q2Vertex b 0) ≠ innerLeftVertex b 0 := by
          rw [cellMap_middle_q2 b 0 i hilt]
          exact (innerLeftVertex_ne_innerRightVertex b 0).symm
        have hq1 : multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) =
            (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) * polyCellP b (j - 1 - ℓ) := by
          rw [fractalCellMap_q1_val hb i (multiharmonicBasis b (k - ℓ) 0)]
          simp only [Nat.ne_of_lt hilt, Nat.ne_of_lt (by omega : i.val < b + 1), ↓reduceIte, hkℓ]
          rw [polyCellP_def, ← mul_assoc, hsc_inv, one_mul]
        have hq2 : multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) =
            (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) * polyCellQ b (j - 1 - ℓ) := by
          rw [fractalCellMap_q2_val hb i (multiharmonicBasis b (k - ℓ) 0)]
          simp only [Nat.ne_of_lt hilt, Nat.ne_of_lt (by omega : i.val < b + 1), ↓reduceIte, hkℓ]
          rw [polyCellQ_def, ← mul_assoc, hsc_inv, one_mul]
        simp only [hc1, hc2, ↓reduceIte, one_mul, zero_mul, add_zero, hq1, hq2]
        ring
      rw [Finset.sum_congr rfl hmid, Finset.sum_const, hcard, nsmul_eq_mul]
      have hR_c1 : cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0) ≠ innerLeftVertex b 0 :=
        (innerLeftVertex_ne_innerRightVertex b 0).symm
      have hR_c2 : cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0) ≠ innerLeftVertex b 0 :=
        hq2_ne_L
      have hL_c1 : cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0) ≠ innerLeftVertex b 0 :=
        hL_ne_q1.symm
      have hL_c2 : cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0) = innerLeftVertex b 0 := rfl
      have hL_q2 : multiharmonicBasis b (k - ℓ) 0
          (fractalCellMap b ⟨b, by omega⟩ (q2Fractal b)) =
          (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) * polyCellP b (j - 1 - ℓ) := by
        rw [fractalCellMap_q2_val hb ⟨b, by omega⟩ (multiharmonicBasis b (k - ℓ) 0)]
        simp only [hb_ne_b1, ↓reduceIte, hkℓ]
        rw [polyCellP_def, ← mul_assoc, hsc_inv, one_mul]
      have hL_q1 : (laplacianScale b) ^ ℓ *
          multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b ⟨b, by omega⟩ (q1Fractal b)) =
          if ℓ = k then (laplacianScale b) ^ k else 0 := by
        rw [fractalCellMap_q1_val hb ⟨b, by omega⟩ (multiharmonicBasis b (k - ℓ) 0)]
        simp only [↓reduceIte]
        by_cases hlk : ℓ = k
        · subst hlk
          rw [Nat.sub_self, multiharmonicBasis_zero_q1 hb 0]
          simp
        · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - ℓ ≠ 0)
          rw [hd, multiharmonicBasis_succ_q1 hb]
          simp [hlk]
      simp only [hR_c1, hR_c2, hL_c1, hL_c2, ↓reduceIte, zero_mul, one_mul, add_zero, zero_add]
      calc
        (laplacianScale b) ^ ℓ * 0 +
          ((laplacianScale b) ^ ℓ *
              (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b ⟨b, by omega⟩ (q1Fractal b)) *
                  polyInnerB b ℓ +
                multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b ⟨b, by omega⟩ (q2Fractal b)) *
                  polyInnerA b ℓ) +
            (b : ℝ) *
              ((laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
                (polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
                  polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ))) =
          ((laplacianScale b) ^ ℓ *
              multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b ⟨b, by omega⟩ (q1Fractal b))) *
            polyInnerB b ℓ +
          (laplacianScale b) ^ ℓ *
            multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b ⟨b, by omega⟩ (q2Fractal b)) *
            polyInnerA b ℓ +
          (b : ℝ) *
            ((laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
              (polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
                polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ)) := by ring
        _ = (if ℓ = k then (laplacianScale b) ^ k * polyInnerB b k else 0) +
              (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
                (((b : ℝ) + 1) * polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
                  (b : ℝ) * polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ) := by
          rw [hL_q1, hL_q2]
          by_cases hlk : ℓ = k
          · rw [hlk]
            have hsub0 : j - 1 - k = 0 := by omega
            simp only [↓reduceIte, hsub0, CharP.cast_eq_zero, neg_zero, zpow_zero, one_mul]
            ring
          · simp only [hlk, ↓reduceIte]
            ring
    rw [Finset.sum_congr rfl hterm_L, Finset.sum_add_distrib,
      Finset.sum_ite_eq' (Finset.range j) k (fun _ ↦ (laplacianScale b) ^ k * polyInnerB b k)]
    have hk_mem : k ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    simp only [hk_mem, ↓reduceIte]
    rfl
  · rw [hmeas_x (innerRightVertex b 0), Finset.sum_comm, hk_succ]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_lt : ℓ < j := Finset.mem_range.mp hℓ
    have hkℓ : k - ℓ = j - 1 - ℓ := rfl
    have hsc_inv : (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
        (laplacianScale b) ^ (j - 1 - ℓ) = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hscale_ne)]
    rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hmid : ∀ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
        (laplacianScale b) ^ ℓ *
          ((if cellMap b 0 i (q1Vertex b 0) = innerRightVertex b 0 then (1 : ℝ) else 0) *
              (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                  polyInnerA b ℓ +
                multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                  polyInnerB b ℓ) +
            (if cellMap b 0 i (q2Vertex b 0) = innerRightVertex b 0 then (1 : ℝ) else 0) *
              (multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) *
                  polyInnerB b ℓ +
                multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) *
                  polyInnerA b ℓ)) =
        (laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
          (polyCellP b (j - 1 - ℓ) * polyInnerB b ℓ +
           polyCellQ b (j - 1 - ℓ) * polyInnerA b ℓ) := by
      intro i hi
      have hilt : i.val < b := (Finset.mem_filter.mp hi).2
      have hc1 : cellMap b 0 i (q1Vertex b 0) ≠ innerRightVertex b 0 := by
        rw [cellMap_middle_q1 b 0 i hilt]
        exact innerLeftVertex_ne_innerRightVertex b 0
      have hc2 : cellMap b 0 i (q2Vertex b 0) = innerRightVertex b 0 :=
        cellMap_middle_q2 b 0 i hilt
      have hq1 : multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q1Fractal b)) =
          (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) * polyCellP b (j - 1 - ℓ) := by
        rw [fractalCellMap_q1_val hb i (multiharmonicBasis b (k - ℓ) 0)]
        simp only [Nat.ne_of_lt hilt, Nat.ne_of_lt (by omega : i.val < b + 1), ↓reduceIte, hkℓ]
        rw [polyCellP_def, ← mul_assoc, hsc_inv, one_mul]
      have hq2 : multiharmonicBasis b (k - ℓ) 0 (fractalCellMap b i (q2Fractal b)) =
          (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) * polyCellQ b (j - 1 - ℓ) := by
        rw [fractalCellMap_q2_val hb i (multiharmonicBasis b (k - ℓ) 0)]
        simp only [Nat.ne_of_lt hilt, Nat.ne_of_lt (by omega : i.val < b + 1), ↓reduceIte, hkℓ]
        rw [polyCellQ_def, ← mul_assoc, hsc_inv, one_mul]
      simp only [hc1, hc2, ↓reduceIte, one_mul, zero_mul, zero_add, hq1, hq2]
      ring
    rw [Finset.sum_congr rfl hmid, Finset.sum_const, hcard, nsmul_eq_mul]
    have hR_c1 : cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0) = innerRightVertex b 0 := rfl
    have hR_c2 : cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0) ≠ innerRightVertex b 0 :=
      hR_ne_q2.symm
    have hL_c1 : cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0) ≠ innerRightVertex b 0 :=
      hq1_ne_R
    have hL_c2 : cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0) ≠ innerRightVertex b 0 :=
      innerLeftVertex_ne_innerRightVertex b 0
    have hR_q1 : multiharmonicBasis b (k - ℓ) 0
        (fractalCellMap b ⟨b + 1, by omega⟩ (q1Fractal b)) =
        (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) * polyCellQ b (j - 1 - ℓ) := by
      rw [fractalCellMap_q1_val hb ⟨b + 1, by omega⟩ (multiharmonicBasis b (k - ℓ) 0)]
      simp only [hb1_ne_b, ↓reduceIte, hkℓ]
      rw [polyCellQ_def, ← mul_assoc, hsc_inv, one_mul]
    have hR_q2 : multiharmonicBasis b (k - ℓ) 0
        (fractalCellMap b ⟨b + 1, by omega⟩ (q2Fractal b)) = 0 := by
      rw [fractalCellMap_q2_val hb ⟨b + 1, by omega⟩ (multiharmonicBasis b (k - ℓ) 0)]
      simp only [↓reduceIte]
      cases hkl : k - ℓ with
      | zero => exact multiharmonicBasis_zero_q2 hb 0
      | succ d => exact multiharmonicBasis_succ_q2 hb d 0
    simp only [hR_c1, hR_c2, hL_c1, hL_c2, ↓reduceIte, zero_mul, one_mul, add_zero, hR_q1, hR_q2]
    ring

/-- **Theorem 3.4** (`Theorem recurvaluesgraphs`, `Equation \eqref{recpjqj}`):
for any $j > 0$, the scaled junction evaluations $p_j$ and $q_j$ satisfy
$$(2b + 1) p_j = -\sum_{\ell=0}^{j-1} \left(\frac{r}{b+2}\right)^{2(\ell+1)}
  \Bigl[p_{j-\ell-1}\bigl((b+1)^2 a_\ell + b^2 b_\ell\bigr) +
    b(b+1) q_{j-\ell-1}(a_\ell + b_\ell)\Bigr] -
  \left(\frac{r}{b+2}\right)^{2j} (b + 1) b_{j-1},$$
$$(2b + 1) q_j = -\sum_{\ell=0}^{j-1} \left(\frac{r}{b+2}\right)^{2(\ell+1)}
  \Bigl[b(b+1) p_{j-\ell-1}(a_\ell + b_\ell) +
    q_{j-\ell-1}\bigl((b+1)^2 a_\ell + b^2 b_\ell\bigr)\Bigr] -
  \left(\frac{r}{b+2}\right)^{2j} b b_{j-1}.$$ -/
theorem polyCellPQ_recurrence {b : ℕ} (hb : 1 ≤ b) (j : ℕ) (hj : 1 ≤ j) :
    (2 * (b : ℝ) + 1) * polyCellP b j =
      -(∑ ℓ ∈ Finset.range j,
        (laplacianScale b) ^ (2 * (ℓ + 1)) *
          (polyCellP b (j - ℓ - 1) *
              (((b : ℝ) + 1) ^ 2 * polyInnerA b ℓ + (b : ℝ) ^ 2 * polyInnerB b ℓ) +
           (b : ℝ) * ((b : ℝ) + 1) * polyCellQ b (j - ℓ - 1) *
              (polyInnerA b ℓ + polyInnerB b ℓ))) -
      (laplacianScale b) ^ (2 * j) * (((b : ℝ) + 1) * polyInnerB b (j - 1)) ∧
    (2 * (b : ℝ) + 1) * polyCellQ b j =
      -(∑ ℓ ∈ Finset.range j,
        (laplacianScale b) ^ (2 * (ℓ + 1)) *
          ((b : ℝ) * ((b : ℝ) + 1) * polyCellP b (j - ℓ - 1) *
              (polyInnerA b ℓ + polyInnerB b ℓ) +
           polyCellQ b (j - ℓ - 1) *
              (((b : ℝ) + 1) ^ 2 * polyInnerA b ℓ + (b : ℝ) ^ 2 * polyInnerB b ℓ))) -
      (laplacianScale b) ^ (2 * j) * ((b : ℝ) * polyInnerB b (j - 1)) := by
  have h2b1_pos : (0 : ℝ) < 2 * (b : ℝ) + 1 := by positivity
  have hb2_pos : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have hr_pos : 0 < renormConst b := renormConst_pos hb
  have hscale_pos : 0 < laplacianScale b := by
    rw [laplacianScale_def, renormConst_def, measureWeight_def]
    positivity
  let k := j - 1
  have hk_succ : k + 1 = j := Nat.sub_add_cancel hj
  obtain ⟨hpL, hpR⟩ := multiharmonicBasis_inner_tent1 hb k
  rw [hk_succ] at hpL hpR
  obtain ⟨heL, heR⟩ := multiharmonicBasis_inner_tent1_expand hb j hj
  have hscale_rel : (laplacianScale b) ^ j * (renormConst b / ((b : ℝ) + 2)) =
      (laplacianScale b) ^ (j + 1) := by
    rw [laplacianScale_def, measureWeight_def, pow_succ']
    ring
  have hscale_2j : (laplacianScale b) ^ (j + 1) * (laplacianScale b) ^ (j - 1) =
      (laplacianScale b) ^ (2 * j) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow_term : ∀ ℓ ∈ Finset.range j,
      (laplacianScale b) ^ (j + 1) *
        ((laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ))) =
      (laplacianScale b) ^ (2 * (ℓ + 1)) := by
    intro ℓ hℓ
    have hℓ_lt : ℓ < j := Finset.mem_range.mp hℓ
    rw [zpow_neg, zpow_natCast]
    have hexp : j + 1 + ℓ = 2 * (ℓ + 1) + (j - 1 - ℓ) := by omega
    calc
      (laplacianScale b) ^ (j + 1) *
          ((laplacianScale b) ^ ℓ * ((laplacianScale b) ^ (j - 1 - ℓ))⁻¹) =
        ((laplacianScale b) ^ (j + 1 + ℓ)) * ((laplacianScale b) ^ (j - 1 - ℓ))⁻¹ := by
        rw [pow_add]; ring
      _ = ((laplacianScale b) ^ (2 * (ℓ + 1)) * (laplacianScale b) ^ (j - 1 - ℓ)) *
            ((laplacianScale b) ^ (j - 1 - ℓ))⁻¹ := by
        rw [hexp, pow_add]
      _ = (laplacianScale b) ^ (2 * (ℓ + 1)) :=
        mul_inv_cancel_right₀ (pow_ne_zero _ hscale_pos.ne') _
  set L1 := ∫ p, multiharmonicBasis b (j - 1) 0 p *
    tentFunction b 1 (innerLeftVertex b 0) p ∂(selfSimilarMeasure b)
  set L2 := ∫ p, multiharmonicBasis b (j - 1) 0 p *
    tentFunction b 1 (innerRightVertex b 0) p ∂(selfSimilarMeasure b)
  have hsolve1 : (2 * (b : ℝ) + 1) *
      multiharmonicBasis b j 0 (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b) =
      -(renormConst b * (((b : ℝ) + 1) * L1 + (b : ℝ) * L2)) := by
    rw [hpL, hpR]
    field_simp [hr_pos.ne', h2b1_pos.ne']
    ring
  have hsolve2 : (2 * (b : ℝ) + 1) *
      multiharmonicBasis b j 0 (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b) =
      -(renormConst b * ((b : ℝ) * L1 + ((b : ℝ) + 1) * L2)) := by
    rw [hpL, hpR]
    field_simp [hr_pos.ne', h2b1_pos.ne']
    ring
  refine ⟨?_, ?_⟩
  · have h1 : (2 * (b : ℝ) + 1) * polyCellP b j =
        -((laplacianScale b) ^ (j + 1) *
          (((b : ℝ) + 1) * (((b : ℝ) + 2) * L1) + (b : ℝ) * (((b : ℝ) + 2) * L2))) := by
      rw [polyCellP_def]
      calc
        (2 * (b : ℝ) + 1) * ((laplacianScale b) ^ j *
            multiharmonicBasis b j 0
              (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b)) =
          (laplacianScale b) ^ j * ((2 * (b : ℝ) + 1) *
            multiharmonicBasis b j 0
              (toVertexStar b 1 (innerLeftVertex b 0) : BubbleDiamondFractal b)) := by ring
        _ = (laplacianScale b) ^ j *
              (-(renormConst b * (((b : ℝ) + 1) * L1 + (b : ℝ) * L2))) := by rw [hsolve1]
        _ = -(((laplacianScale b) ^ j * (renormConst b / ((b : ℝ) + 2))) *
              (((b : ℝ) + 1) * (((b : ℝ) + 2) * L1) + (b : ℝ) * (((b : ℝ) + 2) * L2))) := by
          field_simp [hb2_pos.ne']
        _ = _ := by rw [hscale_rel]
    have hsum_comb :
        (∑ ℓ ∈ Finset.range j,
          (laplacianScale b) ^ (j + 1) *
            (((b : ℝ) + 1) * ((laplacianScale b) ^ ℓ *
                (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
                (((b : ℝ) + 1) * polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
                  (b : ℝ) * polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ))) +
         ∑ ℓ ∈ Finset.range j,
          (laplacianScale b) ^ (j + 1) *
            ((b : ℝ) * ((laplacianScale b) ^ ℓ *
              (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
              ((b : ℝ) * polyCellP b (j - 1 - ℓ) * polyInnerB b ℓ +
                ((b : ℝ) + 1) * polyCellQ b (j - 1 - ℓ) * polyInnerA b ℓ)))) =
        ∑ ℓ ∈ Finset.range j,
          (laplacianScale b) ^ (2 * (ℓ + 1)) *
            (polyCellP b (j - ℓ - 1) *
                (((b : ℝ) + 1) ^ 2 * polyInnerA b ℓ + (b : ℝ) ^ 2 * polyInnerB b ℓ) +
             (b : ℝ) * ((b : ℝ) + 1) * polyCellQ b (j - ℓ - 1) *
                (polyInnerA b ℓ + polyInnerB b ℓ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hpt := hpow_term ℓ hℓ
      have hsub : j - 1 - ℓ = j - ℓ - 1 := by omega
      calc
        (laplacianScale b) ^ (j + 1) *
            (((b : ℝ) + 1) * ((laplacianScale b) ^ ℓ *
                (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
                (((b : ℝ) + 1) * polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
                  (b : ℝ) * polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ))) +
          (laplacianScale b) ^ (j + 1) *
            ((b : ℝ) * ((laplacianScale b) ^ ℓ *
              (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
              ((b : ℝ) * polyCellP b (j - 1 - ℓ) * polyInnerB b ℓ +
                ((b : ℝ) + 1) * polyCellQ b (j - 1 - ℓ) * polyInnerA b ℓ))) =
          ((laplacianScale b) ^ (j + 1) *
              ((laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)))) *
            (polyCellP b (j - 1 - ℓ) *
                (((b : ℝ) + 1) ^ 2 * polyInnerA b ℓ + (b : ℝ) ^ 2 * polyInnerB b ℓ) +
              (b : ℝ) * ((b : ℝ) + 1) * polyCellQ b (j - 1 - ℓ) *
                (polyInnerA b ℓ + polyInnerB b ℓ)) := by ring
        _ = _ := by rw [hpt, hsub]
    rw [h1, heL, heR, mul_add ((b : ℝ) + 1), Finset.mul_sum, Finset.mul_sum,
      mul_add ((laplacianScale b) ^ (j + 1)), mul_add ((laplacianScale b) ^ (j + 1)),
      Finset.mul_sum, Finset.mul_sum, add_assoc, hsum_comb,
      mul_left_comm ((laplacianScale b) ^ (j + 1)),
      ← mul_assoc ((laplacianScale b) ^ (j + 1)), hscale_2j]
    ring
  · have h2 : (2 * (b : ℝ) + 1) * polyCellQ b j =
        -((laplacianScale b) ^ (j + 1) *
          ((b : ℝ) * (((b : ℝ) + 2) * L1) + ((b : ℝ) + 1) * (((b : ℝ) + 2) * L2))) := by
      rw [polyCellQ_def]
      calc
        (2 * (b : ℝ) + 1) * ((laplacianScale b) ^ j *
            multiharmonicBasis b j 0
              (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b)) =
          (laplacianScale b) ^ j * ((2 * (b : ℝ) + 1) *
            multiharmonicBasis b j 0
              (toVertexStar b 1 (innerRightVertex b 0) : BubbleDiamondFractal b)) := by ring
        _ = (laplacianScale b) ^ j *
              (-(renormConst b * ((b : ℝ) * L1 + ((b : ℝ) + 1) * L2))) := by rw [hsolve2]
        _ = -(((laplacianScale b) ^ j * (renormConst b / ((b : ℝ) + 2))) *
              ((b : ℝ) * (((b : ℝ) + 2) * L1) + ((b : ℝ) + 1) * (((b : ℝ) + 2) * L2))) := by
          field_simp [hb2_pos.ne']
        _ = _ := by rw [hscale_rel]
    have hsum_comb :
        (∑ ℓ ∈ Finset.range j,
          (laplacianScale b) ^ (j + 1) *
            ((b : ℝ) * ((laplacianScale b) ^ ℓ *
              (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
              (((b : ℝ) + 1) * polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
                (b : ℝ) * polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ))) +
         ∑ ℓ ∈ Finset.range j,
          (laplacianScale b) ^ (j + 1) *
            (((b : ℝ) + 1) * ((laplacianScale b) ^ ℓ *
              (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
              ((b : ℝ) * polyCellP b (j - 1 - ℓ) * polyInnerB b ℓ +
                ((b : ℝ) + 1) * polyCellQ b (j - 1 - ℓ) * polyInnerA b ℓ)))) =
        ∑ ℓ ∈ Finset.range j,
          (laplacianScale b) ^ (2 * (ℓ + 1)) *
            ((b : ℝ) * ((b : ℝ) + 1) * polyCellP b (j - ℓ - 1) *
                (polyInnerA b ℓ + polyInnerB b ℓ) +
             polyCellQ b (j - ℓ - 1) *
                (((b : ℝ) + 1) ^ 2 * polyInnerA b ℓ + (b : ℝ) ^ 2 * polyInnerB b ℓ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      have hpt := hpow_term ℓ hℓ
      have hsub : j - 1 - ℓ = j - ℓ - 1 := by omega
      calc
        (laplacianScale b) ^ (j + 1) *
            ((b : ℝ) * ((laplacianScale b) ^ ℓ *
              (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
              (((b : ℝ) + 1) * polyCellP b (j - 1 - ℓ) * polyInnerA b ℓ +
                (b : ℝ) * polyCellQ b (j - 1 - ℓ) * polyInnerB b ℓ))) +
          (laplacianScale b) ^ (j + 1) *
            (((b : ℝ) + 1) * ((laplacianScale b) ^ ℓ *
              (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)) *
              ((b : ℝ) * polyCellP b (j - 1 - ℓ) * polyInnerB b ℓ +
                ((b : ℝ) + 1) * polyCellQ b (j - 1 - ℓ) * polyInnerA b ℓ))) =
          ((laplacianScale b) ^ (j + 1) *
              ((laplacianScale b) ^ ℓ * (laplacianScale b) ^ (-((j - 1 - ℓ : ℕ) : ℤ)))) *
            ((b : ℝ) * ((b : ℝ) + 1) * polyCellP b (j - 1 - ℓ) *
                (polyInnerA b ℓ + polyInnerB b ℓ) +
              polyCellQ b (j - 1 - ℓ) *
                (((b : ℝ) + 1) ^ 2 * polyInnerA b ℓ + (b : ℝ) ^ 2 * polyInnerB b ℓ)) := by ring
        _ = _ := by rw [hpt, hsub]
    rw [h2, heL, heR, mul_add (b : ℝ), Finset.mul_sum, Finset.mul_sum,
      mul_add ((laplacianScale b) ^ (j + 1)), mul_add ((laplacianScale b) ^ (j + 1)),
      Finset.mul_sum, Finset.mul_sum, add_assoc, hsum_comb,
      mul_left_comm ((laplacianScale b) ^ (j + 1)),
      ← mul_assoc ((laplacianScale b) ^ (j + 1)), hscale_2j]
    ring

end Papers.arxiv_2411_16881
