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

public import Papers.arxiv_2411_16881.DirichletExistence
public import Papers.arxiv_2411_16881.Multiharmonic

/-!
# Converse of the Pointwise Laplacian Limit Formula on $K_b$

This module formalizes the converse statement of Proposition 2.7 (`prop:laplacianscaling`) of
Axinn, Osborne, Okoudjou, Rigatti, and Shi (`arXiv:2411.16881v1`): if $u, f : K_b \to \mathbb{R}$
are continuous and the rescaled graph Laplacians
$2 \left(\frac{r}{b+2}\right)^{-m} \Delta_m u$ converge uniformly on $V_* \setminus V_0$ to $f$,
then $u \in \mathrm{dom}\,\Delta$ and $\Delta u = f$.
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

private theorem card_bdVertex_le (b : ℕ) :
    (m : ℕ) → Fintype.card (BDVertex b m) ≤ 2 * (b + 2) ^ m
  | 0 => by
      change Fintype.card (Unit ⊕ Unit) ≤ 2 * (b + 2) ^ 0
      simp
  | m + 1 => by
      have hsurj : Function.Surjective
          (Quotient.mk (bdStepSetoid b (bdLevel b m)) :
            Fin (b + 2) × BDVertex b m → BDVertex b (m + 1)) :=
        Quotient.mk_surjective
      calc
        Fintype.card (BDVertex b (m + 1)) ≤ Fintype.card (Fin (b + 2) × BDVertex b m) :=
          Fintype.card_le_of_surjective _ hsurj
        _ = (b + 2) * Fintype.card (BDVertex b m) := by simp
        _ ≤ (b + 2) * (2 * (b + 2) ^ m) := Nat.mul_le_mul_left _ (card_bdVertex_le b m)
        _ = 2 * (b + 2) ^ (m + 1) := by rw [pow_succ]; ring

private theorem cauchy_schwarz_spine {b : ℕ} (hb : 1 ≤ b) (a c d : ℝ) :
    (a + d + c) ^ 2 ≤ (renormConst b)⁻¹ * (a ^ 2 + (b : ℝ) * d ^ 2 + c ^ 2) := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  have hdiff :
      0 ≤ (a - (b : ℝ) * d) ^ 2 + (c - (b : ℝ) * d) ^ 2 + (b : ℝ) * (a - c) ^ 2 := by
    positivity
  have hmul : (b : ℝ) * (a + d + c) ^ 2 ≤
      (2 * (b : ℝ) + 1) * (a ^ 2 + (b : ℝ) * d ^ 2 + c ^ 2) := by
    linarith [show (2 * (b : ℝ) + 1) * (a ^ 2 + (b : ℝ) * d ^ 2 + c ^ 2) -
        (b : ℝ) * (a + d + c) ^ 2 =
        (a - (b : ℝ) * d) ^ 2 + (c - (b : ℝ) * d) ^ 2 + (b : ℝ) * (a - c) ^ 2 by ring]
  change (a + d + c) ^ 2 ≤ ((b : ℝ) / (2 * (b : ℝ) + 1))⁻¹ * (a ^ 2 + (b : ℝ) * d ^ 2 + c ^ 2)
  rw [inv_div]
  calc
    (a + d + c) ^ 2 = ((b : ℝ) * (a + d + c) ^ 2) / (b : ℝ) :=
      (mul_div_cancel_left₀ _ hb_pos.ne').symm
    _ ≤ ((2 * (b : ℝ) + 1) * (a ^ 2 + (b : ℝ) * d ^ 2 + c ^ 2)) / (b : ℝ) :=
      div_le_div_of_nonneg_right hmul hb_pos.le
    _ = (2 * (b : ℝ) + 1) / (b : ℝ) * (a ^ 2 + (b : ℝ) * d ^ 2 + c ^ 2) :=
      (div_mul_eq_mul_div _ _ _).symm

private theorem sq_sub_q1_le_graphEnergyLevel {b : ℕ} (hb : 1 ≤ b) :
    (m : ℕ) → (f : BDVertex b m → ℝ) → ∀ u : BDVertex b m,
      (f u - f (q1Vertex b m)) ^ 2 ≤ graphEnergyLevel b m f
  | 0, f, u => by
      fin_cases u
      · change (f (q1Vertex b 0) - f (q1Vertex b 0)) ^ 2 ≤ _
        simp [graphEnergyLevel_nonneg hb 0 f]
      · change (f (q2Vertex b 0) - f (q1Vertex b 0)) ^ 2 ≤ _
        rw [graphEnergyLevel_zero]
        linarith [show (f (q2Vertex b 0) - f (q1Vertex b 0)) ^ 2 =
          (f (q1Vertex b 0) - f (q2Vertex b 0)) ^ 2 by ring]
  | k + 1, f, u => by
      have hr_pos : 0 < renormConst b := renormConst_pos hb
      have hr_inv_nonneg : 0 ≤ (renormConst b)⁻¹ := inv_nonneg.mpr hr_pos.le
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      have hd_sq : (f (innerRightVertex b k) - f (innerLeftVertex b k)) ^ 2 * (b : ℝ) ≤
          ∑ j ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
            graphEnergyLevel b k (f ∘ cellMap b k j) := by
        have hterm : ∀ j ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
            (f (innerRightVertex b k) - f (innerLeftVertex b k)) ^ 2 ≤
              graphEnergyLevel b k (f ∘ cellMap b k j) := by
          intro j hj
          have hj_lt : j.val < b := (Finset.mem_filter.mp hj).2
          rw [← cellMap_middle_q2 b k j hj_lt, ← cellMap_middle_q1 b k j hj_lt]
          exact sq_sub_q1_le_graphEnergyLevel hb k (f ∘ cellMap b k j) (q2Vertex b k)
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_const] at hsum
        have hcard : (Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b)).card = b := by
          have hbij : Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b) =
              (Finset.range b).attach.image (fun x ↦
                ⟨x.1, Nat.lt_trans (Finset.mem_range.mp x.2) (by omega)⟩) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            constructor
            · intro hx; exact ⟨x.1, hx, Fin.ext rfl⟩
            · rintro ⟨a, ha, rfl⟩; exact ha
          rw [hbij, Finset.card_image_of_injective _ fun x y hxy ↦
            Subtype.ext (congrArg Fin.val hxy), Finset.card_attach, Finset.card_range]
        rw [hcard, nsmul_eq_mul, mul_comm] at hsum
        exact hsum
      have hc_sq : (f (innerLeftVertex b k) - f (q1Vertex b (k + 1))) ^ 2 ≤
          graphEnergyLevel b k (f ∘ cellMap b k ⟨b, by omega⟩) := by
        rw [← cellMap_left_q1 b k]
        exact sq_sub_q1_le_graphEnergyLevel hb k (f ∘ cellMap b k ⟨b, by omega⟩) (q2Vertex b k)
      refine Quotient.inductionOn u fun ⟨i, w⟩ ↦ ?_
      change (f (cellMap b k i w) - f (q1Vertex b (k + 1))) ^ 2 ≤ graphEnergyLevel b (k + 1) f
      by_cases hib : i.val = b
      · have hi : i = ⟨b, by omega⟩ := Fin.ext hib
        rw [hi, ← cellMap_left_q1 b k]
        calc
          (f (cellMap b k ⟨b, by omega⟩ w) -
              f (cellMap b k ⟨b, by omega⟩ (q1Vertex b k))) ^ 2 ≤
              graphEnergyLevel b k (f ∘ cellMap b k ⟨b, by omega⟩) :=
            sq_sub_q1_le_graphEnergyLevel hb k (f ∘ cellMap b k ⟨b, by omega⟩) w
          _ ≤ ∑ j : Fin (b + 2), graphEnergyLevel b k (f ∘ cellMap b k j) :=
            Finset.single_le_sum
              (f := fun j : Fin (b + 2) ↦ graphEnergyLevel b k (f ∘ cellMap b k j))
              (fun _ _ ↦ graphEnergyLevel_nonneg hb k _) (Finset.mem_univ _)
          _ ≤ (renormConst b)⁻¹ *
                ∑ j : Fin (b + 2), graphEnergyLevel b k (f ∘ cellMap b k j) :=
            le_mul_of_one_le_left
              (Finset.sum_nonneg fun _ _ ↦ graphEnergyLevel_nonneg hb k _)
              ((one_le_inv₀ hr_pos).mpr ((renormConst_lt_half b).trans (by norm_num)).le)
          _ = graphEnergyLevel b (k + 1) f := (graphEnergyLevel_succ hb k f).symm
      · by_cases hilt : i.val < b
        · set a := f (cellMap b k i w) - f (innerLeftVertex b k)
          set c := f (innerLeftVertex b k) - f (q1Vertex b (k + 1))
          have ha_sq : a ^ 2 ≤ graphEnergyLevel b k (f ∘ cellMap b k i) := by
            dsimp only [a]
            rw [← cellMap_middle_q1 b k i hilt]
            exact sq_sub_q1_le_graphEnergyLevel hb k (f ∘ cellMap b k i) w
          have hsub_pair :
              graphEnergyLevel b k (f ∘ cellMap b k i) +
                graphEnergyLevel b k (f ∘ cellMap b k ⟨b, by omega⟩) ≤
              ∑ j : Fin (b + 2), graphEnergyLevel b k (f ∘ cellMap b k j) := by
            have hne : i ≠ ⟨b, by omega⟩ := fun h ↦ hib (congrArg Fin.val h)
            have hpair : ({i, ⟨b, by omega⟩} : Finset (Fin (b + 2))) ⊆ Finset.univ :=
              Finset.subset_univ _
            have hsum_sub := Finset.sum_le_sum_of_subset_of_nonneg
              (f := fun j : Fin (b + 2) ↦ graphEnergyLevel b k (f ∘ cellMap b k j)) hpair
              (fun _ _ _ ↦ graphEnergyLevel_nonneg hb k _)
            rwa [Finset.sum_pair hne] at hsum_sub
          calc
            (f (cellMap b k i w) - f (q1Vertex b (k + 1))) ^ 2 = (a + 0 + c) ^ 2 := by
              dsimp only [a, c]; ring
            _ ≤ (renormConst b)⁻¹ * (a ^ 2 + (b : ℝ) * 0 ^ 2 + c ^ 2) :=
              cauchy_schwarz_spine hb a c 0
            _ ≤ (renormConst b)⁻¹ *
                  (graphEnergyLevel b k (f ∘ cellMap b k i) +
                    graphEnergyLevel b k (f ∘ cellMap b k ⟨b, by omega⟩)) := by
              refine mul_le_mul_of_nonneg_left ?_ hr_inv_nonneg
              linarith
            _ ≤ (renormConst b)⁻¹ *
                  ∑ j : Fin (b + 2), graphEnergyLevel b k (f ∘ cellMap b k j) :=
              mul_le_mul_of_nonneg_left hsub_pair hr_inv_nonneg
            _ = graphEnergyLevel b (k + 1) f := (graphEnergyLevel_succ hb k f).symm
        · have hib1 : i.val = b + 1 := by have := i.2; omega
          have hi : i = ⟨b + 1, by omega⟩ := Fin.ext hib1
          rw [hi]
          set a := f (cellMap b k ⟨b + 1, by omega⟩ w) - f (innerRightVertex b k)
          set d := f (innerRightVertex b k) - f (innerLeftVertex b k)
          set c := f (innerLeftVertex b k) - f (q1Vertex b (k + 1))
          have ha_sq : a ^ 2 ≤ graphEnergyLevel b k (f ∘ cellMap b k ⟨b + 1, by omega⟩) := by
            dsimp only [a]
            exact sq_sub_q1_le_graphEnergyLevel hb k (f ∘ cellMap b k ⟨b + 1, by omega⟩) w
          have hsum_all :
              graphEnergyLevel b k (f ∘ cellMap b k ⟨b + 1, by omega⟩) +
                (∑ j ∈ Finset.univ.filter (fun r : Fin (b + 2) ↦ r.val < b),
                  graphEnergyLevel b k (f ∘ cellMap b k j)) +
                graphEnergyLevel b k (f ∘ cellMap b k ⟨b, by omega⟩) =
              ∑ j : Fin (b + 2), graphEnergyLevel b k (f ∘ cellMap b k j) := by
            let sMid := Finset.univ.filter (fun r : Fin (b + 2) ↦ r.val < b)
            have hdisj1 : Disjoint ({⟨b + 1, by omega⟩} : Finset (Fin (b + 2))) sMid := by
              rw [Finset.disjoint_singleton_left, Finset.mem_filter]
              omega
            have hdisj2 : Disjoint ({⟨b + 1, by omega⟩} ∪ sMid) ({⟨b, by omega⟩}) := by
              rw [Finset.disjoint_singleton_right, Finset.mem_union, Finset.mem_singleton,
                Finset.mem_filter]
              rintro (h | ⟨_, h⟩)
              · exact Nat.succ_ne_self b (congrArg Fin.val h).symm
              · exact Nat.lt_irrefl b h
            have huniv : (Finset.univ : Finset (Fin (b + 2))) =
                ({⟨b + 1, by omega⟩} ∪ sMid) ∪ {⟨b, by omega⟩} := by
              ext r
              simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
                Finset.mem_univ, true_iff, sMid, true_and]
              have hr := r.2
              by_cases hr1 : r.val = b + 1
              · left; left; exact Fin.ext hr1
              · by_cases hr2 : r.val = b
                · right; exact Fin.ext hr2
                · left; right; omega
            conv_rhs => rw [huniv]
            rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1,
              Finset.sum_singleton, Finset.sum_singleton]
          calc
            (f (cellMap b k ⟨b + 1, by omega⟩ w) - f (q1Vertex b (k + 1))) ^ 2 =
                (a + d + c) ^ 2 := by dsimp only [a, d, c]; ring
            _ ≤ (renormConst b)⁻¹ * (a ^ 2 + (b : ℝ) * d ^ 2 + c ^ 2) :=
              cauchy_schwarz_spine hb a c d
            _ ≤ (renormConst b)⁻¹ *
                  (graphEnergyLevel b k (f ∘ cellMap b k ⟨b + 1, by omega⟩) +
                    (∑ j ∈ Finset.univ.filter (fun r : Fin (b + 2) ↦ r.val < b),
                      graphEnergyLevel b k (f ∘ cellMap b k j)) +
                    graphEnergyLevel b k (f ∘ cellMap b k ⟨b, by omega⟩)) := by
              refine mul_le_mul_of_nonneg_left ?_ hr_inv_nonneg
              linarith [show (b : ℝ) * d ^ 2 = d ^ 2 * (b : ℝ) by ring]
            _ = graphEnergyLevel b (k + 1) f := by
              rw [hsum_all, graphEnergyLevel_succ hb k f]

private theorem harmonicBasis01_q1_val {b : ℕ} (hb : 1 ≤ b) :
    harmonicBasis01 b (q1Fractal b) = 1 := by
  change tentFunction b 0 (q1Vertex b 0) (q1Star b : BubbleDiamondFractal b) = 1
  rw [← toVertexStar_q1Vertex b 0, tentFunction_toVertexStar hb 0]
  simp

private theorem harmonicBasis02_q1_val {b : ℕ} (hb : 1 ≤ b) :
    harmonicBasis02 b (q1Fractal b) = 0 := by
  change tentFunction b 0 (q2Vertex b 0) (q1Star b : BubbleDiamondFractal b) = 0
  rw [← toVertexStar_q1Vertex b 0, tentFunction_toVertexStar hb 0]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (q1Vertex_ne_q2Vertex b 0)

private theorem harmonicBasis01_q2_val {b : ℕ} (hb : 1 ≤ b) :
    harmonicBasis01 b (q2Fractal b) = 0 := by
  change tentFunction b 0 (q1Vertex b 0) (q2Star b : BubbleDiamondFractal b) = 0
  rw [← toVertexStar_q2Vertex b 0, tentFunction_toVertexStar hb 0]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm (q1Vertex_ne_q2Vertex b 0)

private theorem harmonicBasis02_q2_val {b : ℕ} (hb : 1 ≤ b) :
    harmonicBasis02 b (q2Fractal b) = 1 := by
  change tentFunction b 0 (q2Vertex b 0) (q2Star b : BubbleDiamondFractal b) = 1
  rw [← toVertexStar_q2Vertex b 0, tentFunction_toVertexStar hb 0]
  simp

private def wordMapVertex (b : ℕ) : (m : ℕ) → (Fin m → Fin (b + 2)) → BDVertex b 0 → BDVertex b m
  | 0, _, v => v
  | k + 1, w, v => cellMap b k (w 0) (wordMapVertex b k (Fin.tail w) v)

private theorem toVertexStar_wordMapVertex (b : ℕ) :
    (m : ℕ) → (w : Fin m → Fin (b + 2)) → (v : BDVertex b 0) →
      toVertexStar b m (wordMapVertex b m w v) =
        wordMapStar b (List.ofFn w) (toVertexStar b 0 v)
  | 0, _, v => rfl
  | k + 1, w, v => by
      simp only [wordMapVertex, List.ofFn_succ, wordMapStar]
      rw [← cellMapStar_toVertexStar, toVertexStar_wordMapVertex b k (Fin.tail w) v]
      rfl

private theorem bdSrc_eq_wordMapVertex (b : ℕ) :
    (m : ℕ) → (e : BDEdge b m) →
      wordMapVertex b m (edgeFunEquiv b m e) (q1Vertex b 0) = bdSrc b m e
  | 0, _ => rfl
  | k + 1, (i, d) => congrArg (cellMap b k i) (bdSrc_eq_wordMapVertex b k d)

private theorem bdDst_eq_wordMapVertex (b : ℕ) :
    (m : ℕ) → (e : BDEdge b m) →
      wordMapVertex b m (edgeFunEquiv b m e) (q2Vertex b 0) = bdDst b m e
  | 0, _ => rfl
  | k + 1, (i, d) => congrArg (cellMap b k i) (bdDst_eq_wordMapVertex b k d)

private theorem tentFunction_wordMap_eq_zero {b : ℕ} (hb : 1 ≤ b) (m : ℕ) (x : BDVertex b m)
    (w : Fin m → Fin (b + 2))
    (hx1 : wordMapVertex b m w (q1Vertex b 0) ≠ x)
    (hx2 : wordMapVertex b m w (q2Vertex b 0) ≠ x)
    (z : BubbleDiamondFractal b) :
    tentFunction b m x (wordMap b (List.ofFn w) z) = 0 := by
  rw [← (edgeFunEquiv b m).apply_symm_apply w, ← edgeWord_eq_ofFn]
  change extendFractal b (harmonicExtStar b m (fun y ↦ if y = x then 1 else 0))
    (wordMap b (edgeWord b m ((edgeFunEquiv b m).symm w)) z) = 0
  rw [harmonicExtStar_wordMap hb]
  have hsrc : bdSrc b m ((edgeFunEquiv b m).symm w) ≠ x := by
    rw [← bdSrc_eq_wordMapVertex, Equiv.apply_symm_apply]
    exact hx1
  have hdst : bdDst b m ((edgeFunEquiv b m).symm w) ≠ x := by
    rw [← bdDst_eq_wordMapVertex, Equiv.apply_symm_apply]
    exact hx2
  simp [hsrc, hdst]

/-- Converse direction of Proposition 2.7 (`prop:laplacianscaling`): if $u, f : K_b \to \mathbb{R}$
are continuous and the rescaled graph Laplacians
$2 \left(\frac{r}{b+2}\right)^{-m} \Delta_m u$ converge uniformly on $V_* \setminus V_0$ to $f$,
then $u \in \mathrm{dom}\,\Delta$ and $\Delta u = f$. -/
theorem hasWeakLaplacian_of_tendsto_graphLaplacian {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hu : Continuous u) (hf : Continuous f)
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ x : BDVertex b m,
      x ≠ q1Vertex b m → x ≠ q2Vertex b m →
        |2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
            graphLaplacian b m (restrictStar u ∘ toVertexStar b m) x -
          f (toVertexStar b m x : BubbleDiamondFractal b)| < ε) :
    HasWeakLaplacian b u f := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  let w : BubbleDiamondFractal b → ℝ :=
    greenOperator b f + u (q1Fractal b) • harmonicBasis01 b + u (q2Fractal b) • harmonicBasis02 b
  have hw_lap : HasWeakLaplacian b w f := by
    have h1 := hasWeakLaplacian_add hb
      (hasWeakLaplacian_add hb (dirichlet_solver hb hf).1
        (hasWeakLaplacian_smul hb (u (q1Fractal b)) (hasWeakLaplacian_harmonicBasis01 hb)))
      (hasWeakLaplacian_smul hb (u (q2Fractal b)) (hasWeakLaplacian_harmonicBasis02 hb))
    convert h1 using 1
    ext p; simp
  have hw_q1 : w (q1Fractal b) = u (q1Fractal b) := by
    simp [w, greenOperator_q1 hb, harmonicBasis01_q1_val hb, harmonicBasis02_q1_val hb]
  have hw_q2 : w (q2Fractal b) = u (q2Fractal b) := by
    simp [w, greenOperator_q2 hb, harmonicBasis01_q2_val hb, harmonicBasis02_q2_val hb]
  let v : BubbleDiamondFractal b → ℝ := u - w
  have hv_cont : Continuous v := hu.sub hw_lap.1.1
  have hv_q1 : v (q1Fractal b) = 0 := sub_eq_zero.mpr hw_q1.symm
  have hv_q2 : v (q2Fractal b) = 0 := sub_eq_zero.mpr hw_q2.symm
  have hv_star_zero : ∀ p : BDVertexStar b, v (p : BubbleDiamondFractal b) = 0 := by
    intro p
    refine Quotient.inductionOn p fun ⟨m₀, x₀⟩ ↦ ?_
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    rw [Real.dist_eq, sub_zero]
    have hb1 : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hb2 : (0 : ℝ) < (b : ℝ) + 2 := by positivity
    have hr : (0 : ℝ) < renormConst b := renormConst_pos hb
    have hε' : 0 < ε / (2 * ((b : ℝ) + 1)) := by positivity
    obtain ⟨N₁, hN₁⟩ := hunif (ε / (2 * ((b : ℝ) + 1))) hε'
    obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf)
      (ε / (4 * ((b : ℝ) + 1))) (by positivity)
    let D : ℝ := 2 * (cellStepDiam b / (1 - renormConst b)) + 1
    have hq1_dist : ∀ z : BubbleDiamondFractal b,
        dist (q1Fractal b) z ≤ cellStepDiam b / (1 - renormConst b) := by
      intro z
      obtain ⟨ω, rfl⟩ := codingMap_surjective hb z
      simpa [codingApprox_zero] using dist_codingApprox_codingMap_le hb ω 0
    have hDpos : 0 < D := by
      have h0 := dist_nonneg.trans (hq1_dist (q1Fractal b))
      dsimp only [D]; linarith
    have hD : ∀ z y : BubbleDiamondFractal b, dist z y ≤ D := by
      intro z y
      calc
        dist z y ≤ dist z (q1Fractal b) + dist (q1Fractal b) y := dist_triangle _ _ _
        _ = dist (q1Fractal b) z + dist (q1Fractal b) y := by rw [dist_comm]
        _ ≤ cellStepDiam b / (1 - renormConst b) + cellStepDiam b / (1 - renormConst b) :=
            add_le_add (hq1_dist z) (hq1_dist y)
        _ ≤ D := by dsimp only [D]; linarith
    have hr_lt_one : renormConst b < 1 := (renormConst_lt_half b).trans (by norm_num)
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (div_pos hδpos hDpos) hr_lt_one
    let m := max m₀ (max N₁ N₂)
    have hm₀ : m₀ ≤ m := le_max_left m₀ _
    have hmN₁ : N₁ ≤ m := (le_max_left N₁ N₂).trans (le_max_right m₀ _)
    have hmN₂ : N₂ ≤ m := (le_max_right N₁ N₂).trans (le_max_right m₀ _)
    let φ : BDVertex b m → ℝ := restrictStar v ∘ toVertexStar b m
    have hφ_q1 : φ (q1Vertex b m) = 0 := by
      change v (toVertexStar b m (q1Vertex b m) : BubbleDiamondFractal b) = 0
      rw [toVertexStar_q1Vertex]
      exact hv_q1
    have hφ_q2 : φ (q2Vertex b m) = 0 := by
      change v (toVertexStar b m (q2Vertex b m) : BubbleDiamondFractal b) = 0
      rw [toVertexStar_q2Vertex]
      exact hv_q2
    have hlap_w : ∀ x : BDVertex b m, x ≠ q1Vertex b m → x ≠ q2Vertex b m →
        |2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
            graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x -
          f (toVertexStar b m x : BubbleDiamondFractal b)| ≤ ε / (2 * ((b : ℝ) + 1)) := by
      intro x hx1 hx2
      have hweak := hw_lap.2.2 (tentFunction b m x) (tentFunction_inEnergyDom hb m x)
        (tentFunction_q1Fractal_eq_zero hb m hx1) (tentFunction_q2Fractal_eq_zero hb m hx2)
      have hpair := energyForm_tentFunction hb m x hw_lap.1.2
      rw [← restrictStar_tentFunction hb m x, energyForm_symm] at hpair
      have hint_eq : ∫ y, f y * tentFunction b m x y ∂(selfSimilarMeasure b) =
          (renormConst b) ^ (-(m : ℤ)) * (bdDeg b m x : ℝ) *
            graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x := by
        linarith [hweak, hpair]
      have hmass : ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) =
          ((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m) :=
        integral_tentFunction_interior hb m x hx1 hx2
      have hmass_pos : 0 < ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) := by
        rw [hmass]; positivity
      have hratio :
          2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
            graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x =
          (∫ y, f y * tentFunction b m x y ∂(selfSimilarMeasure b)) /
            (∫ y, tentFunction b m x y ∂(selfSimilarMeasure b)) := by
        rw [hint_eq, hmass, bdDeg_interior b m x hx1 hx2,
          div_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
        push_cast
        field_simp [hb1.ne', hb2.ne', hr.ne']
      rw [hratio]
      let pₓ : BubbleDiamondFractal b := (toVertexStar b m x : BubbleDiamondFractal b)
      let φdiff : C(BubbleDiamondFractal b, ℝ) :=
        ⟨fun y ↦ (f y - f pₓ) * tentFunction b m x y,
          (hf.sub continuous_const).mul (tentFunction_continuous b m x)⟩
      let φabs : C(BubbleDiamondFractal b, ℝ) :=
        ⟨fun y ↦ (ε / (4 * ((b : ℝ) + 1))) * tentFunction b m x y,
          continuous_const.mul (tentFunction_continuous b m x)⟩
      have hcell_bound : ∀ w₀ : Fin m → Fin (b + 2),
          |∫ z, φdiff (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b)| ≤
            ∫ z, φabs (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b) := by
        intro w₀
        by_cases h1 : wordMapVertex b m w₀ (q1Vertex b 0) = x
        · refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun z ↦ ?_)
          · exact (φdiff.continuous.comp
                (wordMap_lipschitz hb _).continuous).abs.integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · exact (φabs.continuous.comp
                (wordMap_lipschitz hb _).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          · dsimp only [φdiff, φabs, ContinuousMap.coe_mk]
            rw [abs_mul, abs_of_nonneg (tentFunction_nonneg hb m x _)]
            refine mul_le_mul_of_nonneg_right ?_ (tentFunction_nonneg hb m x _)
            have hp_w : pₓ = wordMap b (List.ofFn w₀) (q1Fractal b) := by
              dsimp only [pₓ]
              rw [← h1, toVertexStar_wordMapVertex, toVertexStar_q1Vertex]
              exact (wordMap_coe hb _ (q1Star b)).symm
            have hdist : dist (wordMap b (List.ofFn w₀) z) pₓ < δ := by
              rw [hp_w]
              calc
                dist (wordMap b (List.ofFn w₀) z) (wordMap b (List.ofFn w₀) (q1Fractal b)) ≤
                    (renormConst b) ^ (List.ofFn w₀).length * dist z (q1Fractal b) :=
                  (wordMap_lipschitz hb _).dist_le_mul _ _
                _ = (renormConst b) ^ m * dist z (q1Fractal b) := by simp
                _ ≤ (renormConst b) ^ m * D :=
                  mul_le_mul_of_nonneg_left (hD z (q1Fractal b)) (pow_nonneg hr.le m)
                _ ≤ (renormConst b) ^ N₂ * D :=
                  mul_le_mul_of_nonneg_right
                    (pow_le_pow_of_le_one hr.le hr_lt_one.le hmN₂) hDpos.le
                _ < (δ / D) * D := mul_lt_mul_of_pos_right hN₂ hDpos
                _ = δ := div_mul_cancel₀ δ hDpos.ne'
            exact (hδ hdist).le
        · by_cases h2 : wordMapVertex b m w₀ (q2Vertex b 0) = x
          · refine (abs_integral_le_integral_abs).trans (integral_mono ?_ ?_ fun z ↦ ?_)
            · exact (φdiff.continuous.comp
                  (wordMap_lipschitz hb _).continuous).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            · exact (φabs.continuous.comp
                  (wordMap_lipschitz hb _).continuous).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
            · dsimp only [φdiff, φabs, ContinuousMap.coe_mk]
              rw [abs_mul, abs_of_nonneg (tentFunction_nonneg hb m x _)]
              refine mul_le_mul_of_nonneg_right ?_ (tentFunction_nonneg hb m x _)
              have hp_w : pₓ = wordMap b (List.ofFn w₀) (q2Fractal b) := by
                dsimp only [pₓ]
                rw [← h2, toVertexStar_wordMapVertex, toVertexStar_q2Vertex]
                exact (wordMap_coe hb _ (q2Star b)).symm
              have hdist : dist (wordMap b (List.ofFn w₀) z) pₓ < δ := by
                rw [hp_w]
                calc
                  dist (wordMap b (List.ofFn w₀) z) (wordMap b (List.ofFn w₀) (q2Fractal b)) ≤
                      (renormConst b) ^ (List.ofFn w₀).length * dist z (q2Fractal b) :=
                    (wordMap_lipschitz hb _).dist_le_mul _ _
                  _ = (renormConst b) ^ m * dist z (q2Fractal b) := by simp
                  _ ≤ (renormConst b) ^ m * D :=
                    mul_le_mul_of_nonneg_left (hD z (q2Fractal b)) (pow_nonneg hr.le m)
                  _ ≤ (renormConst b) ^ N₂ * D :=
                    mul_le_mul_of_nonneg_right
                      (pow_le_pow_of_le_one hr.le hr_lt_one.le hmN₂) hDpos.le
                  _ < (δ / D) * D := mul_lt_mul_of_pos_right hN₂ hDpos
                  _ = δ := div_mul_cancel₀ δ hDpos.ne'
              exact (hδ hdist).le
          · have hzero : ∀ z, φdiff (wordMap b (List.ofFn w₀) z) = 0 := fun z ↦ by
              dsimp only [φdiff, ContinuousMap.coe_mk]
              rw [tentFunction_wordMap_eq_zero hb m x w₀ h1 h2 z, mul_zero]
            simp_rw [hzero, integral_zero, abs_zero]
            exact integral_nonneg fun z ↦
              mul_nonneg (by positivity) (tentFunction_nonneg hb m x _)
      have hint_diff :
          |∫ y, (f y - f pₓ) * tentFunction b m x y ∂(selfSimilarMeasure b)| ≤
            (ε / (4 * ((b : ℝ) + 1))) * ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) := by
        have hw1 := selfSimilarMeasure_word_integral hb φdiff m
        have hw2 := selfSimilarMeasure_word_integral hb φabs m
        have hcoeff_nonneg : 0 ≤ (1 / ((b : ℝ) + 2)) ^ m := by positivity
        have hsum_le : |∑ w₀ : Fin m → Fin (b + 2),
              ∫ z, φdiff (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b)| ≤
            ∑ w₀ : Fin m → Fin (b + 2),
              ∫ z, φabs (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w₀ _ ↦ hcell_bound w₀)
        calc
          |∫ y, (f y - f pₓ) * tentFunction b m x y ∂(selfSimilarMeasure b)| =
              ((1 / ((b : ℝ) + 2)) ^ m) *
                |∑ w₀ : Fin m → Fin (b + 2),
                  ∫ z, φdiff (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b)| := by
            change |∫ y, φdiff y ∂(selfSimilarMeasure b)| = _
            rw [hw1, abs_mul, abs_of_nonneg hcoeff_nonneg]
          _ ≤ ((1 / ((b : ℝ) + 2)) ^ m) *
                ∑ w₀ : Fin m → Fin (b + 2),
                  ∫ z, φabs (wordMap b (List.ofFn w₀) z) ∂(selfSimilarMeasure b) :=
            mul_le_mul_of_nonneg_left hsum_le hcoeff_nonneg
          _ = ∫ y, φabs y ∂(selfSimilarMeasure b) := hw2.symm
          _ = (ε / (4 * ((b : ℝ) + 1))) *
                ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) := by
            dsimp only [φabs, ContinuousMap.coe_mk]
            exact integral_const_mul _ _
      have hsplit : ∫ y, f y * tentFunction b m x y ∂(selfSimilarMeasure b) =
          (∫ y, (f y - f pₓ) * tentFunction b m x y ∂(selfSimilarMeasure b)) +
            f pₓ * ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) := by
        have hint1 : Integrable (fun y ↦ (f y - f pₓ) * tentFunction b m x y)
            (selfSimilarMeasure b) :=
          φdiff.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint2 : Integrable (fun y ↦ f pₓ * tentFunction b m x y) (selfSimilarMeasure b) :=
          (continuous_const.mul (tentFunction_continuous b m x)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hfun : (fun y ↦ f y * tentFunction b m x y) =
            fun y ↦ (f y - f pₓ) * tentFunction b m x y + f pₓ * tentFunction b m x y := by
          ext y; ring
        rw [hfun, integral_add hint1 hint2, integral_const_mul]
      rw [hsplit, add_div, mul_div_cancel_right₀ _ hmass_pos.ne', add_sub_cancel_right,
        abs_div, abs_of_pos hmass_pos]
      calc
        |∫ y, (f y - f pₓ) * tentFunction b m x y ∂(selfSimilarMeasure b)| /
            ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) ≤
          ((ε / (4 * ((b : ℝ) + 1))) * ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b)) /
            ∫ y, tentFunction b m x y ∂(selfSimilarMeasure b) :=
          div_le_div_of_nonneg_right hint_diff hmass_pos.le
        _ = ε / (4 * ((b : ℝ) + 1)) := mul_div_cancel_right₀ _ hmass_pos.ne'
        _ ≤ ε / (2 * ((b : ℝ) + 1)) := by
          gcongr
          norm_num
    have hlap_v : ∀ x : BDVertex b m, x ≠ q1Vertex b m → x ≠ q2Vertex b m →
        |2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) * graphLaplacian b m φ x| ≤
          ε / ((b : ℝ) + 1) := by
      intro x hx1 hx2
      have hsub_lap : graphLaplacian b m φ x =
          graphLaplacian b m (restrictStar u ∘ toVertexStar b m) x -
            graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x := by
        change (∑ e ∈ Finset.univ.filter (fun e : BDEdge b m ↦ bdSrc b m e = x ∨ bdDst b m e = x),
            (u (toVertexStar b m (bdOtherEnd b m e x) : BubbleDiamondFractal b) -
              w (toVertexStar b m (bdOtherEnd b m e x) : BubbleDiamondFractal b))) /
            (bdDeg b m x : ℝ) -
          (u (toVertexStar b m x : BubbleDiamondFractal b) -
            w (toVertexStar b m x : BubbleDiamondFractal b)) = _
        rw [Finset.sum_sub_distrib, sub_div]
        change _ - _ =
          ((∑ e ∈ Finset.univ.filter (fun e : BDEdge b m ↦ bdSrc b m e = x ∨ bdDst b m e = x),
              u (toVertexStar b m (bdOtherEnd b m e x) : BubbleDiamondFractal b)) /
              (bdDeg b m x : ℝ) -
            u (toVertexStar b m x : BubbleDiamondFractal b)) -
          ((∑ e ∈ Finset.univ.filter (fun e : BDEdge b m ↦ bdSrc b m e = x ∨ bdDst b m e = x),
              w (toVertexStar b m (bdOtherEnd b m e x) : BubbleDiamondFractal b)) /
              (bdDeg b m x : ℝ) -
            w (toVertexStar b m x : BubbleDiamondFractal b))
        ring
      rw [hsub_lap, mul_sub]
      have h1 := (hN₁ m hmN₁ x hx1 hx2).le
      have h2 := hlap_w x hx1 hx2
      have htri := abs_sub_le
        (2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
          graphLaplacian b m (restrictStar u ∘ toVertexStar b m) x -
          f (toVertexStar b m x : BubbleDiamondFractal b))
        0
        (2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
          graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x -
          f (toVertexStar b m x : BubbleDiamondFractal b))
      simp only [sub_zero, zero_sub, abs_neg] at htri
      have heq_sub :
          2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
            graphLaplacian b m (restrictStar u ∘ toVertexStar b m) x -
          2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
            graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x =
          (2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
            graphLaplacian b m (restrictStar u ∘ toVertexStar b m) x -
            f (toVertexStar b m x : BubbleDiamondFractal b)) -
          (2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
            graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x -
            f (toVertexStar b m x : BubbleDiamondFractal b)) := by ring
      have htri' :
          |2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
              graphLaplacian b m (restrictStar u ∘ toVertexStar b m) x -
            2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
              graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x| ≤
            |2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
              graphLaplacian b m (restrictStar u ∘ toVertexStar b m) x -
              f (toVertexStar b m x : BubbleDiamondFractal b)| +
            |2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
              graphLaplacian b m (restrictStar w ∘ toVertexStar b m) x -
              f (toVertexStar b m x : BubbleDiamondFractal b)| := by
        rw [heq_sub]; exact htri
      have hhalf : ε / (2 * ((b : ℝ) + 1)) + ε / (2 * ((b : ℝ) + 1)) = ε / ((b : ℝ) + 1) := by
        field_simp [hb1.ne']; ring
      linarith
    have : Nonempty (BDVertex b m) := ⟨q1Vertex b m⟩
    let M : ℝ := Finset.sup' Finset.univ Finset.univ_nonempty (fun x : BDVertex b m ↦ |φ x|)
    have hM_nonneg : 0 ≤ M :=
      (abs_nonneg _).trans
        (Finset.le_sup' (fun x : BDVertex b m ↦ |φ x|) (Finset.mem_univ (q1Vertex b m)))
    have hφ_le_M : ∀ x : BDVertex b m, |φ x| ≤ M := fun x ↦
      Finset.le_sup' (fun y : BDVertex b m ↦ |φ y|) (Finset.mem_univ x)
    have hE_le : graphEnergyLevel b m φ ≤ ε * M := by
      rw [← energyFormLevel_self,
        energyFormLevel_eq_neg_sum_laplacian b m (bdDeg_pos b m) φ φ]
      have hterm_le : ∀ x : BDVertex b m,
          -((renormConst b) ^ (-(m : ℤ)) * ((bdDeg b m x : ℝ) * graphLaplacian b m φ x * φ x)) ≤
            (ε / ((b : ℝ) + 1)) * (((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m)) * M := by
        intro x
        by_cases hx1 : x = q1Vertex b m
        · subst hx1; simp only [hφ_q1, mul_zero, neg_zero]; positivity
        · by_cases hx2 : x = q2Vertex b m
          · subst hx2; simp only [hφ_q2, mul_zero, neg_zero]; positivity
          · rw [bdDeg_interior b m x hx1 hx2]
            have hident :
                -((renormConst b) ^ (-(m : ℤ)) *
                  (((b + 1 : ℕ) : ℝ) * graphLaplacian b m φ x * φ x)) =
                -(2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
                    graphLaplacian b m φ x) *
                  (((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m)) * φ x := by
              rw [div_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
              push_cast
              field_simp [hb1.ne', hb2.ne', hr.ne']
            rw [hident]
            have habs_term :
                |-(2 * ((renormConst b / ((b : ℝ) + 2)) ^ (-(m : ℤ))) *
                    graphLaplacian b m φ x) *
                  (((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m)) * φ x| ≤
                (ε / ((b : ℝ) + 1)) * (((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m)) * M := by
              rw [abs_mul, abs_mul, abs_neg,
                abs_of_nonneg (by positivity : 0 ≤ ((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m))]
              refine mul_le_mul ?_ (hφ_le_M x) (abs_nonneg _) (by positivity)
              exact mul_le_mul_of_nonneg_right (hlap_v x hx1 hx2) (by positivity)
            exact (le_abs_self _).trans habs_term
      have hsum_le :
          -(renormConst b) ^ (-(m : ℤ)) *
            ∑ x : BDVertex b m, (bdDeg b m x : ℝ) * graphLaplacian b m φ x * φ x ≤
          ∑ _ : BDVertex b m,
            (ε / ((b : ℝ) + 1)) * (((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m)) * M := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ ?_
        have h1 := hterm_le x
        linarith
      refine hsum_le.trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_cast : (Fintype.card (BDVertex b m) : ℝ) ≤ 2 * ((b : ℝ) + 2) ^ m := by
        exact_mod_cast card_bdVertex_le b m
      calc
        (Fintype.card (BDVertex b m) : ℝ) *
            ((ε / ((b : ℝ) + 1)) * (((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m)) * M) ≤
          (2 * ((b : ℝ) + 2) ^ m) *
            ((ε / ((b : ℝ) + 1)) * (((b : ℝ) + 1) / (2 * ((b : ℝ) + 2) ^ m)) * M) :=
          mul_le_mul_of_nonneg_right hcard_cast (by positivity)
        _ = ε * M := by
          field_simp [hb1.ne', hb2.ne']
    have hM_sq : M ^ 2 ≤ graphEnergyLevel b m φ := by
      obtain ⟨x_max, _, hx_max⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : BDVertex b m ↦ |φ x|)
      dsimp only [M]
      rw [hx_max, sq_abs]
      have hsub := sq_sub_q1_le_graphEnergyLevel hb m φ x_max
      rwa [hφ_q1, sub_zero] at hsub
    have hM_le_eps : M ≤ ε := by
      nlinarith
    have hv_eq : v (Quotient.mk (bdVertexStarSetoid b) ⟨m₀, x₀⟩ : BubbleDiamondFractal b) =
        φ (embedLe b m₀ m hm₀ x₀) := by
      change v (toVertexStar b m₀ x₀ : BubbleDiamondFractal b) =
        v (toVertexStar b m (embedLe b m₀ m hm₀ x₀) : BubbleDiamondFractal b)
      rw [toVertexStar_embedLe]
    rw [hv_eq]
    exact (hφ_le_M (embedLe b m₀ m hm₀ x₀)).trans hM_le_eps
  have hv_zero : v = 0 := by
    refine UniformSpace.Completion.denseRange_coe.equalizer hv_cont continuous_const
      (funext fun p ↦ ?_)
    exact hv_star_zero p
  have huw : u = w := sub_eq_zero.mp hv_zero
  rwa [huw]

end Papers.arxiv_2411_16881
