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

public import Papers.arxiv_2411_16881.LaplacianGreen

/-!
# Self-Similar Laplacian Scaling, Normal Derivatives, and Gauss-Green Formula

This module completes the differential calculus in Section 2.2 of Axinn, Osborne, Okoudjou,
Rigatti, and Shi (`arXiv:2411.16881`):

- **Vector-space structure of $\mathrm{dom}\,\mathcal{E}$ and bilinearity of $\mathcal{E}$**
  (`hasFiniteEnergy_add`, `hasFiniteEnergy_sub`, `hasFiniteEnergy_smul`,
  `energyForm_add_right`, `energyForm_sub_right`, `energyForm_smul_right`).
- **Self-similar Laplacian scaling** (`hasWeakLaplacian_cellMap`,
  Proposition `prop:laplacianscaling`, Equation `\eqref{eq:scalingLap}`):
  $\Delta (f \circ F_i) = \left(\frac{r}{b + 2}\right) (\Delta f \circ F_i)$.
- **Normal derivatives and Gauss-Green formula** (`normalDerivQ1`, `normalDerivQ2`,
  `tendsto_normalDerivSeqQ1`, `tendsto_normalDerivSeqQ2`, `gauss_green`, Proposition 2.9):
  $\mathcal{E}(u, g) = -\int_{K_b} (\Delta u) g\,d\mu + g(q_1)\partial_n u(q_1) +
  g(q_2)\partial_n u(q_2)$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-! ### Vector-Space Structure of $\mathrm{dom}\,\mathcal{E}$ and Bilinearity -/

theorem energyForm_symm (b : ℕ) (f g : BDVertexStar b → ℝ) :
    energyForm b f g = energyForm b g f := by
  rw [energyForm_def, energyForm_def]
  have hadd : f + g = g + f := add_comm f g
  have hsub : graphEnergy b (f - g) = graphEnergy b (g - f) := by
    rw [graphEnergy_def, graphEnergy_def]
    simp only [energySeq_def]
    congr 1; ext ℓ
    rw [graphEnergyLevel_def, graphEnergyLevel_def]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Function.comp_apply, Pi.sub_apply]; ring
  rw [hadd, hsub]

theorem hasFiniteEnergy_add {b : ℕ} (hb : 1 ≤ b) {u v : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) (hv : HasFiniteEnergy b v) :
    HasFiniteEnergy b (u + v) := by
  rcases hu with ⟨M1, hM1⟩
  rcases hv with ⟨M2, hM2⟩
  refine ⟨2 * (M1 + M2), ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  have h1 := hM1 (Set.mem_range_self ℓ)
  have h2 := hM2 (Set.mem_range_self ℓ)
  rw [energySeq_def, graphEnergyLevel_def] at h1 h2 ⊢
  dsimp only [Function.comp_apply] at h1 h2
  simp only [Function.comp_apply, Pi.add_apply]
  have hr : 0 ≤ (renormConst b) ^ (-(ℓ : ℤ)) := zpow_nonneg (renormConst_pos hb).le _
  set S1 := ∑ e : BDEdge b ℓ,
    (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2
  set S2 := ∑ e : BDEdge b ℓ,
    (v (toVertexStar b ℓ (bdSrc b ℓ e)) - v (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2
  have hsum : ∑ e : BDEdge b ℓ,
      ((u (toVertexStar b ℓ (bdSrc b ℓ e)) + v (toVertexStar b ℓ (bdSrc b ℓ e))) -
        (u (toVertexStar b ℓ (bdDst b ℓ e)) + v (toVertexStar b ℓ (bdDst b ℓ e)))) ^ 2 ≤
      2 * (S1 + S2) := by
    dsimp only [S1, S2]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    nlinarith [sq_nonneg
      ((u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) -
        (v (toVertexStar b ℓ (bdSrc b ℓ e)) - v (toVertexStar b ℓ (bdDst b ℓ e))))]
  calc
    (renormConst b) ^ (-(ℓ : ℤ)) * _ ≤
        (renormConst b) ^ (-(ℓ : ℤ)) * (2 * (S1 + S2)) := mul_le_mul_of_nonneg_left hsum hr
    _ = 2 * ((renormConst b) ^ (-(ℓ : ℤ)) * S1 + (renormConst b) ^ (-(ℓ : ℤ)) * S2) := by ring
    _ ≤ 2 * (M1 + M2) := by linarith

theorem hasFiniteEnergy_sub {b : ℕ} (hb : 1 ≤ b) {u v : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) (hv : HasFiniteEnergy b v) :
    HasFiniteEnergy b (u - v) := by
  rcases hu with ⟨M1, hM1⟩
  rcases hv with ⟨M2, hM2⟩
  refine ⟨2 * (M1 + M2), ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  have h1 := hM1 (Set.mem_range_self ℓ)
  have h2 := hM2 (Set.mem_range_self ℓ)
  rw [energySeq_def, graphEnergyLevel_def] at h1 h2 ⊢
  dsimp only [Function.comp_apply] at h1 h2
  simp only [Function.comp_apply, Pi.sub_apply]
  have hr : 0 ≤ (renormConst b) ^ (-(ℓ : ℤ)) := zpow_nonneg (renormConst_pos hb).le _
  set S1 := ∑ e : BDEdge b ℓ,
    (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2
  set S2 := ∑ e : BDEdge b ℓ,
    (v (toVertexStar b ℓ (bdSrc b ℓ e)) - v (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2
  have hsum : ∑ e : BDEdge b ℓ,
      ((u (toVertexStar b ℓ (bdSrc b ℓ e)) - v (toVertexStar b ℓ (bdSrc b ℓ e))) -
        (u (toVertexStar b ℓ (bdDst b ℓ e)) - v (toVertexStar b ℓ (bdDst b ℓ e)))) ^ 2 ≤
      2 * (S1 + S2) := by
    dsimp only [S1, S2]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    nlinarith [sq_nonneg
      ((u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) +
        (v (toVertexStar b ℓ (bdSrc b ℓ e)) - v (toVertexStar b ℓ (bdDst b ℓ e))))]
  calc
    (renormConst b) ^ (-(ℓ : ℤ)) * _ ≤
        (renormConst b) ^ (-(ℓ : ℤ)) * (2 * (S1 + S2)) := mul_le_mul_of_nonneg_left hsum hr
    _ = 2 * ((renormConst b) ^ (-(ℓ : ℤ)) * S1 + (renormConst b) ^ (-(ℓ : ℤ)) * S2) := by ring
    _ ≤ 2 * (M1 + M2) := by linarith

theorem hasFiniteEnergy_smul {b : ℕ} (c : ℝ) {u : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) :
    HasFiniteEnergy b (c • u) := by
  rcases hu with ⟨M, hM⟩
  refine ⟨c ^ 2 * M, ?_⟩
  rintro _ ⟨ℓ, rfl⟩
  have h1 := hM (Set.mem_range_self ℓ)
  rw [energySeq_def, graphEnergyLevel_def] at h1 ⊢
  dsimp only [Function.comp_apply] at h1
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  have hrew : (renormConst b) ^ (-(ℓ : ℤ)) *
      ∑ e : BDEdge b ℓ,
        (c * u (toVertexStar b ℓ (bdSrc b ℓ e)) - c * u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2 =
      c ^ 2 * ((renormConst b) ^ (-(ℓ : ℤ)) *
        ∑ e : BDEdge b ℓ,
          (u (toVertexStar b ℓ (bdSrc b ℓ e)) - u (toVertexStar b ℓ (bdDst b ℓ e))) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  rw [hrew]
  exact mul_le_mul_of_nonneg_left h1 (sq_nonneg c)

theorem inEnergyDom_add {b : ℕ} (hb : 1 ≤ b) {u v : BubbleDiamondFractal b → ℝ}
    (hu : InEnergyDom b u) (hv : InEnergyDom b v) :
    InEnergyDom b (u + v) :=
  ⟨hu.1.add hv.1, hasFiniteEnergy_add hb hu.2 hv.2⟩

theorem inEnergyDom_sub {b : ℕ} (hb : 1 ≤ b) {u v : BubbleDiamondFractal b → ℝ}
    (hu : InEnergyDom b u) (hv : InEnergyDom b v) :
    InEnergyDom b (u - v) :=
  ⟨hu.1.sub hv.1, hasFiniteEnergy_sub hb hu.2 hv.2⟩

theorem inEnergyDom_smul {b : ℕ} (c : ℝ) {u : BubbleDiamondFractal b → ℝ}
    (hu : InEnergyDom b u) :
    InEnergyDom b (c • u) :=
  ⟨hu.1.const_smul c, hasFiniteEnergy_smul c hu.2⟩

private theorem tendsto_energyFormLevel {b : ℕ} (hb : 1 ≤ b) {u v : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) (hv : HasFiniteEnergy b v) :
    Tendsto (fun ℓ ↦ energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) (v ∘ toVertexStar b ℓ))
      atTop (𝓝 (energyForm b u v)) := by
  have ht1 := tendsto_atTop_ciSup (energySeq_monotone hb (u + v)) (hasFiniteEnergy_add hb hu hv)
  have ht2 := tendsto_atTop_ciSup (energySeq_monotone hb (u - v)) (hasFiniteEnergy_sub hb hu hv)
  refine ((tendsto_const_nhds (x := (1 / 4 : ℝ))).mul (ht1.sub ht2)).congr fun ℓ ↦ ?_
  rw [energyFormLevel_def, energySeq_def, energySeq_def]
  rfl

theorem energyForm_add_right {b : ℕ} (hb : 1 ≤ b) {u v w : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) (hv : HasFiniteEnergy b v) (hw : HasFiniteEnergy b w) :
    energyForm b u (v + w) = energyForm b u v + energyForm b u w := by
  have hlimL := tendsto_energyFormLevel hb hu (hasFiniteEnergy_add hb hv hw)
  have hlimR := (tendsto_energyFormLevel hb hu hv).add (tendsto_energyFormLevel hb hu hw)
  have hlevel : ∀ ℓ : ℕ,
      energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) ((v + w) ∘ toVertexStar b ℓ) =
        energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) (v ∘ toVertexStar b ℓ) +
        energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) (w ∘ toVertexStar b ℓ) := by
    intro ℓ
    simp only [energyFormLevel_eq_sum, Function.comp_apply, Pi.add_apply]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  simp_rw [hlevel] at hlimL
  exact tendsto_nhds_unique hlimL hlimR

theorem energyForm_sub_right {b : ℕ} (hb : 1 ≤ b) {u v w : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) (hv : HasFiniteEnergy b v) (hw : HasFiniteEnergy b w) :
    energyForm b u (v - w) = energyForm b u v - energyForm b u w := by
  have hlimL := tendsto_energyFormLevel hb hu (hasFiniteEnergy_sub hb hv hw)
  have hlimR := (tendsto_energyFormLevel hb hu hv).sub (tendsto_energyFormLevel hb hu hw)
  have hlevel : ∀ ℓ : ℕ,
      energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) ((v - w) ∘ toVertexStar b ℓ) =
        energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) (v ∘ toVertexStar b ℓ) -
        energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) (w ∘ toVertexStar b ℓ) := by
    intro ℓ
    simp only [energyFormLevel_eq_sum, Function.comp_apply, Pi.sub_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  simp_rw [hlevel] at hlimL
  exact tendsto_nhds_unique hlimL hlimR

theorem energyForm_smul_right {b : ℕ} (hb : 1 ≤ b) (c : ℝ) {u v : BDVertexStar b → ℝ}
    (hu : HasFiniteEnergy b u) (hv : HasFiniteEnergy b v) :
    energyForm b u (c • v) = c * energyForm b u v := by
  have hlimL := tendsto_energyFormLevel hb hu (hasFiniteEnergy_smul c hv)
  have hlimR := (tendsto_const_nhds (x := c)).mul (tendsto_energyFormLevel hb hu hv)
  have hlevel : ∀ ℓ : ℕ,
      energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) ((c • v) ∘ toVertexStar b ℓ) =
        c * energyFormLevel b ℓ (u ∘ toVertexStar b ℓ) (v ∘ toVertexStar b ℓ) := by
    intro ℓ
    simp only [energyFormLevel_eq_sum, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    ring
  simp_rw [hlevel] at hlimL
  exact tendsto_nhds_unique hlimL hlimR

/-! ### Self-Similar Laplacian Scaling (`eq:scalingLap`) -/

/-- Pushforward of a boundary-vanishing level-`ℓ` function into the `i`-th cell at level `ℓ + 1`,
extended by `0` on all other cells `j ≠ i`. -/
private def pushCellLevel (b : ℕ) (i : Fin (b + 2)) (ℓ : ℕ)
    (g₀ : BDVertex b ℓ → ℝ) (hq1 : g₀ (q1Vertex b ℓ) = 0) (hq2 : g₀ (q2Vertex b ℓ) = 0) :
    BDVertex b (ℓ + 1) → ℝ :=
  Quotient.lift (fun p : Fin (b + 2) × BDVertex b ℓ ↦ if p.1 = i then g₀ p.2 else 0)
    (by
      intro x y hrel
      have hvan : ∀ p : Fin (b + 2) × BDVertex b ℓ,
          IsLeftInnerGlue b (q1Vertex b ℓ) (q2Vertex b ℓ) p ∨
            IsRightInnerGlue b (q1Vertex b ℓ) (q2Vertex b ℓ) p →
          (if p.1 = i then g₀ p.2 else 0) = 0 := by
        intro p hp
        have hq : p.2 = q1Vertex b ℓ ∨ p.2 = q2Vertex b ℓ := by
          rcases hp with (⟨_, h2⟩ | ⟨_, h2⟩) | (⟨_, h2⟩ | ⟨_, h2⟩)
          · exact Or.inr h2
          · exact Or.inl h2
          · exact Or.inr h2
          · exact Or.inl h2
        rcases hq with h2 | h2 <;> simp [h2, hq1, hq2]
      rcases hrel with rfl | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rfl
      · rw [hvan x (Or.inl hx), hvan y (Or.inl hy)]
      · rw [hvan x (Or.inr hx), hvan y (Or.inr hy)])

private theorem pushCellLevel_cellMap (b : ℕ) (i j : Fin (b + 2)) (ℓ : ℕ)
    (g₀ : BDVertex b ℓ → ℝ) (hq1 : g₀ (q1Vertex b ℓ) = 0) (hq2 : g₀ (q2Vertex b ℓ) = 0)
    (y : BDVertex b ℓ) :
    pushCellLevel b i ℓ g₀ hq1 hq2 (cellMap b ℓ j y) = if j = i then g₀ y else 0 :=
  rfl

private theorem graphEnergyLevel_pushCellLevel {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2)) (ℓ : ℕ)
    (g₀ : BDVertex b ℓ → ℝ) (hq1 : g₀ (q1Vertex b ℓ) = 0) (hq2 : g₀ (q2Vertex b ℓ) = 0) :
    graphEnergyLevel b (ℓ + 1) (pushCellLevel b i ℓ g₀ hq1 hq2) =
      (renormConst b)⁻¹ * graphEnergyLevel b ℓ g₀ := by
  rw [graphEnergyLevel_succ hb ℓ]
  congr 1
  rw [Finset.sum_eq_single i]
  · have hcomp : (pushCellLevel b i ℓ g₀ hq1 hq2 ∘ cellMap b ℓ i) = g₀ := by
      ext y; simp [pushCellLevel_cellMap]
    rw [hcomp]
  · intro j _ hj
    have hcomp : (pushCellLevel b i ℓ g₀ hq1 hq2 ∘ cellMap b ℓ j) = fun _ ↦ 0 := by
      ext y; simp [pushCellLevel_cellMap, hj]
    rw [hcomp, graphEnergyLevel_def]
    simp
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem pushCellLevel_embedStep (b : ℕ) (i : Fin (b + 2)) (ℓ : ℕ)
    (g₀ : BDVertex b ℓ → ℝ) (hq1 : g₀ (q1Vertex b ℓ) = 0) (hq2 : g₀ (q2Vertex b ℓ) = 0)
    (g₁ : BDVertex b (ℓ + 1) → ℝ)
    (hq1' : g₁ (q1Vertex b (ℓ + 1)) = 0) (hq2' : g₁ (q2Vertex b (ℓ + 1)) = 0)
    (hext : ∀ y, g₁ (embedStep b ℓ y) = g₀ y)
    (w : BDVertex b (ℓ + 1)) :
    pushCellLevel b i (ℓ + 1) g₁ hq1' hq2' (embedStep b (ℓ + 1) w) =
      pushCellLevel b i ℓ g₀ hq1 hq2 w := by
  refine Quotient.inductionOn w fun ⟨j, y⟩ ↦ ?_
  change pushCellLevel b i (ℓ + 1) g₁ hq1' hq2' (embedStep b (ℓ + 1) (cellMap b ℓ j y)) =
    pushCellLevel b i ℓ g₀ hq1 hq2 (cellMap b ℓ j y)
  rw [embedStep_cellMap, pushCellLevel_cellMap, pushCellLevel_cellMap]
  by_cases hj : j = i
  · simp [hj, hext y]
  · simp [hj]

/-- Pushforward of a boundary-vanishing function on $V_*$ into cell $i$, extended by $0$
outside cell $i$. -/
private def pushCellStar (b : ℕ) (i : Fin (b + 2)) (gStar : BDVertexStar b → ℝ)
    (hq1 : gStar (q1Star b) = 0) (hq2 : gStar (q2Star b) = 0) : BDVertexStar b → ℝ :=
  have hq1_ℓ : ∀ ℓ, (gStar ∘ toVertexStar b ℓ) (q1Vertex b ℓ) = 0 := fun ℓ ↦ by
    dsimp only [Function.comp_apply]; rw [toVertexStar_q1Vertex]; exact hq1
  have hq2_ℓ : ∀ ℓ, (gStar ∘ toVertexStar b ℓ) (q2Vertex b ℓ) = 0 := fun ℓ ↦ by
    dsimp only [Function.comp_apply]; rw [toVertexStar_q2Vertex]; exact hq2
  Quotient.lift
    (fun x : Σ m : ℕ, BDVertex b m ↦
      pushCellLevel b i x.1 (gStar ∘ toVertexStar b x.1) (hq1_ℓ x.1) (hq2_ℓ x.1)
        (embedStep b x.1 x.2))
    (by
      intro x y ⟨k, hx, hy, heq⟩
      have hstep : ∀ (r s : ℕ) (hrs : r ≤ s) (v : BDVertex b r),
          pushCellLevel b i s (gStar ∘ toVertexStar b s) (hq1_ℓ s) (hq2_ℓ s)
            (embedStep b s (embedLe b r s hrs v)) =
          pushCellLevel b i r (gStar ∘ toVertexStar b r) (hq1_ℓ r) (hq2_ℓ r)
            (embedStep b r v) := by
        intro r s hrs v
        induction s with
        | zero =>
            obtain rfl : r = 0 := Nat.le_zero.mp hrs
            simp
        | succ s ihs =>
            by_cases hr : r ≤ s
            · rw [embedLe_succ_right b r s hr hrs,
                pushCellLevel_embedStep b i s _ (hq1_ℓ s) (hq2_ℓ s)
                  _ (hq1_ℓ (s + 1)) (hq2_ℓ (s + 1))
                  (fun z ↦ by dsimp only [Function.comp_apply]; rw [toVertexStar_embedStep]),
                ihs hr]
            · obtain rfl : r = s + 1 := by omega
              simp
      rw [← hstep x.1 k hx x.2, ← hstep y.1 k hy y.2, heq])

private theorem pushCellStar_toVertexStar_succ (b : ℕ) (i : Fin (b + 2))
    (gStar : BDVertexStar b → ℝ) (hq1 : gStar (q1Star b) = 0) (hq2 : gStar (q2Star b) = 0)
    (ℓ : ℕ) (w : BDVertex b (ℓ + 1)) :
    pushCellStar b i gStar hq1 hq2 (toVertexStar b (ℓ + 1) w) =
      pushCellLevel b i ℓ (gStar ∘ toVertexStar b ℓ)
        (by dsimp; rw [toVertexStar_q1Vertex]; exact hq1)
        (by dsimp; rw [toVertexStar_q2Vertex]; exact hq2) w := by
  exact pushCellLevel_embedStep b i ℓ
    (gStar ∘ toVertexStar b ℓ)
    (by dsimp; rw [toVertexStar_q1Vertex]; exact hq1)
    (by dsimp; rw [toVertexStar_q2Vertex]; exact hq2)
    (gStar ∘ toVertexStar b (ℓ + 1))
    (by dsimp; rw [toVertexStar_q1Vertex]; exact hq1)
    (by dsimp; rw [toVertexStar_q2Vertex]; exact hq2)
    (fun z ↦ by dsimp only [Function.comp_apply]; rw [toVertexStar_embedStep]) w

private theorem pushCellStar_cellMapStar (b : ℕ) (i j : Fin (b + 2))
    (gStar : BDVertexStar b → ℝ) (hq1 : gStar (q1Star b) = 0) (hq2 : gStar (q2Star b) = 0)
    (q : BDVertexStar b) :
    pushCellStar b i gStar hq1 hq2 (cellMapStar b j q) = if j = i then gStar q else 0 := by
  refine Quotient.inductionOn q fun ⟨ℓ, y⟩ ↦ ?_
  change pushCellStar b i gStar hq1 hq2 (cellMapStar b j (toVertexStar b ℓ y)) =
    if j = i then gStar (toVertexStar b ℓ y) else 0
  rw [cellMapStar_toVertexStar, pushCellStar_toVertexStar_succ, pushCellLevel_cellMap]
  rfl

private theorem graphEnergy_pushCellStar {b : ℕ} (hb : 1 ≤ b) (i : Fin (b + 2))
    {gStar : BDVertexStar b → ℝ} (hg : HasFiniteEnergy b gStar)
    (hq1 : gStar (q1Star b) = 0) (hq2 : gStar (q2Star b) = 0) :
    HasFiniteEnergy b (pushCellStar b i gStar hq1 hq2) ∧
      graphEnergy b (pushCellStar b i gStar hq1 hq2) =
        (renormConst b)⁻¹ * graphEnergy b gStar := by
  have hstep : ∀ ℓ : ℕ,
      energySeq b (pushCellStar b i gStar hq1 hq2) (ℓ + 1) =
        (renormConst b)⁻¹ * energySeq b gStar ℓ := by
    intro ℓ
    rw [energySeq_def, energySeq_def]
    have hcomp : pushCellStar b i gStar hq1 hq2 ∘ toVertexStar b (ℓ + 1) =
        pushCellLevel b i ℓ (gStar ∘ toVertexStar b ℓ)
          (by dsimp; rw [toVertexStar_q1Vertex]; exact hq1)
          (by dsimp; rw [toVertexStar_q2Vertex]; exact hq2) :=
      funext (pushCellStar_toVertexStar_succ b i gStar hq1 hq2 ℓ)
    rw [hcomp, graphEnergyLevel_pushCellLevel hb]
  have hfin : HasFiniteEnergy b (pushCellStar b i gStar hq1 hq2) := by
    rcases hg with ⟨M, hM⟩
    refine ⟨(renormConst b)⁻¹ * M, ?_⟩
    rintro _ ⟨ℓ, rfl⟩
    cases ℓ with
    | zero =>
        refine (energySeq_monotone hb (pushCellStar b i gStar hq1 hq2) (Nat.zero_le 1)).trans ?_
        rw [hstep 0]
        exact mul_le_mul_of_nonneg_left (hM (Set.mem_range_self 0))
          (inv_nonneg.mpr (renormConst_pos hb).le)
    | succ k =>
        rw [hstep k]
        exact mul_le_mul_of_nonneg_left (hM (Set.mem_range_self k))
          (inv_nonneg.mpr (renormConst_pos hb).le)
  refine ⟨hfin, ?_⟩
  have ht1 : Tendsto (fun ℓ ↦ energySeq b (pushCellStar b i gStar hq1 hq2) (ℓ + 1))
      atTop (𝓝 (graphEnergy b (pushCellStar b i gStar hq1 hq2))) :=
    (tendsto_atTop_ciSup (energySeq_monotone hb _) hfin).comp (tendsto_add_atTop_nat 1)
  have ht2 : Tendsto (fun ℓ ↦ (renormConst b)⁻¹ * energySeq b gStar ℓ)
      atTop (𝓝 ((renormConst b)⁻¹ * graphEnergy b gStar)) :=
    tendsto_const_nhds.mul (tendsto_atTop_ciSup (energySeq_monotone hb _) hg)
  simp_rw [hstep] at ht1
  exact tendsto_nhds_unique ht1 ht2

/-- Self-similar scaling of the weak Laplacian (Proposition `prop:laplacianscaling`,
Equation `\eqref{eq:scalingLap}`): if $\Delta u = f$ on $K_b$, then for every cell map $F_i$,
$\Delta (u \circ F_i) = \left(\frac{r}{b + 2}\right) (f \circ F_i)$. -/
theorem hasWeakLaplacian_cellMap {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f)
    (i : Fin (b + 2)) :
    HasWeakLaplacian b (u ∘ fractalCellMap b i)
      (fun z ↦ (renormConst b / ((b : ℝ) + 2)) * f (fractalCellMap b i z)) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hcell_u : InEnergyDom b (u ∘ fractalCellMap b i) := by
    refine ⟨hu.1.1.comp (fractalCellMap_lipschitz hb i).continuous, ?_⟩
    have hres : restrictStar (u ∘ fractalCellMap b i) = restrictStar u ∘ cellMapStar b i := by
      ext q
      rw [restrictStar_def, restrictStar_def]
      dsimp only [Function.comp_apply]
      rw [fractalCellMap_coe hb]
    rw [hres]
    exact (graphEnergy_cellMapStar_le hb i hu.1.2).1
  refine ⟨hcell_u,
    continuous_const.mul (hu.2.1.comp (fractalCellMap_lipschitz hb i).continuous),
    fun g hg hq1 hq2 ↦ ?_⟩
  have hq1' : restrictStar g (q1Star b) = 0 := hq1
  have hq2' : restrictStar g (q2Star b) = 0 := hq2
  let gPushStar := pushCellStar b i (restrictStar g) hq1' hq2'
  have hgPush_fin := (graphEnergy_pushCellStar hb i hg.2 hq1' hq2').1
  let gPush : BubbleDiamondFractal b → ℝ := extendFractal b gPushStar
  have hgPush_dom : InEnergyDom b gPush := by
    refine ⟨continuous_extendFractal b gPushStar, ?_⟩
    have hres : restrictStar gPush = gPushStar := by
      ext q; exact extendFractal_coe hb hgPush_fin q
    rw [hres]
    exact hgPush_fin
  have hgPush_q1 : gPush (q1Fractal b) = 0 := by
    unfold gPush
    rw [q1Fractal_def, extendFractal_coe hb hgPush_fin]
    have hq1_cell : q1Star b = cellMapStar b ⟨b, by omega⟩ (q1Star b) := by
      conv_lhs => rw [← toVertexStar_q1Vertex b 1]
      conv_rhs => rw [← toVertexStar_q1Vertex b 0]
      change toVertexStar b 1 (cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0)) = _
      rw [← cellMapStar_toVertexStar]
    rw [hq1_cell, pushCellStar_cellMapStar]
    split_ifs with h
    · subst h; exact hq1'
    · rfl
  have hgPush_q2 : gPush (q2Fractal b) = 0 := by
    unfold gPush
    rw [q2Fractal_def, extendFractal_coe hb hgPush_fin]
    have hq2_cell : q2Star b = cellMapStar b ⟨b + 1, by omega⟩ (q2Star b) := by
      conv_lhs => rw [← toVertexStar_q2Vertex b 1]
      conv_rhs => rw [← toVertexStar_q2Vertex b 0]
      change toVertexStar b 1 (cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0)) = _
      rw [← cellMapStar_toVertexStar]
    rw [hq2_cell, pushCellStar_cellMapStar]
    split_ifs with h
    · subst h; exact hq2'
    · rfl
  have hgPush_cell : ∀ (j : Fin (b + 2)) (z : BubbleDiamondFractal b),
      gPush (fractalCellMap b j z) = if j = i then g z else 0 := by
    intro j z
    have hdense := UniformSpace.Completion.denseRange_coe (α := BDVertexStar b)
    have hcont1 : Continuous (fun y ↦ gPush (fractalCellMap b j y)) :=
      (continuous_extendFractal b gPushStar).comp (fractalCellMap_lipschitz hb j).continuous
    have hcont2 : Continuous (fun y ↦ if j = i then g y else 0) := by
      split_ifs
      · exact hg.1
      · exact continuous_const
    refine congrFun (hdense.equalizer hcont1 hcont2 (funext fun q ↦ ?_)) z
    dsimp only [Function.comp_apply]
    rw [fractalCellMap_coe hb]
    unfold gPush
    rw [extendFractal_coe hb hgPush_fin, pushCellStar_cellMapStar]
    split_ifs <;> rfl
  have hE_rel : energyForm b (restrictStar u) (restrictStar gPush) =
      (renormConst b)⁻¹ *
        energyForm b (restrictStar (u ∘ fractalCellMap b i)) (restrictStar g) := by
    have hres_gPush : restrictStar gPush = gPushStar := by
      ext q; exact extendFractal_coe hb hgPush_fin q
    have hres_ui : restrictStar (u ∘ fractalCellMap b i) = restrictStar u ∘ cellMapStar b i := by
      ext q
      rw [restrictStar_def, restrictStar_def]
      dsimp only [Function.comp_apply]
      rw [fractalCellMap_coe hb]
    rw [hres_gPush, hres_ui]
    have hlevel : ∀ ℓ : ℕ,
        energyFormLevel b (ℓ + 1) (restrictStar u ∘ toVertexStar b (ℓ + 1))
          (gPushStar ∘ toVertexStar b (ℓ + 1)) =
        (renormConst b)⁻¹ *
          energyFormLevel b ℓ ((restrictStar u ∘ cellMapStar b i) ∘ toVertexStar b ℓ)
            (restrictStar g ∘ toVertexStar b ℓ) := by
      intro ℓ
      have hcomp : gPushStar ∘ toVertexStar b (ℓ + 1) =
          pushCellLevel b i ℓ (restrictStar g ∘ toVertexStar b ℓ)
            (by dsimp; rw [toVertexStar_q1Vertex]; exact hq1')
            (by dsimp; rw [toVertexStar_q2Vertex]; exact hq2') :=
        funext (pushCellStar_toVertexStar_succ b i (restrictStar g) hq1' hq2' ℓ)
      rw [hcomp, energyFormLevel_eq_sum, energyFormLevel_eq_sum]
      change (renormConst b) ^ (-((ℓ + 1 : ℕ) : ℤ)) *
          ∑ p : Fin (b + 2) × BDEdge b ℓ,
            ((restrictStar u ∘ toVertexStar b (ℓ + 1)) (cellMap b ℓ p.1 (bdSrc b ℓ p.2)) -
              (restrictStar u ∘ toVertexStar b (ℓ + 1)) (cellMap b ℓ p.1 (bdDst b ℓ p.2))) *
            (pushCellLevel b i ℓ _ _ _ (cellMap b ℓ p.1 (bdSrc b ℓ p.2)) -
              pushCellLevel b i ℓ _ _ _ (cellMap b ℓ p.1 (bdDst b ℓ p.2))) = _
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · simp only [pushCellLevel_cellMap, ↓reduceIte]
        have hr_pow : (renormConst b) ^ (-((ℓ + 1 : ℕ) : ℤ)) =
            (renormConst b)⁻¹ * (renormConst b) ^ (-(ℓ : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (renormConst_pos hb).ne',
            zpow_neg_one, mul_comm]
        rw [hr_pow, mul_assoc]
        refine congrArg (_ * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun e _ ↦ ?_))
        dsimp only [Function.comp_apply]
        rw [cellMapStar_toVertexStar, cellMapStar_toVertexStar]
      · intro j _ hj
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        simp [pushCellLevel_cellMap, hj]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have htL : Tendsto
        (fun ℓ ↦ energyFormLevel b (ℓ + 1) (restrictStar u ∘ toVertexStar b (ℓ + 1))
          (gPushStar ∘ toVertexStar b (ℓ + 1)))
        atTop (𝓝 (energyForm b (restrictStar u) gPushStar)) :=
      (tendsto_energyFormLevel hb hu.1.2 hgPush_fin).comp (tendsto_add_atTop_nat 1)
    have htR : Tendsto
        (fun ℓ ↦ (renormConst b)⁻¹ *
          energyFormLevel b ℓ ((restrictStar u ∘ cellMapStar b i) ∘ toVertexStar b ℓ)
            (restrictStar g ∘ toVertexStar b ℓ))
        atTop (𝓝 ((renormConst b)⁻¹ *
          energyForm b (restrictStar u ∘ cellMapStar b i) (restrictStar g))) :=
      tendsto_const_nhds.mul
        (tendsto_energyFormLevel hb (graphEnergy_cellMapStar_le hb i hu.1.2).1 hg.2)
    simp_rw [hlevel] at htL
    exact tendsto_nhds_unique htL htR
  have hint_rel : ∫ p, f p * gPush p ∂(selfSimilarMeasure b) =
      (1 / ((b : ℝ) + 2)) * ∫ z, f (fractalCellMap b i z) * g z ∂(selfSimilarMeasure b) := by
    let φ : C(BubbleDiamondFractal b, ℝ) := ⟨fun p ↦ f p * gPush p, hu.2.1.mul hgPush_dom.1⟩
    have hself := selfSimilarMeasure_integral_continuous hb φ
    dsimp only [φ, ContinuousMap.coe_mk] at hself
    rw [hself]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp only [hgPush_cell, ↓reduceIte]
    · intro j _ hj
      simp only [hgPush_cell, hj, ↓reduceIte, mul_zero, integral_zero]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hweak := hu.2.2 gPush hgPush_dom hgPush_q1 hgPush_q2
  rw [hE_rel, hint_rel] at hweak
  have hr : 0 < renormConst b := renormConst_pos hb
  have hb2 : 0 < (b : ℝ) + 2 := by positivity
  calc
    energyForm b (restrictStar (u ∘ fractalCellMap b i)) (restrictStar g) =
        renormConst b * ((renormConst b)⁻¹ *
          energyForm b (restrictStar (u ∘ fractalCellMap b i)) (restrictStar g)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    _ = renormConst b *
          (-((1 / ((b : ℝ) + 2)) *
            ∫ z, f (fractalCellMap b i z) * g z ∂(selfSimilarMeasure b))) := by
      rw [hweak]
    _ = -∫ z, (renormConst b / ((b : ℝ) + 2)) * f (fractalCellMap b i z) * g z
          ∂(selfSimilarMeasure b) := by
      simp_rw [mul_assoc (renormConst b / ((b : ℝ) + 2))]
      rw [integral_const_mul]
      ring

/-! ### Normal Derivatives and Gauss-Green Formula (`Proposition 2.9`) -/

/-- Level-$m$ normal derivative difference quotient at $q_1$:
$r^{-m}(u(q_1) - u(F_{b+1}^m q_2))$. -/
def normalDerivSeqQ1 (b : ℕ) (u : BubbleDiamondFractal b → ℝ) (m : ℕ) : ℝ :=
  (renormConst b) ^ (-(m : ℤ)) *
    (u (q1Fractal b) - u (wordMap b (List.replicate m ⟨b, by omega⟩) (q2Fractal b)))

theorem normalDerivSeqQ1_def (b : ℕ) (u : BubbleDiamondFractal b → ℝ) (m : ℕ) :
    normalDerivSeqQ1 b u m =
      (renormConst b) ^ (-(m : ℤ)) *
        (u (q1Fractal b) - u (wordMap b (List.replicate m ⟨b, by omega⟩) (q2Fractal b))) := rfl

/-- Level-$m$ normal derivative difference quotient at $q_2$:
$r^{-m}(u(q_2) - u(F_{b+2}^m q_1))$. -/
def normalDerivSeqQ2 (b : ℕ) (u : BubbleDiamondFractal b → ℝ) (m : ℕ) : ℝ :=
  (renormConst b) ^ (-(m : ℤ)) *
    (u (q2Fractal b) - u (wordMap b (List.replicate m ⟨b + 1, by omega⟩) (q1Fractal b)))

/-- Outward normal derivative $\partial_n u(q_1)$ at $q_1 \in V_0$. -/
def normalDerivQ1 (b : ℕ) (u : BubbleDiamondFractal b → ℝ) : ℝ :=
  limUnder atTop (normalDerivSeqQ1 b u)

/-- Outward normal derivative $\partial_n u(q_2)$ at $q_2 \in V_0$. -/
def normalDerivQ2 (b : ℕ) (u : BubbleDiamondFractal b → ℝ) : ℝ :=
  limUnder atTop (normalDerivSeqQ2 b u)

private def leftCornerEdge (b : ℕ) : (m : ℕ) → BDEdge b m
  | 0 => ()
  | k + 1 => (⟨b, by omega⟩, leftCornerEdge b k)

private def rightCornerEdge (b : ℕ) : (m : ℕ) → BDEdge b m
  | 0 => ()
  | k + 1 => (⟨b + 1, by omega⟩, rightCornerEdge b k)

private theorem bdSrc_leftCornerEdge (b : ℕ) :
    (m : ℕ) → bdSrc b m (leftCornerEdge b m) = q1Vertex b m
  | 0 => rfl
  | k + 1 => by
      change cellMap b k ⟨b, by omega⟩ (bdSrc b k (leftCornerEdge b k)) = q1Vertex b (k + 1)
      rw [bdSrc_leftCornerEdge b k]
      rfl

private theorem toVertexStar_bdDst_leftCornerEdge (b : ℕ) :
    (m : ℕ) → toVertexStar b m (bdDst b m (leftCornerEdge b m)) =
      wordMapStar b (List.replicate m ⟨b, by omega⟩) (q2Star b)
  | 0 => rfl
  | k + 1 => by
      change toVertexStar b (k + 1)
        (cellMap b k ⟨b, by omega⟩ (bdDst b k (leftCornerEdge b k))) = _
      rw [← cellMapStar_toVertexStar, toVertexStar_bdDst_leftCornerEdge b k]
      rfl

private theorem bdDst_rightCornerEdge (b : ℕ) :
    (m : ℕ) → bdDst b m (rightCornerEdge b m) = q2Vertex b m
  | 0 => rfl
  | k + 1 => by
      change cellMap b k ⟨b + 1, by omega⟩ (bdDst b k (rightCornerEdge b k)) = q2Vertex b (k + 1)
      rw [bdDst_rightCornerEdge b k]
      rfl

private theorem toVertexStar_bdSrc_rightCornerEdge (b : ℕ) :
    (m : ℕ) → toVertexStar b m (bdSrc b m (rightCornerEdge b m)) =
      wordMapStar b (List.replicate m ⟨b + 1, by omega⟩) (q1Star b)
  | 0 => rfl
  | k + 1 => by
      change toVertexStar b (k + 1)
        (cellMap b k ⟨b + 1, by omega⟩ (bdSrc b k (rightCornerEdge b k))) = _
      rw [← cellMapStar_toVertexStar, toVertexStar_bdSrc_rightCornerEdge b k]
      rfl

private theorem graphLaplacian_q1Vertex (b : ℕ) (m : ℕ) (φ : BDVertex b m → ℝ) :
    graphLaplacian b m φ (q1Vertex b m) =
      φ (bdDst b m (leftCornerEdge b m)) - φ (q1Vertex b m) := by
  rw [graphLaplacian_def, bdDeg_q1Vertex, Finset.sum_eq_single (leftCornerEdge b m)]
  · simp [bdSrc_leftCornerEdge, bdOtherEnd_def]
  · intro e he_mem he
    have hnot : ¬(bdSrc b m e = q1Vertex b m ∨ bdDst b m e = q1Vertex b m) := by
      have hunique : ∀ (k : ℕ) (d : BDEdge b k),
          bdSrc b k d = q1Vertex b k ∨ bdDst b k d = q1Vertex b k → d = leftCornerEdge b k := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ihk =>
            rintro ⟨i, d⟩ (hs | hd)
            · have hi : i = ⟨b, by omega⟩ := by
                have hrel : GlueRel b (q1Vertex b k) (q2Vertex b k)
                    (i, bdSrc b k d) (⟨b, by omega⟩, q1Vertex b k) := Quotient.exact hs
                rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
                · exact congrArg Prod.fst h1
                · rcases hyL with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact False.elim (q1Vertex_ne_q2Vertex b k h2)
                  · dsimp at h1; omega
                · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
              subst hi
              have hs' : bdSrc b k d = q1Vertex b k :=
                cellMap_injective b k ⟨b, by omega⟩ hs
              exact congrArg (fun x : BDEdge b k ↦ ((⟨b, by omega⟩ : Fin (b + 2)), x))
                (ihk d (Or.inl hs'))
            · have hi : i = ⟨b, by omega⟩ := by
                have hrel : GlueRel b (q1Vertex b k) (q2Vertex b k)
                    (i, bdDst b k d) (⟨b, by omega⟩, q1Vertex b k) := Quotient.exact hd
                rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
                · exact congrArg Prod.fst h1
                · rcases hyL with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact False.elim (q1Vertex_ne_q2Vertex b k h2)
                  · dsimp at h1; omega
                · rcases hyR with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
              subst hi
              have hd' : bdDst b k d = q1Vertex b k :=
                cellMap_injective b k ⟨b, by omega⟩ hd
              exact congrArg (fun x : BDEdge b k ↦ ((⟨b, by omega⟩ : Fin (b + 2)), x))
                (ihk d (Or.inr hd'))
      exact fun h ↦ he (hunique m e h)
    exact False.elim (hnot (Finset.mem_filter.mp he_mem).2)
  · intro hmem
    exact False.elim (hmem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl (bdSrc_leftCornerEdge b m)⟩))

private theorem graphLaplacian_q2Vertex (b : ℕ) (m : ℕ) (φ : BDVertex b m → ℝ) :
    graphLaplacian b m φ (q2Vertex b m) =
      φ (bdSrc b m (rightCornerEdge b m)) - φ (q2Vertex b m) := by
  rw [graphLaplacian_def, bdDeg_q2Vertex, Finset.sum_eq_single (rightCornerEdge b m)]
  · have hne : bdSrc b m (rightCornerEdge b m) ≠ q2Vertex b m := by
      rw [← bdDst_rightCornerEdge b m]
      exact bdSrc_ne_bdDst b m (rightCornerEdge b m)
    simp [bdOtherEnd_def, hne]
  · intro e he_mem he
    have hnot : ¬(bdSrc b m e = q2Vertex b m ∨ bdDst b m e = q2Vertex b m) := by
      have hunique : ∀ (k : ℕ) (d : BDEdge b k),
          bdSrc b k d = q2Vertex b k ∨ bdDst b k d = q2Vertex b k → d = rightCornerEdge b k := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ihk =>
            rintro ⟨i, d⟩ (hs | hd)
            · have hi : i = ⟨b + 1, by omega⟩ := by
                have hrel : GlueRel b (q1Vertex b k) (q2Vertex b k)
                    (i, bdSrc b k d) (⟨b + 1, by omega⟩, q2Vertex b k) := Quotient.exact hs
                rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
                · exact congrArg Prod.fst h1
                · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
                · rcases hyR with ⟨h1, _⟩ | ⟨_, h2⟩
                  · dsimp at h1; omega
                  · exact False.elim (q1Vertex_ne_q2Vertex b k h2.symm)
              subst hi
              have hs' : bdSrc b k d = q2Vertex b k :=
                cellMap_injective b k ⟨b + 1, by omega⟩ hs
              exact congrArg (fun x : BDEdge b k ↦ ((⟨b + 1, by omega⟩ : Fin (b + 2)), x))
                (ihk d (Or.inl hs'))
            · have hi : i = ⟨b + 1, by omega⟩ := by
                have hrel : GlueRel b (q1Vertex b k) (q2Vertex b k)
                    (i, bdDst b k d) (⟨b + 1, by omega⟩, q2Vertex b k) := Quotient.exact hd
                rcases hrel with h1 | ⟨_, hyL⟩ | ⟨_, hyR⟩
                · exact congrArg Prod.fst h1
                · rcases hyL with ⟨h1, _⟩ | ⟨h1, _⟩ <;> dsimp at h1 <;> omega
                · rcases hyR with ⟨h1, _⟩ | ⟨_, h2⟩
                  · dsimp at h1; omega
                  · exact False.elim (q1Vertex_ne_q2Vertex b k h2.symm)
              subst hi
              have hd' : bdDst b k d = q2Vertex b k :=
                cellMap_injective b k ⟨b + 1, by omega⟩ hd
              exact congrArg (fun x : BDEdge b k ↦ ((⟨b + 1, by omega⟩ : Fin (b + 2)), x))
                (ihk d (Or.inr hd'))
      exact fun h ↦ he (hunique m e h)
    exact False.elim (hnot (Finset.mem_filter.mp he_mem).2)
  · intro hmem
    exact False.elim (hmem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inr (bdDst_rightCornerEdge b m)⟩))

/-- Normal derivative convergence and pairing formula at $q_1$ for $u \in \mathrm{dom}\,\Delta$.
-/
theorem tendsto_normalDerivSeqQ1 {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) :
    Tendsto (normalDerivSeqQ1 b u) atTop
      (𝓝 (energyForm b (restrictStar u) (restrictStar (harmonicBasis01 b)) +
        ∫ p, f p * harmonicBasis01 b p ∂(selfSimilarMeasure b))) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hseq_eq : ∀ m : ℕ, normalDerivSeqQ1 b u m =
      energyForm b (restrictStar u) (restrictStar (harmonicBasis01 b)) +
        ∫ p, f p * harmonicBasis01 b p ∂(selfSimilarMeasure b) -
        ∫ p, f p * tentFunction b m (q1Vertex b m) p ∂(selfSimilarMeasure b) := by
    intro m
    let g_m : BubbleDiamondFractal b → ℝ :=
      harmonicBasis01 b - tentFunction b m (q1Vertex b m)
    have hg_m_dom : InEnergyDom b g_m :=
      inEnergyDom_sub hb (tentFunction_inEnergyDom hb 0 _) (tentFunction_inEnergyDom hb m _)
    have hg_m_q1 : g_m (q1Fractal b) = 0 := by
      dsimp only [g_m, Pi.sub_apply]
      have h1 : harmonicBasis01 b (q1Fractal b) = 1 := by
        rw [harmonicBasis01_def, q1Fractal_def, ← toVertexStar_q1Vertex b 0,
          tentFunction_toVertexStar hb]
        simp
      have h2 : tentFunction b m (q1Vertex b m) (q1Fractal b) = 1 := by
        rw [q1Fractal_def, ← toVertexStar_q1Vertex b m, tentFunction_toVertexStar hb]
        simp
      linarith
    have hg_m_q2 : g_m (q2Fractal b) = 0 := by
      dsimp only [g_m, Pi.sub_apply]
      rw [harmonicBasis01_def,
        tentFunction_q2Fractal_eq_zero hb 0 (q1Vertex_ne_q2Vertex b 0),
        tentFunction_q2Fractal_eq_zero hb m (q1Vertex_ne_q2Vertex b m), sub_self]
    have hweak := hu.2.2 g_m hg_m_dom hg_m_q1 hg_m_q2
    have hpair := energyForm_tentFunction hb m (q1Vertex b m) hu.1.2
    rw [← restrictStar_tentFunction hb m (q1Vertex b m), graphLaplacian_q1Vertex, bdDeg_q1Vertex]
      at hpair
    simp only [Nat.cast_one, mul_one] at hpair
    have hdst_eq : (toVertexStar b m (bdDst b m (leftCornerEdge b m)) : BubbleDiamondFractal b) =
        wordMap b (List.replicate m ⟨b, by omega⟩) (q2Fractal b) := by
      rw [toVertexStar_bdDst_leftCornerEdge, q2Fractal_def, wordMap_coe hb]
    have hnormal_pair :
        energyForm b (restrictStar (tentFunction b m (q1Vertex b m))) (restrictStar u) =
          normalDerivSeqQ1 b u m := by
      rw [hpair]
      unfold normalDerivSeqQ1
      have hq1_star : (restrictStar u ∘ toVertexStar b m) (q1Vertex b m) = u (q1Fractal b) := by
        rw [Function.comp_apply, restrictStar_def, toVertexStar_q1Vertex]
        rfl
      have hdst_star : (restrictStar u ∘ toVertexStar b m) (bdDst b m (leftCornerEdge b m)) =
          u (wordMap b (List.replicate m ⟨b, by omega⟩) (q2Fractal b)) := by
        rw [Function.comp_apply, restrictStar_def]
        dsimp only
        rw [hdst_eq]
      rw [hq1_star, hdst_star]
      ring
    have hbilin : energyForm b (restrictStar u) (restrictStar g_m) =
        energyForm b (restrictStar u) (restrictStar (harmonicBasis01 b)) -
          energyForm b (restrictStar (tentFunction b m (q1Vertex b m))) (restrictStar u) := by
      have hres : restrictStar g_m =
          restrictStar (harmonicBasis01 b) - restrictStar (tentFunction b m (q1Vertex b m)) := rfl
      rw [hres, harmonicBasis01_def,
        energyForm_sub_right hb hu.1.2 (tentFunction_inEnergyDom hb 0 _).2
          (tentFunction_inEnergyDom hb m _).2,
        energyForm_symm b (restrictStar (tentFunction b m (q1Vertex b m))) (restrictStar u)]
    have hint_sub : ∫ p, f p * g_m p ∂(selfSimilarMeasure b) =
        ∫ p, f p * harmonicBasis01 b p ∂(selfSimilarMeasure b) -
          ∫ p, f p * tentFunction b m (q1Vertex b m) p ∂(selfSimilarMeasure b) := by
      have hint1 : Integrable (fun p ↦ f p * harmonicBasis01 b p) (selfSimilarMeasure b) :=
        (hu.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun p ↦ f p * tentFunction b m (q1Vertex b m) p)
          (selfSimilarMeasure b) :=
        (hu.2.1.mul (tentFunction_continuous b m _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn : (fun p ↦ f p * g_m p) =
          fun p ↦ f p * harmonicBasis01 b p - f p * tentFunction b m (q1Vertex b m) p := by
        ext p; dsimp [g_m]; ring
      rw [hfn]
      exact integral_sub hint1 hint2
    linarith [hweak, hnormal_pair, hbilin, hint_sub]
  have hfun : normalDerivSeqQ1 b u = fun m ↦
      energyForm b (restrictStar u) (restrictStar (harmonicBasis01 b)) +
        ∫ p, f p * harmonicBasis01 b p ∂(selfSimilarMeasure b) -
        ∫ p, f p * tentFunction b m (q1Vertex b m) p ∂(selfSimilarMeasure b) :=
    funext hseq_eq
  rw [hfun]
  have htail :
      Tendsto (fun m ↦ ∫ p, f p * tentFunction b m (q1Vertex b m) p ∂(selfSimilarMeasure b))
        atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.2.1.continuousOn
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    have hb2_gt_one : (1 : ℝ) < (b : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
      linarith
    have hinv_lt : ((b : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb2_gt_one
    have hbound : ∀ m : ℕ,
        ‖∫ p, f p * tentFunction b m (q1Vertex b m) p ∂(selfSimilarMeasure b)‖ ≤
          (max C 0 / 2) * (((b : ℝ) + 2)⁻¹) ^ m := by
      intro m
      rw [Real.norm_eq_abs]
      have hint_abs : |∫ p, f p * tentFunction b m (q1Vertex b m) p ∂(selfSimilarMeasure b)| ≤
          ∫ p, (max C 0) * tentFunction b m (q1Vertex b m) p ∂(selfSimilarMeasure b) := by
        refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ fun p ↦ ?_)
        · exact (hu.2.1.mul (tentFunction_continuous b m _)).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact
            (continuous_const.mul (tentFunction_continuous b m _)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        · rw [abs_mul, abs_of_nonneg (tentFunction_nonneg hb m _ _)]
          refine mul_le_mul_of_nonneg_right ?_ (tentFunction_nonneg hb m _ _)
          exact (hC p (Set.mem_univ p)).trans (le_max_left C 0)
      rw [integral_const_mul, integral_tentFunction_eq_deg hb m (q1Vertex b m), bdDeg_q1Vertex]
        at hint_abs
      simp only [Nat.cast_one] at hint_abs
      calc
        |∫ p, f p * tentFunction b m (q1Vertex b m) p ∂(selfSimilarMeasure b)| ≤
            max C 0 * (1 / (2 * ((b : ℝ) + 2) ^ m)) := hint_abs
        _ = (max C 0 / 2) * (((b : ℝ) + 2)⁻¹) ^ m := by
          rw [inv_pow]
          ring
    have hlim0 : Tendsto (fun m ↦ (max C 0 / 2) * (((b : ℝ) + 2)⁻¹) ^ m) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0)
  simpa using (tendsto_const_nhds.sub htail)

theorem normalDerivQ1_eq_pairing {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) :
    normalDerivQ1 b u =
      energyForm b (restrictStar u) (restrictStar (harmonicBasis01 b)) +
        ∫ p, f p * harmonicBasis01 b p ∂(selfSimilarMeasure b) :=
  (tendsto_normalDerivSeqQ1 hb hu).limUnder_eq

/-- Normal derivative convergence and pairing formula at $q_2$ for $u \in \mathrm{dom}\,\Delta$.
-/
theorem tendsto_normalDerivSeqQ2 {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) :
    Tendsto (normalDerivSeqQ2 b u) atTop
      (𝓝 (energyForm b (restrictStar u) (restrictStar (harmonicBasis02 b)) +
        ∫ p, f p * harmonicBasis02 b p ∂(selfSimilarMeasure b))) := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  have hseq_eq : ∀ m : ℕ, normalDerivSeqQ2 b u m =
      energyForm b (restrictStar u) (restrictStar (harmonicBasis02 b)) +
        ∫ p, f p * harmonicBasis02 b p ∂(selfSimilarMeasure b) -
        ∫ p, f p * tentFunction b m (q2Vertex b m) p ∂(selfSimilarMeasure b) := by
    intro m
    let g_m : BubbleDiamondFractal b → ℝ :=
      harmonicBasis02 b - tentFunction b m (q2Vertex b m)
    have hg_m_dom : InEnergyDom b g_m :=
      inEnergyDom_sub hb (tentFunction_inEnergyDom hb 0 _) (tentFunction_inEnergyDom hb m _)
    have hg_m_q1 : g_m (q1Fractal b) = 0 := by
      dsimp only [g_m, Pi.sub_apply]
      rw [harmonicBasis02_def,
        tentFunction_q1Fractal_eq_zero hb 0 (q1Vertex_ne_q2Vertex b 0).symm,
        tentFunction_q1Fractal_eq_zero hb m (q1Vertex_ne_q2Vertex b m).symm, sub_self]
    have hg_m_q2 : g_m (q2Fractal b) = 0 := by
      dsimp only [g_m, Pi.sub_apply]
      have h1 : harmonicBasis02 b (q2Fractal b) = 1 := by
        rw [harmonicBasis02_def, q2Fractal_def, ← toVertexStar_q2Vertex b 0,
          tentFunction_toVertexStar hb]
        simp
      have h2 : tentFunction b m (q2Vertex b m) (q2Fractal b) = 1 := by
        rw [q2Fractal_def, ← toVertexStar_q2Vertex b m, tentFunction_toVertexStar hb]
        simp
      linarith
    have hweak := hu.2.2 g_m hg_m_dom hg_m_q1 hg_m_q2
    have hpair := energyForm_tentFunction hb m (q2Vertex b m) hu.1.2
    rw [← restrictStar_tentFunction hb m (q2Vertex b m), graphLaplacian_q2Vertex, bdDeg_q2Vertex]
      at hpair
    simp only [Nat.cast_one, mul_one] at hpair
    have hsrc_eq : (toVertexStar b m (bdSrc b m (rightCornerEdge b m)) : BubbleDiamondFractal b) =
        wordMap b (List.replicate m ⟨b + 1, by omega⟩) (q1Fractal b) := by
      rw [toVertexStar_bdSrc_rightCornerEdge, q1Fractal_def, wordMap_coe hb]
    have hnormal_pair :
        energyForm b (restrictStar (tentFunction b m (q2Vertex b m))) (restrictStar u) =
          normalDerivSeqQ2 b u m := by
      rw [hpair]
      unfold normalDerivSeqQ2
      have hq2_star : (restrictStar u ∘ toVertexStar b m) (q2Vertex b m) = u (q2Fractal b) := by
        rw [Function.comp_apply, restrictStar_def, toVertexStar_q2Vertex]
        rfl
      have hsrc_star : (restrictStar u ∘ toVertexStar b m) (bdSrc b m (rightCornerEdge b m)) =
          u (wordMap b (List.replicate m ⟨b + 1, by omega⟩) (q1Fractal b)) := by
        rw [Function.comp_apply, restrictStar_def]
        dsimp only
        rw [hsrc_eq]
      rw [hq2_star, hsrc_star]
      ring
    have hbilin : energyForm b (restrictStar u) (restrictStar g_m) =
        energyForm b (restrictStar u) (restrictStar (harmonicBasis02 b)) -
          energyForm b (restrictStar (tentFunction b m (q2Vertex b m))) (restrictStar u) := by
      have hres : restrictStar g_m =
          restrictStar (harmonicBasis02 b) - restrictStar (tentFunction b m (q2Vertex b m)) := rfl
      rw [hres, harmonicBasis02_def,
        energyForm_sub_right hb hu.1.2 (tentFunction_inEnergyDom hb 0 _).2
          (tentFunction_inEnergyDom hb m _).2,
        energyForm_symm b (restrictStar (tentFunction b m (q2Vertex b m))) (restrictStar u)]
    have hint_sub : ∫ p, f p * g_m p ∂(selfSimilarMeasure b) =
        ∫ p, f p * harmonicBasis02 b p ∂(selfSimilarMeasure b) -
          ∫ p, f p * tentFunction b m (q2Vertex b m) p ∂(selfSimilarMeasure b) := by
      have hint1 : Integrable (fun p ↦ f p * harmonicBasis02 b p) (selfSimilarMeasure b) :=
        (hu.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun p ↦ f p * tentFunction b m (q2Vertex b m) p)
          (selfSimilarMeasure b) :=
        (hu.2.1.mul (tentFunction_continuous b m _)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hfn : (fun p ↦ f p * g_m p) =
          fun p ↦ f p * harmonicBasis02 b p - f p * tentFunction b m (q2Vertex b m) p := by
        ext p; dsimp [g_m]; ring
      rw [hfn]
      exact integral_sub hint1 hint2
    linarith [hweak, hnormal_pair, hbilin, hint_sub]
  have hfun : normalDerivSeqQ2 b u = fun m ↦
      energyForm b (restrictStar u) (restrictStar (harmonicBasis02 b)) +
        ∫ p, f p * harmonicBasis02 b p ∂(selfSimilarMeasure b) -
        ∫ p, f p * tentFunction b m (q2Vertex b m) p ∂(selfSimilarMeasure b) :=
    funext hseq_eq
  rw [hfun]
  have htail :
      Tendsto (fun m ↦ ∫ p, f p * tentFunction b m (q2Vertex b m) p ∂(selfSimilarMeasure b))
        atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.2.1.continuousOn
    have hC0 : 0 ≤ max C 0 := le_max_right C 0
    have hb2_gt_one : (1 : ℝ) < (b : ℝ) + 2 := by
      have : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
      linarith
    have hinv_lt : ((b : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb2_gt_one
    have hbound : ∀ m : ℕ,
        ‖∫ p, f p * tentFunction b m (q2Vertex b m) p ∂(selfSimilarMeasure b)‖ ≤
          (max C 0 / 2) * (((b : ℝ) + 2)⁻¹) ^ m := by
      intro m
      rw [Real.norm_eq_abs]
      have hint_abs : |∫ p, f p * tentFunction b m (q2Vertex b m) p ∂(selfSimilarMeasure b)| ≤
          ∫ p, (max C 0) * tentFunction b m (q2Vertex b m) p ∂(selfSimilarMeasure b) := by
        refine abs_integral_le_integral_abs.trans (integral_mono ?_ ?_ fun p ↦ ?_)
        · exact (hu.2.1.mul (tentFunction_continuous b m _)).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        · exact
            (continuous_const.mul (tentFunction_continuous b m _)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
        · rw [abs_mul, abs_of_nonneg (tentFunction_nonneg hb m _ _)]
          refine mul_le_mul_of_nonneg_right ?_ (tentFunction_nonneg hb m _ _)
          exact (hC p (Set.mem_univ p)).trans (le_max_left C 0)
      rw [integral_const_mul, integral_tentFunction_eq_deg hb m (q2Vertex b m), bdDeg_q2Vertex]
        at hint_abs
      simp only [Nat.cast_one] at hint_abs
      calc
        |∫ p, f p * tentFunction b m (q2Vertex b m) p ∂(selfSimilarMeasure b)| ≤
            max C 0 * (1 / (2 * ((b : ℝ) + 2) ^ m)) := hint_abs
        _ = (max C 0 / 2) * (((b : ℝ) + 2)⁻¹) ^ m := by
          rw [inv_pow]
          ring
    have hlim0 : Tendsto (fun m ↦ (max C 0 / 2) * (((b : ℝ) + 2)⁻¹) ^ m) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim0)
  simpa using (tendsto_const_nhds.sub htail)

theorem normalDerivQ2_eq_pairing {b : ℕ} (hb : 1 ≤ b)
    {u f : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) :
    normalDerivQ2 b u =
      energyForm b (restrictStar u) (restrictStar (harmonicBasis02 b)) +
        ∫ p, f p * harmonicBasis02 b p ∂(selfSimilarMeasure b) :=
  (tendsto_normalDerivSeqQ2 hb hu).limUnder_eq

/-- Gauss-Green formula on the bubble-diamond fractal $K_b$ (Proposition 2.9 of
`arXiv:2411.16881`): for every $u \in \mathrm{dom}\,\Delta$ with $\Delta u = f$ and every
$g \in \mathrm{dom}\,\mathcal{E}$,
$\mathcal{E}(u, g) = -\int_{K_b} (\Delta u) g\,d\mu + g(q_1)\partial_n u(q_1) +
g(q_2)\partial_n u(q_2)$. -/
theorem gauss_green {b : ℕ} (hb : 1 ≤ b)
    {u f g : BubbleDiamondFractal b → ℝ} (hu : HasWeakLaplacian b u f) (hg : InEnergyDom b g) :
    energyForm b (restrictStar u) (restrictStar g) =
      -(∫ p, f p * g p ∂(selfSimilarMeasure b)) +
        g (q1Fractal b) * normalDerivQ1 b u +
        g (q2Fractal b) * normalDerivQ2 b u := by
  have : CompactSpace (BubbleDiamondFractal b) := compactSpace_bubbleDiamondFractal hb
  have : IsProbabilityMeasure (selfSimilarMeasure b) := isProbabilityMeasure_selfSimilarMeasure hb
  let g₀ : BubbleDiamondFractal b → ℝ :=
    g - g (q1Fractal b) • harmonicBasis01 b - g (q2Fractal b) • harmonicBasis02 b
  have hg₀_dom : InEnergyDom b g₀ :=
    inEnergyDom_sub hb
      (inEnergyDom_sub hb hg (inEnergyDom_smul _ (tentFunction_inEnergyDom hb 0 _)))
      (inEnergyDom_smul _ (tentFunction_inEnergyDom hb 0 _))
  have hf01_q1 : harmonicBasis01 b (q1Fractal b) = 1 := by
    rw [harmonicBasis01_def, q1Fractal_def, ← toVertexStar_q1Vertex b 0,
      tentFunction_toVertexStar hb]
    simp
  have hf01_q2 : harmonicBasis01 b (q2Fractal b) = 0 := by
    rw [harmonicBasis01_def]
    exact tentFunction_q2Fractal_eq_zero hb 0 (q1Vertex_ne_q2Vertex b 0)
  have hf02_q1 : harmonicBasis02 b (q1Fractal b) = 0 := by
    rw [harmonicBasis02_def]
    exact tentFunction_q1Fractal_eq_zero hb 0 (q1Vertex_ne_q2Vertex b 0).symm
  have hf02_q2 : harmonicBasis02 b (q2Fractal b) = 1 := by
    rw [harmonicBasis02_def, q2Fractal_def, ← toVertexStar_q2Vertex b 0,
      tentFunction_toVertexStar hb]
    simp
  have hg₀_q1 : g₀ (q1Fractal b) = 0 := by
    dsimp only [g₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hf01_q1, hf02_q1]
    ring
  have hg₀_q2 : g₀ (q2Fractal b) = 0 := by
    dsimp only [g₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hf01_q2, hf02_q2]
    ring
  have hweak := hu.2.2 g₀ hg₀_dom hg₀_q1 hg₀_q2
  have hE : energyForm b (restrictStar u) (restrictStar g₀) =
      energyForm b (restrictStar u) (restrictStar g) -
        g (q1Fractal b) * energyForm b (restrictStar u) (restrictStar (harmonicBasis01 b)) -
        g (q2Fractal b) * energyForm b (restrictStar u) (restrictStar (harmonicBasis02 b)) := by
    have hres : restrictStar g₀ =
        restrictStar g - g (q1Fractal b) • restrictStar (harmonicBasis01 b) -
          g (q2Fractal b) • restrictStar (harmonicBasis02 b) := rfl
    have hf01_fin : HasFiniteEnergy b (restrictStar (harmonicBasis01 b)) :=
      (tentFunction_inEnergyDom hb 0 _).2
    have hf02_fin : HasFiniteEnergy b (restrictStar (harmonicBasis02 b)) :=
      (tentFunction_inEnergyDom hb 0 _).2
    rw [hres,
      energyForm_sub_right hb hu.1.2 (hasFiniteEnergy_sub hb hg.2 (hasFiniteEnergy_smul _ hf01_fin))
        (hasFiniteEnergy_smul _ hf02_fin),
      energyForm_sub_right hb hu.1.2 hg.2 (hasFiniteEnergy_smul _ hf01_fin),
      energyForm_smul_right hb _ hu.1.2 hf01_fin,
      energyForm_smul_right hb _ hu.1.2 hf02_fin]
  have hint : ∫ p, f p * g₀ p ∂(selfSimilarMeasure b) =
      ∫ p, f p * g p ∂(selfSimilarMeasure b) -
        g (q1Fractal b) * ∫ p, f p * harmonicBasis01 b p ∂(selfSimilarMeasure b) -
        g (q2Fractal b) * ∫ p, f p * harmonicBasis02 b p ∂(selfSimilarMeasure b) := by
    have hint_g : Integrable (fun p ↦ f p * g p) (selfSimilarMeasure b) :=
      (hu.2.1.mul hg.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_01 : Integrable (fun p ↦ f p * harmonicBasis01 b p) (selfSimilarMeasure b) :=
      (hu.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_02 : Integrable (fun p ↦ f p * harmonicBasis02 b p) (selfSimilarMeasure b) :=
      (hu.2.1.mul (tentFunction_continuous b 0 _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hfn : (fun p ↦ f p * g₀ p) = fun p ↦
        (f p * g p - g (q1Fractal b) * (f p * harmonicBasis01 b p)) -
          g (q2Fractal b) * (f p * harmonicBasis02 b p) := by
      ext p
      dsimp only [g₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hfn]
    refine (integral_sub (hint_g.sub (hint_01.const_mul (g (q1Fractal b))))
      (hint_02.const_mul (g (q2Fractal b)))).trans ?_
    dsimp only [Pi.sub_apply]
    rw [integral_sub hint_g (hint_01.const_mul (g (q1Fractal b))),
      integral_const_mul, integral_const_mul]
  rw [normalDerivQ1_eq_pairing hb hu, normalDerivQ2_eq_pairing hb hu]
  linarith [hweak, hE, hint]

end Papers.arxiv_2411_16881
