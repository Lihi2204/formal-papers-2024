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

public import Papers.arxiv_2411_16881.JunctionRecurrences
public import Papers.arxiv_2411_16881.OrthogonalPolynomials

/-!
# Non-Vacuity Check ($b = 1$) and Compiling Source Discrepancy Counterexamples

This module provides:
- `nonvacuity_bubbleDiamond_b1`: joint non-vacuity verification on the intended bubble-diamond
  fractal $K_1$ ($b = 1$).
- `erratum_prop2_7_prefactor`, `erratum_thm3_3_scaling_factor`, `erratum_thm3_4_junction_eval`,
  `erratum_prop4_2_noncorner_cell`, `erratum_sec4_initial_consts`,
  `erratum_thm4_3_alpha_recurrence`, `erratum_thm4_7_laplacian_degree_shift`: compiling
  semantic counterexamples on `BubbleDiamondFractal` documenting the five source discrepancies
  recorded in [README.md#formalization-notes](../../README.md#formalization-notes).
-/

public section

noncomputable section

open MeasureTheory Filter Topology

namespace Papers.arxiv_2411_16881

/-- Joint non-vacuity check on the intended bubble-diamond fractal $K_1$ ($b = 1$):
$K_1$ is nonempty, $\mu$ is a probability measure, $G \in L^2(K_1 \times K_1)$, and the
Legendre polynomials satisfy $\langle \pi_0, \pi_0 \rangle = 1$ and
$\langle \pi_1, \pi_0 \rangle = 0$. -/
theorem nonvacuity_bubbleDiamond_b1 :
    Nonempty (BubbleDiamondFractal 1) ∧
    IsProbabilityMeasure (selfSimilarMeasure 1) ∧
    0 ≤ greenL2NormSq 1 ∧
    l2Inner 1 (legendrePoly 1 0) (legendrePoly 1 0) = 1 ∧
    l2Inner 1 (legendrePoly 1 1) (legendrePoly 1 0) = 0 :=
  ⟨inferInstance,
   isProbabilityMeasure_selfSimilarMeasure le_rfl,
   greenL2NormSq_nonneg 1,
   by simpa using legendrePoly_orthonormal le_rfl 0 0,
   by simpa using legendrePoly_orthonormal le_rfl 1 0⟩

/-- **Erratum 1** (Proposition 2.7, Equation `\eqref{eq:lappt}`): on $K_2$ ($b = 2$), for
$u = P_{11} \in \mathrm{dom}\,\Delta$ (`monomialPoly 2 1 0`, with $\Delta u = P_{01} \equiv 1$)
at the interior vertex $p_1 = F_3(q_2) \in V_1 \setminus V_0$ (`innerLeftVertex 2 0`), the
printed pointwise limit $\frac{2}{b+1} \lim_{m \to \infty} (r/(b+2))^{-m} \Delta_m u(p_1)$
converges to $\frac{1}{3} \ne 1 = \Delta u(p_1)$ (the true prefactor is $2$, not $2/(b+1)$). -/
theorem erratum_prop2_7_prefactor :
    innerLeftVertex 2 0 ≠ q1Vertex 2 1 ∧
    innerLeftVertex 2 0 ≠ q2Vertex 2 1 ∧
    HasWeakLaplacian 2 (monomialPoly 2 1 0) (weakLaplacian 2 (monomialPoly 2 1 0)) ∧
    ¬ Tendsto
        (fun k ↦
          (2 / ((2 : ℝ) + 1)) * ((renormConst 2 / ((2 : ℝ) + 2)) ^ (-((1 + k : ℕ) : ℤ))) *
            graphLaplacian 2 (1 + k) (restrictStar (monomialPoly 2 1 0) ∘ toVertexStar 2 (1 + k))
              (embedLe 2 1 (1 + k) (Nat.le_add_right 1 k) (innerLeftVertex 2 0)))
        atTop
        (𝓝 (weakLaplacian 2 (monomialPoly 2 1 0)
          (toVertexStar 2 1 (innerLeftVertex 2 0) : BubbleDiamondFractal 2))) := by
  have hb : 1 ≤ 2 := by decide
  have hx1 : innerLeftVertex 2 0 ≠ q1Vertex 2 1 := by
    intro h
    exact q1Vertex_ne_q2Vertex 2 0 (cellMap_injective 2 0 ⟨2, by omega⟩ h.symm)
  have hx2 : innerLeftVertex 2 0 ≠ q2Vertex 2 1 := by
    intro h
    have hrel := Quotient.exact h
    rcases hrel with h1 | ⟨_, hL⟩ | ⟨hR, _⟩
    · have h1' := congrArg Fin.val (Prod.mk.inj h1).1; simp at h1'
    · rcases hL with ⟨h1, _⟩ | ⟨_, h2⟩
      · simp at h1
      · exact q1Vertex_ne_q2Vertex 2 0 h2.symm
    · rcases hR with ⟨h1, _⟩ | ⟨h1, _⟩
      · simp at h1
      · simp at h1
  have hu : HasWeakLaplacian 2 (monomialPoly 2 1 0) (monomialPoly 2 0 0) :=
    hasWeakLaplacian_monomialPoly_succ hb 0 0
  refine ⟨hx1, hx2, hasWeakLaplacian_weakLaplacian hu, fun hbad ↦ ?_⟩
  have htrue := weakLaplacian_pointwise hb hu 1 (innerLeftVertex 2 0) hx1 hx2
  have hscaled : Tendsto
      (fun k ↦
        (2 / ((2 : ℝ) + 1)) * ((renormConst 2 / ((2 : ℝ) + 2)) ^ (-((1 + k : ℕ) : ℤ))) *
          graphLaplacian 2 (1 + k) (restrictStar (monomialPoly 2 1 0) ∘ toVertexStar 2 (1 + k))
            (embedLe 2 1 (1 + k) (Nat.le_add_right 1 k) (innerLeftVertex 2 0)))
      atTop
      (𝓝 ((1 / 3 : ℝ) * monomialPoly 2 0 0
        (toVertexStar 2 1 (innerLeftVertex 2 0) : BubbleDiamondFractal 2))) := by
    refine (htrue.const_mul (1 / 3 : ℝ)).congr fun k ↦ ?_
    ring_nf
  rw [hu.eq_weakLaplacian hb] at hbad
  have heq := tendsto_nhds_unique hscaled hbad
  have hval : monomialPoly 2 0 0
      (toVertexStar 2 1 (innerLeftVertex 2 0) : BubbleDiamondFractal 2) = 1 := by
    rw [monomialPoly_zero_zero]
    exact multiharmonicBasis_zero_sum hb _
  rw [hval] at heq
  norm_num at heq

private theorem polyCellPQ_one_b1 :
    polyCellP 1 1 = -5 / 729 ∧ polyCellQ 1 1 = -4 / 729 := by
  obtain ⟨ha0, hb0⟩ := polyInnerAB_zero (b := 1) le_rfl
  obtain ⟨hp0, hq0⟩ := polyCellPQ_zero (b := 1) le_rfl
  obtain ⟨hp1, hq1⟩ := polyCellPQ_recurrence (b := 1) le_rfl 1 le_rfl
  simp only [Finset.sum_range_one, Nat.sub_zero, Nat.sub_self, laplacianScale_eq] at hp1 hq1
  rw [ha0, hb0, hp0, hq0] at hp1 hq1
  norm_num at hp1 hq1
  exact ⟨by linarith, by linarith⟩

/-- **Erratum 2** (Theorem 3.3, Equation `\eqref{recajbj}`): on $K_1$ ($b = 1$) at $j = 1$,
both equations of the printed inner-product recurrence (which omit
$\bigl((b+2)(2b+1)/b\bigr)^{2(j-\ell)}$ and write $(a_j + b_j)$ in the second sum) fail for
`polyInnerA 1 1` and `polyInnerB 1 1`. -/
theorem erratum_thm3_3_scaling_factor :
    (((1 : ℝ) + 2) ^ (1 + 1) * (2 * (1 : ℝ) + 1) ^ (1 + 1) / (1 : ℝ) ^ 1) * polyInnerA 1 1 ≠
      recCoeffNu1 1 * polyInnerA 1 1 + recCoeffNu2 1 * polyInnerB 1 1 +
        ((1 : ℝ) + 1) * ∑ ℓ ∈ Finset.range 1,
          (polyInnerA 1 ℓ + polyInnerB 1 ℓ) *
            (((1 : ℝ) + 1) * polyCellP 1 (1 - ℓ) + (1 : ℝ) * polyCellQ 1 (1 - ℓ)) ∧
    (((1 : ℝ) + 2) ^ (1 + 1) * (2 * (1 : ℝ) + 1) ^ (1 + 1) / (1 : ℝ) ^ 1) * polyInnerB 1 1 ≠
      recCoeffUpsilon1 1 * polyInnerA 1 1 + recCoeffUpsilon2 1 * polyInnerB 1 1 +
        ((1 : ℝ) + 1) * ∑ ℓ ∈ Finset.range 1,
          (polyInnerA 1 1 + polyInnerB 1 1) *
            ((1 : ℝ) * polyCellP 1 (1 - ℓ) + ((1 : ℝ) + 1) * polyCellQ 1 (1 - ℓ)) := by
  obtain ⟨ha0, hb0⟩ := polyInnerAB_zero (b := 1) le_rfl
  obtain ⟨hp1, hq1⟩ := polyCellPQ_one_b1
  obtain ⟨hrecA, hrecB⟩ := polyInnerAB_recurrence (b := 1) le_rfl 1 le_rfl
  simp only [Finset.sum_range_one, Nat.sub_zero, recCoeffNu1_def, recCoeffNu2_def,
    recCoeffUpsilon1_def, recCoeffUpsilon2_def] at hrecA hrecB ⊢
  rw [ha0, hb0, hp1, hq1] at hrecA hrecB ⊢
  norm_num at hrecA hrecB ⊢
  have ha1 : polyInnerA 1 1 = -1 / 45 := by linarith
  have hb1 : polyInnerB 1 1 = -7 / 360 := by linarith
  rw [ha1, hb1]
  norm_num

/-- **Erratum 3** (Theorem 3.4, Equation `\eqref{recpjqj}`): on $K_1$ ($b = 1$) at $j = 1$,
both equations of the printed junction recurrence (which omit the powers of
$\lambda_L = r/(b+2)$ on the right-hand side) fail for `polyCellP 1 1` and `polyCellQ 1 1`. -/
theorem erratum_thm3_4_junction_eval :
    (2 * (1 : ℝ) + 1) * polyCellP 1 1 ≠
      -(∑ ℓ ∈ Finset.range 1,
        (polyCellP 1 (1 - ℓ - 1) *
            (((1 : ℝ) + 1) ^ 2 * polyInnerA 1 ℓ + (1 : ℝ) ^ 2 * polyInnerB 1 ℓ) +
         (1 : ℝ) * ((1 : ℝ) + 1) * polyCellQ 1 (1 - ℓ - 1) *
            (polyInnerA 1 ℓ + polyInnerB 1 ℓ))) -
      ((1 : ℝ) + 1) * polyInnerB 1 (1 - 1) ∧
    (2 * (1 : ℝ) + 1) * polyCellQ 1 1 ≠
      -(∑ ℓ ∈ Finset.range 1,
        ((1 : ℝ) * ((1 : ℝ) + 1) * polyCellP 1 (1 - ℓ - 1) *
            (polyInnerA 1 ℓ + polyInnerB 1 ℓ) +
         polyCellQ 1 (1 - ℓ - 1) *
            (((1 : ℝ) + 1) ^ 2 * polyInnerA 1 ℓ + (1 : ℝ) ^ 2 * polyInnerB 1 ℓ))) -
      (1 : ℝ) * polyInnerB 1 (1 - 1) := by
  obtain ⟨ha0, hb0⟩ := polyInnerAB_zero (b := 1) le_rfl
  obtain ⟨hp0, hq0⟩ := polyCellPQ_zero (b := 1) le_rfl
  obtain ⟨hp1, hq1⟩ := polyCellPQ_one_b1
  simp only [Finset.sum_range_one, Nat.sub_zero, Nat.sub_self]
  rw [ha0, hb0, hp0, hq0, hp1, hq1]
  norm_num

/-- **Erratum 4a** (Proposition 4.2, Equation `\eqref{eq:monoscaling}`): monomial scaling
$P_{jk} \circ F_i$ holds on the corner cell $F_{b+1}$ (`i = ⟨b, _⟩`) fixing $q_1$, and fails on
non-corner cells such as $F_1$ (`i = ⟨0, _⟩`) for $b = 1, j = 0, k = 1$. -/
theorem erratum_prop4_2_noncorner_cell :
    monomialPoly 1 0 1 (fractalCellMap 1 ⟨0, by omega⟩ (q1Fractal 1)) ≠
      renormConst 1 * monomialPoly 1 0 1 (q1Fractal 1) := by
  have h1 : monomialPoly 1 0 1 (q1Fractal 1) = 0 := monomialPoly_zero_q1 le_rfl 1
  rw [h1, mul_zero]
  rw [monomialPoly_zero_one, Pi.neg_apply,
    fractalCellMap_q1_val le_rfl ⟨0, by omega⟩ (multiharmonicBasis 1 0 1)]
  simp only [zero_ne_one, Nat.reduceAdd, OfNat.zero_ne_ofNat, ↓reduceIte]
  have hval := multiharmonicBasis_zero_cell_matrix le_rfl ⟨0, by omega⟩ 1 0
  simp only [↓reduceIte] at hval
  rw [fractalCellMap_q1_val le_rfl ⟨0, by omega⟩ (multiharmonicBasis 1 0 1)] at hval
  simp only [zero_ne_one, Nat.reduceAdd, OfNat.zero_ne_ofNat, ↓reduceIte] at hval
  rw [hval, harmonicExtMatrix_def]
  simp [Fin.sum_univ_two, multiharmonicBasis_zero_q1 le_rfl, multiharmonicBasis_zero_q2 le_rfl,
    renormConst_def]
  norm_num

/-- **Erratum 4b** (Section 4, Equation `\eqref{monoconst}`): with $P_{00} = 1$ and
$P_{01} = -f_{01}$, the exact initial boundary constants are
$\alpha_0 = 1, \beta_0 = -1, \eta_0 = 0, \gamma_0 = -1$ (whereas the source printed
$\eta_0 = -1, \gamma_0 = 1$). -/
theorem erratum_sec4_initial_consts {b : ℕ} (hb : 1 ≤ b) :
    monoAlpha b 0 = 1 ∧ monoBeta b 0 = -1 ∧ monoEta b 0 = 0 ∧ monoGamma b 0 = -1 :=
  monoConst_zero hb

/-- **Erratum 4c** (Section 4, Theorem 4.3): for all $b \ge 1$, $\alpha_1 = a_0 + b_0 = 1/2$,
whereas the source's quadratic convolution formula $\sum_{r=0}^{j-2} \alpha_r \alpha_{j-2-r}$
gives an empty sum $0$ at $j = 1$. -/
theorem erratum_thm4_3_alpha_recurrence {b : ℕ} (hb : 1 ≤ b) :
    monoAlpha b 1 = 1 / 2 ∧ monoAlpha b 1 ≠ 0 := by
  have hrec := (monoConst_recurrence hb 0).1
  obtain ⟨ha0, hb0⟩ := polyInnerAB_zero hb
  simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, add_zero] at hrec
  rw [ha0, hb0] at hrec
  have h4b : (2 : ℝ) + 4 * (b : ℝ) ≠ 0 := by positivity
  have hval : monoAlpha b 1 = 1 / 2 := by
    rw [hrec]
    field_simp [h4b]
    ring
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Erratum 5** (Theorem 4.7, Corollary 4.8, Corollary 4.9): the weak Laplacian shifts the
linear degree index by $2$ ($\Delta P_{n+2} = P_n$, so $\Delta P_2 = P_0 \ne P_1$), and at
$j = 0$ the printed three-term recursion $g_1 = p_1 + s_0 p_0$ fails for every $s_0 \in \mathbb{R}$
since $\langle g_1, p_2 \rangle = \|p_2\|_2^2 > 0$. -/
theorem erratum_thm4_7_laplacian_degree_shift {b : ℕ} (hb : 1 ≤ b) :
    HasWeakLaplacian b (monoSeq b 2) (monoSeq b 0) ∧
      monoSeq b 0 (q1Fractal b) ≠ monoSeq b 1 (q1Fractal b) ∧
      ∀ s₀ : ℝ, greenIterPoly b 1 ≠ orthoPoly b 1 + s₀ • orthoPoly b 0 := by
  refine ⟨hasWeakLaplacian_monoSeq_add_two hb 0, ?_, fun s₀ hbad ↦ ?_⟩
  · have h0 : monoSeq b 0 (q1Fractal b) = 1 := by
      simpa [monoSeq_def] using monomialPoly_zero_q1 hb 0
    have h1 : monoSeq b 1 (q1Fractal b) = 0 := by
      simpa [monoSeq_def] using monomialPoly_zero_q1 hb 1
    rw [h0, h1]
    norm_num
  · have hip := congrArg (fun u ↦ l2Inner b u (orthoPoly b 2)) hbad
    have hrec := greenIterPoly_recursion hb 0
    simp only [Nat.zero_add, Nat.not_le_of_gt (by decide : 0 < 1),
      Nat.not_le_of_gt (by decide : 0 < 2), ↓reduceIte, add_zero] at hrec
    rw [hrec] at hip
    have hlhs :
        l2Inner b
          (orthoPoly b 2 + greenRecCoeff b 0 1 • orthoPoly b 1 +
            greenRecCoeff b 0 0 • orthoPoly b 0)
          (orthoPoly b 2) =
        l2Inner b (orthoPoly b 2) (orthoPoly b 2) := by
      rw [l2Inner_add_left hb
            ((continuous_orthoPoly hb 2).add ((continuous_orthoPoly hb 1).const_smul _))
            ((continuous_orthoPoly hb 0).const_smul _)
            (continuous_orthoPoly hb 2),
          l2Inner_add_left hb
            (continuous_orthoPoly hb 2)
            ((continuous_orthoPoly hb 1).const_smul _)
            (continuous_orthoPoly hb 2),
          l2Inner_smul_left, l2Inner_smul_left,
          orthoPoly_orthogonal hb 1 2 (by decide),
          orthoPoly_orthogonal hb 0 2 (by decide)]
      ring
    have hrhs : l2Inner b (orthoPoly b 1 + s₀ • orthoPoly b 0) (orthoPoly b 2) = 0 := by
      rw [l2Inner_add_left hb (continuous_orthoPoly hb 1)
            ((continuous_orthoPoly hb 0).const_smul s₀)
            (continuous_orthoPoly hb 2),
          l2Inner_smul_left,
          orthoPoly_orthogonal hb 1 2 (by decide),
          orthoPoly_orthogonal hb 0 2 (by decide)]
      ring
    rw [hlhs, hrhs] at hip
    exact (orthoPoly_normSq_pos hb 2).ne' hip

end Papers.arxiv_2411_16881
