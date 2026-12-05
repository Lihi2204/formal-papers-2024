module

public import Papers.arxiv_2410_01749.ForwardLQ

/-!
# Solvability and Optimality of Problem (FLQ) (`arXiv:2410.01749`)

Formalization of Section 4.1 (`thm:4.1`, `eq:4.10`–`eq:411`, lines 1120–1197) of Zhipeng Niu,
Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms, using the repaired terminal matrix regularity
$G \in L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$.

## Main declarations

* `Papers.arxiv_2410_01749.eq_flqOptimalInitialState_of_hamiltonianTriple`,
  `Papers.arxiv_2410_01749.eq_flqOptimalControl_of_hamiltonianTriple`,
  `Papers.arxiv_2410_01749.isFBSDESolution_flq_iff_hamiltonian`:
  equivalence between the stochastic Hamiltonian system (`eq:4.6`) and the reduced
  $\mathrm{FBS}\Delta\mathrm{E}$.
* `Papers.arxiv_2410_01749.isFBSDECoeff_flq`,
  `Papers.arxiv_2410_01749.isDominationMonotoneScaled_flq`: verification of Assumption 3.1
  and scaled Case 1 ($\mu > 0, \nu = 0$) domination-monotonicity (`ass:3.2`, `rmk:3.1`).
* `Papers.arxiv_2410_01749.existsUnique_flqHamiltonianSolution`,
  `Papers.arxiv_2410_01749.existsUnique_flqHamiltonianTriple`,
  `Papers.arxiv_2410_01749.flqCost_sub_eq`, `Papers.arxiv_2410_01749.flqOptimal_le_cost`,
  `Papers.arxiv_2410_01749.eq_flqOptimal_of_cost_le`,
  `Papers.arxiv_2410_01749.flq_solvable_unique`: repaired Theorem 4.1 (`thm:4.1`) and
  variational cost comparison (`eq:4.10`–`eq:411`).

## Source correspondence & errata

`FBSDE2500801new.tex` (`arXiv:2410.01749`), Section 4.1
(`sec:4.1`, `ass:4.1`, `eq:4.6`–`eq:411`, `thm:4.1`, lines 1080, 1120–1197).
Source erratum (Case 1): Section 4.1 states $G \in L^2_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$
at line 1080 while invoking Theorem 3.1 / Assumption 3.2, which requires
$G \in L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{S}^n)$; `Errata.lean` disproves the literal
$L^2$ statement and `ForwardLQSolvability.lean` proves the sharp $L^\infty$-repaired theorem.
-/

public section

open MeasureTheory Filter ProbabilityTheory Matrix
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix.Norms.Elementwise

namespace Papers.arxiv_2410_01749

local notation "Vec" n:max => EuclideanSpace ℝ (Fin n)

/-! ### 1. Reduction of the Problem (FLQ) Hamiltonian System (`eq:4.6`–`eq:4.9`) -/

section HamiltonianReduction

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

/-- Any triple satisfying (`eq:4.6`) has `sliceZeroIso ℱ P (x_bar 0)` equal to
`flqOptimalInitialState ℱ P M y_bar` (`eq:4.7`). -/
theorem eq_flqOptimalInitialState_of_hamiltonianTriple [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar) :
    sliceZeroIso ℱ P (x_bar 0) = flqOptimalInitialState ℱ P M y_bar := by
  have hx0_ae := ((isForwardLQHamiltonianTriple_iff ℱ P w A C B D b σ M G Q R x_bar y_bar
    u_bar).mp hham).2.2.1
  obtain ⟨ω, h1, h2, h3⟩ := ((coeFn_eq_sliceZeroIso ℱ P (x_bar 0)).and
    ((coeFn_eq_sliceZeroIso ℱ P (y_bar 0)).and hx0_ae)).exists
  dsimp only at h1 h2 h3
  rw [← h1, h3, h2, flqOptimalInitialState_def]

/-- Any triple satisfying (`eq:4.6`) has `x_bar 0` equal to
`constSliceL2 ℱ P 0 (flqOptimalInitialState ...)`. -/
theorem x_bar_zero_eq_constSliceL2_of_hamiltonianTriple [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar) :
    x_bar 0 = constSliceL2 ℱ P 0 (flqOptimalInitialState ℱ P M y_bar) := by
  refine sliceL2_ext_ae.mpr ?_
  filter_upwards [coeFn_eq_sliceZeroIso ℱ P (x_bar 0),
    coeFn_constSliceL2 ℱ P 0 (flqOptimalInitialState ℱ P M y_bar)] with ω h1 h2
  rw [h1, h2, eq_flqOptimalInitialState_of_hamiltonianTriple hham]

/-- Any triple satisfying (`eq:4.6`) has `u_bar` equal to `flqOptimalControl ... y_bar`
(`eq:4.8`, `eq:4.9`). -/
theorem eq_flqOptimalControl_of_hamiltonianTriple [IsProbabilityMeasure P]
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w)
    {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ}
    {b σ : AdaptedStepL2 ℱ P (Vec n)} {M : Matrix (Fin n) (Fin n) ℝ}
    {G : Ω → Matrix (Fin n) (Fin n) ℝ} {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ} (hB : IsAdaptedEssBounded ℱ P B)
    (hD : IsAdaptedEssBounded ℱ P D) (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar) :
    u_bar = flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar := by
  ext k : 1; refine sliceL2_ext_ae.mpr ?_
  filter_upwards [((isForwardLQHamiltonianTriple_iff ℱ P w A C B D b σ M G Q R x_bar y_bar
      u_bar).mp hham).2.2.2.2 k,
    coeFn_flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar k, hR_pos k] with ω h5 hopt hω
  simp only [Pi.zero_apply] at h5
  have hRu : euclMul (R k ω) ((u_bar k : Lp (Vec m) 2 P) ω) =
      -(euclMul (B k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
          shiftedFiltration ℱ k.castSucc] ω) +
        euclMul (D k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
          shiftedFiltration ℱ k.castSucc] ω)) := eq_neg_of_add_eq_zero_right h5
  rw [hopt, ← euclMul_neg_right, ← hRu,
    euclMul_inv_cancel_left (posDef_of_sub_smul_one_posSemidef hδ hω)]

/-- Equivalence between solving the reduced FBS$\Delta$E and solving (`eq:4.6`) with the
feedback control (`eq:4.8`). -/
theorem isFBSDESolution_flq_iff_hamiltonian [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (b σ : AdaptedStepL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) (G : Ω → Matrix (Fin n) (Fin n) ℝ)
    (Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ) (R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ)
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    (hR : IsAdaptedEssBounded ℱ P R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef)
    (x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)) :
    IsFBSDESolution ℱ P w (flqFBSDELambda M) (flqFBSDEPhi G) (flqFBSDEF A C Q)
      (flqFBSDEB ℱ P A B D R b) (flqFBSDESigma ℱ P C B D R σ) x_bar y_bar ↔
      IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar
        (flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar) := by
  rw [isFBSDESolution_iff, isForwardLQHamiltonianTriple_iff]
  have h5 : ∀ k : Fin N, (fun ω ↦
      euclMul (B k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
          shiftedFiltration ℱ k.castSucc] ω) +
        euclMul (D k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
          shiftedFiltration ℱ k.castSucc] ω) +
        euclMul (R k ω)
          ((flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar k : Lp (Vec m) 2 P) ω)) =ᵐ[P]
      0 := fun k ↦ by
    filter_upwards [coeFn_flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar k, hR_pos k]
      with ω hopt hω
    dsimp only [Pi.zero_apply]
    rw [hopt, euclMul_neg_right, euclMul_inv_cancel_right (posDef_of_sub_smul_one_posSemidef hδ hω),
      add_neg_cancel]
  have hf_eq : ∀ k : Fin N,
      (fun ω ↦ euclMul (A k ω)ᵀ (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) |
          shiftedFiltration ℱ k.castSucc] ω) +
        euclMul (C k ω)ᵀ (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
          shiftedFiltration ℱ k.castSucc] ω) +
        euclMul (Q k ω) ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)) =
      fun ω ↦ -flqFBSDEF A C Q k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
        (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
        (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
          shiftedFiltration ℱ k.castSucc] ω) := fun k ↦ by
    ext ω; simp only [flqFBSDEF_apply, neg_neg]
  have hx_eq : ∀ k : Fin N, (fun ω ↦
      flqFBSDEB ℱ P A B D R b k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
        (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
        (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
          shiftedFiltration ℱ k.castSucc] ω) +
      w k ω • flqFBSDESigma ℱ P C B D R σ k ω ((x_bar k.castSucc : Lp (Vec n) 2 P) ω)
        (P[((y_bar k.succ : Lp (Vec n) 2 P) : Ω → _) | shiftedFiltration ℱ k.castSucc] ω)
        (P[fun ω' ↦ w k ω' • (y_bar k.succ : Lp (Vec n) 2 P) ω' |
          shiftedFiltration ℱ k.castSucc] ω)) =ᵐ[P] fun ω ↦
      flqDrift ℱ P A B b (flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar) k ω
        ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) +
      w k ω • flqDiff ℱ P C D σ (flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar) k ω
        ((x_bar k.castSucc : Lp (Vec n) 2 P) ω) := fun k ↦ by
    filter_upwards [coeFn_flqOptimalControl ℱ P hw hB hD hR hδ hR_pos y_bar k] with ω hopt
    simp only [flqFBSDEB_apply, flqFBSDESigma_apply, flqDrift_apply, flqDiff_apply, hopt,
      euclMul_neg_right, sub_eq_add_neg]
  simp only [flqFBSDELambda_apply, flqFBSDEPhi_apply]
  refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨fun k ↦ (h3 k).trans (hx_eq k),
      fun k ↦ (h4 k).trans (ae_of_all P fun ω ↦ congrFun (hf_eq k).symm ω), h1, h2, h5⟩,
    fun ⟨h1, h2, h3, h4, _⟩ ↦ ⟨h3, h4, fun k ↦ (h1 k).trans (hx_eq k).symm,
      fun k ↦ (h2 k).trans (ae_of_all P fun ω ↦ congrFun (hf_eq k) ω)⟩⟩

private lemma aesm_euclMul_const {l d : ℕ} {j : Fin (N + 1)} {M : Ω → Matrix (Fin l) (Fin d) ℝ}
    (hM : AEStronglyMeasurable[shiftedFiltration ℱ j] M P) (x : Vec d) :
    AEStronglyMeasurable[shiftedFiltration ℱ j] (fun ω ↦ euclMul (M ω) x) P :=
  continuous_euclMul.comp_aestronglyMeasurable (hM.prodMk aestronglyMeasurable_const)

/-- The reduced Problem (FLQ) FBS$\Delta$E satisfies Assumption 3.1 (`IsFBSDECoeff`). -/
theorem isFBSDECoeff_flq {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (b σ : AdaptedStepL2 ℱ P (Vec n))
    (M : Matrix (Fin n) (Fin n) ℝ) {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R) {δ : ℝ} (hδ : 0 < δ)
    (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef) :
    ∃ L > 0, IsFBSDECoeff ℱ P (flqFBSDELambda M) (flqFBSDEPhi G) (flqFBSDEF A C Q)
      (flqFBSDEB ℱ P A B D R b) (flqFBSDESigma ℱ P C B D R σ) L := by
  rcases (isForwardLQCoeff_iff ℱ P A C B D G Q R).mp hcoeff
    with ⟨hA, hC, hB, hD, hG, hQ, hR⟩
  have hRinv := isAdaptedEssBounded_inv_of_sub_smul_one_posSemidef hR hδ hR_pos
  have hAt := isAdaptedEssBounded_transpose hA; have hCt := isAdaptedEssBounded_transpose hC
  have hBt := isAdaptedEssBounded_transpose hB; have hDt := isAdaptedEssBounded_transpose hD
  obtain ⟨CA, hCA, hbA⟩ := exists_ae_frobeniusNorm_le_of_adapted hA
  obtain ⟨CC, hCC, hbC⟩ := exists_ae_frobeniusNorm_le_of_adapted hC
  obtain ⟨CB, hCB, hbB⟩ := exists_ae_frobeniusNorm_le_of_adapted hB
  obtain ⟨CD, hCD, hbD⟩ := exists_ae_frobeniusNorm_le_of_adapted hD
  obtain ⟨CG, hCG, hbG⟩ := exists_ae_frobeniusNorm_le_of_terminal hG
  obtain ⟨CQ, hCQ, hbQ⟩ := exists_ae_frobeniusNorm_le_of_adapted hQ
  let L : ℝ := matrixFrobeniusNorm M⁻¹ + CG + CA + CC + CQ +
    (CB + CD) * δ⁻¹ * (CB + CD) + 1
  have hMnn := matrixFrobeniusNorm_nonneg M⁻¹
  have hBD : 0 ≤ (CB + CD) * δ⁻¹ * (CB + CD) :=
    mul_nonneg (mul_nonneg (add_nonneg hCB hCD) (inv_nonneg.mpr hδ.le)) (add_nonneg hCB hCD)
  have hL : 0 < L := by positivity
  rw [isTerminalEssBounded_iff] at hG
  rw [isAdaptedEssBounded_iff] at hA hC hB hD hQ hRinv hAt hCt hBt hDt
  refine ⟨L, hL, (isFBSDECoeff_iff _ _ _ _ _ _ _ _).mpr
    ⟨hL, fun x ↦ by simp only [flqFBSDEPhi_apply]; exact aesm_euclMul_const hG.1 x,
      MemLp.zero.ae_eq (ae_of_all P fun _ ↦ by simp [flqFBSDEPhi_apply]),
      fun k x y' z' ↦ ⟨?_, ?_, ?_⟩, fun k ↦ ⟨?_, ?_, ?_⟩, ?_, ?_, fun k ↦ ?_⟩⟩
  · simp only [flqFBSDEF_apply]
    exact (((aesm_euclMul_const (hAt k).1 y').add (aesm_euclMul_const (hCt k).1 z')).add
      (aesm_euclMul_const (hQ k).1 x)).neg
  · simp only [flqFBSDEB_apply]
    have hm : AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦
        euclMul (B k ω) (euclMul (R k ω)⁻¹
          (euclMul (B k ω)ᵀ y' + euclMul (D k ω)ᵀ z'))) P :=
      continuous_euclMul.comp_aestronglyMeasurable ((hB k).1.prodMk
        (continuous_euclMul.comp_aestronglyMeasurable ((hRinv k).1.prodMk
          ((aesm_euclMul_const (hBt k).1 y').add (aesm_euclMul_const (hDt k).1 z')))))
    exact ((aesm_euclMul_const (hA k).1 x).sub hm).add (lpMeas.aestronglyMeasurable (b k))
  · simp only [flqFBSDESigma_apply]
    have hm : AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (fun ω ↦
        euclMul (D k ω) (euclMul (R k ω)⁻¹
          (euclMul (B k ω)ᵀ y' + euclMul (D k ω)ᵀ z'))) P :=
      continuous_euclMul.comp_aestronglyMeasurable ((hD k).1.prodMk
        (continuous_euclMul.comp_aestronglyMeasurable ((hRinv k).1.prodMk
          ((aesm_euclMul_const (hBt k).1 y').add (aesm_euclMul_const (hDt k).1 z')))))
    exact ((aesm_euclMul_const (hC k).1 x).sub hm).add (lpMeas.aestronglyMeasurable (σ k))
  · exact MemLp.zero.ae_eq (ae_of_all P fun _ ↦ by simp [flqFBSDEF_apply])
  · exact (Lp.memLp (b k : Lp (Vec n) 2 P)).ae_eq
      (ae_of_all P fun _ ↦ by simp [flqFBSDEB_apply])
  · exact (Lp.memLp (σ k : Lp (Vec n) 2 P)).ae_eq
      (ae_of_all P fun _ ↦ by simp [flqFBSDESigma_apply])
  · intro y y_bar
    rw [show flqFBSDELambda M y - flqFBSDELambda M y_bar = -euclMul M⁻¹ (y - y_bar) from by
        simp only [flqFBSDELambda_apply, euclMul_sub_right]; module, norm_neg]
    exact (norm_euclMul_le M⁻¹ (y - y_bar)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))
  · filter_upwards [hbG] with ω hωG x x_bar
    rw [show flqFBSDEPhi G ω x - flqFBSDEPhi G ω x_bar = euclMul (G ω) (x - x_bar) from by
        simp only [flqFBSDEPhi_apply, euclMul_sub_right]]
    exact (norm_euclMul_le (G ω) (x - x_bar)).trans
      ((mul_le_mul hωG le_rfl (norm_nonneg _) hCG).trans
        (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)))
  · filter_upwards [hbA k, hbC k, hbB k, hbD k, hbQ k, hR_pos k]
      with ω hωA hωC hωB hωD hωQ hωR θ θ_bar
    let dx := θ.1 - θ_bar.1; let dy' := θ.2.1 - θ_bar.2.1; let dz' := θ.2.2 - θ_bar.2.2
    let q := euclMul (B k ω)ᵀ dy' + euclMul (D k ω)ᵀ dz'
    have hn1 := norm_fst_le_tripleNorm (θ - θ_bar)
    have hn2 := norm_snd_fst_le_tripleNorm (θ - θ_bar)
    have hn3 := norm_snd_snd_le_tripleNorm (θ - θ_bar)
    have ht_nn := tripleNorm_nonneg (θ - θ_bar)
    have hq_le : ‖q‖ ≤ (CB + CD) * tripleNorm (θ - θ_bar) := by
      have hq1 := (norm_euclMul_transpose_le (B k ω) dy').trans (mul_le_mul hωB hn2
        (norm_nonneg _) hCB)
      have hq2 := (norm_euclMul_transpose_le (D k ω) dz').trans (mul_le_mul hωD hn3
        (norm_nonneg _) hCD)
      exact (norm_add_le _ _).trans ((add_le_add hq1 hq2).trans_eq (add_mul CB CD _).symm)
    have hRq_le : ‖euclMul (R k ω)⁻¹ q‖ ≤ δ⁻¹ * (CB + CD) * tripleNorm (θ - θ_bar) :=
      ((norm_euclMul_inv_le_of_sub_smul_one_posSemidef hδ hωR q).trans
        (mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr hδ.le))).trans_eq (by ring)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := (norm_euclMul_transpose_le (A k ω) dy').trans (mul_le_mul hωA hn2
        (norm_nonneg _) hCA)
      have h2 := (norm_euclMul_transpose_le (C k ω) dz').trans (mul_le_mul hωC hn3
        (norm_nonneg _) hCC)
      have h3 := (norm_euclMul_le (Q k ω) dx).trans (mul_le_mul hωQ hn1 (norm_nonneg _) hCQ)
      rw [show flqFBSDEF A C Q k ω θ.1 θ.2.1 θ.2.2 -
            flqFBSDEF A C Q k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          -(euclMul (A k ω)ᵀ dy' + euclMul (C k ω)ᵀ dz' + euclMul (Q k ω) dx) from by
          simp only [flqFBSDEF_apply, dx, dy', dz', euclMul_sub_right]; module, norm_neg]
      have hLge : CA + CC + CQ ≤ L := by dsimp [L]; linarith
      exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add h1 h2)) h3)).trans (by nlinarith)
    · have h1 := (norm_euclMul_le (A k ω) dx).trans (mul_le_mul hωA hn1 (norm_nonneg _) hCA)
      have h2 : ‖euclMul (B k ω) (euclMul (R k ω)⁻¹ q)‖ ≤
          CB * δ⁻¹ * (CB + CD) * tripleNorm (θ - θ_bar) :=
        ((norm_euclMul_le _ _).trans (mul_le_mul hωB hRq_le (norm_nonneg _) hCB)).trans_eq
          (by ring)
      rw [show flqFBSDEB ℱ P A B D R b k ω θ.1 θ.2.1 θ.2.2 -
            flqFBSDEB ℱ P A B D R b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          euclMul (A k ω) dx - euclMul (B k ω) (euclMul (R k ω)⁻¹ q) from by
          simp only [flqFBSDEB_apply, dx, dy', dz', q, euclMul_sub_right, euclMul_add_right]
          module]
      have hCBCD : CB * δ⁻¹ * (CB + CD) ≤ (CB + CD) * δ⁻¹ * (CB + CD) := by
        gcongr; exact le_add_of_nonneg_right hCD
      have hLge : CA + CB * δ⁻¹ * (CB + CD) ≤ L := by dsimp [L]; linarith
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans (by nlinarith)
    · have h1 := (norm_euclMul_le (C k ω) dx).trans (mul_le_mul hωC hn1 (norm_nonneg _) hCC)
      have h2 : ‖euclMul (D k ω) (euclMul (R k ω)⁻¹ q)‖ ≤
          CD * δ⁻¹ * (CB + CD) * tripleNorm (θ - θ_bar) :=
        ((norm_euclMul_le _ _).trans (mul_le_mul hωD hRq_le (norm_nonneg _) hCD)).trans_eq
          (by ring)
      rw [show flqFBSDESigma ℱ P C B D R σ k ω θ.1 θ.2.1 θ.2.2 -
            flqFBSDESigma ℱ P C B D R σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          euclMul (C k ω) dx - euclMul (D k ω) (euclMul (R k ω)⁻¹ q) from by
          simp only [flqFBSDESigma_apply, dx, dy', dz', q, euclMul_sub_right, euclMul_add_right]
          module]
      have hCDCB : CD * δ⁻¹ * (CB + CD) ≤ (CB + CD) * δ⁻¹ * (CB + CD) := by
        gcongr; exact le_add_of_nonneg_left hCB
      have hLge : CC + CD * δ⁻¹ * (CB + CD) ≤ L := by dsimp [L]; linarith
      exact ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans (by nlinarith)

/-- The reduced Problem (FLQ) FBS$\Delta$E satisfies scaled domination-monotonicity
(`IsDominationMonotoneScaled`) in Case 1 (`μ > 0, ν = 0`) with domination matrices
`(1, 0, 0, B_kᵀ, D_kᵀ)`. -/
theorem isDominationMonotoneScaled_flq {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (b σ : AdaptedStepL2 ℱ P (Vec n))
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    (hR : IsAdaptedEssBounded ℱ P R) (hass : IsForwardLQAss ℱ P M G Q R) :
    ∃ μ K, 0 < μ ∧ 0 < K ∧ IsDominationMonotoneScaled ℱ P
      (flqFBSDELambda M) (flqFBSDEPhi G) (flqFBSDEF A C Q)
      (flqFBSDEB ℱ P A B D R b) (flqFBSDESigma ℱ P C B D R σ) μ 0
      (1 : Matrix (Fin n) (Fin n) ℝ) (0 : Ω → Matrix (Fin n) (Fin n) ℝ)
      (0 : Fin N → Ω → Matrix (Fin m) (Fin n) ℝ)
      (fun k ω ↦ (B k ω)ᵀ) (fun k ω ↦ (D k ω)ᵀ) K := by
  rcases (isForwardLQAss_iff ℱ P M G Q R).mp hass with ⟨hM, hG_psd, hQ_psd, δ, hδ, hR_pos⟩
  obtain ⟨c_M, hc_M, hM_coer⟩ := exists_pos_le_inner_euclMul_of_posDef (posDef_inv_of_posDef hM)
  obtain ⟨CB, hCB, hbB⟩ := exists_ae_frobeniusNorm_le_of_adapted hB
  obtain ⟨CD, hCD, hbD⟩ := exists_ae_frobeniusNorm_le_of_adapted hD
  obtain ⟨CR₀, _, hbR⟩ := exists_ae_frobeniusNorm_le_of_adapted hR
  let CR : ℝ := CR₀ + 1; have hCR : 0 < CR := by positivity
  let μ : ℝ := min c_M (δ / CR ^ 2); have hμ : 0 < μ := lt_min hc_M (by positivity)
  let K : ℝ := max (μ * max (matrixFrobeniusNorm M⁻¹) (max CB CD * δ⁻¹)) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ (1 : ℝ))
  refine ⟨μ, K, hμ, hK, (isDominationMonotoneScaled_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨hK, (isTerminalEssBounded_iff _ _ _).mpr ⟨stronglyMeasurable_zero.aestronglyMeasurable,
      MemLp.zero⟩,
      (isAdaptedEssBounded_iff _ _ _).mpr fun _ ↦ ⟨stronglyMeasurable_zero.aestronglyMeasurable,
        MemLp.zero⟩,
      isAdaptedEssBounded_transpose hB, isAdaptedEssBounded_transpose hD,
      Or.inl ⟨hμ, rfl⟩, fun _ ↦ ⟨?_, fun k ↦ ?_⟩, fun h ↦ absurd h (lt_irrefl 0),
      ?_, ?_, fun k ↦ ?_⟩⟩
  · intro y y_bar
    rw [show flqFBSDELambda M y - flqFBSDELambda M y_bar = -euclMul M⁻¹ (y - y_bar) from by
        simp only [flqFBSDELambda_apply, euclMul_sub_right]; module, norm_neg, euclMul_one]
    have hbd := norm_euclMul_le M⁻¹ (y - y_bar)
    have hle1 : μ * matrixFrobeniusNorm M⁻¹ ≤ K :=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hμ.le).trans (le_max_left _ 1)
    exact ((mul_le_mul_of_nonneg_left hbd hμ.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hle1 (norm_nonneg _))
  · filter_upwards [hbB k, hbD k, hR_pos k] with ω hωB hωD hωR x y z y_bar z_bar
    let q := euclMul (B k ω)ᵀ (y - y_bar) + euclMul (D k ω)ᵀ (z - z_bar)
    have hRq := norm_euclMul_inv_le_of_sub_smul_one_posSemidef hδ hωR q
    have hleB : μ * (CB * δ⁻¹) ≤ K :=
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_left CB CD)
        (inv_nonneg.mpr hδ.le)).trans (le_max_right _ _)) hμ.le).trans (le_max_left _ 1)
    have hleD : μ * (CD * δ⁻¹) ≤ K :=
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (le_max_right CB CD)
        (inv_nonneg.mpr hδ.le)).trans (le_max_right _ _)) hμ.le).trans (le_max_left _ 1)
    refine ⟨?_, ?_⟩
    · rw [show flqFBSDEB ℱ P A B D R b k ω x y z -
            flqFBSDEB ℱ P A B D R b k ω x y_bar z_bar =
          -euclMul (B k ω) (euclMul (R k ω)⁻¹ q) from by
          simp only [flqFBSDEB_apply, q, euclMul_sub_right, euclMul_add_right]; module, norm_neg]
      have h1 : ‖euclMul (B k ω) (euclMul (R k ω)⁻¹ q)‖ ≤ CB * δ⁻¹ * ‖q‖ :=
        ((norm_euclMul_le _ _).trans (mul_le_mul hωB hRq (norm_nonneg _) hCB)).trans_eq (by ring)
      exact ((mul_le_mul_of_nonneg_left h1 hμ.le).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hleB (norm_nonneg _))
    · rw [show flqFBSDESigma ℱ P C B D R σ k ω x y z -
            flqFBSDESigma ℱ P C B D R σ k ω x y_bar z_bar =
          -euclMul (D k ω) (euclMul (R k ω)⁻¹ q) from by
          simp only [flqFBSDESigma_apply, q, euclMul_sub_right, euclMul_add_right]; module,
        norm_neg]
      have h1 : ‖euclMul (D k ω) (euclMul (R k ω)⁻¹ q)‖ ≤ CD * δ⁻¹ * ‖q‖ :=
        ((norm_euclMul_le _ _).trans (mul_le_mul hωD hRq (norm_nonneg _) hCD)).trans_eq (by ring)
      exact ((mul_le_mul_of_nonneg_left h1 hμ.le).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_right hleD (norm_nonneg _))
  · intro y y_bar
    rw [show flqFBSDELambda M y - flqFBSDELambda M y_bar = -euclMul M⁻¹ (y - y_bar) from by
        simp only [flqFBSDELambda_apply, euclMul_sub_right]; module,
      inner_neg_left, euclMul_one]
    have hMbd := hM_coer (y - y_bar)
    have hμle : μ ≤ c_M := min_le_left _ _
    nlinarith [sq_nonneg ‖y - y_bar‖]
  · filter_upwards [hG_psd] with ω hωG x x_bar
    rw [show flqFBSDEPhi G ω x - flqFBSDEPhi G ω x_bar = euclMul (G ω) (x - x_bar) from by
        simp only [flqFBSDEPhi_apply, euclMul_sub_right]]
    simpa only [zero_mul] using inner_euclMul_nonneg_of_posSemidef hωG (x - x_bar)
  · filter_upwards [hQ_psd k, hR_pos k, hbR k] with ω hωQ hωR hωRb θ θ_bar
    let dx := θ.1 - θ_bar.1; let dy' := θ.2.1 - θ_bar.2.1; let dz' := θ.2.2 - θ_bar.2.2
    let q := euclMul (B k ω)ᵀ dy' + euclMul (D k ω)ᵀ dz'
    have hpair : driverInner
        (flqFBSDEF A C Q k ω θ.1 θ.2.1 θ.2.2 - flqFBSDEF A C Q k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
          flqFBSDEB ℱ P A B D R b k ω θ.1 θ.2.1 θ.2.2 -
            flqFBSDEB ℱ P A B D R b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2,
          flqFBSDESigma ℱ P C B D R σ k ω θ.1 θ.2.1 θ.2.2 -
            flqFBSDESigma ℱ P C B D R σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2) (θ - θ_bar) =
        -inner ℝ (euclMul (R k ω)⁻¹ q) q - inner ℝ (euclMul (Q k ω) dx) dx := by
      change driverInner _ (dx, dy', dz') = _; rw [driverInner_def]
      rw [show flqFBSDEF A C Q k ω θ.1 θ.2.1 θ.2.2 -
            flqFBSDEF A C Q k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          -(euclMul (A k ω)ᵀ dy' + euclMul (C k ω)ᵀ dz' + euclMul (Q k ω) dx) from by
          simp only [flqFBSDEF_apply, dx, dy', dz', euclMul_sub_right]; module,
        show flqFBSDEB ℱ P A B D R b k ω θ.1 θ.2.1 θ.2.2 -
            flqFBSDEB ℱ P A B D R b k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          euclMul (A k ω) dx - euclMul (B k ω) (euclMul (R k ω)⁻¹ q) from by
          simp only [flqFBSDEB_apply, dx, dy', dz', q, euclMul_sub_right, euclMul_add_right]
          module,
        show flqFBSDESigma ℱ P C B D R σ k ω θ.1 θ.2.1 θ.2.2 -
            flqFBSDESigma ℱ P C B D R σ k ω θ_bar.1 θ_bar.2.1 θ_bar.2.2 =
          euclMul (C k ω) dx - euclMul (D k ω) (euclMul (R k ω)⁻¹ q) from by
          simp only [flqFBSDESigma_apply, dx, dy', dz', q, euclMul_sub_right, euclMul_add_right]
          module]
      simp only [inner_neg_left, inner_add_left, inner_sub_left,
        inner_euclMul_left (A k ω) dx dy', inner_euclMul_left (C k ω) dx dz',
        inner_euclMul_left (B k ω) (euclMul (R k ω)⁻¹ q) dy',
        inner_euclMul_left (D k ω) (euclMul (R k ω)⁻¹ q) dz',
        real_inner_comm dx (euclMul (A k ω)ᵀ dy'),
        real_inner_comm dx (euclMul (C k ω)ᵀ dz')]
      rw [show q = euclMul (B k ω)ᵀ dy' + euclMul (D k ω)ᵀ dz' from rfl, inner_add_right]
      ring
    have hR_coer := le_inner_euclMul_inv_of_sub_smul_one_posSemidef hδ hωR hCR
      (hωRb.trans (le_add_of_nonneg_right zero_le_one)) q
    have hQnn := inner_euclMul_nonneg_of_posSemidef hωQ dx
    have hμle : μ ≤ δ / CR ^ 2 := min_le_right _ _
    simp only [zero_mul, neg_zero, zero_sub]
    change driverInner _ (θ - θ_bar) ≤ -(μ * ‖q‖ ^ 2)
    rw [hpair]; nlinarith [sq_nonneg ‖q‖]

/-- Unique solvability of the Problem (FLQ) Hamiltonian system (`eq:4.6`) in
`CoupledPathL2 ℱ P n` (`thm:4.1`, with repaired $G \in L^\infty_{\mathcal{F}_{N-1}}$). -/
theorem existsUnique_flqHamiltonianSolution [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (b σ : AdaptedStepL2 ℱ P (Vec n))
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R) (hass : IsForwardLQAss ℱ P M G Q R) :
    ∃! z : CoupledPathL2 ℱ P n,
      IsForwardLQHamiltonianSolution ℱ P w A C B D b σ M G Q R z.fst z.snd := by
  obtain ⟨_, _, _, δ, hδ, hR_pos⟩ := (isForwardLQAss_iff ℱ P M G Q R).mp hass
  obtain ⟨L, _, hL⟩ := isFBSDECoeff_flq b σ M hcoeff hδ hR_pos
  obtain ⟨μ, K, _, _, hdm⟩ :=
    isDominationMonotoneScaled_flq b σ hcoeff.adaptedB hcoeff.adaptedD hcoeff.adaptedR hass
  obtain ⟨z, hz, huniq⟩ := existsUnique_fbsdeSolution_of_scaled hw hL hdm
  refine ⟨z, (isForwardLQHamiltonianSolution_iff ℱ P _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
    ⟨flqOptimalControl ℱ P hw hcoeff.adaptedB hcoeff.adaptedD hcoeff.adaptedR hδ hR_pos z.snd,
      (isFBSDESolution_flq_iff_hamiltonian hw b σ M G Q R
        hcoeff.adaptedB hcoeff.adaptedD hcoeff.adaptedR hδ hR_pos z.fst z.snd).mp hz⟩,
    fun z' hz' ↦ ?_⟩
  obtain ⟨u', hu'⟩ := (isForwardLQHamiltonianSolution_iff ℱ P _ _ _ _ _ _ _ _ _ _ _ _ _).mp hz'
  rw [eq_flqOptimalControl_of_hamiltonianTriple hw hcoeff.adaptedB hcoeff.adaptedD
    hcoeff.adaptedR hδ hR_pos hu'] at hu'
  exact huniq z' ((isFBSDESolution_flq_iff_hamiltonian hw b σ M G Q R
    hcoeff.adaptedB hcoeff.adaptedD hcoeff.adaptedR hδ hR_pos z'.fst z'.snd).mpr hu')

/-- Unique solvability of the full Problem (FLQ) Hamiltonian triple `(x_bar, y_bar, u_bar)`
(`eq:4.6`). -/
theorem existsUnique_flqHamiltonianTriple [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (b σ : AdaptedStepL2 ℱ P (Vec n))
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R) (hass : IsForwardLQAss ℱ P M G Q R) :
    ∃! p : CoupledPathL2 ℱ P n × AdmissibleControlL2 ℱ P m,
      IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R p.1.fst p.1.snd p.2 := by
  obtain ⟨_, _, _, δ, hδ, hR_pos⟩ := (isForwardLQAss_iff ℱ P M G Q R).mp hass
  obtain ⟨z, hz_sol, hz_uniq⟩ := existsUnique_flqHamiltonianSolution hw b σ hcoeff hass
  obtain ⟨u_bar, hu_bar⟩ :=
    (isForwardLQHamiltonianSolution_iff ℱ P _ _ _ _ _ _ _ _ _ _ _ _ _).mp hz_sol
  refine ⟨(z, u_bar), hu_bar, fun ⟨z', u'⟩ h' ↦ ?_⟩
  have hz' : z' = z := hz_uniq z'
    ((isForwardLQHamiltonianSolution_iff ℱ P _ _ _ _ _ _ _ _ _ _ _ _ _).mpr ⟨u', h'⟩)
  subst hz'
  exact Prod.ext rfl
    ((eq_flqOptimalControl_of_hamiltonianTriple hw hcoeff.adaptedB hcoeff.adaptedD
        hcoeff.adaptedR hδ hR_pos h').trans
      (eq_flqOptimalControl_of_hamiltonianTriple hw hcoeff.adaptedB hcoeff.adaptedD
        hcoeff.adaptedR hδ hR_pos hu_bar).symm)

end HamiltonianReduction

/-! ### 2. Variational Cost Difference (`eq:4.10`–`eq:411`) and Repaired Theorem 4.1 (`thm:4.1`)
-/

section CostComparison

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N n m : ℕ}
  {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}

private lemma flqState_eq_of_hamiltonian [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hA : IsAdaptedEssBounded ℱ P A) (hC : IsAdaptedEssBounded ℱ P C)
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar) :
    x_bar = flqState ℱ P hw hA hC hB hD b σ (flqOptimalInitialState ℱ P M y_bar) u_bar := by
  refine eq_flqState_of_isSDESolution ℱ P hw hA hC hB hD b σ ?_
  refine (isSDESolution_iff _ _ _ _ _ _ _).mpr ⟨?_, ((isForwardLQHamiltonianTriple_iff
    ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar).mp hham).1⟩
  rw [x_bar_zero_eq_constSliceL2_of_hamiltonianTriple hham]
  exact coeFn_constSliceL2 ℱ P 0 _

private lemma sliceL2_hamiltonian_y_castSucc [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar)
    (k : Fin N) :
    y_bar k.castSucc =
      sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedA) k
          (bsdeCondExp ℱ P y_bar k) +
        sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedC) k
          (bsdeCondCov ℱ P hw y_bar k) +
        sliceL2_mulVec_adapted ℱ P hcoeff.adaptedQ k (x_bar k.castSucc) := by
  refine sliceL2_ext_ae.mpr ?_
  have h2 := ((isForwardLQHamiltonianTriple_iff ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar).mp
    hham).2.1 k
  have hRHS := sliceL2_add_ae (sliceL2_add_ae
      (coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedA) k
        (bsdeCondExp ℱ P y_bar k))
      (coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedC) k
        (bsdeCondCov ℱ P hw y_bar k)))
    (coeFn_sliceL2_mulVec_adapted ℱ P hcoeff.adaptedQ k (x_bar k.castSucc))
  filter_upwards [h2, hRHS, coeFn_bsdeCondExp y_bar (j := k),
    coeFn_bsdeCondCov hw y_bar (j := k)] with ω hy hR hy' hz'
  rw [hy, hR, hy', hz']

private lemma sliceL2_diff_x_succ [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    (hA : IsAdaptedEssBounded ℱ P A) (hC : IsAdaptedEssBounded ℱ P C)
    (hB : IsAdaptedEssBounded ℱ P B) (hD : IsAdaptedEssBounded ℱ P D)
    {ξ ξ_bar : Vec n} {u u_bar : AdmissibleControlL2 ℱ P m}
    (hx : IsSDESolution ℱ P w (flqDrift ℱ P A B b u) (flqDiff ℱ P C D σ u) ξ
      (flqState ℱ P hw hA hC hB hD b σ ξ u))
    (hx_bar : IsSDESolution ℱ P w (flqDrift ℱ P A B b u_bar) (flqDiff ℱ P C D σ u_bar) ξ_bar
      (flqState ℱ P hw hA hC hB hD b σ ξ_bar u_bar)) (k : Fin N) :
    let x := flqState ℱ P hw hA hC hB hD b σ ξ u
    let x_bar := flqState ℱ P hw hA hC hB hD b σ ξ_bar u_bar
    (x - x_bar) k.succ =
      castSliceL2 ℱ P k.castSucc_le_succ
          (sliceL2_mulVec_adapted ℱ P hA k ((x - x_bar) k.castSucc) +
            sliceL2_mulVec_adapted ℱ P hB k (u k - u_bar k)) +
        mdsDiffusiveStepL2 ℱ P hw k
          (sliceL2_mulVec_adapted ℱ P hC k ((x - x_bar) k.castSucc) +
            sliceL2_mulVec_adapted ℱ P hD k (u k - u_bar k)) := by
  intro x x_bar; refine sliceL2_ext_ae.mpr ?_
  let d₀ := sliceL2_mulVec_adapted ℱ P hA k ((x - x_bar) k.castSucc) +
    sliceL2_mulVec_adapted ℱ P hB k (u k - u_bar k)
  let s₀ := sliceL2_mulVec_adapted ℱ P hC k ((x - x_bar) k.castSucc) +
    sliceL2_mulVec_adapted ℱ P hD k (u k - u_bar k)
  have hd_ae := sliceL2_add_ae
    (coeFn_sliceL2_mulVec_adapted ℱ P hA k ((x - x_bar) k.castSucc))
    (coeFn_sliceL2_mulVec_adapted ℱ P hB k (u k - u_bar k))
  have hs_ae := sliceL2_add_ae
    (coeFn_sliceL2_mulVec_adapted ℱ P hC k ((x - x_bar) k.castSucc))
    (coeFn_sliceL2_mulVec_adapted ℱ P hD k (u k - u_bar k))
  filter_upwards [sliceL2_sub_ae (u₁ := x k.succ) (u₂ := x_bar k.succ) EventuallyEq.rfl
      EventuallyEq.rfl,
    ((isSDESolution_iff _ _ _ _ _ _ _).mp hx).2 k,
    ((isSDESolution_iff _ _ _ _ _ _ _).mp hx_bar).2 k,
    sliceL2_add_ae (u₁ := castSliceL2 ℱ P k.castSucc_le_succ d₀)
      (u₂ := mdsDiffusiveStepL2 ℱ P hw k s₀) EventuallyEq.rfl
      (coeFn_mdsDiffusiveStepL2 ℱ P hw k s₀),
    hd_ae, hs_ae,
    sliceL2_sub_ae (u₁ := x k.castSucc) (u₂ := x_bar k.castSucc) EventuallyEq.rfl EventuallyEq.rfl,
    sliceL2_sub_ae (u₁ := u k) (u₂ := u_bar k) EventuallyEq.rfl EventuallyEq.rfl]
    with ω hsubx hxk hxbk hadd hd hs hdx hdu
  have hx_l : (((x - x_bar) k.succ : SliceL2 ℱ P k.succ (Vec n)) : Lp (Vec n) 2 P) ω =
      (x k.succ : Lp (Vec n) 2 P) ω - (x_bar k.succ : Lp (Vec n) 2 P) ω := hsubx
  have hdx' : (((x - x_bar) k.castSucc : SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) ω =
      (x k.castSucc : Lp (Vec n) 2 P) ω - (x_bar k.castSucc : Lp (Vec n) 2 P) ω := hdx
  have hdu' : ((u k - u_bar k : SliceL2 ℱ P k.castSucc (Vec m)) : Lp (Vec m) 2 P) ω =
      (u k : Lp (Vec m) 2 P) ω - (u_bar k : Lp (Vec m) 2 P) ω := hdu
  rw [hx_l, hxk, hxbk, hadd, coe_castSliceL2, hd, hs, hdx', hdu']
  simp only [flqDrift_apply, flqDiff_apply, euclMul_sub_right, smul_add, smul_sub]; module

private lemma inner_sliceL2_mulVec_adapted_eq_integral {k : Fin N} {d l : ℕ}
    {M : Fin N → Ω → Matrix (Fin d) (Fin l) ℝ} (hM : IsAdaptedEssBounded ℱ P M)
    (u : SliceL2 ℱ P k.castSucc (Vec l)) (v : SliceL2 ℱ P k.castSucc (Vec d)) :
    inner ℝ v (sliceL2_mulVec_adapted ℱ P hM k u) =
      ∫ ω, inner ℝ (euclMul (M k ω) ((u : Lp (Vec l) 2 P) ω)) ((v : Lp (Vec d) 2 P) ω) ∂P := by
  rw [real_inner_comm, inner_sliceL2_eq_integral]
  exact integral_congr_ae ((coeFn_sliceL2_mulVec_adapted ℱ P hM k u).mono fun _ hω ↦ by
    dsimp only; rw [hω])

private lemma flq_delta_one_eq_zero [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R) (hM : M.PosDef)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar)
    (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m) :
    let x := flqState ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
      b σ ξ u
    ∫ ω, inner ℝ (euclMul M ((x_bar 0 : Lp (Vec n) 2 P) ω))
        (((x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P)) ω) ∂P +
      ∫ ω, inner ℝ (euclMul (G ω) ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω))
        (((x (Fin.last N) : Lp (Vec n) 2 P) - (x_bar (Fin.last N) : Lp (Vec n) 2 P)) ω) ∂P +
      ∑ k : Fin N, (∫ ω, inner ℝ (euclMul (Q k ω) ((x_bar k.castSucc : Lp (Vec n) 2 P) ω))
          (((x k.castSucc : Lp (Vec n) 2 P) - (x_bar k.castSucc : Lp (Vec n) 2 P)) ω) ∂P +
        ∫ ω, inner ℝ (euclMul (R k ω) ((u_bar k : Lp (Vec m) 2 P) ω))
          (((u k : Lp (Vec m) 2 P) - (u_bar k : Lp (Vec m) 2 P)) ω) ∂P) = 0 := by
  intro x
  let ξ_bar := flqOptimalInitialState ℱ P M y_bar
  have hx_sol := flqState_isSDESolution ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB
    hcoeff.adaptedD b σ ξ u
  have hxb_eq : x_bar = flqState ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB
      hcoeff.adaptedD b σ ξ_bar u_bar :=
    flqState_eq_of_hamiltonian hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB
      hcoeff.adaptedD hham
  have hxb_sol := flqState_isSDESolution ℱ P hw hcoeff.adaptedA hcoeff.adaptedC
    hcoeff.adaptedB hcoeff.adaptedD b σ ξ_bar u_bar
  have hdiff : ∀ k : Fin N, (x - x_bar) k.succ =
      castSliceL2 ℱ P k.castSucc_le_succ
          (sliceL2_mulVec_adapted ℱ P hcoeff.adaptedA k ((x - x_bar) k.castSucc) +
            sliceL2_mulVec_adapted ℱ P hcoeff.adaptedB k (u k - u_bar k)) +
        mdsDiffusiveStepL2 ℱ P hw k
          (sliceL2_mulVec_adapted ℱ P hcoeff.adaptedC k ((x - x_bar) k.castSucc) +
            sliceL2_mulVec_adapted ℱ P hcoeff.adaptedD k (u k - u_bar k)) := fun k ↦ by
    have hraw := sliceL2_diff_x_succ hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB
      hcoeff.adaptedD hx_sol hxb_sol k
    dsimp only at hraw; rwa [← hxb_eq] at hraw
  have hsbp := adaptedPathL2_summation_by_parts ℱ P hw (x - x_bar) y_bar _ _ hdiff
  have hMy0 : -euclMul M ξ_bar = sliceZeroIso ℱ P (y_bar 0) := by
    dsimp only [ξ_bar]
    rw [flqOptimalInitialState_def, euclMul_neg_right, neg_neg, euclMul_inv_cancel_right hM]
  have hΔ_M : ∫ ω, inner ℝ (euclMul M ((x_bar 0 : Lp (Vec n) 2 P) ω))
      (((x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P)) ω) ∂P =
      -inner ℝ ((x - x_bar) 0) (y_bar 0) := by
    have hx0_eq : (x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P) =
        (constSliceL2 ℱ P 0 (ξ - ξ_bar) : Lp (Vec n) 2 P) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (x 0 : Lp (Vec n) 2 P) (x_bar 0 : Lp (Vec n) 2 P),
        ((isSDESolution_iff _ _ _ _ _ _ _).mp hx_sol).1,
        coeFn_eq_sliceZeroIso ℱ P (x_bar 0), coeFn_constSliceL2 ℱ P 0 (ξ - ξ_bar)]
        with ω hsub h1 h2 hc
      have h1' : ((x 0 : Lp (Vec n) 2 P) : Ω → Vec n) ω = ξ := h1
      rw [hsub, Pi.sub_apply, h1', h2, hc, eq_flqOptimalInitialState_of_hamiltonianTriple hham]
    have hL : ∫ ω, inner ℝ (euclMul M ((x_bar 0 : Lp (Vec n) 2 P) ω))
        (((x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P)) ω) ∂P =
        inner ℝ (euclMul M ξ_bar) (ξ - ξ_bar) := by
      have hae : (fun ω ↦ inner ℝ (euclMul M ((x_bar 0 : Lp (Vec n) 2 P) ω))
          (((x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P)) ω)) =ᵐ[P]
          fun _ ↦ inner ℝ (euclMul M ξ_bar) (ξ - ξ_bar) := by
        filter_upwards [coeFn_eq_sliceZeroIso ℱ P (x_bar 0),
          Lp.coeFn_sub (x 0 : Lp (Vec n) 2 P) (x_bar 0 : Lp (Vec n) 2 P),
          ((isSDESolution_iff _ _ _ _ _ _ _).mp hx_sol).1] with ω h2 hsub h1
        have h1' : ((x 0 : Lp (Vec n) 2 P) : Ω → Vec n) ω = ξ := h1
        rw [h2, eq_flqOptimalInitialState_of_hamiltonianTriple hham, hsub, Pi.sub_apply, h1', h2,
          eq_flqOptimalInitialState_of_hamiltonianTriple hham]
      rw [integral_congr_ae hae, integral_const]; simp
    have hR : -inner ℝ ((x - x_bar) 0) (y_bar 0) = inner ℝ (euclMul M ξ_bar) (ξ - ξ_bar) := by
      change -inner ℝ (((x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P) : Lp _ 2 P))
        (y_bar 0 : Lp _ 2 P) = _
      rw [hx0_eq, show (constSliceL2 ℱ P 0 (ξ - ξ_bar) : Lp (Vec n) 2 P) =
          (constSliceL2 ℱ P 0 (ξ - ξ_bar) : SliceL2 ℱ P 0 (Vec n)) from rfl]
      change -inner ℝ (constSliceL2 ℱ P 0 (ξ - ξ_bar)) (y_bar 0) = _
      rw [inner_sliceZero_left, ← hMy0, inner_neg_right, neg_neg, real_inner_comm]
    rw [hL, hR]
  have hyN := ((isForwardLQHamiltonianTriple_iff ℱ P w A C B D b σ M G Q R x_bar y_bar
    u_bar).mp hham).2.2.2.1
  have hΔ_G : ∫ ω, inner ℝ (euclMul (G ω) ((x_bar (Fin.last N) : Lp (Vec n) 2 P) ω))
      (((x (Fin.last N) : Lp (Vec n) 2 P) - (x_bar (Fin.last N) : Lp (Vec n) 2 P)) ω) ∂P =
      inner ℝ ((x - x_bar) (Fin.last N)) (y_bar (Fin.last N)) := by
    rw [inner_sliceL2_eq_integral,
      show (((x - x_bar) (Fin.last N) : SliceL2 ℱ P (Fin.last N) (Vec n)) : Lp (Vec n) 2 P) =
        (x (Fin.last N) : Lp (Vec n) 2 P) - (x_bar (Fin.last N) : Lp (Vec n) 2 P) from rfl]
    refine integral_congr_ae ?_
    filter_upwards [hyN] with ω hN
    rw [hN]; exact real_inner_comm _ _
  have hΔ_sum : ∀ k : Fin N,
      inner ℝ (sliceL2_mulVec_adapted ℱ P hcoeff.adaptedA k ((x - x_bar) k.castSucc) +
          sliceL2_mulVec_adapted ℱ P hcoeff.adaptedB k (u k - u_bar k))
          (bsdeCondExp ℱ P y_bar k) +
        inner ℝ (sliceL2_mulVec_adapted ℱ P hcoeff.adaptedC k ((x - x_bar) k.castSucc) +
          sliceL2_mulVec_adapted ℱ P hcoeff.adaptedD k (u k - u_bar k))
          (bsdeCondCov ℱ P hw y_bar k) -
        inner ℝ ((x - x_bar) k.castSucc) (y_bar k.castSucc) =
      -(∫ ω, inner ℝ (euclMul (Q k ω) ((x_bar k.castSucc : Lp (Vec n) 2 P) ω))
          (((x k.castSucc : Lp (Vec n) 2 P) - (x_bar k.castSucc : Lp (Vec n) 2 P)) ω) ∂P +
        ∫ ω, inner ℝ (euclMul (R k ω) ((u_bar k : Lp (Vec m) 2 P) ω))
          (((u k : Lp (Vec m) 2 P) - (u_bar k : Lp (Vec m) 2 P)) ω) ∂P) := fun k ↦ by
    have hBD_eq : sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedB) k
          (bsdeCondExp ℱ P y_bar k) +
        sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedD) k
          (bsdeCondCov ℱ P hw y_bar k) =
        -sliceL2_mulVec_adapted ℱ P hcoeff.adaptedR k (u_bar k) := by
      refine sliceL2_ext_ae.mpr ?_
      have hsum_ae := sliceL2_add_ae
        (coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedB) k
          (bsdeCondExp ℱ P y_bar k))
        (coeFn_sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedD) k
          (bsdeCondCov ℱ P hw y_bar k))
      filter_upwards [hsum_ae, coeFn_bsdeCondExp y_bar (j := k),
        coeFn_bsdeCondCov hw y_bar (j := k),
        sliceL2_neg_ae (coeFn_sliceL2_mulVec_adapted ℱ P hcoeff.adaptedR k (u_bar k)),
        ((isForwardLQHamiltonianTriple_iff ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar).mp
          hham).2.2.2.2 k] with ω hs hy' hz' hr h5
      simp only [Pi.zero_apply] at h5
      rw [hs, hy', hz', hr]
      exact eq_neg_of_add_eq_zero_left h5
    have hBD_int : inner ℝ (u k - u_bar k)
          (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedB) k
            (bsdeCondExp ℱ P y_bar k)) +
        inner ℝ (u k - u_bar k)
          (sliceL2_mulVec_adapted ℱ P (isAdaptedEssBounded_transpose hcoeff.adaptedD) k
            (bsdeCondCov ℱ P hw y_bar k)) =
        -∫ ω, inner ℝ (euclMul (R k ω) ((u_bar k : Lp (Vec m) 2 P) ω))
          (((u k : Lp (Vec m) 2 P) - (u_bar k : Lp (Vec m) 2 P)) ω) ∂P := by
      rw [← inner_add_right, hBD_eq, inner_neg_right,
        inner_sliceL2_mulVec_adapted_eq_integral hcoeff.adaptedR (u_bar k) (u k - u_bar k)]
      rfl
    rw [inner_add_left, inner_add_left,
      inner_sliceL2_mulVec_adapted_left ℱ P hcoeff.adaptedA k,
      inner_sliceL2_mulVec_adapted_left ℱ P hcoeff.adaptedB k,
      inner_sliceL2_mulVec_adapted_left ℱ P hcoeff.adaptedC k,
      inner_sliceL2_mulVec_adapted_left ℱ P hcoeff.adaptedD k,
      sliceL2_hamiltonian_y_castSucc hw hcoeff hham k,
      inner_add_right, inner_add_right,
      inner_sliceL2_mulVec_adapted_eq_integral hcoeff.adaptedQ (x_bar k.castSucc)
        ((x - x_bar) k.castSucc),
      show (((x - x_bar) k.castSucc : SliceL2 ℱ P k.castSucc (Vec n)) : Lp (Vec n) 2 P) =
        (x k.castSucc : Lp (Vec n) 2 P) - (x_bar k.castSucc : Lp (Vec n) 2 P) from rfl]
    linarith [hBD_int]
  rw [hΔ_M, hΔ_G]
  have hsbp' : inner ℝ ((x - x_bar) (Fin.last N)) (y_bar (Fin.last N)) -
      inner ℝ ((x - x_bar) 0) (y_bar 0) =
      ∑ k : Fin N, -(∫ ω, inner ℝ (euclMul (Q k ω) ((x_bar k.castSucc : Lp (Vec n) 2 P) ω))
          (((x k.castSucc : Lp (Vec n) 2 P) - (x_bar k.castSucc : Lp (Vec n) 2 P)) ω) ∂P +
        ∫ ω, inner ℝ (euclMul (R k ω) ((u_bar k : Lp (Vec m) 2 P) ω))
          (((u k : Lp (Vec m) 2 P) - (u_bar k : Lp (Vec m) 2 P)) ω) ∂P) := by
    rw [hsbp]; exact Finset.sum_congr rfl fun k _ ↦ hΔ_sum k
  rw [Finset.sum_neg_distrib] at hsbp'
  linarith

private lemma half_quadFormIntegral_sub_of_eq {Q : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hQ : MemLp Q ∞ P) (hQs : ∀ᵐ ω ∂P, (Q ω).IsSymm) {u u₁ u₂ : Lp (Vec n) 2 P}
    (hu : u = u₁ - u₂) :
    (1 / 2 : ℝ) * quadFormIntegral P Q u₁ - (1 / 2 : ℝ) * quadFormIntegral P Q u₂ =
      (1 / 2 : ℝ) * quadFormIntegral P Q u + ∫ ω, inner ℝ (euclMul (Q ω) (u₂ ω)) (u ω) ∂P := by
  subst hu; exact half_quadFormIntegral_sub hQ hQs u₁ u₂

/-- Exact quadratic cost difference (`eq:4.10`, `eq:411`) between an arbitrary pair `(ξ, u)` and
a Hamiltonian solution `(ξ_bar, u_bar)` (`Δ_1 = 0`). -/
theorem flqCost_sub_eq [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R) (hass : IsForwardLQAss ℱ P M G Q R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar)
    (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m) :
    let ξ_bar := flqOptimalInitialState ℱ P M y_bar
    let x := flqState ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
      b σ ξ u
    flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
        b σ M G Q R ξ u -
      flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
        b σ M G Q R ξ_bar u_bar =
      (1 / 2 : ℝ) * (quadFormIntegral P (fun _ ↦ M) (x 0 - x_bar 0) +
        quadFormIntegral P G (x (Fin.last N) - x_bar (Fin.last N)) +
        ∑ k : Fin N, (quadFormIntegral P (Q k) (x k.castSucc - x_bar k.castSucc) +
          quadFormIntegral P (R k) (u k - u_bar k))) := by
  intro ξ_bar x
  rcases (isForwardLQCoeff_iff ℱ P A C B D G Q R).mp hcoeff
    with ⟨_, _, _, _, hG, hQ, hR⟩
  rcases (isForwardLQAss_iff ℱ P M G Q R).mp hass with ⟨hM, hG_psd, hQ_psd, δ, hδ, hR_pos⟩
  have hxb_eq : flqState ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
      b σ ξ_bar u_bar = x_bar :=
    (flqState_eq_of_hamiltonian hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB
      hcoeff.adaptedD hham).symm
  have hΔ1 := flq_delta_one_eq_zero hw hcoeff hM hham ξ u
  have hM_half := half_quadFormIntegral_sub (memLp_top_const M)
    (ae_of_all P fun _ ↦ isSymm_of_posDef hM) (x 0 : Lp (Vec n) 2 P) (x_bar 0 : Lp (Vec n) 2 P)
  have hG_half := half_quadFormIntegral_sub ((isTerminalEssBounded_iff ℱ P G).mp hG).2
    (hG_psd.mono fun _ hω ↦ isSymm_of_posSemidef hω)
    (x (Fin.last N) : Lp (Vec n) 2 P) (x_bar (Fin.last N) : Lp (Vec n) 2 P)
  have hQ_half := fun k ↦ half_quadFormIntegral_sub ((isAdaptedEssBounded_iff ℱ P Q).mp hQ k).2
    ((hQ_psd k).mono fun _ hω ↦ isSymm_of_posSemidef hω)
    (x k.castSucc : Lp (Vec n) 2 P) (x_bar k.castSucc : Lp (Vec n) 2 P)
  have hR_half := fun k ↦ half_quadFormIntegral_sub ((isAdaptedEssBounded_iff ℱ P R).mp hR k).2
    ((hR_pos k).mono fun _ hω ↦ isSymm_of_posDef (posDef_of_sub_smul_one_posSemidef hδ hω))
    (u k : Lp (Vec m) 2 P) (u_bar k : Lp (Vec m) 2 P)
  have hexp (a a' c c' : ℝ) (f f' g g' : Fin N → ℝ) :
      (1 / 2 : ℝ) * (a + c + ∑ k : Fin N, (f k + g k)) -
        (1 / 2 : ℝ) * (a' + c' + ∑ k : Fin N, (f' k + g' k)) =
      ((1 / 2 : ℝ) * a - (1 / 2 : ℝ) * a') + ((1 / 2 : ℝ) * c - (1 / 2 : ℝ) * c') +
        ∑ k : Fin N, (((1 / 2 : ℝ) * f k - (1 / 2 : ℝ) * f' k) +
          ((1 / 2 : ℝ) * g k - (1 / 2 : ℝ) * g' k)) := by
    simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
  dsimp only [ξ_bar, x] at *
  rw [flqCost_def, flqCost_def, hxb_eq, flqCostOfPath_def, flqCostOfPath_def, hexp, hM_half,
    hG_half]
  simp_rw [hQ_half, hR_half, Finset.sum_add_distrib]
  simp only [mul_add, Finset.mul_sum]; simp only [Finset.sum_add_distrib] at hΔ1
  linarith [hΔ1]

/-- Optimality of a Hamiltonian pair `(flqOptimalInitialState ... y_bar, u_bar)` (`thm:4.1`):
`flqCost ... ξ_bar u_bar ≤ flqCost ... ξ u` for all initial states `ξ` and admissible controls `u`.
-/
theorem flqOptimal_le_cost [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R) (hass : IsForwardLQAss ℱ P M G Q R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar)
    (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m) :
    flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
        b σ M G Q R (flqOptimalInitialState ℱ P M y_bar) u_bar ≤
      flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
        b σ M G Q R ξ u := by
  have hsub := flqCost_sub_eq hw hcoeff hass hham ξ u
  rcases (isForwardLQAss_iff ℱ P M G Q R).mp hass with ⟨hM, hG_psd, hQ_psd, δ, hδ, hR_pos⟩
  let x := flqState ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD b σ ξ u
  have hM_nn := quadFormIntegral_nonneg (ae_of_all P fun _ ↦ hM.posSemidef)
    ((x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P))
  have hG_nn := quadFormIntegral_nonneg hG_psd
    ((x (Fin.last N) : Lp (Vec n) 2 P) - (x_bar (Fin.last N) : Lp (Vec n) 2 P))
  have hsum_nn : 0 ≤ ∑ k : Fin N,
      (quadFormIntegral P (Q k) ((x k.castSucc : Lp (Vec n) 2 P) - (x_bar k.castSucc : Lp _ 2 P)) +
        quadFormIntegral P (R k) ((u k : Lp (Vec m) 2 P) - (u_bar k : Lp (Vec m) 2 P))) :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (quadFormIntegral_nonneg (hQ_psd k) _)
      (quadFormIntegral_nonneg
        ((hR_pos k).mono fun _ hω ↦ (posDef_of_sub_smul_one_posSemidef hδ hω).posSemidef) _)
  dsimp only at hsub
  linarith [hsub, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
    (add_nonneg (add_nonneg hM_nn hG_nn) hsum_nn)]

/-- Uniqueness of the optimal initial state and control (`thm:4.1`): any `(ξ, u)` achieving cost
at most that of `(ξ_bar, u_bar)` equals `(ξ_bar, u_bar)`. -/
theorem eq_flqOptimal_of_cost_le [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} {b σ : AdaptedStepL2 ℱ P (Vec n)}
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R) (hass : IsForwardLQAss ℱ P M G Q R)
    {x_bar y_bar : AdaptedPathL2 ℱ P (Vec n)} {u_bar : AdmissibleControlL2 ℱ P m}
    (hham : IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R x_bar y_bar u_bar)
    {ξ : Vec n} {u : AdmissibleControlL2 ℱ P m}
    (hle : flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
        b σ M G Q R ξ u ≤
      flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
        b σ M G Q R (flqOptimalInitialState ℱ P M y_bar) u_bar) :
    ξ = flqOptimalInitialState ℱ P M y_bar ∧ u = u_bar := by
  have hsub := flqCost_sub_eq hw hcoeff hass hham ξ u
  rcases (isForwardLQAss_iff ℱ P M G Q R).mp hass with ⟨hM, hG_psd, hQ_psd, δ, hδ, hR_pos⟩
  let x := flqState ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD b σ ξ u
  have hM_nn := quadFormIntegral_nonneg (ae_of_all P fun _ ↦ hM.posSemidef)
    ((x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P))
  have hG_nn := quadFormIntegral_nonneg hG_psd
    ((x (Fin.last N) : Lp (Vec n) 2 P) - (x_bar (Fin.last N) : Lp (Vec n) 2 P))
  have hQ_nn : 0 ≤ ∑ k : Fin N, quadFormIntegral P (Q k)
      ((x k.castSucc : Lp (Vec n) 2 P) - (x_bar k.castSucc : Lp (Vec n) 2 P)) :=
    Finset.sum_nonneg fun k _ ↦ quadFormIntegral_nonneg (hQ_psd k) _
  have hR_nn : 0 ≤ ∑ k : Fin N, quadFormIntegral P (R k)
      ((u k : Lp (Vec m) 2 P) - (u_bar k : Lp (Vec m) 2 P)) :=
    Finset.sum_nonneg fun k _ ↦ quadFormIntegral_nonneg
      ((hR_pos k).mono fun _ hω ↦ (posDef_of_sub_smul_one_posSemidef hδ hω).posSemidef) _
  dsimp only at hsub; simp only [Finset.sum_add_distrib] at hsub
  have hM_le : quadFormIntegral P (fun _ ↦ M)
      ((x 0 : Lp (Vec n) 2 P) - (x_bar 0 : Lp (Vec n) 2 P)) ≤ 0 := by linarith
  have hR_le : ∑ k : Fin N, quadFormIntegral P (R k)
      ((u k : Lp (Vec m) 2 P) - (u_bar k : Lp (Vec m) 2 P)) ≤ 0 := by linarith
  have hx0_lp := eq_zero_of_quadFormIntegral_const_le_zero_of_posDef hM hM_le
  have hx0_eq : x 0 = x_bar 0 := Subtype.ext (sub_eq_zero.mp hx0_lp)
  have hx_sol := flqState_isSDESolution ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB
    hcoeff.adaptedD b σ ξ u
  obtain ⟨ω, hω1, hω2⟩ := (((isSDESolution_iff _ _ _ _ _ _ _).mp hx_sol).1.and
    ((congrArg (fun s : SliceL2 ℱ P 0 (Vec n) ↦ ((s : Lp (Vec n) 2 P) : Ω → Vec n)) hx0_eq ▸
      coeFn_eq_sliceZeroIso ℱ P (x_bar 0)) :
      ((x 0 : Lp (Vec n) 2 P) : Ω → Vec n) =ᵐ[P] fun _ ↦ sliceZeroIso ℱ P (x_bar 0))).exists
  have hξ : ξ = flqOptimalInitialState ℱ P M y_bar := by
    dsimp only [x] at hω2
    exact (hω1.symm.trans hω2).trans (eq_flqOptimalInitialState_of_hamiltonianTriple hham)
  have hzero := eq_zero_of_sum_quadFormIntegral_le_zero
    (fun k ↦ ((isAdaptedEssBounded_iff ℱ P R).mp hcoeff.adaptedR k).2) hδ hR_pos hR_le
  refine ⟨hξ, ?_⟩
  ext k : 1; exact Subtype.ext (sub_eq_zero.mp (hzero k))

/-- Repaired Theorem 4.1 (`\label{thm:4.1}`, with $G \in L^\infty_{\mathcal{F}_{N-1}}$):
under Assumption 4.1, the Hamiltonian system (`eq:4.6`) admits a unique solution
`(x_bar, y_bar)`, `ξ_bar = -M⁻¹ y_bar 0` (`eq:4.7`) is the unique optimal initial state, and
`u_bar k = -R_k⁻¹ (B_kᵀ y'_{k+1} + D_kᵀ z'_{k+1})` (`eq:4.8`) is the unique optimal control of
Problem (FLQ). -/
theorem flq_solvable_unique [IsProbabilityMeasure P] {w : Fin N → Ω → ℝ}
    (hw : IsMartingaleDiffSeq ℱ P w) {A C : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ}
    {B D : Fin N → Ω → Matrix (Fin n) (Fin m) ℝ} (b σ : AdaptedStepL2 ℱ P (Vec n))
    {M : Matrix (Fin n) (Fin n) ℝ} {G : Ω → Matrix (Fin n) (Fin n) ℝ}
    {Q : Fin N → Ω → Matrix (Fin n) (Fin n) ℝ} {R : Fin N → Ω → Matrix (Fin m) (Fin m) ℝ}
    (hcoeff : IsForwardLQCoeff ℱ P A C B D G Q R) (hass : IsForwardLQAss ℱ P M G Q R) :
    ∃ (z : CoupledPathL2 ℱ P n) (u_bar : AdmissibleControlL2 ℱ P m),
      IsForwardLQHamiltonianTriple ℱ P w A C B D b σ M G Q R z.fst z.snd u_bar ∧
      (∀ z' : CoupledPathL2 ℱ P n,
        IsForwardLQHamiltonianSolution ℱ P w A C B D b σ M G Q R z'.fst z'.snd → z' = z) ∧
      flqOptimalInitialState ℱ P M z.snd = sliceZeroIso ℱ P (z.fst 0) ∧
      (∀ {δ : ℝ} (hδ : 0 < δ) (hR_pos : ∀ k : Fin N, ∀ᵐ ω ∂P, (R k ω - δ • 1).PosSemidef),
        u_bar = flqOptimalControl ℱ P hw hcoeff.adaptedB hcoeff.adaptedD hcoeff.adaptedR
          hδ hR_pos z.snd) ∧
      (∀ (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m),
        flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
            b σ M G Q R (flqOptimalInitialState ℱ P M z.snd) u_bar ≤
          flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
            b σ M G Q R ξ u) ∧
      (∀ (ξ : Vec n) (u : AdmissibleControlL2 ℱ P m),
        flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
            b σ M G Q R ξ u ≤
          flqCost ℱ P hw hcoeff.adaptedA hcoeff.adaptedC hcoeff.adaptedB hcoeff.adaptedD
            b σ M G Q R (flqOptimalInitialState ℱ P M z.snd) u_bar →
          ξ = flqOptimalInitialState ℱ P M z.snd ∧ u = u_bar) := by
  obtain ⟨z, hz_sol, hz_uniq⟩ := existsUnique_flqHamiltonianSolution hw b σ hcoeff hass
  obtain ⟨u_bar, hu_bar⟩ :=
    (isForwardLQHamiltonianSolution_iff ℱ P _ _ _ _ _ _ _ _ _ _ _ _ _).mp hz_sol
  exact ⟨z, u_bar, hu_bar, hz_uniq,
    (eq_flqOptimalInitialState_of_hamiltonianTriple hu_bar).symm,
    fun hδ hR_pos ↦ eq_flqOptimalControl_of_hamiltonianTriple hw hcoeff.adaptedB hcoeff.adaptedD
      hcoeff.adaptedR hδ hR_pos hu_bar,
    fun ξ u ↦ flqOptimal_le_cost hw hcoeff hass hu_bar ξ u,
    fun ξ u hle ↦ eq_flqOptimal_of_cost_le hw hcoeff hass hu_bar hle⟩

end CostComparison

end Papers.arxiv_2410_01749
