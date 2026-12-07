module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "Discrete Linear
   Canonical Transform on Graphs: Uncertainty Principle and Sampling", arXiv:2403.19660 (v3),
   https://arxiv.org/abs/2403.19660. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19660.OptimalSampling
public import Papers.arxiv_2403_19660.UncertaintyPrinciple

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arccos
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Source Discrepancy Counterexamples and Joint Non-Vacuity Witness

Explicit finite-dimensional counterexamples on canonical carriers for statement discrepancies in
`arXiv:2403.19660v3`, together with a joint non-degenerate three-vertex witness verifying that
all standing and local hypotheses of the uncertainty principle, sampling recovery, and optimal
sampling theorems are simultaneously satisfiable under standard Lean axioms.

## Main declarations

- **Parameter angle branch mismatch**: `exists_sl2_arccos_ne_arcsin` and
  `exists_sl2_arccos_ne_arcsin_with_glctAngle`.
- **Spectral dissipation sufficiency**:
  `exists_glct_dissipation_printed_cond_with_zero_vertexSpread`.
- **Optimal-sampling objective discrepancies**: `exists_glct_sampling_objective_discrepancy`,
  `exists_optimalSampling_objective_reversal`, `exists_maxSpec_prefix_ne_maxSpecEnergy`, and
  `exists_maxVertex_maxSpec_vs_a_d_optimal_reversal`.
- **Joint intended-domain non-vacuity**: `exists_glct_joint_nonvacuity_fin_three`.

## Source correspondence

Corresponds to `elsarticle-template.tex` (`arXiv:2403.19660v3`):
- Section 2, Subsection 2.1, Definition 1, Eqs. (4)–(5), and Remark 2.
- Section 3, Subsection 3.2, Lemma 2, Theorem 1, Eqs. (17)–(20), and Subsection 3.3.
- Section 4, Subsections 4.1–4.3 (Theorems 2–4, Eqs. (22)–(25)) and Subsection 4.4 (Eqs. (26)–(32),
  Strategy 1 Eq. (26), Strategy 2 Eq. (27), Strategy 3 Eq. (28), Strategy 5 Eq. (30), Remark 5,
  and Table 1 Rows 1–7).

See `README.md` (`## Formalization Notes`) for detailed discussion of the source-formula
discrepancies and their repairs.
-/

public section
noncomputable section

open Complex Matrix
open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2403_19660

/-! ### 1. Internal Norm, Projector, and Pseudoinverse Evaluation Helpers -/

section InternalHelpers

private lemma rect_l2_opNorm_eq_singularValues_zero {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    ‖A‖ = A.toEuclideanLin.singularValues 0 := by
  change ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ = A.toEuclideanLin.singularValues 0
  exact LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero A.toEuclideanLin

private lemma l2_opNorm_of_single_entry {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) (i₀ : m) (j₀ : n) (c : ℂ)
    (hA : ∀ i j, A i j = if i = i₀ ∧ j = j₀ then c else 0) : ‖A‖ = ‖c‖ := by
  refine le_antisymm ?_ (by simpa [hA i₀ j₀] using Matrix.norm_apply_le_l2_opNorm A i₀ j₀)
  let T : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ m :=
    LinearMap.toContinuousLinearMap A.toEuclideanLin
  change ‖T‖ ≤ ‖c‖; refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg c) fun x ↦ ?_
  have hTx : T x = EuclideanSpace.single i₀ (c * x.ofLp j₀) := by
    ext i; change (A *ᵥ x.ofLp) i = (EuclideanSpace.single i₀ (c * x.ofLp j₀)).ofLp i
    rw [Matrix.mulVec, dotProduct, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    by_cases hi : i = i₀
    · subst hi; simp only [↓reduceIte]; rw [Finset.sum_eq_single j₀]
      · simp [hA]
      · intro j _ hj; simp [hA, hj]
      · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
    · simp only [hi, ↓reduceIte]; rw [Finset.sum_eq_zero]; intro j _; simp [hA, hi]
  rw [hTx, EuclideanSpace.single, PiLp.norm_single, norm_mul]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x j₀) (norm_nonneg c)

private lemma localizationMaxEig_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (O : unitaryGroup ι ℂ) (i₀ : ι) (F : Finset ι) :
    localizationMaxEig O {i₀} F = ∑ k ∈ F, ‖(O : Matrix ι ι ℂ) k i₀‖ ^ 2 := by
  let A : Matrix ι ι ℂ := vertexProj ({i₀} : Finset ι) * spectralProj O F
  have hsq : localizationMaxEig O {i₀} F = ‖A * Aᴴ‖ := by
    rw [(localizationMaxEig_eq_sq_opNorm_mul O {i₀} F).1, sq, ← Matrix.l2_opNorm_conjTranspose A,
      ← Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ, Matrix.conjTranspose_conjTranspose]
  have hAA : A * Aᴴ = vertexProj ({i₀} : Finset ι) * spectralProj O F *
      vertexProj ({i₀} : Finset ι) := by
    dsimp [A]; rw [Matrix.conjTranspose_mul, (isHermitian_spectralProj O F).eq,
      (isHermitian_vertexProj {i₀}).eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (spectralProj O F) (spectralProj O F), spectralProj_mul_self,
      Matrix.mul_assoc]
  have hsingle (i j : ι) :
      (vertexProj ({i₀} : Finset ι) * spectralProj O F * vertexProj ({i₀} : Finset ι)) i j =
        if i = i₀ ∧ j = i₀ then spectralProj O F i₀ i₀ else 0 := by
    rw [vertexProj_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀ <;> simp [hi, hj]
  have hdiag : spectralProj O F i₀ i₀ =
      ((∑ k ∈ F, ‖(O : Matrix ι ι ℂ) k i₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [← iglctSubmatrix_mul_glctSubmatrix, Matrix.mul_apply]
    simp only [iglctSubmatrix_apply, glctSubmatrix_apply, Complex.star_def, Complex.conj_mul']
    push_cast; exact Finset.sum_coe_sort F fun k ↦ ((‖(O : Matrix ι ι ℂ) k i₀‖ : ℂ) ^ 2)
  rw [hsq, hAA, l2_opNorm_of_single_entry _ i₀ i₀ _ hsingle, hdiag, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma l2_opNorm_pinv_mul_spectralProj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (D : Matrix κ ι ℂ) (O : unitaryGroup ι ℂ) (F : Finset ι) :
    ‖(D * spectralProj O F).pinv‖ = ‖recoveryPinv D O F‖ := by
  rw [pinv_mul_spectralProj_eq_recoveryMatrix, recoveryMatrix_def]
  let T₁ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ ι :=
    LinearMap.toContinuousLinearMap (iglctSubmatrix O F * recoveryPinv D O F).toEuclideanLin
  let T₂ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ F :=
    LinearMap.toContinuousLinearMap (recoveryPinv D O F).toEuclideanLin
  change ‖T₁‖ = ‖T₂‖
  have hnorm (y : EuclideanSpace ℂ κ) : ‖T₁ y‖ = ‖T₂ y‖ := by
    change ‖(iglctSubmatrix O F * recoveryPinv D O F).toEuclideanLin y‖ = ‖T₂ y‖
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul 2 2 2]
    exact norm_iglctSubmatrix_toEuclideanLin O F (T₂ y)
  exact le_antisymm
    (ContinuousLinearMap.opNorm_le_bound T₁ (norm_nonneg T₂) fun y ↦
      (hnorm y).trans_le (T₂.le_opNorm y))
    (ContinuousLinearMap.opNorm_le_bound T₂ (norm_nonneg T₁) fun y ↦
      (hnorm y).symm.trans_le (T₁.le_opNorm y))

private lemma rank_eq_card_of_left_inv {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {C : Matrix m n ℂ} {G : Matrix n m ℂ} (hGC : G * C = 1) : C.rank = Fintype.card n := by
  refine (Matrix.rank_eq_card_iff_mulVec_injective C).mpr fun u v huv ↦ ?_
  calc u = (G * C) *ᵥ u := by rw [hGC, Matrix.one_mulVec]
    _ = G *ᵥ (C *ᵥ u) := (Matrix.mulVec_mulVec u G C).symm
    _ = G *ᵥ (C *ᵥ v) := by rw [huv]
    _ = (G * C) *ᵥ v := Matrix.mulVec_mulVec v G C
    _ = v := by rw [hGC, Matrix.one_mulVec]

private lemma rank_and_pinv_of_const_one_by_singleton {F : Finset (Fin 3)} {i₀ : Fin 3}
    (hF : F = {i₀}) (C : Matrix (Fin 1) F ℂ) {c : ℂ} (hc : c ≠ 0) (hC : ∀ k p, C k p = c) :
    C.rank = Fintype.card F ∧ C.pinv = Matrix.of (fun (_ : F) (_ : Fin 1) ↦ c⁻¹) := by
  subst hF; let f₀ : ({i₀} : Finset (Fin 3)) := ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hf₀ (p : ({i₀} : Finset (Fin 3))) : p = f₀ := Subtype.ext (Finset.mem_singleton.mp p.2)
  let G : Matrix ({i₀} : Finset (Fin 3)) (Fin 1) ℂ := Matrix.of fun _ _ ↦ c⁻¹
  have hCG : C * G = 1 := by
    ext k l; rw [Fin.eq_zero k, Fin.eq_zero l, Matrix.mul_apply, Matrix.one_apply_eq,
      Finset.univ_unique, Finset.sum_singleton]; dsimp [G]; rw [hC, mul_inv_cancel₀ hc]
  have hGC : G * C = 1 := by
    ext p q; rw [hf₀ p, hf₀ q, Matrix.mul_apply, Matrix.one_apply_eq, Fin.sum_univ_one]
    dsimp [G]; rw [hC, inv_mul_cancel₀ hc]
  refine ⟨rank_eq_card_of_left_inv hGC,
    Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr (Matrix.isMoorePenroseInverse_iff.mpr ?_)⟩
  exact ⟨by rw [hCG, Matrix.one_mul], by rw [hGC, Matrix.one_mul],
    by rw [hCG]; exact Matrix.isHermitian_one, by rw [hGC]; exact Matrix.isHermitian_one⟩

end InternalHelpers

/-! ### 2. GLCT Angle Formula Outside the First Quadrant -/

section AngleCounterexample

private def sl2NegQuarterTurn : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![(0 : ℝ), -1], ![1, 0]], by rw [Matrix.det_fin_two]; norm_num⟩

/-- There exists a special linear parameter matrix `M ∈ SL(2, ℝ)` for which
`Real.arccos (M 0 0 / glctScale M)` and `Real.arcsin (M 0 1 / glctScale M)` disagree, while
`glctAngle M` satisfies both global trigonometric identities `cos (glctAngle M) = M 0 0 / β` and
`sin (glctAngle M) = M 0 1 / β`. -/
theorem exists_sl2_arccos_ne_arcsin_with_glctAngle :
    ∃ M : SpecialLinearGroup (Fin 2) ℝ,
      glctScale M = 1 ∧ Real.arccos (M 0 0 / glctScale M) = π / 2 ∧
      Real.arcsin (M 0 1 / glctScale M) = -(π / 2) ∧
      Real.arccos (M 0 0 / glctScale M) ≠ Real.arcsin (M 0 1 / glctScale M) ∧
      Real.cos (glctAngle M) = M 0 0 / glctScale M ∧
      Real.sin (glctAngle M) = M 0 1 / glctScale M := by
  have hscale : glctScale sl2NegQuarterTurn = 1 := by
    rw [glctScale_def]; change Real.sqrt ((0 : ℝ) ^ 2 + (-1 : ℝ) ^ 2) = 1; norm_num
  refine ⟨sl2NegQuarterTurn, hscale, ?_, ?_, ?_, cos_glctAngle sl2NegQuarterTurn,
    sin_glctAngle sl2NegQuarterTurn⟩
  · change Real.arccos ((0 : ℝ) / glctScale sl2NegQuarterTurn) = π / 2
    rw [hscale, zero_div, Real.arccos_zero]
  · change Real.arcsin ((-1 : ℝ) / glctScale sl2NegQuarterTurn) = -(π / 2)
    rw [hscale, div_one, Real.arcsin_neg_one]
  · change Real.arccos ((0 : ℝ) / glctScale sl2NegQuarterTurn) ≠
      Real.arcsin ((-1 : ℝ) / glctScale sl2NegQuarterTurn)
    rw [hscale, zero_div, div_one, Real.arccos_zero, Real.arcsin_neg_one]
    linarith [Real.pi_pos]

/-- Principal-branch `Real.arccos (M 0 0 / glctScale M)` and `Real.arcsin (M 0 1 / glctScale M)`
do not agree across all parameter matrices `M ∈ SL(2, ℝ)`. -/
theorem exists_sl2_arccos_ne_arcsin :
    ∃ M : SpecialLinearGroup (Fin 2) ℝ,
      Real.arccos (M 0 0 / glctScale M) ≠ Real.arcsin (M 0 1 / glctScale M) := by
  obtain ⟨M, _, _, _, hne, _, _⟩ := exists_sl2_arccos_ne_arcsin_with_glctAngle; exact ⟨M, hne⟩

end AngleCounterexample

/-! ### 3. Spectral Dissipation Counterexample -/

section UncertaintyCounterexamples

private def pythRotFin2 : unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of ![![(4 / 5 : ℂ), 3 / 5], ![-3 / 5, 4 / 5]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num⟩

/-- On a two-vertex graph with a unitary GLCT operator constructed via `glctUnitary`, nonempty
proper subsets `S, F ⊂ Fin 2`, and a unit signal `x` experiencing strict spectral dissipation
`0 < spectralSpread O F x ^ 2 < 1`, the inequality
`1 - localizationMaxEig O Sᶜ F > spectralSpread O F x ^ 2` can hold strictly while
`vertexSpread S x ^ 2 = 0`. -/
theorem exists_glct_dissipation_printed_cond_with_zero_vertexSpread :
    ∃ (Q Q_β : unitaryGroup (Fin 2) ℂ) (Λ_α Λ_ξ : Fin 2 → ℂ)
      (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1)
      (S F : Finset (Fin 2)) (x : EuclideanSpace ℂ (Fin 2)),
      let O := glctUnitary Q Q_β Λ_α Λ_ξ hα hξ
      S.Nonempty ∧ S ≠ Finset.univ ∧ F.Nonempty ∧ F ≠ Finset.univ ∧ ‖x‖ = 1 ∧
      0 < localizationMaxEig O Sᶜ F ∧ localizationMaxEig O Sᶜ F < 1 ∧
      0 < spectralSpread O F x ^ 2 ∧ spectralSpread O F x ^ 2 < 1 ∧
      1 - localizationMaxEig O Sᶜ F > spectralSpread O F x ^ 2 ∧ vertexSpread S x ^ 2 = 0 := by
  have h1 : ∀ _ : Fin 2, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
  let O := glctUnitary 1 pythRotFin2 (fun _ ↦ 1) (fun _ ↦ 1) h1 h1
  let S : Finset (Fin 2) := {0}; let F : Finset (Fin 2) := {0}
  let x : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hO : (O : Matrix (Fin 2) (Fin 2) ℂ) = (pythRotFin2 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [O, glctMatrix_def, Matrix.diagonal_one]
  have hSc : Sᶜ = ({1} : Finset (Fin 2)) := by ext i; fin_cases i <;> simp [S]
  have hlam : localizationMaxEig O Sᶜ F = 9 / 25 := by
    rw [hSc, localizationMaxEig_singleton O 1 F, Finset.sum_singleton, hO]
    change ‖(3 / 5 : ℂ)‖ ^ 2 = 9 / 25; norm_num
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hVx : (vertexProj S).toEuclideanLin x = 0 := by
    ext i; change (vertexProj S *ᵥ x.ofLp) i = 0
    rw [vertexProj_def, Matrix.mulVec_diagonal]; fin_cases i <;> simp [S, x]
  have hSx_sq : spectralSpread O F x ^ 2 = 9 / 25 := by
    rw [spectralSpread_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have hB (i : Fin 2) : ((spectralProj O F).toEuclideanLin x).ofLp i =
        if i = 0 then (12 / 25 : ℂ) else 9 / 25 := by
      change (spectralProj O F *ᵥ x.ofLp) i = _; rw [← iglctSubmatrix_mul_glctSubmatrix]
      fin_cases i <;> simp [x, F, hO, pythRotFin2, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Finset.univ_unique, map_ofNat] <;> norm_num
    change ‖((spectralProj O F).toEuclideanLin x).ofLp 0‖ ^ 2 +
      ‖((spectralProj O F).toEuclideanLin x).ofLp 1‖ ^ 2 = 9 / 25
    rw [hB 0, hB 1]; norm_num
  refine ⟨1, pythRotFin2, fun _ ↦ 1, fun _ ↦ 1, h1, h1, S, F, x,
    ⟨0, Finset.mem_singleton_self 0⟩, ?_, ⟨0, Finset.mem_singleton_self 0⟩, ?_,
    hx_norm, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  · intro hS; have hmem : (1 : Fin 2) ∈ S := hS ▸ Finset.mem_univ 1; simp [S] at hmem
  · intro hF; have hmem : (1 : Fin 2) ∈ F := hF ▸ Finset.mem_univ 1; simp [F] at hmem
  · rw [vertexSpread_def, hVx, norm_zero, sq, mul_zero]

end UncertaintyCounterexamples

/-! ### 4. Optimal-Sampling Objective Discrepancy Counterexample -/

section OptimalSamplingCounterexample

private def pythRotFin3_01 : unitaryGroup (Fin 3) ℂ :=
  ⟨Matrix.of ![![(4 / 5 : ℂ), 3 / 5, 0], ![-3 / 5, 4 / 5, 0], ![0, 0, 1]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> norm_num⟩

private lemma singleton_inv_trace {F : Finset (Fin 3)} {i₀ : Fin 3} (hF : F = {i₀})
    (G : Matrix F F ℂ) {c : ℂ} (hc : c ≠ 0) (hG : ∀ p q : F, G p q = c) : G⁻¹.trace = c⁻¹ := by
  subst hF; let f₀ : ({i₀} : Finset (Fin 3)) := ⟨i₀, Finset.mem_singleton_self i₀⟩
  have hf₀ (p : ({i₀} : Finset (Fin 3))) : p = f₀ := Subtype.ext (Finset.mem_singleton.mp p.2)
  let H : Matrix ({i₀} : Finset (Fin 3)) ({i₀} : Finset (Fin 3)) ℂ := Matrix.of fun _ _ ↦ c⁻¹
  have hGH : G * H = 1 := by
    ext p q; rw [hf₀ p, hf₀ q, Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_unique,
      Finset.sum_singleton]; dsimp [H]; rw [hG, mul_inv_cancel₀ hc]
  have hHG : H * G = 1 := by
    ext p q; rw [hf₀ p, hf₀ q, Matrix.mul_apply, Matrix.one_apply_eq, Finset.univ_unique,
      Finset.sum_singleton]; dsimp [H]; rw [hG, inv_mul_cancel₀ hc]
  have hunit : IsUnit G := ⟨⟨G, H, hGH, hHG⟩, rfl⟩
  have hinv : G⁻¹ = H := ((Matrix.isInnerInverse_iff_eq_inv hunit).mp
    (Matrix.isInnerInverse_iff.mpr (by rw [hGH, Matrix.one_mul]))).symm
  rw [hinv, Matrix.trace, Finset.univ_unique, Finset.sum_singleton]; rfl

/-- On a three-vertex graph with a unitary GLCT operator constructed via `glctUnitary`, proper
nonempty spectral support `F`, and two injective qualified single-vertex sampling maps `s₁, s₂`,
the pseudoinverse Frobenius energy `∑ ‖P i j‖²`, inverse Gram trace
`re ((O^M_F D_S O^{-M}_F)⁻¹.trace)`, and operator norm `‖(D * spectralProj O F).pinv‖` strictly
favor `s₁` over `s₂`, whereas `∑ ‖(spectralDiag F * O * vertexProj S) i j‖²` and
`((spectralDiag F * O * vertexProj S).toEuclideanLin.singularValues 0) ^ 2` strictly favor `s₂`
over `s₁`, and the top squared singular values of `spectralDiag F * O * vertexProj S₁` and
`recoveryPinv (samplingMatrix s₁) O F` disagree. -/
theorem exists_glct_sampling_objective_discrepancy :
    ∃ (Q Q_β : unitaryGroup (Fin 3) ℂ) (Λ_α Λ_ξ : Fin 3 → ℂ)
      (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1)
      (F : Finset (Fin 3)) (s₁ s₂ : Fin 1 → Fin 3),
      let O := glctUnitary Q Q_β Λ_α Λ_ξ hα hξ
      let D₁ := samplingMatrix s₁; let D₂ := samplingMatrix s₂
      let S₁ := Finset.univ.image s₁; let S₂ := Finset.univ.image s₂
      0 < F.card ∧ F.card < 3 ∧ Function.Injective s₁ ∧ Function.Injective s₂ ∧
      IsQualifiedSampling D₁ O F ∧ IsQualifiedSampling D₂ O F ∧
      (∑ i : F, ∑ j : Fin 1, ‖recoveryPinv D₁ O F i j‖ ^ 2) <
        (∑ i : F, ∑ j : Fin 1, ‖recoveryPinv D₂ O F i j‖ ^ 2) ∧
      RCLike.re ((glctSubmatrix O F * vertexProj S₁ * iglctSubmatrix O F)⁻¹.trace) <
        RCLike.re ((glctSubmatrix O F * vertexProj S₂ * iglctSubmatrix O F)⁻¹.trace) ∧
      ‖(D₁ * spectralProj O F).pinv‖ < ‖(D₂ * spectralProj O F).pinv‖ ∧
      (∑ i : Fin 3, ∑ j : Fin 3,
          ‖(spectralDiag F * (O : Matrix (Fin 3) (Fin 3) ℂ) * vertexProj S₂) i j‖ ^ 2) <
        (∑ i : Fin 3, ∑ j : Fin 3,
          ‖(spectralDiag F * (O : Matrix (Fin 3) (Fin 3) ℂ) * vertexProj S₁) i j‖ ^ 2) ∧
      ((spectralDiag F * (O : Matrix (Fin 3) (Fin 3) ℂ) *
          vertexProj S₂).toEuclideanLin.singularValues 0) ^ 2 <
        ((spectralDiag F * (O : Matrix (Fin 3) (Fin 3) ℂ) *
          vertexProj S₁).toEuclideanLin.singularValues 0) ^ 2 ∧
      ((spectralDiag F * (O : Matrix (Fin 3) (Fin 3) ℂ) *
          vertexProj S₁).toEuclideanLin.singularValues 0) ^ 2 ≠
        ((recoveryPinv D₁ O F).toEuclideanLin.singularValues 0) ^ 2 := by
  have h1 : ∀ _ : Fin 3, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
  let O := glctUnitary 1 pythRotFin3_01 (fun _ ↦ 1) (fun _ ↦ 1) h1 h1
  let F : Finset (Fin 3) := {0}; let f₀ : F := ⟨0, Finset.mem_singleton_self 0⟩
  have hf₀ (p : F) : p = f₀ := Subtype.ext (Finset.mem_singleton.mp p.2)
  let s₁ : Fin 1 → Fin 3 := fun _ ↦ 0; let s₂ : Fin 1 → Fin 3 := fun _ ↦ 1
  let D₁ := samplingMatrix s₁; let D₂ := samplingMatrix s₂
  have hO : (O : Matrix (Fin 3) (Fin 3) ℂ) = (pythRotFin3_01 : Matrix (Fin 3) (Fin 3) ℂ) := by
    simp [O, glctMatrix_def, Matrix.diagonal_one]
  have hS₁ : Finset.univ.image s₁ = ({0} : Finset (Fin 3)) := by ext i; simp [s₁]
  have hS₂ : Finset.univ.image s₂ = ({1} : Finset (Fin 3)) := by ext i; simp [s₂]
  have hC₁ (k : Fin 1) (p : F) : (D₁ * iglctSubmatrix O F) k p = (4 / 5 : ℂ) := by
    rw [Fin.eq_zero k, hf₀ p, Matrix.mul_apply, Fin.sum_univ_three]
    simp [D₁, s₁, f₀, hO, pythRotFin3_01]
  have hC₂ (k : Fin 1) (p : F) : (D₂ * iglctSubmatrix O F) k p = (3 / 5 : ℂ) := by
    rw [Fin.eq_zero k, hf₀ p, Matrix.mul_apply, Fin.sum_univ_three]
    simp [D₂, s₂, f₀, hO, pythRotFin3_01]
  obtain ⟨hrank₁, hpinv₁⟩ := rank_and_pinv_of_const_one_by_singleton rfl
    (D₁ * iglctSubmatrix O F) (by norm_num : (4 / 5 : ℂ) ≠ 0) hC₁
  obtain ⟨hrank₂, hpinv₂⟩ := rank_and_pinv_of_const_one_by_singleton rfl
    (D₂ * iglctSubmatrix O F) (by norm_num : (3 / 5 : ℂ) ≠ 0) hC₂
  have hP₁ (p : F) (k : Fin 1) : recoveryPinv D₁ O F p k = (5 / 4 : ℂ) := by
    rw [recoveryPinv_def, hpinv₁, Matrix.of_apply]; norm_num
  have hP₂ (p : F) (k : Fin 1) : recoveryPinv D₂ O F p k = (5 / 3 : ℂ) := by
    rw [recoveryPinv_def, hpinv₂, Matrix.of_apply]; norm_num
  have hP₁_norm : ‖recoveryPinv D₁ O F‖ = 5 / 4 := by
    rw [l2_opNorm_of_single_entry _ f₀ 0 (5 / 4 : ℂ) fun p k ↦ by
      rw [hf₀ p, Fin.eq_zero k]; simp [hP₁]]; norm_num
  have hP₂_norm : ‖recoveryPinv D₂ O F‖ = 5 / 3 := by
    rw [l2_opNorm_of_single_entry _ f₀ 0 (5 / 3 : ℂ) fun p k ↦ by
      rw [hf₀ p, Fin.eq_zero k]; simp [hP₂]]; norm_num
  let M : Fin 3 → Matrix (Fin 3) (Fin 3) ℂ := fun r ↦
    spectralDiag F * (O : Matrix (Fin 3) (Fin 3) ℂ) * vertexProj ({r} : Finset (Fin 3))
  have hM_entry (r i j : Fin 3) :
      M r i j = if i = 0 ∧ j = r then (O : Matrix (Fin 3) (Fin 3) ℂ) 0 r else 0 := by
    dsimp [M]; rw [spectralDiag_def, vertexProj_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hi : i = 0 <;> by_cases hj : j = r <;> simp [F, hi, hj]
  have hM_sv (r : Fin 3) : ((M r).toEuclideanLin.singularValues 0) ^ 2 =
      ‖(O : Matrix (Fin 3) (Fin 3) ℂ) 0 r‖ ^ 2 := by
    rw [← rect_l2_opNorm_eq_singularValues_zero, l2_opNorm_of_single_entry _ 0 r _ (hM_entry r)]
  refine ⟨1, pythRotFin3_01, fun _ ↦ 1, fun _ ↦ 1, h1, h1, F, s₁, s₂, ?_⟩; dsimp only
  refine ⟨by simp [F], by simp [F],
    Function.injective_of_subsingleton s₁, Function.injective_of_subsingleton s₂,
    isQualifiedSampling_iff.mpr hrank₁, isQualifiedSampling_iff.mpr hrank₂,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.univ_unique, Finset.sum_singleton, Finset.sum_singleton,
      Fin.sum_univ_one, Fin.sum_univ_one, hP₁, hP₂]; norm_num
  · rw [hS₁, hS₂]
    have hG₁ (p q : F) : (glctSubmatrix O F * vertexProj ({0} : Finset (Fin 3)) *
        iglctSubmatrix O F) p q = (16 / 25 : ℂ) := by
      rw [hf₀ p, hf₀ q, Matrix.mul_apply, Fin.sum_univ_three]
      simp [f₀, hO, pythRotFin3_01, Matrix.mul_apply]; norm_num
    have hG₂ (p q : F) : (glctSubmatrix O F * vertexProj ({1} : Finset (Fin 3)) *
        iglctSubmatrix O F) p q = (9 / 25 : ℂ) := by
      rw [hf₀ p, hf₀ q, Matrix.mul_apply, Fin.sum_univ_three]
      simp [f₀, hO, pythRotFin3_01, Matrix.mul_apply]; norm_num
    rw [singleton_inv_trace rfl _ (by norm_num) hG₁,
      singleton_inv_trace rfl _ (by norm_num) hG₂]; norm_num
  · rw [l2_opNorm_pinv_mul_spectralProj, l2_opNorm_pinv_mul_spectralProj, hP₁_norm, hP₂_norm]
    norm_num
  · rw [hS₁, hS₂]
    change (∑ i : Fin 3, ∑ j : Fin 3, ‖M 1 i j‖ ^ 2) < (∑ i : Fin 3, ∑ j : Fin 3, ‖M 0 i j‖ ^ 2)
    simp only [hM_entry, hO, pythRotFin3_01, Fin.sum_univ_three]; norm_num
  · rw [hS₁, hS₂]
    change ((M 1).toEuclideanLin.singularValues 0) ^ 2 <
      ((M 0).toEuclideanLin.singularValues 0) ^ 2
    rw [hM_sv 1, hM_sv 0, hO]; simp [pythRotFin3_01]; norm_num
  · rw [hS₁]
    change ((M 0).toEuclideanLin.singularValues 0) ^ 2 ≠
      ((recoveryPinv D₁ O F).toEuclideanLin.singularValues 0) ^ 2
    rw [hM_sv 0, ← rect_l2_opNorm_eq_singularValues_zero, hP₁_norm, hO]
    simp [pythRotFin3_01]; norm_num

/-- Direct optimal-design functional form of the three-vertex sampling discrepancy: for qualified
injective sampling maps `s₁, s₂ : Fin 1 → Fin 3`, `minFroPinvSq`, `aOptimalTraceInv`, and
`eOptimalOpNorm` strictly prefer `s₁` over `s₂`, whereas `tOptimalTrace` and `maxSigSumSq`
(equal to `∑ ‖(spectralDiag F * O * vertexProj S) i j‖²`) strictly prefer `s₂` for minimization. -/
theorem exists_optimalSampling_objective_reversal :
    ∃ (Q Q_β : unitaryGroup (Fin 3) ℂ) (Λ_α Λ_ξ : Fin 3 → ℂ)
      (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1)
      (F : Finset (Fin 3)) (s₁ s₂ : Fin 1 → Fin 3),
      let O := glctUnitary Q Q_β Λ_α Λ_ξ hα hξ
      let D₁ := samplingMatrix s₁; let D₂ := samplingMatrix s₂
      let S₁ := Finset.univ.image s₁; let S₂ := Finset.univ.image s₂
      0 < F.card ∧ F.card < 3 ∧ Function.Injective s₁ ∧ Function.Injective s₂ ∧
      IsQualifiedSampling D₁ O F ∧ IsQualifiedSampling D₂ O F ∧
      minFroPinvSq D₁ O F < minFroPinvSq D₂ O F ∧
      aOptimalTraceInv D₁ O F < aOptimalTraceInv D₂ O F ∧
      eOptimalOpNorm D₁ O F < eOptimalOpNorm D₂ O F ∧
      tOptimalTrace O S₂ F < tOptimalTrace O S₁ F ∧
      maxSigSumSq D₂ O F < maxSigSumSq D₁ O F := by
  obtain ⟨Q, Q_β, Λ_α, Λ_ξ, hα, hξ, F, s₁, s₂, hFpos, hFlt, hs₁, hs₂, hq₁, hq₂,
    hFro, _, hE, hT, _, _⟩ := exists_glct_sampling_objective_discrepancy
  let O := glctUnitary Q Q_β Λ_α Λ_ξ hα hξ
  let D₁ := samplingMatrix s₁; let D₂ := samplingMatrix s₂
  have hMinFro : minFroPinvSq D₁ O F < minFroPinvSq D₂ O F := by
    simpa only [minFroPinvSq_def] using hFro
  have hA : aOptimalTraceInv D₁ O F < aOptimalTraceInv D₂ O F := by
    rwa [aOptimalTraceInv_eq_minFroPinvSq hq₁, aOptimalTraceInv_eq_minFroPinvSq hq₂]
  have hE' : eOptimalOpNorm D₁ O F < eOptimalOpNorm D₂ O F := by
    simpa only [eOptimalOpNorm_def] using hE
  have hT' : tOptimalTrace O (Finset.univ.image s₂) F <
      tOptimalTrace O (Finset.univ.image s₁) F := by
    rwa [tOptimalTrace_eq_sum_norm_sq_spectralDiag_mul,
      tOptimalTrace_eq_sum_norm_sq_spectralDiag_mul]
  have hMaxSig : maxSigSumSq D₂ O F < maxSigSumSq D₁ O F := by
    rwa [← tOptimalTrace_eq_maxSigSumSq hs₂, ← tOptimalTrace_eq_maxSigSumSq hs₁]
  exact ⟨Q, Q_β, Λ_α, Λ_ξ, hα, hξ, F, s₁, s₂, hFpos, hFlt, hs₁, hs₂, hq₁, hq₂,
    hMinFro, hA, hE', hT', hMaxSig⟩

/-- On a two-vertex graph with a unitary GLCT operator constructed via `glctUnitary`, equal-size
subsets `F₀, S ⊂ Fin 2` (`F₀.card = S.card = 1`), and a unit bandlimited signal `x`, the spectral
prefix energy `maxSpecPrefixEnergy O F₀ x` (`∑_{i ∈ F₀} |(O^M x)_i|^2`) differs strictly from
`maxSpecEnergy O (vertexProj S) x` (`‖O^M D_S x‖^2`), while `maxSpecEnergy O (vertexProj S) x`
agrees identically with `maxVertexEnergy (vertexProj S) x`. -/
theorem exists_maxSpec_prefix_ne_maxSpecEnergy :
    ∃ (Q Q_β : unitaryGroup (Fin 2) ℂ) (Λ_α Λ_ξ : Fin 2 → ℂ)
      (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1)
      (F₀ S : Finset (Fin 2)) (x : EuclideanSpace ℂ (Fin 2)),
      let O := glctUnitary Q Q_β Λ_α Λ_ξ hα hξ
      F₀.card = 1 ∧ S.card = 1 ∧ ‖x‖ = 1 ∧
      maxSpecPrefixEnergy O F₀ x = 1 ∧
      maxSpecEnergy O (vertexProj S) x = 9 / 25 ∧
      maxSpecEnergy O (vertexProj S) x = maxVertexEnergy (vertexProj S) x ∧
      maxSpecPrefixEnergy O F₀ x ≠ maxSpecEnergy O (vertexProj S) x := by
  have h1 : ∀ _ : Fin 2, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
  let O := glctUnitary 1 pythRotFin2 (fun _ ↦ 1) (fun _ ↦ 1) h1 h1
  let F₀ : Finset (Fin 2) := {0}
  let S : Finset (Fin 2) := {1}
  let f₀ : F₀ := ⟨0, Finset.mem_singleton_self 0⟩
  let x : EuclideanSpace ℂ (Fin 2) :=
    (iglctSubmatrix O F₀).toEuclideanLin (EuclideanSpace.single f₀ 1)
  have hO : (O : Matrix (Fin 2) (Fin 2) ℂ) = (pythRotFin2 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp [O, glctMatrix_def, Matrix.diagonal_one]
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hx_coord : x.ofLp 0 = (4 / 5 : ℂ) ∧ x.ofLp 1 = (3 / 5 : ℂ) := by
    have hdef : (default : F₀) = f₀ := Subsingleton.elim _ _
    constructor <;>
    · change (iglctSubmatrix O F₀ *ᵥ (EuclideanSpace.single f₀ 1).ofLp) _ = _
      simp [Matrix.mulVec, dotProduct, F₀, f₀, hO, pythRotFin2, hdef, map_ofNat]
  have hOx0 : glctTransform O x 0 = 1 := by
    rw [glctTransform_def]
    change ((O : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ x.ofLp) 0 = 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx_coord.1, hx_coord.2, hO]
    simp [pythRotFin2]; norm_num
  have hpref : maxSpecPrefixEnergy O F₀ x = 1 := by
    rw [maxSpecPrefixEnergy_def, Finset.sum_singleton, hOx0, norm_one, one_pow]
  have hspec : maxSpecEnergy O (vertexProj S) x = 9 / 25 := by
    rw [maxSpecEnergy_eq_maxVertexEnergy, maxVertexEnergy_vertexProj_eq_sum,
      Finset.sum_singleton, hx_coord.2]
    norm_num
  refine ⟨1, pythRotFin2, fun _ ↦ 1, fun _ ↦ 1, h1, h1, F₀, S, x,
    by decide, by decide, hx_norm, hpref, hspec,
    maxSpecEnergy_eq_maxVertexEnergy O (vertexProj S) x, ?_⟩
  rw [hpref, hspec]; norm_num

private def blockRotFin5 : unitaryGroup (Fin 5) ℂ :=
  ⟨Matrix.of ![
    ![(2 / 3 : ℂ), 2 / 3, 1 / 3, 0, 0],
    ![0, 0, 0, 8 / 17, 15 / 17],
    ![(2 / 3 : ℂ), -1 / 3, -2 / 3, 0, 0],
    ![(1 / 3 : ℂ), -2 / 3, 2 / 3, 0, 0],
    ![0, 0, 0, -15 / 17, 8 / 17]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_five, map_ofNat] <;> norm_num⟩

private lemma diag_inv_eq {α : Type*} [Fintype α] [DecidableEq α] (g : α → ℂ)
    (hg : ∀ p, g p ≠ 0) :
    (Matrix.diagonal g)⁻¹ = Matrix.diagonal (fun p ↦ (g p)⁻¹) := by
  let G := Matrix.diagonal g
  let H := Matrix.diagonal (fun p ↦ (g p)⁻¹)
  have hGH : G * H = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext p; exact mul_inv_cancel₀ (hg p)
  have hHG : H * G = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext p; exact inv_mul_cancel₀ (hg p)
  have hunit : IsUnit G := ⟨⟨G, H, hGH, hHG⟩, rfl⟩
  exact ((Matrix.isInnerInverse_iff_eq_inv hunit).mp
    (Matrix.isInnerInverse_iff.mpr (by rw [hGH, Matrix.one_mul]))).symm

/-- On a five-vertex graph with a unitary GLCT operator constructed via `glctUnitary`, two-mode
spectral bandwidth `F = {0, 1}`, two qualified two-vertex sampling maps `s₁, s₂ : F → Fin 5`,
and a unit bandlimited signal `x = B^M y`, A-optimal (`aOptimalTraceInv`), D-optimal
(`dOptimalDetInv`), and E-optimal (`eOptimalOpNorm`) designs strictly prefer `s₁`, whereas
T-optimal (`tOptimalTrace`), MaxSig (`maxSigSumSq`), MaxVertex (`maxVertexEnergy`), and MaxSpec
(`maxSpecEnergy`) strictly prefer `s₂`. -/
theorem exists_maxVertex_maxSpec_vs_a_d_optimal_reversal :
    ∃ (Q Q_β : unitaryGroup (Fin 5) ℂ) (Λ_α Λ_ξ : Fin 5 → ℂ)
      (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1)
      (F : Finset (Fin 5)) (s₁ s₂ : F → Fin 5) (y : EuclideanSpace ℂ (Fin 5)),
      let O := glctUnitary Q Q_β Λ_α Λ_ξ hα hξ
      let D₁ := samplingMatrix s₁; let D₂ := samplingMatrix s₂
      let S₁ := Finset.univ.image s₁; let S₂ := Finset.univ.image s₂
      let x := (spectralProj O F).toEuclideanLin y
      0 < F.card ∧ F.card < 5 ∧ Function.Injective s₁ ∧ Function.Injective s₂ ∧
      IsQualifiedSampling D₁ O F ∧ IsQualifiedSampling D₂ O F ∧
      ‖x‖ = 1 ∧
      aOptimalTraceInv D₁ O F < aOptimalTraceInv D₂ O F ∧
      dOptimalDetInv D₁ O F < dOptimalDetInv D₂ O F ∧
      eOptimalOpNorm D₁ O F < eOptimalOpNorm D₂ O F ∧
      tOptimalTrace O S₁ F < tOptimalTrace O S₂ F ∧
      maxSigSumSq D₁ O F < maxSigSumSq D₂ O F ∧
      maxVertexEnergy D₁ x < maxVertexEnergy D₂ x ∧
      maxVertexEnergy (vertexProj S₁) x < maxVertexEnergy (vertexProj S₂) x ∧
      maxSpecEnergy O (vertexProj S₁) x < maxSpecEnergy O (vertexProj S₂) x := by
  have h1 : ∀ _ : Fin 5, ‖(1 : ℂ)‖ = 1 := fun _ ↦ norm_one
  let O := glctUnitary 1 blockRotFin5 (fun _ ↦ 1) (fun _ ↦ 1) h1 h1
  let F : Finset (Fin 5) := {0, 1}
  let f₀ : F := ⟨0, by simp [F]⟩
  let f₁ : F := ⟨1, by simp [F]⟩
  let s₁ : F → Fin 5 := fun p ↦ if p.1 = 0 then 0 else 3
  let s₂ : F → Fin 5 := fun p ↦ if p.1 = 0 then 2 else 4
  let D₁ := samplingMatrix s₁
  let D₂ := samplingMatrix s₂
  let x : EuclideanSpace ℂ (Fin 5) :=
    (iglctSubmatrix O F).toEuclideanLin (EuclideanSpace.single f₁ 1)
  have hO : (O : Matrix (Fin 5) (Fin 5) ℂ) = (blockRotFin5 : Matrix (Fin 5) (Fin 5) ℂ) := by
    simp [O, glctMatrix_def, Matrix.diagonal_one]
  have hp_cases (p : F) : p.1 = 0 ∨ p.1 = 1 := by
    have hp := p.2; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp; exact hp
  have hunivF : (Finset.univ : Finset F) = {f₀, f₁} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (hp_cases p).imp Subtype.ext Subtype.ext
  have hf₀₁ : f₀ ≠ f₁ := by decide
  have hs₁_inj : Function.Injective s₁ := fun p q hpq ↦ by
    rcases hp_cases p with hp | hp <;> rcases hp_cases q with hq | hq <;>
      first | exact Subtype.ext (hp.trans hq.symm) | simp [s₁, hp, hq] at hpq
  have hs₂_inj : Function.Injective s₂ := fun p q hpq ↦ by
    rcases hp_cases p with hp | hp <;> rcases hp_cases q with hq | hq <;>
      first | exact Subtype.ext (hp.trans hq.symm) | simp [s₂, hp, hq] at hpq
  let d₁ : F → ℂ := fun p ↦ if p.1 = 0 then (2 / 3 : ℂ) else 8 / 17
  let d₂ : F → ℂ := fun p ↦ if p.1 = 0 then (1 / 3 : ℂ) else 15 / 17
  have hd₁_ne (p : F) : d₁ p ≠ 0 := by rcases hp_cases p with hp | hp <;> simp [d₁, hp]
  have hd₂_ne (p : F) : d₂ p ≠ 0 := by rcases hp_cases p with hp | hp <;> simp [d₂, hp]
  have hC₁ : D₁ * iglctSubmatrix O F = Matrix.diagonal d₁ := by
    ext p q
    have hCp : (D₁ * iglctSubmatrix O F) p q = iglctSubmatrix O F (s₁ p) q := by
      simp [D₁, Matrix.mul_apply]
    rw [hCp, iglctSubmatrix_apply, hO, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; rcases hp_cases p with hp | hp <;> simp [d₁, s₁, blockRotFin5, hp]
    · have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      rcases hp_cases p with hp | hp <;> rcases hp_cases q with hq | hq <;>
        simp [hpq, s₁, blockRotFin5, hp, hq] at hne ⊢
  have hC₂ : D₂ * iglctSubmatrix O F = Matrix.diagonal d₂ := by
    ext p q
    have hCp : (D₂ * iglctSubmatrix O F) p q = iglctSubmatrix O F (s₂ p) q := by
      simp [D₂, Matrix.mul_apply]
    rw [hCp, iglctSubmatrix_apply, hO, Matrix.diagonal_apply]
    by_cases hpq : p = q
    · subst hpq; rcases hp_cases p with hp | hp <;> simp [d₂, s₂, blockRotFin5, hp]
    · have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      rcases hp_cases p with hp | hp <;> rcases hp_cases q with hq | hq <;>
        simp [hpq, s₂, blockRotFin5, hp, hq] at hne ⊢
  have hq₁ : IsQualifiedSampling D₁ O F := by
    rw [isQualifiedSampling_iff, hC₁]
    refine rank_eq_card_of_left_inv (G := Matrix.diagonal fun p ↦ (d₁ p)⁻¹) ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext p; exact inv_mul_cancel₀ (hd₁_ne p)
  have hq₂ : IsQualifiedSampling D₂ O F := by
    rw [isQualifiedSampling_iff, hC₂]
    refine rank_eq_card_of_left_inv (G := Matrix.diagonal fun p ↦ (d₂ p)⁻¹) ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext p; exact inv_mul_cancel₀ (hd₂_ne p)
  let g₁ : F → ℂ := fun p ↦ if p.1 = 0 then (4 / 9 : ℂ) else 64 / 289
  let g₂ : F → ℂ := fun p ↦ if p.1 = 0 then (1 / 9 : ℂ) else 225 / 289
  have hg₁_ne (p : F) : g₁ p ≠ 0 := by rcases hp_cases p with hp | hp <;> simp [g₁, hp]
  have hg₂_ne (p : F) : g₂ p ≠ 0 := by rcases hp_cases p with hp | hp <;> simp [g₂, hp]
  have hG₁ : sampledGramMatrix D₁ O F = Matrix.diagonal g₁ := by
    rw [sampledGramMatrix_def, hC₁, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext p; rcases hp_cases p with hp | hp <;> simp [d₁, g₁, hp] <;> norm_num
  have hG₂ : sampledGramMatrix D₂ O F = Matrix.diagonal g₂ := by
    rw [sampledGramMatrix_def, hC₂, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext p; rcases hp_cases p with hp | hp <;> simp [d₂, g₂, hp] <;> norm_num
  have hA : aOptimalTraceInv D₁ O F < aOptimalTraceInv D₂ O F := by
    rw [aOptimalTraceInv_def, aOptimalTraceInv_def, hG₁, hG₂, diag_inv_eq g₁ hg₁_ne,
      diag_inv_eq g₂ hg₂_ne, Matrix.trace_diagonal, Matrix.trace_diagonal, hunivF,
      Finset.sum_pair hf₀₁, Finset.sum_pair hf₀₁]
    simp [g₁, g₂, f₀, f₁]; norm_num
  have hD : dOptimalDetInv D₁ O F < dOptimalDetInv D₂ O F := by
    rw [dOptimalDetInv_def, dOptimalDetInv_def, hG₁, hG₂, diag_inv_eq g₁ hg₁_ne,
      diag_inv_eq g₂ hg₂_ne, Matrix.det_diagonal, Matrix.det_diagonal, hunivF,
      Finset.prod_pair hf₀₁, Finset.prod_pair hf₀₁]
    simp [g₁, g₂, f₀, f₁]; norm_num
  have hE : eOptimalOpNorm D₁ O F < eOptimalOpNorm D₂ O F := by
    rw [eOptimalOpNorm_eq_norm_recoveryPinv, eOptimalOpNorm_eq_norm_recoveryPinv,
      recoveryPinv_eq_inv_of_isQualifiedSampling hq₁,
      recoveryPinv_eq_inv_of_isQualifiedSampling hq₂, hC₁, hC₂, diag_inv_eq d₁ hd₁_ne,
      diag_inv_eq d₂ hd₂_ne, Matrix.l2_opNorm_diagonal, Matrix.l2_opNorm_diagonal]
    have hn₁ : ‖fun p : F ↦ (d₁ p)⁻¹‖ = 17 / 8 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro p; rcases hp_cases p with hp | hp <;> simp [d₁, hp]; norm_num
      · exact le_trans (by simp [d₁, f₁]) (norm_le_pi_norm (fun p : F ↦ (d₁ p)⁻¹) f₁)
    have hn₂ : ‖fun p : F ↦ (d₂ p)⁻¹‖ = 3 := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro p; rcases hp_cases p with hp | hp <;> simp [d₂, hp]; norm_num
      · exact le_trans (by simp [d₂, f₀]) (norm_le_pi_norm (fun p : F ↦ (d₂ p)⁻¹) f₀)
    rw [hn₁, hn₂]; norm_num
  have hMaxSig : maxSigSumSq D₁ O F < maxSigSumSq D₂ O F := by
    rw [maxSigSumSq_eq_re_trace_sampledGramMatrix, maxSigSumSq_eq_re_trace_sampledGramMatrix,
      hG₁, hG₂, Matrix.trace_diagonal, Matrix.trace_diagonal, hunivF,
      Finset.sum_pair hf₀₁, Finset.sum_pair hf₀₁]
    simp [g₁, g₂, f₀, f₁]; norm_num
  have hT : tOptimalTrace O (Finset.univ.image s₁) F <
      tOptimalTrace O (Finset.univ.image s₂) F := by
    rwa [tOptimalTrace_eq_maxSigSumSq hs₁_inj, tOptimalTrace_eq_maxSigSumSq hs₂_inj]
  have hx_mem : x ∈ bandlimitedSubspace O F :=
    bandlimitedSubspace_eq_range_iglctSubmatrix O F ▸ ⟨EuclideanSpace.single f₁ 1, rfl⟩
  have hBx : (spectralProj O F).toEuclideanLin x = x := mem_bandlimitedSubspace_iff.mp hx_mem
  have hx_norm : ‖x‖ = 1 := by simp [x]
  have hx_coord (j : Fin 5) :
      x.ofLp j = if j = 3 then (8 / 17 : ℂ) else if j = 4 then (15 / 17 : ℂ) else 0 := by
    change (iglctSubmatrix O F *ᵥ (EuclideanSpace.single f₁ 1).ofLp) j = _
    rw [Matrix.mulVec, dotProduct, hunivF, Finset.sum_pair hf₀₁]
    fin_cases j <;> simp [f₀, f₁, hO, blockRotFin5]
  have hMV₁ : maxVertexEnergy D₁ x = 64 / 289 := by
    rw [maxVertexEnergy_samplingMatrix_eq_sum, hunivF, Finset.sum_pair hf₀₁]
    have hx0 : x (s₁ f₀) = 0 := by
      rw [show s₁ f₀ = 0 by simp [s₁, f₀], hx_coord 0]; simp
    have hx3 : x (s₁ f₁) = (8 / 17 : ℂ) := by
      rw [show s₁ f₁ = 3 by simp [s₁, f₁], hx_coord 3]; simp
    rw [hx0, hx3]; norm_num
  have hMV₂ : maxVertexEnergy D₂ x = 225 / 289 := by
    rw [maxVertexEnergy_samplingMatrix_eq_sum, hunivF, Finset.sum_pair hf₀₁]
    have hx2 : x (s₂ f₀) = 0 := by
      rw [show s₂ f₀ = 2 by simp [s₂, f₀], hx_coord 2]; simp
    have hx4 : x (s₂ f₁) = (15 / 17 : ℂ) := by
      rw [show s₂ f₁ = 4 by simp [s₂, f₁], hx_coord 4]; simp
    rw [hx2, hx4]; norm_num
  have hMV_lt : maxVertexEnergy D₁ x < maxVertexEnergy D₂ x := by
    rw [hMV₁, hMV₂]; norm_num
  have hMV_proj : maxVertexEnergy (vertexProj (Finset.univ.image s₁)) x <
      maxVertexEnergy (vertexProj (Finset.univ.image s₂)) x := by
    rwa [← maxVertexEnergy_samplingMatrix_eq_vertexProj hs₁_inj,
      ← maxVertexEnergy_samplingMatrix_eq_vertexProj hs₂_inj]
  have hMS_proj : maxSpecEnergy O (vertexProj (Finset.univ.image s₁)) x <
      maxSpecEnergy O (vertexProj (Finset.univ.image s₂)) x := by
    rwa [maxSpecEnergy_eq_maxVertexEnergy, maxSpecEnergy_eq_maxVertexEnergy]
  refine ⟨1, blockRotFin5, fun _ ↦ 1, fun _ ↦ 1, h1, h1, F, s₁, s₂, x, ?_⟩
  dsimp only
  rw [hBx]
  exact ⟨by decide, by decide, hs₁_inj, hs₂_inj, hq₁, hq₂, hx_norm,
    hA, hD, hE, hT, hMaxSig, hMV_lt, hMV_proj, hMS_proj⟩

end OptimalSamplingCounterexample

/-! ### 5. Joint Non-Degenerate Intended-Domain Non-Vacuity Witness -/

section JointNonVacuity

private def sl2FirstQuadrant : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨Matrix.of ![![(2 : ℝ), 1], ![1, 1]], by rw [Matrix.det_fin_two]; norm_num⟩

private lemma sl2FirstQuadrant_props :
    (sl2FirstQuadrant : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 ∧
    0 < sl2FirstQuadrant 0 0 ∧ 0 < sl2FirstQuadrant 0 1 ∧
    glctScale sl2FirstQuadrant = Real.sqrt 5 ∧ glctChirp sl2FirstQuadrant ≠ 0 ∧
    glctAngle sl2FirstQuadrant =
      Real.arccos (sl2FirstQuadrant 0 0 / glctScale sl2FirstQuadrant) ∧
    glctAngle sl2FirstQuadrant =
      Real.arcsin (sl2FirstQuadrant 0 1 / glctScale sl2FirstQuadrant) := by
  have h00 : 0 < sl2FirstQuadrant 0 0 := by change (0 : ℝ) < 2; norm_num
  have h01 : 0 < sl2FirstQuadrant 0 1 := by change (0 : ℝ) < 1; norm_num
  refine ⟨?_, h00, h01, ?_, ?_, glctAngle_eq_arccos_of_nonneg sl2FirstQuadrant h01.le,
    glctAngle_eq_arcsin_of_nonneg sl2FirstQuadrant h00.le⟩
  · intro h1; have h := congrFun (congrFun h1 0) 0; simp [sl2FirstQuadrant] at h
  · rw [glctScale_def]; change Real.sqrt ((2 : ℝ) ^ 2 + (1 : ℝ) ^ 2) = Real.sqrt 5; norm_num
  · rw [glctChirp_def]; change ((2 : ℝ) * 1 + 1 * 1) / (2 ^ 2 + 1 ^ 2) ≠ 0; norm_num

private def pythRotFin3_12 : unitaryGroup (Fin 3) ℂ :=
  ⟨Matrix.of ![![(1 : ℂ), 0, 0], ![0, 4 / 5, 3 / 5], ![0, -3 / 5, 4 / 5]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, map_ofNat] <;> norm_num⟩

private def phaseAlphaFin3 : Fin 3 → ℂ := ![Complex.I, 1, -Complex.I]
private def phaseXiFin3 : Fin 3 → ℂ := ![1, Complex.I, -1]

private lemma norm_phaseAlphaFin3 (i : Fin 3) : ‖phaseAlphaFin3 i‖ = 1 := by
  fin_cases i <;> simp [phaseAlphaFin3]

private lemma norm_phaseXiFin3 (i : Fin 3) : ‖phaseXiFin3 i‖ = 1 := by
  fin_cases i <;> simp [phaseXiFin3]

private lemma coe_jointUnitaryFin3 :
    ((glctUnitary 1 pythRotFin3_12 phaseAlphaFin3 phaseXiFin3
      norm_phaseAlphaFin3 norm_phaseXiFin3 : unitaryGroup (Fin 3) ℂ) :
        Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.of ![![Complex.I, 0, 0], ![0, (4 / 5 : ℂ) * Complex.I, 3 / 5],
        ![0, 3 / 5, (4 / 5 : ℂ) * Complex.I]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [glctMatrix_def, pythRotFin3_12, phaseAlphaFin3, phaseXiFin3,
      Matrix.mul_apply, Fin.sum_univ_three, Complex.ext_iff]; norm_num

/-- Joint non-degenerate witness on a three-vertex system verifying simultaneously:
(1) non-identity first-quadrant `SL(2, ℝ)` GLCT parameter relations (`glctScale M = √5`,
`glctChirp M ≠ 0`, `arccos = arcsin = glctAngle M`),
(2) a complex non-diagonal unitary GLCT operator constructed via `glctUnitary` with distinct
two-element vertex and spectral subsets `S ≠ F` (`S.card = F.card = 2`),
(3) strict interior localization `0 < localizationMaxEig O Sᶜ F < 1` together with a unit signal
satisfying the product spread hypothesis and upper-right curve inequality, plus a nowhere-zero
unit bandlimited signal satisfying the spectral-dissipation positivity condition, and
(4) exact linear recovery, vertex-projector Neumann-inversion recovery, pseudoinverse inversion,
and nontrivial dual-domain shift difference preservation under critical qualified sampling. -/
theorem exists_glct_joint_nonvacuity_fin_three :
    ∃ (M : SpecialLinearGroup (Fin 2) ℝ)
      (Q Q_β : unitaryGroup (Fin 3) ℂ) (Λ_α Λ_ξ : Fin 3 → ℂ)
      (hα : ∀ i, ‖Λ_α i‖ = 1) (hξ : ∀ i, ‖Λ_ξ i‖ = 1)
      (S F : Finset (Fin 3)) (s : F → Fin 3) (lamA : Fin 3 → ℂ)
      (x x₁ : EuclideanSpace ℂ (Fin 3)),
      let O := glctUnitary Q Q_β Λ_α Λ_ξ hα hξ; let D := samplingMatrix s
      (M : Matrix (Fin 2) (Fin 2) ℝ) ≠ 1 ∧ 0 < M 0 0 ∧ 0 < M 0 1 ∧
      glctScale M = Real.sqrt 5 ∧ glctChirp M ≠ 0 ∧
      glctAngle M = Real.arccos (M 0 0 / glctScale M) ∧
      glctAngle M = Real.arcsin (M 0 1 / glctScale M) ∧
      S.card = 2 ∧ F.card = 2 ∧ S ≠ F ∧ Finset.univ.image s = S ∧ Function.Injective s ∧
      localizationMaxEig O S F = 1 ∧
      0 < localizationMaxEig O Sᶜ F ∧ localizationMaxEig O Sᶜ F < 1 ∧
      ‖vertexProj Sᶜ * spectralProj O F‖ < 1 ∧ ‖x₁‖ = 1 ∧
      localizationMaxEig O Sᶜ F ≤ vertexSpread Sᶜ x₁ ^ 2 * spectralSpread O F x₁ ^ 2 ∧
      spectralSpread O F x₁ ≤
        vertexSpread Sᶜ x₁ * Real.sqrt (localizationMaxEig O Sᶜ F) +
          Real.sqrt ((1 - vertexSpread Sᶜ x₁ ^ 2) * (1 - localizationMaxEig O Sᶜ F)) ∧
      ‖x‖ = 1 ∧ (∀ i : Fin 3, x i ≠ 0) ∧ x ∈ bandlimitedSubspace O F ∧
      1 - localizationMaxEig O Sᶜ F > 1 - ‖(spectralProj O F).toEuclideanLin x‖ ^ 2 ∧
      0 < ‖(vertexProj S).toEuclideanLin x‖ ^ 2 ∧ IsQualifiedSampling D O F ∧
      LinearMap.range (recoveryMatrix D O F).toEuclideanLin = bandlimitedSubspace O F ∧
      interpRecovery (recoveryMatrix D O F) D x = x ∧
      ((1 - vertexProj Sᶜ * spectralProj O F)⁻¹).toEuclideanLin
        ((vertexProj S).toEuclideanLin x) = x ∧
      sampledSignal D x - (sampledShiftMatrix D O lamA).toEuclideanLin (sampledSignal D x) =
        sampledSignal D (x - (glctShiftMatrix O lamA).toEuclideanLin x) ∧
      sampledSignal D x -
        (sampledShiftMatrix D O lamA).toEuclideanLin (sampledSignal D x) ≠ 0 := by
  let O := glctUnitary 1 pythRotFin3_12 phaseAlphaFin3 phaseXiFin3
    norm_phaseAlphaFin3 norm_phaseXiFin3
  let S : Finset (Fin 3) := {0, 2}; let F : Finset (Fin 3) := {0, 1}
  let f₀ : F := ⟨0, by simp [F]⟩; let f₁ : F := ⟨1, by simp [F]⟩
  let s : F → Fin 3 := fun p ↦ if p.1 = 0 then 0 else 2
  let D : Matrix F (Fin 3) ℂ := samplingMatrix s; let lamA : Fin 3 → ℂ := ![2, -1, 3]
  let c : EuclideanSpace ℂ F := WithLp.toLp 2 fun p : F ↦ if p.1 = 0 then (3 / 5 : ℂ) else 4 / 5
  let c₁ : EuclideanSpace ℂ F := EuclideanSpace.single f₁ 1
  let x : EuclideanSpace ℂ (Fin 3) := (iglctSubmatrix O F).toEuclideanLin c
  let x₁ : EuclideanSpace ℂ (Fin 3) := (iglctSubmatrix O F).toEuclideanLin c₁
  have hO_mat : (O : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.of ![![Complex.I, 0, 0], ![0, (4 / 5 : ℂ) * Complex.I, 3 / 5],
        ![0, 3 / 5, (4 / 5 : ℂ) * Complex.I]] := coe_jointUnitaryFin3
  have hp_cases (p : F) : p.1 = 0 ∨ p.1 = 1 := by
    have hp := p.2; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hp; exact hp
  have hunivF : (Finset.univ : Finset F) = {f₀, f₁} := by
    ext p; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (hp_cases p).imp Subtype.ext Subtype.ext
  have hf₀₁ : f₀ ≠ f₁ := by decide
  have hmulF (w : F → ℂ) (j : Fin 3) : (iglctSubmatrix O F *ᵥ w) j =
      iglctSubmatrix O F j f₀ * w f₀ + iglctSubmatrix O F j f₁ * w f₁ := by
    rw [Matrix.mulVec, dotProduct, hunivF, Finset.sum_pair hf₀₁]
  have hs_inj : Function.Injective s := fun p q hpq ↦ by
    rcases hp_cases p with hp | hp <;> rcases hp_cases q with hq | hq <;>
      first | exact Subtype.ext (hp.trans hq.symm) | simp [s, hp, hq] at hpq
  have hs_img : Finset.univ.image s = S := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, S]
    refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hi ↦ ?_⟩
    · subst hp; rcases hp_cases p with hp | hp <;> simp [s, hp]
    · fin_cases hi
      · exact ⟨f₀, by simp [s, f₀]⟩
      · exact ⟨f₁, by simp [s, f₁]⟩
  have hSc : Sᶜ = ({1} : Finset (Fin 3)) := by ext i; fin_cases i <;> simp [S]
  have hlamSc : localizationMaxEig O Sᶜ F = 16 / 25 := by
    rw [hSc, localizationMaxEig_singleton O 1 F, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1),
      hO_mat]; simp; norm_num
  have hopSc : ‖vertexProj Sᶜ * spectralProj O F‖ < 1 := by
    have hsq := (localizationMaxEig_eq_sq_opNorm_mul O Sᶜ F).1
    rw [hlamSc] at hsq; nlinarith [norm_nonneg (vertexProj Sᶜ * spectralProj O F)]
  have hlamSF : localizationMaxEig O S F = 1 := by
    refine (exists_nonzero_isPerfectlyLocalized_iff_localizationMaxEig_eq_one O S F).mp ?_
    let v₀ : EuclideanSpace ℂ (Fin 3) :=
      (iglctSubmatrix O F).toEuclideanLin (EuclideanSpace.single f₀ 1)
    have hv₀_norm : ‖v₀‖ = 1 := by simp [v₀]
    have hv₀_mem : v₀ ∈ bandlimitedSubspace O F :=
      bandlimitedSubspace_eq_range_iglctSubmatrix O F ▸ ⟨EuclideanSpace.single f₀ 1, rfl⟩
    have hv₀_S : IsVertexLocalized S v₀ := by
      rw [isVertexLocalized_iff]; ext i; change (vertexProj S *ᵥ v₀.ofLp) i = v₀ i
      rw [vertexProj_def, Matrix.mulVec_diagonal]
      have hv₀_coord (j : Fin 3) : v₀.ofLp j = if j = 0 then -Complex.I else 0 := by
        change (iglctSubmatrix O F *ᵥ (EuclideanSpace.single f₀ 1).ofLp) j = _
        rw [hmulF]; fin_cases j <;> simp [f₀, f₁, hO_mat]
      fin_cases i <;> simp [S, hv₀_coord]
    exact ⟨v₀, fun h0 ↦ by simp [h0] at hv₀_norm, (isPerfectlyLocalized_iff O S F v₀).mpr
      ⟨hv₀_S, (isSpectrallyLocalized_iff O F v₀).mpr (mem_bandlimitedSubspace_iff.mp hv₀_mem)⟩⟩
  have hD_qual : IsQualifiedSampling D O F := by
    rw [isQualifiedSampling_iff]
    let C : Matrix F F ℂ := D * iglctSubmatrix O F
    let G : Matrix F F ℂ :=
      Matrix.diagonal fun p : F ↦ if p.1 = 0 then Complex.I else (5 / 3 : ℂ)
    have hC_diag : C = Matrix.diagonal fun p : F ↦
        if p.1 = 0 then -Complex.I else (3 / 5 : ℂ) := by
      ext p q; have hCp : C p q = iglctSubmatrix O F (s p) q := by simp [C, D, Matrix.mul_apply]
      rw [hCp, iglctSubmatrix_apply, hO_mat, Matrix.diagonal_apply]
      by_cases hpq : p = q
      · subst hpq; rcases hp_cases p with hp | hp <;> simp [s, hp]
      · have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
        rcases hp_cases p with hp | hp <;> rcases hp_cases q with hq | hq <;>
          simp [hpq, s, hp, hq] at hne ⊢
    have hGC : G * C = 1 := by
      rw [hC_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext p; rcases hp_cases p with hp | hp <;> simp [hp]
    exact rank_eq_card_of_left_inv hGC
  have hx_mem : x ∈ bandlimitedSubspace O F :=
    bandlimitedSubspace_eq_range_iglctSubmatrix O F ▸ ⟨c, rfl⟩
  have hx₁_mem : x₁ ∈ bandlimitedSubspace O F :=
    bandlimitedSubspace_eq_range_iglctSubmatrix O F ▸ ⟨c₁, rfl⟩
  have hx_norm : ‖x‖ = 1 := by
    rw [norm_iglctSubmatrix_toEuclideanLin]; refine (sq_eq_sq₀ (norm_nonneg c) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq, one_pow, hunivF, Finset.sum_pair hf₀₁]
    change ‖(3 / 5 : ℂ)‖ ^ 2 + ‖(4 / 5 : ℂ)‖ ^ 2 = 1; norm_num
  have hx₁_norm : ‖x₁‖ = 1 := by simp [x₁, c₁]
  have hx_coord : x.ofLp 0 = -(3 / 5 : ℂ) * Complex.I ∧
      x.ofLp 1 = -(16 / 25 : ℂ) * Complex.I ∧ x.ofLp 2 = (12 / 25 : ℂ) := by
    have hsumF (j : Fin 3) := hmulF c.ofLp j
    change ∀ j : Fin 3, x.ofLp j = _ at hsumF
    rw [hsumF 0, hsumF 1, hsumF 2]; simp only [iglctSubmatrix_apply, hO_mat, f₀, f₁, c]
    refine ⟨?_, ?_, ?_⟩ <;> simp [Complex.ext_iff] <;> norm_num
  have hx_ne_zero (i : Fin 3) : x i ≠ 0 := by
    fin_cases i
    · dsimp; rw [hx_coord.1]; simp
    · dsimp; rw [hx_coord.2.1]; simp
    · dsimp; rw [hx_coord.2.2]; norm_num
  have hx₁_spread_Sc : vertexSpread Sᶜ x₁ = 4 / 5 := by
    rw [vertexSpread_def, hSc]
    have hDx₁ : (vertexProj ({1} : Finset (Fin 3))).toEuclideanLin x₁ =
        EuclideanSpace.single 1 (-(4 / 5 : ℂ) * Complex.I) := by
      ext i; change (vertexProj {1} *ᵥ x₁.ofLp) i =
        (EuclideanSpace.single (1 : Fin 3) (-(4 / 5 : ℂ) * Complex.I)).ofLp i
      rw [vertexProj_def, Matrix.mulVec_diagonal, EuclideanSpace.single, PiLp.ofLp_single,
        Pi.single_apply]
      have hx₁_1 : x₁.ofLp 1 = -(4 / 5 : ℂ) * Complex.I := by
        change (iglctSubmatrix O F *ᵥ c₁.ofLp) 1 = _; rw [hmulF]; simp [c₁, f₀, f₁, hO_mat]
      fin_cases i <;> simp [hx₁_1]
    rw [hDx₁, EuclideanSpace.single, PiLp.norm_single, norm_mul]; norm_num
  have hx₁_prod : localizationMaxEig O Sᶜ F ≤
      vertexSpread Sᶜ x₁ ^ 2 * spectralSpread O F x₁ ^ 2 := by
    rw [hlamSc, hx₁_spread_Sc, spectralSpread_def,
      mem_bandlimitedSubspace_iff.mp hx₁_mem, hx₁_norm]; norm_num
  have hdiss : 1 - localizationMaxEig O Sᶜ F >
      1 - ‖(spectralProj O F).toEuclideanLin x‖ ^ 2 := by
    rw [hlamSc, mem_bandlimitedSubspace_iff.mp hx_mem, hx_norm]; norm_num
  have hshift_ne : sampledSignal D x -
      (sampledShiftMatrix D O lamA).toEuclideanLin (sampledSignal D x) ≠ 0 := by
    rw [sampledSignal_sub_sampledShiftMatrix_eq lamA hD_qual hx_mem, sampledSignal_def]
    intro hzero; have hf₀_zero := congrArg (fun v : EuclideanSpace ℂ F ↦ v.ofLp f₀) hzero
    change (D *ᵥ (x - (glctShiftMatrix O lamA).toEuclideanLin x).ofLp) f₀ = 0 at hf₀_zero
    have hs0 : s f₀ = 0 := by simp [s, f₀]
    rw [samplingMatrix_mulVec, hs0] at hf₀_zero
    have hAx0 : ((glctShiftMatrix O lamA).toEuclideanLin x).ofLp 0 = 2 * x.ofLp 0 := by
      have hinter : (glctShiftMatrix O lamA).toEuclideanLin x =
          (iglctSubmatrix O F * Matrix.diagonal (fun i : F ↦ lamA i.1)).toEuclideanLin c := by
        change (glctShiftMatrix O lamA).toEuclideanLin
          ((iglctSubmatrix O F).toEuclideanLin c) = _
        rw [← glctShiftMatrix_mul_iglctSubmatrix, Matrix.toEuclideanLin,
          Matrix.toLpLin_mul 2 2 2]; rfl
      rw [hinter]
      change ((iglctSubmatrix O F * Matrix.diagonal (fun i : F ↦ lamA i.1)) *ᵥ c.ofLp) 0 =
        2 * x.ofLp 0
      rw [Matrix.mulVec, dotProduct, hunivF, Finset.sum_pair hf₀₁, hx_coord.1]
      simp [Matrix.mul_diagonal, iglctSubmatrix_apply, hO_mat, lamA, c, f₀, f₁, Complex.ext_iff]
    change x.ofLp 0 - ((glctShiftMatrix O lamA).toEuclideanLin x).ofLp 0 = 0 at hf₀_zero
    rw [hAx0, hx_coord.1] at hf₀_zero
    exact (by simp [Complex.ext_iff]; norm_num :
      (-(3 / 5 : ℂ) * Complex.I) - 2 * (-(3 / 5 : ℂ) * Complex.I) ≠ 0) hf₀_zero
  obtain ⟨hM_ne, hM_00, hM_01, hM_scale, hM_chirp, hM_acos, hM_asin⟩ := sl2FirstQuadrant_props
  refine ⟨sl2FirstQuadrant, 1, pythRotFin3_12, phaseAlphaFin3, phaseXiFin3,
    norm_phaseAlphaFin3, norm_phaseXiFin3, S, F, s, lamA, x, x₁, ?_⟩; dsimp only
  refine ⟨hM_ne, hM_00, hM_01, hM_scale, hM_chirp, hM_acos, hM_asin,
    by decide, by decide, ?_, hs_img, hs_inj, hlamSF,
    by linarith [hlamSc], by linarith [hlamSc], hopSc,
    hx₁_norm, hx₁_prod, spectralSpread_le_upperRightCurve O Sᶜ F hx₁_norm hx₁_prod,
    hx_norm, hx_ne_zero, hx_mem, hdiss,
    vertexSpread_sq_pos_of_one_sub_localizationMaxEig_gt O S F hx_norm hdiss,
    hD_qual, range_recoveryMatrix_eq_bandlimitedSubspace hD_qual,
    interpRecovery_recoveryMatrix_eq_self hD_qual hx_mem,
    inv_one_sub_compl_mul_spectralProj_vertexProj_eq_self hopSc hx_mem,
    sampledSignal_sub_sampledShiftMatrix_eq lamA hD_qual hx_mem, hshift_ne⟩
  intro hSF; have h2mem : (2 : Fin 3) ∈ F := hSF ▸ (by simp [S]); simp [F] at h2mem

end JointNonVacuity

end Papers.arxiv_2403_19660
