module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut Munteanu, "A simple pole-shifting
   gain matrix $K$ which avoids solving Lyapunov equations", arXiv:2402.10489,
   https://arxiv.org/abs/2402.10489. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10489.ElementaryRankChain
public import Papers.arxiv_2402_10489.GramianStabilization
public import Papers.arxiv_2402_10489.PoleShiftingStabilization

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Statement Discrepancies and Compiling Counterexamples

This module provides compiling counterexamples on genuine carriers for the three mathematical
statement discrepancies found in `main.tex`:

1. **Gramian feedback sign (`main.tex`, line 177)**: the printed positive feedback gain
   $+\frac{1}{2} \overline{B}^\top W^{-1}$ fails to stabilize the controllable `1 × 1` system
   $(A = 0, B = 1, \rho = 1)$, producing an exponentially growing trajectory $x(t) = e^t$.
2. **Strict versus non-strict spectral bound (`main.tex`, abstract, line 147)**: the closed-loop
   matrix $A + B K$ need not have all eigenvalues with real part strictly less than $-\gamma_1$; for
   every single-input controllable `2 × 2` pair (and any dimension $N \ge 1$ with $M = 1$),
   $-\gamma_1$ is an exact eigenvalue of $A + B K$.
3. **Dimension-three elementary rank chain factor (`main.tex`, lines 243–249)**: on a concrete
   controllable `3 × 3` nilpotent-shift pair with $\gamma = (1, 2, 3)$, $M_2 E_3$ has middle block
   $A B$ rather than $(\gamma_1 - \gamma_2) A B$, and multiplying the true $M_2 E_3$ by the
   printed fourth matrix $E_4$ does not equal $[A^2 B \mid A B \mid B]$.

## Main declarations

- `Papers.arxiv_2402_10489.erratum_line177_positive_gramian_gain_unstable`.
- `Papers.arxiv_2402_10489.exists_charpoly_root_eq_neg_first_shift_of_fin_two_single_input`,
  `Papers.arxiv_2402_10489.erratum_abstract_strict_eigenvalue_bound_false`.
- `Papers.arxiv_2402_10489.erratum_lines243_249_f3_and_E4_printed`.

## Source correspondence

Corresponds to `main.tex`, line 177 (Gramian feedback sign), line
147 (abstract eigenvalue bound), and lines 243–249 (`\eqref{f3}` and `\eqref{f4}`). See
`README.md#formalization-notes`.

## Formalization Notes

All three items in this file witness discrepancies in `main.tex`
whose repaired forms are formalized in `GramianStabilization.lean`,
`PoleShiftingStabilization.lean`, and `ElementaryRankChain.lean`.
-/

public section

open Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2402_10489

/-! ### 1. Line 177: Sign of the Classical Gramian Feedback Gain -/

section GramianSignErratum

/-- Printed positive-sign Gramian feedback candidate `+(1 / 2) • (Bᴴ * W⁻¹)`. -/
noncomputable def printedPositiveGramianGain {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (ρ : ℝ) : Matrix m n ℂ :=
  (1 / 2 : ℂ) • (Bᴴ * (infiniteGramianC (-(ρ : ℂ) • 1 - A) B)⁻¹)

/-- Definitional expansion of `printedPositiveGramianGain`. -/
theorem printedPositiveGramianGain_def {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (A : Matrix n n ℂ) (B : Matrix n m ℂ) (ρ : ℝ) :
    printedPositiveGramianGain A B ρ =
      (1 / 2 : ℂ) • (Bᴴ * (infiniteGramianC (-(ρ : ℂ) • 1 - A) B)⁻¹) := by rfl

private lemma infiniteGramianC_neg_one_one :
    infiniteGramianC (-((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 0)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) = (1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  have h1x1 : ∀ s : ℝ,
      NormedSpace.exp ((s : ℂ) • (-((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 0)) *
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) *
        NormedSpace.exp ((s : ℂ) • (-((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 0)ᴴ) =
        ((Real.exp (-2 * s) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    intro s
    have hM : (-((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 0) =
        ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by simp
    have hexpL : NormedSpace.exp ((s : ℂ) • ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
        Complex.exp (-s : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      let φ : ℂ →ₐ[ℂ] Matrix (Fin 1) (Fin 1) ℂ := Algebra.ofId ℂ _
      let _ : NormedAlgebra ℚ (Matrix (Fin 1) (Fin 1) ℂ) := .restrictScalars ℚ ℂ _
      have hcont : Continuous φ.toRingHom := φ.toLinearMap.continuous_of_finiteDimensional
      have hm := NormedSpace.map_exp φ.toRingHom hcont (-s : ℂ)
      rw [← Complex.exp_eq_exp_ℂ] at hm
      simpa [φ, Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg_one] using hm.symm
    have hMH : ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ =
        ((-1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    rw [hM, hMH, hexpL, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.exp_add]
    congr 1
    rw [← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.ofReal_exp]
    congr 1
    exact congrArg Complex.ofReal (by ring)
  rw [infiniteGramianC_def]
  have hfun : (fun s : ℝ ↦
      NormedSpace.exp ((s : ℂ) • (-((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 0)) *
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) * (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ) *
        NormedSpace.exp ((s : ℂ) • (-((1 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) - 0)ᴴ)) =
      fun s : ℝ ↦ Real.exp (-2 * s) • ((1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    funext s
    rw [h1x1 s]
    rfl
  rw [hfun, integral_smul_const, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  have hint : ∫ s in Set.Ioi (0 : ℝ), Real.exp (-2 * s) = 1 / 2 := by
    rw [integral_exp_mul_Ioi (a := -2) (by norm_num) 0]
    norm_num
  rw [hint]
  ext i j
  fin_cases i; fin_cases j
  simp [Complex.real_smul]

/-- On the controllable `1 × 1` complex system `(A = 0, B = 1)` with `ρ = 1 > 0` and `-ρ I - A = -I`
Hurwitz stable, the printed positive feedback gain `K₊ = +(1 / 2) • (Bᴴ * W⁻¹)` equals `1` and
fails to stabilize the system. -/
theorem erratum_line177_positive_gramian_gain_unstable :
    let A : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let ρ : ℝ := 1
    0 < ρ ∧
      IsHurwitzComplex (-(ρ : ℂ) • 1 - A) ∧
      A.IsControllable B ∧
      IsControllableInTime A B 1 ∧
      printedPositiveGramianGain A B ρ = 1 ∧
      ¬AsymptoticallyExponentiallyStabilizes A B (printedPositiveGramianGain A B ρ) := by
  let A : Matrix (Fin 1) (Fin 1) ℂ := 0
  let B : Matrix (Fin 1) (Fin 1) ℂ := 1
  let ρ : ℝ := 1
  have hHur : IsHurwitzComplex (-(ρ : ℂ) • 1 - A) := by
    rw [isHurwitzComplex_def]
    intro z hz
    have hdet : (z • (1 : Matrix (Fin 1) (Fin 1) ℂ) - (-(ρ : ℂ) • 1 - A)).det = 0 := by
      rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal] at hz
      exact hz
    rw [Matrix.det_fin_one] at hdet
    simp only [A, ρ, sub_zero, Complex.ofReal_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, sub_neg_eq_add] at hdet
    have hz1 : z = -1 := eq_neg_of_add_eq_zero_left hdet
    rw [hz1]
    norm_num
  have hctrl : A.IsControllable B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank]
    let e : Fin 1 ↪ Fin (Fintype.card (Fin 1)) × Fin 1 :=
      ⟨fun j ↦ (j, 0), fun a b hab ↦ congrArg Prod.fst hab⟩
    have he : ∀ j : Fin 1, ((e j).1 : ℕ) = j.1 ∧ (e j).2 = 0 := fun _ ↦ ⟨rfl, rfl⟩
    have hdet : ((Matrix.controllabilityMatrix A B).submatrix (Equiv.refl _) e).det ≠ 0 := by
      rw [Matrix.det_fin_one, Matrix.submatrix_apply, Equiv.refl_apply,
        Matrix.controllabilityMatrix_apply, (he 0).1, (he 0).2]
      simp [A, B]
    have hfull : ((Matrix.controllabilityMatrix A B).submatrix (Equiv.refl _) e).rank = 1 := by
      rw [Matrix.rank_of_isUnit _
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)), Fintype.card_fin]
    have hr := Matrix.rank_submatrix_le (Matrix.controllabilityMatrix A B) (Equiv.refl _) e
    have hle : (Matrix.controllabilityMatrix A B).rank ≤ 1 :=
      (Matrix.rank_le_card_height (Matrix.controllabilityMatrix A B)).trans_eq (Fintype.card_fin 1)
    have hcard : Fintype.card (Fin 1) = 1 := Fintype.card_fin 1
    omega
  have hctrl_time : IsControllableInTime A B 1 :=
    (isControllableInTime_iff_isControllable A B zero_lt_one).mpr hctrl
  have hK : printedPositiveGramianGain A B ρ = 1 := by
    rw [printedPositiveGramianGain]
    change (1 / 2 : ℂ) • ((1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ *
      (infiniteGramianC (-((1 : ℝ) : ℂ) • 1 - 0) 1)⁻¹) = 1
    rw [infiniteGramianC_neg_one_one, Matrix.conjTranspose_one, Matrix.one_mul]
    have hinv : ((1 / 2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ =
        (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [Matrix.inv_eq_left_inv (B := (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      norm_num
    rw [hinv, smul_smul]
    norm_num
  have hnot : ¬AsymptoticallyExponentiallyStabilizes A B (printedPositiveGramianGain A B ρ) := by
    rw [asymptoticallyExponentiallyStabilizes_def]
    rintro ⟨μ, hstab⟩
    rw [asymptoticallyExponentiallyStabilizesWithRate_def] at hstab
    rcases hstab with ⟨hμ, C, hC, hbound⟩
    have hM : A + B * printedPositiveGramianGain A B ρ = 1 := by
      rw [hK]
      simp [A, B]
    let x : ℝ → Fin 1 → ℂ := fun t _ ↦ (Real.exp t : ℂ)
    have hx_cont : ContinuousOn x (Set.Ici 0) :=
      (continuous_pi fun _ ↦ Complex.continuous_ofReal.comp Real.continuous_exp).continuousOn
    have hx_deriv : ∀ t > 0,
        HasDerivAt x ((A + B * printedPositiveGramianGain A B ρ) *ᵥ x t) t := by
      intro t _
      rw [hM, Matrix.one_mulVec, hasDerivAt_pi]
      intro i
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (Real.hasDerivAt_exp t)).congr_deriv
        (by simp [x])
    have h0 : euclideanNorm (x 0) = 1 := by
      rw [euclideanNorm_eq_sqrt, euclideanNormSq_def]
      simp [x]
    have ht_norm : ∀ t : ℝ, euclideanNorm (x t) = Real.exp t := by
      intro t
      rw [euclideanNorm_eq_sqrt, euclideanNormSq_def]
      simp [x, Real.exp_pos t |>.le]
    have htend : Tendsto (fun t : ℝ ↦ C * Real.exp (-μ * t)) atTop (𝓝 0) := by
      have harg : Tendsto (fun t : ℝ ↦ -μ * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hμ)
      simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C
    obtain ⟨t₀, ht₀⟩ := (htend.eventually (gt_mem_nhds one_pos)).exists_forall_of_atTop
    let t := max t₀ 0
    have ht_ge0 : 0 ≤ t := le_max_right _ _
    have ht_ge_t₀ : t₀ ≤ t := le_max_left _ _
    have hb := hbound x hx_cont hx_deriv t ht_ge0
    rw [ht_norm t, h0, mul_one] at hb
    have hexp_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht_ge0
    have hlt1 : C * Real.exp (-μ * t) < 1 := ht₀ t ht_ge_t₀
    linarith
  exact ⟨zero_lt_one, hHur, hctrl, hctrl_time, hK, hnot⟩

end GramianSignErratum

/-! ### 2. Abstract Line 147: Strict Inequality `< -γ₁` Fails on Single-Input Systems -/

section SpectralStrictBoundErratum

/-- On any `2 × 2` single-input controllable pair `(A, B)`, `-γ 0` is an exact root of the
characteristic polynomial of `A + B * poleShiftingGain A B γ`, so strict `< -γ 0` fails. -/
theorem exists_charpoly_root_eq_neg_first_shift_of_fin_two_single_input
    {A : Matrix (Fin 2) (Fin 2) ℂ} {B : Matrix (Fin 2) (Fin 1) ℂ} (hctrl : A.IsControllable B)
    {γ : Fin 2 → ℝ} (hinj : Function.Injective γ)
    (hunit : ∀ k : Fin 2, IsUnit (A + (γ k : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) :
    (A + B * poleShiftingGain A B γ).charpoly.eval (-(γ 0 : ℂ)) = 0 ∧
      ¬ (-(γ 0 : ℂ)).re < -(γ 0) := by
  let C := gramResolventSum A B (fun k ↦ (γ k : ℂ))
  let Mcl := A + B * poleShiftingGain A B γ
  have hC_unit : IsUnit C :=
    isUnit_gramResolventSum hctrl le_rfl (Complex.ofReal_injective.comp hinj) hunit
  have hmulC := add_mul_poleShiftingGain_mul_gramResolventSum A B γ hC_unit hunit
  have hshiftC : ((-(γ 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Mcl) * C =
      ((γ 1 - γ 0 : ℝ) : ℂ) • gramResolventBlock A B (γ 1) := by
    have hsum : (∑ k : Fin 2, (γ k : ℂ) • gramResolventBlock A B (γ k)) =
        (γ 0 : ℂ) • C + ((γ 1 : ℂ) - (γ 0 : ℂ)) • gramResolventBlock A B (γ 1) := by
      have hC_eq : C = gramResolventBlock A B (γ 0) + gramResolventBlock A B (γ 1) := by
        dsimp [C]
        rw [gramResolventSum_def, Fin.sum_univ_two]
      rw [Fin.sum_univ_two, hC_eq, smul_add, sub_smul]
      abel
    calc ((-(γ 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Mcl) * C
        = -(γ 0 : ℂ) • C - Mcl * C := by
          rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = -((γ 0 : ℂ) • C) +
            ((γ 0 : ℂ) • C + ((γ 1 : ℂ) - (γ 0 : ℂ)) • gramResolventBlock A B (γ 1)) := by
          rw [neg_smul, hmulC, hsum, sub_neg_eq_add]
      _ = ((γ 1 - γ 0 : ℝ) : ℂ) • gramResolventBlock A B (γ 1) := by
          rw [Complex.ofReal_sub]
          abel
  have hB1_rank : (gramResolventBlock A B (γ 1)).rank ≤ 1 := by
    rw [gramResolventBlock_eq_mul_conjTranspose]
    have h1 := Matrix.rank_mul_le_left
      ((A + (γ 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ * B)
      (((A + (γ 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ * B)ᴴ)
    have h2 : (((A + (γ 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ * B)).rank ≤ 1 := by
      simpa using Matrix.rank_le_card_width
        ((A + (γ 1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ * B)
    exact h1.trans h2
  have hprod_rank : (((-(γ 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Mcl) * C).rank ≤ 1 := by
    rw [hshiftC, ← Matrix.one_mul (gramResolventBlock A B (γ 1)), ← Matrix.smul_mul]
    exact (Matrix.rank_mul_le_right _ _).trans hB1_rank
  have hnot_unit : ¬IsUnit ((-(γ 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Mcl) := by
    intro hU
    have hUC : IsUnit (((-(γ 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Mcl) * C) := hU.mul hC_unit
    have h2 : (((-(γ 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Mcl) * C).rank = 2 := by
      rw [Matrix.rank_of_isUnit _ hUC, Fintype.card_fin]
    omega
  have hdet0 : ((-(γ 0 : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - Mcl).det = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnot_unit
    exact hnot_unit
  refine ⟨?_, ?_⟩
  · rw [Matrix.eval_charpoly, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
    exact hdet0
  · simp

/-- On the non-degenerate controllable complex pair `(witnessA₂, witnessB₂)` with shifts
`witnessγ₂ = ![1, 2]`, the closed-loop matrix has `-witnessγ₂ 0` as an eigenvalue, violating strict
`< -witnessγ₂ 0`. -/
theorem erratum_abstract_strict_eigenvalue_bound_false :
    ∃ z : ℂ,
      (witnessA₂ + witnessB₂ * poleShiftingGain witnessA₂ witnessB₂ witnessγ₂).charpoly.eval z = 0 ∧
      ¬ z.re < -(witnessγ₂ 0) := by
  have h := theorem_poleShiftingGain_stabilizes_witness
  have hctrl : witnessA₂.IsControllable witnessB₂ :=
    (isControllableInTime_iff_isControllable witnessA₂ witnessB₂ zero_lt_one).mp h.1
  exact ⟨-(witnessγ₂ 0 : ℂ),
    exists_charpoly_root_eq_neg_first_shift_of_fin_two_single_input hctrl h.2.1.2.injective h.2.2.1⟩

end SpectralStrictBoundErratum

/-! ### 3. Lines 243–249: `\eqref{f3}` Middle Block Factor and Printed `E₄` -/

section DimThreeRankErratum

/-- On a concrete `3 × 3` controllable nilpotent-shift pair with `γ = ![1, 2, 3]`, (i) multiplying
`M₂` on the right by `elemOpE3` produces middle block `A * B`, not `(γ 0 - γ 1) • (A * B)`, and
(ii) multiplying the true `M₂ * E₃` on the right by `elemOpE4Printed` does not produce
`[A ^ 2 * B | A * B | B]`. -/
theorem erratum_lines243_249_f3_and_E4_printed :
    let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
    let B : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![0], ![0], ![1]]
    let γ : Fin 3 → ℂ := ![1, 2, 3]
    let M₂ : Matrix (Fin 3) (Fin 3 × Fin 1) ℂ := blockHoriz3
      ((A + γ 1 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        (A + γ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * B)
      ((γ 0 - γ 1) • ((A + γ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * B))
      (((γ 0 - γ 2) * (γ 1 - γ 2)) • B)
    A.IsControllable B ∧
      IsControllableInTime A B 1 ∧
      (∀ k : Fin 3, IsUnit (A + γ k • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ∧
      M₂ * elemOpE3 (Fin 1) γ ≠
        blockHoriz3 ((A ^ 2 + (γ 1 + γ 2) • A) * B) ((γ 0 - γ 1) • (A * B)) B ∧
      (M₂ * elemOpE3 (Fin 1) γ) * elemOpE4Printed (Fin 1) γ ≠
        blockHoriz3 (A ^ 2 * B) (A * B) B := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0]]
  let B : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of ![![0], ![0], ![1]]
  let γ : Fin 3 → ℂ := ![1, 2, 3]
  let M₂ : Matrix (Fin 3) (Fin 3 × Fin 1) ℂ := blockHoriz3
    ((A + γ 1 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
      (A + γ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * B)
    ((γ 0 - γ 1) • ((A + γ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * B))
    (((γ 0 - γ 2) * (γ 1 - γ 2)) • B)
  have hctrl : A.IsControllable B := by
    rw [← Matrix.controllabilityRank_eq_card_iff_isControllable,
      Matrix.controllabilityRank_eq_rank]
    let e : Fin 3 ↪ Fin (Fintype.card (Fin 3)) × Fin 1 :=
      ⟨fun j ↦ (j, 0), fun a b hab ↦ congrArg Prod.fst hab⟩
    have he : ∀ j : Fin 3, ((e j).1 : ℕ) = j.1 ∧ (e j).2 = 0 := fun _ ↦ ⟨rfl, rfl⟩
    have hdet : ((Matrix.controllabilityMatrix A B).submatrix (Equiv.refl _) e).det ≠ 0 := by
      have hmat : (Matrix.controllabilityMatrix A B).submatrix (Equiv.refl _) e =
          Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]] := by
        ext i j
        rw [Matrix.submatrix_apply, Equiv.refl_apply, Matrix.controllabilityMatrix_apply,
          (he j).1, (he j).2]
        fin_cases i <;> fin_cases j <;>
          simp [A, B, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
      rw [hmat, Matrix.det_fin_three]
      norm_num
    have hfull : ((Matrix.controllabilityMatrix A B).submatrix (Equiv.refl _) e).rank = 3 := by
      rw [Matrix.rank_of_isUnit _
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)), Fintype.card_fin]
    have hr := Matrix.rank_submatrix_le (Matrix.controllabilityMatrix A B) (Equiv.refl _) e
    have hle : (Matrix.controllabilityMatrix A B).rank ≤ 3 :=
      (Matrix.rank_le_card_height (Matrix.controllabilityMatrix A B)).trans_eq (Fintype.card_fin 3)
    have hcard : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    omega
  have hctrl_time : IsControllableInTime A B 1 :=
    (isControllableInTime_iff_isControllable A B zero_lt_one).mpr hctrl
  have hunit : ∀ k : Fin 3, IsUnit (A + γ k • (1 : Matrix (Fin 3) (Fin 3) ℂ)) := by
    intro k
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_three]
    fin_cases k <;> simp [A, γ]
  have h01 : γ 0 ≠ γ 1 := by simp [γ]
  have h02 : γ 0 ≠ γ 2 := by simp [γ]
  have h12 : γ 1 ≠ γ 2 := by simp [γ]
  have htrue : M₂ * elemOpE3 (Fin 1) γ =
      blockHoriz3 ((A ^ 2 + (γ 1 + γ 2) • A) * B) (A * B) B :=
    mul_elemOpE3_eq A B h01 h02 h12
  have hAB : (A * B) 1 0 = 1 := by simp [A, B, Matrix.mul_apply, Fin.sum_univ_three]
  have hne_f3 : M₂ * elemOpE3 (Fin 1) γ ≠
      blockHoriz3 ((A ^ 2 + (γ 1 + γ 2) • A) * B) ((γ 0 - γ 1) • (A * B)) B := by
    intro heq
    rw [htrue] at heq
    have hent := congrFun (congrFun heq (1 : Fin 3)) (1, 0)
    simp only [blockHoriz3_apply, Matrix.smul_apply, smul_eq_mul, hAB, mul_one, γ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hent
    norm_num at hent
  have hne_E4 : (M₂ * elemOpE3 (Fin 1) γ) * elemOpE4Printed (Fin 1) γ ≠
      blockHoriz3 (A ^ 2 * B) (A * B) B := by
    intro heq
    rw [htrue, elemOpE4Printed_def, blockHoriz3_mul_block3x3] at heq
    have hent := congrFun (congrFun heq (1 : Fin 3)) (1, 0)
    simp only [blockHoriz3_apply, Matrix.smul_apply, Matrix.of_apply,
      zero_smul, zero_add, add_zero, smul_eq_mul, hAB, mul_one, γ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at hent
    norm_num at hent
  exact ⟨hctrl, hctrl_time, hunit, hne_f3, hne_E4⟩

end DimThreeRankErratum

end Papers.arxiv_2402_10489
