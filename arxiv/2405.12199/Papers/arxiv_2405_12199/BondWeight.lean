module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Generalized percolation games on the $2$-dimensional square lattice, and
   ergodicity of associated probabilistic cellular automata", arXiv:2405.12199,
   https://arxiv.org/abs/2405.12199. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_12199.BondWeightB1
public import Papers.arxiv_2405_12199.BondWeightB2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bond Percolation Game Symmetric Regime `(B3)` and Theorem 5

Section 9.4 symmetric diagonal weight function (`bondB3Weight0`, `bondB3Weight`), pushforward
inequality Eq. `(9.10)`, stationary zero-draw theorem in `(B3)`, and Theorem 5
(`thm:bond_envelope_PCA_D`) combining `(B1)`, `(B2)`, and `(B3)` (`arXiv:2405.12199`).
-/

@[expose] public section

open Function MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_12199

/-! ### 3. Section 9.4: Symmetric Diagonal Bond Regime `(B3)` (`r' = s' ≥ 0.10883`) -/

/-- Initial weight function $w_0(\mu) = \mu(D) + \mu(WD)$ for the diagonal regime `(B3)`. -/
noncomputable def bondB3Weight0 (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  cylProb μ [.D] + cylProb μ [.W, .D]

/-- Final weight function Eq. `(9.9)` on $\mathcal{M}$ for the symmetric diagonal regime `(B3)`. -/
noncomputable def bondB3Weight (r' : ℝ) (μ : ProbabilityMeasure (ℤ → EnvelopeState)) : ℝ :=
  bondB3Weight0 μ -
    bondB3CoeffWDW r' * cylProb μ [.W, .D, .W] - bondB3CoeffWDL r' * cylProb μ [.W, .D, .L] -
    bondB3CoeffDDW r' * cylProb μ [.D, .D, .W] - bondB3CoeffDDL r' * cylProb μ [.D, .D, .L] -
    bondB3CoeffLDL r' * cylProb μ [.L, .D, .L] - bondB3CoeffWLD r' * cylProb μ [.W, .L, .D] -
    bondB3CoeffLLD r' * cylProb μ [.L, .L, .D] - bondB3CoeffWWD r' * cylProb μ [.W, .W, .D]

/-- Exact pushforward identity Eq. `(9.63)` for `bondB3Weight0` under $\widehat{E}_{r',r'}$. -/
theorem bondB3Weight0_step_eq (r' : ℝ) (hr : BondProbBounds r' r')
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    bondB3Weight0 ((bondEnvPCA r' r' hr).step μ) =
      bondB3Weight0 μ - bondB3CoeffWDW r' * cylProb μ [.W, .D, .W] -
        bondB3CoeffWDL r' * cylProb μ [.W, .D, .L] -
        bondB3CoeffDDW r' * cylProb μ [.D, .D, .W] -
        bondB3CoeffDDL r' * cylProb μ [.D, .D, .L] -
        bondB3CoeffDDD r' * cylProb μ [.D, .D, .D] -
        bondB3CoeffLDL r' * cylProb μ [.L, .D, .L] -
        bondB3CoeffWLD r' * cylProb μ [.W, .L, .D] -
        bondB3CoeffLLD r' * cylProb μ [.L, .L, .D] -
        bondB3CoeffWLD r' * cylProb μ [.D, .L, .D] -
        bondB3CoeffWWD r' * cylProb μ [.W, .W, .D] -
        (-1 + 8 * r' - 5 * r' ^ 2 + 3 * r' ^ 3 - 2 * r' ^ 4) * cylProb μ [.L, .W, .D] -
        bondB3CoeffWWD r' * cylProb μ [.D, .W, .D] := by
  have hDWD : cylProb μ [.D, .W, .D] =
      cylProb μ [.W, .D, .W] + cylProb μ [.D, .D, .W] + cylProb μ [.W, .D, .L] -
        cylProb μ [.W, .W, .D] - cylProb μ [.L, .W, .D] := by
    linarith [cylProb_eq_add_append2 μ .W .D, cylProb_eq_add_cons hTR.1 [.W, .D],
      cylProb_rev3 hTR .D .D .W]
  have hDLD : cylProb μ [.D, .L, .D] =
      cylProb μ [.W, .D, .L] + cylProb μ [.D, .D, .L] + cylProb μ [.L, .D, .L] -
        cylProb μ [.W, .L, .D] - cylProb μ [.L, .L, .D] := by
    linarith [cylProb_eq_add_append2 μ .L .D, cylProb_eq_add_cons hTR.1 [.L, .D],
      cylProb_rev3 hTR .W .D .L, cylProb_rev3 hTR .L .D .D]
  dsimp [bondB3Weight0]
  rw [cylProb_step_singleton, cylProb_step_pair]
  simp only [EnvelopeState.sum_univ, bondEnvPCA_φ, bondEnvTrans_W_W_W, bondEnvTrans_W_W_D,
    bondEnvTrans_W_L_W, bondEnvTrans_W_L_D, bondEnvTrans_L_W_W, bondEnvTrans_L_W_D,
    bondEnvTrans_L_L_W, bondEnvTrans_L_L_D, bondEnvTrans_W_D_W, bondEnvTrans_W_D_D,
    bondEnvTrans_D_W_W, bondEnvTrans_D_W_D, bondEnvTrans_L_D_W, bondEnvTrans_L_D_D,
    bondEnvTrans_D_L_W, bondEnvTrans_D_L_D, bondEnvTrans_D_D_W, bondEnvTrans_D_D_D,
    mul_zero, zero_mul, add_zero, zero_add]
  rw [bondB3CoeffWDW_def, bondB3CoeffWDL_def, bondB3CoeffDDW_def, bondB3CoeffDDL_def,
    bondB3CoeffDDD_def, bondB3CoeffLDL_def, bondB3CoeffWLD_def, bondB3CoeffLLD_def,
    bondB3CoeffWWD_def, hDWD, hDLD, cylProb_rev2 hTR .W .D, cylProb_rev2 hTR .L .D,
    cylProb_rev3 hTR .W .D .L, cylProb_rev3 hTR .L .D .D, cylProb_rev3 hTR .D .D .W,
    cylProb_eq_add_cons hTR.1 [.D], cylProb_eq_add_append2 μ .W .D,
    cylProb_eq_add_append2 μ .D .D, cylProb_eq_add_append2 μ .L .D]
  rw [cylProb_rev3 hTR .W .D .L, cylProb_rev3 hTR .L .D .D, cylProb_rev3 hTR .D .D .W]
  ring

private lemma bondB3_phi_min {r' : ℝ} (hr' : 0 ≤ r' ∧ r' ≤ 1 / 2) (x : EnvelopeState) :
    (2 * r' - r' ^ 2 ≤ bondEnvTrans r' r' x .D .W) ∧
      (r' * (1 - 2 * r') ≤ bondEnvTrans r' r' x .D .D) ∧
      (r' ^ 2 ≤ bondEnvTrans r' r' x .D .L) ∧
      (1 - r' + r' ^ 2 ≤ bondEnvTrans r' r' x .L .W) ∧
      (r' ^ 2 ≤ bondEnvTrans r' r' x .L .L) := by
  rcases hr' with ⟨hr0, hr1⟩
  have h12 : 0 ≤ 1 - 2 * r' := by linarith
  have h1r : 0 ≤ 1 - r' := by linarith
  cases x <;> simp only [bondEnvTrans_W_D_W, bondEnvTrans_D_D_W, bondEnvTrans_L_D_W,
    bondEnvTrans_W_D_D, bondEnvTrans_D_D_D, bondEnvTrans_L_D_D, bondEnvTrans_W_D_L,
    bondEnvTrans_D_D_L, bondEnvTrans_L_D_L, bondEnvTrans_W_L_W, bondEnvTrans_D_L_W,
    bondEnvTrans_L_L_W, bondEnvTrans_W_L_L, bondEnvTrans_D_L_L, bondEnvTrans_L_L_L] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

private lemma bondB3_triple_bound {r' : ℝ} (hr : BondProbBounds r' r')
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hT : IsTransInvariant μ)
    (a₀ a₁ a₂ b₁ b₂ b₃ : EnvelopeState) {m c1 c2 c3 : ℝ}
    (hm : m = c1 * c2 * c3) (h1 : ∀ x, c1 ≤ bondEnvTrans r' r' x b₁ a₀)
    (h2 : c2 = bondEnvTrans r' r' b₁ b₂ a₁) (hc2 : 0 ≤ c2)
    (h3 : c3 = bondEnvTrans r' r' b₂ b₃ a₂) (hc3 : 0 ≤ c3) :
    m * cylProb μ [b₁, b₂, b₃] ≤ cylProb ((bondEnvPCA r' r' hr).step μ) [a₀, a₁, a₂] := by
  refine min_coeff_cons_triple_le_cylProb_step (bondEnvPCA r' r' hr) hT a₀ a₁ a₂ b₁ b₂ b₃ m
    fun x ↦ ?_
  rw [hm, bondEnvPCA_φ, ← h2, ← h3]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h1 x) hc2) hc3

private lemma bondB3_step_bounds {r' : ℝ} (hr' : 0 ≤ r' ∧ r' ≤ 1 / 2)
    (hr : BondProbBounds r' r') {μ : ProbabilityMeasure (ℤ → EnvelopeState)}
    (hTR : IsTransReflInvariant μ) :
    (1 - r' + r' ^ 2) * (1 - r') * (1 - 2 * r') * (2 * r' - r' ^ 2) * cylProb μ [.L, .W, .D] ≤
        cylProb ((bondEnvPCA r' r' hr).step μ) [.W, .D, .W] ∧
      (1 - r') * (1 - 2 * r') * (r' - r' ^ 2) * (2 * r' - r' ^ 2) * cylProb μ [.L, .W, .D] ≤
        cylProb ((bondEnvPCA r' r' hr).step μ) [.W, .D, .L] ∧
      (1 - r' + r' ^ 2) * (1 - r') * (1 - 2 * r') * (r' - 2 * r' ^ 2) * cylProb μ [.L, .W, .D] ≤
        cylProb ((bondEnvPCA r' r' hr).step μ) [.D, .D, .W] ∧
      (r' - r' ^ 2) * (1 - r') * (1 - 2 * r') * (r' - 2 * r' ^ 2) * cylProb μ [.L, .W, .D] ≤
        cylProb ((bondEnvPCA r' r' hr).step μ) [.D, .D, .L] ∧
      (r' - r' ^ 2) * (1 - r') * (1 - 2 * r') * r' ^ 2 * cylProb μ [.L, .W, .D] ≤
        cylProb ((bondEnvPCA r' r' hr).step μ) [.L, .D, .L] ∧
      (1 - r') * (1 - 2 * r') * (r' - r' ^ 2) * (1 - r' + r' ^ 2) * cylProb μ [.L, .W, .D] ≤
        cylProb ((bondEnvPCA r' r' hr).step μ) [.W, .L, .D] ∧
      (1 - r') * (1 - 2 * r') * (r' - r' ^ 2) * r' ^ 2 * cylProb μ [.L, .W, .D] ≤
        cylProb ((bondEnvPCA r' r' hr).step μ) [.L, .L, .D] ∧
      (1 - r') * (1 - 2 * r') * (1 - r' + r' ^ 2) ^ 2 * cylProb μ [.L, .W, .D] ≤
        cylProb ((bondEnvPCA r' r' hr).step μ) [.W, .W, .D] := by
  rcases hr' with ⟨hr0, hr1⟩
  have h1r : 0 ≤ 1 - r' := by linarith
  have h12r : 0 ≤ 1 - 2 * r' := by linarith
  have hDWL : cylProb μ [.L, .W, .D] = cylProb μ [.D, .W, .L] :=
    (cylProb_rev3 hTR .L .W .D).symm
  have hb := fun x ↦ bondB3_phi_min ⟨hr0, hr1⟩ x
  have hDW : (0 : ℝ) ≤ (1 - r') * (1 - r' - r') := by nlinarith
  have hWL_L : (0 : ℝ) ≤ r' - r' * r' := by nlinarith
  have hWL_W : (0 : ℝ) ≤ 1 - r' + r' * r' := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hDWL]
    refine bondB3_triple_bound hr hTR.1 .W .D .W .D .W .L ?_
      (fun x ↦ (hb x).1) rfl hDW rfl hWL_W
    simp only [bondEnvTrans_D_W_D, bondEnvTrans_W_L_W]; ring
  · rw [hDWL]
    refine bondB3_triple_bound hr hTR.1 .W .D .L .D .W .L ?_
      (fun x ↦ (hb x).1) rfl hDW rfl hWL_L
    simp only [bondEnvTrans_D_W_D, bondEnvTrans_W_L_L]; ring
  · rw [hDWL]
    refine bondB3_triple_bound hr hTR.1 .D .D .W .D .W .L ?_
      (fun x ↦ (hb x).2.1) rfl hDW rfl hWL_W
    simp only [bondEnvTrans_D_W_D, bondEnvTrans_W_L_W]; ring
  · rw [hDWL]
    refine bondB3_triple_bound hr hTR.1 .D .D .L .D .W .L ?_
      (fun x ↦ (hb x).2.1) rfl hDW rfl hWL_L
    simp only [bondEnvTrans_D_W_D, bondEnvTrans_W_L_L]; ring
  · rw [hDWL]
    refine bondB3_triple_bound hr hTR.1 .L .D .L .D .W .L ?_
      (fun x ↦ (hb x).2.2.1) rfl hDW rfl hWL_L
    simp only [bondEnvTrans_D_W_D, bondEnvTrans_W_L_L]; ring
  · refine bondB3_triple_bound hr hTR.1 .W .L .D .L .W .D ?_
      (fun x ↦ (hb x).2.2.2.1) rfl hWL_L rfl hDW
    simp only [bondEnvTrans_L_W_L, bondEnvTrans_W_D_D]; ring
  · refine bondB3_triple_bound hr hTR.1 .L .L .D .L .W .D ?_
      (fun x ↦ (hb x).2.2.2.2) rfl hWL_L rfl hDW
    simp only [bondEnvTrans_L_W_L, bondEnvTrans_W_D_D]; ring
  · refine bondB3_triple_bound hr hTR.1 .W .W .D .L .W .D ?_
      (fun x ↦ (hb x).2.2.2.1) rfl hWL_W rfl hDW
    simp only [bondEnvTrans_L_W_W, bondEnvTrans_W_D_D]; ring

/-- Final symmetric bond weight inequality Eq. `(9.10)` on $\widehat{E}_{r',r'}$ for
$r' \in [0.10883, 1/2]$. -/
theorem bondB3Weight_step_le {r' : ℝ}
    (hr' : (10883 : ℝ) / 100000 ≤ r' ∧ r' ≤ 1 / 2) (hr : BondProbBounds r' r')
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ) :
    bondB3Weight r' ((bondEnvPCA r' r' hr).step μ) ≤
      bondB3Weight r' μ + bondB3PolyLWD r' * cylProb μ [.L, .W, .D] := by
  have hcnn := bondB3_coeffs_nonneg hr'
  have hbnd := bondB3_step_bounds ⟨by linarith [hr'.1], hr'.2⟩ hr hTR
  have hcomb := bondB3_combination_eq r'
  have h1 := mul_le_mul_of_nonneg_left hbnd.1 hcnn.1
  have h2 := mul_le_mul_of_nonneg_left hbnd.2.1 hcnn.2.1
  have h3 := mul_le_mul_of_nonneg_left hbnd.2.2.1 hcnn.2.2.1
  have h4 := mul_le_mul_of_nonneg_left hbnd.2.2.2.1 hcnn.2.2.2.1
  have h5 := mul_le_mul_of_nonneg_left hbnd.2.2.2.2.1 hcnn.2.2.2.2.1
  have h6 := mul_le_mul_of_nonneg_left hbnd.2.2.2.2.2.1 hcnn.2.2.2.2.2.1
  have h7 := mul_le_mul_of_nonneg_left hbnd.2.2.2.2.2.2.1 hcnn.2.2.2.2.2.2.1
  have h8 := mul_le_mul_of_nonneg_left hbnd.2.2.2.2.2.2.2 hcnn.2.2.2.2.2.2.2.1
  have hnn : 0 ≤ bondB3CoeffDDD r' * cylProb μ [.D, .D, .D] +
      bondB3CoeffWLD r' * cylProb μ [.D, .L, .D] +
      bondB3CoeffWWD r' * cylProb μ [.D, .W, .D] :=
    add_nonneg (add_nonneg (mul_nonneg hcnn.2.2.2.2.2.2.2.2 (cylProb_nonneg μ _))
      (mul_nonneg hcnn.2.2.2.2.2.1 (cylProb_nonneg μ _)))
      (mul_nonneg hcnn.2.2.2.2.2.2.2.1 (cylProb_nonneg μ _))
  set xLWD := cylProb μ [.L, .W, .D]
  have hcomb_mul :
      -((-1 + 8 * r' - 5 * r' ^ 2 + 3 * r' ^ 3 - 2 * r' ^ 4) * xLWD) -
        bondB3CoeffWDW r' * ((1 - r' + r' ^ 2) * (1 - r') * (1 - 2 * r') * (2 * r' - r' ^ 2) *
          xLWD) -
        bondB3CoeffWDL r' * ((1 - r') * (1 - 2 * r') * (r' - r' ^ 2) * (2 * r' - r' ^ 2) * xLWD) -
        bondB3CoeffDDW r' * ((1 - r' + r' ^ 2) * (1 - r') * (1 - 2 * r') * (r' - 2 * r' ^ 2) *
          xLWD) -
        bondB3CoeffDDL r' * ((r' - r' ^ 2) * (1 - r') * (1 - 2 * r') * (r' - 2 * r' ^ 2) * xLWD) -
        bondB3CoeffLDL r' * ((r' - r' ^ 2) * (1 - r') * (1 - 2 * r') * r' ^ 2 * xLWD) -
        bondB3CoeffWLD r' * ((1 - r') * (1 - 2 * r') * (r' - r' ^ 2) * (1 - r' + r' ^ 2) * xLWD) -
        bondB3CoeffLLD r' * ((1 - r') * (1 - 2 * r') * (r' - r' ^ 2) * r' ^ 2 * xLWD) -
        bondB3CoeffWWD r' * ((1 - r') * (1 - 2 * r') * (1 - r' + r' ^ 2) ^ 2 * xLWD) =
      bondB3PolyLWD r' * xLWD := by
    rw [← hcomb]; ring
  dsimp [bondB3Weight]
  rw [bondB3Weight0_step_eq r' hr hTR]
  linarith [h1, h2, h3, h4, h5, h6, h7, h8, hnn, hcomb_mul]

/-- Stationary zero-draw theorem in the symmetric diagonal bond regime `(B3)`
($r' = s' \ge 0.10883$). -/
theorem bondEnvPCA_stationary_cylProb_D_eq_zero_B3 {r' s' : ℝ}
    (hΘ' : InBondParamSpace r' s') (hB3 : BondRegime3 r' s')
    {μ : ProbabilityMeasure (ℤ → EnvelopeState)} (hTR : IsTransReflInvariant μ)
    (hstat : (bondEnvPCA r' s' hΘ'.bondProbBounds).IsStationary μ) :
    cylProb μ [.D] = 0 := by
  rw [bondRegime3_iff] at hB3
  rcases hB3 with ⟨rfl, hr_ge⟩
  rw [OneDimPCA.isStationary_iff] at hstat
  have hr_le : r' ≤ 1 / 2 := by linarith [hΘ'.2.2.2.2.2]
  have hr := hΘ'.bondProbBounds
  by_cases hr_half : r' = 1 / 2
  · subst hr_half
    have hD_step : cylProb ((bondEnvPCA (1 / 2) (1 / 2) hr).step μ) [.D] = 0 := by
      rw [cylProb_step_singleton]
      refine Finset.sum_eq_zero fun b₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦ ?_
      have hφ : (bondEnvPCA (1 / 2) (1 / 2) hr).φ b₀ b₁ .D = 0 := by
        cases b₀ <;> cases b₁ <;> simp [bondEnvPCA_φ] <;> norm_num
      rw [hφ, zero_mul]
    rw [← hstat, hD_step]
  · have hr_lt : r' < 1 / 2 := lt_of_le_of_ne hr_le hr_half
    have hineq := bondB3Weight_step_le ⟨hr_ge, hr_le⟩ hr hTR
    rw [hstat] at hineq
    have hpoly_neg : bondB3PolyLWD r' < 0 := bondB3PolyLWD_neg ⟨hr_ge, hr_le⟩
    have hLWD_zero : cylProb μ [.L, .W, .D] = 0 := by nlinarith [cylProb_nonneg μ [.L, .W, .D]]
    have hLWD_step : cylProb ((bondEnvPCA r' r' hr).step μ) [.L, .W, .D] = 0 := by
      rw [hstat, hLWD_zero]
    have hr_pos : 0 < r' := by linarith
    have h1r : 0 < 1 - r' := by linarith
    have h12r : 0 < 1 - 2 * r' := by linarith
    have hφL : ∀ a b, 0 < (bondEnvPCA r' r' hr).φ a b .L := fun a b ↦ by
      cases a <;> cases b <;> simp only [bondEnvPCA_φ, bondEnvTrans_W_W_L, bondEnvTrans_W_L_L,
        bondEnvTrans_L_W_L, bondEnvTrans_L_L_L, bondEnvTrans_W_D_L, bondEnvTrans_D_W_L,
        bondEnvTrans_L_D_L, bondEnvTrans_D_L_L, bondEnvTrans_D_D_L] <;> nlinarith
    have hφW : ∀ a b, 0 < (bondEnvPCA r' r' hr).φ a b .W := fun a b ↦ by
      cases a <;> cases b <;> simp only [bondEnvPCA_φ, bondEnvTrans_W_W_W, bondEnvTrans_W_L_W,
        bondEnvTrans_L_W_W, bondEnvTrans_L_L_W, bondEnvTrans_W_D_W, bondEnvTrans_D_W_W,
        bondEnvTrans_L_D_W, bondEnvTrans_D_L_W, bondEnvTrans_D_D_W] <;> nlinarith
    have hφD : ∀ a, 0 < (bondEnvPCA r' r' hr).φ a .D .D := fun a ↦ by
      cases a <;> simp only [bondEnvPCA_φ, bondEnvTrans_W_D_D, bondEnvTrans_L_D_D,
        bondEnvTrans_D_D_D] <;> nlinarith
    have hkill : ∀ b₀ b₁ b₂ : EnvelopeState, cylProb μ [b₀, b₁, b₂, .D] = 0 := fun b₀ b₁ b₂ ↦ by
      have hsub := tuple4_le_cylProb_step_triple (bondEnvPCA r' r' hr) μ .L .W .D b₀ b₁ b₂ .D
      simp only [tuple4Term_def, bondEnvPCA_φ] at hsub
      have hpos : 0 < bondEnvTrans r' r' b₀ b₁ .L * bondEnvTrans r' r' b₁ b₂ .W *
          bondEnvTrans r' r' b₂ .D .D := by
        have h1 := hφL b₀ b₁; have h2 := hφW b₁ b₂; have h3 := hφD b₂
        simp only [bondEnvPCA_φ] at h1 h2 h3
        exact mul_pos (mul_pos h1 h2) h3
      nlinarith [cylProb_nonneg μ [b₀, b₁, b₂, .D]]
    rw [cylProb_eq_sum_cons hTR.1 [.D]]
    refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
    rw [cylProb_eq_sum_cons hTR.1 [b₂, .D]]
    refine Finset.sum_eq_zero fun b₁ _ ↦ ?_
    rw [cylProb_eq_sum_cons hTR.1 [b₁, b₂, .D]]
    exact Finset.sum_eq_zero fun b₀ _ ↦ hkill b₀ b₁ b₂

/-! ### 4. Theorem 5 (`thm:bond_envelope_PCA_D`) -/

/-- Explicit-threshold version of Theorem 5 (`\label{thm:bond_envelope_PCA_D}`): any
translation- and reflection-invariant stationary measure $\mu$ for $\widehat{E}_{r',s'}$ in any
of the three bond regimes `(B1)` ($r', s' \le 1/50$), `(B2)`, or `(B3)` satisfies $\mu(D) = 0$. -/
theorem bondEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth {r' s' : ℝ}
    (hΘ' : InBondParamSpace r' s')
    (hreg : (r' ≤ 1 / 50 ∧ s' ≤ 1 / 50 ∧ BondRegime1Ineq r' s') ∨
      BondRegime2 r' s' ∨ BondRegime3 r' s')
    (μ : ProbabilityMeasure (ℤ → EnvelopeState)) (hTR : IsTransReflInvariant μ)
    (hstat : (bondEnvPCA r' s' hΘ'.bondProbBounds).IsStationary μ) :
    cylProb μ [.D] = 0 := by
  rcases hreg with ⟨hr', hs', hB1⟩ | hB2 | hB3
  · exact bondEnvPCA_stationary_cylProb_D_eq_zero_B1 hΘ' hr' hs' hB1 hTR hstat
  · exact bondEnvPCA_stationary_cylProb_D_eq_zero_B2 hΘ' hB2 hTR hstat
  · exact bondEnvPCA_stationary_cylProb_D_eq_zero_B3 hΘ' hB3 hTR hstat

/-- **Theorem 5** (`\label{thm:bond_envelope_PCA_D}`): there exist sufficiently small
thresholds $\varepsilon_1, \varepsilon_2 \in (0, 1)$ (namely $\varepsilon_1 = \varepsilon_2 = 1/50$)
such that whenever $(r', s') \in \Theta'$ lies in regime `(B1)` with $r' \le \varepsilon_1,
s' \le \varepsilon_2$, or in `(B2)`, or in `(B3)`, every translation- and reflection-invariant
stationary distribution $\mu$ for $\widehat{E}_{r',s'}$ assigns probability $0$ to the event
$\{\eta(x) = D\}$ for every $x \in \mathbb{Z}$. -/
theorem theorem_bond_envelope_PCA_D :
    ∃ ε₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ ε₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∀ {r' s' : ℝ} (hΘ' : InBondParamSpace r' s'),
        ((r' ≤ ε₁ ∧ s' ≤ ε₂ ∧ BondRegime1Ineq r' s') ∨
          BondRegime2 r' s' ∨ BondRegime3 r' s') →
        ∀ (μ : ProbabilityMeasure (ℤ → EnvelopeState)), IsTransReflInvariant μ →
          (bondEnvPCA r' s' hΘ'.bondProbBounds).IsStationary μ →
          ∀ x : ℤ, (μ : Measure (ℤ → EnvelopeState)).real {η | η x = .D} = 0 := by
  refine ⟨1 / 50, ⟨by norm_num, by norm_num⟩, 1 / 50, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro r' s' hΘ' hreg μ hTR hstat x
  have hsing : {η : ℤ → EnvelopeState | η x = .D} = wordCyl x [.D] :=
    (wordCyl_singleton (A := EnvelopeState) x .D).symm
  rw [hsing, measureReal_wordCyl_eq_cylProb hTR.1 x [.D]]
  exact bondEnvPCA_stationary_cylProb_D_eq_zero_of_le_one_fiftieth hΘ' hreg μ hTR hstat

end Papers.arxiv_2405_12199
