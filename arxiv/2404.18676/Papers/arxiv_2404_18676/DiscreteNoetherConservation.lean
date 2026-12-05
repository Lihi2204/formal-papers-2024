module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rothkopf, W. A. Horowitz, Jan
   Nordström, "Exact symmetry conservation and automatic mesh refinement in discrete initial
   boundary value problems", arXiv:2404.18676, https://arxiv.org/abs/2404.18676, DOI:
   https://doi.org/10.1016/j.jcp.2024.113686. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18676.DiscreteNoether

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Noether Charge and Current Conservation in `(d + 1)` Dimensions

Exact discrete modified Noether charge conservation (general SBP, `SBP121`, and `SBP242`),
interior discrete Noether current divergence conservation, and a joint non-degenerate `4 × 3`
`SBP121` critical-point witness for Rothkopf, Horowitz, and Nordström (`arXiv:2404.18676`,
Section 3 `sec:discrIBVP`, lines 742–777).

## Main declarations

- **Discrete current & charge conservation**: `discreteModifiedNoetherCharge_diff_init_zero`,
  `discreteModifiedNoetherCharge_const_of_stationary`,
  `discreteModifiedNoetherCharge_const_sbp121`, `discreteModifiedNoetherCharge_const_sbp242`,
  `discreteNoetherCurrent_div_eq_zero`.
- **Non-degenerate witness**: `discreteModifiedNoetherCharge_sbp121_witness`.

## Source correspondence

- `main.tex` (Section 3 `sec:discrIBVP`, lines 742–777, strictly
  before `\end{document}` at line 1303): `\label{eq:NoetherCurDiscr}` (line 744),
  `\label{eq:NoetherCurDiscrLagr}` (line 766), and `\label{eq:NoetherChargeDiscrLagr}` (line 770).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_18676

open Matrix NumericalAnalysis.SummationByParts
open scoped Matrix.Norms.Operator

/-! ### 5. Exact Discrete Noether Charge and Current Conservation -/

section DiscreteNoetherConservation

private lemma dotProduct_multiQuadMatrix_mulVec {m : ℕ} {N : Fin m → ℕ}
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (A : Matrix (Fin (totVol N)) (Fin (totVol N)) ℝ)
    (u v : Fin (totVol N) → ℝ) :
    u ⬝ᵥ (multiQuadMatrix p *ᵥ (A *ᵥ v)) = v ⬝ᵥ (Aᵀ *ᵥ (multiQuadMatrix p *ᵥ u)) := by
  calc u ⬝ᵥ (multiQuadMatrix p *ᵥ (A *ᵥ v))
      = (u ᵥ* multiQuadMatrix p) ⬝ᵥ (A *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
    _ = ((multiQuadMatrix p)ᵀ *ᵥ u) ⬝ᵥ (A *ᵥ v) := by rw [← Matrix.mulVec_transpose]
    _ = (multiQuadMatrix p *ᵥ u) ⬝ᵥ (A *ᵥ v) := by rw [multiQuadMatrix_transpose]
    _ = (A *ᵥ v) ⬝ᵥ (multiQuadMatrix p *ᵥ u) := dotProduct_comm _ _
    _ = (v ᵥ* Aᵀ) ⬝ᵥ (multiQuadMatrix p *ᵥ u) := by rw [← Matrix.vecMul_transpose]
    _ = v ⬝ᵥ (Aᵀ *ᵥ (multiQuadMatrix p *ᵥ u)) := (Matrix.dotProduct_mulVec _ _ _).symm

private lemma multiQuadMatrix_mul_axisSatPenalty_zero {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 1 ≤ N 0) {p : ∀ a : Fin (d + 1), Fin (N a) → ℝ} (hp0 : ∀ i, p 0 i ≠ 0) :
    multiQuadMatrix p * axisSatPenalty 1 p 0 =
      multiQuadMatrix (Function.update p 0 (fun _ ↦ 1)) * axisBoundaryAt N 0 ⟨0, by omega⟩ := by
  ext r c
  rw [multiQuadMatrix_def, multiQuadMatrix_def, Matrix.diagonal_mul, Matrix.diagonal_mul,
    axisSatPenalty_apply, axisBoundaryAt_apply]
  by_cases hrc : r = c
  · subst hrc
    have h0iff : ((Matrix.lexMultiIndexEquiv N).symm r 0).1 = 0 ↔
        (Matrix.lexMultiIndexEquiv N).symm r 0 = ⟨0, by omega⟩ := by
      rw [Fin.ext_iff]
    by_cases hr0 : ((Matrix.lexMultiIndexEquiv N).symm r 0).1 = 0
    · have hr0' : (Matrix.lexMultiIndexEquiv N).symm r 0 = ⟨0, by omega⟩ := h0iff.mp hr0
      simp only [true_and, hr0', ↓reduceIte, one_mul, mul_one]
      rw [multiQuadWeights_apply, multiQuadWeights_apply]
      conv_lhs => rw [Fin.prod_univ_succ]
      conv_rhs => rw [Fin.prod_univ_succ]
      rw [Function.update_self, one_mul]
      have hprod : (∏ x : Fin d,
          Function.update p 0 (fun _ ↦ 1) x.succ ((Matrix.lexMultiIndexEquiv N).symm r x.succ)) =
          ∏ x : Fin d, p x.succ ((Matrix.lexMultiIndexEquiv N).symm r x.succ) :=
        Finset.prod_congr rfl fun x _ ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero x)]
      rw [hprod, hr0', mul_comm (p 0 _), mul_assoc, mul_inv_cancel₀ (hp0 _), mul_one]
    · have hr0' : (Matrix.lexMultiIndexEquiv N).symm r 0 ≠ ⟨0, by omega⟩ :=
        fun h ↦ hr0 (h0iff.mpr h)
      simp [hr0, hr0']
  · simp [hrc]

private lemma sliceTimeLift_dotProduct_boundary {d : ℕ} {N : Fin (d + 1) → ℕ}
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (j t : Fin (N 0)) (u : Fin (totVol N) → ℝ) :
    sliceTimeLift N t ⬝ᵥ
        ((multiQuadMatrix (Function.update p 0 (fun _ ↦ 1)) * axisBoundaryAt N 0 j) *ᵥ u) =
      if t = j then spatialIntegrate p u j else 0 := by
  rw [← Matrix.mulVec_mulVec, dotProduct, multiQuadMatrix_def]
  simp_rw [Matrix.mulVec_diagonal]
  have hba : ∀ k : Fin (totVol N),
      (axisBoundaryAt N 0 j *ᵥ u) k =
        if (Matrix.lexMultiIndexEquiv N).symm k 0 = j then u k else 0 := fun k ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
    · simp [axisBoundaryAt_apply]
    · intro l _ hl; simp [axisBoundaryAt_apply, hl.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hw : ∀ k : Fin (totVol N),
      multiQuadWeights (Function.update p 0 (fun _ ↦ 1)) k =
        spatialWeights p (Matrix.lexMultiIndexEquiv (fun a : Fin d ↦ N a.succ)
          (fun a ↦ (Matrix.lexMultiIndexEquiv N).symm k a.succ)) := fun k ↦ by
    rw [multiQuadWeights_apply, Fin.prod_univ_succ, Function.update_self, one_mul,
      spatialWeights_def, multiQuadWeights_lex]
    exact Finset.prod_congr rfl fun a _ ↦ by rw [Function.update_of_ne (Fin.succ_ne_zero a)]
  by_cases htj : t = j
  · subst htj
    simp only [↓reduceIte]
    rw [spatialIntegrate_def, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sliceTimeLift_apply, hba k, hw k, spatialIntegrateMatrix_apply]
    split_ifs <;> ring
  · simp only [htj, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sliceTimeLift_apply, hba k]
    by_cases hk : (Matrix.lexMultiIndexEquiv N).symm k 0 = t
    · simp [hk, htj]
    · simp [hk]

private lemma temporal_bulk_sliceTimeLift {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN0 : 2 ≤ N 0) {p : ∀ a : Fin (d + 1), Fin (N a) → ℝ} (hp0 : ∀ i, p 0 i ≠ 0)
    {D₀ : Matrix (Fin (N 0)) (Fin (N 0)) ℝ}
    (hsbp0 : stiffnessMatrix (p 0) D₀ + (stiffnessMatrix (p 0) D₀)ᵀ = sbpBoundaryOp (N 0))
    (u : Fin (totVol N) → ℝ) (t : Fin (N 0)) :
    u ⬝ᵥ (multiQuadMatrix p *ᵥ (axisSatDiffLinear 1 p 0 D₀ *ᵥ sliceTimeLift N t)) =
      (if t = ⟨N 0 - 1, by omega⟩ then spatialIntegrate p u ⟨N 0 - 1, by omega⟩ else 0) -
        p 0 t * (D₀ *ᵥ spatialIntegrate p u) t := by
  have hmat : (axisSatDiffLinear 1 p 0 D₀)ᵀ * multiQuadMatrix p =
      multiQuadMatrix (Function.update p 0 (fun _ ↦ 1)) * axisBoundaryAt N 0 ⟨N 0 - 1, by omega⟩ -
        multiQuadMatrix p * axisDiffMatrix N 0 D₀ := by
    have hsat := transpose_axisSatDiffLinear_mul_multiQuadMatrix 0 hN0 hp0 hsbp0
    rw [axisSatDiffLinear_def, Matrix.mul_add, Matrix.mul_add,
      multiQuadMatrix_mul_axisSatPenalty_zero (by omega) hp0] at hsat
    have hsub := eq_sub_of_add_eq hsat
    rw [axisSatDiffLinear_def, hsub]; abel
  rw [dotProduct_multiQuadMatrix_mulVec, Matrix.mulVec_mulVec, hmat, Matrix.sub_mulVec,
    dotProduct_sub, sliceTimeLift_dotProduct_boundary, ← Matrix.mulVec_mulVec,
    dotProduct_sliceTimeLift_multiQuadMatrix, spatialIntegrate_axisDiffMatrix_zero]

private lemma sbp_last_row_eq_delta_diff {n : ℕ} (hn : 2 ≤ n) {p : Fin n → ℝ} (hp : ∀ i, p i ≠ 0)
    {D : Matrix (Fin n) (Fin n) ℝ}
    (hsbp : stiffnessMatrix p D + (stiffnessMatrix p D)ᵀ = sbpBoundaryOp n) (t : Fin n) :
    D ⟨n - 1, by omega⟩ t =
      (if t = ⟨n - 1, by omega⟩ then (p ⟨n - 1, by omega⟩)⁻¹ else 0) -
        p t * (D *ᵥ discreteDelta1D p ⟨n - 1, by omega⟩) t := by
  let jf : Fin n := ⟨n - 1, by omega⟩
  have hmul : ∀ s : Fin n, (D *ᵥ discreteDelta1D p jf) s = D s jf * (p jf)⁻¹ := fun s ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single jf]
    · simp [discreteDelta1D_apply]
    · intro k _ hk; simp [discreteDelta1D_apply, hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have h0 : p t * D t jf + p jf * D jf t = sbpBoundaryOp n t jf := by
    have he := congrFun (congrFun hsbp t) jf
    rwa [Matrix.add_apply, Matrix.transpose_apply, stiffnessMatrix_apply,
      stiffnessMatrix_apply] at he
  have hpf := hp jf
  split_ifs with htf
  · have htj : t = jf := htf
    rw [htj, sbpBoundaryOp_apply_last_last hn] at h0
    have hmul' : (p jf * D jf jf + p jf * D jf jf) * (p jf)⁻¹ = 1 * (p jf)⁻¹ :=
      congrArg (· * (p jf)⁻¹) h0
    have h1 : p jf * D jf jf * (p jf)⁻¹ = D jf jf := by
      rw [mul_comm (p jf), mul_assoc, mul_inv_cancel₀ hpf, mul_one]
    rw [add_mul, one_mul] at hmul'
    change D jf t = (p jf)⁻¹ - p t * (D *ᵥ discreteDelta1D p jf) t
    rw [hmul, htj]
    linarith [show p jf * (D jf jf * (p jf)⁻¹) = p jf * D jf jf * (p jf)⁻¹ by ring]
  · have htj : t ≠ jf := htf
    rw [sbpBoundaryOp_apply_of_ne hn htj] at h0
    have hmul' : (p t * D t jf + p jf * D jf t) * (p jf)⁻¹ = 0 * (p jf)⁻¹ :=
      congrArg (· * (p jf)⁻¹) h0
    rw [add_mul, zero_mul] at hmul'
    have h2 : p jf * D jf t * (p jf)⁻¹ = D jf t := by
      rw [mul_comm (p jf), mul_assoc, mul_inv_cancel₀ hpf, mul_one]
    change D jf t = 0 - p t * (D *ᵥ discreteDelta1D p jf) t
    rw [hmul]
    linarith [show p t * (D t jf * (p jf)⁻¹) = p t * D t jf * (p jf)⁻¹ by ring]

/-- **Discrete conservation law for `discreteModifiedNoetherCharge` on all rows `t.1 < N 0 - 1`**:
under temporal SBP, SAT regularization `σX 0 = 1`, spatial constant annihilation, and either
unregularized spatial `X`-derivatives or vanishing `0`-face spatial coordinate momenta, forward
and backward stationarity of `discreteIBVPLagrangeAction` in the physical limit imply
`(D 0 *ᵥ Q^L(δX)) t = 0` for every `t : Fin (N 0)` with `t.1 < N 0 - 1`
(`eq:NoetherChargeDiscrLagr`, line 770). -/
theorem discreteModifiedNoetherCharge_diff_init_zero {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (hN0 : 2 ≤ N 0)
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (hσ0 : σX 0 = 1)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (hp0 : ∀ i, p 0 i ≠ 0)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (hsbp0 : stiffnessMatrix (p 0) (D 0) + (stiffnessMatrix (p 0) (D 0))ᵀ = sbpBoundaryOp (N 0))
    (hD0_01 : D 0 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0)
    (hDs : ∀ b : Fin d, D b.succ *ᵥ (fun _ ↦ 1) = 0)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    {X₁ X₂ : Fin (d + 1) → Fin (totVol N) → ℝ} {φ₁ φ₂ : Fin (totVol N) → ℝ}
    (hphysX : X₁ = X₂) (hphysφ : φ₁ = φ₂)
    (hkap : ∀ (j : Fin d) (μ : Fin (d + 1)), c.kapX j μ = 0 ∧ c.kapTildeX j μ = 0)
    (hxi : ∀ (j : Fin d) (μ : Fin (d + 1)), c.xiX j μ = 0 ∧ c.xiTildeX j μ = 0)
    (hspat : ∀ (b : Fin d) (μ : Fin (d + 1)),
      σX b.succ = 0 ∨
        ∀ k : Fin (totVol N), ((Matrix.lexMultiIndexEquiv N).symm k b.succ).1 = 0 →
          discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ b.succ μ k = 0)
    (hstat₁ : ∀ (μ : Fin (d + 1)) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c
        (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁ X₂ φ₂) 0 0)
    (hstat₂ : ∀ (μ : Fin (d + 1)) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁
        (Function.update X₂ μ (fun k ↦ X₂ μ k + s * sliceTimeLift N t k)) φ₂) 0 0)
    (δX : Fin (d + 1) → ℝ) (t : Fin (N 0)) (ht : t.1 < N 0 - 1) :
    (D 0 *ᵥ discreteModifiedNoetherCharge (hN 0) G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ δX) t = 0 := by
  subst hphysX hphysφ
  have hcomp : ∀ μ : Fin (d + 1),
      (D 0 *ᵥ discreteModifiedNoetherChargeComp (hN 0) G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ μ) t =
        0 := by
    intro μ
    have hlamT : spatialWeights p ⬝ᵥ c.lamTildeX μ = 0 :=
      (discreteIBVPLagrange_initial_multipliers_zero hN hN0 G T V σX σφ p D hD0_01 X_bnd φ_bnd c
        rfl rfl μ (fun j ↦ hkap j μ) (fun j ↦ hxi j μ) (hstat₁ μ) (hstat₂ μ)).2
    have h2 := (hasDerivAt_discreteIBVPLagrangeAction_X₂_slice hN G T V σX σφ p D X_bnd φ_bnd c
      X₁ φ₁ X₁ φ₁ μ t (fun j ↦ hxi j μ)).unique (hstat₂ μ t)
    have hspat_sum :
        (∑ b : Fin d,
          discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ b.succ μ ⬝ᵥ
            (multiQuadMatrix p *ᵥ
              (axisSatDiffLinear (σX b.succ) p b.succ (D b.succ) *ᵥ sliceTimeLift N t))) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [dotProduct_multiQuadMatrix_mulVec]
      rcases hspat b μ with hσb | hface
      · rw [hσb]
        have hzero : axisSatDiffLinear 0 p b.succ (D b.succ) =
            axisDiffMatrix N b.succ (D b.succ) := by
          rw [axisSatDiffLinear_def]
          have hp0' : axisSatPenalty 0 p b.succ = 0 := by
            ext r col; simp [axisSatPenalty_apply]
          rw [hp0', add_zero]
        rw [hzero]
        exact dotProduct_sliceTimeLift_transpose_axisDiff_spatial N b (hDs b) t _
      · refine sliceTimeLift_dotProduct_transpose_axisSatDiffLinear_zero (σX b.succ) p b (hDs b) t
          fun k _ hk0 ↦ ?_
        rw [multiQuadMatrix_def, Matrix.mulVec_diagonal, hface k hk0, mul_zero]
    rw [Fin.sum_univ_succ, hspat_sum, add_zero, hσ0,
      temporal_bulk_sliceTimeLift hN0 hp0 hsbp0 _ t,
      sbp_last_row_eq_delta_diff hN0 hp0 hsbp0 t] at h2
    have htf : t ≠ ⟨N 0 - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [htf, ↓reduceIte, zero_sub, sub_zero] at h2
    rw [discreteModifiedNoetherChargeComp_def, hlamT, zero_smul, add_zero, Matrix.mulVec_add,
      Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hmul0 : p 0 t *
        ((D 0 *ᵥ spatialIntegrate p
            (discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ 0 μ)) t +
          (spatialWeights p ⬝ᵥ c.gamTildeX μ) *
            (D 0 *ᵥ discreteDelta1D (p 0) ⟨N 0 - 1, by omega⟩) t) = 0 := by
      linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (hp0 t)
  rw [discreteModifiedNoetherCharge_def, Matrix.mulVec_sum]
  simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_eq_zero fun μ _ ↦ by rw [hcomp μ, mul_zero]

/-- **Main Theorem of Section 3 (`discreteModifiedNoetherCharge_const_of_stationary`)**:
whenever the temporal SBP operator `D 0` has truncated kernel contained in constants (all vectors
annihilated on rows `t.1 < N 0 - 1` are constant), the discrete modified Noether charge
`discreteModifiedNoetherCharge` (`eq:NoetherChargeDiscrLagr`, line 770) is **identically constant**
across all time slices `t : Fin (N 0)` at every stationary point in the physical limit. -/
theorem discreteModifiedNoetherCharge_const_of_stationary {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (hN0 : 2 ≤ N 0)
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (hσ0 : σX 0 = 1)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (hp0 : ∀ i, p 0 i ≠ 0)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (hsbp0 : stiffnessMatrix (p 0) (D 0) + (stiffnessMatrix (p 0) (D 0))ᵀ = sbpBoundaryOp (N 0))
    (hD0_01 : D 0 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0)
    (hker : ∀ u : Fin (N 0) → ℝ,
      (∀ t : Fin (N 0), t.1 < N 0 - 1 → (D 0 *ᵥ u) t = 0) → ∀ t : Fin (N 0), u t = u ⟨0, by omega⟩)
    (hDs : ∀ b : Fin d, D b.succ *ᵥ (fun _ ↦ 1) = 0)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    {X₁ X₂ : Fin (d + 1) → Fin (totVol N) → ℝ} {φ₁ φ₂ : Fin (totVol N) → ℝ}
    (hphysX : X₁ = X₂) (hphysφ : φ₁ = φ₂)
    (hkap : ∀ (j : Fin d) (μ : Fin (d + 1)), c.kapX j μ = 0 ∧ c.kapTildeX j μ = 0)
    (hxi : ∀ (j : Fin d) (μ : Fin (d + 1)), c.xiX j μ = 0 ∧ c.xiTildeX j μ = 0)
    (hspat : ∀ (b : Fin d) (μ : Fin (d + 1)),
      σX b.succ = 0 ∨
        ∀ k : Fin (totVol N), ((Matrix.lexMultiIndexEquiv N).symm k b.succ).1 = 0 →
          discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ b.succ μ k = 0)
    (hstat₁ : ∀ (μ : Fin (d + 1)) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c
        (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁ X₂ φ₂) 0 0)
    (hstat₂ : ∀ (μ : Fin (d + 1)) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁
        (Function.update X₂ μ (fun k ↦ X₂ μ k + s * sliceTimeLift N t k)) φ₂) 0 0)
    (δX : Fin (d + 1) → ℝ) (t : Fin (N 0)) :
    discreteModifiedNoetherCharge (hN 0) G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ δX t =
      discreteModifiedNoetherCharge (hN 0) G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ δX
        ⟨0, by omega⟩ :=
  hker _ (discreteModifiedNoetherCharge_diff_init_zero hN hN0 G T V σX σφ hσ0 p hp0 D hsbp0
    hD0_01 hDs X_bnd φ_bnd c hphysX hphysφ hkap hxi hspat hstat₁ hstat₂ δX) t

/-- **Exact discrete Noether charge conservation for second-order `SBP121`** (`2 ≤ N 0`, `Δ ≠ 0`):
instantiates `discreteModifiedNoetherCharge_const_of_stationary` using `sbp121_sbp_eq`,
`sbp121Diff_zero_one_ne_zero`, and `eq_const_of_sbp121Diff_init_zero`. -/
theorem discreteModifiedNoetherCharge_const_sbp121 {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (hN0 : 2 ≤ N 0) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (hσ0 : σX 0 = 1)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (hp0 : p 0 = sbp121Weights Δ (N 0))
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ) (hD0 : D 0 = sbp121Diff Δ (N 0))
    (hDs : ∀ b : Fin d, D b.succ *ᵥ (fun _ ↦ 1) = 0)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    {X₁ X₂ : Fin (d + 1) → Fin (totVol N) → ℝ} {φ₁ φ₂ : Fin (totVol N) → ℝ}
    (hphysX : X₁ = X₂) (hphysφ : φ₁ = φ₂)
    (hkap : ∀ (j : Fin d) (μ : Fin (d + 1)), c.kapX j μ = 0 ∧ c.kapTildeX j μ = 0)
    (hxi : ∀ (j : Fin d) (μ : Fin (d + 1)), c.xiX j μ = 0 ∧ c.xiTildeX j μ = 0)
    (hspat : ∀ (b : Fin d) (μ : Fin (d + 1)),
      σX b.succ = 0 ∨
        ∀ k : Fin (totVol N), ((Matrix.lexMultiIndexEquiv N).symm k b.succ).1 = 0 →
          discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ b.succ μ k = 0)
    (hstat₁ : ∀ (μ : Fin (d + 1)) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c
        (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁ X₂ φ₂) 0 0)
    (hstat₂ : ∀ (μ : Fin (d + 1)) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁
        (Function.update X₂ μ (fun k ↦ X₂ μ k + s * sliceTimeLift N t k)) φ₂) 0 0)
    (δX : Fin (d + 1) → ℝ) (t : Fin (N 0)) :
    discreteModifiedNoetherCharge (hN 0) G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ δX t =
      discreteModifiedNoetherCharge (hN 0) G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ δX
        ⟨0, by omega⟩ := by
  have hp0_ne : ∀ i : Fin (N 0), p 0 i ≠ 0 := fun i ↦ by
    rw [hp0, sbp121Weights_apply]; split_ifs <;> simp [hΔ]
  have hsbp0 : stiffnessMatrix (p 0) (D 0) + (stiffnessMatrix (p 0) (D 0))ᵀ = sbpBoundaryOp (N 0) :=
    hp0 ▸ hD0 ▸ sbp121_sbp_eq Δ hN0 hΔ
  have hD0_01 : D 0 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 :=
    hD0 ▸ sbp121Diff_zero_one_ne_zero hΔ hN0
  have hker : ∀ u : Fin (N 0) → ℝ,
      (∀ s : Fin (N 0), s.1 < N 0 - 1 → (D 0 *ᵥ u) s = 0) →
        ∀ s : Fin (N 0), u s = u ⟨0, by omega⟩ := fun u hu ↦
    eq_const_of_sbp121Diff_init_zero hΔ hN0 (hD0 ▸ hu)
  exact discreteModifiedNoetherCharge_const_of_stationary hN hN0 G T V σX σφ hσ0 p hp0_ne D
    hsbp0 hD0_01 hker hDs X_bnd φ_bnd c hphysX hphysφ hkap hxi hspat hstat₁ hstat₂ δX t

/-- **Exact discrete Noether charge conservation for fourth-order `SBP242`** (`8 ≤ N 0`, `Δ ≠ 0`):
instantiates `discreteModifiedNoetherCharge_const_of_stationary` using `sbp242_sbp_eq`,
`sbp242Diff_zero_one_ne_zero`, and `eq_const_of_sbp242Diff_init_zero`. -/
theorem discreteModifiedNoetherCharge_const_sbp242 {d : ℕ} {N : Fin (d + 1) → ℕ}
    (hN : ∀ a, 1 ≤ N a) (hN0 : 8 ≤ N 0) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (hσ0 : σX 0 = 1)
    (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ) (hp0 : p 0 = sbp242Weights Δ (N 0))
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ) (hD0 : D 0 = sbp242Diff Δ (N 0))
    (hDs : ∀ b : Fin d, D b.succ *ᵥ (fun _ ↦ 1) = 0)
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ) (c : DiscreteIBVPConstraints N)
    {X₁ X₂ : Fin (d + 1) → Fin (totVol N) → ℝ} {φ₁ φ₂ : Fin (totVol N) → ℝ}
    (hphysX : X₁ = X₂) (hphysφ : φ₁ = φ₂)
    (hkap : ∀ (j : Fin d) (μ : Fin (d + 1)), c.kapX j μ = 0 ∧ c.kapTildeX j μ = 0)
    (hxi : ∀ (j : Fin d) (μ : Fin (d + 1)), c.xiX j μ = 0 ∧ c.xiTildeX j μ = 0)
    (hspat : ∀ (b : Fin d) (μ : Fin (d + 1)),
      σX b.succ = 0 ∨
        ∀ k : Fin (totVol N), ((Matrix.lexMultiIndexEquiv N).symm k b.succ).1 = 0 →
          discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X₁ φ₁ b.succ μ k = 0)
    (hstat₁ : ∀ (μ : Fin (d + 1)) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c
        (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁ X₂ φ₂) 0 0)
    (hstat₂ : ∀ (μ : Fin (d + 1)) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction hN G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁
        (Function.update X₂ μ (fun k ↦ X₂ μ k + s * sliceTimeLift N t k)) φ₂) 0 0)
    (δX : Fin (d + 1) → ℝ) (t : Fin (N 0)) :
    discreteModifiedNoetherCharge (hN 0) G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ δX t =
      discreteModifiedNoetherCharge (hN 0) G T V σX σφ p D X_bnd φ_bnd c X₁ φ₁ δX
        ⟨0, by omega⟩ := by
  have hp0_ne : ∀ i : Fin (N 0), p 0 i ≠ 0 := fun i ↦ by
    rw [hp0, sbp242Weights_apply]
    refine mul_ne_zero ?_ hΔ
    rcases min i.1 (N 0 - 1 - i.1) with _ | _ | _ | _ | k <;> norm_num
  have hsbp0 : stiffnessMatrix (p 0) (D 0) + (stiffnessMatrix (p 0) (D 0))ᵀ = sbpBoundaryOp (N 0) :=
    hp0 ▸ hD0 ▸ sbp242_sbp_eq Δ hN0 hΔ
  have hD0_01 : D 0 ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 :=
    hD0 ▸ sbp242Diff_zero_one_ne_zero hΔ hN0
  have hker : ∀ u : Fin (N 0) → ℝ,
      (∀ s : Fin (N 0), s.1 < N 0 - 1 → (D 0 *ᵥ u) s = 0) →
        ∀ s : Fin (N 0), u s = u ⟨0, by omega⟩ := fun u hu ↦
    eq_const_of_sbp242Diff_init_zero hΔ hN0 (hD0 ▸ hu)
  exact discreteModifiedNoetherCharge_const_of_stationary hN (by omega) G T V σX σφ hσ0 p hp0_ne D
    hsbp0 hD0_01 hker hDs X_bnd φ_bnd c hphysX hphysφ hkap hxi hspat hstat₁ hstat₂ δX t

private lemma axisSatDiffLinear_transpose_mulVec_multiQuadMatrix_interior {m : ℕ}
    {N : Fin m → ℕ} (σ₀ : ℝ) {p : ∀ a : Fin m, Fin (N a) → ℝ} (a : Fin m)
    {D : Matrix (Fin (N a)) (Fin (N a)) ℝ}
    (hsbp : stiffnessMatrix (p a) D + (stiffnessMatrix (p a) D)ᵀ = sbpBoundaryOp (N a))
    (hp : ∀ i, p a i ≠ 0) (u : Fin (totVol N) → ℝ) {k : Fin (totVol N)}
    (hk0 : 0 < ((Matrix.lexMultiIndexEquiv N).symm k a).1)
    (hkN : ((Matrix.lexMultiIndexEquiv N).symm k a).1 < N a - 1) :
    ((axisSatDiffLinear σ₀ p a D)ᵀ *ᵥ (multiQuadMatrix p *ᵥ u)) k =
      -(multiQuadWeights p k * (axisDiffMatrix N a D *ᵥ u) k) := by
  have hNa : 2 ≤ N a := by omega
  have hmat := eq_sub_of_add_eq
    (transpose_axisSatDiffLinear_mul_multiQuadMatrix_add σ₀ a hNa hp hsbp)
  rw [Matrix.mulVec_mulVec, hmat, Matrix.sub_mulVec, Pi.sub_apply]
  have hne0 : (Matrix.lexMultiIndexEquiv N).symm k a ≠ ⟨0, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hneN : (Matrix.lexMultiIndexEquiv N).symm k a ≠ ⟨N a - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  have hbnd : ∀ j : Fin (N a), (Matrix.lexMultiIndexEquiv N).symm k a ≠ j →
      ∀ v : Fin (totVol N) → ℝ,
        ((multiQuadMatrix (Function.update p a (fun _ ↦ 1)) * axisBoundaryAt N a j) *ᵥ v) k =
          0 := fun j hj v ↦ by
    rw [← Matrix.mulVec_mulVec, multiQuadMatrix_def, Matrix.mulVec_diagonal,
      Matrix.mulVec, dotProduct]
    have hsum : (∑ c : Fin (totVol N), axisBoundaryAt N a j k c * v c) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        rw [axisBoundaryAt_apply]
        by_cases hkc : k = c
        · subst hkc; simp [hj]
        · simp [hkc]
    rw [hsum, mul_zero]
  have hfirst : ((multiQuadMatrix (Function.update p a (fun _ ↦ 1)) *
      (axisBoundaryAt N a ⟨N a - 1, by omega⟩ +
        (2 * σ₀ - 1) • axisBoundaryAt N a ⟨0, by omega⟩)) *ᵥ u) k = 0 := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, hbnd _ hneN, hbnd _ hne0, mul_zero, add_zero]
  have hpen : (axisSatPenalty σ₀ p a *ᵥ u) k = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [axisSatPenalty_apply]
    by_cases hkc : k = c
    · subst hkc; simp [Nat.ne_of_gt hk0]
    · simp [hkc]
  rw [hfirst, zero_sub, ← Matrix.mulVec_mulVec, multiQuadMatrix_def, Matrix.mulVec_diagonal,
    axisSatDiffLinear_def, Matrix.add_mulVec, Pi.add_apply, hpen, add_zero]

/-- **Discrete Noether current divergence conservation (`eq:NoetherCurDiscr`, line 744)**:
at any strictly interior grid node `k` (`0 < idx a < N a - 1` along every axis `a`), if all 1D
quadrature weights are nonzero, each `(p a, D a)` satisfies the SBP identity, and
`discreteBVPAction` is stationary under nodal variations `Pi.single k (1 : ℝ)` for every
coordinate `μ`, then the discrete divergence of `discreteNoetherCurrent` vanishes at `k`:
`∑ a, (axisDiffMatrix N a (D a) *ᵥ discreteNoetherCurrent ... δX a) k = 0`. -/
theorem discreteNoetherCurrent_div_eq_zero {d : ℕ} {N : Fin (d + 1) → ℕ}
    (G : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (T : ℝ) (V : ℝ → ℝ)
    (σX σφ : Fin (d + 1) → ℝ) (p : ∀ a : Fin (d + 1), Fin (N a) → ℝ)
    (hp : ∀ (a : Fin (d + 1)) (i : Fin (N a)), p a i ≠ 0)
    (D : ∀ a : Fin (d + 1), Matrix (Fin (N a)) (Fin (N a)) ℝ)
    (hsbp : ∀ a : Fin (d + 1),
      stiffnessMatrix (p a) (D a) + (stiffnessMatrix (p a) (D a))ᵀ = sbpBoundaryOp (N a))
    (X_bnd : Fin (d + 1) → Fin (d + 1) → Fin (totVol N) → ℝ)
    (φ_bnd : Fin (d + 1) → Fin (totVol N) → ℝ)
    (X : Fin (d + 1) → Fin (totVol N) → ℝ) (φ : Fin (totVol N) → ℝ)
    (k : Fin (totVol N))
    (hk : ∀ a : Fin (d + 1),
      0 < ((Matrix.lexMultiIndexEquiv N).symm k a).1 ∧
        ((Matrix.lexMultiIndexEquiv N).symm k a).1 < N a - 1)
    (hstat : ∀ μ : Fin (d + 1), HasDerivAt
      (fun s ↦ discreteBVPAction G T V σX σφ p D X_bnd φ_bnd
        (Function.update X μ (fun j ↦ X μ j + s * (Pi.single k (1 : ℝ) : Fin (totVol N) → ℝ) j))
        φ) 0 0)
    (δX : Fin (d + 1) → ℝ) :
    ∑ a : Fin (d + 1),
      (axisDiffMatrix N a (D a) *ᵥ
        discreteNoetherCurrent G T V σX σφ p D X_bnd φ_bnd X φ δX a) k = 0 := by
  have hcomp : ∀ μ : Fin (d + 1),
      ∑ a : Fin (d + 1),
        (axisDiffMatrix N a (D a) *ᵥ
          discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ) k = 0 := by
    intro μ
    have h0 := (hasDerivAt_discreteBVPAction_X_comp G T V σX σφ p D X_bnd φ_bnd X φ μ
      (Pi.single k (1 : ℝ) : Fin (totVol N) → ℝ)).unique (hstat μ)
    have hterm : ∀ a : Fin (d + 1),
        discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ ⬝ᵥ
            (multiQuadMatrix p *ᵥ
              (axisSatDiffLinear (σX a) p a (D a) *ᵥ (Pi.single k (1 : ℝ) : Fin (totVol N) → ℝ))) =
          -(multiQuadWeights p k *
            (axisDiffMatrix N a (D a) *ᵥ
              discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ) k) := by
      intro a
      rw [dotProduct_multiQuadMatrix_mulVec, dotProduct_comm, dotProduct_single, mul_one]
      exact axisSatDiffLinear_transpose_mulVec_multiQuadMatrix_interior (σX a) a (hsbp a) (hp a) _
        (hk a).1 (hk a).2
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.mul_sum, neg_eq_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (multiQuadWeights_ne_zero hp k)
  have hlin : ∀ a : Fin (d + 1),
      (axisDiffMatrix N a (D a) *ᵥ
          discreteNoetherCurrent G T V σX σφ p D X_bnd φ_bnd X φ δX a) k =
        ∑ μ : Fin (d + 1), δX μ *
          (axisDiffMatrix N a (D a) *ᵥ
            discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ) k := by
    intro a
    have hvec : discreteNoetherCurrent G T V σX σφ p D X_bnd φ_bnd X φ δX a =
        ∑ μ : Fin (d + 1),
          δX μ • discreteBVPMomentumX G T V σX σφ p D X_bnd φ_bnd X φ a μ := by
      ext j
      simp [discreteNoetherCurrent_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [hvec, Matrix.mulVec_sum]
    simp [Finset.sum_apply, Matrix.mulVec_smul]
  simp_rw [hlin]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun μ _ ↦ by rw [← Finset.mul_sum, hcomp μ, mul_zero]

private lemma axisSatOp_eq_axisDiffMatrix_of_face {m : ℕ} {N : Fin m → ℕ} (σ₀ : ℝ)
    (p : ∀ a : Fin m, Fin (N a) → ℝ) (a : Fin m) (D : Matrix (Fin (N a)) (Fin (N a)) ℝ)
    {fBnd f : Fin (totVol N) → ℝ}
    (hface : σ₀ = 0 ∨
      ∀ k : Fin (totVol N), ((Matrix.lexMultiIndexEquiv N).symm k a).1 = 0 → f k = fBnd k) :
    axisSatOp σ₀ p a D fBnd f = axisDiffMatrix N a D *ᵥ f := by
  rw [axisSatOp_eq_add]
  have hpen : axisSatPenalty σ₀ p a *ᵥ (f - fBnd) = 0 := by
    ext r; rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [axisSatPenalty_apply]
    split_ifs with hrc
    · rcases hface with rfl | h
      · simp
      · rw [← hrc.1, Pi.sub_apply, h r hrc.2, sub_self, mul_zero]
    · rw [zero_mul]
  rw [hpen, add_zero]

private lemma novelSquaredBVPJDeriv_witness (φv α : ℝ) (a μ : Fin 2) :
    novelSquaredBVPJDeriv (minkowskiMetric 1 1) 1 (fun _ ↦ 0) (mat2 (5 / 2) 0 0 1) φv ![0, α]
        (Matrix.single μ a 1) =
      match a, μ with
      | 0, 0 => (5 / 2) * (1 + α ^ 2)
      | 1, 1 => 25 / 4
      | _, _ => 0 := by
  rw [novelSquaredBVPJDeriv_apply_of_isSymm (minkowskiMetric_isSymm 1 1)]
  have hg : inducedMetric (minkowskiMetric 1 1) (mat2 (5 / 2) 0 0 1) =
      mat2 (25 / 4) 0 0 (-1) := by
    rw [inducedMetric_1p1_apply]; ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hadj1 : (mat2 (25 / 4) 0 0 (-1)).adjugate = mat2 (-1) 0 0 (25 / 4) := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hadj2 : (mat2 (25 / 4) 0 0 (-1) + Matrix.vecMulVec ![0, α] ![0, α]).adjugate =
      mat2 (α ^ 2 - 1) 0 0 (25 / 4) := by
    rw [Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  rw [hg, hadj1, hadj2]
  have hM : (((0 / 1 - 1 : ℝ) • mat2 (-1) 0 0 (25 / 4) +
      (1 / 1 : ℝ) • (mat2 (α ^ 2 - 1) 0 0 (25 / 4) - mat2 (-1) 0 0 (25 / 4))) *
      (mat2 (5 / 2) 0 0 1)ᵀ * minkowskiMetric 1 1) =
      mat2 ((5 / 2) * (1 + α ^ 2)) 0 0 (25 / 4) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, minkowskiMetric_apply]; ring
  rw [hM]
  fin_cases a <;> fin_cases μ <;>
    simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

private def mk2DFac (f₀ : Fin 4 → ℝ) (f₁ : Fin 3 → ℝ) :
    ∀ a : Fin 2, Fin (![4, 3] a) → ℝ := fun a ↦
  match a with
  | ⟨0, _⟩ => f₀
  | ⟨1, _⟩ => f₁

@[simp]
private lemma mk2DFac_zero (f₀ : Fin 4 → ℝ) (f₁ : Fin 3 → ℝ) : mk2DFac f₀ f₁ 0 = f₀ := rfl

@[simp]
private lemma mk2DFac_one (f₀ : Fin 4 → ℝ) (f₁ : Fin 3 → ℝ) : mk2DFac f₀ f₁ 1 = f₁ := rfl

private lemma iteratedSemiTensorVec_mk2DFac (f₀ : Fin 4 → ℝ) (f₁ : Fin 3 → ℝ)
    (k : Fin (totVol ![4, 3])) :
    Matrix.iteratedSemiTensorVec (mk2DFac f₀ f₁) k =
      f₀ ((Matrix.lexMultiIndexEquiv ![4, 3]).symm k 0) *
        f₁ ((Matrix.lexMultiIndexEquiv ![4, 3]).symm k 1) := by
  rw [Matrix.iteratedSemiTensorVec_apply, Fin.prod_univ_two]; rfl

private lemma sbp121_4x3_axisDiff_0 (f₀ g₀ : Fin 4 → ℝ) (f₁ : Fin 3 → ℝ)
    (h : sbp121Diff 1 4 *ᵥ f₀ = g₀) :
    axisDiffMatrix ![4, 3] 0 (sbp121Diff 1 4) *ᵥ Matrix.iteratedSemiTensorVec (mk2DFac f₀ f₁) =
      Matrix.iteratedSemiTensorVec (mk2DFac g₀ f₁) := by
  refine (axisDiffMatrix_mulVec_iteratedSemiTensorVec (N := ![4, 3]) 0
    (sbp121Diff 1 4) (mk2DFac f₀ f₁)).trans ?_
  congr 1; funext a; fin_cases a
  · exact h
  · rfl

private lemma sbp121_4x3_axisDiff_1 (f₀ : Fin 4 → ℝ) (f₁ g₁ : Fin 3 → ℝ)
    (h : sbp121Diff 1 3 *ᵥ f₁ = g₁) :
    axisDiffMatrix ![4, 3] 1 (sbp121Diff 1 3) *ᵥ Matrix.iteratedSemiTensorVec (mk2DFac f₀ f₁) =
      Matrix.iteratedSemiTensorVec (mk2DFac f₀ g₁) := by
  refine (axisDiffMatrix_mulVec_iteratedSemiTensorVec (N := ![4, 3]) 1
    (sbp121Diff 1 3) (mk2DFac f₀ f₁)).trans ?_
  congr 1; funext a; fin_cases a
  · rfl
  · exact h

/-- **Non-degenerate `4 × 3` `SBP121` joint witness**: exercises both main theorems
`discreteModifiedNoetherCharge_const_sbp121` and `discreteNoetherCurrent_div_eq_zero` on an
explicit `4 × 3` grid (`N := ![4, 3]`, `G := minkowskiMetric 1 1`, `X₁ 0 = (5/2) τ`, `X₁ 1 = σ`,
`φ₁ = ![0, 1, 0] σ`, `c.gamX 0 = -![5, 5/2, 5]`), verifying all stationarity hypotheses jointly
with conserved nonzero charge `Q = 15 / 2` and vanishing interior current divergence at
`k11 := lexMultiIndexEquiv N (gridIndex2D 4 3 1 1)`. -/
theorem discreteModifiedNoetherCharge_sbp121_witness :
    let N : Fin 2 → ℕ := ![4, 3]
    let G := minkowskiMetric 1 1
    let σX : Fin 2 → ℝ := ![1, 0]
    let σφ : Fin 2 → ℝ := ![1, 1]
    let p : ∀ a : Fin 2, Fin (N a) → ℝ := fun a ↦ match a with
      | ⟨0, _⟩ => sbp121Weights 1 4 | ⟨1, _⟩ => sbp121Weights 1 3
    let D : ∀ a : Fin 2, Matrix (Fin (N a)) (Fin (N a)) ℝ := fun a ↦ match a with
      | ⟨0, _⟩ => sbp121Diff 1 4 | ⟨1, _⟩ => sbp121Diff 1 3
    let X₁ : Fin 2 → Fin (totVol N) → ℝ := fun μ k ↦ match μ with
      | ⟨0, _⟩ => (5 / 2 : ℝ) * (((Matrix.lexMultiIndexEquiv N).symm k 0).1 : ℝ)
      | ⟨1, _⟩ => (((Matrix.lexMultiIndexEquiv N).symm k 1).1 : ℝ)
    let φ₁ : Fin (totVol N) → ℝ := fun k ↦
      (![0, 1, 0] : Fin 3 → ℝ) ((Matrix.lexMultiIndexEquiv N).symm k 1)
    let X_bnd : Fin 2 → Fin 2 → Fin (totVol N) → ℝ := fun a μ ↦
      if a = 0 ∧ μ = 1 then X₁ 1 else 0
    let φ_bnd : Fin 2 → Fin (totVol N) → ℝ := fun a ↦ if a = 0 then φ₁ else 0
    let gamX0 : Fin (totVol (fun a : Fin 1 ↦ N a.succ)) → ℝ := fun s ↦
      -((![5, 5 / 2, 5] : Fin 3 → ℝ)
        ((Matrix.lexMultiIndexEquiv (fun a : Fin 1 ↦ N a.succ)).symm s 0))
    let c : DiscreteIBVPConstraints N :=
      { X_IC := fun μ s ↦ if μ = 0 then 0 else
          (((Matrix.lexMultiIndexEquiv (fun a : Fin 1 ↦ N a.succ)).symm s 0).1 : ℝ)
        X_dot_IC := fun μ _ ↦ if μ = 0 then 5 / 2 else 0
        φ_IC := fun s ↦ (![0, 1, 0] : Fin 3 → ℝ)
          ((Matrix.lexMultiIndexEquiv (fun a : Fin 1 ↦ N a.succ)).symm s 0)
        φ_dot_IC := 0, lamX := 0, lamTildeX := 0, lamPhi := 0, lamTildePhi := 0
        gamX := fun μ ↦ if μ = 0 then gamX0 else 0
        gamTildeX := 0, gamPhi := 0, gamTildePhi := 0
        X_sBCL := 0, X_sBCR := 0, φ_sBCL := 0, φ_sBCR := 0
        kapX := 0, kapTildeX := 0, xiX := 0, xiTildeX := 0
        kapPhi := 0, kapTildePhi := 0, xiPhi := 0, xiTildePhi := 0 }
    let k00 := Matrix.lexMultiIndexEquiv N (gridIndex2D 4 3 0 0)
    let k10 := Matrix.lexMultiIndexEquiv N (gridIndex2D 4 3 1 0)
    let k01 := Matrix.lexMultiIndexEquiv N (gridIndex2D 4 3 0 1)
    let k11 := Matrix.lexMultiIndexEquiv N (gridIndex2D 4 3 1 1)
    X₁ 0 k00 ≠ X₁ 0 k10 ∧ X₁ 1 k00 ≠ X₁ 1 k01 ∧ φ₁ k01 ≠ 0 ∧
      (∀ (μ : Fin 2) (t : Fin (N 0)), HasDerivAt
        (fun s ↦ discreteIBVPLagrangeAction (by decide) G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd
          c (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁ X₁ φ₁)
        0 0) ∧
      (∀ (μ : Fin 2) (t : Fin (N 0)), HasDerivAt
        (fun s ↦ discreteIBVPLagrangeAction (by decide) G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd
          c X₁ φ₁ (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁)
        0 0) ∧
      (∀ t : Fin 4, discreteModifiedNoetherCharge (by decide) G 1 (fun _ ↦ 0) σX σφ p D X_bnd
        φ_bnd c X₁ φ₁ ![1, 0] t = 15 / 2) ∧
      (∑ a : Fin 2, (axisDiffMatrix N a (D a) *ᵥ
        discreteNoetherCurrent G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ ![1, 0] a) k11 = 0) := by
  intro N G σX σφ p D X₁ φ₁ X_bnd φ_bnd gamX0 c k00 k10 k01 k11
  have hp0 : ∀ i, p 0 i ≠ 0 := fun i ↦ (sbp121Weights_pos one_pos 4 i).ne'
  have hp : ∀ (a : Fin 2) (i : Fin (N a)), p a i ≠ 0 := fun a ↦ by
    fin_cases a
    · exact hp0
    · intro i; exact (sbp121Weights_pos one_pos 3 i).ne'
  have hsbp : ∀ a : Fin 2,
      stiffnessMatrix (p a) (D a) + (stiffnessMatrix (p a) (D a))ᵀ =
        sbpBoundaryOp (N a) := fun a ↦ by
    fin_cases a
    · exact sbp121_sbp_eq 1 (by decide) one_ne_zero
    · exact sbp121_sbp_eq 1 (by decide) one_ne_zero
  have hD0_one4 : sbp121Diff 1 4 *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    sbp121Diff_mulVec_one 1 (by decide)
  have hD1_one3 : sbp121Diff 1 3 *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
    sbp121Diff_mulVec_one 1 (by decide)
  have hD0_one : D 0 *ᵥ (fun _ ↦ 1) = 0 := hD0_one4
  have hD1_one : D 1 *ᵥ (fun _ ↦ 1) = 0 := hD1_one3
  have hX0_tens : X₁ 0 =
      Matrix.iteratedSemiTensorVec (mk2DFac ((5 / 2 : ℝ) • uniformGridStep 0 1 4) (fun _ ↦ 1)) := by
    ext k; rw [iteratedSemiTensorVec_mk2DFac]
    have h0 : ∀ i : Fin 4, ((5 / 2 : ℝ) • uniformGridStep 0 1 4) i = (5 / 2 : ℝ) * (i.1 : ℝ) := by
      intro i; rw [Pi.smul_apply, smul_eq_mul, uniformGridStep_apply]; ring
    exact ((congrArg (· * 1) (h0 _)).trans (mul_one _)).symm.trans (by rfl)
  have hX1_tens : X₁ 1 =
      Matrix.iteratedSemiTensorVec (mk2DFac (fun _ ↦ 1) (uniformGridStep 0 1 3)) := by
    ext k; rw [iteratedSemiTensorVec_mk2DFac]
    have h1 : ∀ j : Fin 3, uniformGridStep 0 1 3 j = (j.1 : ℝ) := fun j ↦ by
      rw [uniformGridStep_apply]; ring
    exact ((congrArg (1 * ·) (h1 _)).trans (one_mul _)).symm.trans (by rfl)
  have hφ_tens : φ₁ = Matrix.iteratedSemiTensorVec (mk2DFac (fun _ ↦ 1) ![0, 1, 0]) := by
    ext k
    change (![0, 1, 0] : Fin 3 → ℝ) ((Matrix.lexMultiIndexEquiv ![4, 3]).symm k 1) = _
    rw [iteratedSemiTensorVec_mk2DFac, one_mul]
  have hdu0 : sbp121Diff 1 4 *ᵥ ((5 / 2 : ℝ) • uniformGridStep 0 1 4) = fun _ ↦ 5 / 2 := by
    rw [Matrix.mulVec_smul, sbp121Diff_mulVec_uniformGridStep 0 1 (by decide) one_ne_zero]
    ext i; simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  have hdu1 : sbp121Diff 1 3 *ᵥ uniformGridStep 0 1 3 = fun _ ↦ 1 :=
    sbp121Diff_mulVec_uniformGridStep 0 1 (by decide) one_ne_zero
  have hc00 : discreteCoordDeriv σX p D X_bnd X₁ 0 0 = fun _ ↦ 5 / 2 := by
    rw [discreteCoordDeriv_def, axisSatOp_eq_axisDiffMatrix_of_face _ _ _ _ (Or.inr fun k hk ↦ by
        dsimp only [X₁, X_bnd]; simp [hk]), hX0_tens]
    refine (sbp121_4x3_axisDiff_0 _ _ _ hdu0).trans ?_
    ext k; rw [iteratedSemiTensorVec_mk2DFac]; norm_num
  have hc01 : discreteCoordDeriv σX p D X_bnd X₁ 0 1 = 0 := by
    rw [discreteCoordDeriv_def, axisSatOp_eq_axisDiffMatrix_of_face _ _ _ _ (Or.inr fun _ _ ↦ by
        dsimp only [X_bnd]; simp), hX1_tens]
    refine (sbp121_4x3_axisDiff_0 _ _ _ hD0_one4).trans ?_
    ext k; rw [iteratedSemiTensorVec_mk2DFac]; exact zero_mul _
  have hc10 : discreteCoordDeriv σX p D X_bnd X₁ 1 0 = 0 := by
    rw [discreteCoordDeriv_def, axisSatOp_eq_axisDiffMatrix_of_face _ _ _ _
        (Or.inl (by simp only [σX, Matrix.cons_val_one, Matrix.cons_val_zero])), hX0_tens]
    refine (sbp121_4x3_axisDiff_1 _ _ _ hD1_one3).trans ?_
    ext k; rw [iteratedSemiTensorVec_mk2DFac]; exact mul_zero _
  have hc11 : discreteCoordDeriv σX p D X_bnd X₁ 1 1 = fun _ ↦ 1 := by
    rw [discreteCoordDeriv_def, axisSatOp_eq_axisDiffMatrix_of_face _ _ _ _
        (Or.inl (by simp only [σX, Matrix.cons_val_one, Matrix.cons_val_zero])), hX1_tens]
    refine (sbp121_4x3_axisDiff_1 _ _ _ hdu1).trans ?_
    ext k; rw [iteratedSemiTensorVec_mk2DFac]; norm_num
  have hJ : ∀ k : Fin (totVol N),
      discreteJacobian σX p D X_bnd X₁ k = mat2 (5 / 2) 0 0 1 := fun k ↦ by
    ext μ a
    rw [discreteJacobian_apply]
    fin_cases μ <;> fin_cases a <;> dsimp
    · exact congrFun hc00 k
    · exact congrFun hc10 k
    · exact congrFun hc01 k
    · exact congrFun hc11 k
  have hDs_φ_1d : sbp121Diff 1 3 *ᵥ (![0, 1, 0] : Fin 3 → ℝ) = ![1, 0, -1] := by
    ext j; fin_cases j <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sbp121Diff_apply, Fin.isValue,
        Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hdφ : ∀ k : Fin (totVol N),
      (fun b ↦ discreteFieldDeriv σφ p D φ_bnd φ₁ b k) =
        ![0, (![1, 0, -1] : Fin 3 → ℝ) ((Matrix.lexMultiIndexEquiv N).symm k 1)] := fun k ↦ by
    have hf0 : discreteFieldDeriv σφ p D φ_bnd φ₁ 0 = 0 := by
      rw [discreteFieldDeriv_def, axisSatOp_eq_axisDiffMatrix_of_face _ _ _ _ (Or.inr fun _ _ ↦ by
          dsimp only [φ_bnd]; simp), hφ_tens]
      refine (sbp121_4x3_axisDiff_0 _ _ _ hD0_one4).trans ?_
      ext j; rw [iteratedSemiTensorVec_mk2DFac]; exact zero_mul _
    have hf1 : discreteFieldDeriv σφ p D φ_bnd φ₁ 1 =
        Matrix.iteratedSemiTensorVec (mk2DFac (fun _ ↦ 1) ![1, 0, -1]) := by
      rw [discreteFieldDeriv_def, axisSatOp_eq_axisDiffMatrix_of_face _ _ _ _ (Or.inr fun r hr ↦ by
          have h0 : ∀ j : Fin 3, j.1 = 0 → (![0, 1, 0] : Fin 3 → ℝ) j = 0 := fun j hj ↦ by
            fin_cases j <;> simp_all
          exact h0 _ hr), hφ_tens]
      exact sbp121_4x3_axisDiff_1 _ _ _ hDs_φ_1d
    ext b; fin_cases b <;> dsimp
    · exact congrFun hf0 k
    · rw [hf1, iteratedSemiTensorVec_mk2DFac, one_mul]
  have hmom00 : discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ 0 0 =
      Matrix.iteratedSemiTensorVec (mk2DFac (fun _ ↦ 1) ![5, 5 / 2, 5]) := by
    ext k
    rw [discreteBVPMomentumX_def, hJ k, hdφ k, novelSquaredBVPJDeriv_witness]
    refine Eq.trans ?_ (iteratedSemiTensorVec_mk2DFac (fun _ ↦ 1) ![5, 5 / 2, 5] k).symm
    have hpt : ∀ j : Fin 3,
        (5 / 2 : ℝ) * (1 + (![1, 0, -1] : Fin 3 → ℝ) j ^ 2) =
          (![5, 5 / 2, 5] : Fin 3 → ℝ) j := fun j ↦ by
      fin_cases j <;> norm_num
    change (5 / 2 : ℝ) *
        (1 + (![1, 0, -1] : Fin 3 → ℝ) ((Matrix.lexMultiIndexEquiv ![4, 3]).symm k 1) ^ 2) = _
    rw [one_mul]
    exact hpt _
  have hmom01 : discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ 0 1 = 0 := by
    ext k; rw [discreteBVPMomentumX_def, hJ k, hdφ k, novelSquaredBVPJDeriv_witness]; rfl
  have hmom10 : discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ 1 0 = 0 := by
    ext k; rw [discreteBVPMomentumX_def, hJ k, hdφ k, novelSquaredBVPJDeriv_witness]; rfl
  have hmom11 : discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ 1 1 =
      fun _ ↦ 25 / 4 := by
    ext k; rw [discreteBVPMomentumX_def, hJ k, hdφ k, novelSquaredBVPJDeriv_witness]; rfl
  let hNsucc : ∀ a : Fin 1, N a.succ = 3 := fun a ↦ by fin_cases a; rfl
  let e1 : Fin 3 ≃ (∀ a : Fin 1, Fin (N a.succ)) :=
    { toFun := fun j a ↦ Fin.cast (hNsucc a).symm j
      invFun := fun idx ↦ Fin.cast (hNsucc 0) (idx 0)
      left_inv := fun j ↦ by simp
      right_inv := fun idx ↦ funext fun a ↦ by fin_cases a; simp }
  have hsi00 : spatialIntegrate p (discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd
      X₁ φ₁ 0 0) = fun _ ↦ 15 / 2 := by
    ext t; rw [spatialIntegrate_apply, ← Equiv.sum_comp e1, hmom00]
    have hterm : ∀ j : Fin 3,
        (∏ a : Fin 1, p a.succ (e1 j a)) *
            Matrix.iteratedSemiTensorVec (mk2DFac (fun _ ↦ 1) ![5, 5 / 2, 5])
              (Matrix.lexMultiIndexEquiv N (Fin.cons t (e1 j))) =
          sbp121Weights 1 3 j * (![5, 5 / 2, 5] : Fin 3 → ℝ) j := fun j ↦ by
      rw [Fin.prod_univ_one]
      have hid : Matrix.iteratedSemiTensorVec (mk2DFac (fun _ ↦ 1) ![5, 5 / 2, 5])
          (Matrix.lexMultiIndexEquiv N (Fin.cons t (e1 j))) = (![5, 5 / 2, 5] : Fin 3 → ℝ) j := by
        rw [iteratedSemiTensorVec_mk2DFac]
        have hsym : (Matrix.lexMultiIndexEquiv ![4, 3]).symm
            (Matrix.lexMultiIndexEquiv N (Fin.cons t (e1 j))) = Fin.cons t (e1 j) :=
          Equiv.symm_apply_apply _ _
        have harg : (Matrix.lexMultiIndexEquiv ![4, 3]).symm
            (Matrix.lexMultiIndexEquiv N (Fin.cons t (e1 j))) 1 =
            (Fin.cons t (e1 j) : ∀ a : Fin 2, Fin (![4, 3] a)) 1 :=
          congrFun hsym 1
        rw [harg, one_mul]; fin_cases j <;> rfl
      rw [hid]; rfl
    simp_rw [hterm, Fin.sum_univ_three, sbp121Weights_apply]; norm_num
  have hgam0 : spatialWeights p ⬝ᵥ c.gamX 0 = -(15 / 2) := by
    let e_sp : Fin 3 ≃ Fin (totVol (fun a : Fin 1 ↦ N a.succ)) :=
      { toFun := fun j ↦ Matrix.lexMultiIndexEquiv (fun a : Fin 1 ↦ N a.succ) (e1 j)
        invFun := fun s ↦ e1.symm ((Matrix.lexMultiIndexEquiv (fun a : Fin 1 ↦ N a.succ)).symm s)
        left_inv := fun j ↦ by simp
        right_inv := fun s ↦ by simp }
    rw [dotProduct, ← Equiv.sum_comp e_sp, Fin.sum_univ_three]
    have hg : ∀ j : Fin 3, spatialWeights p (e_sp j) * (c.gamX 0) (e_sp j) =
        sbp121Weights 1 3 j * -((![5, 5 / 2, 5] : Fin 3 → ℝ) j) := fun j ↦ by
      have harg : (Matrix.lexMultiIndexEquiv (fun a : Fin 1 ↦ N a.succ)).symm (e_sp j) = e1 j :=
        Equiv.symm_apply_apply _ _
      have hc0 : (c.gamX 0) (e_sp j) = -(![5, 5 / 2, 5] : Fin 3 → ℝ) j := by
        have h1 : gamX0 (e_sp j) = -((![5, 5 / 2, 5] : Fin 3 → ℝ) (e1 j 0)) :=
          congrArg (fun idx ↦ -((![5, 5 / 2, 5] : Fin 3 → ℝ) (idx 0))) harg
        have h2 : (c.gamX 0) (e_sp j) = gamX0 (e_sp j) := rfl
        rw [h2, h1]; fin_cases j <;> rfl
      have hsp0 : spatialWeights p (e_sp j) = sbp121Weights 1 3 j := by
        rw [spatialWeights_apply, harg, Fin.prod_univ_one]; fin_cases j <;> rfl
      rw [hc0, hsp0]
    simp_rw [hg, sbp121Weights_apply]; norm_num
  have hD0_si : D 0 *ᵥ spatialIntegrate p (discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D
      X_bnd φ_bnd X₁ φ₁ 0 0) = 0 := by
    rw [hsi00, show (fun _ : Fin (N 0) ↦ (15 / 2 : ℝ)) = (15 / 2 : ℝ) • fun _ ↦ 1 by
        ext; simp,
      Matrix.mulVec_smul, hD0_one, smul_zero]
  have hstat₁ : ∀ (μ : Fin 2) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction (by decide) G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd c
        (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁ X₁ φ₁) 0 0 := by
    intro μ t
    refine (hasDerivAt_discreteIBVPLagrangeAction_X₁_slice (by decide) G 1 (fun _ ↦ 0) σX σφ p D
      X_bnd φ_bnd c X₁ φ₁ X₁ φ₁ μ t fun j ↦ by simp [c]).congr_deriv ?_
    fin_cases μ <;> dsimp
    · have htb := temporal_bulk_sliceTimeLift (by decide) hp0 (hsbp 0)
        (discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ 0 0) t
      rw [Fin.sum_univ_two, hmom10, zero_dotProduct, add_zero, show σX 0 = 1 from rfl, htb,
        hD0_si, Pi.zero_apply, mul_zero, sub_zero, hsi00, hgam0]
      have hl0 : spatialWeights p ⬝ᵥ c.lamX 0 = 0 := by simp [c]
      rw [hl0]; split_ifs <;> ring
    · have hsp0 : axisDiffMatrix N 1 (D 1) *ᵥ sliceTimeLift N t = 0 :=
        axisDiffMatrix_spatial_mulVec_sliceTimeLift N 0 hD1_one t
      rw [Fin.sum_univ_two, hmom01, zero_dotProduct, zero_add,
        show σX 1 = 0 from rfl, axisSatDiffLinear_def,
        show axisSatPenalty 0 p 1 = 0 from by ext r col; simp [axisSatPenalty_apply],
        add_zero, hsp0, Matrix.mulVec_zero, dotProduct_zero]
      simp [c]
  have hstat₂ : ∀ (μ : Fin 2) (t : Fin (N 0)), HasDerivAt
      (fun s ↦ discreteIBVPLagrangeAction (by decide) G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd c
        X₁ φ₁ (Function.update X₁ μ (fun k ↦ X₁ μ k + s * sliceTimeLift N t k)) φ₁) 0 0 := by
    intro μ t
    refine (hasDerivAt_discreteIBVPLagrangeAction_X₂_slice (by decide) G 1 (fun _ ↦ 0) σX σφ p D
      X_bnd φ_bnd c X₁ φ₁ X₁ φ₁ μ t fun j ↦ by simp [c]).congr_deriv ?_
    fin_cases μ <;> dsimp
    · have htb := temporal_bulk_sliceTimeLift (by decide) hp0 (hsbp 0)
        (discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ 0 0) t
      rw [Fin.sum_univ_two, hmom10, zero_dotProduct, add_zero, show σX 0 = 1 from rfl, htb,
        hD0_si, Pi.zero_apply, mul_zero, sub_zero, hsi00, hgam0]
      have hgT : spatialWeights p ⬝ᵥ c.gamTildeX 0 = 0 := by simp [c]
      rw [hgT]; split_ifs <;> ring
    · have hsp0 : axisDiffMatrix N 1 (D 1) *ᵥ sliceTimeLift N t = 0 :=
        axisDiffMatrix_spatial_mulVec_sliceTimeLift N 0 hD1_one t
      rw [Fin.sum_univ_two, hmom01, zero_dotProduct, zero_add,
        show σX 1 = 0 from rfl, axisSatDiffLinear_def,
        show axisSatPenalty 0 p 1 = 0 from by ext r col; simp [axisSatPenalty_apply],
        add_zero, hsp0, Matrix.mulVec_zero, dotProduct_zero]
      simp [c]
  have hk11 : ∀ a : Fin 2,
      0 < ((Matrix.lexMultiIndexEquiv N).symm k11 a).1 ∧
        ((Matrix.lexMultiIndexEquiv N).symm k11 a).1 < N a - 1 := fun a ↦ by
    dsimp only [k11]; rw [Equiv.symm_apply_apply]
    fin_cases a
    · change 0 < (gridIndex2D 4 3 1 1 0).1 ∧ (gridIndex2D 4 3 1 1 0).1 < N 0 - 1
      rw [gridIndex2D_zero]; simp [N]
    · change 0 < (gridIndex2D 4 3 1 1 1).1 ∧ (gridIndex2D 4 3 1 1 1).1 < N 1 - 1
      rw [gridIndex2D_one]; simp [N]
  have hstat_bvp : ∀ μ : Fin 2, HasDerivAt
      (fun s ↦ discreteBVPAction G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd
        (Function.update X₁ μ
          (fun j ↦ X₁ μ j + s * (Pi.single k11 (1 : ℝ) : Fin (totVol N) → ℝ) j)) φ₁) 0 0 := by
    intro μ
    refine (hasDerivAt_discreteBVPAction_X_comp G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ μ
      (Pi.single k11 (1 : ℝ) : Fin (totVol N) → ℝ)).congr_deriv ?_
    have hD0_00 : axisDiffMatrix N 0 (D 0) *ᵥ
        discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ 0 0 = 0 := by
      have hD0_one4 : sbp121Diff 1 4 *ᵥ (fun _ ↦ (1 : ℝ)) = 0 :=
        sbp121Diff_mulVec_one 1 (by decide)
      rw [hmom00]
      refine (sbp121_4x3_axisDiff_0 _ _ _ hD0_one4).trans ?_
      ext k; rw [iteratedSemiTensorVec_mk2DFac]; exact zero_mul _
    have hD1_11 : axisDiffMatrix N 1 (D 1) *ᵥ
        discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ 1 1 = 0 := by
      rw [hmom11, show (fun _ : Fin (totVol N) ↦ (25 / 4 : ℝ)) = (25 / 4 : ℝ) • fun _ ↦ 1 by
          ext; simp,
        Matrix.mulVec_smul, axisDiffMatrix_mulVec_one N 1 hD1_one, smul_zero]
    have hterm : ∀ a : Fin 2,
        discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ a μ ⬝ᵥ
            (multiQuadMatrix p *ᵥ (axisSatDiffLinear (σX a) p a (D a) *ᵥ
              (Pi.single k11 (1 : ℝ) : Fin (totVol N) → ℝ))) =
          -(multiQuadWeights p k11 *
            (axisDiffMatrix N a (D a) *ᵥ
              discreteBVPMomentumX G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd X₁ φ₁ a μ) k11) :=
      fun a ↦ by
        rw [dotProduct_multiQuadMatrix_mulVec, dotProduct_comm, dotProduct_single, mul_one]
        exact axisSatDiffLinear_transpose_mulVec_multiQuadMatrix_interior (σX a) a (hsbp a) (hp a)
          _ (hk11 a).1 (hk11 a).2
    simp_rw [hterm]
    fin_cases μ <;> dsimp <;> simp [Fin.sum_univ_two, hD0_00, hmom10, hmom01, hD1_11]
  have hQ_const := discreteModifiedNoetherCharge_const_sbp121 (by decide) (by decide) one_ne_zero G
    1 (fun _ ↦ 0) σX σφ rfl p rfl D rfl (fun b ↦ by fin_cases b; exact hD1_one) X_bnd φ_bnd c rfl
    rfl (fun j μ ↦ by simp [c]) (fun j μ ↦ by simp [c])
    (fun b _ ↦ Or.inl (by fin_cases b; rfl)) hstat₁ hstat₂ ![1, 0]
  have hQ0 : discreteModifiedNoetherCharge (by decide) G 1 (fun _ ↦ 0) σX σφ p D X_bnd φ_bnd c
      X₁ φ₁ ![1, 0] ⟨0, by decide⟩ = 15 / 2 := by
    rw [discreteModifiedNoetherCharge_def, Fin.sum_univ_two]
    simp [discreteModifiedNoetherChargeComp_def, hsi00, show (c.lamTildeX 0) = 0 from by simp [c],
      show (c.gamTildeX 0) = 0 from by simp [c]]
  refine ⟨?_, ?_, ?_, hstat₁, hstat₂, fun t ↦ (hQ_const t).trans hQ0,
    discreteNoetherCurrent_div_eq_zero G 1 (fun _ ↦ 0) σX σφ p hp D hsbp X_bnd φ_bnd X₁ φ₁ k11
      hk11 hstat_bvp ![1, 0]⟩
  · dsimp only [X₁, k00, k10]; simp; norm_num
  · dsimp only [X₁, k00, k01]; simp
  · dsimp only [φ₁, k01]; simp

end DiscreteNoetherConservation

end Papers.arxiv_2404_18676
