module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05675.OjaSpectralDecomp

import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stability of Principal Oja Equilibria and Instability of Non-Principal Equilibria

This module formalizes Proposition 2 (Section 2.2) of Daiki Tsuzuki and Kentaro Ohki, *Low-rank
approximated Kalman filter using Oja's principal component flow for discrete-time linear systems*
(`arXiv:2407.05675v2`), proved under standard Lean axioms.

## Main declarations

- **Local exponential, asymptotic, and pointwise stability of $\mathcal{U}(A, r)$ (Proposition 2)**:
  `isSetExpStableOn_ojaPrincipalSet`, `isSetAsymptoticallyStable_ojaPrincipalSet`,
  `tendsto_ojaSol_of_near_ojaPrincipalSet`, and `exists_perturbed_ojaSol_tendsto_eq`, establishing
  that under a real spectral gap `ojaSpectralGap A (Fintype.card r)` and $\varepsilon > 0$, the
  principal equilibrium set $\mathcal{U}(A, r)$ is locally exponentially and asymptotically stable
  on $\mathrm{St}(r, n)$, every sufficiently close forward Oja orbit converges pointwise to a single
  equilibrium in $\mathcal{U}(A, r)$, and when $0 < r < n$ every $\bar{U} \in \mathcal{U}(A, r)$
  admits arbitrarily close non-equilibrium perturbed orbits converging pointwise to $\bar{U}$
  itself.
- **Instability of $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ (Proposition 2)**:
  `not_isLyapunovStableOn_of_mem_sdiff_principal` and
  `not_isSetLyapunovStable_ojaEquilibriumSet_sdiff_principal`, establishing that every
  non-principal equilibrium in $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ is pointwise
  Lyapunov unstable and the set $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ is not set
  Lyapunov stable whenever it is nonempty.

## Source correspondence

Corresponds to `SICE24.tex`:
- Proposition 2 (`prop:Ojaflow_stability`, Section 2.2, lines 150–158):
  `isSetExpStableOn_ojaPrincipalSet`, `isSetAsymptoticallyStable_ojaPrincipalSet`,
  `tendsto_ojaSol_of_near_ojaPrincipalSet`, `exists_perturbed_ojaSol_tendsto_eq`,
  `not_isLyapunovStableOn_of_mem_sdiff_principal`,
  `not_isSetLyapunovStable_ojaEquilibriumSet_sdiff_principal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology
open scoped Matrix.Norms.Frobenius

/-! ### Stability of $\mathcal{U}(A, r)$ and Instability of
$\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ (Proposition 2) -/

section OjaFlowStability

/-- **Local exponential stability of $\mathcal{U}(A, r)$ on $\mathrm{St}(r, n)$ (Proposition 2)**:
whenever $A$ admits a rank-$r$ spectral gap (`ojaSpectralGap A (Fintype.card r)`) and
`0 < ε`, the principal equilibrium set `ojaPrincipalSet A` is locally exponentially stable on
`Matrix.stiefelMatrixSet n r` under the Oja flow `ojaVecField A ε`. -/
theorem isSetExpStableOn_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε) :
    ODE.IsSetExpStableOn (ojaVecField A ε) (Matrix.stiefelMatrixSet n r)
      (ojaPrincipalSet A) := by
  obtain ⟨d⟩ := exists_ojaSpectralDecomp (r := r) hgap
  obtain ⟨η₀, C_inv, hη₀, hη₀_half, hC_inv, hinv_lem⟩ := inv_coord₁_of_small_coord₂
    (Matrix.mem_stiefelMatrixSet_iff.mp d.hUstar.1.1) d.hsum d.X
  let C_X1 : ℝ := ‖d.Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + 1) + ‖d.X‖ * η₀ + 1
  let C_Y : ℝ := C_X1 * (d.K₂ * d.K₁) * C_inv + 1
  have hC_Y_gt : 1 < C_Y :=
    lt_add_of_pos_left _ (by dsimp [C_X1]; have := d.hK₁; have := d.hK₂; positivity)
  let c_rate : ℝ := (d.α₁ + d.α₂) / ε
  refine ⟨min (1 / (4 * (‖d.Up‖ + 1))) (η₀ / (2 * C_Y * (‖d.Up‖ + 1))), by positivity,
    (1 + ‖d.Ustar‖) * C_Y * (‖d.Up‖ + 1), by positivity,
    c_rate, div_pos (add_pos d.hα₁ d.hα₂) hε, ?_⟩
  intro U₀ _ hdist₀ U hU t ht
  have hX2_0_small : ‖d.Upᵀ * U 0‖ < η₀ / (2 * C_Y) := by
    rw [hU.apply_zero]
    exact ((d.norm_compl_le_mul_infDist U₀).trans_lt
      (mul_lt_mul_of_pos_left (hdist₀.trans_le (min_le_right _ _)) (by positivity))).trans_eq
      (by field_simp)
  have hdecay_on : ∀ T : ℝ, (∀ u ∈ Set.Ico 0 T, ‖d.Upᵀ * U u‖ ≤ η₀) →
      ∀ u ∈ Set.Ico 0 T, ‖d.Upᵀ * U u‖ ≤ C_Y * ‖d.Upᵀ * U 0‖ * Real.exp (-c_rate * u) := by
    intro T hbound u hu
    have hunit : ∀ v ∈ Set.Ico 0 T, IsUnit (d.coord₁ (U v)) := fun v hv ↦ by
      simpa only [OjaSpectralDecomp.coord₁_apply] using
        (hinv_lem (U v) (hU.mem_domain hv.1) (hbound v hv)).1
    have hinv : ∀ v ∈ Set.Ico 0 T, ‖(d.coord₁ (U v))⁻¹‖ ≤ C_inv := fun v hv ↦ by
      simpa only [OjaSpectralDecomp.coord₁_apply] using
        (hinv_lem (U v) (hU.mem_domain hv.1) (hbound v hv)).2
    have hq := oja_quot_exp_decay_on_Ico hε d (fun v hv ↦ hU.hasDerivWithinAt hv) hunit hinv u hu
    have hY0 : ‖(d.Upᵀ * U 0) * (d.coord₁ (U 0))⁻¹‖ ≤ C_inv * ‖d.Upᵀ * U 0‖ :=
      (Matrix.frobenius_norm_mul _ _).trans (by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right
          (hinv 0 ⟨le_rfl, hu.1.trans_lt hu.2⟩) (norm_nonneg _))
    have hX1_norm : ‖d.coord₁ (U u)‖ ≤ C_X1 := by
      rw [OjaSpectralDecomp.coord₁_apply]
      refine (norm_coord₁_le d.X (hU.mem_domain hu.1)).trans (by
        have := mul_le_mul_of_nonneg_left (hbound u hu) (norm_nonneg d.X)
        dsimp [C_X1]; linarith)
    have hle_CY : C_X1 * (d.K₂ * d.K₁) * C_inv ≤ C_Y := by dsimp [C_Y]; linarith
    have hk1 := d.hK₁; have hk2 := d.hK₂
    rw [show d.Upᵀ * U u = ((d.Upᵀ * U u) * (d.coord₁ (U u))⁻¹) * d.coord₁ (U u) by
      rw [Matrix.mul_assoc, mat_inv_mul (hunit u hu), Matrix.mul_one], mul_right_comm C_Y]
    exact (((Matrix.frobenius_norm_mul _ _).trans
      (by dsimp [c_rate]; gcongr; exact hq.trans (by gcongr))).trans_eq
      (show ((d.K₂ * d.K₁) * Real.exp (-c_rate * u) * (C_inv * ‖d.Upᵀ * U 0‖)) * C_X1 =
        (C_X1 * (d.K₂ * d.K₁) * C_inv) * Real.exp (-c_rate * u) * ‖d.Upᵀ * U 0‖ by
        simp only [mul_assoc, mul_left_comm, mul_comm])).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hle_CY (Real.exp_pos _).le) (norm_nonneg _))
  have hglobal_small : ∀ u ≥ 0, ‖d.Upᵀ * U u‖ < η₀ := by
    by_contra hnot; push Not at hnot
    let S_bad : Set ℝ := {u : ℝ | 0 ≤ u ∧ η₀ ≤ ‖d.Upᵀ * U u‖}
    have hS_bdd : BddBelow S_bad := ⟨0, fun _ hu ↦ hu.1⟩
    have hcont_UpU : ContinuousOn (fun u ↦ d.Upᵀ * U u) (Set.Ici 0) :=
      fun s hs ↦ tendsto_matrix_mul tendsto_const_nhds (hU.continuousOn s hs)
    have hS_closed : IsClosed S_bad :=
      (show S_bad = Set.Ici (0 : ℝ) ∩ (fun u : ℝ ↦ ‖d.Upᵀ * U u‖) ⁻¹' Set.Ici η₀ by
        ext u; simp [S_bad]) ▸
        hcont_UpU.norm.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    let T := sInf S_bad
    have hT_mem : T ∈ S_bad := hS_closed.csInf_mem hnot hS_bdd
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun hT0 ↦ by
      have := hT_mem.2; rw [← hT0] at this
      have : η₀ / (2 * C_Y) < η₀ := div_lt_self hη₀ (by linarith)
      linarith [hX2_0_small]
    have hIco_half : ∀ u ∈ Set.Ico 0 T, ‖d.Upᵀ * U u‖ ≤ η₀ / 2 := fun u hu ↦ by
      have hd := hdecay_on T (fun v hv ↦ by
        by_contra hgt; push Not at hgt
        exact not_le_of_gt hv.2 (csInf_le hS_bdd ⟨hv.1, hgt.le⟩)) u hu
      have hexp1 : Real.exp (-c_rate * u) ≤ 1 := Real.exp_le_one_iff.mpr (by
        have : 0 < c_rate := div_pos (add_pos d.hα₁ d.hα₂) hε; nlinarith [hu.1])
      exact hd.trans ((by gcongr : C_Y * ‖d.Upᵀ * U 0‖ * Real.exp (-c_rate * u) ≤
        C_Y * (η₀ / (2 * C_Y)) * 1).trans_eq (by field_simp))
    have : NeBot (𝓝[Set.Ico 0 T] T) := right_nhdsWithin_Ico_neBot hT_pos
    have hT_le : ‖d.Upᵀ * U T‖ ≤ η₀ / 2 := le_of_tendsto
      ((hcont_UpU.norm T hT_mem.1).mono (fun _ (h : _ ∈ Set.Ico 0 T) ↦ h.1))
      (eventually_nhdsWithin_of_forall hIco_half)
    linarith [hT_mem.2]
  have hX2_t := hdecay_on (t + 1) (fun u hu ↦ (hglobal_small u hu.1).le) t ⟨ht, lt_add_one t⟩
  rw [hU.apply_zero] at hX2_t
  have h1 := (infDist_ojaPrincipalSet_le_of_compl_small d.hUstar d.hUp d.hsum (hU.mem_domain ht)
    ((hglobal_small t ht).trans_le hη₀_half)).trans
    (mul_le_mul_of_nonneg_left hX2_t (by positivity))
  have h2 := d.norm_compl_le_mul_infDist U₀
  have h3 : (1 + ‖d.Ustar‖) * (C_Y * ‖d.Upᵀ * U₀‖ * Real.exp (-c_rate * t)) ≤
      (1 + ‖d.Ustar‖) * C_Y * (‖d.Up‖ + 1) * Metric.infDist U₀ (ojaPrincipalSet A) *
        Real.exp (-c_rate * t) := by
    have h4 : (1 + ‖d.Ustar‖) * (C_Y * ‖d.Upᵀ * U₀‖ * Real.exp (-c_rate * t)) =
        ((1 + ‖d.Ustar‖) * C_Y * Real.exp (-c_rate * t)) * ‖d.Upᵀ * U₀‖ := by ring
    have h5 : (1 + ‖d.Ustar‖) * C_Y * (‖d.Up‖ + 1) * Metric.infDist U₀ (ojaPrincipalSet A) *
        Real.exp (-c_rate * t) =
        ((1 + ‖d.Ustar‖) * C_Y * Real.exp (-c_rate * t)) *
          ((‖d.Up‖ + 1) * Metric.infDist U₀ (ojaPrincipalSet A)) := by ring
    rw [h4, h5]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  exact h1.trans h3

/-- **Local asymptotic stability of $\mathcal{U}(A, r)$ on $\mathrm{St}(r, n)$ (Proposition 2)**:
under `ojaSpectralGap A (Fintype.card r)` and `0 < ε`, `ojaPrincipalSet A` is locally
asymptotically stable on `Matrix.stiefelMatrixSet n r`. -/
theorem isSetAsymptoticallyStable_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε) :
    ODE.IsSetAsympStableOn (ojaVecField A ε) (Matrix.stiefelMatrixSet n r)
      (ojaPrincipalSet A) :=
  (isSetExpStableOn_ojaPrincipalSet hgap hε).isSetAsympStableOn

private lemma ojaVecField_lip_on_stiefel {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (A : Matrix n n ℝ) (ε : ℝ) {U V : Matrix n r ℝ}
    (hU : U ∈ Matrix.stiefelMatrixSet n r) (hV : V ∈ Matrix.stiefelMatrixSet n r) :
    ‖ojaVecField A ε U - ojaVecField A ε V‖ ≤
      (|ε⁻¹| * (‖A‖ * (1 + 3 * (‖(1 : Matrix r r ℝ)‖ + 1) ^ 2))) * dist U V := by
  let B : ℝ := ‖(1 : Matrix r r ℝ)‖ + 1
  have hUnorm : ‖U‖ ≤ B := frobenius_norm_le_of_transpose_mul_eq_one (stiefel_transpose_mul hU)
  have hVnorm : ‖V‖ ≤ B := frobenius_norm_le_of_transpose_mul_eq_one (stiefel_transpose_mul hV)
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) hUnorm
  have hid : (A * U - U * (Uᵀ * A * U)) - (A * V - V * (Vᵀ * A * V)) =
      A * (U - V) - (U - V) * (Uᵀ * A * U) - V * ((U - V)ᵀ * A * U) -
        V * (Vᵀ * A * (U - V)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_assoc]
    abel
  have h1 : ‖A * (U - V)‖ ≤ ‖A‖ * ‖U - V‖ := Matrix.frobenius_norm_mul _ _
  have h2 : ‖(U - V) * (Uᵀ * A * U)‖ ≤ B ^ 2 * ‖A‖ * ‖U - V‖ := by
    calc ‖(U - V) * (Uᵀ * A * U)‖
        ≤ ‖U - V‖ * ‖Uᵀ * A * U‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖U - V‖ * (‖U‖ * ‖A‖ * ‖U‖) := by
          gcongr
          calc ‖Uᵀ * A * U‖ ≤ ‖Uᵀ * A‖ * ‖U‖ := Matrix.frobenius_norm_mul _ _
            _ ≤ (‖Uᵀ‖ * ‖A‖) * ‖U‖ :=
                mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
            _ = ‖U‖ * ‖A‖ * ‖U‖ := by rw [Matrix.frobenius_norm_transpose]
      _ ≤ ‖U - V‖ * (B * ‖A‖ * B) := by gcongr
      _ = B ^ 2 * ‖A‖ * ‖U - V‖ := by ring
  have h3 : ‖V * ((U - V)ᵀ * A * U)‖ ≤ B ^ 2 * ‖A‖ * ‖U - V‖ := by
    calc ‖V * ((U - V)ᵀ * A * U)‖
        ≤ ‖V‖ * ‖(U - V)ᵀ * A * U‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖V‖ * (‖(U - V)ᵀ * A‖ * ‖U‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ‖V‖ * ((‖(U - V)ᵀ‖ * ‖A‖) * ‖U‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖V‖ * ‖U‖ * ‖A‖ * ‖U - V‖ := by
          rw [Matrix.frobenius_norm_transpose]; ring
      _ ≤ B * B * ‖A‖ * ‖U - V‖ := by gcongr
      _ = B ^ 2 * ‖A‖ * ‖U - V‖ := by ring
  have h4 : ‖V * (Vᵀ * A * (U - V))‖ ≤ B ^ 2 * ‖A‖ * ‖U - V‖ := by
    calc ‖V * (Vᵀ * A * (U - V))‖
        ≤ ‖V‖ * ‖Vᵀ * A * (U - V)‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ ‖V‖ * (‖Vᵀ * A‖ * ‖U - V‖) :=
          mul_le_mul_of_nonneg_left (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ‖V‖ * ((‖Vᵀ‖ * ‖A‖) * ‖U - V‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖V‖ * ‖V‖ * ‖A‖ * ‖U - V‖ := by
          rw [Matrix.frobenius_norm_transpose]; ring
      _ ≤ B * B * ‖A‖ * ‖U - V‖ := by gcongr
      _ = B ^ 2 * ‖A‖ * ‖U - V‖ := by ring
  have hdiff : ‖(A * U - U * (Uᵀ * A * U)) - (A * V - V * (Vᵀ * A * V))‖ ≤
      ‖A‖ * (1 + 3 * B ^ 2) * ‖U - V‖ := by
    rw [hid]
    have hn1 := norm_sub_le
      (A * (U - V) - (U - V) * (Uᵀ * A * U) - V * ((U - V)ᵀ * A * U))
      (V * (Vᵀ * A * (U - V)))
    have hn2 := norm_sub_le
      (A * (U - V) - (U - V) * (Uᵀ * A * U))
      (V * ((U - V)ᵀ * A * U))
    have hn3 := norm_sub_le (A * (U - V)) ((U - V) * (Uᵀ * A * U))
    linarith
  rw [ojaVecField_eq_sub, ojaVecField_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
  calc |ε⁻¹| * ‖(A * U - U * (Uᵀ * A * U)) - (A * V - V * (Vᵀ * A * V))‖
      ≤ |ε⁻¹| * (‖A‖ * (1 + 3 * B ^ 2) * ‖U - V‖) := by gcongr
    _ = (|ε⁻¹| * (‖A‖ * (1 + 3 * B ^ 2))) * ‖U - V‖ := by ring

private lemma exists_mem_ojaPrincipalSet_dist_eq_infDist {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} (hgap : ojaSpectralGap A (Fintype.card r))
    (M : Matrix n r ℝ) :
    ∃ V ∈ ojaPrincipalSet A, dist M V = Metric.infDist M (ojaPrincipalSet A) := by
  have hne := ojaPrincipalSet_nonempty_of_spectralGap (r := r) hgap
  obtain ⟨V, hV_mem, hV_min⟩ := (isCompact_ojaPrincipalSet (r := r) A).exists_isMinOn hne
    (continuous_const.dist continuous_id).continuousOn
  exact ⟨V, hV_mem, le_antisymm
    ((Metric.le_infDist hne).mpr fun W hW ↦ hV_min hW)
    (Metric.infDist_le_dist_of_mem hV_mem)⟩

private lemma tendsto_zero_sum_oja {α ι : Type*} {l : Filter α}
    (s : Finset ι) (F : α → ι → ℝ)
    (hF : ∀ i ∈ s, Tendsto (fun x ↦ F x i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, F x i) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : α ↦ (0 : ℝ)) l (𝓝 0))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    simpa using (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- **Pointwise convergence of Oja orbits near $\mathcal{U}(A, r)$ (Proposition 2 / Section 5)**:
under `ojaSpectralGap A (Fintype.card r)` and `0 < ε`, every forward Oja trajectory starting
sufficiently close to `ojaPrincipalSet A` on `Matrix.stiefelMatrixSet n r` converges pointwise as
`t → +∞` to a single equilibrium `Ubar ∈ ojaPrincipalSet A` (with a linear drift bound
`dist Ubar U₀ ≤ M * Metric.infDist U₀ (ojaPrincipalSet A)`). -/
theorem tendsto_ojaSol_of_near_ojaPrincipalSet {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∃ M : ℝ, 0 < M ∧
      ∀ U₀ ∈ Matrix.stiefelMatrixSet n r, Metric.infDist U₀ (ojaPrincipalSet A) < δ →
        ∀ U : ℝ → Matrix n r ℝ, IsOjaSol A ε U₀ U →
          ∃ Ubar ∈ ojaPrincipalSet A,
            Tendsto U atTop (𝓝 Ubar) ∧
            dist Ubar U₀ ≤ M * Metric.infDist U₀ (ojaPrincipalSet A) := by
  obtain ⟨δ₀, hδ₀, C, hC, c, hc, hexp⟩ := isSetExpStableOn_ojaPrincipalSet (r := r) hgap hε
  let L : ℝ := |ε⁻¹| * (‖A‖ * (1 + 3 * (‖(1 : Matrix r r ℝ)‖ + 1) ^ 2))
  have hL : 0 ≤ L := by positivity
  have hsum_exp : Summable (fun k : ℕ ↦ Real.exp (-c * (k : ℝ))) := by
    have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine (summable_geometric_of_lt_one (Real.exp_pos _).le h1).congr fun k ↦ ?_
    rw [← Real.exp_nat_mul, mul_comm]
  let S : ℝ := ∑' k : ℕ, Real.exp (-c * (k : ℝ))
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  refine ⟨δ₀, hδ₀, L * C * S + 1, by positivity, ?_⟩
  intro U₀ hU₀_st hdist₀ U hU_sol
  have hU_st : ∀ t ≥ 0, U t ∈ Matrix.stiefelMatrixSet n r :=
    mem_stiefelMatrixSet_of_isOjaSol hU₀_st hU_sol
  have hU_dom : ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U₀ U :=
    ODE.isGlobalForwardODESol_iff.mpr
      ⟨((isOjaSol_iff _ _ _ _).mp hU_sol).1, hU_st, ((isOjaSol_iff _ _ _ _).mp hU_sol).2⟩
  let d₀ : ℝ := Metric.infDist U₀ (ojaPrincipalSet A)
  have hd₀ : 0 ≤ d₀ := Metric.infDist_nonneg
  have hderiv_bound : ∀ t ≥ 0, ‖ojaVecField A ε (U t)‖ ≤ (L * C * d₀) * Real.exp (-c * t) := by
    intro t ht
    obtain ⟨V, hV_mem, hV_dist⟩ := exists_mem_ojaPrincipalSet_dist_eq_infDist hgap (U t)
    have hV_zero : ojaVecField A ε V = 0 :=
      (ojaVecField_eq_zero_iff A hε.ne' V).mpr hV_mem.1.2
    have hlip := ojaVecField_lip_on_stiefel A ε (hU_st t ht) hV_mem.1.1
    rw [hV_zero, sub_zero, hV_dist] at hlip
    have hinf_le := hexp U₀ hU₀_st hdist₀ U hU_dom t ht
    calc ‖ojaVecField A ε (U t)‖ ≤ L * Metric.infDist (U t) (ojaPrincipalSet A) := hlip
      _ ≤ L * (C * d₀ * Real.exp (-c * t)) := mul_le_mul_of_nonneg_left hinf_le hL
      _ = (L * C * d₀) * Real.exp (-c * t) := by ring
  have hseg_bound : ∀ (k : ℕ) (t : ℝ), (k : ℝ) ≤ t → t ≤ (k : ℝ) + 1 →
      ‖U t - U (k : ℝ)‖ ≤ (L * C * d₀) * Real.exp (-c * (k : ℝ)) := by
    intro k t hkt ht1
    have hderiv_Icc : ∀ s ∈ Set.Icc (k : ℝ) t,
        HasDerivWithinAt U (ojaVecField A ε (U s)) (Set.Icc (k : ℝ) t) s := fun s hs ↦
      (((isOjaSol_iff _ _ _ _).mp hU_sol).2 s (le_trans (Nat.cast_nonneg k) hs.1)).mono
        fun _ hx ↦ le_trans (Nat.cast_nonneg k) hx.1
    have hnorm_Icc : ∀ s ∈ Set.Icc (k : ℝ) t,
        ‖ojaVecField A ε (U s)‖ ≤ (L * C * d₀) * Real.exp (-c * (k : ℝ)) := fun s hs ↦ by
      have hs0 : 0 ≤ s := le_trans (Nat.cast_nonneg k) hs.1
      have hexp_le : Real.exp (-c * s) ≤ Real.exp (-c * (k : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.1, hc])
      exact (hderiv_bound s hs0).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    have hmvt := (convex_Icc (k : ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_Icc
      hnorm_Icc (left_mem_Icc.mpr hkt) (right_mem_Icc.mpr hkt)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hkt)] at hmvt
    calc ‖U t - U (k : ℝ)‖
        ≤ (L * C * d₀) * Real.exp (-c * (k : ℝ)) * (t - (k : ℝ)) := hmvt
      _ ≤ (L * C * d₀) * Real.exp (-c * (k : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (L * C * d₀) * Real.exp (-c * (k : ℝ)) := mul_one _
  have abs_entry_le : ∀ (M : Matrix n r ℝ) (i : n) (j : r), |M i j| ≤ ‖M‖ := by
    intro M i j
    have hsq : M i j ^ 2 ≤ ‖M‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul, Matrix.trace]
      have hj : (Mᵀ * M) j j ≤ ∑ b : r, (Mᵀ * M) b b :=
        Finset.single_le_sum (f := fun b : r ↦ (Mᵀ * M) b b) (fun b _ ↦ by
          rw [Matrix.mul_apply]
          exact Finset.sum_nonneg fun a _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _)
          (Finset.mem_univ j)
      have hi : M i j ^ 2 ≤ (Mᵀ * M) j j := by
        rw [Matrix.mul_apply]
        exact Finset.single_le_sum (f := fun a : n ↦ Mᵀ j a * M a j)
          (fun a _ ↦ by rw [Matrix.transpose_apply]; exact mul_self_nonneg _) (Finset.mem_univ i)
          |>.trans_eq' (by rw [Matrix.transpose_apply, sq])
      exact hi.trans hj
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg M)]
    exact Real.sqrt_le_sqrt hsq
  let u : ℕ → Matrix n r ℝ := fun k ↦ U (k : ℝ)
  have hu_step : ∀ k : ℕ, ‖u (k + 1) - u k‖ ≤ (L * C * d₀) * Real.exp (-c * (k : ℝ)) := fun k ↦ by
    simpa [u, Nat.cast_add, Nat.cast_one] using
      hseg_bound k ((k : ℝ) + 1) (by linarith) le_rfl
  have hu_entry_cauchy : ∀ (i : n) (j : r), CauchySeq (fun k ↦ u k i j) := by
    intro i j
    rw [Metric.cauchySeq_iff]
    intro η hη
    let g : ℕ → ℝ := fun k ↦ (L * C * d₀) * Real.exp (-c * (k : ℝ))
    have hg_sum : Summable g := hsum_exp.mul_left (L * C * d₀)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_sum.tendsto_sum_tsum_nat η hη
    refine ⟨N, fun m hm k hk ↦ ?_⟩
    wlog hkm : k ≤ m generalizing k m
    · rw [dist_comm]; exact this k hk m hm (le_of_not_ge hkm)
    have hnorm_le : ‖u m - u k‖ ≤ ∑ s ∈ Finset.Ico k m, g s := by
      rw [show u m - u k = ∑ s ∈ Finset.Ico k m, (u (s + 1) - u s) by
        rw [Finset.sum_Ico_eq_sub _ hkm, Finset.sum_range_sub, Finset.sum_range_sub]; abel]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ hu_step s)
    have hdist_le : dist (u m i j) (u k i j) ≤ ‖u m - u k‖ := by
      simpa [Real.dist_eq, Matrix.sub_apply] using abs_entry_le (u m - u k) i j
    have hsum_ico : ∑ s ∈ Finset.Ico k m, g s ≤ ∑' s : ℕ, g s - ∑ s ∈ Finset.range N, g s := by
      have hsub : Finset.Ico k m ⊆ Finset.Ico N m := Finset.Ico_subset_Ico hk le_rfl
      have h1 : ∑ s ∈ Finset.Ico k m, g s ≤ ∑ s ∈ Finset.Ico N m, g s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun s _ _ ↦ by dsimp [g]; positivity
      rw [Finset.sum_Ico_eq_sub _ hm] at h1
      have h2 := hg_sum.sum_le_tsum (Finset.range m) fun _ _ ↦ by dsimp [g]; positivity
      linarith
    have htail_N : ∑' s : ℕ, g s - ∑ s ∈ Finset.range N, g s < η := by
      have h2 := hg_sum.sum_le_tsum (Finset.range N) fun _ _ ↦ by dsimp [g]; positivity
      have hdist_tail := hN N le_rfl
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)] at hdist_tail
      exact hdist_tail
    exact (hdist_le.trans (hnorm_le.trans hsum_ico)).trans_lt htail_N
  obtain ⟨Ubar, hUbar_entry⟩ :
      ∃ Ubar : Matrix n r ℝ, ∀ (i : n) (j : r), Tendsto (fun k ↦ u k i j) atTop (𝓝 (Ubar i j)) :=
    ⟨Matrix.of fun i j ↦ Classical.choose (cauchySeq_tendsto_of_complete (hu_entry_cauchy i j)),
     fun i j ↦ Classical.choose_spec (cauchySeq_tendsto_of_complete (hu_entry_cauchy i j))⟩
  have hU_entry_lim : ∀ (i : n) (j : r), Tendsto (fun t ↦ U t i j) atTop (𝓝 (Ubar i j)) := by
    intro i j
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hUbar_entry i j) (η / 2) (half_pos hη)
    have h_exp0 : Tendsto (fun k : ℕ ↦ (L * C * d₀) * Real.exp (-c * (k : ℝ))) atTop (𝓝 0) :=
      (hsum_exp.mul_left (L * C * d₀)).tendsto_atTop_zero
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp h_exp0 (η / 2) (half_pos hη)
    refine ⟨((max N₁ N₂ : ℕ) : ℝ), fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := le_trans (Nat.cast_nonneg _) ht
    let k : ℕ := Nat.floor t
    have hk_ge : max N₁ N₂ ≤ k := Nat.le_floor ht
    have hseg := hseg_bound k t (Nat.floor_le ht0) (Nat.lt_floor_add_one t).le
    have hk_exp : (L * C * d₀) * Real.exp (-c * (k : ℝ)) < η / 2 := by
      have hdist := hN₂ k ((le_max_right N₁ N₂).trans hk_ge)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
    have h1 : dist (U t i j) (u k i j) < η / 2 := by
      have hle : dist (U t i j) (u k i j) ≤ ‖U t - u k‖ := by
        simpa [u, Real.dist_eq, Matrix.sub_apply] using abs_entry_le (U t - u k) i j
      exact (hle.trans hseg).trans_lt hk_exp
    have h2 : dist (u k i j) (Ubar i j) < η / 2 := hN₁ k ((le_max_left N₁ N₂).trans hk_ge)
    exact (dist_triangle (U t i j) (u k i j) (Ubar i j)).trans_lt (by linarith)
  have hU_lim : Tendsto U atTop (𝓝 Ubar) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hU_entry_lim i j
  have hU_norm_lim : Tendsto (fun t ↦ ‖U t - Ubar‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t ↦ ∑ j : r, ∑ i : n, (U t i j - Ubar i j) ^ 2) atTop (𝓝 0) :=
      tendsto_zero_sum_oja Finset.univ (fun t j ↦ ∑ i : n, (U t i j - Ubar i j) ^ 2) fun j _ ↦
        tendsto_zero_sum_oja Finset.univ (fun t i ↦ (U t i j - Ubar i j) ^ 2) fun i _ ↦ by
          simpa using ((hU_entry_lim i j).sub (tendsto_const_nhds (x := Ubar i j))).pow 2
    have heq : (fun t ↦ ‖U t - Ubar‖) =
        fun t ↦ Real.sqrt (∑ j : r, ∑ i : n, (U t i j - Ubar i j) ^ 2) := by
      ext t
      rw [← Real.sqrt_sq (norm_nonneg (U t - Ubar)), frobenius_norm_sq_eq_trace_transpose_mul,
        Matrix.trace]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.transpose_apply, Matrix.sub_apply, sq]
    rw [heq]
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hu_norm_lim : Tendsto (fun k : ℕ ↦ ‖u k - Ubar‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun k ↦ ∑ j : r, ∑ i : n, (u k i j - Ubar i j) ^ 2) atTop (𝓝 0) :=
      tendsto_zero_sum_oja Finset.univ (fun k j ↦ ∑ i : n, (u k i j - Ubar i j) ^ 2) fun j _ ↦
        tendsto_zero_sum_oja Finset.univ (fun k i ↦ (u k i j - Ubar i j) ^ 2) fun i _ ↦ by
          simpa using ((hUbar_entry i j).sub (tendsto_const_nhds (x := Ubar i j))).pow 2
    have heq : (fun k : ℕ ↦ ‖u k - Ubar‖) =
        fun k : ℕ ↦ Real.sqrt (∑ j : r, ∑ i : n, (u k i j - Ubar i j) ^ 2) := by
      ext k
      rw [← Real.sqrt_sq (norm_nonneg (u k - Ubar)), frobenius_norm_sq_eq_trace_transpose_mul,
        Matrix.trace]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Matrix.transpose_apply, Matrix.sub_apply, sq]
    rw [heq]
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hinf0 : Tendsto (fun t ↦ Metric.infDist (U t) (ojaPrincipalSet A)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hexp_lim : Tendsto (fun t : ℝ ↦ C * d₀ * Real.exp (-c * t)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C * d₀)).mul (Real.tendsto_exp_atBot.comp hlin)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_ hexp_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hexp U₀ hU₀_st hdist₀ U hU_dom t ht
  have hinf_lim : Tendsto (fun t ↦ Metric.infDist (U t) (ojaPrincipalSet A)) atTop
      (𝓝 (Metric.infDist Ubar (ojaPrincipalSet A))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ ?_) hU_norm_lim
    rw [Real.norm_eq_abs, abs_le]
    have h1 := Metric.infDist_le_infDist_add_dist (x := U t) (y := Ubar) (s := ojaPrincipalSet A)
    have h2 := Metric.infDist_le_infDist_add_dist (x := Ubar) (y := U t) (s := ojaPrincipalSet A)
    rw [dist_comm] at h2
    rw [dist_eq_norm] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hinf_eq0 : Metric.infDist Ubar (ojaPrincipalSet A) = 0 := tendsto_nhds_unique hinf_lim hinf0
  have hUbar_mem : Ubar ∈ ojaPrincipalSet A :=
    ((isCompact_ojaPrincipalSet (r := r) A).isClosed.mem_iff_infDist_zero
      (ojaPrincipalSet_nonempty_of_spectralGap (r := r) hgap)).mpr hinf_eq0
  have hnorm_N : ∀ N : ℕ, ‖u N - U₀‖ ≤ (L * C * S + 1) * d₀ := fun N ↦ by
    have hu0 : u 0 = U₀ := by simpa [u] using ((isOjaSol_iff _ _ _ _).mp hU_sol).1
    have h1 : ‖u N - U₀‖ ≤ ∑ k ∈ Finset.range N, (L * C * d₀) * Real.exp (-c * (k : ℝ)) := by
      rw [← hu0, show u N - u 0 = ∑ k ∈ Finset.range N, (u (k + 1) - u k) by
        rw [Finset.sum_range_sub]]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hu_step k)
    have h2 : ∑ k ∈ Finset.range N, (L * C * d₀) * Real.exp (-c * (k : ℝ)) ≤
        (L * C * d₀) * S := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (hsum_exp.sum_le_tsum (Finset.range N) fun k _ ↦ (Real.exp_pos _).le) (by positivity)
    have h3 : (L * C * d₀) * S ≤ (L * C * S + 1) * d₀ := by nlinarith
    exact h1.trans (h2.trans h3)
  have hdist_lim : dist Ubar U₀ ≤ (L * C * S + 1) * d₀ := by
    have hbd : ∀ N : ℕ, dist Ubar U₀ ≤ ‖u N - Ubar‖ + (L * C * S + 1) * d₀ := fun N ↦ by
      rw [dist_eq_norm, show Ubar - U₀ = -(u N - Ubar) + (u N - U₀) by abel]
      exact (norm_add_le _ _).trans (by rw [norm_neg]; exact add_le_add le_rfl (hnorm_N N))
    have htend : Tendsto (fun N : ℕ ↦ ‖u N - Ubar‖ + (L * C * S + 1) * d₀)
        atTop (𝓝 ((L * C * S + 1) * d₀)) := by
      simpa using hu_norm_lim.add (tendsto_const_nhds (x := (L * C * S + 1) * d₀))
    exact ge_of_tendsto htend (Eventually.of_forall hbd)
  exact ⟨Ubar, hUbar_mem, hU_lim, hdist_lim⟩

/-- **Pointwise convergence of a perturbed orbit to $\bar{U}$ itself (`SICE24.tex:150`)**:
when `0 < r < n`, `ojaSpectralGap A r`, and `0 < ε`, for every principal equilibrium
`Ubar ∈ ojaPrincipalSet A` and every `δ > 0`, there exists a non-equilibrium perturbed initial point
`U₀ ∈ Matrix.stiefelMatrixSet n r \ ojaPrincipalSet A` with `dist U₀ Ubar < δ` whose forward Oja
solution converges pointwise to `Ubar` itself. -/
theorem exists_perturbed_ojaSol_tendsto_eq {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] (hr_pos : 0 < Fintype.card r)
    (hr_lt : Fintype.card r < Fintype.card n) {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε)
    {Ubar : Matrix n r ℝ} (hUbar : Ubar ∈ ojaPrincipalSet A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U₀ ∈ Matrix.stiefelMatrixSet n r \ ojaPrincipalSet A, dist U₀ Ubar < δ ∧
      ∀ U : ℝ → Matrix n r ℝ, IsOjaSol A ε U₀ U → Tendsto U atTop (𝓝 Ubar) := by
  have : Nonempty r := Fintype.card_pos_iff.mp hr_pos
  let j₀ : r := Classical.arbitrary r
  have hrange_ne_top : LinearMap.range Ubar.toEuclideanLin ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank ℝ (LinearMap.range Ubar.toEuclideanLin) =
        Module.finrank ℝ (⊤ : Submodule ℝ (EuclideanSpace ℝ n)) := by rw [htop]
    rw [finrank_top, finrank_euclideanSpace] at h1
    have h2 : Module.finrank ℝ (LinearMap.range Ubar.toEuclideanLin) ≤ Fintype.card r := by
      calc Module.finrank ℝ (LinearMap.range Ubar.toEuclideanLin)
          ≤ Module.finrank ℝ (EuclideanSpace ℝ r) :=
            LinearMap.finrank_range_le Ubar.toEuclideanLin
        _ = Fintype.card r := finrank_euclideanSpace
    omega
  have horth_ne_bot : (LinearMap.range Ubar.toEuclideanLin)ᗮ ≠ ⊥ := by
    intro hbot
    exact hrange_ne_top (Submodule.orthogonal_eq_bot_iff.mp hbot)
  obtain ⟨w, hw_mem, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  let v : n → ℝ := (‖w‖⁻¹ • w).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hdot : v ⬝ᵥ v = ‖‖w‖⁻¹ • w‖ ^ 2 := by
      have h := real_inner_self_eq_norm_sq (‖w‖⁻¹ • w)
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h
      simpa [v] using h
    rw [hdot, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne', one_pow]
  have hv_orth : ∀ j : r, (fun i ↦ Ubar i j) ⬝ᵥ v = 0 := fun j ↦ by
    have hmem_range : WithLp.toLp 2 (fun i ↦ Ubar i j) ∈ LinearMap.range Ubar.toEuclideanLin :=
      ⟨WithLp.toLp 2 (Pi.single j 1), by
        ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]⟩
    have hinner := (Submodule.mem_orthogonal' _ _).mp hw_mem _ hmem_range
    have hsmul : inner ℝ (WithLp.toLp 2 (fun i ↦ Ubar i j)) (‖w‖⁻¹ • w) = 0 := by
      rw [inner_smul_right, real_inner_comm, hinner, mul_zero]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hsmul
    simpa [v, dotProduct_comm] using hsmul
  obtain ⟨δ₀, hδ₀, M, hM, hconv⟩ := tendsto_ojaSol_of_near_ojaPrincipalSet (r := r) hgap hε
  let θ : ℝ := min (1 / 2) (min (δ / (2 * (M + 2))) (δ₀ / 2))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hθ_le_δ : (M + 2) * θ < δ := by
    have h1 : θ ≤ δ / (2 * (M + 2)) := (min_le_right _ _).trans (min_le_left _ _)
    have hM2 : 0 < M + 2 := by positivity
    calc (M + 2) * θ ≤ (M + 2) * (δ / (2 * (M + 2))) := by gcongr
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hθ_lt_δ₀ : θ < δ₀ :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀)
  let U₀ : Matrix n r ℝ := Matrix.of fun i j ↦
    if j = j₀ then Real.cos θ * Ubar i j₀ + Real.sin θ * v i else Ubar i j
  have hUbar_st : Ubarᵀ * Ubar = 1 := stiefel_transpose_mul hUbar.1.1
  have hU₀_gram : U₀ᵀ * U₀ = 1 := by
    ext a b
    have hUbar_ab : (fun i ↦ Ubar i a) ⬝ᵥ (fun i ↦ Ubar i b) = (if a = b then 1 else 0) := by
      simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using congrFun (congrFun hUbar_st a) b
    by_cases ha : a = j₀ <;> by_cases hb : b = j₀
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, U₀, Matrix.of_apply, ha, hb, ↓reduceIte,
        Matrix.one_apply]
      have h1 : ∑ x : n, (Real.cos θ * Ubar x j₀ + Real.sin θ * v x) *
          (Real.cos θ * Ubar x j₀ + Real.sin θ * v x) =
          Real.cos θ ^ 2 * ((fun i ↦ Ubar i j₀) ⬝ᵥ (fun i ↦ Ubar i j₀)) +
            2 * Real.cos θ * Real.sin θ * ((fun i ↦ Ubar i j₀) ⬝ᵥ v) +
            Real.sin θ ^ 2 * (v ⬝ᵥ v) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      have hUbar_j₀ : (fun i ↦ Ubar i j₀) ⬝ᵥ (fun i ↦ Ubar i j₀) = 1 := by
        simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hUbar_st j₀) j₀
      rw [h1, hUbar_j₀, hv_orth j₀, hv_norm]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, U₀, Matrix.of_apply, ha, hb, ↓reduceIte,
        Matrix.one_apply]
      have hne : a ≠ b := by rw [ha]; exact Ne.symm hb
      have hne' : j₀ ≠ b := by rw [← ha]; exact hne
      have hUbar_j₀b : (fun i ↦ Ubar i j₀) ⬝ᵥ (fun i ↦ Ubar i b) = 0 := by
        rw [← ha, hUbar_ab]; simp [hne]
      have h1 : ∑ x : n, (Real.cos θ * Ubar x j₀ + Real.sin θ * v x) * Ubar x b =
          Real.cos θ * ((fun i ↦ Ubar i j₀) ⬝ᵥ (fun i ↦ Ubar i b)) +
            Real.sin θ * ((fun i ↦ Ubar i b) ⬝ᵥ v) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      simp only [hne', ↓reduceIte]
      rw [h1, hUbar_j₀b, hv_orth b, mul_zero, mul_zero, add_zero]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, U₀, Matrix.of_apply, ha, hb, ↓reduceIte,
        Matrix.one_apply]
      have hne : a ≠ b := by rw [hb]; exact ha
      have hUbar_aj₀ : (fun i ↦ Ubar i a) ⬝ᵥ (fun i ↦ Ubar i j₀) = 0 := by
        rw [← hb, hUbar_ab]; simp [hne]
      have h1 : ∑ x : n, Ubar x a * (Real.cos θ * Ubar x j₀ + Real.sin θ * v x) =
          Real.cos θ * ((fun i ↦ Ubar i a) ⬝ᵥ (fun i ↦ Ubar i j₀)) +
            Real.sin θ * ((fun i ↦ Ubar i a) ⬝ᵥ v) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      rw [h1, hUbar_aj₀, hv_orth a, mul_zero, mul_zero, add_zero]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, U₀, Matrix.of_apply, ha, hb, ↓reduceIte,
        Matrix.one_apply]
      simpa [dotProduct] using hUbar_ab
  have hU₀_st : U₀ ∈ Matrix.stiefelMatrixSet n r :=
    Matrix.mem_stiefelMatrixSet_iff.mpr ((Matrix.isOrthonormalCols_iff).mpr hU₀_gram)
  have hU₀_not_mem : U₀ ∉ ojaPrincipalSet A := by
    intro hmem
    have hrange := range_eq_of_mem_ojaPrincipalSet hmem hUbar
    have hcol_mem : (fun i ↦ U₀ i j₀) ∈ LinearMap.range U₀.mulVecLin :=
      ⟨Pi.single j₀ 1, by ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    rw [hrange] at hcol_mem
    obtain ⟨c, hc⟩ := hcol_mem
    simp only [Matrix.mulVecLin_apply] at hc
    have hdot1 : (fun i ↦ U₀ i j₀) ⬝ᵥ v = Real.sin θ := by
      have h1 : (fun i ↦ U₀ i j₀) ⬝ᵥ v =
          Real.cos θ * ((fun i ↦ Ubar i j₀) ⬝ᵥ v) + Real.sin θ * (v ⬝ᵥ v) := by
        simp only [U₀, Matrix.of_apply, ↓reduceIte, dotProduct, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
      rw [h1, hv_orth j₀, hv_norm, mul_zero, zero_add, mul_one]
    have hdot2 : (Ubar *ᵥ c) ⬝ᵥ v = 0 := by
      calc (Ubar *ᵥ c) ⬝ᵥ v
          = ∑ i : n, (∑ j : r, Ubar i j * c j) * v i := rfl
        _ = ∑ j : r, c j * ((fun i ↦ Ubar i j) ⬝ᵥ v) := by
            simp only [Finset.sum_mul, Finset.mul_sum, dotProduct]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by simp [hv_orth]
    have hsin_zero : Real.sin θ = 0 := by rw [← hdot1, ← hc, hdot2]
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_lt1.trans (by linarith [Real.two_le_pi]))
    linarith
  have hdist_U₀ : dist U₀ Ubar ≤ θ := by
    have hsq : ‖U₀ - Ubar‖ ^ 2 = (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul]
      have hcol : ∀ a : r, ((U₀ - Ubar)ᵀ * (U₀ - Ubar)) a a =
          if a = j₀ then (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 else 0 := fun a ↦ by
        by_cases ha : a = j₀
        · simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, U₀,
            Matrix.of_apply, ha, ↓reduceIte]
          have hUbar_aa : (fun i ↦ Ubar i j₀) ⬝ᵥ (fun i ↦ Ubar i j₀) = 1 := by
            have := congrFun (congrFun hUbar_st j₀) j₀
            simpa [Matrix.mul_apply, dotProduct] using this
          calc ∑ x : n, ((Real.cos θ * Ubar x j₀ + Real.sin θ * v x) - Ubar x j₀) *
                  ((Real.cos θ * Ubar x j₀ + Real.sin θ * v x) - Ubar x j₀)
              = (Real.cos θ - 1) ^ 2 * ((fun i ↦ Ubar i j₀) ⬝ᵥ (fun i ↦ Ubar i j₀)) +
                  2 * (Real.cos θ - 1) * Real.sin θ * ((fun i ↦ Ubar i j₀) ⬝ᵥ v) +
                  Real.sin θ ^ 2 * (v ⬝ᵥ v) := by
                simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun x _ ↦ ?_; ring
            _ = (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
                rw [hUbar_aa, hv_orth j₀, hv_norm]; ring
        · simp [U₀, Matrix.mul_apply, ha]
      rw [Matrix.trace]
      simp_rw [Matrix.diag_apply, hcol]
      simp
    have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 ≤ θ ^ 2 := by
      have hid : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
        have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
          simpa [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)
        nlinarith [Real.cos_sq_add_sin_sq (θ / 2), Real.cos_sq_add_sin_sq θ]
      have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
      have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
        calc Real.sin (θ / 2) ^ 2 = |Real.sin (θ / 2)| ^ 2 := (sq_abs _).symm
          _ ≤ |θ / 2| ^ 2 := by gcongr
          _ = (θ / 2) ^ 2 := sq_abs _
      rw [hid]; linarith
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hθ_pos.le]
    exact Real.sqrt_le_sqrt (hsq ▸ htrig)
  have hinf_U₀ : Metric.infDist U₀ (ojaPrincipalSet A) < δ₀ :=
    (Metric.infDist_le_dist_of_mem hUbar).trans_lt (hdist_U₀.trans_lt hθ_lt_δ₀)
  obtain ⟨U_raw, hU_raw_sol, _, _, _⟩ := existsUnique_globalForward_ojaSol A ε hU₀_st
  obtain ⟨Ulim, hUlim_mem, hU_raw_lim, hUlim_dist⟩ :=
    hconv U₀ hU₀_st hinf_U₀ U_raw hU_raw_sol
  obtain ⟨W, hW_orth, hUlim_eq⟩ := exists_orthogonal_mul_eq_of_mem_ojaPrincipalSet hUbar hUlim_mem
  let V₀ : Matrix n r ℝ := U₀ * Wᵀ
  have hWt_orth : Wᵀ ∈ Matrix.orthogonalGroup r ℝ :=
    (Matrix.mem_orthogonalGroup_iff r ℝ).mpr
      (by simpa using (Matrix.mem_orthogonalGroup_iff' r ℝ).mp hW_orth)
  have hV₀_st : V₀ ∈ Matrix.stiefelMatrixSet n r := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, Matrix.transpose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc U₀ᵀ, hU₀_gram, Matrix.one_mul]
    exact (Matrix.mem_orthogonalGroup_iff' r ℝ).mp hWt_orth
  have hV₀_not_mem : V₀ ∉ ojaPrincipalSet A := fun hmem ↦ hU₀_not_mem (by
    have h1 := mul_mem_ojaPrincipalSet hmem hW_orth
    have hWtW : Wᵀ * W = 1 := (Matrix.mem_orthogonalGroup_iff' r ℝ).mp hW_orth
    simpa [V₀, Matrix.mul_assoc, hWtW] using h1)
  have hW_sub_norm : ‖(1 : Matrix r r ℝ) - W‖ ≤ (M + 1) * θ := by
    have hsq : ‖Ubar * (1 - W)‖ ^ 2 = ‖(1 : Matrix r r ℝ) - W‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
        Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Ubarᵀ, hUbar_st, Matrix.one_mul]
    have hnorm_eq : ‖(1 : Matrix r r ℝ) - W‖ = ‖Ubar - Ulim‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← hsq, Real.sqrt_sq (norm_nonneg _),
        show Ubar * (1 - W) = Ubar - Ulim by rw [Matrix.mul_sub, Matrix.mul_one, hUlim_eq]]
    rw [hnorm_eq, ← dist_eq_norm]
    have hd1 : dist Ulim U₀ ≤ M * θ :=
      hUlim_dist.trans (mul_le_mul_of_nonneg_left
        ((Metric.infDist_le_dist_of_mem hUbar).trans hdist_U₀) hM.le)
    calc dist Ubar Ulim ≤ dist Ubar U₀ + dist U₀ Ulim := dist_triangle _ _ _
      _ = dist U₀ Ubar + dist Ulim U₀ := by rw [dist_comm Ubar U₀, dist_comm U₀ Ulim]
      _ ≤ θ + M * θ := add_le_add hdist_U₀ hd1
      _ = (M + 1) * θ := by ring
  have hdist_V₀ : dist V₀ Ubar < δ := by
    have hid : V₀ - Ubar = (U₀ - Ubar) * Wᵀ + Ubar * (Wᵀ - 1) := by
      dsimp [V₀]; simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one]; abel
    have h1 : ‖(U₀ - Ubar) * Wᵀ‖ ≤ θ := by
      have hsq : ‖(U₀ - Ubar) * Wᵀ‖ ^ 2 = ‖U₀ - Ubar‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace_transpose_mul, frobenius_norm_sq_eq_trace_transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc W,
          ← Matrix.mul_assoc (U₀ - Ubar)ᵀ, Matrix.trace_mul_comm W,
          Matrix.mul_assoc _ Wᵀ W, (Matrix.mem_orthogonalGroup_iff' r ℝ).mp hW_orth, Matrix.mul_one]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]
      simpa [dist_eq_norm] using hdist_U₀
    have h2 : ‖Ubar * (Wᵀ - 1)‖ ≤ (M + 1) * θ := by
      have hsq : ‖Ubar * (Wᵀ - 1)‖ ^ 2 = ‖(1 : Matrix r r ℝ) - W‖ ^ 2 := by
        rw [frobenius_norm_sq_eq_trace_transpose_mul,
          Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Ubarᵀ, hUbar_st,
          Matrix.one_mul, ← frobenius_norm_sq_eq_trace_transpose_mul,
          ← Matrix.frobenius_norm_transpose,
          show (Wᵀ - (1 : Matrix r r ℝ))ᵀ = W - 1 by simp,
          show W - (1 : Matrix r r ℝ) = -((1 : Matrix r r ℝ) - W) by abel,
          norm_neg]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq (norm_nonneg _)]
      exact hW_sub_norm
    rw [dist_eq_norm, hid]
    calc ‖(U₀ - Ubar) * Wᵀ + Ubar * (Wᵀ - 1)‖
        ≤ ‖(U₀ - Ubar) * Wᵀ‖ + ‖Ubar * (Wᵀ - 1)‖ := norm_add_le _ _
      _ ≤ θ + (M + 1) * θ := add_le_add h1 h2
      _ = (M + 2) * θ := by ring
      _ < δ := hθ_le_δ
  refine ⟨V₀, ⟨hV₀_st, hV₀_not_mem⟩, hdist_V₀, fun V hV_sol ↦ ?_⟩
  have hV_eq : Set.EqOn V (fun t ↦ U_raw t * Wᵀ) (Set.Ici 0) := by
    have h_sol' : IsOjaSol A ε V₀ (fun t ↦ U_raw t * Wᵀ) :=
      hU_raw_sol.mul_orthogonal hWt_orth
    obtain ⟨_, _, _, _, hU_can_uniq⟩ := existsUnique_globalForward_ojaSol A ε hV₀_st
    exact fun t ht ↦ (hU_can_uniq V hV_sol ht).trans (hU_can_uniq _ h_sol' ht).symm
  have h_mul_lim : Tendsto (fun t ↦ U_raw t * Wᵀ) atTop (𝓝 Ubar) := by
    have hWWt : W * Wᵀ = 1 := (Matrix.mem_orthogonalGroup_iff r ℝ).mp hW_orth
    simpa [hUlim_eq, Matrix.mul_assoc, hWWt] using
      tendsto_matrix_mul hU_raw_lim (tendsto_const_nhds (x := Wᵀ))
  exact h_mul_lim.congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hV_eq ht).symm)

section SpectralDecomp2

variable {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]

private lemma exists_perturbation_isUnit_coord₁ {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) {U₀ : Matrix n r ℝ}
    (hU₀_st : U₀ ∈ Matrix.stiefelMatrixSet n r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U_η ∈ Matrix.stiefelMatrixSet n r, dist U_η U₀ < δ ∧ IsUnit (d.coord₁ U_η) := by
  let C_id : ℝ := ‖(1 : Matrix r r ℝ)‖ + 1
  let η_max : ℝ := min (1 / (6 * C_id ^ 2)) (δ / (4 * (‖d.Ustar‖ + 1)))
  have hη_max : 0 < η_max := by positivity
  let p_char : ℝ[X] := (-d.coord₁ U₀).charpoly
  obtain ⟨η, hη_mem⟩ :=
    ((Set.Ioo_infinite hη_max).sdiff p_char.roots.toFinset.finite_toSet).nonempty
  have hη_pos : 0 < η := hη_mem.1.1; have hη_lt : η < η_max := hη_mem.1.2
  have hη_eval : p_char.eval η ≠ 0 := fun hev ↦ hη_mem.2 (Finset.mem_coe.mpr
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hev)))
  let M_η : Matrix n r ℝ := U₀ + η • d.Ustar
  have hcoord_M_unit : IsUnit (d.coord₁ M_η) := by
    have hM_eq : d.coord₁ M_η = Matrix.scalar r η - (-d.coord₁ U₀) := by
      rw [show d.coord₁ (U₀ + η • d.Ustar) = d.coord₁ U₀ + η • d.coord₁ d.Ustar by
        simp only [OjaSpectralDecomp.coord₁_apply, Matrix.mul_add, Matrix.mul_smul, smul_add]
        abel,
        show d.coord₁ d.Ustar = 1 by
          simp only [OjaSpectralDecomp.coord₁_apply]
          rw [d.Up_mul_Ustar, Matrix.mul_zero, add_zero, stiefel_transpose_mul d.hUstar.1.1]]
      ext i j; by_cases hij : i = j <;> simp [hij]; ring
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hM_eq, ← Matrix.eval_charpoly]
    exact hη_eval
  have hM_gram : ‖1 - M_ηᵀ * M_η‖ ≤ 1 / 2 := by
    have hU₀tU₀ := stiefel_transpose_mul hU₀_st
    have hUstUstar := stiefel_transpose_mul d.hUstar.1.1
    have hU₀_le := frobenius_norm_le_of_transpose_mul_eq_one hU₀tU₀
    have hUs_le := frobenius_norm_le_of_transpose_mul_eq_one hUstUstar
    have hCid_ge : (1 : ℝ) ≤ C_id := by dsimp [C_id]; linarith [norm_nonneg (1 : Matrix r r ℝ)]
    have hη_le1 : η ≤ 1 / (6 * C_id ^ 2) := hη_lt.le.trans (min_le_left _ _)
    have hη_le2 : η ≤ 1 := hη_le1.trans (div_le_one_of_le₀ (by nlinarith) (by positivity))
    have hterm1 : ‖U₀ᵀ * d.Ustar + d.Ustarᵀ * U₀‖ ≤ 2 * C_id ^ 2 :=
      (norm_add_le _ _).trans (by
        have := frobenius_norm_transpose_mul_le U₀ d.Ustar
        have := frobenius_norm_transpose_mul_le d.Ustar U₀
        nlinarith [norm_nonneg U₀, norm_nonneg d.Ustar])
    rw [show 1 - M_ηᵀ * M_η = -(η • (U₀ᵀ * d.Ustar + d.Ustarᵀ * U₀) + η ^ 2 • (1 : Matrix r r ℝ))
      by dsimp [M_η]; simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hU₀tU₀, hUstUstar, sq, smul_add,
        smul_smul, neg_add]; abel, norm_neg]
    have h1 : ‖η • (U₀ᵀ * d.Ustar + d.Ustarᵀ * U₀) + η ^ 2 • (1 : Matrix r r ℝ)‖ ≤
        η * (2 * C_id ^ 2) + η * C_id ^ 2 := by
      have : η ^ 2 ≤ η := by nlinarith
      have : ‖(1 : Matrix r r ℝ)‖ ≤ C_id ^ 2 := by
        dsimp [C_id] at hCid_ge ⊢; nlinarith [norm_nonneg (1 : Matrix r r ℝ)]
      exact ((norm_add_le _ _).trans (by rw [norm_smul, norm_smul,
        Real.norm_of_nonneg hη_pos.le, Real.norm_of_nonneg (sq_nonneg η)])).trans (by gcongr)
    have h2 : η * (3 * C_id ^ 2) ≤ (1 / (6 * C_id ^ 2)) * (3 * C_id ^ 2) :=
      mul_le_mul_of_nonneg_right hη_le1 (by positivity)
    have h3 : (1 / (6 * C_id ^ 2)) * (3 * C_id ^ 2) = 1 / 2 := by
      have hCid_pos : 0 < C_id := by positivity
      field_simp [hCid_pos.ne']
      norm_num
    linarith
  have hM_rank : M_η.rank = Fintype.card r := by
    obtain ⟨hgram_u, _⟩ := isUnit_and_norm_inv_of_norm_one_sub_le_half hM_gram
    refine (Matrix.rank_eq_card_iff_ker_toEuclideanLin_eq_bot M_η).mpr
      ((Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_)
    have hmul0 : M_η *ᵥ x.ofLp = 0 := by
      ext i; exact congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) (LinearMap.mem_ker.mp hx)
    have h0 := congrArg (fun v ↦ (M_ηᵀ * M_η)⁻¹ *ᵥ v)
      (by rw [← Matrix.mulVec_mulVec, hmul0, Matrix.mulVec_zero] : (M_ηᵀ * M_η) *ᵥ x.ofLp = 0)
    rw [Matrix.mulVec_mulVec, mat_inv_mul hgram_u, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
    ext i; exact congrFun h0 i
  let U_η := Matrix.stiefelPolarFactor M_η
  have hUη_proj : U_η ∈ NormedSpace.metricProjSet (Matrix.stiefelMatrixSet n r) M_η := by
    dsimp [U_η]
    rw [Matrix.stiefelPolarFactor_def,
      Matrix.metricProjSet_stiefelMatrixSet_eq_singleton_polarFactor hM_rank, Set.mem_singleton_iff]
  have hdist_Uη : dist U_η U₀ < δ := by
    have hproj_le : dist U_η M_η ≤ dist M_η U₀ := by
      simpa [dist_comm] using hUη_proj.2.trans_le (Metric.infDist_le_dist_of_mem hU₀_st)
    have hM_U₀ : dist M_η U₀ = η * ‖d.Ustar‖ := by
      rw [dist_eq_norm, show M_η - U₀ = η • d.Ustar by dsimp [M_η]; abel,
        norm_smul, Real.norm_of_nonneg hη_pos.le]
    have hη_lt2 : η < δ / (4 * (‖d.Ustar‖ + 1)) := hη_lt.trans_le (min_le_right _ _)
    have hstep1 : dist U_η U₀ ≤ 2 * (η * ‖d.Ustar‖) :=
      (dist_triangle U_η M_η U₀).trans (by linarith)
    have hstep2 : 2 * (η * ‖d.Ustar‖) < 2 * ((δ / (4 * (‖d.Ustar‖ + 1))) * (‖d.Ustar‖ + 1)) := by
      have : η * ‖d.Ustar‖ < (δ / (4 * (‖d.Ustar‖ + 1))) * (‖d.Ustar‖ + 1) := by
        nlinarith [norm_nonneg d.Ustar]
      linarith
    have hstep3 : 2 * ((δ / (4 * (‖d.Ustar‖ + 1))) * (‖d.Ustar‖ + 1)) = δ / 2 := by
      have hpos : 0 < ‖d.Ustar‖ + 1 := by positivity
      field_simp [hpos.ne']
      norm_num
    linarith [half_lt_self hδ]
  obtain ⟨P, hM_fac⟩ := polarFactor_right_fac
    (Matrix.mem_stiefelMatrixSet_iff.mp hU₀_st).card_le hM_rank
  rw [Matrix.isUnit_iff_isUnit_det, hM_fac, d.coord₁_right_mul, Matrix.det_mul,
    IsUnit.mul_iff] at hcoord_M_unit
  exact ⟨U_η, hUη_proj.1, hdist_Uη, (Matrix.isUnit_iff_isUnit_det _).mpr hcoord_M_unit.1⟩

private lemma global_isUnit_coord₁_of_ojaSol {A : Matrix n n ℝ} {ε : ℝ} (hε : 0 < ε)
    (d : OjaSpectralDecomp (r := r) A) {U₀ : Matrix n r ℝ} {U : ℝ → Matrix n r ℝ}
    (hU : ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U₀ U)
    (hX1_0_unit : IsUnit (d.coord₁ (U 0))) : ∀ u ≥ 0, IsUnit (d.coord₁ (U u)) := by
  let M_Y : ℝ := (d.K₂ * d.K₁) * ‖(d.Upᵀ * U 0) * (d.coord₁ (U 0))⁻¹‖ + 1
  let K_norm : ℝ := ‖d.Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + ‖d.X‖ * M_Y) + ‖d.Up‖ * M_Y + 1
  have hcont_coord₁ : ContinuousOn (fun u ↦ d.coord₁ (U u)) (Set.Ici 0) := by
    simpa only [Function.comp_def, OjaSpectralDecomp.coord₁CLM_apply] using
      d.coord₁CLM.continuous.comp_continuousOn hU.continuousOn
  by_contra hnot; push Not at hnot
  let S_bad : Set ℝ := {u : ℝ | 0 ≤ u ∧ (d.coord₁ (U u)).det = 0}
  have hS_ne : S_bad.Nonempty := by
    obtain ⟨u, hu0, hu_nu⟩ := hnot
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] at hu_nu
    exact ⟨u, hu0, hu_nu⟩
  have hS_bdd : BddBelow S_bad := ⟨0, fun _ hu ↦ hu.1⟩
  have hS_closed : IsClosed S_bad :=
    (show S_bad = Set.Ici (0 : ℝ) ∩ (fun u : ℝ ↦ (d.coord₁ (U u)).det) ⁻¹' {0} by
      ext u; simp [S_bad]) ▸
      (continuous_id.matrix_det.comp_continuousOn hcont_coord₁).preimage_isClosed_of_isClosed
        isClosed_Ici isClosed_singleton
  let T := sInf S_bad
  have hT_mem : T ∈ S_bad := hS_closed.csInf_mem hS_ne hS_bdd
  have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun hT0 ↦
    (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hX1_0_unit)) (hT0 ▸ hT_mem.2)
  have hIco_unit : ∀ u ∈ Set.Ico 0 T, IsUnit (d.coord₁ (U u)) := fun u hu ↦ by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact fun hdet0 ↦ not_le_of_gt hu.2 (csInf_le hS_bdd ⟨hu.1, hdet0⟩)
  have hY_bound_Ico : ∀ u ∈ Set.Ico 0 T, ‖(d.Upᵀ * U u) * (d.coord₁ (U u))⁻¹‖ ≤ M_Y := fun u hu ↦ by
    let u' := (u + T) / 2
    have hu'_lt : u' < T := by dsimp [u']; linarith [hu.2]
    have hu_lt_u' : u < u' := by dsimp [u']; linarith [hu.2]
    have hunit_Icc : ∀ v ∈ Set.Icc 0 u', IsUnit (d.coord₁ (U v)) :=
      fun v hv ↦ hIco_unit v ⟨hv.1, hv.2.trans_lt hu'_lt⟩
    obtain ⟨C_loc, hC_loc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := u')).exists_bound_of_continuousOn
      (continuousOn_matrix_inv (hcont_coord₁.mono fun _ (hv : _ ∈ Set.Icc 0 u') ↦ hv.1) hunit_Icc)
    have hq := oja_quot_exp_decay_on_Ico hε d (fun v hv ↦ hU.hasDerivWithinAt hv)
      (fun v hv ↦ hunit_Icc v ⟨hv.1, hv.2.le⟩) (fun v hv ↦ hC_loc v ⟨hv.1, hv.2.le⟩)
      (T := u') u ⟨hu.1, hu_lt_u'⟩
    have hexp1 : Real.exp (-((d.α₁ + d.α₂) / ε) * u) ≤ 1 := Real.exp_le_one_iff.mpr
      (by have : 0 < (d.α₁ + d.α₂) / ε := div_pos (add_pos d.hα₁ d.hα₂) hε; nlinarith [hu.1])
    have hk_pos : 0 ≤ d.K₂ * d.K₁ := mul_nonneg d.hK₂.le d.hK₁.le
    have hmul1 : (d.K₂ * d.K₁) * Real.exp (-((d.α₁ + d.α₂) / ε) * u) ≤ d.K₂ * d.K₁ :=
      mul_le_of_le_one_right hk_pos hexp1
    exact (hq.trans (mul_le_mul_of_nonneg_right hmul1 (norm_nonneg _))).trans
      (by dsimp [M_Y]; linarith)
  have hlow_Ico : ∀ u ∈ Set.Ico 0 T, ∀ v : EuclideanSpace ℝ r,
      ‖v‖ ≤ K_norm * ‖(d.coord₁ (U u)).toEuclideanLin v‖ := fun u hu v ↦ by
    let Y_u := (d.Upᵀ * U u) * (d.coord₁ (U u))⁻¹
    have hUpU_eq : d.Upᵀ * U u = Y_u * d.coord₁ (U u) := by
      dsimp [Y_u]; rw [Matrix.mul_assoc, mat_inv_mul (hIco_unit u hu), Matrix.mul_one]
    have hU_fac : U u = (d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u) * d.coord₁ (U u) := by
      have h0 : (d.Ustar * d.Ustarᵀ + d.Up * d.Upᵀ) * U u =
          (d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u) * d.coord₁ (U u) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc, hUpU_eq,
          show d.Ustarᵀ * U u = (1 - d.X * Y_u) * d.coord₁ (U u) by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc d.X Y_u, ← hUpU_eq]
            simp only [OjaSpectralDecomp.coord₁_apply]; abel]
      rwa [d.hsum, Matrix.one_mul] at h0
    have hcoeff_norm : ‖d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u‖ ≤ K_norm := by
      have h1 : ‖1 - d.X * Y_u‖ ≤ ‖(1 : Matrix r r ℝ)‖ + ‖d.X‖ * ‖Y_u‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact Matrix.frobenius_norm_mul _ _)
      have hY_le : ‖Y_u‖ ≤ M_Y := hY_bound_Ico u hu
      have h2 : ‖d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u‖ ≤
          ‖d.Ustar‖ * ‖1 - d.X * Y_u‖ + ‖d.Up‖ * ‖Y_u‖ :=
        (norm_add_le _ _).trans (add_le_add (Matrix.frobenius_norm_mul _ _)
          (Matrix.frobenius_norm_mul _ _))
      have h3 : ‖d.Ustar‖ * ‖1 - d.X * Y_u‖ ≤ ‖d.Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + ‖d.X‖ * M_Y) :=
        mul_le_mul_of_nonneg_left
          (h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hY_le (norm_nonneg _)) _))
          (norm_nonneg _)
      have h4 : ‖d.Up‖ * ‖Y_u‖ ≤ ‖d.Up‖ * M_Y :=
        mul_le_mul_of_nonneg_left hY_le (norm_nonneg _)
      dsimp [K_norm]
      linarith
    have hv_norm : ‖v‖ = ‖(U u).toEuclideanLin v‖ := by
      have h1 : ‖(U u).toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply,
          show ((U u).toEuclideanLin.adjoint ∘ₗ (U u).toEuclideanLin) v = v by
            rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              conjTranspose_eq_transpose_of_trivial]
            ext i; change ((U u)ᵀ *ᵥ (U u *ᵥ v.ofLp)) i = v.ofLp i
            rw [Matrix.mulVec_mulVec, stiefel_transpose_mul (hU.mem_domain hu.1),
              Matrix.one_mulVec], real_inner_self_eq_norm_sq]
      nlinarith [norm_nonneg v, norm_nonneg ((U u).toEuclideanLin v)]
    rw [hv_norm, show (U u).toEuclideanLin v =
        (d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u).toEuclideanLin
          ((d.coord₁ (U u)).toEuclideanLin v) by
      ext i; change (U u *ᵥ v.ofLp) i =
        ((d.Ustar * (1 - d.X * Y_u) + d.Up * Y_u) *ᵥ ((d.coord₁ (U u)) *ᵥ v.ofLp)) i
      rw [Matrix.mulVec_mulVec, ← hU_fac]]
    exact (((Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg _)).mp le_rfl _).trans
      (mul_le_mul_of_nonneg_right (Matrix.spectralNorm_le_frobenius_norm _) (norm_nonneg _))).trans
      (by gcongr)
  have : NeBot (𝓝[Set.Ico 0 T] T) := right_nhdsWithin_Ico_neBot hT_pos
  have hlow_T : ∀ v : EuclideanSpace ℝ r, ‖v‖ ≤ K_norm * ‖(d.coord₁ (U T)).toEuclideanLin v‖ := by
    intro v
    let ev : Matrix r r ℝ →L[ℝ] EuclideanSpace ℝ r :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M : Matrix r r ℝ ↦ M.toEuclideanLin v,
          map_add' := fun M N ↦ by
            ext i
            change ((M + N) *ᵥ v.ofLp) i = (M *ᵥ v.ofLp) i + (N *ᵥ v.ofLp) i
            rw [Matrix.add_mulVec, Pi.add_apply],
          map_smul' := fun c M ↦ by
            ext i
            change ((c • M) *ᵥ v.ofLp) i = c • (M *ᵥ v.ofLp) i
            rw [Matrix.smul_mulVec, Pi.smul_apply] }
    have hcont_ev : ContinuousWithinAt (fun u ↦ K_norm * ‖ev (d.coord₁ (U u))‖)
        (Set.Ico 0 T) T :=
      continuous_const.continuousWithinAt.mul
        ((ev.continuous.continuousAt.comp_continuousWithinAt
          ((hcont_coord₁ T hT_mem.1).mono (fun _ (h : _ ∈ Set.Ico 0 T) ↦ h.1))).norm)
    exact ge_of_tendsto hcont_ev (eventually_nhdsWithin_of_forall fun u hu ↦ hlow_Ico u hu v)
  have hunit_T : IsUnit (d.coord₁ (U T)) := isUnit_of_ker_toEuclideanLin_eq_bot
    ((Submodule.eq_bot_iff _).mpr fun v hv ↦ by
      have h0 := hlow_T v; rw [LinearMap.mem_ker.mp hv, norm_zero, mul_zero] at h0
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg v)))
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit_T)) hT_mem.2

private lemma exists_perturbation_tendsto_principal {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε)
    {U₀ : Matrix n r ℝ} (hU₀_st : U₀ ∈ Matrix.stiefelMatrixSet n r) :
    ∀ δ > (0 : ℝ), ∃ U_η ∈ Matrix.stiefelMatrixSet n r, dist U_η U₀ < δ ∧
      ∀ U : ℝ → Matrix n r ℝ,
        ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U_η U →
        Tendsto (fun t ↦ Metric.infDist (U t) (ojaPrincipalSet A)) atTop (𝓝 0) := by
  obtain ⟨d⟩ := exists_ojaSpectralDecomp (r := r) hgap
  intro δ hδ
  obtain ⟨U_η, hUη_st, hdist_Uη, hcoord_Uη_unit⟩ := exists_perturbation_isUnit_coord₁ d hU₀_st hδ
  refine ⟨U_η, hUη_st, hdist_Uη, fun U hU ↦ ?_⟩
  have hglobal_unit := global_isUnit_coord₁_of_ojaSol hε d hU (by rwa [hU.apply_zero])
  have hY_tendsto : Tendsto (fun t : ℝ ↦ (d.Upᵀ * U t) * (d.coord₁ (U t))⁻¹) atTop (𝓝 0) := by
    let C₀ : ℝ := (d.K₂ * d.K₁) * ‖(d.Upᵀ * U 0) * (d.coord₁ (U 0))⁻¹‖
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun t : ℝ ↦ C₀ * Real.exp (-((d.α₁ + d.α₂) / ε) * t))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
          (neg_lt_zero.mpr (div_pos (add_pos d.hα₁ d.hα₂) hε)))).const_mul C₀))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    obtain ⟨C_loc, hC_loc⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := t + 1)).exists_bound_of_continuousOn
        (continuousOn_matrix_inv
          ((by simpa only [Function.comp_def, OjaSpectralDecomp.coord₁CLM_apply] using
            d.coord₁CLM.continuous.comp_continuousOn hU.continuousOn :
              ContinuousOn (fun v ↦ d.coord₁ (U v)) (Set.Ici 0)).mono
            fun _ (hv : _ ∈ Set.Icc 0 (t + 1)) ↦ hv.1)
          fun v hv ↦ hglobal_unit v hv.1)
    dsimp [C₀]; rw [mul_right_comm]
    exact oja_quot_exp_decay_on_Ico hε d (fun v hv ↦ hU.hasDerivWithinAt hv)
      (fun v hv ↦ hglobal_unit v hv.1) (fun v hv ↦ hC_loc v ⟨hv.1, hv.2.le⟩)
      (T := t + 1) t ⟨ht, lt_add_one t⟩
  let C_X1 : ℝ := ‖d.Ustar‖ * (‖(1 : Matrix r r ℝ)‖ + 1) +
    ‖d.X‖ * (‖d.Up‖ * (‖(1 : Matrix r r ℝ)‖ + 1)) + 1
  have hX2_tendsto : Tendsto (fun t : ℝ ↦ d.Upᵀ * U t) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (g := fun t : ℝ ↦ ‖(d.Upᵀ * U t) * (d.coord₁ (U t))⁻¹‖ * C_X1)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hY_tendsto).mul_const C_X1))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hU_norm := frobenius_norm_le_of_transpose_mul_eq_one
      (stiefel_transpose_mul (hU.mem_domain ht))
    have hX1_norm : ‖d.coord₁ (U t)‖ ≤ C_X1 := by
      rw [OjaSpectralDecomp.coord₁_apply]
      refine (norm_coord₁_le d.X (hU.mem_domain ht)).trans (by
        have hUp_le := (frobenius_norm_transpose_mul_le d.Up (U t)).trans
          (mul_le_mul_of_nonneg_left hU_norm (norm_nonneg d.Up))
        have := mul_le_mul_of_nonneg_left hUp_le (norm_nonneg d.X)
        dsimp [C_X1]; linarith)
    have hfac :
        ‖d.Upᵀ * U t‖ = ‖((d.Upᵀ * U t) * (d.coord₁ (U t))⁻¹) * d.coord₁ (U t)‖ := by
      congr 1
      rw [Matrix.mul_assoc, mat_inv_mul (hglobal_unit t ht), Matrix.mul_one]
    rw [hfac]
    exact (Matrix.frobenius_norm_mul _ _).trans (mul_le_mul_of_nonneg_left hX1_norm (norm_nonneg _))
  refine squeeze_zero' (g := fun t : ℝ ↦ (1 + ‖d.Ustar‖) * ‖d.Upᵀ * U t‖)
    (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
    (by simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hX2_tendsto).const_mul (1 + ‖d.Ustar‖))
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (tendsto_zero_iff_norm_tendsto_zero.mp hX2_tendsto).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with t ht hhalf
  exact infDist_ojaPrincipalSet_le_of_compl_small d.hUstar d.hUp d.hsum (hU.mem_domain ht) hhalf

end SpectralDecomp2

/-- **Pointwise Lyapunov instability of non-principal Oja equilibria (Proposition 2)**:
every equilibrium `U₀ ∈ ojaEquilibriumSet A \ ojaPrincipalSet A` is Lyapunov unstable on
`Matrix.stiefelMatrixSet n r` under `ojaVecField A ε`. -/
theorem not_isLyapunovStableOn_of_mem_sdiff_principal {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε)
    {U₀ : Matrix n r ℝ} (hU₀ : U₀ ∈ ojaEquilibriumSet A \ ojaPrincipalSet A) :
    ¬ ODE.IsLyapunovStableOn (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U₀ := by
  intro hstab
  have hne_prin := ojaPrincipalSet_nonempty_of_spectralGap (r := r) hgap
  set c₀ := Metric.infDist U₀ (ojaPrincipalSet A)
  have hc₀_pos : 0 < c₀ := lt_of_le_of_ne Metric.infDist_nonneg fun h0 ↦
    hU₀.2 (((isCompact_ojaPrincipalSet A).isClosed.mem_iff_infDist_zero hne_prin).mpr h0.symm)
  obtain ⟨δ, hδ, hbound⟩ := hstab (c₀ / 2) (half_pos hc₀_pos)
  obtain ⟨U_η, hUη_st, hdist_Uη, htend⟩ :=
    exists_perturbation_tendsto_principal hgap hε hU₀.1.1 δ hδ
  obtain ⟨U, hU_sol, hU_st, _, _⟩ := existsUnique_globalForward_ojaSol A ε hUη_st
  have hU_dom : ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U_η U :=
    ODE.isGlobalForwardODESol_iff.mpr
      ⟨((isOjaSol_iff _ _ _ _).mp hU_sol).1, hU_st, ((isOjaSol_iff _ _ _ _).mp hU_sol).2⟩
  obtain ⟨t, ht0, ht_small⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((htend U hU_dom).eventually (gt_mem_nhds (half_pos hc₀_pos)))).exists
  have hdist_lt : dist (U t) U₀ < c₀ / 2 := hbound U_η hUη_st hdist_Uη U hU_dom t ht0
  have htri : c₀ - dist (U t) U₀ ≤ Metric.infDist (U t) (ojaPrincipalSet A) := by
    have : Nonempty (ojaPrincipalSet (r := r) A) := hne_prin.to_subtype
    rw [Metric.infDist_eq_iInf]; refine le_ciInf fun V ↦ ?_
    have h1 : Metric.infDist U₀ (ojaPrincipalSet A) ≤ dist U₀ V := Metric.infDist_le_dist_of_mem V.2
    have h2 : dist U₀ V ≤ dist (U t) U₀ + dist (U t) V := dist_comm (U t) U₀ ▸ dist_triangle _ _ _
    linarith
  linarith

private lemma norm_compl_gt_of_mem_sdiff_principal {n r : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] {A : Matrix n n ℝ}
    (d : OjaSpectralDecomp (r := r) A) {η₀ : ℝ}
    (hinv_lem : ∀ M ∈ Matrix.stiefelMatrixSet n r, ‖d.Upᵀ * M‖ ≤ η₀ → IsUnit (d.coord₁ M))
    {V : Matrix n r ℝ} (hV : V ∈ ojaEquilibriumSet A \ ojaPrincipalSet A) :
    η₀ < ‖d.Upᵀ * V‖ := by
  by_contra hle; push Not at hle
  have hunit_V : IsUnit (d.coord₁ V) := hinv_lem V hV.1.1 hle
  let C_V := Vᵀ * A * V
  have hAV : A * V = V * C_V := mul_eq_mul_transpose_mul_of_mem_ojaEquilibriumSet hV.1
  let Y_V := (d.Upᵀ * V) * (d.coord₁ V)⁻¹
  have hY_alg : (d.Upᵀ * A * d.Up) * Y_V = Y_V * (d.Ustarᵀ * A * d.Ustar) := by
    dsimp [Y_V]; rw [← Matrix.mul_assoc,
      show (d.Upᵀ * A * d.Up) * (d.Upᵀ * V) = (d.Upᵀ * V) * C_V by
        rw [← d.coord₂_mul_A, hAV, Matrix.mul_assoc],
      show (d.Upᵀ * V) * C_V * (d.coord₁ V)⁻¹ =
        (d.Upᵀ * V) * ((d.coord₁ V)⁻¹ * (d.coord₁ V * C_V)) * (d.coord₁ V)⁻¹ by
        rw [← Matrix.mul_assoc (d.coord₁ V)⁻¹, mat_inv_mul hunit_V, Matrix.one_mul],
      ← show (d.Ustarᵀ * A * d.Ustar) * d.coord₁ V = d.coord₁ V * C_V by
        rw [← d.coord₁_mul_A, hAV, d.coord₁_right_mul]]
    simp only [Matrix.mul_assoc]; rw [mat_mul_inv hunit_V, Matrix.mul_one]
  have hUpV_zero : d.Upᵀ * V = 0 := by
    have hsylv : (d.Upᵀ * A * d.Up - d.θ' • 1) * Y_V +
        Y_V * -(d.Ustarᵀ * A * d.Ustar - d.θ' • 1) = 0 := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one]
      have hsub : d.Upᵀ * A * d.Up * Y_V - Y_V * (d.Ustarᵀ * A * d.Ustar) = 0 :=
        sub_eq_zero.mpr hY_alg
      calc d.Upᵀ * A * d.Up * Y_V - d.θ' • Y_V + -(Y_V * (d.Ustarᵀ * A * d.Ustar) - d.θ' • Y_V)
          = d.Upᵀ * A * d.Up * Y_V - Y_V * (d.Ustarᵀ * A * d.Ustar) := by abel
        _ = 0 := hsub
    have h1 := congrArg (· * d.coord₁ V) (sylvester_eq_zero_of_hurwitz d.hH₂ d.hH₁ hsylv)
    change ((d.Upᵀ * V) * (d.coord₁ V)⁻¹) * d.coord₁ V = 0 * d.coord₁ V at h1
    rwa [Matrix.mul_assoc, mat_inv_mul hunit_V, Matrix.mul_one, Matrix.zero_mul] at h1
  have hV_eq : V = d.Ustar * (d.Ustarᵀ * V) := by
    have h0 : (d.Ustar * d.Ustarᵀ + d.Up * d.Upᵀ) * V = d.Ustar * (d.Ustarᵀ * V) := by
      simp only [Matrix.add_mul, Matrix.mul_assoc, hUpV_zero, Matrix.mul_zero, add_zero]
    rwa [d.hsum, Matrix.one_mul] at h0
  have horth : (d.Ustarᵀ * V)ᵀ * (d.Ustarᵀ * V) = 1 := by
    calc (d.Ustarᵀ * V)ᵀ * (d.Ustarᵀ * V)
        = Vᵀ * (d.Ustar * d.Ustarᵀ + d.Up * d.Upᵀ) * V := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, Matrix.mul_assoc, hUpV_zero, Matrix.mul_zero, add_zero]
      _ = Vᵀ * V := by rw [d.hsum, Matrix.mul_one]
      _ = 1 := stiefel_transpose_mul hV.1.1
  exact hV.2 (hV_eq ▸ mul_mem_ojaPrincipalSet d.hUstar
    ((Matrix.mem_orthogonalGroup_iff' r ℝ).mpr horth))

/-- **Set Lyapunov instability of $\mathbb{S}(A, r) \setminus \mathcal{U}(A, r)$ (Proposition 2)**:
whenever `ojaSpectralGap A (Fintype.card r)`, `0 < ε`, and
`(ojaEquilibriumSet A \ ojaPrincipalSet A).Nonempty`, the non-principal equilibrium set
`ojaEquilibriumSet A \ ojaPrincipalSet A` is not set-Lyapunov-stable on
`Matrix.stiefelMatrixSet n r`. -/
theorem not_isSetLyapunovStable_ojaEquilibriumSet_sdiff_principal {n r : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] {A : Matrix n n ℝ} {ε : ℝ}
    (hgap : ojaSpectralGap A (Fintype.card r)) (hε : 0 < ε)
    (hne : (ojaEquilibriumSet (r := r) A \ ojaPrincipalSet A).Nonempty) :
    ¬ ODE.IsSetLyapunovStableOn (ojaVecField A ε) (Matrix.stiefelMatrixSet n r)
      (ojaEquilibriumSet (r := r) A \ ojaPrincipalSet A) := by
  intro hstab
  obtain ⟨d⟩ := exists_ojaSpectralDecomp (r := r) hgap
  obtain ⟨η₀, _, hη₀, _, _, hinv_lem⟩ := inv_coord₁_of_small_coord₂ (r := r)
    (s := Fin (Fintype.card n - Fintype.card r))
    (Matrix.mem_stiefelMatrixSet_iff.mp d.hUstar.1.1) d.hsum d.X
  let ε_set : ℝ := η₀ / (2 * (‖d.Up‖ + 1))
  obtain ⟨δ, hδ, hbound⟩ := hstab ε_set (by positivity)
  obtain ⟨U₀, hU₀⟩ := hne
  obtain ⟨U_η, hUη_st, hdist_Uη, htend⟩ :=
    exists_perturbation_tendsto_principal hgap hε hU₀.1.1 δ hδ
  have hinf_Uη : Metric.infDist U_η (ojaEquilibriumSet A \ ojaPrincipalSet A) < δ :=
    (Metric.infDist_le_dist_of_mem hU₀).trans_lt hdist_Uη
  obtain ⟨U, hU_sol, hU_st, _, _⟩ := existsUnique_globalForward_ojaSol A ε hUη_st
  have hU_dom : ODE.IsGlobalForwardODESol (ojaVecField A ε) (Matrix.stiefelMatrixSet n r) U_η U :=
    ODE.isGlobalForwardODESol_iff.mpr
      ⟨((isOjaSol_iff _ _ _ _).mp hU_sol).1, hU_st, ((isOjaSol_iff _ _ _ _).mp hU_sol).2⟩
  obtain ⟨t, ht0, ht_small⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((htend U hU_dom).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε_set)))).exists
  have hinf_lt : Metric.infDist (U t) (ojaEquilibriumSet A \ ojaPrincipalSet A) < ε_set :=
    hbound U_η hUη_st hinf_Uη U hU_dom t ht0
  have hUt_Compl : ‖d.Upᵀ * U t‖ < η₀ / 2 :=
    (d.norm_compl_le_mul_infDist (U t)).trans_lt
      ((mul_lt_mul_of_pos_left ht_small (by positivity)).trans_eq (by dsimp [ε_set]; field_simp))
  have hinf_ge : ε_set ≤ Metric.infDist (U t) (ojaEquilibriumSet A \ ojaPrincipalSet A) := by
    have : Nonempty {V : Matrix n r ℝ // V ∈ ojaEquilibriumSet (r := r) A \ ojaPrincipalSet A} :=
      ⟨⟨U₀, hU₀⟩⟩
    rw [Metric.infDist_eq_iInf]; refine le_ciInf fun ⟨V, hV⟩ ↦ ?_
    have hV_gt := norm_compl_gt_of_mem_sdiff_principal d
      (fun M hM hm ↦ by simpa only [OjaSpectralDecomp.coord₁_apply] using (hinv_lem M hM hm).1) hV
    have htri : ‖d.Upᵀ * V‖ ≤ ‖d.Upᵀ * (V - U t)‖ + ‖d.Upᵀ * U t‖ := by
      simpa only [Matrix.mul_sub, sub_add_cancel] using
        norm_add_le (d.Upᵀ * (V - U t)) (d.Upᵀ * U t)
    have h1 : ‖d.Upᵀ * (V - U t)‖ ≤ (‖d.Up‖ + 1) * dist (U t) V :=
      (frobenius_norm_transpose_mul_le _ _).trans
        (by rw [dist_comm, dist_eq_norm]; gcongr; linarith)
    dsimp [ε_set]; rw [div_le_iff₀ (by positivity)]; linarith
  linarith

end OjaFlowStability

end Papers.arxiv_2407_05675
