module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03314.OptimalNorms1D

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Standard Linear Discretization Stability, Norm Equivalence, and Zig-Zag Modes

Formalization of Section 5.2 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».ellipticProj_p1TrialSpace_eq_p1InterpH10`: `P_h` on `C^0-P^1` equals
  nodal interpolation `u_I`.
* `Papers.«arxiv-2402.03314».p1OptBilin`, `Papers.«arxiv-2402.03314».p1OptSeminorm`,
  `Papers.«arxiv-2402.03314».p1OptNorm`, `Papers.«arxiv-2402.03314».p1OptSeminorm_sq_eq`:
  discrete `C^0-P^1` optimal trial norm and explicit cell-integral formula
  `\label{eq:PhTu-Norm}`.
* `Papers.«arxiv-2402.03314».relateOptNorms` and
  `Papers.«arxiv-2402.03314».optNorm_sq_le_mul_p1OptNorm_sq`: Proposition 5.1 norm equivalences
  `\label{eq:eqNorms}` and `\label{eq:eqNorms2}` (`c_p = 1 / π`).
* `Papers.«arxiv-2402.03314».linearDiscretization_optNorm_error`,
  `Papers.«arxiv-2402.03314».linearDiscretization_optNorm_error_iInf`, and
  `Papers.«arxiv-2402.03314».linearDiscretization_optNorm_error_interp`: Theorem 5.2
  `\label{th:opt-lin}`.
* `Papers.«arxiv-2402.03314».p1OptSeminorm_sq_le_norm_sq`,
  `Papers.«arxiv-2402.03314».p1OptSeminorm_eq_zero_iff`,
  `Papers.«arxiv-2402.03314».weekN_middle_prefactor_counterexample`,
  `Papers.«arxiv-2402.03314».zigzagMode`, `Papers.«arxiv-2402.03314».p1OptSeminorm_zigzagMode`, and
  `Papers.«arxiv-2402.03314».convectionMatrix_mulVec_zigzagVec`: repaired `\label{weekN}`,
  kernel characterization, and `n = 2m` oscillatory zig-zag mode.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Section 5.2 (`\label{sec:analysis-lin}`, `\label{eq:PhTu-Norm}`, `\label{relateOptNorms}`,
  `\label{eq:eqNorms}`, `\label{eq:eqNorms2}`, `\label{th:opt-lin}`, `\label{weekN}`,
  `L1097–1180`).

## Formalization notes

* `\label{weekN}` (`L1158`): the middle expression carries an extra factor `1 / n` before
  `∑_{i=1}^n ∫_{x_{i-1}}^{x_i} u² dx` (`weekN_middle_prefactor_counterexample`; repaired in
  `sum_cellMean_sq_le_norm_sq` and `p1OptSeminorm_sq_le_norm_sq`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_03314

/-! ### Private Measure-Theory Helpers -/

private lemma lin_intervalIntegrable_value (u : H10Unit) :
    IntervalIntegrable (fun x ↦ TauCeti.W1p.value (u : H1Unit) x) volume 0 1 := by
  have : IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Lp.memLp (TauCeti.W1p.value (u : H1Unit))).integrable (by norm_num : (1 : ENNReal) ≤ 2)

private lemma lin_intervalIntegrable_value_sq (u : H10Unit) :
    IntervalIntegrable (fun x ↦ (TauCeti.W1p.value (u : H1Unit) x) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h1 := (Lp.memLp (TauCeti.W1p.value (u : H1Unit))).integrable_norm_rpow
    two_ne_zero ENNReal.ofNat_ne_top
  have h2 : Integrable (fun x ↦ (TauCeti.W1p.value (u : H1Unit) x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [Real.norm_eq_abs, sq_abs] using h1
  exact h2

private lemma lin_intervalIntegrable_gradient_sq (u : H10Unit) :
    IntervalIntegrable (fun x ↦ (TauCeti.W1p.gradient (u : H1Unit) x) ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h2 : Integrable (fun x ↦ (TauCeti.W1p.gradient (u : H1Unit) x) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [Real.norm_eq_abs, sq_abs] using
      (Lp.memLp (TauCeti.W1p.gradient (u : H1Unit))).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
  exact h2

private lemma lin_norm_l2Unit_sq_eq_integral (g : L2Unit) :
    ‖g‖ ^ 2 = ∫ x in (0 : ℝ)..1, (g x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [sq]

/-! ### Section 5.2: Standard Linear Discretization (`V_h = M_h = C^0-P^1`) -/

/-- **1D `P¹` elliptic projection coincides with nodal interpolation** (`L1102–1103`). -/
theorem ellipticProj_p1TrialSpace_eq_p1InterpH10 (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    ellipticProj (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) u = p1InterpH10 n hn u := by
  rw [ellipticProj_eq_iff]
  refine ⟨p1InterpH10_mem n hn u, fun v_h hv_h ↦ ?_⟩
  have h := dirichletInner_sub_p1InterpH10_eq_zero n hn u hv_h
  rw [dirichletInner_sub_left, sub_eq_zero] at h; exact h.symm

/-- Discrete optimal trial bilinear form specialized to `V_h = p1TrialSpace n hn`
(`L1100–1102`). -/
def p1OptBilin (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) : H10Unit →L[ℝ] H10Unit →L[ℝ] ℝ :=
  discOptBilin ε (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn)

theorem p1OptBilin_def (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) :
    p1OptBilin n hn ε = discOptBilin ε (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) := by
  rfl

@[simp] theorem p1OptBilin_apply (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u q : H10Unit) :
    p1OptBilin n hn ε u q =
      ε ^ 2 * dirichletInner u q +
        dirichletInner (p1InterpH10 n hn (convectionOpT u))
          (p1InterpH10 n hn (convectionOpT q)) := by
  rw [p1OptBilin_def, discOptBilin_apply, ellipticProj_p1TrialSpace_eq_p1InterpH10,
    ellipticProj_p1TrialSpace_eq_p1InterpH10]

/-- Discrete optimal convection seminorm `|u|_{*,h} = |P_h T u|` for `V_h = p1TrialSpace n hn`
(`\label{eq:PhTu-Norm}`, `L1107–1109`). -/
def p1OptSeminorm (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) : ℝ :=
  discOptSeminorm (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) u

theorem p1OptSeminorm_def (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1OptSeminorm n hn u =
      discOptSeminorm (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) u := by
  rfl

@[simp] theorem p1OptSeminorm_nonneg (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    0 ≤ p1OptSeminorm n hn u := discOptSeminorm_nonneg _ _ u

@[simp] theorem p1OptSeminorm_zero (n : ℕ) (hn : 1 ≤ n) : p1OptSeminorm n hn 0 = 0 :=
  discOptSeminorm_zero _ _

theorem p1OptSeminorm_eq_dirichletSeminorm_p1InterpH10 (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1OptSeminorm n hn u = dirichletSeminorm (p1InterpH10 n hn (convectionOpT u)) := by
  rw [p1OptSeminorm_def, discOptSeminorm_def, ellipticProj_p1TrialSpace_eq_p1InterpH10]

/-- Discrete optimal trial norm `‖u‖_{*,h}` for `V_h = p1TrialSpace n hn` (`L1100–1102`). -/
def p1OptNorm (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) : ℝ :=
  discOptNorm ε (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) u

theorem p1OptNorm_def (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    p1OptNorm n hn ε u = discOptNorm ε (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) u := by
  rfl

@[simp] theorem p1OptNorm_nonneg (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    0 ≤ p1OptNorm n hn ε u := discOptNorm_nonneg ε _ _ u

@[simp] theorem p1OptNorm_zero (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) : p1OptNorm n hn ε 0 = 0 :=
  discOptNorm_zero ε _ _

theorem p1OptNorm_sq (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    p1OptNorm n hn ε u ^ 2 = ε ^ 2 * dirichletSeminorm u ^ 2 + p1OptSeminorm n hn u ^ 2 :=
  discOptNorm_sq ε (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) u

/-- Explicit nodal values `(P_h T u)(x_k) = x_k ū - ∫₀^{x_k} u(s) ds` (`L1105`). -/
theorem contRep_ellipticProj_convectionOpT_meshNode (n : ℕ) (hn : 1 ≤ n) (u : H10Unit)
    {k : ℕ} (hk : k ≤ n) :
    contRep
        (ellipticProj (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) (convectionOpT u))
        (meshNodeIcc n hn k hk) =
      meshNode n k * meanVal u -
        ∫ s in (0 : ℝ)..meshNode n k, TauCeti.W1p.value (u : H1Unit) s := by
  rw [ellipticProj_p1TrialSpace_eq_p1InterpH10, contRep_p1InterpH10_meshNode,
    contRep_convectionOpT, meshNodeIcc_coe]

/-- Dirichlet seminorm squared of `p1Expand n hn c` as `∑_{i=0}^{n-1} n (c_{i+1} - c_i)²`. -/
theorem dirichletSeminorm_p1Expand_sq (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) :
    dirichletSeminorm (p1Expand n hn c) ^ 2 =
      ∑ i : Fin n, (n : ℝ) * (nodalPad n c (i.1 + 1) - nodalPad n c i.1) ^ 2 := by
  rw [← dirichletInner_self_eq_sq, dirichletInner_p1Expand_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [contRep_p1Expand_meshNode n hn c (by omega),
    contRep_p1Expand_meshNode n hn c (by omega), p1CellSlope_def]; ring

/-- Dirichlet seminorm squared of the `P¹` nodal interpolant `p1InterpH10 n hn w`. -/
theorem dirichletSeminorm_p1InterpH10_sq (n : ℕ) (hn : 1 ≤ n) (w : H10Unit) :
    dirichletSeminorm (p1InterpH10 n hn w) ^ 2 =
      ∑ i : Fin n, (n : ℝ) *
        (contRep w (meshNodeIcc n hn (i.1 + 1) (by omega)) -
          contRep w (meshNodeIcc n hn i.1 (by omega))) ^ 2 := by
  let c : Fin (n - 1) → ℝ := fun j ↦ contRep w (meshNodeIcc n hn (j.1 + 1) (by omega))
  have hpad : ∀ {k : ℕ} (hk : k ≤ n), nodalPad n c k = contRep w (meshNodeIcc n hn k hk) := by
    intro k hk
    rw [← contRep_p1Expand_meshNode n hn c hk, ← p1InterpH10_eq_p1Expand,
      contRep_p1InterpH10_meshNode]
  rw [p1InterpH10_eq_p1Expand n hn w, dirichletSeminorm_p1Expand_sq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hpad (by omega), hpad (by omega)]

/-- Cell average `ū_i = (1 / h) ∫_{x_i}^{x_{i+1}} u(x) dx` on `[x_i, x_{i+1}]` (`L1169`). -/
def cellMean (n : ℕ) (u : H10Unit) (i : Fin n) : ℝ :=
  (1 / meshStep n) *
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) x

theorem cellMean_def (n : ℕ) (u : H10Unit) (i : Fin n) :
    cellMean n u i = (1 / meshStep n) *
      ∫ x in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) x := by rfl

private lemma uIcc_mesh_subset_unit {n : ℕ} (hn : 1 ≤ n) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    Set.uIcc (meshNode n a) (meshNode n b) ⊆ Set.uIcc (0 : ℝ) 1 := by
  rw [Set.uIcc_of_le (meshNode_mono n hab), Set.uIcc_of_le zero_le_one]
  exact Icc_subset_Icc (meshNode_mem_Icc hn (by omega)).1 (meshNode_mem_Icc hn hb).2

theorem sum_cell_integral_eq_meanVal (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    (∑ i : Fin n,
      ∫ x in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) x) =
      meanVal u := by
  rw [meanVal_def]
  exact (intervalIntegral_zero_one_eq_sum_cells (lin_intervalIntegrable_value u) n hn).symm

theorem sum_cellMean_eq (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    (∑ i : Fin n, cellMean n u i) = (n : ℝ) * meanVal u := by
  simp_rw [cellMean_def, ← Finset.mul_sum, sum_cell_integral_eq_meanVal n hn u, meshStep_def,
    one_div_one_div]

/-- Cell-deviation representation `|u|_{*,h}² = (1 / n) ∑_{i=0}^{n-1} (ū_i - ū)²`
(`L1107–1109`, `L1163–1169`). -/
theorem p1OptSeminorm_sq_eq_sum_sub (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1OptSeminorm n hn u ^ 2 =
      (1 / (n : ℝ)) * ∑ i : Fin n, (cellMean n u i - meanVal u) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [p1OptSeminorm_eq_dirichletSeminorm_p1InterpH10, dirichletSeminorm_p1InterpH10_sq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi1 := (lin_intervalIntegrable_value u).mono_set
    (uIcc_mesh_subset_unit hn (Nat.zero_le i.1) (by omega))
  have hi2 := (lin_intervalIntegrable_value u).mono_set
    (uIcc_mesh_subset_unit hn (Nat.le_succ i.1) (by omega))
  have hadj : ∫ s in (0 : ℝ)..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) s =
      (∫ s in (0 : ℝ)..meshNode n i.1, TauCeti.W1p.value (u : H1Unit) s) +
        ∫ s in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) s := by
    simpa [meshNode_zero] using (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hstep : meshNode n (i.1 + 1) * meanVal u - meshNode n i.1 * meanVal u =
      meshStep n * meanVal u := by rw [← sub_mul, meshNode_succ_sub]
  rw [contRep_convectionOpT, contRep_convectionOpT, meshNodeIcc_coe, meshNodeIcc_coe, hadj]
  have hdiff : (meshNode n (i.1 + 1) * meanVal u -
      ((∫ s in (0 : ℝ)..meshNode n i.1, TauCeti.W1p.value (u : H1Unit) s) +
        ∫ s in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) s)) -
      (meshNode n i.1 * meanVal u -
        ∫ s in (0 : ℝ)..meshNode n i.1, TauCeti.W1p.value (u : H1Unit) s) =
      meshStep n * meanVal u -
        ∫ s in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) s := by linarith
  rw [hdiff, cellMean_def, meshStep_def]; field_simp; ring

/-- **Explicit cell-integral formula for `|u|_{*,h}²`** (`\label{eq:PhTu-Norm}`, `L1107–1109`):
`|u|_{*,h}² = (1 / h) ∑_{i=1}^n (∫_{x_{i-1}}^{x_i} u(x) dx)² - (∫₀¹ u(x) dx)²`. -/
theorem p1OptSeminorm_sq_eq (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1OptSeminorm n hn u ^ 2 = (1 / meshStep n) * (∑ i : Fin n,
      (∫ x in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) x) ^ 2) -
      meanVal u ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [p1OptSeminorm_sq_eq_sum_sub]
  have hexp : ∀ i : Fin n, (cellMean n u i - meanVal u) ^ 2 =
      (cellMean n u i ^ 2 - 2 * meanVal u * cellMean n u i) + meanVal u ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_cellMean_eq n hn u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq_sum : (∑ i : Fin n, cellMean n u i ^ 2) = (n : ℝ) ^ 2 * ∑ i : Fin n,
      (∫ x in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [cellMean_def, meshStep_def, one_div_one_div, mul_pow]
  rw [hsq_sum, meshStep_def, one_div_one_div]; field_simp; ring

private lemma integral_cell_value_sub_cellMean_sq (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (TauCeti.W1p.value (u : H1Unit) x - cellMean n u i) ^ 2 =
      (∫ x in meshNode n i.1..meshNode n (i.1 + 1), (TauCeti.W1p.value (u : H1Unit) x) ^ 2) -
        (1 / meshStep n) *
          (∫ x in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) x) ^ 2 := by
  have hsub := uIcc_mesh_subset_unit hn (Nat.le_succ i.1) (by omega)
  have hv := (lin_intervalIntegrable_value u).mono_set hsub
  have hv2 := (lin_intervalIntegrable_value_sq u).mono_set hsub
  set c := cellMean n u i
  have hid : ∀ x : ℝ, (TauCeti.W1p.value (u : H1Unit) x - c) ^ 2 =
      (TauCeti.W1p.value (u : H1Unit) x) ^ 2 -
        2 * c * TauCeti.W1p.value (u : H1Unit) x + c ^ 2 := fun _ ↦ by ring
  simp_rw [hid]
  rw [intervalIntegral.integral_add (hv2.sub (hv.const_mul (2 * c))) intervalIntegrable_const,
    intervalIntegral.integral_sub hv2 (hv.const_mul (2 * c)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    meshNode_succ_sub]
  dsimp [c]; rw [cellMean_def]
  have hh : meshStep n ≠ 0 := (meshStep_pos hn).ne'
  field_simp; ring

/-- **Proposition 5.1 (`\label{relateOptNorms}` / `\label{eq:eqNorms}`, `L1117–1133`)**:
with optimal zero-mean Poincaré–Wirtinger constant `c_p = 1 / π`,
`‖u‖_{*,h}² ≤ ‖u‖_*² ≤ ‖u‖_{*,h}² + (h / π)² |u|²` for all `u ∈ H¹₀(0, 1)`. -/
theorem relateOptNorms (n : ℕ) (hn : 1 ≤ n) (ε : ℝ) (u : H10Unit) :
    p1OptNorm n hn ε u ^ 2 ≤ optNorm ε u ^ 2 ∧
      optNorm ε u ^ 2 ≤
        p1OptNorm n hn ε u ^ 2 + (meshStep n / Real.pi) ^ 2 * dirichletSeminorm u ^ 2 := by
  refine ⟨discOptNorm_sq_le_optNorm_sq ε (p1TrialSpace n hn) (isClosed_p1TrialSpace n hn) u, ?_⟩
  have hwirt : (∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (TauCeti.W1p.value (u : H1Unit) x - cellMean n u i) ^ 2) ≤ (meshStep n / Real.pi) ^ 2 *
      ∑ i : Fin n, ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        (TauCeti.W1p.gradient (u : H1Unit) x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ cell_wirtinger_sub_mean_sq_le hn (u : H1Unit) i
  simp_rw [integral_cell_value_sub_cellMean_sq n hn u] at hwirt
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← intervalIntegral_zero_one_eq_sum_cells (lin_intervalIntegrable_value_sq u) n hn,
    ← lin_norm_l2Unit_sq_eq_integral,
    ← intervalIntegral_zero_one_eq_sum_cells (lin_intervalIntegrable_gradient_sq u) n hn,
    ← dirichletSeminorm_sq_eq_integral] at hwirt
  rw [optNorm_sq_eq_sub, p1OptNorm_sq, p1OptSeminorm_sq_eq]; linarith

/-- **Sharp multiplicative norm equivalence** (`\label{eq:eqNorms2}`, `L1135–1137`): for `0 < ε`,
`‖u‖_*² ≤ (1 + (h / (π ε))²) ‖u‖_{*,h}²` for all `u ∈ H¹₀(0, 1)`. -/
theorem optNorm_sq_le_mul_p1OptNorm_sq (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (u : H10Unit) :
    optNorm ε u ^ 2 ≤ (1 + (meshStep n / (Real.pi * ε)) ^ 2) * p1OptNorm n hn ε u ^ 2 := by
  have hrel := (relateOptNorms n hn ε u).2
  have hgrad_le : ε ^ 2 * dirichletSeminorm u ^ 2 ≤ p1OptNorm n hn ε u ^ 2 := by
    rw [p1OptNorm_sq]; linarith [sq_nonneg (p1OptSeminorm n hn u)]
  have hscale : (meshStep n / Real.pi) ^ 2 * dirichletSeminorm u ^ 2 =
      (meshStep n / (Real.pi * ε)) ^ 2 * (ε ^ 2 * dirichletSeminorm u ^ 2) := by
    have := hε.ne'; have := Real.pi_ne_zero; field_simp
  linarith [mul_le_mul_of_nonneg_left hgrad_le (sq_nonneg (meshStep n / (Real.pi * ε)))]

theorem optNorm_le_sqrt_mul_p1OptNorm (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (u : H10Unit) :
    optNorm ε u ≤ Real.sqrt (1 + (meshStep n / (Real.pi * ε)) ^ 2) * p1OptNorm n hn ε u := by
  have hsq : optNorm ε u ^ 2 ≤
      (Real.sqrt (1 + (meshStep n / (Real.pi * ε)) ^ 2) * p1OptNorm n hn ε u) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; exact optNorm_sq_le_mul_p1OptNorm_sq n hn hε u
  nlinarith [optNorm_nonneg ε u, mul_nonneg
    (Real.sqrt_nonneg (1 + (meshStep n / (Real.pi * ε)) ^ 2)) (p1OptNorm_nonneg n hn ε u)]

/-- **Theorem 5.2 (`\label{th:opt-lin}`, `L1141–1149`)**: if `u ∈ H¹₀(0, 1)` solves `\eqref{VF1d}`
and `u_h ∈ p1TrialSpace n hn` solves the linear Galerkin discretization `\eqref{dVF}`, then for all
`v_h ∈ p1TrialSpace n hn`,
`‖u - u_h‖_{*,h} ≤ √(1 + (h / (π ε))²) ‖u - v_h‖_{*,h}`. -/
theorem linearDiscretization_optNorm_error (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f : L2Unit} {u : H10Unit} (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    {u_h : H10Unit} (hu_h_mem : u_h ∈ p1TrialSpace n hn)
    (hu_h : ∀ v_h ∈ p1TrialSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h) :
    ∀ v_h ∈ p1TrialSpace n hn, p1OptNorm n hn ε (u - u_h) ≤
      Real.sqrt (1 + (meshStep n / (Real.pi * ε)) ^ 2) * p1OptNorm n hn ε (u - v_h) := by
  set c₀ : ℝ := Real.sqrt (1 + (meshStep n / (Real.pi * ε)) ^ 2)
  have hc₀_pos : 0 < c₀ := Real.sqrt_pos.2 (by positivity)
  by_cases hn2 : 2 ≤ n
  · have : Nontrivial (p1TrialSpace n hn) := nontrivial_p1TrialSpace hn2 hn
    have hpg := cdBilin_petrovGalerkin_error_estimate (ε := ε) (αQh := ε ^ 2) (c₀ := c₀)
      (m_h := 1) (aQh := p1OptBilin n hn ε) (sq_pos_of_pos hε) hc₀_pos zero_lt_one
      (fun x y ↦ by rw [p1OptBilin_def]; exact discOptBilin_symm ε _ _ x y)
      (fun x ↦ by
        rw [p1OptBilin_apply, dirichletInner_self_eq_sq, dirichletInner_self_eq_sq]
        linarith [sq_nonneg (dirichletSeminorm (p1InterpH10 n hn (convectionOpT x)))])
      (fun q ↦ by
        rw [p1OptBilin_def, ← discOptNorm_def, ← p1OptNorm_def]
        exact optNorm_le_sqrt_mul_p1OptNorm n hn hε q)
      (isClosed_p1TrialSpace n hn) (isClosed_p1TrialSpace n hn)
      (fun u_h hu_h C hC hbnd ↦ by
        rw [one_mul, p1OptBilin_def, ← discOptNorm_def]
        exact discOptNorm_infsup ε le_rfl (isClosed_p1TrialSpace n hn) hu_h hC hbnd)
      (fun v_h hv_h hzero ↦ by
        have hself := hzero v_h hv_h
        rw [cdBilin_self] at hself
        exact (dirichletSeminorm_eq_zero_iff v_h).1
          (sq_eq_zero_iff.1 ((mul_eq_zero.1 hself).resolve_left hε.ne')))
      hu hu_h_mem hu_h
    intro v_h hv_h
    have h1 := hpg v_h hv_h
    simp_rw [p1OptBilin_def, ← discOptNorm_def, ← p1OptNorm_def, one_div_one, mul_one] at h1
    exact h1
  · have hn1 : n = 1 := by omega
    subst hn1
    rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_h_mem with ⟨cu, rfl⟩
    intro v_h hv_h
    rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hv_h with ⟨cv, rfl⟩
    have hu0 : p1Expand 1 hn cu = 0 := by simp [p1Expand_def]
    have hv0 : p1Expand 1 hn cv = 0 := by simp [p1Expand_def]
    rw [hu0, hv0, sub_zero]
    have h1le : 1 ≤ c₀ := calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ c₀ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (meshStep 1 / (Real.pi * ε))])
    nlinarith [p1OptNorm_nonneg 1 hn ε u]

/-- **Infimum form of Theorem 5.2** (`\label{th:opt-lin}`, `L1144–1148`):
`‖u - u_h‖_{*,h} ≤ √(1 + (h / (π ε))²) ⨅_{v_h ∈ V_h} ‖u - v_h‖_{*,h}`. -/
theorem linearDiscretization_optNorm_error_iInf (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f : L2Unit} {u : H10Unit} (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    {u_h : H10Unit} (hu_h_mem : u_h ∈ p1TrialSpace n hn)
    (hu_h : ∀ v_h ∈ p1TrialSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h) :
    p1OptNorm n hn ε (u - u_h) ≤
      Real.sqrt (1 + (meshStep n / (Real.pi * ε)) ^ 2) *
        ⨅ v_h : p1TrialSpace n hn, p1OptNorm n hn ε (u - v_h.1) := by
  have hc₀_pos : 0 < Real.sqrt (1 + (meshStep n / (Real.pi * ε)) ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  rw [← div_le_iff₀' hc₀_pos]; refine le_ciInf fun v_h ↦ (div_le_iff₀' hc₀_pos).2 ?_
  exact linearDiscretization_optNorm_error n hn hε hu hu_h_mem hu_h v_h.1 v_h.2

/-- **Nodal interpolant corollary of Theorem 5.2** (`L1150–1154`):
`‖u - u_h‖_{*,h} ≤ √(1 + (h / (π ε))²) ‖u - u_I‖_{*,h}`. -/
theorem linearDiscretization_optNorm_error_interp (n : ℕ) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε)
    {f : L2Unit} {u : H10Unit} (hu : ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v)
    {u_h : H10Unit} (hu_h_mem : u_h ∈ p1TrialSpace n hn)
    (hu_h : ∀ v_h ∈ p1TrialSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h) :
    p1OptNorm n hn ε (u - u_h) ≤
      Real.sqrt (1 + (meshStep n / (Real.pi * ε)) ^ 2) *
        p1OptNorm n hn ε (u - p1InterpH10 n hn u) :=
  linearDiscretization_optNorm_error n hn hε hu hu_h_mem hu_h
    (p1InterpH10 n hn u) (p1InterpH10_mem n hn u)

/-! ### Weak Seminorm `L²` Bound, Variance Formula, Kernel, and Zig-Zag Mode (`L1155–1180`) -/

/-- **Variance formula for `|u|_{*,h}²`** (`L1163–1167`):
`|u|_{*,h}² = (∑_{i=1}^n ū_i²) / n - ((∑_{i=1}^n ū_i) / n)²`. -/
theorem p1OptSeminorm_sq_eq_variance (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1OptSeminorm n hn u ^ 2 = (∑ i : Fin n, cellMean n u i ^ 2) / (n : ℝ) -
      ((∑ i : Fin n, cellMean n u i) / (n : ℝ)) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [p1OptSeminorm_sq_eq, sum_cellMean_eq n hn u, mul_div_cancel_left₀ _ hn0]
  have hsum : (∑ i : Fin n, cellMean n u i ^ 2) / (n : ℝ) =
      (1 / meshStep n) * ∑ i : Fin n,
        (∫ x in meshNode n i.1..meshNode n (i.1 + 1), TauCeti.W1p.value (u : H1Unit) x) ^ 2 := by
    rw [div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cellMean_def, meshStep_def, one_div_one_div, mul_pow]; field_simp
  rw [hsum]

/-- First inequality of `\label{weekN}` (`L1157`): `|u|_{*,h}² ≤ (1 / n) ∑_{i=1}^n ū_i²`. -/
theorem p1OptSeminorm_sq_le_sum_cellMean_sq (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1OptSeminorm n hn u ^ 2 ≤ (1 / (n : ℝ)) * ∑ i : Fin n, cellMean n u i ^ 2 := by
  rw [p1OptSeminorm_sq_eq_variance, one_div_mul_eq_div]
  linarith [sq_nonneg ((∑ i : Fin n, cellMean n u i) / (n : ℝ))]

/-- Repaired cell-wise Cauchy–Schwarz step of `\label{weekN}` (`L1157–1158`):
`(1 / n) ∑_{i=1}^n ū_i² ≤ ∑_{i=1}^n ∫_{x_{i-1}}^{x_i} u(x)² dx`. -/
theorem sum_cellMean_sq_le_norm_sq (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    (1 / (n : ℝ)) * (∑ i : Fin n, cellMean n u i ^ 2) ≤
      ∑ i : Fin n,
        ∫ x in meshNode n i.1..meshNode n (i.1 + 1), (TauCeti.W1p.value (u : H1Unit) x) ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
  have hnonneg : 0 ≤ ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      (TauCeti.W1p.value (u : H1Unit) x - cellMean n u i) ^ 2 :=
    intervalIntegral.integral_nonneg
      (meshNode_mono n (Nat.le_succ i.1)) fun _ _ ↦ sq_nonneg _
  rw [integral_cell_value_sub_cellMean_sq n hn u i] at hnonneg
  have hterm : (1 / (n : ℝ)) * cellMean n u i ^ 2 = (1 / meshStep n) *
      (∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        TauCeti.W1p.value (u : H1Unit) x) ^ 2 := by
    rw [cellMean_def, meshStep_def, one_div_one_div, mul_pow]; field_simp
  linarith

/-- **`L²` upper bound on the discrete convection seminorm** (`\label{weekN}`, `L1156–1159`):
`|u|_{*,h}² ≤ ‖u‖_{L²(0, 1)}²`. -/
theorem p1OptSeminorm_sq_le_norm_sq (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1OptSeminorm n hn u ^ 2 ≤ ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 := by
  refine (p1OptSeminorm_sq_le_sum_cellMean_sq n hn u).trans
    ((sum_cellMean_sq_le_norm_sq n hn u).trans_eq ?_)
  rw [← intervalIntegral_zero_one_eq_sum_cells (lin_intervalIntegrable_value_sq u) n hn,
    ← lin_norm_l2Unit_sq_eq_integral]

/-- **Kernel characterization of `|·|_{*,h}`** (`L1170–1173`):
`|u|_{*,h} = 0` if and only if `∫_{x_i}^{x_{i+1}} u(x) dx = (1 / n) ∫₀¹ u(x) dx` for every cell
`i ∈ Fin n`. -/
theorem p1OptSeminorm_eq_zero_iff (n : ℕ) (hn : 1 ≤ n) (u : H10Unit) :
    p1OptSeminorm n hn u = 0 ↔ ∀ i : Fin n,
      ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
        TauCeti.W1p.value (u : H1Unit) x = (1 / (n : ℝ)) * meanVal u := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [← sq_eq_zero_iff, p1OptSeminorm_sq_eq_sum_sub, mul_eq_zero,
    or_iff_right (one_div_ne_zero hn0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi : cellMean n u i = meanVal u :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i)))
    rw [cellMean_def, meshStep_def, one_div_one_div] at hi; rw [← hi]; field_simp
  · rw [sq_eq_zero_iff, sub_eq_zero, cellMean_def, h i, meshStep_def, one_div_one_div]; field_simp

/-- Exact trapezoidal cell integral of any `P¹` expansion `p1Expand n hn c` on
`[x_i, x_{i+1}]`. -/
theorem integral_p1Expand_cell (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ) (i : Fin n) :
    ∫ x in meshNode n i.1..meshNode n (i.1 + 1),
      TauCeti.W1p.value (p1Expand n hn c : H1Unit) x =
      (meshStep n / 2) * (nodalPad n c i.1 + nodalPad n c (i.1 + 1)) := by
  set a := meshNode n i.1; set b := meshNode n (i.1 + 1); set w := p1Expand n hn c
  have hab : a ≤ b := meshNode_mono n (Nat.le_succ i.1)
  have hsub_ioo : Ioo a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (by omega)).1 hx.1,
      lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (by omega)).2⟩
  have hcont_cell : ∀ x (hx : x ∈ Ioo a b),
      contRep w ⟨x, ⟨(hsub_ioo hx).1.le, (hsub_ioo hx).2.le⟩⟩ =
        nodalPad n c i.1 + (x - a) * p1CellSlope n c i := by
    intro x hx
    let xIcc : Icc (0 : ℝ) 1 := ⟨x, ⟨(hsub_ioo hx).1.le, (hsub_ioo hx).2.le⟩⟩
    have hftc := integral_gradient_eq_contRep_sub w (meshNodeIcc n hn i.1 (by omega)) xIcc
    rw [contRep_p1Expand_meshNode n hn c (by omega)] at hftc
    simp only [meshNodeIcc_coe, xIcc] at hftc
    have hae0 := ae_imp_of_ae_restrict (gradient_p1Expand_ae n hn c)
    have hae_ax : (fun s ↦ TauCeti.W1p.gradient (w : H1Unit) s)
        =ᵐ[volume.restrict (Ioo a x)] fun _ ↦ p1CellSlope n c i := by
      change ∀ᵐ s ∂volume.restrict (Ioo a x), _
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hae0] with s hs hsx
      exact hs (hsub_ioo ⟨hsx.1, hsx.2.trans hx.2⟩) i ⟨hsx.1, hsx.2.trans hx.2⟩
    have hint_ax : ∫ s in a..x, TauCeti.W1p.gradient (w : H1Unit) s =
        (x - a) * p1CellSlope n c i := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        integral_congr_ae hae_ax, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_const, smul_eq_mul]
    linarith
  have hae_val : (fun x ↦ TauCeti.W1p.value (w : H1Unit) x) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ nodalPad n c i.1 + (x - a) * p1CellSlope n c i := by
    have hv0 := ae_imp_of_ae_restrict (value_ae_eq_contRep w)
    change ∀ᵐ x ∂volume.restrict (Ioo a b), _
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hv0] with x hx hxab
    have hx01 := hsub_ioo hxab
    have hp : projIcc 0 1 zero_le_one x = ⟨x, ⟨hx01.1.le, hx01.2.le⟩⟩ :=
      Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hx01.1.le, hx01.2.le⟩))
    rw [hx hx01, hp, hcont_cell x hxab]
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hae_val, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ :=
    fun x ↦
      nodalPad n c i.1 * (x - a) + (1 / 2 : ℝ) * ((x - a) * (x - a)) * p1CellSlope n c i
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt F (nodalPad n c i.1 + (x - a) * p1CellSlope n c i) x := by
    intro x _
    have hsub_d : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := by
      simpa using (hasDerivAt_id x).sub_const a
    have h1 := hsub_d.const_mul (nodalPad n c i.1)
    have h2 := ((hsub_d.mul hsub_d).const_mul (1 / 2 : ℝ)).mul_const (p1CellSlope n c i)
    exact (h1.add h2).congr_deriv (by ring)
  have hcont : Continuous fun x : ℝ ↦ nodalPad n c i.1 + (x - a) * p1CellSlope n c i := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable a b)]
  dsimp [F]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [sub_self, meshNode_succ_sub n i.1, p1CellSlope_def, meshStep_def]
  field_simp; ring

/-- Genuine `H¹₀(0, 1)` counterexample for the unscaled `(1 / n)` prefactor in the middle display
of `\label{weekN}` (`AA-ResultsOnFE4CR.tex`, `L1158`) on `n = 2`. -/
theorem weekN_middle_prefactor_counterexample :
    ∃ u : H10Unit,
      ¬ ((1 / (2 : ℝ)) * (∑ i : Fin 2, cellMean 2 u i ^ 2) ≤
          (1 / (2 : ℝ)) * ∑ i : Fin 2,
            ∫ x in meshNode 2 i.1..meshNode 2 (i.1 + 1),
              (TauCeti.W1p.value (u : H1Unit) x) ^ 2) ∧
        (1 / (2 : ℝ)) * (∑ i : Fin 2,
          ∫ x in meshNode 2 i.1..meshNode 2 (i.1 + 1),
            (TauCeti.W1p.value (u : H1Unit) x) ^ 2) ≠
          ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 := by
  have hn : 1 ≤ 2 := by decide
  let c : Fin (2 - 1) → ℝ := fun _ ↦ 1
  let u : H10Unit := p1Expand 2 hn c
  have hpad0 : nodalPad 2 c 0 = 0 := nodalPad_zero_index 2 c
  have hpad1 : nodalPad 2 c 1 = 1 := by simpa [c] using nodalPad_interior 2 c ⟨0, by decide⟩
  have hpad2 : nodalPad 2 c 2 = 0 := nodalPad_self_index hn c
  have hcell0 : ∫ x in meshNode 2 0..meshNode 2 1, TauCeti.W1p.value (u : H1Unit) x = 1 / 4 := by
    have h := integral_p1Expand_cell 2 hn c ⟨0, by decide⟩
    rw [hpad0, hpad1, meshStep_def] at h; norm_num at h ⊢; exact h
  have hcell1 : ∫ x in meshNode 2 1..meshNode 2 2, TauCeti.W1p.value (u : H1Unit) x = 1 / 4 := by
    have h := integral_p1Expand_cell 2 hn c ⟨1, by decide⟩
    rw [hpad1, hpad2, meshStep_def] at h; norm_num at h ⊢; exact h
  have hmean : meanVal u = 1 / 2 := by
    rw [← sum_cell_integral_eq_meanVal 2 hn u, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]; erw [hcell0, hcell1]; norm_num
  have hcm_sum : (1 / (2 : ℝ)) * (∑ i : Fin 2, cellMean 2 u i ^ 2) = 1 / 4 := by
    rw [Fin.sum_univ_two]
    simp only [cellMean_def, Fin.val_zero, Fin.val_one, hcell0, hcell1, meshStep_def]; norm_num
  have hdir_sq : dirichletSeminorm u ^ 2 = 4 := by
    dsimp [u]; rw [dirichletSeminorm_p1Expand_sq 2 hn c, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hpad0, hpad1, hpad2]; norm_num
  have hsum_sq : (∑ i : Fin 2, ∫ x in meshNode 2 i.1..meshNode 2 (i.1 + 1),
      (TauCeti.W1p.value (u : H1Unit) x) ^ 2) = ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 := by
    rw [← intervalIntegral_zero_one_eq_sum_cells (lin_intervalIntegrable_value_sq u) 2 hn,
      ← lin_norm_l2Unit_sq_eq_integral]
  have hsemi0 : p1OptSeminorm 2 hn u ^ 2 = 0 := by
    rw [p1OptSeminorm_sq_eq 2 hn u, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hcell0, hcell1, hmean, meshStep_def]; norm_num
  have hrel := (relateOptNorms 2 hn 0 u).2
  rw [optNorm_sq_eq_sub, p1OptNorm_sq, hsemi0, hdir_sq, hmean, meshStep_def] at hrel
  have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hinv_pi : ((1 / ((2 : ℕ) : ℝ)) / Real.pi) ^ 2 * 4 < 1 / 9 := by
    rw [Nat.cast_ofNat, div_pow, div_mul_eq_mul_div]
    have h1 : (1 / (2 : ℝ)) ^ 2 * 4 = 1 := by norm_num
    rw [h1]; exact one_div_lt_one_div_of_lt (by norm_num) hpi_sq
  have hnorm_lt : ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 < 1 / 2 := by linarith
  have hnorm_ge : (1 / 4 : ℝ) ≤ ‖TauCeti.W1p.value (u : H1Unit)‖ ^ 2 := by
    have h := sum_cellMean_sq_le_norm_sq 2 hn u
    rw [Nat.cast_ofNat, hcm_sum, hsum_sq] at h; exact h
  exact ⟨u, by rw [hcm_sum, hsum_sq]; linarith, by rw [hsum_sq]; linarith⟩

/-- Coefficient vector `U_j = C` on even `0`-based interior nodes (`x_1, x_3, …, x_{2m-1}`) and
`0` on odd `0`-based interior nodes (`x_2, x_4, …, x_{2m-2}`) for the zig-zag mode
(`L1175–1179`). -/
def zigzagVec (m : ℕ) (C : ℝ) : Fin (2 * m - 1) → ℝ := fun j ↦ if j.1 % 2 = 0 then C else 0

theorem zigzagVec_def (m : ℕ) (C : ℝ) :
    zigzagVec m C = fun j ↦ if j.1 % 2 = 0 then C else 0 := by rfl

@[simp] theorem zigzagVec_apply (m : ℕ) (C : ℝ) (j : Fin (2 * m - 1)) :
    zigzagVec m C j = if j.1 % 2 = 0 then C else 0 := by rfl

/-- **Even-mesh oscillatory zig-zag mode** `w_h = C ∑_{i=1}^m φ_{2i-1}` on `n = 2m` subintervals
(`L1174–1176`). -/
def zigzagMode (m : ℕ) (hm : 1 ≤ m) (C : ℝ) : H10Unit :=
  C • ∑ i : Fin m, hatH10 (2 * m) (by omega) ⟨2 * i.1, by omega⟩

theorem zigzagMode_def (m : ℕ) (hm : 1 ≤ m) (C : ℝ) :
    zigzagMode m hm C = C • ∑ i : Fin m, hatH10 (2 * m) (by omega) ⟨2 * i.1, by omega⟩ := by rfl

/-- Expansion identity `zigzagMode m hm C = p1Expand (2 * m) _ (zigzagVec m C)`. -/
theorem zigzagMode_eq_p1Expand (m : ℕ) (hm : 1 ≤ m) (C : ℝ) :
    zigzagMode m hm C = p1Expand (2 * m) (by omega) (zigzagVec m C) := by
  rw [zigzagMode_def, p1Expand_def, Finset.smul_sum]
  let s : Finset (Fin (2 * m - 1)) := Finset.univ.filter fun j ↦ j.1 % 2 = 0
  have hrhs : (∑ j : Fin (2 * m - 1), zigzagVec m C j • hatH10 (2 * m) (by omega) j) =
      ∑ j ∈ s, C • hatH10 (2 * m) (by omega) j := by
    rw [← Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by
      have hodd : j.1 % 2 ≠ 0 := fun hev ↦ hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, hev⟩)
      simp [zigzagVec_apply, hodd]]
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [zigzagVec_apply, (Finset.mem_filter.1 hj).2]
  rw [hrhs]
  exact Finset.sum_nbij' (fun i : Fin m ↦ (⟨2 * i.1, by omega⟩ : Fin (2 * m - 1)))
    (fun j ↦ ⟨j.1 / 2, by omega⟩)
    (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun i _ ↦ Fin.ext (by dsimp; omega))
    (fun j hj ↦ Fin.ext (by have := (Finset.mem_filter.1 hj).2; dsimp; omega)) (fun _ _ ↦ rfl)

/-- Trial-space membership `w_h ∈ p1TrialSpace (2 * m) _` (`L1174`). -/
theorem zigzagMode_mem (m : ℕ) (hm : 1 ≤ m) (C : ℝ) :
    zigzagMode m hm C ∈ p1TrialSpace (2 * m) (by omega) := by
  rw [zigzagMode_eq_p1Expand]; exact p1Expand_mem _ _ _

private lemma nodalPad_zigzagVec (m : ℕ) (hm : 1 ≤ m) (C : ℝ) {k : ℕ} (hk : k ≤ 2 * m) :
    nodalPad (2 * m) (zigzagVec m C) k = if k % 2 = 1 then C else 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [nodalPad_zero_index]
  · by_cases hkm : k = 2 * m
    · have hn : 1 ≤ 2 * m := by omega
      subst hkm; simp [nodalPad_self_index hn]
    · let j : Fin (2 * m - 1) := ⟨k - 1, by omega⟩
      have hkj : j.1 + 1 = k := by dsimp [j]; omega
      rw [← hkj, nodalPad_interior (2 * m) (zigzagVec m C) j, zigzagVec_apply]
      by_cases hj : j.1 % 2 = 0
      · have hk_odd : (j.1 + 1) % 2 = 1 := by omega
        simp [hj, hk_odd]
      · have hk_even : (j.1 + 1) % 2 ≠ 1 := by omega
        simp [hj, hk_even]

/-- Vanishing discrete convection seminorm `|w_h|_{*,h} = 0` of the zig-zag mode (`L1176`). -/
@[simp] theorem p1OptSeminorm_zigzagMode (m : ℕ) (hm : 1 ≤ m) (C : ℝ) :
    p1OptSeminorm (2 * m) (by omega) (zigzagMode m hm C) = 0 := by
  have hn : 1 ≤ 2 * m := by omega
  have hcell : ∀ i : Fin (2 * m),
      ∫ x in meshNode (2 * m) i.1..meshNode (2 * m) (i.1 + 1),
        TauCeti.W1p.value (zigzagMode m hm C : H1Unit) x = (meshStep (2 * m) / 2) * C := by
    intro i
    rw [zigzagMode_eq_p1Expand, integral_p1Expand_cell (2 * m) hn (zigzagVec m C) i,
      nodalPad_zigzagVec m hm C (by omega), nodalPad_zigzagVec m hm C (by omega)]
    by_cases hmod : i.1 % 2 = 1
    · have hnext : (i.1 + 1) % 2 ≠ 1 := by omega
      simp [hmod, hnext]
    · have hnext : (i.1 + 1) % 2 = 1 := by omega
      simp [hmod, hnext]
  have hmean : meanVal (zigzagMode m hm C) = C / 2 := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [← sum_cell_integral_eq_meanVal (2 * m) hn]
    simp_rw [hcell, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      meshStep_def, Nat.cast_mul, Nat.cast_ofNat]; field_simp
  rw [p1OptSeminorm_eq_zero_iff (2 * m) hn]
  intro i; rw [hcell i, hmean, meshStep_def]; ring

/-- Highly oscillatory `H¹₀` energy `|w_h|² = C² (2m)² = C² / h²` of the zig-zag mode
(`L1176`). -/
theorem dirichletSeminorm_zigzagMode_sq (m : ℕ) (hm : 1 ≤ m) (C : ℝ) :
    dirichletSeminorm (zigzagMode m hm C) ^ 2 = C ^ 2 * ((2 * m : ℕ) : ℝ) ^ 2 := by
  have hn : 1 ≤ 2 * m := by omega
  rw [zigzagMode_eq_p1Expand, dirichletSeminorm_p1Expand_sq (2 * m) hn (zigzagVec m C)]
  have hterm : ∀ i : Fin (2 * m), ((2 * m : ℕ) : ℝ) *
      (nodalPad (2 * m) (zigzagVec m C) (i.1 + 1) - nodalPad (2 * m) (zigzagVec m C) i.1) ^ 2 =
      ((2 * m : ℕ) : ℝ) * C ^ 2 := by
    intro i
    rw [nodalPad_zigzagVec m hm C (by omega), nodalPad_zigzagVec m hm C (by omega)]
    by_cases hmod : i.1 % 2 = 1
    · have hnext : (i.1 + 1) % 2 ≠ 1 := by omega
      simp [hmod, hnext]
    · have hnext : (i.1 + 1) % 2 = 1 := by omega
      simp [hmod, hnext]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Discrete convection-matrix kernel property of the zig-zag mode** (`L1178–1179`):
`C *ᵥ zigzagVec m C₀ = 0`, so adding `c • zigzagVec m C₀` leaves `C U = F` invariant. -/
theorem convectionMatrix_mulVec_zigzagVec (m : ℕ) (C : ℝ) :
    convectionMatrix (2 * m - 1) *ᵥ zigzagVec m C = 0 := by
  ext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  by_cases hr : r.1 % 2 = 0
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [convectionMatrix_apply, zigzagVec_apply]
    by_cases h1 : r.1 + 1 = j.1
    · have hj : j.1 % 2 ≠ 0 := by omega
      simp [h1, hj]
    · by_cases h2 : j.1 + 1 = r.1
      · have hj : j.1 % 2 ≠ 0 := by omega
        simp [h1, h2, hj]
      · simp [h1, h2]
  · let j_prev : Fin (2 * m - 1) := ⟨r.1 - 1, by omega⟩
    let j_next : Fin (2 * m - 1) := ⟨r.1 + 1, by omega⟩
    have hne : j_prev ≠ j_next := fun h ↦ by
      have := congrArg Fin.val h; dsimp [j_prev, j_next] at this; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_prev),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ j_next⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase j_prev).erase j_next,
        convectionMatrix (2 * m - 1) r j * zigzagVec m C j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_ne_next : j ≠ j_next := (Finset.mem_erase.1 hj).1
      have hj_ne_prev : j ≠ j_prev := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
      have h1 : r.1 + 1 ≠ j.1 := fun h ↦ hj_ne_next (Fin.ext (by dsimp [j_next]; omega))
      have h2 : j.1 + 1 ≠ r.1 := fun h ↦ hj_ne_prev (Fin.ext (by dsimp [j_prev]; omega))
      simp [convectionMatrix_apply, h1, h2]
    have hp2 : j_prev.1 + 1 = r.1 := by dsimp [j_prev]; omega
    have hp_even : j_prev.1 % 2 = 0 := by dsimp [j_prev]; omega
    have hn1 : r.1 + 1 = j_next.1 := rfl
    have hn_even : j_next.1 % 2 = 0 := by dsimp [j_next]; omega
    have hne_val : j_next.1 ≠ j_prev.1 := by dsimp [j_prev, j_next]; omega
    rw [hrest, add_zero, convectionMatrix_apply, convectionMatrix_apply, zigzagVec_apply,
      zigzagVec_apply]; simp [hp2, hp_even, hn1, hn_even, hne_val]

theorem convectionMatrix_mulVec_add_zigzagVec (m : ℕ) (U : Fin (2 * m - 1) → ℝ) (c C : ℝ) :
    convectionMatrix (2 * m - 1) *ᵥ (U + c • zigzagVec m C) =
      convectionMatrix (2 * m - 1) *ᵥ U := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, convectionMatrix_mulVec_zigzagVec, smul_zero,
    add_zero]

end Papers.arxiv_2402_03314

end
