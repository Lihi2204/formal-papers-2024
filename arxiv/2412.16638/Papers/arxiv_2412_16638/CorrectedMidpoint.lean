module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivo Dravins, Marcel Koch, Victoria Griehl, and Katharina Kormann, "Performance evaluation of
mixed-precision Runge--Kutta methods for the solution of partial differential equations",
arXiv:2412.16638 (v1), https://arxiv.org/abs/2412.16638. Original paper copyright (c) 2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.TimeIntegration.CorrectedMidpoint
public import PaperLib.NumericalAnalysis.TimeIntegration.SplitRungeKutta

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Corrected Implicit Midpoint Method and Mixed-Precision Linear Iterations

Formalization of Sections 2.0--2.1 and Appendix A of Dravins, Koch, Griehl, and Kormann
(`arXiv:2412.16638v1`), covering:
- the slope-variable vs. stage-value Runge--Kutta equivalence
  (`IsSlopeSolutionNonauto`, `isSlopeSolutionNonauto_iff_isStageSolutionNonauto`);
- the split mixed-precision $n$-stage corrected implicit midpoint tableau
  `correctedMidpointSplitTableau`, matching Figure 1 at $n = 1, 2, 3$ and identifying the combined
  tableau with `ButcherTableau.correctedMidpoint n`;
- quadrature-stage decoupling $b_i a^{\varepsilon}_{ij} = 0$ for $n \ge 2$ (giving
  $\mathcal{O}(\varepsilon |\tau|^3)$ perturbation bounds without smoothness of $f^\varepsilon - f$)
  versus non-decoupling at $n = 1$;
- full equivalence with the explicit 3-step mixed-precision algorithm (`implicitmid` and explicit
  corrector steps);
- spectral-radius convergence ($\rho((\tau / 2) K) < 1$) and divergence
  ($\rho((\tau / 2) K) > 1$) of the corrector fixed-point iteration on semi-discrete linear ODEs
  $d\mathbf{u}/dt = K \mathbf{u}$;
- arbitrary-step $A$-stability for `(correctedMidpointSplitTableau n).toButcherTableau` and the
  verified repair of the $k = 0$ induction base-case typo in Appendix A.

## Main declarations

- `slopeOutNonauto`, `IsSlopeSolutionNonauto`, `isSlopeSolutionNonauto_iff_isStageSolutionNonauto`.
- `correctedMidpointSplitTableau`, `correctedMidpointSplitTableau_toButcherTableau`,
  `correctedMidpointSplitTableau_two_eq_decoupledMidpointSplitTableau`,
  `correctedMidpointSplitTableau_decoupled`, `not_correctedMidpointSplitTableau_one_decoupled`,
  `norm_correctedMidpointSplitTableau_splitStep_sub_rkStep_le`.
- `isSplitStageSolution_correctedMidpointSplitTableau_iff`,
  `stageOut_correctedMidpointSplitTableau_eq`,
  `splitStep_correctedMidpointSplitTableau_eq_correctedMidpointStep`.
- `tendsto_correctedMidpointIter_of_spectralRadius_lt_one`,
  `diverges_correctedMidpointIter_of_spectralRadius_gt_one`.
- `correctedMidpointSplitTableau_isAStable`, `norm_div_add_two_sub_two_le_one_iff`,
  `appendixA_base_case_printed_rhs_ne`, `appendixA_base_case_repaired`.

## Source correspondence

- `Sections/mixedRK.tex`: eq. `(2)` (`RKstep`), Figure 1 (`fig_Aq_rat`), eq. `(3)`
  (`implicitmid`), 3-step algorithm, second-order consistency, and semi-discrete spectral-radius
  divergence criterion.
- `Sections/AppendixA.tex`: explicit stability-pencil inversion, eq. `(veceq_Stab)`, arbitrary-$n$
  $A$-stability proof, and the $k = 0$ induction typo at line 56.
-/

public section

namespace Papers.arxiv_2412_16638

open Filter Polynomial
open scoped Matrix NNReal ENNReal Topology

/-! ### Slope-Form vs. Stage-Value Runge--Kutta Equivalence -/

section SlopeForm

variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Slope-form Runge--Kutta readout `y₀ + h • ∑ i, b_i • K_i` (`Sections/mixedRK.tex`, eq. `(2)`).
-/
@[nolint defsWithUnderscore]
def slopeOutNonauto (T : ButcherTableau s) (h : ℝ) (y₀ : E) (K : Fin s → E) : E :=
  y₀ + h • ∑ i : Fin s, T.weights i • K i

/-- Definitional unfolding of `slopeOutNonauto`. -/
lemma slopeOutNonauto_def (T : ButcherTableau s) (h : ℝ) (y₀ : E) (K : Fin s → E) :
    slopeOutNonauto T h y₀ K = y₀ + h • ∑ i : Fin s, T.weights i • K i := by rfl

/-- Evaluation formula for `slopeOutNonauto`. -/
@[grind =] lemma slopeOutNonauto_apply (T : ButcherTableau s) (h : ℝ) (y₀ : E)
    (K : Fin s → E) :
    slopeOutNonauto T h y₀ K = y₀ + h • ∑ i : Fin s, T.weights i • K i := by rfl

/-- Slope-form Runge--Kutta stage system: `K_i = f (t₀ + h * c_i) (y₀ + h • ∑ j, a_{ij} • K_j)`.
-/
@[nolint defsWithUnderscore]
def IsSlopeSolutionNonauto (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E)
    (K : Fin s → E) : Prop :=
  ∀ i : Fin s, K i = f (t₀ + h * T.nodes i) (y₀ + h • ∑ j : Fin s, T.matrix i j • K j)

/-- Definitional unfolding of `IsSlopeSolutionNonauto`. -/
lemma isSlopeSolutionNonauto_def (T : ButcherTableau s) (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E)
    (K : Fin s → E) :
    IsSlopeSolutionNonauto T f t₀ h y₀ K =
      ∀ i : Fin s, K i = f (t₀ + h * T.nodes i) (y₀ + h • ∑ j : Fin s, T.matrix i j • K j) := by
  rfl

/-- Characterization of `IsSlopeSolutionNonauto`. -/
@[grind =] lemma isSlopeSolutionNonauto_iff {T : ButcherTableau s} {f : ℝ → E → E}
    {t₀ h : ℝ} {y₀ : E} {K : Fin s → E} :
    IsSlopeSolutionNonauto T f t₀ h y₀ K ↔
      ∀ i : Fin s, K i = f (t₀ + h * T.nodes i) (y₀ + h • ∑ j : Fin s, T.matrix i j • K j) := by
  exact Iff.rfl

/-- **Exact equivalence between slope-form and stage-value Runge--Kutta formulations**:
for any tableau `T` and vector field `f`, `K ↦ (i ↦ y₀ + h • ∑ j, a_{ij} • K_j)` and
`Y ↦ (i ↦ f (t₀ + h * c_i) (Y i))` restrict to mutually inverse bijections between slope
solutions `IsSlopeSolutionNonauto` and stage solutions `IsStageSolutionNonauto`, preserving the
one-step readout `slopeOutNonauto T h y₀ K = T.stageOutNonauto f t₀ h y₀ Y`. -/
theorem isSlopeSolutionNonauto_iff_isStageSolutionNonauto (T : ButcherTableau s) (f : ℝ → E → E)
    (t₀ h : ℝ) (y₀ : E) :
    (∀ K : Fin s → E, IsSlopeSolutionNonauto T f t₀ h y₀ K →
      let Y : Fin s → E := fun i ↦ y₀ + h • ∑ j : Fin s, T.matrix i j • K j
      T.IsStageSolutionNonauto f t₀ h y₀ Y ∧
        (∀ i : Fin s, K i = f (t₀ + h * T.nodes i) (Y i)) ∧
        slopeOutNonauto T h y₀ K = T.stageOutNonauto f t₀ h y₀ Y) ∧
    (∀ Y : Fin s → E, T.IsStageSolutionNonauto f t₀ h y₀ Y →
      let K : Fin s → E := fun i ↦ f (t₀ + h * T.nodes i) (Y i)
      IsSlopeSolutionNonauto T f t₀ h y₀ K ∧
        (∀ i : Fin s, Y i = y₀ + h • ∑ j : Fin s, T.matrix i j • K j) ∧
        slopeOutNonauto T h y₀ K = T.stageOutNonauto f t₀ h y₀ Y) := by
  refine ⟨fun K hK ↦ ?_, fun Y hY ↦ ?_⟩
  · dsimp only
    have hKf : ∀ i : Fin s, K i = f (t₀ + h * T.nodes i)
        (y₀ + h • ∑ j : Fin s, T.matrix i j • K j) := fun i ↦ hK i
    refine ⟨?_, hKf, ?_⟩
    · rw [ButcherTableau.isStageSolutionNonauto_iff_forall]
      intro i
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hKf j]
    · rw [slopeOutNonauto_apply, ButcherTableau.stageOutNonauto_apply]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hKf i]
  · dsimp only
    have hYe : ∀ i : Fin s, y₀ + h • ∑ j : Fin s, T.matrix i j •
        f (t₀ + h * T.nodes j) (Y j) = Y i := ButcherTableau.isStageSolutionNonauto_iff_forall.mp hY
    refine ⟨fun i ↦ ?_, fun i ↦ (hYe i).symm, rfl⟩
    rw [hYe i]

end SlopeForm

/-! ### Split $n$-Stage Corrected Implicit Midpoint Tableau and Figure 1 -/

section CorrectedMidpointSplit

/-- Split mixed-precision `n`-stage corrected implicit midpoint tableau
(`Sections/mixedRK.tex`, Figure 1): `lowMatrix` holds the sole implicit low-precision entry
`a_{0,0}^ε = 1 / 2`, `highMatrix` holds the subdiagonal high-precision explicit corrector entries
`a_{j+1, j} = 1 / 2`, `weights` puts `1` on the final stage `n - 1`, and `nodes` are `1 / 2`. -/
@[nolint defsWithUnderscore]
noncomputable def correctedMidpointSplitTableau (n : ℕ) : SplitButcherTableau n where
  highMatrix := Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (1 / 2 : ℝ) else 0
  lowMatrix := Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (1 / 2 : ℝ) else 0
  weights := fun i ↦ if i.1 + 1 = n then 1 else 0
  nodes := fun _ ↦ 1 / 2

/-- Definitional unfolding of `correctedMidpointSplitTableau`. -/
lemma correctedMidpointSplitTableau_def (n : ℕ) :
    correctedMidpointSplitTableau n =
      ⟨Matrix.of fun i j ↦ if i.1 = j.1 + 1 then (1 / 2 : ℝ) else 0,
       Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 0 then (1 / 2 : ℝ) else 0,
       fun i ↦ if i.1 + 1 = n then 1 else 0,
       fun _ ↦ 1 / 2⟩ := by rfl

/-- Entrywise evaluation of `(correctedMidpointSplitTableau n).highMatrix`. -/
@[simp, grind =] lemma correctedMidpointSplitTableau_highMatrix_apply (n : ℕ) (i j : Fin n) :
    (correctedMidpointSplitTableau n).highMatrix i j =
      if i.1 = j.1 + 1 then (1 / 2 : ℝ) else 0 := by rfl

/-- Entrywise evaluation of `(correctedMidpointSplitTableau n).lowMatrix`. -/
@[simp, grind =] lemma correctedMidpointSplitTableau_lowMatrix_apply (n : ℕ) (i j : Fin n) :
    (correctedMidpointSplitTableau n).lowMatrix i j =
      if i.1 = 0 ∧ j.1 = 0 then (1 / 2 : ℝ) else 0 := by rfl

/-- Componentwise evaluation of `(correctedMidpointSplitTableau n).weights`. -/
@[simp, grind =] lemma correctedMidpointSplitTableau_weights_apply (n : ℕ) (i : Fin n) :
    (correctedMidpointSplitTableau n).weights i = if i.1 + 1 = n then 1 else 0 := by rfl

/-- Componentwise evaluation of `(correctedMidpointSplitTableau n).nodes`. -/
@[simp, grind =] lemma correctedMidpointSplitTableau_nodes_apply (n : ℕ) (i : Fin n) :
    (correctedMidpointSplitTableau n).nodes i = 1 / 2 := by rfl

/-- The combined Butcher tableau of `correctedMidpointSplitTableau n` coincides identically with
`ButcherTableau.correctedMidpoint n`. -/
@[simp, grind =] theorem correctedMidpointSplitTableau_toButcherTableau (n : ℕ) :
    (correctedMidpointSplitTableau n).toButcherTableau = ButcherTableau.correctedMidpoint n := by
  ext i j
  · simp only [SplitButcherTableau.toButcherTableau_matrix, Matrix.add_apply,
      correctedMidpointSplitTableau_highMatrix_apply,
      correctedMidpointSplitTableau_lowMatrix_apply,
      ButcherTableau.correctedMidpoint_matrix_apply]
    by_cases h0 : i.1 = 0 ∧ j.1 = 0
    · have hsucc : i.1 ≠ j.1 + 1 := by omega
      simp [h0]
    · by_cases hsucc : i.1 = j.1 + 1 <;> simp [h0, hsucc]
  · simp
  · simp

private lemma correctedMidpointSplitTableau_low_row_abs_sum (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, ‖(correctedMidpointSplitTableau n).lowMatrix i j‖₊ =
      if i.1 = 0 then (1 / 2 : NNReal) else 0 := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · rw [ite_eq_left hi0, Finset.sum_eq_single ⟨0, i.pos⟩]
    · simp only [correctedMidpointSplitTableau_lowMatrix_apply, hi0, and_self, ↓reduceIte]
      apply NNReal.coe_injective
      simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    · intro j _ hj
      have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
      simp [hi0, hj0]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right hi_pos.ne']
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi_pos.ne']

/-- For every `n ≥ 1`, the low-precision row-sum norm of `correctedMidpointSplitTableau n` equals
`1 / 2`. -/
@[simp, grind =] theorem correctedMidpointSplitTableau_lowRowSumNorm (n : ℕ) [NeZero n] :
    (correctedMidpointSplitTableau n).lowRowSumNorm = 1 / 2 := by
  rw [SplitButcherTableau.lowRowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin n ↦
      ∑ j : Fin n, ‖(correctedMidpointSplitTableau n).lowMatrix i j‖₊) = (1 / 2 : NNReal) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · rw [correctedMidpointSplitTableau_low_row_abs_sum]
      split_ifs <;> simp
    · have h0 := correctedMidpointSplitTableau_low_row_abs_sum n 0
      simp only [Fin.val_zero, ↓reduceIte] at h0
      exact h0 ▸ Finset.le_sup (f := fun i : Fin n ↦
        ∑ j : Fin n, ‖(correctedMidpointSplitTableau n).lowMatrix i j‖₊) (Finset.mem_univ 0)
  rw [hsup]
  norm_num

private lemma correctedMidpointSplitTableau_high_row_abs_sum (n : ℕ) (i : Fin n) :
    ∑ j : Fin n, ‖(correctedMidpointSplitTableau n).highMatrix i j‖₊ =
      if 0 < i.1 then (1 / 2 : NNReal) else 0 := by
  rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
  · rw [ite_eq_right (by omega)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi0]
  · let prev : Fin n := ⟨i.1 - 1, by omega⟩
    rw [ite_eq_left hi_pos, Finset.sum_eq_single prev]
    · simp only [correctedMidpointSplitTableau_highMatrix_apply, prev, Nat.sub_add_cancel hi_pos,
        ↓reduceIte]
      apply NNReal.coe_injective
      simp only [coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
    · intro j _ hj
      have hj_ne : i.1 ≠ j.1 + 1 := fun h ↦ hj (Fin.ext (by dsimp [prev]; omega))
      simp [hj_ne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- The high-precision row-sum norm of `correctedMidpointSplitTableau n` equals `1 / 2` for `2 ≤ n`
and `0` for `n < 2`. -/
@[simp, grind =] theorem correctedMidpointSplitTableau_highRowSumNorm (n : ℕ) :
    (correctedMidpointSplitTableau n).highRowSumNorm = if 2 ≤ n then 1 / 2 else 0 := by
  rw [SplitButcherTableau.highRowSumNorm_def]
  by_cases hn : 2 ≤ n
  · rw [ite_eq_left hn]
    have hsup : (Finset.univ.sup fun i : Fin n ↦
        ∑ j : Fin n, ‖(correctedMidpointSplitTableau n).highMatrix i j‖₊) = (1 / 2 : NNReal) := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
      · rw [correctedMidpointSplitTableau_high_row_abs_sum]
        split_ifs <;> simp
      · let i1 : Fin n := ⟨1, by omega⟩
        have h1 := correctedMidpointSplitTableau_high_row_abs_sum n i1
        simp only [i1, zero_lt_one, ↓reduceIte] at h1
        exact h1 ▸ Finset.le_sup (f := fun i : Fin n ↦
          ∑ j : Fin n, ‖(correctedMidpointSplitTableau n).highMatrix i j‖₊) (Finset.mem_univ i1)
    rw [hsup]
    norm_num
  · rw [ite_eq_right hn]
    have hsup : (Finset.univ.sup fun i : Fin n ↦
        ∑ j : Fin n, ‖(correctedMidpointSplitTableau n).highMatrix i j‖₊) = 0 := by
      refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) bot_le
      have hi0 : i.1 = 0 := by omega
      rw [correctedMidpointSplitTableau_high_row_abs_sum, hi0]
      simp
    rw [hsup]
    norm_num

/-- Figure 1 (left) explicit identification for $n = 1$ (implicit midpoint without correction). -/
theorem correctedMidpointSplitTableau_one_matrices :
    (correctedMidpointSplitTableau 1).highMatrix = 0 ∧
      (correctedMidpointSplitTableau 1).lowMatrix 0 0 = 1 / 2 ∧
      (correctedMidpointSplitTableau 1).weights 0 = 1 ∧
      (correctedMidpointSplitTableau 1).toButcherTableau = implicitMidpointTableau := by
  refine ⟨?_, by simp, by simp, ?_⟩
  · ext i j
    fin_cases i; fin_cases j; simp
  · rw [correctedMidpointSplitTableau_toButcherTableau,
      ButcherTableau.correctedMidpoint_one_eq_implicitMidpointTableau]

/-- Figure 1 (middle) explicit identification for $n = 2$: `correctedMidpointSplitTableau 2` agrees
definitionally with `decoupledMidpointSplitTableau`. -/
theorem correctedMidpointSplitTableau_two_eq_decoupledMidpointSplitTableau :
    correctedMidpointSplitTableau 2 = decoupledMidpointSplitTableau := by
  ext i j
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> simp
  · fin_cases i <;> simp

/-- Figure 1 (right) explicit identification for $n = 3$ (two explicit corrector steps). -/
theorem correctedMidpointSplitTableau_three_matrices :
    (correctedMidpointSplitTableau 3).lowMatrix =
      Matrix.of (fun i j : Fin 3 ↦ match i.1, j.1 with | 0, 0 => 1 / 2 | _, _ => 0) ∧
    (correctedMidpointSplitTableau 3).highMatrix =
      Matrix.of (fun i j : Fin 3 ↦
        match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | _, _ => 0) ∧
    ((correctedMidpointSplitTableau 3).weights 0 = 0 ∧
      (correctedMidpointSplitTableau 3).weights 1 = 0 ∧
      (correctedMidpointSplitTableau 3).weights 2 = 1) := by
  refine ⟨?_, ?_, by simp, by simp, by simp⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For every $n \ge 2$, the corrected implicit midpoint tableau satisfies the exact
quadrature-stage decoupling condition $b_i a^{(\varepsilon)}_{ij} = 0$. -/
theorem correctedMidpointSplitTableau_decoupled {n : ℕ} (hn : 2 ≤ n) :
    ∀ i j : Fin n,
      (correctedMidpointSplitTableau n).weights i *
        (correctedMidpointSplitTableau n).lowMatrix i j = 0 := by
  intro i j
  simp only [correctedMidpointSplitTableau_weights_apply,
    correctedMidpointSplitTableau_lowMatrix_apply]
  by_cases hi0 : i.1 = 0
  · have hne : i.1 + 1 ≠ n := by omega
    simp [hne]
  · simp [hi0]

/-- At $n = 1$ (no correction steps), decoupling fails because
$b_0 a^{(\varepsilon)}_{0,0} = 1 / 2$. -/
theorem not_correctedMidpointSplitTableau_one_decoupled :
    ¬ ∀ i j : Fin 1,
      (correctedMidpointSplitTableau 1).weights i *
        (correctedMidpointSplitTableau 1).lowMatrix i j = 0 := fun h ↦ by
  have h00 := h 0 0
  norm_num at h00

/-- For every $n \ge 2$, the split mixed-precision corrected midpoint step satisfies the cubic
Grant-type perturbation bound $\mathcal{O}(\varepsilon |\tau|^3)$ without requiring smoothness of
`fPert - f` (`Sections/mixedRK.tex`, Section 2.1). -/
theorem norm_correctedMidpointSplitTableau_splitStep_sub_rkStep_le {n : ℕ} (hn : 2 ≤ n)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f fPert : E → E} {L Lp θ θp ε τ : ℝ} (hL : 0 ≤ L) (hLp : 0 ≤ Lp) (hε : 0 ≤ ε)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) (hθp : θp ∈ Set.Ico (0 : ℝ) 1)
    (hτ : |τ| * (correctedMidpointSplitTableau n).toButcherTableau.rowSumNorm * L ≤ θ)
    (hτp : |τ| * ((correctedMidpointSplitTableau n).highRowSumNorm * L +
      (correctedMidpointSplitTableau n).lowRowSumNorm * Lp) ≤ θp)
    (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖)
    (hpert : ∀ y : E, ‖fPert y - f y‖ ≤ ε) (uₙ : E) :
    ‖(correctedMidpointSplitTableau n).splitStep hf hfPert hL hLp hθp hτp uₙ -
        (correctedMidpointSplitTableau n).toButcherTableau.rkStep hf hL hθ hτ uₙ‖ ≤
      (1 - θ)⁻¹ / 4 * L ^ 2 * ε * |τ| ^ 3 := by
  have : NeZero n := ⟨by omega⟩
  have hbound := (correctedMidpointSplitTableau n).norm_splitStep_sub_rkStep_order_three_le
    hL hLp hε hθ hθp hτ hτp hf hfPert hpert (correctedMidpointSplitTableau_decoupled hn) uₙ
  have hw : (correctedMidpointSplitTableau n).toButcherTableau.weightNorm = 1 := by
    rw [correctedMidpointSplitTableau_toButcherTableau, ButcherTableau.correctedMidpoint_weightNorm]
  rw [hw, correctedMidpointSplitTableau_highRowSumNorm, ite_eq_left hn,
    correctedMidpointSplitTableau_lowRowSumNorm] at hbound
  exact hbound.trans_eq (by ring)

/-- Classical order 2 and non-order 3 for `(correctedMidpointSplitTableau n).toButcherTableau`
(`n ≥ 1`, `Sections/mixedRK.tex`, line 79). -/
theorem correctedMidpointSplitTableau_order_two_and_not_three (n : ℕ) [NeZero n] :
    (correctedMidpointSplitTableau n).toButcherTableau.IsOrderTwo ∧
      ¬ (correctedMidpointSplitTableau n).toButcherTableau.IsOrderThree := by
  rw [correctedMidpointSplitTableau_toButcherTableau]
  exact ⟨ButcherTableau.correctedMidpoint_isOrderTwo n,
    ButcherTableau.not_correctedMidpoint_isOrderThree n⟩

end CorrectedMidpointSplit

/-! ### Equivalence with the 3-Step Algorithm (`implicitmid` + Corrector Iterations) -/

section StepwiseAlgorithm

section Algebraic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- **Characterization of the 3-step mixed-precision corrected midpoint algorithm**
(`Sections/mixedRK.tex`, lines 63--77, eq. `(3)`): a stage tuple `Y` solves the split stage system
of `correctedMidpointSplitTableau n` if and only if Step 1 holds
(`Y 0 = uₙ + (τ / 2) • fPert (Y 0)`) and Step 2 iterates high-precision `f`
(`Y i = correctedMidpointIter f τ uₙ (Y 0) i.1`). -/
theorem isSplitStageSolution_correctedMidpointSplitTableau_iff (n : ℕ) [NeZero n]
    (f fPert : E → E) (τ : ℝ) (uₙ : E) (Y : Fin n → E) :
    (correctedMidpointSplitTableau n).IsSplitStageSolution f fPert τ uₙ Y ↔
      Y 0 = uₙ + (τ / 2) • fPert (Y 0) ∧
        ∀ i : Fin n, Y i = ButcherTableau.correctedMidpointIter f τ uₙ (Y 0) i.1 := by
  rw [SplitButcherTableau.isSplitStageSolution_iff_forall]
  refine ⟨fun hY ↦ ?_, fun ⟨h0, hall⟩ i ↦ ?_⟩
  · have h0_eq : Y 0 = uₙ + (τ / 2) • fPert (Y 0) := by
      have h0_raw := hY 0
      rw [Finset.sum_eq_single 0] at h0_raw
      · simp only [correctedMidpointSplitTableau_highMatrix_apply,
          correctedMidpointSplitTableau_lowMatrix_apply, Fin.val_zero, Nat.zero_ne_add_one,
          ↓reduceIte, zero_smul, and_self, zero_add, smul_smul] at h0_raw
        rw [show τ * (1 / 2 : ℝ) = τ / 2 by ring] at h0_raw
        exact h0_raw.symm
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj0]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    refine ⟨h0_eq, fun i ↦ ?_⟩
    suffices hrec : ∀ k : ℕ, ∀ m : Fin n, m.1 = k →
        Y m = ButcherTableau.correctedMidpointIter f τ uₙ (Y 0) m.1 from hrec i.1 i rfl
    intro k
    induction k with
    | zero =>
      intro m hm
      have hm0 : m = 0 := Fin.ext hm
      subst hm0
      simp
    | succ r ih =>
      intro m hm
      let prev : Fin n := ⟨r, by omega⟩
      have hm_raw := hY m
      rw [Finset.sum_eq_single prev] at hm_raw
      · simp only [correctedMidpointSplitTableau_highMatrix_apply,
          correctedMidpointSplitTableau_lowMatrix_apply, prev, hm, ↓reduceIte,
          Nat.succ_ne_zero, false_and, zero_smul, add_zero, smul_smul] at hm_raw
        rw [show τ * (1 / 2 : ℝ) = τ / 2 by ring, ih prev rfl] at hm_raw
        rw [hm, ButcherTableau.correctedMidpointIter_succ, ← hm_raw]
      · intro j _ hj
        have hjr : j.1 ≠ r := fun h ↦ hj (Fin.ext h)
        have hne_succ : m.1 ≠ j.1 + 1 := by omega
        have hne_zero : m.1 ≠ 0 := by omega
        simp [hne_succ, hne_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rcases Nat.eq_zero_or_pos i.1 with hi0 | hi_pos
    · rw [Finset.sum_eq_single ⟨0, i.pos⟩]
      · simp only [correctedMidpointSplitTableau_highMatrix_apply,
          correctedMidpointSplitTableau_lowMatrix_apply, hi0, Nat.zero_ne_add_one, ↓reduceIte,
          zero_smul, and_self, zero_add, smul_smul, hall ⟨0, i.pos⟩,
          ButcherTableau.correctedMidpointIter_zero]
        have hi_eq : i = 0 := Fin.ext hi0
        rw [show τ * (1 / 2 : ℝ) = τ / 2 by ring, ← h0, hi_eq, hall 0]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hi0, hj0]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · let prev : Fin n := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single prev]
      · simp only [correctedMidpointSplitTableau_highMatrix_apply,
          correctedMidpointSplitTableau_lowMatrix_apply, prev, Nat.sub_add_cancel hi_pos,
          ↓reduceIte, hi_pos.ne', false_and, zero_smul, add_zero, smul_smul,
          hall prev, hall i]
        rw [show τ * (1 / 2 : ℝ) = τ / 2 by ring, ← ButcherTableau.correctedMidpointIter_succ,
          Nat.sub_add_cancel hi_pos]
      · intro j _ hj
        have hj_ne : i.1 ≠ j.1 + 1 := fun h ↦ hj (Fin.ext (by dsimp [prev]; omega))
        simp [hi_pos.ne', hj_ne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Step 3 readout of the 3-step algorithm agrees unconditionally with `correctedMidpointStep`. -/
theorem stageOut_correctedMidpointSplitTableau_eq (n : ℕ) [NeZero n] (f : E → E) (τ : ℝ)
    (uₙ y₀ : E) :
    (correctedMidpointSplitTableau n).toButcherTableau.stageOut f τ uₙ
        (fun i : Fin n ↦ ButcherTableau.correctedMidpointIter f τ uₙ y₀ i.1) =
      ButcherTableau.correctedMidpointStep n f τ uₙ y₀ := by
  rw [correctedMidpointSplitTableau_toButcherTableau]
  exact ButcherTableau.stageOut_correctedMidpointIter_eq n f τ uₙ y₀

end Algebraic

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Under Banach contraction bounds for `f` and `fPert`, `splitStep` for
`correctedMidpointSplitTableau n` coincides with `correctedMidpointStep` initialized at the unique
Step 1 fixed point of `y₀ = uₙ + (τ / 2) • fPert y₀`. -/
theorem splitStep_correctedMidpointSplitTableau_eq_correctedMidpointStep (n : ℕ) [NeZero n]
    {f fPert : E → E} {L Lp θ : ℝ} (hf : ∀ u v : E, ‖f u - f v‖ ≤ L * ‖u - v‖)
    (hfPert : ∀ u v : E, ‖fPert u - fPert v‖ ≤ Lp * ‖u - v‖) (hL : 0 ≤ L) (hLp : 0 ≤ Lp)
    (hθ : θ ∈ Set.Ico (0 : ℝ) 1) {τ : ℝ}
    (hτ : |τ| * ((correctedMidpointSplitTableau n).highRowSumNorm * L +
      (correctedMidpointSplitTableau n).lowRowSumNorm * Lp) ≤ θ)
    (uₙ : E) :
    let y₀ := (correctedMidpointSplitTableau n).splitStages hf hfPert hL hLp hθ hτ uₙ 0
    y₀ = uₙ + (τ / 2) • fPert y₀ ∧
      (correctedMidpointSplitTableau n).splitStep hf hfPert hL hLp hθ hτ uₙ =
        ButcherTableau.correctedMidpointStep n f τ uₙ y₀ := by
  intro y₀
  have hsol := (correctedMidpointSplitTableau n).isSplitStageSolution_splitStages
    hf hfPert hL hLp hθ hτ uₙ
  obtain ⟨h0, hall⟩ :=
    (isSplitStageSolution_correctedMidpointSplitTableau_iff n f fPert τ uₙ _).mp hsol
  refine ⟨h0, ?_⟩
  rw [SplitButcherTableau.splitStep_def]
  dsimp only
  rw [show (correctedMidpointSplitTableau n).splitStages hf hfPert hL hLp hθ hτ uₙ =
      fun i : Fin n ↦ ButcherTableau.correctedMidpointIter f τ uₙ y₀ i.1 from funext hall]
  exact stageOut_correctedMidpointSplitTableau_eq n f τ uₙ y₀

end Banach

end StepwiseAlgorithm

/-! ### Semi-Discrete Linear ODE Convergence & Spectral-Radius Divergence -/

section SpectralRadiusCorrector

open scoped Matrix.Norms.L2Operator

private lemma complex_mulVec_ofReal_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : Fin d → ℝ) (i : Fin d) :
    (M.map Complex.ofReal *ᵥ (fun j ↦ (v j : ℂ))) i = ((M *ᵥ v) i : ℂ) := by
  simp [Matrix.mulVec, dotProduct]

private lemma resolvent_isUnit_one_sub_of_spectralRadius_lt_one {I : Type*} [Fintype I]
    [DecidableEq I] {T : Matrix I I ℂ} (hrho : spectralRadius ℂ T < 1) : IsUnit (1 - T) := by
  simpa [resolventSet, spectrum, Algebra.algebraMap_eq_smul_one] using
    (spectrum.mem_resolventSet_of_spectralRadius_lt (by simpa using hrho) :
      (1 : ℂ) ∈ resolventSet ℂ T)

private lemma isUnit_of_isUnit_map_ofReal {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (hM : IsUnit (M.map Complex.ofReal)) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det] at hM ⊢
  have hmap : (M.map Complex.ofReal).det = (M.det : ℂ) := by
    change (Complex.ofRealHom.mapMatrix M).det = Complex.ofRealHom M.det
    exact (RingHom.map_det Complex.ofRealHom M).symm
  rw [hmap, isUnit_iff_ne_zero, Complex.ofReal_ne_zero] at hM
  exact isUnit_iff_ne_zero.mpr hM

private lemma inv_map_ofReal {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (hM : IsUnit M) : (M.map Complex.ofReal)⁻¹ = M⁻¹.map Complex.ofReal := by
  refine Matrix.inv_eq_right_inv ?_
  change Complex.ofRealHom.mapMatrix M * Complex.ofRealHom.mapMatrix M⁻¹ = 1
  rw [← map_mul, Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp hM), map_one]

/-- **Spectral-radius convergence for semi-discrete linear ODEs** $d\mathbf{u}/dt = K\mathbf{u}$
(`Sections/mixedRK.tex`, lines 79--83): whenever $\rho((\tau / 2) K) < 1$, the matrix
$I - (\tau / 2) K$ is invertible, `y_star = (1 - (τ / 2) • K)⁻¹ *ᵥ uₙ` is the unique fixed
point of Step 1, and `correctedMidpointIter (fun y ↦ K *ᵥ y) τ uₙ y₀` converges to `y_star`
for every initial guess `y₀ : Fin d → ℝ`. -/
theorem tendsto_correctedMidpointIter_of_spectralRadius_lt_one {d : ℕ}
    (K : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (hrho : spectralRadius ℂ ((τ / 2 : ℂ) • K.map Complex.ofReal) < 1) (uₙ y₀ : Fin d → ℝ) :
    let y_star : Fin d → ℝ := (1 - (τ / 2) • K)⁻¹ *ᵥ uₙ
    IsUnit (1 - (τ / 2) • K) ∧
      (y_star = uₙ + (τ / 2) • (K *ᵥ y_star) ∧
        ∀ y : Fin d → ℝ, y = uₙ + (τ / 2) • (K *ᵥ y) → y = y_star) ∧
      Filter.Tendsto (ButcherTableau.correctedMidpointIter (fun y ↦ K *ᵥ y) τ uₙ y₀)
        Filter.atTop (𝓝 y_star) := by
  let M_ℝ : Matrix (Fin d) (Fin d) ℝ := 1 - (τ / 2) • K
  let N_ℂ : Matrix (Fin d) (Fin d) ℂ := (τ / 2 : ℂ) • K.map Complex.ofReal
  let M_ℂ : Matrix (Fin d) (Fin d) ℂ := 1 - N_ℂ
  have hM_ℂ_map : M_ℂ = M_ℝ.map Complex.ofReal := by
    ext i j
    simp [M_ℂ, N_ℂ, M_ℝ, Matrix.one_apply]
    split_ifs <;> simp
  have hM_ℂ_unit : IsUnit M_ℂ := resolvent_isUnit_one_sub_of_spectralRadius_lt_one hrho
  have hM_ℝ_unit : IsUnit M_ℝ := isUnit_of_isUnit_map_ofReal M_ℝ (hM_ℂ_map ▸ hM_ℂ_unit)
  have hM_ℝ_det : IsUnit M_ℝ.det := M_ℝ.isUnit_iff_isUnit_det.mp hM_ℝ_unit
  let y_star : Fin d → ℝ := M_ℝ⁻¹ *ᵥ uₙ
  have hy_star_fix : y_star = uₙ + (τ / 2) • (K *ᵥ y_star) := by
    have hmul : M_ℝ *ᵥ y_star = uₙ := by
      dsimp only [y_star]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_ℝ hM_ℝ_det, Matrix.one_mulVec]
    have hsub : y_star - (τ / 2) • (K *ᵥ y_star) = uₙ := by
      simpa [M_ℝ, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] using hmul
    exact (eq_add_of_sub_eq hsub)
  have hy_star_uniq : ∀ y : Fin d → ℝ, y = uₙ + (τ / 2) • (K *ᵥ y) → y = y_star := fun y hy ↦ by
    have hmul : M_ℝ *ᵥ y = uₙ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      exact sub_eq_of_eq_add hy
    calc
      y = (M_ℝ⁻¹ * M_ℝ) *ᵥ y := by
            rw [Matrix.nonsing_inv_mul M_ℝ hM_ℝ_det, Matrix.one_mulVec]
      _ = y_star := by rw [← Matrix.mulVec_mulVec, hmul]
  have hsplit : M_ℂ.IsMatrixSplitting 1 N_ℂ := Matrix.isMatrixSplitting_iff.mpr ⟨isUnit_one, rfl⟩
  have hconv := (Matrix.forall_tendsto_splittingStep_iterate_iff_spectralRadius_lt_one
    hsplit hM_ℂ_unit).mpr (by simpa [Matrix.splittingIterMatrix_one_left] using hrho)
  have htend_ℂ := hconv (fun i ↦ (uₙ i : ℂ)) (fun i ↦ (y₀ i : ℂ))
  have hiter_ℂ : ∀ k : ℕ,
      (Matrix.splittingStep (1 : Matrix (Fin d) (Fin d) ℂ) N_ℂ
        (fun i ↦ (uₙ i : ℂ)))^[k] (fun i ↦ (y₀ i : ℂ)) =
        fun i ↦ (ButcherTableau.correctedMidpointIter (fun y ↦ K *ᵥ y) τ uₙ y₀ k i : ℂ) := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, ButcherTableau.correctedMidpointIter_succ]
      ext i
      rw [Matrix.splittingStep_def, inv_one, Matrix.one_mulVec, Pi.add_apply]
      dsimp only [N_ℂ]
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, complex_mulVec_ofReal_apply]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
  have hlim_ℂ : M_ℂ⁻¹ *ᵥ (fun i ↦ (uₙ i : ℂ)) = fun i ↦ (y_star i : ℂ) := by
    rw [hM_ℂ_map, inv_map_ofReal M_ℝ hM_ℝ_unit]
    ext i
    exact complex_mulVec_ofReal_apply M_ℝ⁻¹ uₙ i
  simp_rw [hiter_ℂ, hlim_ℂ] at htend_ℂ
  refine ⟨hM_ℝ_unit, ⟨hy_star_fix, hy_star_uniq⟩, ?_⟩
  rw [tendsto_pi_nhds]
  intro i
  have hre := Complex.continuous_re.continuousAt.tendsto.comp
    ((continuous_apply i).tendsto (fun j ↦ (y_star j : ℂ)) |>.comp htend_ℂ)
  simpa [Function.comp_def] using hre

/-- **Spectral-radius divergence for semi-discrete linear ODEs** $d\mathbf{u}/dt = K\mathbf{u}$
(`Sections/mixedRK.tex`, line 83): whenever $d \ge 1$ and $\rho((\tau / 2) K) > 1$, for any
fixed point `y_star = uₙ + (τ / 2) • (K *ᵥ y_star)` there exists a real initial guess
`y₀ : Fin d → ℝ` whose corrector iterates diverge without bound. -/
theorem diverges_correctedMidpointIter_of_spectralRadius_gt_one {d : ℕ} [NeZero d]
    (K : Matrix (Fin d) (Fin d) ℝ) (τ : ℝ)
    (hrho : 1 < spectralRadius ℂ ((τ / 2 : ℂ) • K.map Complex.ofReal))
    (uₙ y_star : Fin d → ℝ) (hy_star : y_star = uₙ + (τ / 2) • (K *ᵥ y_star)) :
    ∃ y₀ : Fin d → ℝ, ∀ R : ℝ, ∃ k : ℕ,
      R < ‖ButcherTableau.correctedMidpointIter (fun y ↦ K *ᵥ y) τ uₙ y₀ k - y_star‖ := by
  let T : Matrix (Fin d) (Fin d) ℂ := (τ / 2 : ℂ) • K.map Complex.ofReal
  have hdeg : T.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic T).ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (NeZero.ne d)
  obtain ⟨μ₁, hμ₁⟩ := (IsAlgClosed.splits T.charpoly).exists_eval_eq_zero hdeg
  have hmem₁ : μ₁ ∈ spectrum ℂ T := Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ₁
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty ⟨μ₁, hmem₁⟩
  have hμ_gt : 1 < ‖μ‖ := by
    have hlt : ((1 : NNReal) : ℝ≥0∞) < (‖μ‖₊ : ℝ≥0∞) := by
      simpa [hμ_eq] using hrho
    exact_mod_cast hlt
  have hroot : T.charpoly.eval μ = 0 := Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ_mem
  rw [Matrix.eval_charpoly, show Matrix.scalar (Fin d) μ - T = -(T - μ • 1) by
    ext i j; by_cases hij : i = j <;> simp [hij], Matrix.det_neg, mul_eq_zero] at hroot
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (hroot.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have hw_eig : ((τ / 2 : ℝ) • K.map Complex.ofReal) *ᵥ w = μ • w := by
    have hsub : T *ᵥ w = μ • w := sub_eq_zero.mp (by
      simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hw_ker)
    have hTeq : ((τ / 2 : ℝ) • K.map Complex.ofReal) = T := by
      ext i j
      simp [T, Complex.real_smul]
    rwa [hTeq]
  exact ButcherTableau.diverges_correctedMidpointIter_of_complex_eig K τ uₙ y_star w hw_ne hμ_gt
    hw_eig hy_star

end SpectralRadiusCorrector

/-! ### Appendix A Specialization and $k = 0$ Base-Case Erratum Repair -/

section AppendixA

/-- **Arbitrary-step $A$-stability** (`Sections/AppendixA.tex`, lines 1--93): for every `n ≥ 1`,
the split corrected midpoint tableau `(correctedMidpointSplitTableau n).toButcherTableau` is
$A$-stable, with stability function `(z + 2) / (2 - z)`. -/
theorem correctedMidpointSplitTableau_isAStable (n : ℕ) [NeZero n] :
    (correctedMidpointSplitTableau n).toButcherTableau.IsAStable ∧
      ∀ z : ℂ, z ≠ 2 →
        (correctedMidpointSplitTableau n).toButcherTableau.stabilityFunction z =
          (z + 2) / (2 - z) :=
  ⟨by rw [correctedMidpointSplitTableau_toButcherTableau]
      exact ButcherTableau.correctedMidpoint_isAStable n,
   fun z hz ↦ by
      rw [correctedMidpointSplitTableau_toButcherTableau]
      exact ButcherTableau.correctedMidpoint_stabilityFunction n hz⟩

/-- Exact real-part characterization (`Sections/AppendixA.tex`, lines 86--91): for `z ≠ 2`,
`‖(z + 2) / (2 - z)‖ ≤ 1 ↔ z.re ≤ 0`. -/
theorem norm_div_add_two_sub_two_le_one_iff {z : ℂ} (hz : z ≠ 2) :
    ‖(z + 2) / (2 - z)‖ ≤ 1 ↔ z.re ≤ 0 := by
  have h2z_ne : (2 : ℂ) - z ≠ 0 := sub_ne_zero.mpr hz.symm
  have h2z_pos : 0 < ‖(2 : ℂ) - z‖ := norm_pos_iff.mpr h2z_ne
  rw [norm_div, div_le_one h2z_pos]
  have hiff : ‖z + 2‖ ≤ ‖(2 : ℂ) - z‖ ↔ ‖z + 2‖ ^ 2 ≤ ‖(2 : ℂ) - z‖ ^ 2 :=
    ⟨fun h ↦ sq_le_sq' (by linarith [norm_nonneg (z + 2), norm_nonneg ((2 : ℂ) - z)]) h,
     fun h ↦ (abs_le_of_sq_le_sq' h (norm_nonneg _)).2⟩
  rw [hiff, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero,
    Complex.sub_re, Complex.sub_im, zero_sub, mul_neg]
  constructor <;> intro h <;> nlinarith

/-- **Compiled-source erratum witness (`Sections/AppendixA.tex:56`)**: in the $k = 0$ base case
of induction, the paper prints `2^{-1}` instead of `2^0` in the constant denominator term
`-(z^0) / (2^{-1} z - 2^{-1})`. This expression disagrees with `(-2 / (z - 2)) * (z / 2)^0` at
`z = 0` (`1 ≠ 2`), and in fact for every `z : ℂ` with `z ≠ 1` and `z ≠ 2`. -/
theorem appendixA_base_case_printed_rhs_ne :
    let lhs0 : ℂ := (-2 / ((0 : ℂ) - 2)) * ((0 : ℂ) / 2) ^ (0 : ℕ)
    let rhs0Printed : ℂ := -((0 : ℂ) ^ (0 : ℕ)) / ((2 : ℂ) ^ (-1 : ℤ) * 0 - (2 : ℂ) ^ (-1 : ℤ))
    lhs0 = 1 ∧ rhs0Printed = 2 ∧ lhs0 ≠ rhs0Printed := by
  dsimp only
  norm_num [zpow_neg_one]

/-- **Repaired Appendix A induction base case** (`Sections/AppendixA.tex:56`): replacing `2^{-1}`
with `2^0` in the denominator yields exact equality `(-2 / (z - 2)) * (z / 2) ^ 0 =
-(z ^ 0) / (2 ^ (-1) * z - 2 ^ 0)` for all `z ≠ 2`. -/
theorem appendixA_base_case_repaired {z : ℂ} (hz : z ≠ 2) :
    (-2 / (z - 2)) * (z / 2) ^ (0 : ℕ) =
      -(z ^ (0 : ℕ)) / ((2 : ℂ) ^ (-1 : ℤ) * z - (2 : ℂ) ^ (0 : ℕ)) := by
  simpa using ButcherTableau.correctedMidpoint_inv_coeff_eq 0 hz

end AppendixA

end Papers.arxiv_2412_16638
