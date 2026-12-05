module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.EvolutionaryStability
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2408_02410.TwoByTwo

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Strategy Replicator Dynamics in the 2x2 MPMR Ultimatum Subgame

Formalization of Supplementary Information Section "Replicator Dynamics" (`arXiv:2408.02410v1`):
- the $3 \times 3$ payoff matrix $P$ for $\gamma$-players (playing the ESS $p_A$), $\alpha$-players
  (choosing the higher offer), and $\beta$-players (choosing the lower offer);
- explicit polynomial-rational replicator ODEs for $(\dot{x}_1, \dot{x}_2, \dot{x}_3)$ on the
  simplex $x_1 + x_2 + x_3 = 1$;
- complete classification of simplex rest points into the unstable pure vertices $(0, 0, 1)$ and
  $(0, 1, 0)$ and the invariant equilibrium line $l^*(x_2)$;
- equality of expected payoffs $\Pi(\alpha) = \Pi(\beta) = \Pi(\gamma) =
  \frac{3s(\delta+s)}{2(\delta+2s)}$ and population-level equivalence to
  $p_A = (s - \delta)/(\delta + 2s)$ along $l^*$;
- exact Fréchet derivative (Jacobian) of the reduced 2D replicator vector field, proving linear
  instability at $(0, 0, 1)$ and $(0, 1, 0)$ and eigenvalues
  $\{0, -\frac{3s(\delta+s)}{2(\delta+2s)}\}$ along the equilibrium line $l^*$.

## Main declarations

- `Papers.arxiv_2408_02410.replicatorPayoffMatrix`,
  `Papers.arxiv_2408_02410.replicatorPayoffMatrix_eq_twoByTwoResponderPayoff`: $3 \times 3$
  payoff matrix from Table 1.
- `Papers.arxiv_2408_02410.replicatorVecField_zero_eq`,
  `Papers.arxiv_2408_02410.replicatorVecField_one_eq`,
  `Papers.arxiv_2408_02410.replicatorVecField_two_eq`: explicit replicator ODE formulas.
- `Papers.arxiv_2408_02410.replicatorEquilibriumLine`,
  `Papers.arxiv_2408_02410.isReplicatorEquilibrium_replicatorPayoffMatrix_iff`,
  `Papers.arxiv_2408_02410.replicatorEquilibriumLine_payoffs_and_avg_prob`: rest-point
  classification and population-level ESS equivalence along $l^*$.
- `Papers.arxiv_2408_02410.reducedReplicatorVecField`,
  `Papers.arxiv_2408_02410.hasFDerivAt_reducedReplicatorVecField`,
  `Papers.arxiv_2408_02410.reducedReplicatorJacobian_vertex_beta`,
  `Papers.arxiv_2408_02410.reducedReplicatorJacobian_vertex_alpha`,
  `Papers.arxiv_2408_02410.reducedReplicatorJacobian_line_spectrum`: linearization and
  eigenvalues at vertices and along $l^*$.

## Source correspondence

Anchored to `supplementary.tex` (`\label{appendix:repliator}`,
lines 85–125) and `main.tex` (`\label{table:payoffs_AB}`, lines 187–205).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

/-! ### 1. Three-Type Payoff Matrix and Explicit Replicator ODEs -/

section ReplicatorODE

/-- $3 \times 3$ payoff matrix $P$ of Table 1 for $\gamma$-players (`0`, playing $p_A$),
$\alpha$-players (`1`, choosing the higher offer $s + \delta$), and $\beta$-players (`2`, choosing
the lower offer $s$). -/
noncomputable def replicatorPayoffMatrix (s δ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![3 * s * (s + δ) / (2 * (2 * s + δ)),
      (3 * s * (s + δ) + 2 * δ * (δ - s)) / (2 * (2 * s + δ)),
      (3 * s * (s + δ) + 2 * δ * (2 * δ + s)) / (2 * (2 * s + δ))],
    ![3 * s * (s + δ) / (2 * (2 * s + δ)), (s + δ) / 2, s + δ],
    ![3 * s * (s + δ) / (2 * (2 * s + δ)), s, s / 2]]

/-- Every entry of `replicatorPayoffMatrix s δ` matches `twoByTwoResponderPayoff s (s + δ)` on
`{p_A, 0, 1}`. -/
theorem replicatorPayoffMatrix_eq_twoByTwoResponderPayoff {s δ : ℝ} (hden : 2 * s + δ ≠ 0) :
    let strat : Fin 3 → ℝ := ![(s - δ) / (2 * s + δ), 0, 1]
    ∀ i j : Fin 3, replicatorPayoffMatrix s δ i j =
      twoByTwoResponderPayoff s (s + δ) (strat i) (strat j) := by
  intro strat i j
  have htab := twoByTwo_payoffTable_entries hden
  dsimp only at htab
  fin_cases i <;> fin_cases j <;>
    simp only [replicatorPayoffMatrix, strat, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  · exact htab.1.symm
  · exact htab.2.1.symm
  · exact htab.2.2.1.symm
  · exact htab.2.2.2.1.symm
  · rw [htab.2.2.2.2.1]; ring
  · exact htab.2.2.2.2.2.1.symm
  · exact htab.2.2.2.2.2.2.1.symm
  · exact htab.2.2.2.2.2.2.2.1.symm
  · rw [htab.2.2.2.2.2.2.2.2]; ring

/-- Explicit formula for $\dot{x}_1$ on the simplex
$x_0 + x_1 + x_2 = 1$. -/
theorem replicatorVecField_zero_eq {s δ : ℝ} (hden : 2 * δ + 4 * s ≠ 0) {x : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 1) :
    GameTheory.replicatorVecField (replicatorPayoffMatrix s δ) x 0 =
      x 0 * (x 0 * (2 * δ + s) + x 1 * (δ + 2 * s) - 2 * δ - s) ^ 2 / (2 * δ + 4 * s) := by
  have hx2 : x 2 = 1 - x 0 - x 1 := by linarith
  have hd1 : 2 * s + δ ≠ 0 := by intro h; apply hden; linarith
  have hd2 : s * 2 + δ ≠ 0 := by intro h; apply hden; linarith
  have hd3 : 2 * (2 * s + δ) ≠ 0 := by intro h; apply hden; linarith
  have hd4 : 2 * (s * 2 + δ) ≠ 0 := by intro h; apply hden; linarith
  have hd5 : s * 4 + δ * 2 ≠ 0 := by intro h; apply hden; linarith
  have hd6 : δ * 2 + s * 4 ≠ 0 := by intro h; apply hden; linarith
  rw [GameTheory.replicatorVecField_apply]
  change x 0 * ((∑ j : Fin 3, replicatorPayoffMatrix s δ 0 j * x j) -
    ∑ i : Fin 3, x i * ∑ j : Fin 3, replicatorPayoffMatrix s δ i j * x j) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [replicatorPayoffMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hx2]
  field_simp [hden, hd1, hd2, hd3, hd4, hd5, hd6]
  field_simp [hd5, hd6]
  ring

/-- Explicit formula for $\dot{x}_2$ on the simplex
$x_0 + x_1 + x_2 = 1$. -/
theorem replicatorVecField_one_eq {s δ : ℝ} (hden : 2 * δ + 4 * s ≠ 0) {x : Fin 3 → ℝ}
    (hx : x 0 + x 1 + x 2 = 1) :
    GameTheory.replicatorVecField (replicatorPayoffMatrix s δ) x 1 =
      x 1 * (δ ^ 2 * (4 * x 0 ^ 2 + 4 * x 0 * x 1 - 6 * x 0 + x 1 ^ 2 - 3 * x 1 + 2) +
        δ * s * (4 * x 0 ^ 2 + 10 * x 0 * x 1 - 9 * x 0 + 4 * x 1 ^ 2 - 9 * x 1 + 5) +
        s ^ 2 * (x 0 ^ 2 + 4 * x 0 * x 1 - 3 * x 0 + 4 * x 1 ^ 2 - 6 * x 1 + 2)) /
        (2 * δ + 4 * s) := by
  have hx2 : x 2 = 1 - x 0 - x 1 := by linarith
  have hd1 : 2 * s + δ ≠ 0 := by intro h; apply hden; linarith
  have hd2 : s * 2 + δ ≠ 0 := by intro h; apply hden; linarith
  have hd3 : 2 * (2 * s + δ) ≠ 0 := by intro h; apply hden; linarith
  have hd4 : 2 * (s * 2 + δ) ≠ 0 := by intro h; apply hden; linarith
  have hd5 : s * 4 + δ * 2 ≠ 0 := by intro h; apply hden; linarith
  have hd6 : δ * 2 + s * 4 ≠ 0 := by intro h; apply hden; linarith
  rw [GameTheory.replicatorVecField_apply]
  change x 1 * ((∑ j : Fin 3, replicatorPayoffMatrix s δ 1 j * x j) -
    ∑ i : Fin 3, x i * ∑ j : Fin 3, replicatorPayoffMatrix s δ i j * x j) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three]
  simp only [replicatorPayoffMatrix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hx2]
  field_simp [hden, hd1, hd2, hd3, hd4, hd5, hd6]
  field_simp [hd5, hd6]
  ring

/-- Mass conservation $\dot{x}_3 = -\dot{x}_1 - \dot{x}_2$ on the simplex $x_0 + x_1 + x_2 = 1$. -/
theorem replicatorVecField_two_eq (s δ : ℝ) {x : Fin 3 → ℝ} (hx : x 0 + x 1 + x 2 = 1) :
    GameTheory.replicatorVecField (replicatorPayoffMatrix s δ) x 2 =
      -GameTheory.replicatorVecField (replicatorPayoffMatrix s δ) x 0 -
        GameTheory.replicatorVecField (replicatorPayoffMatrix s δ) x 1 := by
  have hsum := GameTheory.sum_replicatorVecField_of_sum_eq_one (replicatorPayoffMatrix s δ)
    (by rw [Fin.sum_univ_three]; exact hx)
  rw [Fin.sum_univ_three] at hsum
  linarith

end ReplicatorODE

/-! ### 2. Classification of Rest Points and Equilibrium Line $l^*$ -/

section ReplicatorEquilibria

/-- Parameterization
$l^*(x_2) = (1 - x_2 \frac{\delta + 2s}{2\delta + s}, x_2, x_2 \frac{s - \delta}{2\delta + s})$
of the invariant line of replicator equilibria. -/
noncomputable def replicatorEquilibriumLine (s δ x₂ : ℝ) : Fin 3 → ℝ :=
  ![1 - x₂ * (δ + 2 * s) / (2 * δ + s), x₂, x₂ * (s - δ) / (2 * δ + s)]

/-- Definitional equality for `replicatorEquilibriumLine`. -/
theorem replicatorEquilibriumLine_def (s δ x₂ : ℝ) :
    replicatorEquilibriumLine s δ x₂ =
      ![1 - x₂ * (δ + 2 * s) / (2 * δ + s), x₂, x₂ * (s - δ) / (2 * δ + s)] := rfl

/-- When $0 < s$, $0 \le \delta < s$, and $0 \le x_2 \le (2\delta + s)/(\delta + 2s)$,
`replicatorEquilibriumLine s δ x₂` lies on the probability simplex
`GameTheory.simplexSet (Fin 3)`. -/
theorem replicatorEquilibriumLine_mem_simplexSet {s δ x₂ : ℝ} (hs : 0 < s) (hδ0 : 0 ≤ δ)
    (hδs : δ < s) (hx0 : 0 ≤ x₂) (hx1 : x₂ ≤ (2 * δ + s) / (δ + 2 * s)) :
    replicatorEquilibriumLine s δ x₂ ∈ GameTheory.simplexSet (Fin 3) := by
  have hden1 : 0 < 2 * δ + s := by linarith
  have hden2 : 0 < δ + 2 * s := by linarith
  refine ⟨?_, ?_⟩
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [replicatorEquilibriumLine_def, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    refine ⟨?_, hx0, div_nonneg (mul_nonneg hx0 (by linarith)) hden1.le⟩
    rw [sub_nonneg, div_le_one hden1]
    have hmul := (le_div_iff₀ hden2).mp hx1
    linarith
  · rw [Fin.sum_univ_three]
    simp only [replicatorEquilibriumLine_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden1.ne']
    ring

/-- **Complete classification of simplex replicator equilibria** for $0 < s$ and $0 \le \delta < s$:
a simplex state $x$ is a rest point of `replicatorPayoffMatrix s δ` if and only if $x = (0, 0, 1)$,
$x = (0, 1, 0)$, or $x = l^*(x_1)$ for $0 \le x_1 \le (2\delta + s)/(\delta + 2s)$. -/
theorem isReplicatorEquilibrium_replicatorPayoffMatrix_iff {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 ≤ δ)
    (hδs : δ < s) {x : Fin 3 → ℝ} (hx : x ∈ GameTheory.simplexSet (Fin 3)) :
    GameTheory.IsReplicatorEquilibrium (replicatorPayoffMatrix s δ) x ↔
      x = ![0, 0, 1] ∨ x = ![0, 1, 0] ∨
        ∃ x₂ ∈ Set.Icc (0 : ℝ) ((2 * δ + s) / (δ + 2 * s)),
          x = replicatorEquilibriumLine s δ x₂ := by
  have hsum : x 0 + x 1 + x 2 = 1 := by simpa only [Fin.sum_univ_three] using hx.2
  have hden : 2 * δ + 4 * s ≠ 0 := by linarith
  have hden1 : 0 < 2 * δ + s :=
    add_pos_of_nonneg_of_pos (mul_nonneg two_pos.le hδ0) (lt_of_le_of_lt hδ0 hδs)
  have hden2 : 0 < δ + 2 * s := by linarith
  rw [GameTheory.isReplicatorEquilibrium_iff_vecField_eq_zero, funext_iff, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.zero_apply]
  rw [replicatorVecField_two_eq s δ hsum, replicatorVecField_zero_eq hden hsum,
    replicatorVecField_one_eq hden hsum]
  constructor
  · rintro ⟨hv0, hv1, _⟩
    rw [div_eq_zero_iff, mul_eq_zero, sq_eq_zero_iff] at hv0
    rcases hv0 with (hx0 | hlin) | hden0
    · by_cases hx1 : x 1 = 0
      · refine Or.inl ?_
        funext i; revert i
        rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        exact ⟨hx0, hx1, by linarith⟩
      · rw [div_eq_zero_iff, mul_eq_zero] at hv1
        rcases hv1 with (hx1' | hquad) | hden0
        · exact absurd hx1' hx1
        · rw [hx0] at hquad hsum
          have hfac : (δ + 2 * s) * ((x 1 - 1) * ((δ + 2 * s) * x 1 - (2 * δ + s))) = 0 := by
            linear_combination hquad
          rcases mul_eq_zero.mp hfac with h0 | hfac'
          · exact absurd h0 hden2.ne'
          · rcases mul_eq_zero.mp hfac' with hx1_1 | hx1_line
            · refine Or.inr (Or.inl ?_)
              funext i; revert i
              rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
              simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              exact ⟨hx0, by linarith, by linarith⟩
            · refine Or.inr (Or.inr ⟨(2 * δ + s) / (δ + 2 * s),
                ⟨div_nonneg hden1.le hden2.le, le_rfl⟩, ?_⟩)
              have hx1_val : x 1 = (2 * δ + s) / (δ + 2 * s) := by
                rw [eq_div_iff hden2.ne']; linarith
              funext i; revert i
              rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
              simp only [replicatorEquilibriumLine_def, Fin.succ_zero_eq_one,
                Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              refine ⟨?_, hx1_val, ?_⟩
              · rw [hx0, div_mul_cancel₀ _ hden2.ne', div_self hden1.ne', sub_self]
              · rw [hx1_val] at hsum
                have hx2_eq : x 2 = 1 - (2 * δ + s) / (δ + 2 * s) := by linarith
                rw [hx2_eq]
                field_simp [hden1.ne', hden2.ne']
                ring
        · exact absurd hden0 hden
    · have hx0_val : x 0 = 1 - x 1 * (δ + 2 * s) / (2 * δ + s) := by
        field_simp [hden1.ne']; linarith
      have hx2_val : x 2 = x 1 * (s - δ) / (2 * δ + s) := by
        rw [hx0_val] at hsum
        field_simp [hden1.ne'] at hsum ⊢
        linear_combination hsum
      have hx1_hi : x 1 ≤ (2 * δ + s) / (δ + 2 * s) := by
        rw [le_div_iff₀ hden2]
        have hx0_nn : 0 ≤ x 0 := hx.1 0
        rw [hx0_val, sub_nonneg, div_le_one hden1] at hx0_nn
        linarith
      refine Or.inr (Or.inr ⟨x 1, ⟨hx.1 1, hx1_hi⟩, ?_⟩)
      funext i; revert i
      rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
      simp only [replicatorEquilibriumLine_def, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]
      exact ⟨hx0_val, trivial, hx2_val⟩
    · exact absurd hden0 hden
  · have hd1 : s + δ * 2 ≠ 0 := by linarith
    have hd2 : δ * 2 + s ≠ 0 := by linarith
    have hd3 : s * 2 + δ ≠ 0 := by linarith
    have hd4 : δ + s * 2 ≠ 0 := by linarith
    have hd5 : s * 4 + δ * 2 ≠ 0 := by linarith
    rintro (rfl | rfl | ⟨x₂, _, rfl⟩)
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_div, neg_zero,
        sub_self, and_self]
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_div, true_and]
      constructor <;> ring
    · simp only [replicatorEquilibriumLine_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hlin0 : (1 - x₂ * (δ + 2 * s) / (2 * δ + s)) * (2 * δ + s) +
          x₂ * (δ + 2 * s) - 2 * δ - s = 0 := by
        field_simp [hd1, hd2, hd3, hd4, hd5]; ring
      rw [hlin0]
      refine ⟨by ring, ?_, ?_⟩
      · field_simp [hd1, hd2, hd3, hd4, hd5]; ring
      · field_simp [hd1, hd2, hd3, hd4, hd5]; ring

/-- **Equal payoffs and population-level ESS equivalence along $l^*$** (`\label{appendix:repliator}`
lines 109–117): at every point on `replicatorEquilibriumLine s δ x₂`, all three types earn
$\frac{3s(\delta + s)}{2(\delta + 2s)}$ and the population-average probability of selecting the
lower offer equals $\frac{s - \delta}{\delta + 2s} = p_A$. -/
theorem replicatorEquilibriumLine_payoffs_and_avg_prob {s δ : ℝ} (hden1 : 2 * δ + s ≠ 0)
    (hden2 : 2 * s + δ ≠ 0) (x₂ : ℝ) :
    let x := replicatorEquilibriumLine s δ x₂
    (∀ i : Fin 3, (replicatorPayoffMatrix s δ).mulVec x i =
      3 * s * (δ + s) / (2 * (δ + 2 * s))) ∧
    (x 0 * ((s - δ) / (2 * s + δ)) + x 1 * 0 + x 2 * 1 = (s - δ) / (δ + 2 * s)) := by
  intro x
  have hd1 : s + δ * 2 ≠ 0 := by intro h; apply hden1; linarith
  have hd2 : δ * 2 + s ≠ 0 := by intro h; apply hden1; linarith
  have hd3 : s * 2 + δ ≠ 0 := by intro h; apply hden2; linarith
  have hd4 : δ + s * 2 ≠ 0 := by intro h; apply hden2; linarith
  have hd5 : s * 4 + δ * 2 ≠ 0 := by intro h; apply hden2; linarith
  have hd6 : δ + 2 * s ≠ 0 := by intro h; apply hden2; linarith
  refine ⟨fun i ↦ ?_, ?_⟩
  · change ∑ j : Fin 3, replicatorPayoffMatrix s δ i j * x j = _
    rw [Fin.sum_univ_three]
    fin_cases i <;>
      · simp only [x, replicatorEquilibriumLine_def, replicatorPayoffMatrix,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hden1, hden2, hd1, hd2, hd3, hd4, hd5, hd6]; ring
  · simp only [x, replicatorEquilibriumLine_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hden1, hden2, hd1, hd2, hd3, hd4, hd5, hd6]
    ring

end ReplicatorEquilibria

/-! ### 3. Linearization and Eigenvalue Stability Analysis -/

section ReplicatorLinearization

/-- Reduced 2D replicator vector field $F(x_1, x_2) = (\dot{x}_1, \dot{x}_2)$ on the simplex
slice $x_3 = 1 - x_1 - x_2$. -/
noncomputable def reducedReplicatorVecField (s δ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 * (v.1 * (2 * δ + s) + v.2 * (δ + 2 * s) - 2 * δ - s) ^ 2 / (2 * δ + 4 * s),
   v.2 * (δ ^ 2 * (4 * v.1 ^ 2 + 4 * v.1 * v.2 - 6 * v.1 + v.2 ^ 2 - 3 * v.2 + 2) +
     δ * s * (4 * v.1 ^ 2 + 10 * v.1 * v.2 - 9 * v.1 + 4 * v.2 ^ 2 - 9 * v.2 + 5) +
     s ^ 2 * (v.1 ^ 2 + 4 * v.1 * v.2 - 3 * v.1 + 4 * v.2 ^ 2 - 6 * v.2 + 2)) /
     (2 * δ + 4 * s))

/-- Explicit $2 \times 2$ Jacobian matrix $J(x_1, x_2)$ of `reducedReplicatorVecField s δ`. -/
noncomputable def reducedReplicatorJacobian (s δ : ℝ) (v : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let L := v.1 * (2 * δ + s) + v.2 * (δ + 2 * s) - 2 * δ - s
  ![![(L ^ 2 + 2 * v.1 * (2 * δ + s) * L) / (2 * δ + 4 * s),
      2 * v.1 * (δ + 2 * s) * L / (2 * δ + 4 * s)],
    ![v.2 * (δ ^ 2 * (8 * v.1 + 4 * v.2 - 6) + δ * s * (8 * v.1 + 10 * v.2 - 9) +
        s ^ 2 * (2 * v.1 + 4 * v.2 - 3)) / (2 * δ + 4 * s),
      ((δ ^ 2 * (4 * v.1 ^ 2 + 4 * v.1 * v.2 - 6 * v.1 + v.2 ^ 2 - 3 * v.2 + 2) +
          δ * s * (4 * v.1 ^ 2 + 10 * v.1 * v.2 - 9 * v.1 + 4 * v.2 ^ 2 - 9 * v.2 + 5) +
          s ^ 2 * (v.1 ^ 2 + 4 * v.1 * v.2 - 3 * v.1 + 4 * v.2 ^ 2 - 6 * v.2 + 2)) +
        v.2 * (δ ^ 2 * (4 * v.1 + 2 * v.2 - 3) + δ * s * (10 * v.1 + 8 * v.2 - 9) +
          s ^ 2 * (4 * v.1 + 8 * v.2 - 6))) / (2 * δ + 4 * s)]]

/-- Fréchet differentiability of `reducedReplicatorVecField s δ` with explicit Jacobian
`reducedReplicatorJacobian s δ v` at every $(x_1, x_2) \in \mathbb{R}^2$. -/
theorem hasFDerivAt_reducedReplicatorVecField (s δ : ℝ) (v : ℝ × ℝ) :
    HasFDerivAt (reducedReplicatorVecField s δ)
      ((reducedReplicatorJacobian s δ v 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        reducedReplicatorJacobian s δ v 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       (reducedReplicatorJacobian s δ v 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        reducedReplicatorJacobian s δ v 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      v := by
  have hd1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) v :=
    hasFDerivAt_fst
  have hd2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) v :=
    hasFDerivAt_snd
  have hL : HasFDerivAt
      (fun p : ℝ × ℝ ↦ p.1 * (2 * δ + s) + p.2 * (δ + 2 * s) - 2 * δ - s)
      (((2 * δ + s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (δ + 2 * s) • ContinuousLinearMap.snd ℝ ℝ ℝ)) v := by
    simpa [mul_comm] using ((hd1.mul_const (2 * δ + s)).add (hd2.mul_const (δ + 2 * s))).sub_const
      (2 * δ + s)
  have hf1 := (hd1.mul (hL.mul hL)).mul_const (2 * δ + 4 * s)⁻¹
  have hQ1 := ((hd1.mul hd1).mul_const (4 : ℝ)).add
    (((hd1.mul hd2).mul_const (4 : ℝ)).sub (hd1.mul_const (6 : ℝ)))
  have hQ2 := ((hd2.mul hd2).sub (hd2.mul_const (3 : ℝ))).add_const (2 : ℝ)
  have hP1 := (hQ1.add hQ2).mul_const (δ ^ 2)
  have hR1 := ((hd1.mul hd1).mul_const (4 : ℝ)).add
    (((hd1.mul hd2).mul_const (10 : ℝ)).sub (hd1.mul_const (9 : ℝ)))
  have hR2 := (((hd2.mul hd2).mul_const (4 : ℝ)).sub (hd2.mul_const (9 : ℝ))).add_const (5 : ℝ)
  have hP2 := (hR1.add hR2).mul_const (δ * s)
  have hS1 := (hd1.mul hd1).add
    (((hd1.mul hd2).mul_const (4 : ℝ)).sub (hd1.mul_const (3 : ℝ)))
  have hS2 := (((hd2.mul hd2).mul_const (4 : ℝ)).sub (hd2.mul_const (6 : ℝ))).add_const (2 : ℝ)
  have hP3 := (hS1.add hS2).mul_const (s ^ 2)
  have hf2 := (hd2.mul ((hP1.add hP2).add hP3)).mul_const (2 * δ + 4 * s)⁻¹
  have hf : HasFDerivAt _
      ((reducedReplicatorJacobian s δ v 0 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        reducedReplicatorJacobian s δ v 0 1 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
       (reducedReplicatorJacobian s δ v 1 0 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        reducedReplicatorJacobian s δ v 1 1 • ContinuousLinearMap.snd ℝ ℝ ℝ))
      v :=
    (hf1.prodMk hf2).congr_fderiv (by
      ext <;> simp [reducedReplicatorJacobian, div_eq_mul_inv] <;> ring)
  have hfun : (fun p : ℝ × ℝ ↦
      (p.1 * ((p.1 * (2 * δ + s) + p.2 * (δ + 2 * s) - 2 * δ - s) *
        (p.1 * (2 * δ + s) + p.2 * (δ + 2 * s) - 2 * δ - s)) * (2 * δ + 4 * s)⁻¹,
       p.2 * ((((p.1 * p.1 * 4 + (p.1 * p.2 * 4 - p.1 * 6)) + (p.2 * p.2 - p.2 * 3 + 2)) * δ ^ 2 +
         ((p.1 * p.1 * 4 + (p.1 * p.2 * 10 - p.1 * 9)) + (p.2 * p.2 * 4 - p.2 * 9 + 5)) * (δ * s)) +
         ((p.1 * p.1 + (p.1 * p.2 * 4 - p.1 * 3)) + (p.2 * p.2 * 4 - p.2 * 6 + 2)) * s ^ 2) *
         (2 * δ + 4 * s)⁻¹)) = reducedReplicatorVecField s δ := by
    ext p : 1
    simp only [reducedReplicatorVecField, div_eq_mul_inv]
    ext <;> ring
  dsimp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply] at hf
  rwa [hfun] at hf

/-- **Linear instability of pure $\beta$-vertex $(0, 0, 1)$**: at $v = (0, 0)$, the reduced
Jacobian is diagonal with strictly positive eigenvalues $\frac{(2\delta + s)^2}{2\delta + 4s} > 0$
and $\frac{(2\delta + s)(\delta + 2s)}{2\delta + 4s} > 0$. -/
theorem reducedReplicatorJacobian_vertex_beta {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 ≤ δ) :
    let J := reducedReplicatorJacobian s δ (0, 0)
    J 0 1 = 0 ∧ J 1 0 = 0 ∧ 0 < J 0 0 ∧ 0 < J 1 1 := by
  dsimp only [reducedReplicatorJacobian]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  have hden : 0 < 2 * δ + 4 * s := by linarith
  refine ⟨trivial, trivial, div_pos (sq_pos_of_ne_zero (by linarith)) hden, ?_⟩
  have hnum : δ ^ 2 * (0 - 0 - 0 + 2) + δ * s * (0 - 0 - 0 + 5) +
      s ^ 2 * (0 - 0 - 0 + 2) = (2 * δ + s) * (δ + 2 * s) := by ring
  rw [hnum]
  exact div_pos (mul_pos (by linarith) (by linarith)) hden

/-- **Linear instability of pure $\alpha$-vertex $(0, 1, 0)$**: at $v = (0, 1)$, the reduced
Jacobian is lower-triangular ($J_{01} = 0$) with strictly positive eigenvalues
$J_{00} = \frac{(s - \delta)^2}{2\delta + 4s} > 0$ and
$J_{11} = \frac{(s - \delta)(\delta + 2s)}{2\delta + 4s} > 0$. -/
theorem reducedReplicatorJacobian_vertex_alpha {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 ≤ δ) (hδs : δ < s) :
    let J := reducedReplicatorJacobian s δ (0, 1)
    J 0 1 = 0 ∧ 0 < J 0 0 ∧ 0 < J 1 1 := by
  dsimp only [reducedReplicatorJacobian]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, zero_div]
  have hden : 0 < 2 * δ + 4 * s := by linarith
  refine ⟨trivial, ?_, ?_⟩
  · have hsq : (0 + 1 * (δ + 2 * s) - 2 * δ - s) ^ 2 + 0 = (s - δ) ^ 2 := by ring
    rw [hsq]
    exact div_pos (sq_pos_of_ne_zero (by linarith)) hden
  · have hnum : ((δ ^ 2 * (4 * 0 ^ 2 + 0 - 0 + 1 ^ 2 - 3 * 1 + 2) +
        δ * s * (4 * 0 ^ 2 + 0 - 0 + 4 * 1 ^ 2 - 9 * 1 + 5) +
        s ^ 2 * (0 ^ 2 + 0 - 0 + 4 * 1 ^ 2 - 6 * 1 + 2)) +
        1 * (δ ^ 2 * (0 + 2 * 1 - 3) + δ * s * (0 + 8 * 1 - 9) +
        s ^ 2 * (0 + 8 * 1 - 6))) = (s - δ) * (δ + 2 * s) := by ring
    rw [hnum]
    exact div_pos (mul_pos (by linarith) (by linarith)) hden

/-- **Linearization spectrum along the equilibrium line $l^*(x_2)$** (`\label{appendix:repliator}`
line 107): along $v(x_2) = (1 - x_2 \frac{\delta + 2s}{2\delta + s}, x_2)$ with $0 < s$,
$0 \le \delta < s$, and $0 < x_2$, the reduced Jacobian $J(v(x_2))$ is lower-triangular with
eigenvalues $0$ (along $l^*$) and $J_{11} = -\frac{1}{2} x_2 (s - \delta) < 0$. -/
theorem reducedReplicatorJacobian_line_spectrum {s δ : ℝ} (hs : 0 < s) (hδ0 : 0 ≤ δ) (hδs : δ < s)
    {x₂ : ℝ} (hx₂ : 0 < x₂) :
    let J := reducedReplicatorJacobian s δ (1 - x₂ * (δ + 2 * s) / (2 * δ + s), x₂)
    J 0 0 = 0 ∧ J 0 1 = 0 ∧
      J 1 1 = -(x₂ * (s - δ) / 2) ∧
      J 0 0 * J 1 1 - J 0 1 * J 1 0 = 0 ∧
      J 0 0 + J 1 1 < 0 := by
  intro J
  have hden1 : 2 * δ + s ≠ 0 := by linarith
  have hden2 : 2 * δ + 4 * s ≠ 0 := by linarith
  have hd1 : s + δ * 2 ≠ 0 := by intro h; apply hden1; linarith
  have hd2 : s * 2 + δ ≠ 0 := by intro h; apply hden2; linarith
  have hd3 : s * 4 + δ * 2 ≠ 0 := by intro h; apply hden2; linarith
  have hL_line : (1 - x₂ * (δ + 2 * s) / (2 * δ + s)) * (2 * δ + s) +
      x₂ * (δ + 2 * s) - 2 * δ - s = 0 := by
    field_simp [hd1, hd2, hd3]; ring
  have hJ00 : J 0 0 = 0 := by
    dsimp only [J, reducedReplicatorJacobian, Matrix.cons_val_zero]
    rw [hL_line]; ring
  have hJ01 : J 0 1 = 0 := by
    dsimp only [J, reducedReplicatorJacobian, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hL_line]; ring
  have hJ11 : J 1 1 = -(x₂ * (s - δ) / 2) := by
    dsimp only [J, reducedReplicatorJacobian, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hd1, hd2, hd3]
    ring
  have hdet : J 0 0 * J 1 1 - J 0 1 * J 1 0 = 0 := by
    rw [hJ00, hJ01]; ring
  refine ⟨hJ00, hJ01, hJ11, hdet, ?_⟩
  rw [hJ00, zero_add, hJ11, neg_lt_zero]
  exact half_pos (mul_pos hx₂ (by linarith))

end ReplicatorLinearization

end Papers.arxiv_2408_02410
