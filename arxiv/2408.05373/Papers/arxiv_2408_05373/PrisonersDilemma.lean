module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: The Anh Han, Manh Hong Duong, and Matjaz Perc,
"Evolutionary mechanisms that promote cooperation may not promote social welfare",
arXiv:2408.05373 (v2), https://arxiv.org/abs/2408.05373 (J. R. Soc. Interface 21, 20240547, 2024,
DOI 10.1098/rsif.2024.0547). Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
equations, and analytical results translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.GameTheory.SymmetricGame
public import Mathlib.Data.Matrix.Basic

/-!
# One-Shot Prisoner's Dilemma and Dilemma-Strength Scaling

This module formalizes the one-shot two-player Prisoner's Dilemma (PD) model, parameter ordering,
dilemma-strength scaling, and benchmark Donation-game specialization from Section 2.1 of Han,
Duong, and Perc (`arXiv:2408.05373v2`):

- **PD payoff matrix and strategic-form game**: `pdPayoffMatrix` and `pdPayoff` on `Fin 2`
  (`0` = cooperate $C$, `1` = defect $D$), together with the preference ordering
  `IsPDOrdering R S T P` ($S < P < R < T$).
- **Game-theoretic properties**: player-permutation invariance (`isPermInvariant_pdPayoff`),
  strict dominance of defection over cooperation (`strictlyDominatesOn_pdPayoff`), failure of
  cooperation to dominate defection (`not_strictlyDominatesOn_coop_defect_pdPayoff`), unique pure
  Nash equilibrium at mutual defection (`isNashEquilibrium_pdPayoff_iff`,
  `existsUnique_isNashEquilibrium_pdPayoff`), and strict social-welfare superiority of mutual
  cooperation over mutual defection (`pdSocialWelfare_coop_gt_defect`).
- **Universal dilemma-strength scaling**: `scaledPDPayoffMatrix R P` fixing $T - R = P - S = 1$
  (`scaledPDPayoffMatrix_dilemmaGap`), characterizing the PD ordering by $P < R$
  (`isPDOrdering_scaledPDPayoffMatrix_iff`), and verifying the off-diagonal payoff sum
  `scaledPDPayoffMatrix_sum_offDiag`.
- **Benchmark Donation game and witnesses**: `benchmarkPDMatrix` at $(R, S, T, P) = (1, -1, 2, 0)$,
  its link to `GameTheory.prisonersDilemmaPayoff`
  (`pdPayoff_benchmark_eq_prisonersDilemmaPayoff_sub_one`), and parameterized witnesses across
  distinct dilemma strengths $R - P \in \{2, 1/2\}$.

## Main declarations

- `pdPayoffMatrix`, `pdPayoff`, `IsPDOrdering`: two-player PD payoff matrix, strategic-form
  utility profile, and preference ordering $S < P < R < T$.
- `isPermInvariant_pdPayoff`, `strictlyDominatesOn_pdPayoff`,
  `not_strictlyDominatesOn_coop_defect_pdPayoff`, `isNashEquilibrium_pdPayoff_iff`,
  `existsUnique_isNashEquilibrium_pdPayoff`, `pdSocialWelfare_coop_gt_defect`: strategic-form game
  properties and social dilemma gap.
- `scaledPDPayoffMatrix`, `scaledPDPayoffMatrix_dilemmaGap`,
  `isPDOrdering_scaledPDPayoffMatrix_iff`, `scaledPDPayoffMatrix_sum_offDiag`: universal
  dilemma-strength scaling $T - R = P - S = 1$.
- `benchmarkPDMatrix`, `benchmarkPDMatrix_eq_scaled`, `isPDOrdering_benchmark`,
  `pdPayoff_benchmark_eq_prisonersDilemmaPayoff_sub_one`: benchmark Donation game specialization
  and link to `GameTheory.prisonersDilemmaPayoff`.

## Source correspondence

Anchored to `revised1_-_clean.tex` (`arXiv:2408.05373v2`),
Section 2.1 (*Prisoner's Dilemma*, lines 187–201) and benchmark parameters in Figures 1–2
(lines 285, 324, 336, 364).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_05373

open GameTheory

section PrisonersDilemmaGame

/-- Two-player Prisoner's Dilemma payoff matrix on `Fin 2` (`0` = cooperate, `1` = defect) with
mutual cooperation payoff `R`, sucker's payoff `S`, temptation `T`, and mutual defection payoff
`P`. -/
def pdPayoffMatrix (R S T P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then R else S) else (if j = 0 then T else P)

/-- Definitional equality for `pdPayoffMatrix`. -/
theorem pdPayoffMatrix_def (R S T P : ℝ) :
    pdPayoffMatrix R S T P =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then R else S) else (if j = 0 then T else P) := by
  rfl

/-- Entrywise evaluation of `pdPayoffMatrix`. -/
@[simp, grind =]
theorem pdPayoffMatrix_apply (R S T P : ℝ) (i j : Fin 2) :
    pdPayoffMatrix R S T P i j =
      if i = 0 then (if j = 0 then R else S) else (if j = 0 then T else P) := by
  rfl

/-- Two-player symmetric strategic-form Prisoner's Dilemma payoff profile on `Fin 2 → Fin 2`
derived from `pdPayoffMatrix`. -/
def pdPayoff (R S T P : ℝ) (i : Fin 2) (x : Fin 2 → Fin 2) : ℝ :=
  if i = 0 then pdPayoffMatrix R S T P (x 0) (x 1) else pdPayoffMatrix R S T P (x 1) (x 0)

/-- Definitional equality for `pdPayoff`. -/
theorem pdPayoff_def (R S T P : ℝ) :
    pdPayoff R S T P = fun i x ↦
      if i = 0 then pdPayoffMatrix R S T P (x 0) (x 1) else pdPayoffMatrix R S T P (x 1) (x 0) := by
  rfl

/-- Pointwise evaluation of `pdPayoff`. -/
theorem pdPayoff_apply (R S T P : ℝ) (i : Fin 2) (x : Fin 2 → Fin 2) :
    pdPayoff R S T P i x =
      if i = 0 then pdPayoffMatrix R S T P (x 0) (x 1) else pdPayoffMatrix R S T P (x 1) (x 0) := by
  rfl

/-- Player $0$'s payoff evaluation in `pdPayoff`. -/
@[simp, grind =]
theorem pdPayoff_zero (R S T P : ℝ) (x : Fin 2 → Fin 2) :
    pdPayoff R S T P 0 x = pdPayoffMatrix R S T P (x 0) (x 1) := by
  rfl

/-- Player $1$'s payoff evaluation in `pdPayoff`. -/
@[simp, grind =]
theorem pdPayoff_one (R S T P : ℝ) (x : Fin 2 → Fin 2) :
    pdPayoff R S T P 1 x = pdPayoffMatrix R S T P (x 1) (x 0) := by
  rfl

/-- Prisoner's Dilemma preference ordering $T > R > P > S$. -/
def IsPDOrdering (R S T P : ℝ) : Prop :=
  S < P ∧ P < R ∧ R < T

/-- Definitional equality for `IsPDOrdering`. -/
theorem isPDOrdering_def (R S T P : ℝ) :
    IsPDOrdering R S T P = (S < P ∧ P < R ∧ R < T) := by
  rfl

/-- Logical characterization of `IsPDOrdering`. -/
@[simp, grind =]
theorem isPDOrdering_iff {R S T P : ℝ} :
    IsPDOrdering R S T P ↔ S < P ∧ P < R ∧ R < T := by
  exact Iff.rfl

/-- The two-player Prisoner's Dilemma payoff profile `pdPayoff R S T P` is permutation-invariant
on `Fin 2`. -/
theorem isPermInvariant_pdPayoff (R S T P : ℝ) : IsPermInvariant (pdPayoff R S T P) := by
  rw [isPermInvariant_iff]
  intro π i x
  have h01 : π 0 ≠ π 1 := fun h ↦ by
    have h0 : (0 : Fin 2) = 1 := π.injective h
    exact absurd h0 (by decide)
  fin_cases i
  · simp only [Fin.zero_eta, pdPayoff_zero, permuteProfile_apply]
    match h0 : π 0, h1 : π 1 with
    | 0, 0 => exact absurd (h0.trans h1.symm) h01
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => exact absurd (h0.trans h1.symm) h01
  · simp only [Fin.mk_one, pdPayoff_one, permuteProfile_apply]
    match h0 : π 0, h1 : π 1 with
    | 0, 0 => exact absurd (h0.trans h1.symm) h01
    | 0, 1 => rfl
    | 1, 0 => rfl
    | 1, 1 => exact absurd (h0.trans h1.symm) h01

/-- Under `IsPDOrdering R S T P`, defection (`1`) strictly dominates cooperation (`0`) on
`Set.univ` for each player $i \in \mathrm{Fin}\, 2$. -/
theorem strictlyDominatesOn_pdPayoff {R S T P : ℝ} (h : IsPDOrdering R S T P) (i : Fin 2) :
    StrictlyDominatesOn (fun _ ↦ Set.univ) (pdPayoff R S T P) i 1 0 := by
  rw [isPDOrdering_iff] at h
  refine ⟨trivial, trivial, fun x _ ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, pdPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), pdPayoffMatrix_apply,
      (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
    by_cases hx1 : x 1 = 0 <;> simp [hx1] <;> linarith
  · simp only [Fin.mk_one, pdPayoff_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), pdPayoffMatrix_apply,
      (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
    by_cases hx0 : x 0 = 0 <;> simp [hx0] <;> linarith

/-- Under `IsPDOrdering R S T P`, cooperation (`0`) does not strictly dominate defection (`1`)
for either player. -/
theorem not_strictlyDominatesOn_coop_defect_pdPayoff {R S T P : ℝ} (h : IsPDOrdering R S T P)
    (i : Fin 2) :
    ¬ StrictlyDominatesOn (fun _ ↦ Set.univ) (pdPayoff R S T P) i 0 1 := by
  rw [isPDOrdering_iff] at h
  intro hdom
  have hlt := hdom.2.2 (fun _ ↦ 1) (fun _ _ ↦ trivial)
  fin_cases i
  · simp only [Fin.zero_eta, pdPayoff_zero, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), pdPayoffMatrix_apply,
      (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] at hlt
    linarith
  · simp only [Fin.mk_one, pdPayoff_one, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), pdPayoffMatrix_apply,
      (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte] at hlt
    linarith

/-- Under `IsPDOrdering R S T P`, mutual defection `(fun _ ↦ 1)` is the unique pure Nash
equilibrium of `pdPayoff R S T P`. -/
theorem isNashEquilibrium_pdPayoff_iff {R S T P : ℝ} (h : IsPDOrdering R S T P)
    (x : Fin 2 → Fin 2) :
    IsNashEquilibrium (pdPayoff R S T P) x ↔ x = fun _ ↦ 1 := by
  rw [isPDOrdering_iff] at h
  constructor
  · intro hx
    have hx_on : IsNashEquilibriumOn (fun _ ↦ Set.univ) (pdPayoff R S T P) x :=
      isNashEquilibriumOn_univ_iff.mpr hx
    ext i
    have hne0 : x i ≠ 0 :=
      ne_of_isNashEquilibriumOn_of_strictlyDominatesOn hx_on (strictlyDominatesOn_pdPayoff h i)
    have hlt2 := (x i).isLt
    omega
  · rintro rfl
    intro i y
    fin_cases i <;> fin_cases y <;> simp <;> linarith

/-- Existence and uniqueness of a pure Nash equilibrium in `pdPayoff R S T P` under
`IsPDOrdering R S T P`. -/
theorem existsUnique_isNashEquilibrium_pdPayoff {R S T P : ℝ} (h : IsPDOrdering R S T P) :
    ∃! x : Fin 2 → Fin 2, IsNashEquilibrium (pdPayoff R S T P) x :=
  ⟨fun _ ↦ 1, (isNashEquilibrium_pdPayoff_iff h _).mpr rfl,
    fun _ hx ↦ (isNashEquilibrium_pdPayoff_iff h _).mp hx⟩

/-- Total two-player payoff (social welfare) at mutual cooperation `(fun _ ↦ 0)` equals `2 * R`. -/
theorem pdSocialWelfare_const_zero (R S T P : ℝ) :
    (∑ i : Fin 2, pdPayoff R S T P i (fun _ ↦ 0)) = 2 * R := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [pdPayoff_zero, pdPayoff_one, pdPayoffMatrix_apply, ↓reduceIte]
  ring

/-- Total two-player payoff (social welfare) at mutual defection `(fun _ ↦ 1)` equals `2 * P`. -/
theorem pdSocialWelfare_const_one (R S T P : ℝ) :
    (∑ i : Fin 2, pdPayoff R S T P i (fun _ ↦ 1)) = 2 * P := by
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  simp only [pdPayoff_zero, pdPayoff_one, pdPayoffMatrix_apply,
    (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
  ring

/-- Under `IsPDOrdering R S T P`, mutual cooperation `(fun _ ↦ 0)` achieves strictly higher
two-player social welfare (`2 * R`) than the unique Nash equilibrium of mutual defection (`2 * P`).
-/
theorem pdSocialWelfare_coop_gt_defect {R S T P : ℝ} (h : IsPDOrdering R S T P) :
    (∑ i : Fin 2, pdPayoff R S T P i (fun _ ↦ 1)) <
      ∑ i : Fin 2, pdPayoff R S T P i (fun _ ↦ 0) := by
  rw [pdSocialWelfare_const_one, pdSocialWelfare_const_zero]
  rw [isPDOrdering_iff] at h
  linarith

end PrisonersDilemmaGame

section DilemmaStrengthScaling

/-- Universal dilemma-strength scaling of the PD payoff matrix fixing $T - R = P - S = 1$,
parameterized by `R` and `P` with $S = P - 1$ and $T = R + 1$. -/
def scaledPDPayoffMatrix (R P : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  pdPayoffMatrix R (P - 1) (R + 1) P

/-- Definitional equality for `scaledPDPayoffMatrix`. -/
theorem scaledPDPayoffMatrix_def (R P : ℝ) :
    scaledPDPayoffMatrix R P = pdPayoffMatrix R (P - 1) (R + 1) P := by
  rfl

/-- Entrywise evaluation of `scaledPDPayoffMatrix`. -/
@[simp, grind =]
theorem scaledPDPayoffMatrix_apply (R P : ℝ) (i j : Fin 2) :
    scaledPDPayoffMatrix R P i j = pdPayoffMatrix R (P - 1) (R + 1) P i j := by
  rfl

/-- The universal dilemma-strength scaling satisfies $T - R = 1$ and $P - S = 1$ identically in
`R` and `P`. -/
theorem scaledPDPayoffMatrix_dilemmaGap (R P : ℝ) :
    scaledPDPayoffMatrix R P 1 0 - scaledPDPayoffMatrix R P 0 0 = 1 ∧
      scaledPDPayoffMatrix R P 1 1 - scaledPDPayoffMatrix R P 0 1 = 1 := by
  simp only [scaledPDPayoffMatrix_apply, pdPayoffMatrix_apply,
    (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte]
  constructor <;> ring

/-- Under the universal dilemma-strength scaling $T - R = P - S = 1$, the PD preference ordering
`IsPDOrdering R (P - 1) (R + 1) P` holds if and only if $P < R$. -/
theorem isPDOrdering_scaledPDPayoffMatrix_iff (R P : ℝ) :
    IsPDOrdering R (P - 1) (R + 1) P ↔ P < R := by
  rw [isPDOrdering_iff]
  constructor
  · intro h
    exact h.2.1
  · intro hPR
    exact ⟨by linarith, hPR, by linarith⟩

/-- Off-diagonal payoff sum identity $(P - 1) + (R + 1) = R + P$ in `scaledPDPayoffMatrix`. -/
theorem scaledPDPayoffMatrix_sum_offDiag (R P : ℝ) :
    scaledPDPayoffMatrix R P 0 1 + scaledPDPayoffMatrix R P 1 0 = R + P := by
  simp only [scaledPDPayoffMatrix_apply, pdPayoffMatrix_apply, ↓reduceIte,
    (by decide : (1 : Fin 2) ≠ 0)]
  ring

end DilemmaStrengthScaling

section BenchmarkDonationGame

/-- Benchmark Donation game payoff matrix with $(R, S, T, P) = (1, -1, 2, 0)$. -/
def benchmarkPDMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  pdPayoffMatrix 1 (-1) 2 0

/-- Definitional equality for `benchmarkPDMatrix`. -/
theorem benchmarkPDMatrix_def :
    benchmarkPDMatrix = pdPayoffMatrix 1 (-1) 2 0 := by
  rfl

/-- Entrywise evaluation of `benchmarkPDMatrix`. -/
@[simp, grind =]
theorem benchmarkPDMatrix_apply (i j : Fin 2) :
    benchmarkPDMatrix i j = pdPayoffMatrix 1 (-1) 2 0 i j := by
  rfl

/-- The benchmark Donation game matrix coincides with `scaledPDPayoffMatrix 1 0`. -/
theorem benchmarkPDMatrix_eq_scaled :
    benchmarkPDMatrix = scaledPDPayoffMatrix 1 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [benchmarkPDMatrix_apply, scaledPDPayoffMatrix_apply, pdPayoffMatrix_apply] <;>
    split_ifs <;> norm_num

/-- The benchmark Donation game parameters $(1, -1, 2, 0)$ satisfy `IsPDOrdering`. -/
theorem isPDOrdering_benchmark : IsPDOrdering 1 (-1) 2 0 := by
  rw [isPDOrdering_iff]
  norm_num

/-- The benchmark Donation game payoff `pdPayoff 1 (-1) 2 0` is an exact constant $-1$ shift of
`GameTheory.prisonersDilemmaPayoff` (which uses $(R, S, T, P) = (2, 0, 3, 1)$). -/
theorem pdPayoff_benchmark_eq_prisonersDilemmaPayoff_sub_one (i : Fin 2) (x : Fin 2 → Fin 2) :
    pdPayoff 1 (-1) 2 0 i x = prisonersDilemmaPayoff i x - 1 := by
  have hx0 : x 0 = 0 ∨ x 0 = 1 := by omega
  have hx1 : x 1 = 0 ∨ x 1 = 1 := by omega
  fin_cases i <;> rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
    simp only [Fin.zero_eta, Fin.mk_one, pdPayoff_zero, pdPayoff_one, pdPayoffMatrix_apply,
      prisonersDilemmaPayoff_zero, prisonersDilemmaPayoff_one, hx0, hx1,
      (by decide : (1 : Fin 2) ≠ 0), (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte] <;>
    norm_num

/-- Non-vacuity and parameterized witness across distinct dilemma strengths $R - P = 2$
(`scaledPDPayoffMatrix 2 0`) and $R - P = 1 / 2$ (`scaledPDPayoffMatrix (1 / 2) 0`), together with
a negative boundary witness at $R = P = 0$. -/
theorem exists_nontrivial_scaledPDPayoffMatrix_witnesses :
    ∃ (R₁ P₁ R₂ P₂ : ℝ),
      R₁ - P₁ = 2 ∧
      R₂ - P₂ = 1 / 2 ∧
      IsPDOrdering R₁ (P₁ - 1) (R₁ + 1) P₁ ∧
      IsPDOrdering R₂ (P₂ - 1) (R₂ + 1) P₂ ∧
      scaledPDPayoffMatrix R₁ P₁ ≠ scaledPDPayoffMatrix R₂ P₂ ∧
      ¬ IsPDOrdering 0 (0 - 1) (0 + 1) 0 := by
  refine ⟨2, 0, 1 / 2, 0, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [isPDOrdering_scaledPDPayoffMatrix_iff]
    norm_num
  · rw [isPDOrdering_scaledPDPayoffMatrix_iff]
    norm_num
  · intro heq
    have h00 : scaledPDPayoffMatrix 2 0 0 0 = scaledPDPayoffMatrix (1 / 2) 0 0 0 :=
      congrArg (fun M ↦ M 0 0) heq
    simp only [scaledPDPayoffMatrix_apply, pdPayoffMatrix_apply, ↓reduceIte] at h00
    norm_num at h00
  · rw [isPDOrdering_scaledPDPayoffMatrix_iff]
    norm_num

end BenchmarkDonationGame

end Papers.arxiv_2408_05373

end
