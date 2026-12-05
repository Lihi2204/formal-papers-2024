module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Claire Carson, Jakub Hercík, "The
   Detection and Correction of Silent Errors in Pipelined Krylov Subspace Methods",
   arXiv:2409.16796, https://arxiv.org/abs/2409.16796. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16796.ExactArithmetic
public import Papers.arxiv_2409_16796.VectorRounding

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Rounding Error Bounds for the ν-Gap and μ-Gap

This module formalizes the finite-precision rounding error analyses for the `ν`-gap and `μ`-gap
detection criteria of `Pipe-PR-CG` (both unpreconditioned and preconditioned) from Carson and
Hercík (`arXiv:2409.16796`):

1. **Gap definitions, detection bounds, and exact-arithmetic bridges**: `nuGap`, `nuGapBound`,
   `nuGapBoundPrecond` (with specialization `nuGapBoundPrecond_eq_nuGapBound_of_eq`), `muGap`,
   `muGapBound`, and exact vanishing on symmetric `Pipe-PR-CG` runs (`nuGap_pipePRCGRun_eq_zero`,
   `muGap_pipePRCGRun_eq_zero`).
2. **Quadratic-form bounds**: sharp algebraic inequalities `quadForm_nuGap_unprecond_le`,
   `quadForm_nuGap_two_term_le`, and `quadForm_nuGap_precond_le` yielding the constants `21` and
   `21 / 2`.
3. **Finite-precision `ν`-gap analysis**: explicit rounding recurrences `flNuPrimePrecond` and
   `flNuPrimeUnprecond`, non-asymptotic bounds with explicit quadratic remainder coefficients
   (`nuGap_flPrecond_le`, `nuGap_flUnprecond_le`, `nuGap_flUnprecond_fourTerm_le`), and asymptotic
   $O(\epsilon^2)$ excess theorems as $\epsilon \to 0^+$ (`isBigO_nuGap_flPrecond`,
   `isBigO_nuGap_flUnprecond`, `isBigO_nuGap_flUnprecond_fourTerm`).
4. **Finite-precision `μ`-gap analysis**: exact perturbation identity `muGap_identity`, triangle
   inequality bound `muGap_le_sum_deltas`, first-order detection bound
   `muGap_le_muGapBound_of_bounds`, concrete floating-point bound `muGap_flStep_le`, and
   $O(\epsilon^2)$ asymptotic form `isBigO_muGap_flStep`.
5. **Non-vacuity witness**: concrete `Fin 2` witness `exists_nuMuGap_witness_fin_two` showing
   strict positivity and bound satisfaction for preconditioned `ν`-gap, unpreconditioned `ν`-gap,
   and `μ`-gap simultaneously.

## Main declarations

- `Papers.arxiv_2409_16796.nuGap`, `Papers.arxiv_2409_16796.nuGapBound`,
  `Papers.arxiv_2409_16796.nuGapBoundPrecond`,
  `Papers.arxiv_2409_16796.nuGapBoundPrecond_eq_nuGapBound_of_eq`.
- `Papers.arxiv_2409_16796.muGap`, `Papers.arxiv_2409_16796.muGapBound`.
- `Papers.arxiv_2409_16796.quadForm_nuGap_unprecond_le`,
  `Papers.arxiv_2409_16796.quadForm_nuGap_two_term_le`,
  `Papers.arxiv_2409_16796.quadForm_nuGap_precond_le`.
- `Papers.arxiv_2409_16796.flNuPrimePrecond`,
  `Papers.arxiv_2409_16796.flNuPrimeUnprecond`,
  `Papers.arxiv_2409_16796.nuGapPrecondRemCoeff`,
  `Papers.arxiv_2409_16796.nuGap_flPrecond_le`,
  `Papers.arxiv_2409_16796.isBigO_nuGap_flPrecond`,
  `Papers.arxiv_2409_16796.nuGapUnprecondRemCoeff`,
  `Papers.arxiv_2409_16796.nuGap_flUnprecond_le`,
  `Papers.arxiv_2409_16796.isBigO_nuGap_flUnprecond`,
  `Papers.arxiv_2409_16796.nuGap_flUnprecond_fourTerm_le`,
  `Papers.arxiv_2409_16796.isBigO_nuGap_flUnprecond_fourTerm`.
- `Papers.arxiv_2409_16796.muGap_identity`,
  `Papers.arxiv_2409_16796.muGap_le_sum_deltas`,
  `Papers.arxiv_2409_16796.muGap_le_muGapBound_of_bounds`,
  `Papers.arxiv_2409_16796.muGap_flStep_le`,
  `Papers.arxiv_2409_16796.isBigO_muGap_flStep`.
- `Papers.arxiv_2409_16796.exists_nuMuGap_witness_fin_two`.

## Source correspondence

- Carson & Hercík (`arXiv:2409.16796`), Section `\ref{sec:detection}`:
  - Subsection 4.1 (`\nu`-gap, unpreconditioned and preconditioned): `nuGap`, `nuGapBound`,
    `nuGapBoundPrecond`, `quadForm_nuGap_*`, `flNuPrimePrecond`, `flNuPrimeUnprecond`,
    `nuGap_flPrecond_le`, `isBigO_nuGap_flPrecond`, `nuGap_flUnprecond_le`,
    `isBigO_nuGap_flUnprecond`.
  - Subsection 4.3 (`\mu`-gap, `\eqref{420}`–`\eqref{424}`): `muGap`, `muGapBound`,
    `muGap_identity`, `muGap_le_sum_deltas`, `muGap_le_muGapBound_of_bounds`,
    `muGap_flStep_le`, `isBigO_muGap_flStep`.
  - Subsection 4.5 and Algorithms 4–5: preconditioned generalizations (`nuGapBoundPrecond`,
    `nuGap_flPrecond_le`, `muGap_flStep_le`).

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2409_16796

/-! ### Gap definitions, bounds, and exact-arithmetic bridges -/

section GapDefinitions

/-- The `ν`-gap `|ν - ν'|` measuring discrepancy between recomputed and predicted `ν`. -/
noncomputable def nuGap (ν ν' : ℝ) : ℝ := |ν - ν'|

/-- Definitional expansion of `nuGap`. -/
theorem nuGap_def (ν ν' : ℝ) : nuGap ν ν' = |ν - ν'| := by rfl

/-- Nonnegativity of `nuGap`. -/
theorem nuGap_nonneg (ν ν' : ℝ) : 0 ≤ nuGap ν ν' := by rw [nuGap_def]; exact abs_nonneg _

/-- The `ν`-gap vanishes when the predicted and recomputed scalars coincide. -/
@[simp, grind =] theorem nuGap_self (ν : ℝ) : nuGap ν ν = 0 := by simp [nuGap_def]

/-- Symmetry of `nuGap`. -/
theorem nuGap_comm (ν ν' : ℝ) : nuGap ν ν' = nuGap ν' ν := by simp only [nuGap_def, abs_sub_comm]

/-- First-order finite-precision bound on the unpreconditioned `ν`-gap:
`ε * (21 + 6 * n) * (rPrevNorm ^ 2 + rCurrNorm ^ 2)`. -/
def nuGapBound (n : ℕ) (ε rPrevNorm rCurrNorm : ℝ) : ℝ :=
  ε * (21 + 6 * n) * (rPrevNorm ^ 2 + rCurrNorm ^ 2)

/-- Definitional expansion of `nuGapBound`. -/
theorem nuGapBound_def (n : ℕ) (ε rPrevNorm rCurrNorm : ℝ) :
    nuGapBound n ε rPrevNorm rCurrNorm =
      ε * (21 + 6 * (n : ℝ)) * (rPrevNorm ^ 2 + rCurrNorm ^ 2) := by rfl

/-- Nonnegativity of `nuGapBound` when `0 ≤ ε`. -/
theorem nuGapBound_nonneg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (rPrevNorm rCurrNorm : ℝ) :
    0 ≤ nuGapBound n ε rPrevNorm rCurrNorm := by rw [nuGapBound_def]; positivity

/-- First-order finite-precision bound on the preconditioned `ν`-gap:
`ε * ((21 + 6 * n) / 2) * (rPrevNorm^2 + rTildePrevNorm^2 + rCurrNorm^2 + rTildeCurrNorm^2)`. -/
noncomputable def nuGapBoundPrecond (n : ℕ)
    (ε rPrevNorm rTildePrevNorm rCurrNorm rTildeCurrNorm : ℝ) : ℝ :=
  ε * ((21 + 6 * n) / 2) *
    (rPrevNorm ^ 2 + rTildePrevNorm ^ 2 + rCurrNorm ^ 2 + rTildeCurrNorm ^ 2)

/-- Definitional expansion of `nuGapBoundPrecond`. -/
theorem nuGapBoundPrecond_def (n : ℕ)
    (ε rPrevNorm rTildePrevNorm rCurrNorm rTildeCurrNorm : ℝ) :
    nuGapBoundPrecond n ε rPrevNorm rTildePrevNorm rCurrNorm rTildeCurrNorm =
      ε * ((21 + 6 * (n : ℝ)) / 2) *
        (rPrevNorm ^ 2 + rTildePrevNorm ^ 2 + rCurrNorm ^ 2 + rTildeCurrNorm ^ 2) := by rfl

/-- Nonnegativity of `nuGapBoundPrecond` when `0 ≤ ε`. -/
theorem nuGapBoundPrecond_nonneg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (rPrevNorm rTildePrevNorm rCurrNorm rTildeCurrNorm : ℝ) :
    0 ≤ nuGapBoundPrecond n ε rPrevNorm rTildePrevNorm rCurrNorm rTildeCurrNorm := by
  rw [nuGapBoundPrecond_def]; positivity

/-- When preconditioned and unpreconditioned residual norms agree, `nuGapBoundPrecond` reduces
to `nuGapBound`. -/
theorem nuGapBoundPrecond_eq_nuGapBound_of_eq (n : ℕ)
    (ε rPrevNorm rTildePrevNorm rCurrNorm rTildeCurrNorm : ℝ)
    (hPrev : rTildePrevNorm = rPrevNorm) (hCurr : rTildeCurrNorm = rCurrNorm) :
    nuGapBoundPrecond n ε rPrevNorm rTildePrevNorm rCurrNorm rTildeCurrNorm =
      nuGapBound n ε rPrevNorm rCurrNorm := by
  rw [nuGapBoundPrecond_def, nuGapBound_def, hPrev, hCurr]; ring

/-- Simplification of `nuGapBoundPrecond` with equal preconditioned and unpreconditioned norms. -/
@[simp, grind =] theorem nuGapBoundPrecond_self (n : ℕ) (ε rPrevNorm rCurrNorm : ℝ) :
    nuGapBoundPrecond n ε rPrevNorm rPrevNorm rCurrNorm rCurrNorm =
      nuGapBound n ε rPrevNorm rCurrNorm :=
  nuGapBoundPrecond_eq_nuGapBound_of_eq n ε rPrevNorm rPrevNorm rCurrNorm rCurrNorm rfl rfl

/-- The `μ`-gap `|μ - σ|` measuring discrepancy between `μ_k = ⟪p_k, s_k⟫` and
`σ_k = ⟪r̃_k, s_k⟫`. -/
noncomputable def muGap (μ σ : ℝ) : ℝ := |μ - σ|

/-- Definitional expansion of `muGap`. -/
theorem muGap_def (μ σ : ℝ) : muGap μ σ = |μ - σ| := by rfl

/-- Nonnegativity of `muGap`. -/
theorem muGap_nonneg (μ σ : ℝ) : 0 ≤ muGap μ σ := by rw [muGap_def]; exact abs_nonneg _

/-- The `μ`-gap vanishes when `μ` and `σ` coincide. -/
@[simp, grind =] theorem muGap_self (μ : ℝ) : muGap μ μ = 0 := by simp [muGap_def]

/-- Symmetry of `muGap`. -/
theorem muGap_comm (μ σ : ℝ) : muGap μ σ = muGap σ μ := by simp only [muGap_def, abs_sub_comm]

/-- First-order detection bound on the `μ`-gap:
`|β| * |pPrev_sCurr| + ε * sCurrNorm *`
`(rTildeCurrNorm + 2 * |β| * pPrevNorm + n * (pCurrNorm + rTildeCurrNorm))`. -/
noncomputable def muGapBound (n : ℕ)
    (ε β pPrev_sCurr rTildeCurrNorm sCurrNorm pPrevNorm pCurrNorm : ℝ) : ℝ :=
  |β| * |pPrev_sCurr| +
    ε * sCurrNorm * (rTildeCurrNorm + 2 * |β| * pPrevNorm + n * (pCurrNorm + rTildeCurrNorm))

/-- Definitional expansion of `muGapBound`. -/
theorem muGapBound_def (n : ℕ)
    (ε β pPrev_sCurr rTildeCurrNorm sCurrNorm pPrevNorm pCurrNorm : ℝ) :
    muGapBound n ε β pPrev_sCurr rTildeCurrNorm sCurrNorm pPrevNorm pCurrNorm =
      |β| * |pPrev_sCurr| +
        ε * sCurrNorm *
          (rTildeCurrNorm + 2 * |β| * pPrevNorm + (n : ℝ) * (pCurrNorm + rTildeCurrNorm)) := by
  rfl

/-- Nonnegativity of `muGapBound` for nonnegative `ε` and norm arguments. -/
theorem muGapBound_nonneg (n : ℕ) {ε rTildeCurrNorm sCurrNorm pPrevNorm pCurrNorm : ℝ}
    (hε : 0 ≤ ε) (hrT : 0 ≤ rTildeCurrNorm) (hs : 0 ≤ sCurrNorm)
    (hpP : 0 ≤ pPrevNorm) (hpC : 0 ≤ pCurrNorm) (β pPrev_sCurr : ℝ) :
    0 ≤ muGapBound n ε β pPrev_sCurr rTildeCurrNorm sCurrNorm pPrevNorm pCurrNorm := by
  rw [muGapBound_def]; positivity

/-- In exact arithmetic with symmetric preconditioner `M`, the `ν`-gap of `pipePRCGRun`
vanishes at every iteration `k`. -/
theorem nuGap_pipePRCGRun_eq_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (A : Matrix (Fin n) (Fin n) ℝ) (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    nuGap (pipePRCGRun A M b x₀ k).nu (pipePRCGRun A M b x₀ k).nuPrime = 0 := by
  rw [pipePRCGRun_nuPrime_eq_nu hM A b x₀ k, nuGap_self]

/-- In exact arithmetic with symmetric `A` and `M` and no breakdown before iteration `k ≥ 1`,
the `μ`-gap of `pipePRCGRun` vanishes at iteration `k`. -/
theorem muGap_pipePRCGRun_eq_zero {n : ℕ} {A M : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hM : M.IsSymm) (b x₀ : EuclideanSpace ℝ (Fin n)) {k : ℕ} (hk : 1 ≤ k)
    (hnb : ∀ j < k, (pipePRCGRun A M b x₀ j).nu ≠ 0 ∧ (pipePRCGRun A M b x₀ j).mu ≠ 0) :
    muGap (pipePRCGRun A M b x₀ k).mu (pipePRCGRun A M b x₀ k).sigma = 0 := by
  rw [pipePRCGRun_mu_eq_sigma hA hM b x₀ hk hnb, muGap_self]

end GapDefinitions

/-! ### Exact algebraic quadratic-form lemmas -/

section QuadraticForms

/-- Quadratic-form bound for the unpreconditioned four-term `ν`-gap analysis:
`12 a^2 + 20 a b + 8 b^2 ≤ 21 (a^2 + b^2)`. -/
theorem quadForm_nuGap_unprecond_le (a b : ℝ) :
    12 * a ^ 2 + 20 * a * b + 8 * b ^ 2 ≤ 21 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (9 * a - 10 * b), sq_nonneg b]

/-- Quadratic-form bound for the unpreconditioned two-term `ν`-gap formula including rounding
of the factor `2`: `13 a^2 + 20 a b + 7 b^2 ≤ 21 (a^2 + b^2)`. -/
theorem quadForm_nuGap_two_term_le (a b : ℝ) :
    13 * a ^ 2 + 20 * a * b + 7 * b ^ 2 ≤ 21 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (4 * a - 5 * b), sq_nonneg b]

/-- Quadratic-form bound for the preconditioned `ν`-gap analysis:
`12 a₁ a₂ + 10 a₂ b₁ + 10 a₁ b₂ + 8 b₁ b₂ ≤ (21 / 2) (a₁^2 + a₂^2 + b₁^2 + b₂^2)`. -/
theorem quadForm_nuGap_precond_le (a₁ a₂ b₁ b₂ : ℝ) :
    12 * a₁ * a₂ + 10 * a₂ * b₁ + 10 * a₁ * b₂ + 8 * b₁ * b₂ ≤
      (21 / 2) * (a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂),
    sq_nonneg (9 * a₁ - 10 * b₂), sq_nonneg b₂, sq_nonneg (9 * a₂ - 10 * b₁), sq_nonneg b₁]

private lemma quadForm_nuGap_n_precond_le (a₁ a₂ b₁ b₂ : ℝ) :
    4 * a₁ * a₂ + 2 * a₂ * b₁ + 2 * a₁ * b₂ + 2 * b₁ * b₂ ≤
      3 * (a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - b₂), sq_nonneg (a₂ - b₁),
    sq_nonneg (b₁ - b₂), sq_nonneg b₁, sq_nonneg b₂]

private lemma quadForm_nuGap_n_unprecond_le (a b : ℝ) :
    4 * a ^ 2 + 4 * a * b + 2 * b ^ 2 ≤ 6 * (a ^ 2 + b ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg b]

end QuadraticForms

/-! ### Finite-precision ν-gap recurrences and bounds -/

section NuGapBounds

/-- Floating-point evaluation of the preconditioned predicted scalar
`ν'_k = (ν_{k-1} - α_{k-1} σ_{k-1}) - (α_{k-1} φ_{k-1} - α_{k-1}^2 γ_{k-1})`
with explicit relative rounding perturbations `δ₁, …, δ₇`. -/
def flNuPrimePrecond (νPrev α σPrev φPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ) : ℝ :=
  FloatingPoint.flSub
    (FloatingPoint.flSub νPrev (FloatingPoint.flMul α σPrev δ₁) δ₂)
    (FloatingPoint.flSub (FloatingPoint.flMul α φPrev δ₃)
      (FloatingPoint.flMul (FloatingPoint.flMul α α δ₄) γPrev δ₅) δ₆)
    δ₇

/-- Definitional expansion of `flNuPrimePrecond`. -/
theorem flNuPrimePrecond_def (νPrev α σPrev φPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ) :
    flNuPrimePrecond νPrev α σPrev φPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ =
      FloatingPoint.flSub
        (FloatingPoint.flSub νPrev (FloatingPoint.flMul α σPrev δ₁) δ₂)
        (FloatingPoint.flSub (FloatingPoint.flMul α φPrev δ₃)
          (FloatingPoint.flMul (FloatingPoint.flMul α α δ₄) γPrev δ₅) δ₆)
        δ₇ := by rfl

/-- With zero rounding perturbations, `flNuPrimePrecond` equals the exact recurrence
`νPrev - α * σPrev - α * φPrev + α^2 * γPrev`. -/
@[simp, grind =] theorem flNuPrimePrecond_zero_pert (νPrev α σPrev φPrev γPrev : ℝ) :
    flNuPrimePrecond νPrev α σPrev φPrev γPrev 0 0 0 0 0 0 0 =
      νPrev - α * σPrev - α * φPrev + α ^ 2 * γPrev := by
  rw [flNuPrimePrecond_def]; simp [FloatingPoint.flSub_def, FloatingPoint.flMul_def]; ring

/-- With zero rounding perturbations, `flNuPrimePrecond` matches `pipePRCGStep`'s `nuPrime`. -/
theorem flNuPrimePrecond_pipePRCGStep {n : ℕ} (A M : Matrix (Fin n) (Fin n) ℝ)
    (st : PipePRCGState n) :
    flNuPrimePrecond st.nu st.alpha st.sigma st.phi st.gamma 0 0 0 0 0 0 0 =
      (pipePRCGStep A M st).nuPrime := by
  rw [flNuPrimePrecond_zero_pert, pipePRCGStep_nuPrime]

/-- Floating-point evaluation of the unpreconditioned predicted scalar
`ν'_k = (ν_{k-1} - 2 α_{k-1} σ_{k-1}) + α_{k-1}^2 γ_{k-1}`
with explicit relative rounding perturbations `δ₁, …, δ₆` (including rounding of `2 * (α σ)`). -/
def flNuPrimeUnprecond (νPrev α σPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) : ℝ :=
  FloatingPoint.flAdd
    (FloatingPoint.flSub νPrev
      (FloatingPoint.flMul 2 (FloatingPoint.flMul α σPrev δ₁) δ₂) δ₃)
    (FloatingPoint.flMul (FloatingPoint.flMul α α δ₄) γPrev δ₅) δ₆

/-- Definitional expansion of `flNuPrimeUnprecond`. -/
theorem flNuPrimeUnprecond_def (νPrev α σPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ) :
    flNuPrimeUnprecond νPrev α σPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ =
      FloatingPoint.flAdd
        (FloatingPoint.flSub νPrev
          (FloatingPoint.flMul 2 (FloatingPoint.flMul α σPrev δ₁) δ₂) δ₃)
        (FloatingPoint.flMul (FloatingPoint.flMul α α δ₄) γPrev δ₅) δ₆ := by rfl

/-- With zero rounding perturbations, `flNuPrimeUnprecond` equals
`νPrev - 2 * α * σPrev + α^2 * γPrev`. -/
@[simp, grind =] theorem flNuPrimeUnprecond_zero_pert (νPrev α σPrev γPrev : ℝ) :
    flNuPrimeUnprecond νPrev α σPrev γPrev 0 0 0 0 0 0 =
      νPrev - 2 * α * σPrev + α ^ 2 * γPrev := by
  rw [flNuPrimeUnprecond_def]
  simp [FloatingPoint.flAdd_def, FloatingPoint.flSub_def, FloatingPoint.flMul_def]; ring

/-- With zero rounding perturbations, `flNuPrimeUnprecond` matches the unpreconditioned
`pipePRCGRun` prediction for `M = 1`. -/
theorem flNuPrimeUnprecond_pipePRCGRun_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (b x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    let st := pipePRCGRun A 1 b x₀ k
    flNuPrimeUnprecond st.nu st.alpha st.sigma st.gamma 0 0 0 0 0 0 =
      (pipePRCGRun A 1 b x₀ (k + 1)).nuPrime := by
  dsimp only; rw [flNuPrimeUnprecond_zero_pert, pipePRCGRun_one_nuPrime_eq]

private lemma isBigO_mul_sq_of_nonneg_of_le_pos {f : ℝ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hf : ∀ u : ℝ, 0 ≤ u → u ≤ c → |f u| ≤ C * u ^ 2) :
    f =O[𝓝[≥] (0 : ℝ)] fun u : ℝ ↦ u ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
  have hmem : Set.Icc (0 : ℝ) c ∈ 𝓝[≥] (0 : ℝ) := by
    rw [mem_nhdsWithin]; exact ⟨Set.Iio c, isOpen_Iio, hc, fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩
  filter_upwards [hmem] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]; exact hf u hu.1 hu.2

private lemma eps_quarter_bounds {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) :
    (1 + ε) ^ 2 ≤ 1 + 6 * ε ∧ (1 + ε) ^ 3 ≤ 1 + 6 * ε ∧ (1 + ε) ^ 4 ≤ 1 + 6 * ε ∧
      ε * (1 + ε) ^ 2 ≤ ε + (9 / 4 : ℝ) * ε ^ 2 ∧ ε * (1 + ε) ^ 3 ≤ ε + 4 * ε ^ 2 ∧
      (2 * ε + ε ^ 2) * (1 + ε) ≤ 2 * ε + 4 * ε ^ 2 ∧
      (2 * ε + ε ^ 2) * (1 + ε) ^ 2 ≤ 2 * ε + 7 * ε ^ 2 := by
  have h2 : ε ^ 2 ≤ (1 / 4 : ℝ) * ε := by nlinarith only [hε0, hε4]
  have h3 : ε ^ 3 ≤ (1 / 16 : ℝ) * ε := by nlinarith only [hε0, hε4, h2]
  have h4 : ε ^ 4 ≤ (1 / 64 : ℝ) * ε := by nlinarith only [hε0, hε4, h3]
  have h32 : ε ^ 3 ≤ (1 / 4 : ℝ) * ε ^ 2 := by nlinarith only [hε0, hε4, sq_nonneg ε]
  have h42 : ε ^ 4 ≤ (1 / 16 : ℝ) * ε ^ 2 := by nlinarith only [hε0, hε4, h32]
  exact ⟨by linarith only [show (1 + ε) ^ 2 = 1 + 2 * ε + ε ^ 2 from by ring, h2, hε0],
    by linarith only [show (1 + ε) ^ 3 = 1 + 3 * ε + 3 * ε ^ 2 + ε ^ 3 from by ring, h2, h3, hε0],
    by linarith only [show (1 + ε) ^ 4 = 1 + 4 * ε + 6 * ε ^ 2 + 4 * ε ^ 3 + ε ^ 4 from by ring,
      h2, h3, h4, hε0],
    by linarith only [show ε * (1 + ε) ^ 2 = ε + 2 * ε ^ 2 + ε ^ 3 from by ring, h32, sq_nonneg ε],
    by linarith only [show ε * (1 + ε) ^ 3 = ε + 3 * ε ^ 2 + 3 * ε ^ 3 + ε ^ 4 from by ring,
      h32, h42, sq_nonneg ε],
    by linarith only [show (2 * ε + ε ^ 2) * (1 + ε) = 2 * ε + 3 * ε ^ 2 + ε ^ 3 from by ring,
      h32, sq_nonneg ε],
    by linarith only [show (2 * ε + ε ^ 2) * (1 + ε) ^ 2 =
      2 * ε + 5 * ε ^ 2 + 4 * ε ^ 3 + ε ^ 4 from by ring, h32, h42, sq_nonneg ε]⟩

private lemma abs_one_add_le {d ε : ℝ} (hd : |d| ≤ ε) : |1 + d| ≤ 1 + ε :=
  (abs_add_le 1 d).trans (by simp only [abs_one]; linarith only [hd])

private lemma abs_prod_err_le {d₁ d₂ ε : ℝ} (h₁ : |d₁| ≤ ε) (h₂ : |d₂| ≤ ε) :
    |d₁ + d₂ + d₁ * d₂| ≤ 2 * ε + ε ^ 2 := by
  have hε : 0 ≤ ε := le_trans (abs_nonneg d₁) h₁
  calc |d₁ + d₂ + d₁ * d₂| ≤ |d₁ + d₂| + |d₁ * d₂| := abs_add_le _ _
    _ ≤ (|d₁| + |d₂|) + |d₁| * |d₂| := by rw [abs_mul]; gcongr; exact abs_add_le _ _
    _ ≤ ε + ε + ε * ε := by gcongr
    _ = 2 * ε + ε ^ 2 := by ring

private lemma abs_flMul_pert_sub_le (α δσ σ₀ δ : ℝ) {ε : ℝ} (hδ : |δ| ≤ ε) :
    |α * δσ * (1 + δ) + α * σ₀ * δ| ≤ |α| * |δσ| * (1 + ε) + |α * σ₀| * ε := by
  have h1 := abs_one_add_le hδ
  calc |α * δσ * (1 + δ) + α * σ₀ * δ| ≤ |α * δσ * (1 + δ)| + |α * σ₀ * δ| := abs_add_le _ _
    _ = |α| * |δσ| * |1 + δ| + |α * σ₀| * |δ| := by simp only [abs_mul]
    _ ≤ _ := by gcongr

private lemma abs_pert_add_mul_le {a b₁ b₂ d d₀ ε : ℝ} (hd : |d| ≤ ε)
    (ha : |a| ≤ b₁) (hd0 : |d₀| ≤ b₂) :
    |a * (1 + d) + d₀ * d| ≤ b₁ * (1 + ε) + b₂ * ε := by
  have h1 := abs_one_add_le hd
  have hb1 : 0 ≤ b₁ := le_trans (abs_nonneg a) ha
  have hb2 : 0 ≤ b₂ := le_trans (abs_nonneg d₀) hd0
  calc |a * (1 + d) + d₀ * d| ≤ |a * (1 + d)| + |d₀ * d| := abs_add_le _ _
    _ = |a| * |1 + d| + |d₀| * |d| := by simp only [abs_mul]
    _ ≤ _ := by gcongr

private lemma norm_flAxpySub_le_quarter {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : ∀ i, |δMul i| ≤ ε ∧ |δAdd i| ≤ ε) :
    ‖flAxpySub x a y δMul δAdd‖ ≤ (5 / 4 : ℝ) * ‖x‖ + (25 / 16 : ℝ) * |a| * ‖y‖ := by
  have herr := norm_flAxpySub_sub_le x a y δMul δAdd hε0 (fun i ↦ (hδ i).1) (fun i ↦ (hδ i).2)
  have htri := norm_le_norm_sub_add (flAxpySub x a y δMul δAdd) (x - a • y)
  have hexact : ‖x - a • y‖ ≤ ‖x‖ + |a| * ‖y‖ :=
    le_trans (norm_sub_le _ _) (by rw [norm_smul, Real.norm_eq_abs])
  have h1 := mul_le_mul_of_nonneg_right hε4 (by positivity : 0 ≤ ‖x‖ + 2 * |a| * ‖y‖)
  have h2 : ε ^ 2 * |a| * ‖y‖ ≤ (1 / 16 : ℝ) * (|a| * ‖y‖) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hε0, hε4]) (by positivity)
  linarith only [herr, htri, hexact, h1, h2]

private lemma flAxpySub_step_bounds {n : ℕ} (rPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (sPrev : EuclideanSpace ℝ (Fin n)) (δMul δAdd : Fin n → ℝ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδ : ∀ i, |δMul i| ≤ ε ∧ |δAdd i| ≤ ε) :
    let rCurr := flAxpySub rPrev αPrev sPrev δMul δAdd
    let δr := rCurr - (rPrev - αPrev • sPrev)
    |αPrev| * ‖sPrev‖ ≤ (20 / 7 : ℝ) * (‖rPrev‖ + ‖rCurr‖) ∧
      |αPrev| * ‖sPrev‖ ≤ (‖rPrev‖ + ‖rCurr‖) + (52 / 7 : ℝ) * ε * (‖rPrev‖ + ‖rCurr‖) ∧
      ‖δr‖ ≤ ε * (3 * ‖rPrev‖ + 2 * ‖rCurr‖) + 18 * ε ^ 2 * (‖rPrev‖ + ‖rCurr‖) ∧
      ‖δr‖ ≤ (15 / 2 : ℝ) * ε * (‖rPrev‖ + ‖rCurr‖) := by
  intro rCurr δr
  have hδr_raw := norm_flAxpySub_sub_le rPrev αPrev sPrev δMul δAdd hε0
    (fun i ↦ (hδ i).1) (fun i ↦ (hδ i).2)
  have hS_le : |αPrev| * ‖sPrev‖ ≤ ‖rPrev‖ + ‖rCurr‖ + ‖δr‖ := by
    have hv : αPrev • sPrev = rPrev - rCurr + δr := by simp only [δr]; abel
    calc |αPrev| * ‖sPrev‖ = ‖rPrev - rCurr + δr‖ := by rw [← Real.norm_eq_abs, ← norm_smul, hv]
      _ ≤ ‖rPrev - rCurr‖ + ‖δr‖ := norm_add_le _ _
      _ ≤ ‖rPrev‖ + ‖rCurr‖ + ‖δr‖ := by linarith [norm_sub_le rPrev rCurr]
  have hS_nn : 0 ≤ |αPrev| * ‖sPrev‖ := by positivity
  have hrP_le : ‖rPrev‖ ≤ ‖rPrev‖ + ‖rCurr‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hS20 : |αPrev| * ‖sPrev‖ ≤ (20 / 7 : ℝ) * (‖rPrev‖ + ‖rCurr‖) := by
    linarith only [hδr_raw, hS_le,
      mul_le_mul_of_nonneg_right (by nlinarith only [hε0, hε4] : 2 * ε + ε ^ 2 ≤ 9 / 16) hS_nn,
      le_trans (mul_le_mul_of_nonneg_right hε4 (norm_nonneg rPrev))
        (mul_le_mul_of_nonneg_left hrP_le (by norm_num : (0 : ℝ) ≤ 1 / 4))]
  have hS52 : |αPrev| * ‖sPrev‖ ≤
      (‖rPrev‖ + ‖rCurr‖) + (52 / 7 : ℝ) * ε * (‖rPrev‖ + ‖rCurr‖) := by
    linarith only [hδr_raw, hS_le, mul_le_mul_of_nonneg_left hrP_le hε0,
      mul_le_mul (by nlinarith only [hε0, hε4] : 2 * ε + ε ^ 2 ≤ (9 / 4 : ℝ) * ε)
        hS20 hS_nn (by positivity)]
  have hδr_le : ‖δr‖ ≤ ε * (3 * ‖rPrev‖ + 2 * ‖rCurr‖) + 18 * ε ^ 2 * (‖rPrev‖ + ‖rCurr‖) := by
    linarith only [hδr_raw, mul_le_mul_of_nonneg_left hS52 (by positivity : 0 ≤ 2 * ε),
      mul_le_mul_of_nonneg_left hS20 (sq_nonneg ε),
      (by positivity : 0 ≤ ε ^ 2 * (‖rPrev‖ + ‖rCurr‖))]
  have hδr_lin : ‖δr‖ ≤ (15 / 2 : ℝ) * ε * (‖rPrev‖ + ‖rCurr‖) := by
    have h32 := mul_le_mul_of_nonneg_left
      (by linarith [norm_nonneg rPrev, norm_nonneg rCurr] :
        3 * ‖rPrev‖ + 2 * ‖rCurr‖ ≤ 3 * (‖rPrev‖ + ‖rCurr‖)) hε0
    have hsq : 18 * ε ^ 2 * (‖rPrev‖ + ‖rCurr‖) ≤ (9 / 2 : ℝ) * ε * (‖rPrev‖ + ‖rCurr‖) := by
      nlinarith only [(by nlinarith only [hε0, hε4] : ε ^ 2 ≤ (1 / 4 : ℝ) * ε),
        (by positivity : 0 ≤ ‖rPrev‖ + ‖rCurr‖)]
    linarith only [hδr_le, h32, hsq]
  exact ⟨hS20, hS52, hδr_le, hδr_lin⟩

private lemma abs_flInner_sub_le_coeff {n : ℕ} (x y : EuclideanSpace ℝ (Fin n))
    (δ η : Fin n → ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hδη : ∀ i, |δ i| ≤ ε ∧ |η i| ≤ ε) :
    |flInner x y δ η - ⟪x, y⟫_ℝ| ≤
      ((n : ℝ) * ε + FloatingPoint.binomQuadCoeff n 1 * ε ^ 2) * ‖x‖ * ‖y‖ := by
  have hraw := abs_flInner_sub_le x y δ η hε0 (fun i ↦ (hδη i).1) (fun i ↦ (hδη i).2)
  rw [FloatingPoint.binomQuadRem_eq_binomQuadCoeff_mul_sq] at hraw
  have h1 := mul_le_mul_of_nonneg_right
    (FloatingPoint.binomQuadCoeff_mono_right n hε0 (by linarith only [hε4] : ε ≤ 1)) (sq_nonneg ε)
  nlinarith only [hraw, h1, (by positivity : 0 ≤ ‖x‖ * ‖y‖)]

private lemma flInner_quad_bound {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → ℝ)
    {Q ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hδη : ∀ i, |δ i| ≤ ε ∧ |η i| ≤ ε)
    (hxy : ‖x‖ * ‖y‖ ≤ Q) :
    |flInner x y δ η - ⟪x, y⟫_ℝ| ≤
      (n : ℝ) * ε * (‖x‖ * ‖y‖) + FloatingPoint.binomQuadCoeff n 1 * Q * ε ^ 2 := by
  have hq := FloatingPoint.binomQuadCoeff_nonneg n zero_le_one
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hq) (sq_nonneg ε)
  linarith only [abs_flInner_sub_le_coeff x y δ η hε0 hε4 hδη, h1,
    show ((n : ℝ) * ε + FloatingPoint.binomQuadCoeff n 1 * ε ^ 2) * ‖x‖ * ‖y‖ =
      (n : ℝ) * ε * (‖x‖ * ‖y‖) +
      FloatingPoint.binomQuadCoeff n 1 * (‖x‖ * ‖y‖) * ε ^ 2 from by ring]

private lemma flInner_scaled_axpy_le {n : ℕ} (x s : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → ℝ)
    {c A Q ε : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hδη : ∀ i, |δ i| ≤ ε ∧ |η i| ≤ ε)
    (hS20 : c * ‖s‖ ≤ (20 / 7 : ℝ) * A) (hS52 : c * ‖s‖ ≤ A + (52 / 7 : ℝ) * ε * A)
    (hxA : ‖x‖ * A ≤ Q) :
    c * |⟪x, s⟫_ℝ| ≤ ‖x‖ * A + 8 * ε * Q ∧
      c * |flInner x s δ η - ⟪x, s⟫_ℝ| ≤
        (n : ℝ) * ε * (‖x‖ * A) +
          (8 * (n : ℝ) + 3 * FloatingPoint.binomQuadCoeff n 1) * Q * ε ^ 2 := by
  have hq := FloatingPoint.binomQuadCoeff_nonneg n zero_le_one
  have hxA_nn := mul_nonneg (norm_nonneg x) hA
  have hxS_52 := mul_le_mul_of_nonneg_left hS52 (norm_nonneg x)
  have hxS_20 := mul_le_mul_of_nonneg_left hS20 (norm_nonneg x)
  have hraw := mul_le_mul_of_nonneg_left (abs_flInner_sub_le_coeff x s δ η hε0 hε4 hδη) hc
  have hcs := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x s) hc
  refine ⟨by nlinarith only [hcs, hxS_52, hε0, hxA, hxA_nn], ?_⟩
  have h1 : (52 / 7 : ℝ) * (n : ℝ) * (‖x‖ * A) +
      (20 / 7 : ℝ) * FloatingPoint.binomQuadCoeff n 1 * (‖x‖ * A) ≤
      (8 * (n : ℝ) + 3 * FloatingPoint.binomQuadCoeff n 1) * (‖x‖ * A) := by
    have : 0 ≤ (‖x‖ * A) * (n : ℝ) := by positivity
    have : 0 ≤ (‖x‖ * A) * FloatingPoint.binomQuadCoeff n 1 := by positivity
    linarith only [‹0 ≤ ‖x‖ * A * ↑n›, ‹0 ≤ ‖x‖ * A * FloatingPoint.binomQuadCoeff n 1›]
  have hQ := mul_le_mul_of_nonneg_right
    (h1.trans (mul_le_mul_of_nonneg_left hxA (by positivity))) (sq_nonneg ε)
  linarith only [hraw, mul_le_mul_of_nonneg_left hxS_52 (by positivity : 0 ≤ (n : ℝ) * ε),
    mul_le_mul_of_nonneg_left hxS_20 (by positivity : 0 ≤ FloatingPoint.binomQuadCoeff n 1 * ε ^ 2),
    hQ, show c * (((n : ℝ) * ε + FloatingPoint.binomQuadCoeff n 1 * ε ^ 2) * ‖x‖ * ‖s‖) =
      (n : ℝ) * ε * (‖x‖ * (c * ‖s‖)) +
      FloatingPoint.binomQuadCoeff n 1 * ε ^ 2 * (‖x‖ * (c * ‖s‖)) from by ring,
    show (52 / 7 * (n : ℝ) * (‖x‖ * A) +
      20 / 7 * FloatingPoint.binomQuadCoeff n 1 * (‖x‖ * A)) * ε ^ 2 =
      52 / 7 * (n : ℝ) * (‖x‖ * A) * ε ^ 2 +
      20 / 7 * FloatingPoint.binomQuadCoeff n 1 * (‖x‖ * A) * ε ^ 2 from by ring]

private lemma flInner_sq_axpy_le {n : ℕ} (s₁ s₂ : EuclideanSpace ℝ (Fin n)) (δ η : Fin n → ℝ)
    {c₁ c₂ A₁ A₂ Q ε : ℝ} (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂)
    (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂) (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hδη : ∀ i, |δ i| ≤ ε ∧ |η i| ≤ ε)
    (h1_20 : c₁ * ‖s₁‖ ≤ (20 / 7 : ℝ) * A₁) (h1_52 : c₁ * ‖s₁‖ ≤ A₁ + (52 / 7 : ℝ) * ε * A₁)
    (h2_20 : c₂ * ‖s₂‖ ≤ (20 / 7 : ℝ) * A₂) (h2_52 : c₂ * ‖s₂‖ ≤ A₂ + (52 / 7 : ℝ) * ε * A₂)
    (hA12 : A₁ * A₂ ≤ Q) :
    (c₁ * c₂) * |⟪s₁, s₂⟫_ℝ| ≤ A₁ * A₂ + 29 * ε * Q ∧
      (c₁ * c₂) * |flInner s₁ s₂ δ η - ⟪s₁, s₂⟫_ℝ| ≤
        (n : ℝ) * ε * (A₁ * A₂) +
          (29 * (n : ℝ) + 9 * FloatingPoint.binomQuadCoeff n 1) * Q * ε ^ 2 := by
  have hq := FloatingPoint.binomQuadCoeff_nonneg n zero_le_one
  have hA12_nn := mul_nonneg hA1 hA2
  have h21' : (c₁ * ‖s₁‖) * (c₂ * ‖s₂‖) ≤ A₁ * A₂ + 29 * ε * (A₁ * A₂) := by
    have hc : (A₁ + (52 / 7 : ℝ) * ε * A₁) * (A₂ + (52 / 7 : ℝ) * ε * A₂) =
        A₁ * A₂ + ((52 / 7 : ℝ) * (2 + (52 / 7 : ℝ) * ε)) * (ε * (A₁ * A₂)) := by ring
    linarith only [mul_le_mul h1_52 h2_52 (by positivity) (by positivity), hc,
      mul_le_mul_of_nonneg_right (by nlinarith only [hε0, hε4] :
        (52 / 7 : ℝ) * (2 + (52 / 7 : ℝ) * ε) ≤ 29) (mul_nonneg hε0 hA12_nn)]
  have h400 : (c₁ * ‖s₁‖) * (c₂ * ‖s₂‖) ≤ 9 * (A₁ * A₂) := by
    have := mul_le_mul h1_20 h2_20 (by positivity) (by positivity); nlinarith only [this, hA12_nn]
  have hcs := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm s₁ s₂) (mul_nonneg hc1 hc2)
  have hraw := mul_le_mul_of_nonneg_left
    (abs_flInner_sub_le_coeff s₁ s₂ δ η hε0 hε4 hδη) (mul_nonneg hc1 hc2)
  refine ⟨by nlinarith only [hcs, h21', hA12, hε0,
    show c₁ * c₂ * (‖s₁‖ * ‖s₂‖) = (c₁ * ‖s₁‖) * (c₂ * ‖s₂‖) from by ring], ?_⟩
  have hQ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA12
    (by positivity : 0 ≤ 29 * (n : ℝ) + 9 * FloatingPoint.binomQuadCoeff n 1)) (sq_nonneg ε)
  linarith only [hraw, mul_le_mul_of_nonneg_left h21' (by positivity : 0 ≤ (n : ℝ) * ε),
    mul_le_mul_of_nonneg_left h400 (by positivity : 0 ≤ FloatingPoint.binomQuadCoeff n 1 * ε ^ 2),
    hQ, show c₁ * c₂ * (((n : ℝ) * ε + FloatingPoint.binomQuadCoeff n 1 * ε ^ 2) * ‖s₁‖ * ‖s₂‖) =
      (n : ℝ) * ε * ((c₁ * ‖s₁‖) * (c₂ * ‖s₂‖)) +
      FloatingPoint.binomQuadCoeff n 1 * ε ^ 2 * ((c₁ * ‖s₁‖) * (c₂ * ‖s₂‖)) from by ring,
    show (29 * (n : ℝ) + 9 * FloatingPoint.binomQuadCoeff n 1) * (A₁ * A₂) * ε ^ 2 =
      29 * (n : ℝ) * (A₁ * A₂) * ε ^ 2 +
      9 * FloatingPoint.binomQuadCoeff n 1 * (A₁ * A₂) * ε ^ 2 from by ring]

private lemma mul_linear_quad_le {x M K a b mBound Q ε : ℝ}
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hQ : 0 ≤ Q)
    (hx : x ≤ M + K * ε * Q) (hM : M ≤ mBound * Q) :
    x * (a * ε + b * ε ^ 2) ≤
      a * M * ε + (a * K + b * (mBound + K / 4)) * Q * ε ^ 2 := by
  have hm := mul_le_mul_of_nonneg_right hx (mul_nonneg ha hε0)
  have hKεQ : K * Q * ε ≤ (K / 4) * Q := by
    have := mul_le_mul_of_nonneg_right hε4 (mul_nonneg hK hQ); linarith only [this]
  have h2 := mul_le_mul_of_nonneg_right
    (by linarith only [hx, hM, hKεQ] : x ≤ (mBound + K / 4) * Q) (by positivity : 0 ≤ b * ε ^ 2)
  linarith only [hm, h2,
    show (M + K * ε * Q) * (a * ε) = a * M * ε + a * K * Q * ε ^ 2 from by ring]

private lemma one_add_six_eps_n_le {X M A c Q ε : ℝ} {n : ℕ}
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4) (hQ : 0 ≤ Q)
    (hX : X ≤ (n : ℝ) * ε * M + A * Q * ε ^ 2) (hM : M ≤ c * Q) (hA : 0 ≤ A)
    {A' : ℝ} (hA' : (6 * c) * (n : ℝ) + (5 / 2 : ℝ) * A ≤ A') :
    (1 + 6 * ε) * X ≤ (n : ℝ) * ε * M + A' * Q * ε ^ 2 := by
  have hmul := mul_le_mul_of_nonneg_left hX (by linarith only [hε0] : 0 ≤ 1 + 6 * ε)
  have h6 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ 6 * (n : ℝ) * ε ^ 2)
  have h52 := mul_le_mul_of_nonneg_right (by linarith only [hε4] : 1 + 6 * ε ≤ 5 / 2)
    (by positivity : 0 ≤ A * Q * ε ^ 2)
  have hA'_Q := mul_le_mul_of_nonneg_right hA' (by positivity : 0 ≤ Q * ε ^ 2)
  linarith only [hmul, h6, h52, hA'_Q,
    show (1 + 6 * ε) * ((n : ℝ) * ε * M + A * Q * ε ^ 2) =
      (n : ℝ) * ε * M + 6 * (n : ℝ) * ε ^ 2 * M + (1 + 6 * ε) * (A * Q * ε ^ 2) from by ring,
    show (6 * (n : ℝ) * ε ^ 2) * (c * Q) + (5 / 2 : ℝ) * (A * Q * ε ^ 2) =
      ((6 * c) * (n : ℝ) + (5 / 2 : ℝ) * A) * (Q * ε ^ 2) from by ring,
    show A' * Q * ε ^ 2 = A' * (Q * ε ^ 2) from by ring]

private lemma abs_flNuPrimePrecond_sub_le
    (ν₀ σ₀ φ₀ γ₀ νPrev σPrev φPrev γPrev α δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ ε : ℝ)
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hδ : |δ₁| ≤ ε ∧ |δ₂| ≤ ε ∧ |δ₃| ≤ ε ∧ |δ₄| ≤ ε ∧ |δ₅| ≤ ε ∧ |δ₆| ≤ ε ∧ |δ₇| ≤ ε) :
    let E := (ν₀ - α * σ₀) - (α * φ₀ - α ^ 2 * γ₀)
    |flNuPrimePrecond νPrev α σPrev φPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ - E| ≤
      (1 + 6 * ε) * (|νPrev - ν₀| + |α| * |σPrev - σ₀| + |α| * |φPrev - φ₀| +
          α ^ 2 * |γPrev - γ₀|) +
        |ν₀| * (2 * ε + ε ^ 2) + |α * σ₀| * (3 * ε + (13 / 4 : ℝ) * ε ^ 2) +
        |α * φ₀| * (3 * ε + (13 / 4 : ℝ) * ε ^ 2) + |α ^ 2 * γ₀| * (4 * ε + 8 * ε ^ 2) := by
  intro E; rcases hδ with ⟨hδ₁, hδ₂, hδ₃, hδ₄, hδ₅, hδ₆, hδ₇⟩
  rcases eps_quarter_bounds hε0 hε4 with ⟨hp2, hp3, hp4, heps2, _, _, h2eps2⟩
  set δν := νPrev - ν₀; set δσ := σPrev - σ₀; set δφ := φPrev - φ₀; set δγ := γPrev - γ₀
  set t₁ := FloatingPoint.flMul α σPrev δ₁; set t₂ := FloatingPoint.flSub νPrev t₁ δ₂
  set t₃ := FloatingPoint.flMul α φPrev δ₃; set t₄ := FloatingPoint.flMul α α δ₄
  set t₅ := FloatingPoint.flMul t₄ γPrev δ₅; set t₆ := FloatingPoint.flSub t₃ t₅ δ₆
  set t₇ := FloatingPoint.flSub t₂ t₆ δ₇; set E₂ := ν₀ - α * σ₀; set E₆ := α * φ₀ - α ^ 2 * γ₀
  have h14 := abs_one_add_le hδ₄; have h15 := abs_one_add_le hδ₅
  have hΔ₂_eq : t₂ - E₂ = (δν - (α * δσ * (1 + δ₁) + α * σ₀ * δ₁)) * (1 + δ₂) + E₂ * δ₂ := by
    simp only [t₂, t₁, E₂, δν, δσ, FloatingPoint.flSub_def, FloatingPoint.flMul_def]; ring
  have hΔ₆_eq : t₆ - E₆ = ((α * δφ * (1 + δ₃) + α * φ₀ * δ₃) -
      (α ^ 2 * δγ * (1 + δ₄) * (1 + δ₅) + α ^ 2 * γ₀ * (δ₄ + δ₅ + δ₄ * δ₅))) * (1 + δ₆) +
      E₆ * δ₆ := by
    simp only [t₆, t₅, t₄, t₃, E₆, δφ, δγ, FloatingPoint.flSub_def, FloatingPoint.flMul_def]; ring
  have hΔ₂_le : |t₂ - E₂| ≤
      (|δν| + |α| * |δσ| * (1 + ε) + |α * σ₀| * ε) * (1 + ε) + (|ν₀| + |α * σ₀|) * ε := by
    have h1 : |δν - (α * δσ * (1 + δ₁) + α * σ₀ * δ₁)| ≤
        |δν| + |α| * |δσ| * (1 + ε) + |α * σ₀| * ε := by
      linarith only [abs_sub δν (α * δσ * (1 + δ₁) + α * σ₀ * δ₁),
        abs_flMul_pert_sub_le α δσ σ₀ δ₁ hδ₁]
    exact (by rw [hΔ₂_eq]; exact abs_pert_add_mul_le hδ₂ h1 (abs_sub ν₀ (α * σ₀)))
  have hΔ₆_le : |t₆ - E₆| ≤
      (|α| * |δφ| * (1 + ε) + |α * φ₀| * ε + α ^ 2 * |δγ| * (1 + ε) ^ 2 +
        |α ^ 2 * γ₀| * (2 * ε + ε ^ 2)) * (1 + ε) + (|α * φ₀| + |α ^ 2 * γ₀|) * ε := by
    have h45 := abs_prod_err_le hδ₄ hδ₅
    have h145 : |1 + δ₄| * |1 + δ₅| ≤ (1 + ε) ^ 2 := by
      have := mul_le_mul h14 h15 (abs_nonneg _) (by positivity); linarith only [this]
    have h2 : |α ^ 2 * δγ * (1 + δ₄) * (1 + δ₅) + α ^ 2 * γ₀ * (δ₄ + δ₅ + δ₄ * δ₅)| ≤
        α ^ 2 * |δγ| * (1 + ε) ^ 2 + |α ^ 2 * γ₀| * (2 * ε + ε ^ 2) := by
      calc |α ^ 2 * δγ * (1 + δ₄) * (1 + δ₅) + α ^ 2 * γ₀ * (δ₄ + δ₅ + δ₄ * δ₅)|
          ≤ |α ^ 2 * δγ * (1 + δ₄) * (1 + δ₅)| + |α ^ 2 * γ₀ * (δ₄ + δ₅ + δ₄ * δ₅)| :=
            abs_add_le _ _
        _ = α ^ 2 * |δγ| * (|1 + δ₄| * |1 + δ₅|) + |α ^ 2 * γ₀| * |δ₄ + δ₅ + δ₄ * δ₅| := by
            rw [abs_mul (α ^ 2 * γ₀), abs_mul (α ^ 2 * δγ * (1 + δ₄)), abs_mul (α ^ 2 * δγ),
              abs_mul (α ^ 2), abs_of_nonneg (sq_nonneg α)]; ring
        _ ≤ _ := by gcongr
    have h1 : |(α * δφ * (1 + δ₃) + α * φ₀ * δ₃) -
        (α ^ 2 * δγ * (1 + δ₄) * (1 + δ₅) + α ^ 2 * γ₀ * (δ₄ + δ₅ + δ₄ * δ₅))| ≤
        |α| * |δφ| * (1 + ε) + |α * φ₀| * ε + α ^ 2 * |δγ| * (1 + ε) ^ 2 +
          |α ^ 2 * γ₀| * (2 * ε + ε ^ 2) := by
      linarith only [abs_sub (α * δφ * (1 + δ₃) + α * φ₀ * δ₃)
        (α ^ 2 * δγ * (1 + δ₄) * (1 + δ₅) + α ^ 2 * γ₀ * (δ₄ + δ₅ + δ₄ * δ₅)),
        abs_flMul_pert_sub_le α δφ φ₀ δ₃ hδ₃, h2]
    exact (by rw [hΔ₆_eq]; exact abs_pert_add_mul_le hδ₆ h1 (abs_sub (α * φ₀) (α ^ 2 * γ₀)))
  have hE : |E| ≤ |ν₀| + |α * σ₀| + |α * φ₀| + |α ^ 2 * γ₀| := by
    linarith only [abs_sub (ν₀ - α * σ₀) (α * φ₀ - α ^ 2 * γ₀),
      abs_sub ν₀ (α * σ₀), abs_sub (α * φ₀) (α ^ 2 * γ₀)]
  have hΔ₇ : |t₇ - E| ≤
      (((|δν| + |α| * |δσ| * (1 + ε) + |α * σ₀| * ε) * (1 + ε) + (|ν₀| + |α * σ₀|) * ε) +
        ((|α| * |δφ| * (1 + ε) + |α * φ₀| * ε + α ^ 2 * |δγ| * (1 + ε) ^ 2 +
          |α ^ 2 * γ₀| * (2 * ε + ε ^ 2)) * (1 + ε) + (|α * φ₀| + |α ^ 2 * γ₀|) * ε)) *
        (1 + ε) + (|ν₀| + |α * σ₀| + |α * φ₀| + |α ^ 2 * γ₀|) * ε := by
    have hΔ₇_eq : t₇ - E = ((t₂ - E₂) - (t₆ - E₆)) * (1 + δ₇) + E * δ₇ := by
      simp only [t₇, E, E₂, E₆, FloatingPoint.flSub_def]; ring
    rw [hΔ₇_eq]
    exact abs_pert_add_mul_le hδ₇ (le_trans (abs_sub (t₂ - E₂) (t₆ - E₆))
      (add_le_add hΔ₂_le hΔ₆_le)) hE
  calc |t₇ - E|
      ≤ (((|δν| + |α| * |δσ| * (1 + ε) + |α * σ₀| * ε) * (1 + ε) + (|ν₀| + |α * σ₀|) * ε) +
          ((|α| * |δφ| * (1 + ε) + |α * φ₀| * ε + α ^ 2 * |δγ| * (1 + ε) ^ 2 +
            |α ^ 2 * γ₀| * (2 * ε + ε ^ 2)) * (1 + ε) + (|α * φ₀| + |α ^ 2 * γ₀|) * ε)) *
          (1 + ε) + (|ν₀| + |α * σ₀| + |α * φ₀| + |α ^ 2 * γ₀|) * ε := hΔ₇
    _ = (1 + ε) ^ 2 * |δν| + (1 + ε) ^ 3 * (|α| * |δσ|) + (1 + ε) ^ 3 * (|α| * |δφ|) +
          (1 + ε) ^ 4 * (α ^ 2 * |δγ|) + |ν₀| * (2 * ε + ε ^ 2) +
          |α * σ₀| * (ε * (1 + ε) ^ 2 + 2 * ε + ε ^ 2) +
          |α * φ₀| * (ε * (1 + ε) ^ 2 + 2 * ε + ε ^ 2) +
          |α ^ 2 * γ₀| * ((2 * ε + ε ^ 2) * (1 + ε) ^ 2 + 2 * ε + ε ^ 2) := by ring
    _ ≤ (1 + 6 * ε) * |δν| + (1 + 6 * ε) * (|α| * |δσ|) + (1 + 6 * ε) * (|α| * |δφ|) +
          (1 + 6 * ε) * (α ^ 2 * |δγ|) + |ν₀| * (2 * ε + ε ^ 2) +
          |α * σ₀| * ((ε + (9 / 4 : ℝ) * ε ^ 2) + 2 * ε + ε ^ 2) +
          |α * φ₀| * ((ε + (9 / 4 : ℝ) * ε ^ 2) + 2 * ε + ε ^ 2) +
          |α ^ 2 * γ₀| * ((2 * ε + 7 * ε ^ 2) + 2 * ε + ε ^ 2) := by gcongr
    _ = _ := by ring

private lemma abs_flNuPrimeUnprecond_sub_le
    (ν₀ σ₀ γ₀ νPrev σPrev γPrev α δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ ε : ℝ)
    (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hδ : |δ₁| ≤ ε ∧ |δ₂| ≤ ε ∧ |δ₃| ≤ ε ∧ |δ₄| ≤ ε ∧ |δ₅| ≤ ε ∧ |δ₆| ≤ ε) :
    let E := ν₀ - 2 * α * σ₀ + α ^ 2 * γ₀
    |flNuPrimeUnprecond νPrev α σPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ - E| ≤
      (1 + 6 * ε) * (|νPrev - ν₀| + 2 * |α| * |σPrev - σ₀| + α ^ 2 * |γPrev - γ₀|) +
        |ν₀| * (2 * ε + ε ^ 2) + |α * σ₀| * (8 * ε + (29 / 2 : ℝ) * ε ^ 2) +
        |α ^ 2 * γ₀| * (3 * ε + 4 * ε ^ 2) := by
  intro E; rcases hδ with ⟨hδ₁, hδ₂, hδ₃, hδ₄, hδ₅, hδ₆⟩
  rcases eps_quarter_bounds hε0 hε4 with ⟨hp2, hp3, hp4, heps2, heps3, h2eps1, _⟩
  set δν := νPrev - ν₀; set δσ := σPrev - σ₀; set δγ := γPrev - γ₀
  set s₁ := FloatingPoint.flMul α σPrev δ₁; set s₂ := FloatingPoint.flMul 2 s₁ δ₂
  set s₃ := FloatingPoint.flSub νPrev s₂ δ₃; set s₄ := FloatingPoint.flMul α α δ₄
  set s₅ := FloatingPoint.flMul s₄ γPrev δ₅; set s₆ := FloatingPoint.flAdd s₃ s₅ δ₆
  set E₃ := ν₀ - 2 * α * σ₀; set E₅ := α ^ 2 * γ₀
  have h12 := abs_one_add_le hδ₂; have h14 := abs_one_add_le hδ₄; have h15 := abs_one_add_le hδ₅
  have hΔ₃_eq : s₃ - E₃ =
      (δν - (2 * (α * δσ * (1 + δ₁) + α * σ₀ * δ₁) * (1 + δ₂) + 2 * α * σ₀ * δ₂)) * (1 + δ₃) +
        E₃ * δ₃ := by
    simp only [s₃, s₂, s₁, E₃, δν, δσ, FloatingPoint.flSub_def, FloatingPoint.flMul_def]; ring
  have hΔ₅_eq : s₅ - E₅ =
      α ^ 2 * δγ * (1 + δ₄) * (1 + δ₅) + α ^ 2 * γ₀ * (δ₄ + δ₅ + δ₄ * δ₅) := by
    simp only [s₅, s₄, E₅, δγ, FloatingPoint.flMul_def]; ring
  have hE₃ : |E₃| ≤ |ν₀| + 2 * |α * σ₀| := by
    have h1 : |ν₀ - 2 * (α * σ₀)| ≤ |ν₀| + 2 * |α * σ₀| := by
      calc |ν₀ - 2 * (α * σ₀)| ≤ |ν₀| + |2 * (α * σ₀)| := abs_sub _ _
        _ = |ν₀| + 2 * |α * σ₀| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [E₃, ← mul_assoc] using h1
  have hΔ₃_le : |s₃ - E₃| ≤
      (|δν| + 2 * |α| * |δσ| * (1 + ε) ^ 2 + 2 * |α * σ₀| * ε * (1 + ε) +
        2 * |α * σ₀| * ε) * (1 + ε) + (|ν₀| + 2 * |α * σ₀|) * ε := by
    have hinner : |δν - (2 * (α * δσ * (1 + δ₁) + α * σ₀ * δ₁) * (1 + δ₂) + 2 * α * σ₀ * δ₂)| ≤
        |δν| + 2 * |α| * |δσ| * (1 + ε) ^ 2 + 2 * |α * σ₀| * ε * (1 + ε) + 2 * |α * σ₀| * ε := by
      have hA : |2 * (α * δσ * (1 + δ₁) + α * σ₀ * δ₁) * (1 + δ₂)| ≤
          2 * (|α| * |δσ| * (1 + ε) + |α * σ₀| * ε) * (1 + ε) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have h1 := mul_le_mul (mul_le_mul_of_nonneg_left (abs_flMul_pert_sub_le α δσ σ₀ δ₁ hδ₁)
          (by norm_num : (0 : ℝ) ≤ 2)) h12 (abs_nonneg _) (by positivity)
        linarith only [h1]
      have hB : |2 * (α * σ₀) * δ₂| ≤ 2 * |α * σ₀| * ε := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; gcongr
      have hsub := abs_sub δν (2 * (α * δσ * (1 + δ₁) + α * σ₀ * δ₁) * (1 + δ₂) +
        2 * (α * σ₀) * δ₂)
      have hadd := abs_add_le (2 * (α * δσ * (1 + δ₁) + α * σ₀ * δ₁) * (1 + δ₂))
        (2 * (α * σ₀) * δ₂)
      rw [mul_assoc 2 α σ₀]
      linarith only [hsub, hadd, hA, hB,
        show 2 * (|α| * |δσ| * (1 + ε) + |α * σ₀| * ε) * (1 + ε) =
          2 * |α| * |δσ| * (1 + ε) ^ 2 + 2 * |α * σ₀| * ε * (1 + ε) from by ring]
    rw [hΔ₃_eq]; exact abs_pert_add_mul_le hδ₃ hinner hE₃
  have hΔ₅_le : |s₅ - E₅| ≤ α ^ 2 * |δγ| * (1 + ε) ^ 2 + |α ^ 2 * γ₀| * (2 * ε + ε ^ 2) := by
    have h45 := abs_prod_err_le hδ₄ hδ₅
    have h145 : |1 + δ₄| * |1 + δ₅| ≤ (1 + ε) ^ 2 := by
      have := mul_le_mul h14 h15 (abs_nonneg _) (by positivity); linarith only [this]
    calc |s₅ - E₅| ≤ |α ^ 2 * δγ * (1 + δ₄) * (1 + δ₅)| + |α ^ 2 * γ₀ * (δ₄ + δ₅ + δ₄ * δ₅)| := by
            rw [hΔ₅_eq]; exact abs_add_le _ _
      _ = α ^ 2 * |δγ| * (|1 + δ₄| * |1 + δ₅|) + |α ^ 2 * γ₀| * |δ₄ + δ₅ + δ₄ * δ₅| := by
            simp only [abs_mul, abs_of_nonneg (sq_nonneg α)]; ring
      _ ≤ _ := by gcongr
  have hE : |E| ≤ |ν₀| + 2 * |α * σ₀| + |α ^ 2 * γ₀| := by
    linarith only [abs_add_le (ν₀ - 2 * α * σ₀) (α ^ 2 * γ₀), hE₃]
  have hΔ₆ : |s₆ - E| ≤
      (|s₃ - E₃| + |s₅ - E₅|) * (1 + ε) + (|ν₀| + 2 * |α * σ₀| + |α ^ 2 * γ₀|) * ε := by
    have hΔ₆_eq : s₆ - E = ((s₃ - E₃) + (s₅ - E₅)) * (1 + δ₆) + E * δ₆ := by
      simp only [s₆, E, E₃, E₅, FloatingPoint.flAdd_def]; ring
    rw [hΔ₆_eq]; exact abs_pert_add_mul_le hδ₆ (abs_add_le _ _) hE
  calc |s₆ - E|
      ≤ (((|δν| + 2 * |α| * |δσ| * (1 + ε) ^ 2 + 2 * |α * σ₀| * ε * (1 + ε) +
            2 * |α * σ₀| * ε) * (1 + ε) + (|ν₀| + 2 * |α * σ₀|) * ε) +
          (α ^ 2 * |δγ| * (1 + ε) ^ 2 + |α ^ 2 * γ₀| * (2 * ε + ε ^ 2))) * (1 + ε) +
          (|ν₀| + 2 * |α * σ₀| + |α ^ 2 * γ₀|) * ε := by
          have := add_le_add hΔ₃_le hΔ₅_le; linarith only [hΔ₆,
            mul_le_mul_of_nonneg_right this (by linarith only [hε0] : 0 ≤ 1 + ε)]
    _ = (1 + ε) ^ 2 * |δν| + (1 + ε) ^ 4 * (2 * |α| * |δσ|) + (1 + ε) ^ 3 * (α ^ 2 * |δγ|) +
          |ν₀| * (2 * ε + ε ^ 2) +
          |α * σ₀| * (2 * (ε * (1 + ε) ^ 3) + 2 * (ε * (1 + ε) ^ 2) + 4 * ε + 2 * ε ^ 2) +
          |α ^ 2 * γ₀| * ((2 * ε + ε ^ 2) * (1 + ε) + ε) := by ring
    _ ≤ (1 + 6 * ε) * |δν| + (1 + 6 * ε) * (2 * |α| * |δσ|) + (1 + 6 * ε) * (α ^ 2 * |δγ|) +
          |ν₀| * (2 * ε + ε ^ 2) +
          |α * σ₀| * (2 * (ε + 4 * ε ^ 2) + 2 * (ε + (9 / 4 : ℝ) * ε ^ 2) + 4 * ε + 2 * ε ^ 2) +
          |α ^ 2 * γ₀| * ((2 * ε + 4 * ε ^ 2) + ε) := by gcongr
    _ = _ := by ring

private lemma quad_prod_le_sum_sq (a₁ a₂ b₁ b₂ : ℝ) :
    (a₁ + b₁) * (a₂ + b₂) ≤ a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2 := by
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - b₂), sq_nonneg (b₁ - a₂), sq_nonneg (b₁ - b₂)]

/-- Explicit `O(ε^2)` remainder coefficient polynomial for the preconditioned `ν`-gap bound. -/
def nuGapPrecondRemCoeff (n : ℕ) : ℝ :=
  344 + 131 * n + 41 * FloatingPoint.binomQuadCoeff n 1

/-- Definitional expansion of `nuGapPrecondRemCoeff`. -/
theorem nuGapPrecondRemCoeff_def (n : ℕ) :
    nuGapPrecondRemCoeff n =
      344 + 131 * (n : ℝ) + 41 * FloatingPoint.binomQuadCoeff n 1 := by rfl

/-- Nonnegativity of `nuGapPrecondRemCoeff`. -/
theorem nuGapPrecondRemCoeff_nonneg (n : ℕ) : 0 ≤ nuGapPrecondRemCoeff n := by
  rw [nuGapPrecondRemCoeff_def]
  have := FloatingPoint.binomQuadCoeff_nonneg n zero_le_one; positivity

/-- Exact non-asymptotic finite-precision bound for the preconditioned `ν`-gap:
for `0 ≤ ε ≤ 1 / 4` and all rounding errors bounded by `ε`, `nuGap νCurr νCurrPrime` is bounded by
`nuGapBoundPrecond n ε ‖rPrev‖ ‖rTildePrev‖ ‖rCurr‖ ‖rTildeCurr‖` plus an explicit `O(ε^2)`
remainder proportional to `(‖rPrev‖^2 + ‖rTildePrev‖^2 + ‖rCurr‖^2 + ‖rTildeCurr‖^2) * ε^2`. -/
theorem nuGap_flPrecond_le {n : ℕ}
    (rPrev rTildePrev sPrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δrMul δrAdd δrtMul δrtAdd : Fin n → ℝ)
    (δνP ηνP δσ ησ δφ ηφ δγ ηγ δνC ηνC : Fin n → ℝ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hδr : ∀ i, |δrMul i| ≤ ε ∧ |δrAdd i| ≤ ε)
    (hδrt : ∀ i, |δrtMul i| ≤ ε ∧ |δrtAdd i| ≤ ε)
    (hδνP : ∀ i, |δνP i| ≤ ε ∧ |ηνP i| ≤ ε)
    (hδσ : ∀ i, |δσ i| ≤ ε ∧ |ησ i| ≤ ε)
    (hδφ : ∀ i, |δφ i| ≤ ε ∧ |ηφ i| ≤ ε)
    (hδγ : ∀ i, |δγ i| ≤ ε ∧ |ηγ i| ≤ ε)
    (hδνC : ∀ i, |δνC i| ≤ ε ∧ |ηνC i| ≤ ε)
    (hδs : |δ₁| ≤ ε ∧ |δ₂| ≤ ε ∧ |δ₃| ≤ ε ∧ |δ₄| ≤ ε ∧ |δ₅| ≤ ε ∧ |δ₆| ≤ ε ∧ |δ₇| ≤ ε) :
    let rCurr := flAxpySub rPrev αPrev sPrev δrMul δrAdd
    let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev δrtMul δrtAdd
    let νPrev := flInner rTildePrev rPrev δνP ηνP
    let σPrev := flInner rTildePrev sPrev δσ ησ
    let φPrev := flInner sTildePrev rPrev δφ ηφ
    let γPrev := flInner sTildePrev sPrev δγ ηγ
    let νCurr := flInner rTildeCurr rCurr δνC ηνC
    let νCurrPrime := flNuPrimePrecond νPrev αPrev σPrev φPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇
    nuGap νCurr νCurrPrime ≤
      nuGapBoundPrecond n ε ‖rPrev‖ ‖rTildePrev‖ ‖rCurr‖ ‖rTildeCurr‖ +
        nuGapPrecondRemCoeff n *
          (‖rPrev‖ ^ 2 + ‖rTildePrev‖ ^ 2 + ‖rCurr‖ ^ 2 + ‖rTildeCurr‖ ^ 2) * ε ^ 2 := by
  intro rCurr rTildeCurr νPrev σPrev φPrev γPrev νCurr νCurrPrime
  set δr := rCurr - (rPrev - αPrev • sPrev)
  set δrt := rTildeCurr - (rTildePrev - αPrev • sTildePrev)
  set a₁ := ‖rPrev‖; set a₂ := ‖rTildePrev‖; set b₁ := ‖rCurr‖; set b₂ := ‖rTildeCurr‖
  set A₁ := a₁ + b₁; set A₂ := a₂ + b₂
  set Q := a₁ ^ 2 + a₂ ^ 2 + b₁ ^ 2 + b₂ ^ 2; set q := FloatingPoint.binomQuadCoeff n 1
  rcases flAxpySub_step_bounds rPrev αPrev sPrev δrMul δrAdd hε0 hε4 hδr with
    ⟨hS1_20, hS1_52, hδr_le, hδr_lin⟩
  rcases flAxpySub_step_bounds rTildePrev αPrev sTildePrev δrtMul δrtAdd hε0 hε4 hδrt with
    ⟨hS2_20, hS2_52, hδrt_le, hδrt_lin⟩
  have hQ_nn : 0 ≤ Q := by positivity
  have hA1_nn : 0 ≤ A₁ := by positivity
  have hA2_nn : 0 ≤ A₂ := by positivity
  have hA12_le_Q : A₁ * A₂ ≤ Q := quad_prod_le_sum_sq a₁ a₂ b₁ b₂
  have ha12_le_Q : a₁ * a₂ ≤ Q := by
    dsimp only [Q]; nlinarith only [sq_nonneg (a₁ - a₂), sq_nonneg b₁, sq_nonneg b₂]
  have hb12_le_Q : b₁ * b₂ ≤ Q := by
    dsimp only [Q]; nlinarith only [sq_nonneg (b₁ - b₂), sq_nonneg a₁, sq_nonneg a₂]
  have ha2A1_le_Q : a₂ * A₁ ≤ Q :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hA1_nn).trans
      (by rw [mul_comm]; exact hA12_le_Q)
  have hA2a1_le_Q : A₂ * a₁ ≤ Q :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hA2_nn).trans
      (by rw [mul_comm]; exact hA12_le_Q)
  have hb2A1_le_Q : b₂ * A₁ ≤ Q :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hA1_nn).trans
      (by rw [mul_comm]; exact hA12_le_Q)
  have hA2b1_le_Q : A₂ * b₁ ≤ Q :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) hA2_nn).trans
      (by rw [mul_comm]; exact hA12_le_Q)
  set ν₀ := ⟪rTildePrev, rPrev⟫_ℝ; set σ₀ := ⟪rTildePrev, sPrev⟫_ℝ
  set φ₀ := ⟪sTildePrev, rPrev⟫_ℝ; set γ₀ := ⟪sTildePrev, sPrev⟫_ℝ
  set E := (ν₀ - αPrev * σ₀) - (αPrev * φ₀ - αPrev ^ 2 * γ₀)
  have hE_diff_abs : |⟪rTildeCurr, rCurr⟫_ℝ - E| ≤
      ε * (3 * a₁ * b₂ + 3 * a₂ * b₁ + 4 * b₁ * b₂) + 93 * Q * ε ^ 2 := by
    have hr : rCurr - δr = rPrev - αPrev • sPrev := by simp only [δr]; abel
    have hrt : rTildeCurr - δrt = rTildePrev - αPrev • sTildePrev := by simp only [δrt]; abel
    have hE_diff : ⟪rTildeCurr, rCurr⟫_ℝ - E =
        ⟪rTildeCurr, δr⟫_ℝ + ⟪δrt, rCurr⟫_ℝ - ⟪δrt, δr⟫_ℝ := by
      have hE_eq : E = ⟪rTildeCurr - δrt, rCurr - δr⟫_ℝ := by
        rw [hr, hrt]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, E, ν₀, σ₀, φ₀, γ₀]; ring
      rw [hE_eq]; simp only [inner_sub_left, inner_sub_right]; ring
    have ht1 : b₂ * ‖δr‖ ≤ ε * (3 * a₁ * b₂ + 2 * b₁ * b₂) + 18 * Q * ε ^ 2 :=
      by linarith only [mul_le_mul_of_nonneg_left hδr_le (norm_nonneg rTildeCurr),
        mul_le_mul_of_nonneg_right hb2A1_le_Q (by positivity : 0 ≤ 18 * ε ^ 2)]
    have ht2 : ‖δrt‖ * b₁ ≤ ε * (3 * a₂ * b₁ + 2 * b₁ * b₂) + 18 * Q * ε ^ 2 :=
      by linarith only [mul_le_mul_of_nonneg_right hδrt_le (norm_nonneg rCurr),
        mul_le_mul_of_nonneg_right hA2b1_le_Q (by positivity : 0 ≤ 18 * ε ^ 2)]
    have ht3 : ‖δrt‖ * ‖δr‖ ≤ 57 * Q * ε ^ 2 := by
      have hm := mul_le_mul hδrt_lin hδr_lin (norm_nonneg δr) (by positivity)
      have h57 : (225 / 4 : ℝ) * (A₁ * A₂) * ε ^ 2 ≤ 57 * Q * ε ^ 2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hA12_le_Q (sq_nonneg ε), hQ_nn, sq_nonneg ε]
      linarith only [hm, h57, show (15 / 2 : ℝ) * ε * A₂ * ((15 / 2 : ℝ) * ε * A₁) =
        (225 / 4 : ℝ) * (A₁ * A₂) * ε ^ 2 from by ring]
    rw [hE_diff]
    linarith only [le_trans (abs_sub (⟪rTildeCurr, δr⟫_ℝ + ⟪δrt, rCurr⟫_ℝ) ⟪δrt, δr⟫_ℝ)
      (add_le_add (abs_add_le ⟪rTildeCurr, δr⟫_ℝ ⟪δrt, rCurr⟫_ℝ) le_rfl),
      abs_real_inner_le_norm rTildeCurr δr, abs_real_inner_le_norm δrt rCurr,
      abs_real_inner_le_norm δrt δr, ht1, ht2, ht3]
  have hδνC : |νCurr - ⟪rTildeCurr, rCurr⟫_ℝ| ≤ (n : ℝ) * ε * (b₁ * b₂) + q * Q * ε ^ 2 := by
    have hraw := flInner_quad_bound (Q := Q) rTildeCurr rCurr δνC ηνC hε0 hε4 hδνC
      (by rw [mul_comm]; exact hb12_le_Q)
    change |νCurr - ⟪rTildeCurr, rCurr⟫_ℝ| ≤ (n : ℝ) * ε * (b₂ * b₁) + q * Q * ε ^ 2 at hraw
    rwa [mul_comm b₂ b₁] at hraw
  have hδνP : |νPrev - ν₀| ≤ (n : ℝ) * ε * (a₁ * a₂) + q * Q * ε ^ 2 := by
    have hraw := flInner_quad_bound (Q := Q) rTildePrev rPrev δνP ηνP hε0 hε4 hδνP
      (by rw [mul_comm]; exact ha12_le_Q)
    change |νPrev - ν₀| ≤ (n : ℝ) * ε * (a₂ * a₁) + q * Q * ε ^ 2 at hraw
    rwa [mul_comm a₂ a₁] at hraw
  rcases flInner_scaled_axpy_le (Q := Q) rTildePrev sPrev δσ ησ (abs_nonneg αPrev) hA1_nn hε0 hε4
    hδσ hS1_20 hS1_52 ha2A1_le_Q with ⟨has0_0, hδσ⟩
  rcases flInner_scaled_axpy_le (Q := Q) rPrev sTildePrev δφ ηφ (abs_nonneg αPrev) hA2_nn hε0 hε4
    hδφ hS2_20 hS2_52 (by rw [mul_comm]; exact hA2a1_le_Q) with ⟨haf0_0, hδφ'⟩
  rcases flInner_sq_axpy_le (Q := Q) sTildePrev sPrev δγ ηγ (abs_nonneg αPrev) (abs_nonneg αPrev)
    hA2_nn hA1_nn hε0 hε4 hδγ hS2_20 hS2_52 hS1_20 hS1_52
    (by rw [mul_comm]; exact hA12_le_Q) with ⟨ha2g0_0, hδγ'⟩
  have hδφ : |αPrev| * |φPrev - φ₀| ≤
      (n : ℝ) * ε * (A₂ * a₁) + (8 * (n : ℝ) + 3 * q) * Q * ε ^ 2 := by
    have hswap : flInner rPrev sTildePrev δφ ηφ = flInner sTildePrev rPrev δφ ηφ := by
      simp only [flInner_def, FloatingPoint.flDot_def]; congr 1; funext i; ring
    rw [hswap, real_inner_comm sTildePrev rPrev] at hδφ'; rwa [mul_comm a₁ A₂] at hδφ'
  have hδγ : αPrev ^ 2 * |γPrev - γ₀| ≤
      (n : ℝ) * ε * (A₂ * A₁) + (29 * (n : ℝ) + 9 * q) * Q * ε ^ 2 := by
    simpa only [← sq, sq_abs] using hδγ'
  have hnu0_le : |ν₀| ≤ a₁ * a₂ := by
    simpa [ν₀, a₁, a₂, mul_comm] using abs_real_inner_le_norm rTildePrev rPrev
  have has0_le : |αPrev * σ₀| ≤ a₂ * A₁ + 8 * ε * Q := by rw [abs_mul]; exact has0_0
  have haf0_le : |αPrev * φ₀| ≤ A₂ * a₁ + 8 * ε * Q := by
    rw [abs_mul]; rw [real_inner_comm sTildePrev rPrev, mul_comm a₁ A₂] at haf0_0; exact haf0_0
  have ha2g0_le : |αPrev ^ 2 * γ₀| ≤ A₂ * A₁ + 29 * ε * Q := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg αPrev)]; simpa only [← sq, sq_abs] using ha2g0_0
  have hnuP_prime := abs_flNuPrimePrecond_sub_le ν₀ σ₀ φ₀ γ₀ νPrev σPrev φPrev γPrev
    αPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ ε hε0 hε4 hδs
  dsimp only at hnuP_prime
  have h_n3Q : a₁ * a₂ + a₂ * A₁ + A₂ * a₁ + A₂ * A₁ ≤ 3 * Q := by
    dsimp only [A₁, A₂, Q]
    nlinarith only [sq_nonneg (a₁ - a₂), sq_nonneg (a₁ - b₂), sq_nonneg (a₂ - b₁),
      sq_nonneg (b₁ - b₂), sq_nonneg b₁, sq_nonneg b₂]
  have h_1_6 := one_add_six_eps_n_le hε0 hε4 hQ_nn
    (by linarith only [hδνP, hδσ, hδφ, hδγ] :
      |νPrev - ν₀| + |αPrev| * |σPrev - σ₀| + |αPrev| * |φPrev - φ₀| + αPrev ^ 2 * |γPrev - γ₀| ≤
        (n : ℝ) * ε * (a₁ * a₂ + a₂ * A₁ + A₂ * a₁ + A₂ * A₁) +
          (45 * (n : ℝ) + 16 * q) * Q * ε ^ 2)
    h_n3Q (by have := FloatingPoint.binomQuadCoeff_nonneg n zero_le_one; positivity)
    (A' := 131 * (n : ℝ) + 40 * q)
    (by have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith only [this])
  have h_s0 := mul_linear_quad_le (x := |ν₀|) (M := a₁ * a₂) (K := 0) (mBound := 1) hε0 hε4
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hQ_nn
    (by rw [zero_mul, zero_mul, add_zero]; exact hnu0_le) (by rw [one_mul]; exact ha12_le_Q)
  have h_s1 := mul_linear_quad_le (x := |αPrev * σ₀|) (M := a₂ * A₁) (K := 8) (mBound := 1)
    hε0 hε4 (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 13 / 4) (by norm_num) hQ_nn
    has0_le (by rw [one_mul]; exact ha2A1_le_Q)
  have h_s2 := mul_linear_quad_le (x := |αPrev * φ₀|) (M := A₂ * a₁) (K := 8) (mBound := 1)
    hε0 hε4 (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 13 / 4) (by norm_num) hQ_nn
    haf0_le (by rw [one_mul]; exact hA2a1_le_Q)
  have h_s3 := mul_linear_quad_le (x := |αPrev ^ 2 * γ₀|) (M := A₂ * A₁) (K := 29) (mBound := 1)
    hε0 hε4 (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 8) (by norm_num) hQ_nn
    ha2g0_le (by rw [one_mul, mul_comm]; exact hA12_le_Q)
  have hsplit : |νCurr - νCurrPrime| ≤
      |νCurr - ⟪rTildeCurr, rCurr⟫_ℝ| + |⟪rTildeCurr, rCurr⟫_ℝ - E| + |νCurrPrime - E| := by
    rw [show νCurr - νCurrPrime =
      (νCurr - ⟪rTildeCurr, rCurr⟫_ℝ) + (⟪rTildeCurr, rCurr⟫_ℝ - E) - (νCurrPrime - E) from by ring]
    exact le_trans (abs_sub _ _)
      (add_le_add (abs_add_le (νCurr - ⟪rTildeCurr, rCurr⟫_ℝ) (⟪rTildeCurr, rCurr⟫_ℝ - E)) le_rfl)
  rw [nuGap_def, nuGapBoundPrecond_def, nuGapPrecondRemCoeff_def]
  change |νCurr - νCurrPrime| ≤
    ε * ((21 + 6 * (n : ℝ)) / 2) * Q + (344 + 131 * (n : ℝ) + 41 * q) * Q * ε ^ 2
  linarith only [hsplit, hδνC, hE_diff_abs, hnuP_prime, h_1_6, h_s0, h_s1, h_s2, h_s3,
    mul_le_mul_of_nonneg_left (quadForm_nuGap_precond_le a₁ a₂ b₁ b₂) hε0,
    mul_le_mul_of_nonneg_left (quadForm_nuGap_n_precond_le a₁ a₂ b₁ b₂)
      (by positivity : 0 ≤ ε * (n : ℝ)),
    show ε * (3 * a₁ * b₂ + 3 * a₂ * b₁ + 4 * b₁ * b₂) + 2 * (a₁ * a₂) * ε +
      3 * (a₂ * A₁) * ε + 3 * (A₂ * a₁) * ε + 4 * (A₂ * A₁) * ε =
      ε * (12 * a₁ * a₂ + 10 * a₂ * b₁ + 10 * a₁ * b₂ + 8 * b₁ * b₂) from by
        simp only [A₁, A₂]; ring,
    show (n : ℝ) * ε * (b₁ * b₂) + (n : ℝ) * ε * (a₁ * a₂ + a₂ * A₁ + A₂ * a₁ + A₂ * A₁) =
      ε * (n : ℝ) * (4 * a₁ * a₂ + 2 * a₂ * b₁ + 2 * a₁ * b₂ + 2 * b₁ * b₂) from by
        simp only [A₁, A₂]; ring,
    (by linarith only [(by positivity : 0 ≤ Q * ε ^ 2)] :
      q * Q * ε ^ 2 + 93 * Q * ε ^ 2 + (131 * (n : ℝ) + 40 * q) * Q * ε ^ 2 +
        (2 * 0 + 1 * (1 + 0 / 4)) * Q * ε ^ 2 + (3 * 8 + (13 / 4 : ℝ) * (1 + 8 / 4)) * Q * ε ^ 2 +
        (3 * 8 + (13 / 4 : ℝ) * (1 + 8 / 4)) * Q * ε ^ 2 + (4 * 29 + 8 * (1 + 29 / 4)) * Q * ε ^ 2 +
        (ε * ((21 / 2 : ℝ) * Q) + ε * (n : ℝ) * (3 * Q)) ≤
      ε * ((21 + 6 * (n : ℝ)) / 2) * Q + (344 + 131 * (n : ℝ) + 41 * q) * Q * ε ^ 2)]

/-- Asymptotic $O(\epsilon^2)$ excess bound for the preconditioned `ν`-gap:
for any rounding schedules bounded by `ε`, the excess of `nuGap νCurr νCurrPrime` above
`nuGapBoundPrecond n ε ‖rPrev‖ ‖rTildePrev‖ ‖rCurr‖ ‖rTildeCurr‖` is `O(ε^2)` as `ε → 0⁺`. -/
theorem isBigO_nuGap_flPrecond {n : ℕ}
    (rPrev rTildePrev sPrev sTildePrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δrMul δrAdd δrtMul δrtAdd : ℝ → Fin n → ℝ)
    (δνP ηνP δσ ησ δφ ηφ δγ ηγ δνC ηνC : ℝ → Fin n → ℝ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ → ℝ)
    (hδr : ∀ ε, 0 ≤ ε → ∀ i, |δrMul ε i| ≤ ε ∧ |δrAdd ε i| ≤ ε)
    (hδrt : ∀ ε, 0 ≤ ε → ∀ i, |δrtMul ε i| ≤ ε ∧ |δrtAdd ε i| ≤ ε)
    (hδνP : ∀ ε, 0 ≤ ε → ∀ i, |δνP ε i| ≤ ε ∧ |ηνP ε i| ≤ ε)
    (hδσ : ∀ ε, 0 ≤ ε → ∀ i, |δσ ε i| ≤ ε ∧ |ησ ε i| ≤ ε)
    (hδφ : ∀ ε, 0 ≤ ε → ∀ i, |δφ ε i| ≤ ε ∧ |ηφ ε i| ≤ ε)
    (hδγ : ∀ ε, 0 ≤ ε → ∀ i, |δγ ε i| ≤ ε ∧ |ηγ ε i| ≤ ε)
    (hδνC : ∀ ε, 0 ≤ ε → ∀ i, |δνC ε i| ≤ ε ∧ |ηνC ε i| ≤ ε)
    (hδs : ∀ ε, 0 ≤ ε → |δ₁ ε| ≤ ε ∧ |δ₂ ε| ≤ ε ∧ |δ₃ ε| ≤ ε ∧ |δ₄ ε| ≤ ε ∧
      |δ₅ ε| ≤ ε ∧ |δ₆ ε| ≤ ε ∧ |δ₇ ε| ≤ ε) :
    (fun ε : ℝ ↦
      let rCurr := flAxpySub rPrev αPrev sPrev (δrMul ε) (δrAdd ε)
      let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev (δrtMul ε) (δrtAdd ε)
      let νPrev := flInner rTildePrev rPrev (δνP ε) (ηνP ε)
      let σPrev := flInner rTildePrev sPrev (δσ ε) (ησ ε)
      let φPrev := flInner sTildePrev rPrev (δφ ε) (ηφ ε)
      let γPrev := flInner sTildePrev sPrev (δγ ε) (ηγ ε)
      let νCurr := flInner rTildeCurr rCurr (δνC ε) (ηνC ε)
      let νCurrPrime := flNuPrimePrecond νPrev αPrev σPrev φPrev γPrev
        (δ₁ ε) (δ₂ ε) (δ₃ ε) (δ₄ ε) (δ₅ ε) (δ₆ ε) (δ₇ ε)
      max 0 (nuGap νCurr νCurrPrime -
        nuGapBoundPrecond n ε ‖rPrev‖ ‖rTildePrev‖ ‖rCurr‖ ‖rTildeCurr‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  set R₁ := (5 / 4 : ℝ) * ‖rPrev‖ + (25 / 16 : ℝ) * |αPrev| * ‖sPrev‖
  set R₂ := (5 / 4 : ℝ) * ‖rTildePrev‖ + (25 / 16 : ℝ) * |αPrev| * ‖sTildePrev‖
  set C := nuGapPrecondRemCoeff n * (‖rPrev‖ ^ 2 + ‖rTildePrev‖ ^ 2 + R₁ ^ 2 + R₂ ^ 2)
  have hC : 0 ≤ C := by have := nuGapPrecondRemCoeff_nonneg n; positivity
  refine isBigO_mul_sq_of_nonneg_of_le_pos (c := 1 / 4) (C := C) (by norm_num) fun ε hε0 hε4 ↦ ?_
  dsimp only; rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg ε)) ?_
  have hbnd := nuGap_flPrecond_le rPrev rTildePrev sPrev sTildePrev αPrev
    (δrMul ε) (δrAdd ε) (δrtMul ε) (δrtAdd ε) (δνP ε) (ηνP ε) (δσ ε) (ησ ε)
    (δφ ε) (ηφ ε) (δγ ε) (ηγ ε) (δνC ε) (ηνC ε) (δ₁ ε) (δ₂ ε) (δ₃ ε) (δ₄ ε) (δ₅ ε) (δ₆ ε)
    (δ₇ ε) hε0 hε4 (hδr ε hε0) (hδrt ε hε0) (hδνP ε hε0) (hδσ ε hε0) (hδφ ε hε0) (hδγ ε hε0)
    (hδνC ε hε0) (hδs ε hε0)
  dsimp only at hbnd
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_flAxpySub_le_quarter rPrev αPrev sPrev (δrMul ε) (δrAdd ε) hε0 hε4 (hδr ε hε0)) 2
  have hsq2 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_flAxpySub_le_quarter rTildePrev αPrev sTildePrev (δrtMul ε) (δrtAdd ε) hε0 hε4
      (hδrt ε hε0)) 2
  have hcoeff_nn := nuGapPrecondRemCoeff_nonneg n
  have hrem := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by dsimp only [R₁, R₂]; linarith only [hsq1, hsq2] :
      ‖rPrev‖ ^ 2 + ‖rTildePrev‖ ^ 2 +
        ‖flAxpySub rPrev αPrev sPrev (δrMul ε) (δrAdd ε)‖ ^ 2 +
        ‖flAxpySub rTildePrev αPrev sTildePrev (δrtMul ε) (δrtAdd ε)‖ ^ 2 ≤
        ‖rPrev‖ ^ 2 + ‖rTildePrev‖ ^ 2 + R₁ ^ 2 + R₂ ^ 2) hcoeff_nn) (sq_nonneg ε)
  linarith only [hbnd, hrem]

/-- Explicit `O(ε^2)` remainder coefficient polynomial for the unpreconditioned `ν`-gap bound. -/
def nuGapUnprecondRemCoeff (n : ℕ) : ℝ :=
  641 + 261 * n + 79 * FloatingPoint.binomQuadCoeff n 1

/-- Definitional expansion of `nuGapUnprecondRemCoeff`. -/
theorem nuGapUnprecondRemCoeff_def (n : ℕ) :
    nuGapUnprecondRemCoeff n =
      641 + 261 * (n : ℝ) + 79 * FloatingPoint.binomQuadCoeff n 1 := by rfl

/-- Nonnegativity of `nuGapUnprecondRemCoeff`. -/
theorem nuGapUnprecondRemCoeff_nonneg (n : ℕ) : 0 ≤ nuGapUnprecondRemCoeff n := by
  rw [nuGapUnprecondRemCoeff_def]
  have := FloatingPoint.binomQuadCoeff_nonneg n zero_le_one; positivity

/-- Exact non-asymptotic finite-precision bound for the unpreconditioned two-term `ν`-gap formula
`flNuPrimeUnprecond` (including rounding of `2 * (α σ)`). -/
theorem nuGap_flUnprecond_le {n : ℕ}
    (rPrev sPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δrMul δrAdd : Fin n → ℝ)
    (δνP ηνP δσ ησ δγ ηγ δνC ηνC : Fin n → ℝ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hδr : ∀ i, |δrMul i| ≤ ε ∧ |δrAdd i| ≤ ε)
    (hδνP : ∀ i, |δνP i| ≤ ε ∧ |ηνP i| ≤ ε)
    (hδσ : ∀ i, |δσ i| ≤ ε ∧ |ησ i| ≤ ε)
    (hδγ : ∀ i, |δγ i| ≤ ε ∧ |ηγ i| ≤ ε)
    (hδνC : ∀ i, |δνC i| ≤ ε ∧ |ηνC i| ≤ ε)
    (hδs : |δ₁| ≤ ε ∧ |δ₂| ≤ ε ∧ |δ₃| ≤ ε ∧ |δ₄| ≤ ε ∧ |δ₅| ≤ ε ∧ |δ₆| ≤ ε) :
    let rCurr := flAxpySub rPrev αPrev sPrev δrMul δrAdd
    let νPrev := flInner rPrev rPrev δνP ηνP
    let σPrev := flInner rPrev sPrev δσ ησ
    let γPrev := flInner sPrev sPrev δγ ηγ
    let νCurr := flInner rCurr rCurr δνC ηνC
    let νCurrPrime := flNuPrimeUnprecond νPrev αPrev σPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆
    nuGap νCurr νCurrPrime ≤
      nuGapBound n ε ‖rPrev‖ ‖rCurr‖ +
        nuGapUnprecondRemCoeff n * (‖rPrev‖ ^ 2 + ‖rCurr‖ ^ 2) * ε ^ 2 := by
  intro rCurr νPrev σPrev γPrev νCurr νCurrPrime
  set δr := rCurr - (rPrev - αPrev • sPrev)
  set a := ‖rPrev‖; set b := ‖rCurr‖; set A := a + b
  set Q := a ^ 2 + b ^ 2; set q := FloatingPoint.binomQuadCoeff n 1
  rcases flAxpySub_step_bounds rPrev αPrev sPrev δrMul δrAdd hε0 hε4 hδr with
    ⟨hS_20, hS_52, hδr_le, hδr_lin⟩
  have hQ_nn : 0 ≤ Q := by positivity
  have hA_nn : 0 ≤ A := by positivity
  have hA2_le : A ^ 2 ≤ 2 * Q := by dsimp only [A, Q]; nlinarith only [sq_nonneg (a - b)]
  have haA_le : a * A ≤ 2 * Q :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hA_nn).trans
      (by simpa [sq] using hA2_le)
  have hbA_le : b * A ≤ 2 * Q :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hA_nn).trans
      (by simpa [sq] using hA2_le)
  have ha2_le : a ^ 2 ≤ Q := le_add_of_nonneg_right (sq_nonneg b)
  have hb2_le : b ^ 2 ≤ Q := le_add_of_nonneg_left (sq_nonneg a)
  set ν₀ := ⟪rPrev, rPrev⟫_ℝ; set σ₀ := ⟪rPrev, sPrev⟫_ℝ; set γ₀ := ⟪sPrev, sPrev⟫_ℝ
  set E := ν₀ - 2 * αPrev * σ₀ + αPrev ^ 2 * γ₀
  have hE_diff_abs : |⟪rCurr, rCurr⟫_ℝ - E| ≤
      ε * (6 * a * b + 4 * b ^ 2) + 185 * Q * ε ^ 2 := by
    have hr : rCurr - δr = rPrev - αPrev • sPrev := by simp only [δr]; abel
    have hE_diff : ⟪rCurr, rCurr⟫_ℝ - E = 2 * ⟪rCurr, δr⟫_ℝ - ⟪δr, δr⟫_ℝ := by
      have hE_eq : E = ⟪rCurr - δr, rCurr - δr⟫_ℝ := by
        rw [hr]; simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm sPrev rPrev, E, ν₀, σ₀, γ₀]; ring
      rw [hE_eq]; simp only [inner_sub_left, inner_sub_right, real_inner_comm δr rCurr]; ring
    have ht1 : 2 * |⟪rCurr, δr⟫_ℝ| ≤ ε * (6 * a * b + 4 * b ^ 2) + 72 * Q * ε ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hδr_le (by positivity : 0 ≤ 2 * b),
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm rCurr δr) (by norm_num : (0 : ℝ) ≤ 2),
        mul_le_mul_of_nonneg_right hbA_le (by positivity : 0 ≤ 36 * ε ^ 2)]
    have ht2 : |⟪δr, δr⟫_ℝ| ≤ 113 * Q * ε ^ 2 := by
      have hsq' : ((15 / 2 : ℝ) * ε * A) ^ 2 = (225 / 4 : ℝ) * A ^ 2 * ε ^ 2 := by ring
      have h113 : ((15 / 2 : ℝ) * ε * A) ^ 2 ≤ 113 * Q * ε ^ 2 := by
        nlinarith only [hsq', mul_le_mul_of_nonneg_right hA2_le (sq_nonneg ε), hQ_nn, sq_nonneg ε]
      linarith only [(by simp [sq] : |⟪δr, δr⟫_ℝ| ≤ ‖δr‖ ^ 2),
        pow_le_pow_left₀ (norm_nonneg _) hδr_lin 2, h113]
    have h2a : 2 * |⟪rCurr, δr⟫_ℝ| = |2 * ⟪rCurr, δr⟫_ℝ| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hE_diff]
    calc |2 * ⟪rCurr, δr⟫_ℝ - ⟪δr, δr⟫_ℝ| ≤ |2 * ⟪rCurr, δr⟫_ℝ| + |⟪δr, δr⟫_ℝ| := abs_sub _ _
      _ ≤ _ := by linarith only [h2a, ht1, ht2]
  have hδνC : |νCurr - ⟪rCurr, rCurr⟫_ℝ| ≤ (n : ℝ) * ε * b ^ 2 + q * Q * ε ^ 2 := by
    simpa only [← sq] using flInner_quad_bound (Q := Q) rCurr rCurr δνC ηνC hε0 hε4 hδνC
      (by rw [← sq]; exact hb2_le)
  have hδνP : |νPrev - ν₀| ≤ (n : ℝ) * ε * a ^ 2 + q * Q * ε ^ 2 := by
    simpa only [← sq] using flInner_quad_bound (Q := Q) rPrev rPrev δνP ηνP hε0 hε4 hδνP
      (by rw [← sq]; exact ha2_le)
  rcases flInner_scaled_axpy_le (Q := 2 * Q) rPrev sPrev δσ ησ (abs_nonneg αPrev) hA_nn hε0 hε4
    hδσ hS_20 hS_52 haA_le with ⟨has0_0, hδσ'⟩
  rcases flInner_sq_axpy_le (Q := 2 * Q) sPrev sPrev δγ ηγ (abs_nonneg αPrev) (abs_nonneg αPrev)
    hA_nn hA_nn hε0 hε4 hδγ hS_20 hS_52 hS_20 hS_52
    (by rw [← sq]; exact hA2_le) with ⟨ha2g0_0, hδγ'⟩
  have hδσ : 2 * |αPrev| * |σPrev - σ₀| ≤
      2 * (n : ℝ) * ε * (a * A) + (32 * (n : ℝ) + 12 * q) * Q * ε ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hδσ' (by norm_num : (0 : ℝ) ≤ 2)]
  have hδγ : αPrev ^ 2 * |γPrev - γ₀| ≤
      (n : ℝ) * ε * A ^ 2 + (58 * (n : ℝ) + 18 * q) * Q * ε ^ 2 := by
    have h1 : αPrev ^ 2 * |γPrev - γ₀| ≤
        (n : ℝ) * ε * A ^ 2 + (29 * (n : ℝ) + 9 * q) * (2 * Q) * ε ^ 2 := by
      simpa only [← sq, sq_abs] using hδγ'
    linarith only [h1, show (29 * (n : ℝ) + 9 * q) * (2 * Q) * ε ^ 2 =
      (58 * (n : ℝ) + 18 * q) * Q * ε ^ 2 from by ring]
  have hnu0_le : |ν₀| ≤ a ^ 2 := by simp [ν₀, a, sq]
  have has0_le : |αPrev * σ₀| ≤ a * A + 16 * ε * Q := by rw [abs_mul]; linarith only [has0_0]
  have ha2g0_le : |αPrev ^ 2 * γ₀| ≤ A ^ 2 + 58 * ε * Q := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg αPrev)]
    have h1 : αPrev ^ 2 * |γ₀| ≤ A ^ 2 + 29 * ε * (2 * Q) := by
      simpa only [← sq, sq_abs] using ha2g0_0
    linarith only [h1]
  have hnuP_prime := abs_flNuPrimeUnprecond_sub_le ν₀ σ₀ γ₀ νPrev σPrev γPrev αPrev
    δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ ε hε0 hε4 hδs
  dsimp only at hnuP_prime
  have hq_nn : 0 ≤ q := FloatingPoint.binomQuadCoeff_nonneg n zero_le_one
  have h_1_6 := one_add_six_eps_n_le hε0 hε4 hQ_nn
    (by linarith only [hδνP, hδσ, hδγ] :
      |νPrev - ν₀| + 2 * |αPrev| * |σPrev - σ₀| + αPrev ^ 2 * |γPrev - γ₀| ≤
        (n : ℝ) * ε * (a ^ 2 + 2 * a * A + A ^ 2) + (90 * (n : ℝ) + 31 * q) * Q * ε ^ 2)
    (by linarith only [ha2_le, haA_le, hA2_le] : a ^ 2 + 2 * a * A + A ^ 2 ≤ 6 * Q)
    (by positivity) (A' := 261 * (n : ℝ) + 78 * q) (by linarith only [hq_nn])
  have h_s0 := mul_linear_quad_le (x := |ν₀|) (M := a ^ 2) (K := 0) (mBound := 1) hε0 hε4
    (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) hQ_nn
    (by rw [zero_mul, zero_mul, add_zero]; exact hnu0_le) (by rw [one_mul]; exact ha2_le)
  have h_s1 := mul_linear_quad_le (x := |αPrev * σ₀|) (M := a * A) (K := 16) (mBound := 2)
    hε0 hε4 (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ 29 / 2) (by norm_num) hQ_nn
    has0_le haA_le
  have h_s2 := mul_linear_quad_le (x := |αPrev ^ 2 * γ₀|) (M := A ^ 2) (K := 58) (mBound := 2)
    hε0 hε4 (by norm_num : (0 : ℝ) ≤ 3) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num) hQ_nn
    ha2g0_le hA2_le
  have hsplit : |νCurr - νCurrPrime| ≤
      |νCurr - ⟪rCurr, rCurr⟫_ℝ| + |⟪rCurr, rCurr⟫_ℝ - E| + |νCurrPrime - E| := by
    rw [show νCurr - νCurrPrime =
      (νCurr - ⟪rCurr, rCurr⟫_ℝ) + (⟪rCurr, rCurr⟫_ℝ - E) - (νCurrPrime - E) from by ring]
    exact le_trans (abs_sub _ _)
      (add_le_add (abs_add_le (νCurr - ⟪rCurr, rCurr⟫_ℝ) (⟪rCurr, rCurr⟫_ℝ - E)) le_rfl)
  rw [nuGap_def, nuGapBound_def, nuGapUnprecondRemCoeff_def]
  change |νCurr - νCurrPrime| ≤
    ε * (21 + 6 * (n : ℝ)) * Q + (641 + 261 * (n : ℝ) + 79 * q) * Q * ε ^ 2
  linarith only [hsplit, hδνC, hE_diff_abs, hnuP_prime, h_1_6, h_s0, h_s1, h_s2,
    mul_le_mul_of_nonneg_left (quadForm_nuGap_two_term_le a b) hε0,
    mul_le_mul_of_nonneg_left (quadForm_nuGap_n_unprecond_le a b)
      (by positivity : 0 ≤ ε * (n : ℝ)),
    show ε * (6 * a * b + 4 * b ^ 2) + 2 * a ^ 2 * ε + 8 * (a * A) * ε + 3 * A ^ 2 * ε =
      ε * (13 * a ^ 2 + 20 * a * b + 7 * b ^ 2) from by simp only [A]; ring,
    show (n : ℝ) * ε * b ^ 2 + (n : ℝ) * ε * (a ^ 2 + 2 * a * A + A ^ 2) =
      ε * (n : ℝ) * (4 * a ^ 2 + 4 * a * b + 2 * b ^ 2) from by simp only [A]; ring,
    (by linarith only [(by positivity : 0 ≤ Q * ε ^ 2)] :
      q * Q * ε ^ 2 + 185 * Q * ε ^ 2 + (261 * (n : ℝ) + 78 * q) * Q * ε ^ 2 +
        (2 * 0 + 1 * (1 + 0 / 4)) * Q * ε ^ 2 +
        (8 * 16 + (29 / 2 : ℝ) * (2 + 16 / 4)) * Q * ε ^ 2 +
        (3 * 58 + 4 * (2 + 58 / 4)) * Q * ε ^ 2 + (ε * (21 * Q) + ε * (n : ℝ) * (6 * Q)) ≤
      ε * (21 + 6 * (n : ℝ)) * Q + (641 + 261 * (n : ℝ) + 79 * q) * Q * ε ^ 2)]

/-- Asymptotic $O(\epsilon^2)$ excess bound for the unpreconditioned two-term `ν`-gap formula
`flNuPrimeUnprecond` as `ε → 0⁺`. -/
theorem isBigO_nuGap_flUnprecond {n : ℕ}
    (rPrev sPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δrMul δrAdd : ℝ → Fin n → ℝ)
    (δνP ηνP δσ ησ δγ ηγ δνC ηνC : ℝ → Fin n → ℝ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ : ℝ → ℝ)
    (hδr : ∀ ε, 0 ≤ ε → ∀ i, |δrMul ε i| ≤ ε ∧ |δrAdd ε i| ≤ ε)
    (hδνP : ∀ ε, 0 ≤ ε → ∀ i, |δνP ε i| ≤ ε ∧ |ηνP ε i| ≤ ε)
    (hδσ : ∀ ε, 0 ≤ ε → ∀ i, |δσ ε i| ≤ ε ∧ |ησ ε i| ≤ ε)
    (hδγ : ∀ ε, 0 ≤ ε → ∀ i, |δγ ε i| ≤ ε ∧ |ηγ ε i| ≤ ε)
    (hδνC : ∀ ε, 0 ≤ ε → ∀ i, |δνC ε i| ≤ ε ∧ |ηνC ε i| ≤ ε)
    (hδs : ∀ ε, 0 ≤ ε → |δ₁ ε| ≤ ε ∧ |δ₂ ε| ≤ ε ∧ |δ₃ ε| ≤ ε ∧ |δ₄ ε| ≤ ε ∧
      |δ₅ ε| ≤ ε ∧ |δ₆ ε| ≤ ε) :
    (fun ε : ℝ ↦
      let rCurr := flAxpySub rPrev αPrev sPrev (δrMul ε) (δrAdd ε)
      let νPrev := flInner rPrev rPrev (δνP ε) (ηνP ε)
      let σPrev := flInner rPrev sPrev (δσ ε) (ησ ε)
      let γPrev := flInner sPrev sPrev (δγ ε) (ηγ ε)
      let νCurr := flInner rCurr rCurr (δνC ε) (ηνC ε)
      let νCurrPrime := flNuPrimeUnprecond νPrev αPrev σPrev γPrev
        (δ₁ ε) (δ₂ ε) (δ₃ ε) (δ₄ ε) (δ₅ ε) (δ₆ ε)
      max 0 (nuGap νCurr νCurrPrime - nuGapBound n ε ‖rPrev‖ ‖rCurr‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  set R := (5 / 4 : ℝ) * ‖rPrev‖ + (25 / 16 : ℝ) * |αPrev| * ‖sPrev‖
  set C := nuGapUnprecondRemCoeff n * (‖rPrev‖ ^ 2 + R ^ 2)
  have hC : 0 ≤ C := by have := nuGapUnprecondRemCoeff_nonneg n; positivity
  refine isBigO_mul_sq_of_nonneg_of_le_pos (c := 1 / 4) (C := C) (by norm_num) fun ε hε0 hε4 ↦ ?_
  dsimp only; rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg ε)) ?_
  have hbnd := nuGap_flUnprecond_le rPrev sPrev αPrev (δrMul ε) (δrAdd ε) (δνP ε) (ηνP ε)
    (δσ ε) (ησ ε) (δγ ε) (ηγ ε) (δνC ε) (ηνC ε) (δ₁ ε) (δ₂ ε) (δ₃ ε) (δ₄ ε) (δ₅ ε) (δ₆ ε)
    hε0 hε4 (hδr ε hε0) (hδνP ε hε0) (hδσ ε hε0) (hδγ ε hε0) (hδνC ε hε0) (hδs ε hε0)
  dsimp only at hbnd
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (norm_flAxpySub_le_quarter rPrev αPrev sPrev (δrMul ε) (δrAdd ε) hε0 hε4 (hδr ε hε0)) 2
  have hrem := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by dsimp only [R]; linarith only [hsq] :
      ‖rPrev‖ ^ 2 + ‖flAxpySub rPrev αPrev sPrev (δrMul ε) (δrAdd ε)‖ ^ 2 ≤ ‖rPrev‖ ^ 2 + R ^ 2)
    (nuGapUnprecondRemCoeff_nonneg n)) (sq_nonneg ε)
  linarith only [hbnd, hrem]

/-- Non-asymptotic unpreconditioned specialization of `flNuPrimePrecond` (with `r̃ = r` and
`s̃ = s`): uses `nuGapBound` directly via `nuGapBoundPrecond_self`. -/
theorem nuGap_flUnprecond_fourTerm_le {n : ℕ}
    (rPrev sPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δrMul δrAdd : Fin n → ℝ)
    (δνP ηνP δσ ησ δφ ηφ δγ ηγ δνC ηνC : Fin n → ℝ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε4 : ε ≤ 1 / 4)
    (hδr : ∀ i, |δrMul i| ≤ ε ∧ |δrAdd i| ≤ ε)
    (hδνP : ∀ i, |δνP i| ≤ ε ∧ |ηνP i| ≤ ε)
    (hδσ : ∀ i, |δσ i| ≤ ε ∧ |ησ i| ≤ ε)
    (hδφ : ∀ i, |δφ i| ≤ ε ∧ |ηφ i| ≤ ε)
    (hδγ : ∀ i, |δγ i| ≤ ε ∧ |ηγ i| ≤ ε)
    (hδνC : ∀ i, |δνC i| ≤ ε ∧ |ηνC i| ≤ ε)
    (hδs : |δ₁| ≤ ε ∧ |δ₂| ≤ ε ∧ |δ₃| ≤ ε ∧ |δ₄| ≤ ε ∧ |δ₅| ≤ ε ∧ |δ₆| ≤ ε ∧ |δ₇| ≤ ε) :
    let rCurr := flAxpySub rPrev αPrev sPrev δrMul δrAdd
    let νPrev := flInner rPrev rPrev δνP ηνP
    let σPrev := flInner rPrev sPrev δσ ησ
    let φPrev := flInner sPrev rPrev δφ ηφ
    let γPrev := flInner sPrev sPrev δγ ηγ
    let νCurr := flInner rCurr rCurr δνC ηνC
    let νCurrPrime := flNuPrimePrecond νPrev αPrev σPrev φPrev γPrev δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇
    nuGap νCurr νCurrPrime ≤
      nuGapBound n ε ‖rPrev‖ ‖rCurr‖ +
        2 * nuGapPrecondRemCoeff n * (‖rPrev‖ ^ 2 + ‖rCurr‖ ^ 2) * ε ^ 2 := by
  have hbnd := nuGap_flPrecond_le rPrev rPrev sPrev sPrev αPrev δrMul δrAdd δrMul δrAdd
    δνP ηνP δσ ησ δφ ηφ δγ ηγ δνC ηνC δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ hε0 hε4
    hδr hδr hδνP hδσ hδφ hδγ hδνC hδs
  dsimp only at hbnd ⊢; rw [nuGapBoundPrecond_self] at hbnd; refine hbnd.trans_eq ?_; ring

/-- Asymptotic $O(\epsilon^2)$ excess bound for the unpreconditioned four-term specialization of
`flNuPrimePrecond` as `ε → 0⁺`. -/
theorem isBigO_nuGap_flUnprecond_fourTerm {n : ℕ}
    (rPrev sPrev : EuclideanSpace ℝ (Fin n)) (αPrev : ℝ)
    (δrMul δrAdd : ℝ → Fin n → ℝ)
    (δνP ηνP δσ ησ δφ ηφ δγ ηγ δνC ηνC : ℝ → Fin n → ℝ)
    (δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇ : ℝ → ℝ)
    (hδr : ∀ ε, 0 ≤ ε → ∀ i, |δrMul ε i| ≤ ε ∧ |δrAdd ε i| ≤ ε)
    (hδνP : ∀ ε, 0 ≤ ε → ∀ i, |δνP ε i| ≤ ε ∧ |ηνP ε i| ≤ ε)
    (hδσ : ∀ ε, 0 ≤ ε → ∀ i, |δσ ε i| ≤ ε ∧ |ησ ε i| ≤ ε)
    (hδφ : ∀ ε, 0 ≤ ε → ∀ i, |δφ ε i| ≤ ε ∧ |ηφ ε i| ≤ ε)
    (hδγ : ∀ ε, 0 ≤ ε → ∀ i, |δγ ε i| ≤ ε ∧ |ηγ ε i| ≤ ε)
    (hδνC : ∀ ε, 0 ≤ ε → ∀ i, |δνC ε i| ≤ ε ∧ |ηνC ε i| ≤ ε)
    (hδs : ∀ ε, 0 ≤ ε → |δ₁ ε| ≤ ε ∧ |δ₂ ε| ≤ ε ∧ |δ₃ ε| ≤ ε ∧ |δ₄ ε| ≤ ε ∧
      |δ₅ ε| ≤ ε ∧ |δ₆ ε| ≤ ε ∧ |δ₇ ε| ≤ ε) :
    (fun ε : ℝ ↦
      let rCurr := flAxpySub rPrev αPrev sPrev (δrMul ε) (δrAdd ε)
      let νPrev := flInner rPrev rPrev (δνP ε) (ηνP ε)
      let σPrev := flInner rPrev sPrev (δσ ε) (ησ ε)
      let φPrev := flInner sPrev rPrev (δφ ε) (ηφ ε)
      let γPrev := flInner sPrev sPrev (δγ ε) (ηγ ε)
      let νCurr := flInner rCurr rCurr (δνC ε) (ηνC ε)
      let νCurrPrime := flNuPrimePrecond νPrev αPrev σPrev φPrev γPrev
        (δ₁ ε) (δ₂ ε) (δ₃ ε) (δ₄ ε) (δ₅ ε) (δ₆ ε) (δ₇ ε)
      max 0 (nuGap νCurr νCurrPrime - nuGapBound n ε ‖rPrev‖ ‖rCurr‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  simpa only [nuGapBoundPrecond_self] using
    isBigO_nuGap_flPrecond rPrev rPrev sPrev sPrev αPrev δrMul δrAdd δrMul δrAdd
      δνP ηνP δσ ησ δφ ηφ δγ ηγ δνC ηνC δ₁ δ₂ δ₃ δ₄ δ₅ δ₆ δ₇
      hδr hδr hδνP hδσ hδφ hδγ hδνC hδs

end NuGapBounds

/-! ### Finite-precision μ-gap identity and bounds -/

section MuGapBounds

/-- Exact finite-precision identity for the `μ`-gap: if `p = r̃ + β pPrev + δp`,
`μ = ⟪p, s⟫ + δμ`, and `σ = ⟪r̃, s⟫ + δσ`, then
`μ - σ = β * ⟪pPrev, s⟫ + ⟪δp, s⟫ + δμ - δσ`. -/
theorem muGap_identity {n : ℕ}
    (pCurr rTildeCurr pPrev sCurr δp : EuclideanSpace ℝ (Fin n))
    (μCurr σCurr βCurr δμ δσ : ℝ)
    (hp : pCurr = rTildeCurr + βCurr • pPrev + δp)
    (hμ : μCurr = ⟪pCurr, sCurr⟫_ℝ + δμ)
    (hσ : σCurr = ⟪rTildeCurr, sCurr⟫_ℝ + δσ) :
    μCurr - σCurr = βCurr * ⟪pPrev, sCurr⟫_ℝ + ⟪δp, sCurr⟫_ℝ + δμ - δσ := by
  rw [hμ, hσ, hp, inner_add_left, inner_add_left, real_inner_smul_left]; ring

/-- Triangle-inequality and Cauchy–Schwarz bound on the `μ`-gap in terms of the individual
rounding errors `δp`, `δμ`, and `δσ`. -/
theorem muGap_le_sum_deltas {n : ℕ}
    (pCurr rTildeCurr pPrev sCurr δp : EuclideanSpace ℝ (Fin n))
    (μCurr σCurr βCurr δμ δσ : ℝ)
    (hp : pCurr = rTildeCurr + βCurr • pPrev + δp)
    (hμ : μCurr = ⟪pCurr, sCurr⟫_ℝ + δμ)
    (hσ : σCurr = ⟪rTildeCurr, sCurr⟫_ℝ + δσ) :
    muGap μCurr σCurr ≤
      |βCurr| * |⟪pPrev, sCurr⟫_ℝ| + ‖δp‖ * ‖sCurr‖ + |δμ| + |δσ| := by
  rw [muGap_def, muGap_identity pCurr rTildeCurr pPrev sCurr δp μCurr σCurr βCurr δμ δσ hp hμ hσ]
  have h1 := abs_sub (βCurr * ⟪pPrev, sCurr⟫_ℝ + ⟪δp, sCurr⟫_ℝ + δμ) δσ
  have h2 := le_trans (abs_add_le (βCurr * ⟪pPrev, sCurr⟫_ℝ + ⟪δp, sCurr⟫_ℝ) δμ)
    (add_le_add (abs_add_le (βCurr * ⟪pPrev, sCurr⟫_ℝ) ⟪δp, sCurr⟫_ℝ) le_rfl)
  linarith only [h1, h2, abs_mul βCurr ⟪pPrev, sCurr⟫_ℝ, abs_real_inner_le_norm δp sCurr]

/-- First-order `μ`-gap detection bound deduced from the AXPY and inner-product bounds on
`δp`, `δμ`, and `δσ` (covering both unpreconditioned and preconditioned `Pipe-PR-CG`). -/
theorem muGap_le_muGapBound_of_bounds {n : ℕ}
    (pCurr rTildeCurr pPrev sCurr δp : EuclideanSpace ℝ (Fin n))
    (μCurr σCurr βCurr δμ δσ ε : ℝ)
    (hp : pCurr = rTildeCurr + βCurr • pPrev + δp)
    (hμ : μCurr = ⟪pCurr, sCurr⟫_ℝ + δμ)
    (hσ : σCurr = ⟪rTildeCurr, sCurr⟫_ℝ + δσ)
    (hδp : ‖δp‖ ≤ ε * (‖rTildeCurr‖ + 2 * |βCurr| * ‖pPrev‖))
    (hδμ : |δμ| ≤ ε * (n : ℝ) * ‖pCurr‖ * ‖sCurr‖)
    (hδσ : |δσ| ≤ ε * (n : ℝ) * ‖rTildeCurr‖ * ‖sCurr‖) :
    muGap μCurr σCurr ≤
      muGapBound n ε βCurr ⟪pPrev, sCurr⟫_ℝ ‖rTildeCurr‖ ‖sCurr‖ ‖pPrev‖ ‖pCurr‖ := by
  have hsum := muGap_le_sum_deltas pCurr rTildeCurr pPrev sCurr δp μCurr σCurr βCurr δμ δσ hp hμ hσ
  have hδp' := mul_le_mul_of_nonneg_right hδp (norm_nonneg sCurr)
  rw [muGapBound_def]; linarith only [hsum, hδp', hδμ, hδσ]

/-- Exact non-asymptotic finite-precision bound for a floating-point `μ`-gap step where
`pCurr = flAxpy rTildeCurr βCurr pPrev δpMul δpAdd`, `μCurr = flInner pCurr sCurr δμ ημ`, and
`σCurr = flInner rTildeCurr sCurr δσ ησ`, separating `muGapBound` and the explicit `O(ε^2)`
remainder term. -/
theorem muGap_flStep_le {n : ℕ}
    (rTildeCurr pPrev sCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (δpMul δpAdd δμ ημ δσ ησ : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hδp : ∀ i, |δpMul i| ≤ ε ∧ |δpAdd i| ≤ ε)
    (hδμ : ∀ i, |δμ i| ≤ ε ∧ |ημ i| ≤ ε)
    (hδσ : ∀ i, |δσ i| ≤ ε ∧ |ησ i| ≤ ε) :
    let pCurr := flAxpy rTildeCurr βCurr pPrev δpMul δpAdd
    let μCurr := flInner pCurr sCurr δμ ημ
    let σCurr := flInner rTildeCurr sCurr δσ ησ
    muGap μCurr σCurr ≤
      muGapBound n ε βCurr ⟪pPrev, sCurr⟫_ℝ ‖rTildeCurr‖ ‖sCurr‖ ‖pPrev‖ ‖pCurr‖ +
        (|βCurr| * ‖pPrev‖ +
          FloatingPoint.binomQuadCoeff n ε * (‖pCurr‖ + ‖rTildeCurr‖)) * ‖sCurr‖ * ε ^ 2 := by
  intro pCurr μCurr σCurr
  set δp := pCurr - (rTildeCurr + βCurr • pPrev)
  set δμVal := μCurr - ⟪pCurr, sCurr⟫_ℝ; set δσVal := σCurr - ⟪rTildeCurr, sCurr⟫_ℝ
  have hsum := muGap_le_sum_deltas pCurr rTildeCurr pPrev sCurr δp μCurr σCurr βCurr δμVal δσVal
    (by simp only [δp]; abel) (by simp only [δμVal]; ring) (by simp only [δσVal]; ring)
  have hδp' := mul_le_mul_of_nonneg_right
    (norm_flAxpy_sub_le rTildeCurr βCurr pPrev δpMul δpAdd hε
      (fun i ↦ (hδp i).1) (fun i ↦ (hδp i).2)) (norm_nonneg sCurr)
  have hinμ := abs_flInner_sub_le pCurr sCurr δμ ημ hε (fun i ↦ (hδμ i).1) (fun i ↦ (hδμ i).2)
  have hinσ := abs_flInner_sub_le rTildeCurr sCurr δσ ησ hε
    (fun i ↦ (hδσ i).1) (fun i ↦ (hδσ i).2)
  rw [FloatingPoint.binomQuadRem_eq_binomQuadCoeff_mul_sq] at hinμ hinσ
  rw [muGapBound_def]; change muGap μCurr σCurr ≤ _
  linarith only [hsum, hδp', hinμ, hinσ]

/-- Asymptotic $O(\epsilon^2)$ excess bound for the floating-point `μ`-gap step:
for any rounding schedules bounded by `ε`, the excess of `muGap μCurr σCurr` above
`muGapBound` is `O(ε^2)` as `ε → 0⁺`. -/
theorem isBigO_muGap_flStep {n : ℕ}
    (rTildeCurr pPrev sCurr : EuclideanSpace ℝ (Fin n)) (βCurr : ℝ)
    (δpMul δpAdd δμ ημ δσ ησ : ℝ → Fin n → ℝ)
    (hδp : ∀ ε, 0 ≤ ε → ∀ i, |δpMul ε i| ≤ ε ∧ |δpAdd ε i| ≤ ε)
    (hδμ : ∀ ε, 0 ≤ ε → ∀ i, |δμ ε i| ≤ ε ∧ |ημ ε i| ≤ ε)
    (hδσ : ∀ ε, 0 ≤ ε → ∀ i, |δσ ε i| ≤ ε ∧ |ησ ε i| ≤ ε) :
    (fun ε : ℝ ↦
      let pCurr := flAxpy rTildeCurr βCurr pPrev (δpMul ε) (δpAdd ε)
      let μCurr := flInner pCurr sCurr (δμ ε) (ημ ε)
      let σCurr := flInner rTildeCurr sCurr (δσ ε) (ησ ε)
      max 0 (muGap μCurr σCurr -
        muGapBound n ε βCurr ⟪pPrev, sCurr⟫_ℝ ‖rTildeCurr‖ ‖sCurr‖ ‖pPrev‖ ‖pCurr‖))
      =O[𝓝[≥] (0 : ℝ)] fun ε : ℝ ↦ ε ^ 2 := by
  set P := 2 * ‖rTildeCurr‖ + 4 * |βCurr| * ‖pPrev‖
  set C := (|βCurr| * ‖pPrev‖ + FloatingPoint.binomQuadCoeff n 1 * (P + ‖rTildeCurr‖)) * ‖sCurr‖
  have hC : 0 ≤ C := by have := FloatingPoint.binomQuadCoeff_nonneg n zero_le_one; positivity
  refine FloatingPoint.isBigO_mul_sq_of_nonneg_of_le_one (C := C) fun ε hε0 hε1 ↦ ?_
  dsimp only; rw [abs_of_nonneg (le_max_left _ _)]
  refine max_le (mul_nonneg hC (sq_nonneg ε)) ?_
  have hbnd := muGap_flStep_le rTildeCurr pPrev sCurr βCurr (δpMul ε) (δpAdd ε) (δμ ε) (ημ ε)
    (δσ ε) (ησ ε) hε0 (hδp ε hε0) (hδμ ε hε0) (hδσ ε hε0)
  dsimp only at hbnd
  set pCurr := flAxpy rTildeCurr βCurr pPrev (δpMul ε) (δpAdd ε)
  have hpC_le : ‖pCurr‖ ≤ P := by
    have hp_raw := norm_flAxpy_le rTildeCurr βCurr pPrev (δpMul ε) (δpAdd ε) hε0
      (fun i ↦ (hδp ε hε0 i).1) (fun i ↦ (hδp ε hε0 i).2)
    have h2 : (1 + ε) ^ 2 * |βCurr| * ‖pPrev‖ ≤ 4 * |βCurr| * ‖pPrev‖ := by
      rw [mul_assoc, mul_assoc (4 : ℝ)]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hε0, hε1]) (by positivity)
    linarith only [hp_raw, mul_le_mul_of_nonneg_right (by linarith only [hε1] : 1 + ε ≤ 2)
      (norm_nonneg rTildeCurr), h2]
  have hmul := mul_le_mul (FloatingPoint.binomQuadCoeff_mono_right n hε0 hε1)
    (add_le_add hpC_le le_rfl) (by positivity : 0 ≤ ‖pCurr‖ + ‖rTildeCurr‖)
    (FloatingPoint.binomQuadCoeff_nonneg n zero_le_one)
  have hrem : (|βCurr| * ‖pPrev‖ +
      FloatingPoint.binomQuadCoeff n ε * (‖pCurr‖ + ‖rTildeCurr‖)) * ‖sCurr‖ * ε ^ 2 ≤
      C * ε ^ 2 := by dsimp only [C]; gcongr
  linarith only [hbnd, hrem]

end MuGapBounds

/-! ### Non-vacuity witness on `Fin 2` -/

section NonVacuity

private lemma flInner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) (δ η : Fin 2 → ℝ) :
    flInner x y δ η =
      (x.ofLp 0 * y.ofLp 0 * (1 + δ 0) + x.ofLp 1 * y.ofLp 1 * (1 + δ 1)) * (1 + η 1) := by
  rw [flInner_def, FloatingPoint.flDot_def, FloatingPoint.flSum_succ_succ]
  have hinit : Fin.init (fun i : Fin 2 ↦ x.ofLp i * y.ofLp i * (1 + δ i)) =
      fun _ : Fin 1 ↦ x.ofLp 0 * y.ofLp 0 * (1 + δ 0) := by
    ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl
  rw [hinit, FloatingPoint.flSum_one]; rfl

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: there exist nontrivial vectors,
non-identity preconditioned vectors (`rTildePrev ≠ rPrev`), nonzero scalars `αPrev, βCurr`, and
`0 < ε ≤ 1 / 4` with bounded rounding errors such that the preconditioned `ν`-gap,
unpreconditioned `ν`-gap, and `μ`-gap are all strictly positive and satisfy their exact bounds. -/
theorem exists_nuMuGap_witness_fin_two :
    ∃ (rPrev rTildePrev sPrev sTildePrev pPrev sCurr : EuclideanSpace ℝ (Fin 2))
      (αPrev βCurr ε : ℝ) (δ η : Fin 2 → ℝ) (δs : Fin 7 → ℝ),
      0 < ε ∧ ε ≤ 1 / 4 ∧
      rPrev ≠ 0 ∧ rTildePrev ≠ rPrev ∧ sPrev ≠ 0 ∧ pPrev ≠ 0 ∧ sCurr ≠ 0 ∧
      αPrev ≠ 0 ∧ βCurr ≠ 0 ∧
      (∀ i, |δ i| ≤ ε ∧ |η i| ≤ ε) ∧ (∀ j, |δs j| ≤ ε) ∧
      let rCurr := flAxpySub rPrev αPrev sPrev δ η
      let rTildeCurr := flAxpySub rTildePrev αPrev sTildePrev δ η
      let νPrevP := flInner rTildePrev rPrev δ η
      let σPrevP := flInner rTildePrev sPrev δ η
      let φPrevP := flInner sTildePrev rPrev δ η
      let γPrevP := flInner sTildePrev sPrev δ η
      let νCurrP := flInner rTildeCurr rCurr δ η
      let νCurrPrimeP := flNuPrimePrecond νPrevP αPrev σPrevP φPrevP γPrevP
        (δs 0) (δs 1) (δs 2) (δs 3) (δs 4) (δs 5) (δs 6)
      let νPrevU := flInner rPrev rPrev δ η
      let σPrevU := flInner rPrev sPrev δ η
      let γPrevU := flInner sPrev sPrev δ η
      let νCurrU := flInner rCurr rCurr δ η
      let νCurrPrimeU := flNuPrimeUnprecond νPrevU αPrev σPrevU γPrevU
        (δs 0) (δs 1) (δs 2) (δs 3) (δs 4) (δs 5)
      let pCurr := flAxpy rTildeCurr βCurr pPrev δ η
      let μCurr := flInner pCurr sCurr δ η
      let σCurr := flInner rTildeCurr sCurr δ η
      0 < nuGap νCurrP νCurrPrimeP ∧
      nuGap νCurrP νCurrPrimeP ≤
        nuGapBoundPrecond 2 ε ‖rPrev‖ ‖rTildePrev‖ ‖rCurr‖ ‖rTildeCurr‖ +
          nuGapPrecondRemCoeff 2 *
            (‖rPrev‖ ^ 2 + ‖rTildePrev‖ ^ 2 + ‖rCurr‖ ^ 2 + ‖rTildeCurr‖ ^ 2) * ε ^ 2 ∧
      0 < nuGap νCurrU νCurrPrimeU ∧
      nuGap νCurrU νCurrPrimeU ≤
        nuGapBound 2 ε ‖rPrev‖ ‖rCurr‖ +
          nuGapUnprecondRemCoeff 2 * (‖rPrev‖ ^ 2 + ‖rCurr‖ ^ 2) * ε ^ 2 ∧
      0 < muGap μCurr σCurr ∧
      muGap μCurr σCurr ≤
        muGapBound 2 ε βCurr ⟪pPrev, sCurr⟫_ℝ ‖rTildeCurr‖ ‖sCurr‖ ‖pPrev‖ ‖pCurr‖ +
          (|βCurr| * ‖pPrev‖ +
            FloatingPoint.binomQuadCoeff 2 ε * (‖pCurr‖ + ‖rTildeCurr‖)) * ‖sCurr‖ * ε ^ 2 := by
  let rPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let rTildePrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let sPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let sTildePrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 2]
  let pPrev : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  let sCurr : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let αPrev : ℝ := 1; let βCurr : ℝ := 1; let ε : ℝ := 1 / 8
  let δ : Fin 2 → ℝ := fun _ ↦ 1 / 8; let η : Fin 2 → ℝ := fun _ ↦ 1 / 8
  let δs : Fin 7 → ℝ := ![1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, 1 / 8, -(1 / 8)]
  have hne : ∀ (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2), u.ofLp i ≠ v.ofLp i → u ≠ v :=
    fun _ _ i hi h ↦ hi (congr_fun (congr_arg (WithLp.ofLp (p := 2)) h) i)
  refine ⟨rPrev, rTildePrev, sPrev, sTildePrev, pPrev, sCurr, αPrev, βCurr, ε, δ, η, δs,
    by norm_num, by norm_num, hne _ _ 0 (by simp [rPrev]),
    hne _ _ 0 (by simp [rTildePrev, rPrev]), hne _ _ 1 (by simp [sPrev]),
    hne _ _ 0 (by simp [pPrev]), hne _ _ 0 (by simp [sCurr]), by norm_num, by norm_num,
    fun i ↦ by norm_num [δ, η, ε], fun j ↦ by fin_cases j <;> norm_num [δs, ε], ?_⟩
  dsimp only
  have hδ : ∀ i, |δ i| ≤ ε ∧ |η i| ≤ ε := fun i ↦ by norm_num [δ, η, ε]
  have hδs : |δs 0| ≤ ε ∧ |δs 1| ≤ ε ∧ |δs 2| ≤ ε ∧ |δs 3| ≤ ε ∧ |δs 4| ≤ ε ∧
      |δs 5| ≤ ε ∧ |δs 6| ≤ ε := by norm_num [δs, ε]
  have hpre_bnd := nuGap_flPrecond_le rPrev rTildePrev sPrev sTildePrev αPrev
    δ η δ η δ η δ η δ η δ η δ η (δs 0) (δs 1) (δs 2) (δs 3) (δs 4) (δs 5) (δs 6)
    (by norm_num [ε]) (by norm_num [ε]) hδ hδ hδ hδ hδ hδ hδ hδs
  have hunp_bnd := nuGap_flUnprecond_le rPrev sPrev αPrev δ η δ η δ η δ η δ η
    (δs 0) (δs 1) (δs 2) (δs 3) (δs 4) (δs 5) (by norm_num [ε]) (by norm_num [ε])
    hδ hδ hδ hδ hδ ⟨hδs.1, hδs.2.1, hδs.2.2.1, hδs.2.2.2.1, hδs.2.2.2.2.1, hδs.2.2.2.2.2.1⟩
  have hmu_bnd := muGap_flStep_le (flAxpySub rTildePrev αPrev sTildePrev δ η)
    pPrev sCurr βCurr δ η δ η δ η (by norm_num [ε]) hδ hδ hδ
  dsimp only at hpre_bnd hunp_bnd hmu_bnd
  have hrC0 : (flAxpySub rPrev αPrev sPrev δ η).ofLp 0 = 9 / 8 := by
    simp [flAxpySub_apply, rPrev, sPrev, αPrev, δ, η]; norm_num
  have hrC1 : (flAxpySub rPrev αPrev sPrev δ η).ofLp 1 = -(81 / 64) := by
    simp [flAxpySub_apply, rPrev, sPrev, αPrev, δ, η]; norm_num
  have hrtC0 : (flAxpySub rTildePrev αPrev sTildePrev δ η).ofLp 0 = 9 / 4 := by
    simp [flAxpySub_apply, rTildePrev, sTildePrev, αPrev, δ, η]; norm_num
  have hrtC1 : (flAxpySub rTildePrev αPrev sTildePrev δ η).ofLp 1 = -(81 / 32) := by
    simp [flAxpySub_apply, rTildePrev, sTildePrev, αPrev, δ, η]; norm_num
  have hpC0 : (flAxpy (flAxpySub rTildePrev αPrev sTildePrev δ η) βCurr pPrev δ η).ofLp 0 =
      243 / 64 := by
    rw [flAxpy_apply, FloatingPoint.flAdd_def, FloatingPoint.flMul_def, hrtC0]
    simp [pPrev, βCurr, δ, η]; norm_num
  have hpC1 : (flAxpy (flAxpySub rTildePrev αPrev sTildePrev δ η) βCurr pPrev δ η).ofLp 1 =
      -(405 / 256) := by
    rw [flAxpy_apply, FloatingPoint.flAdd_def, FloatingPoint.flMul_def, hrtC1]
    simp [pPrev, βCurr, δ, η]; norm_num
  refine ⟨?_, hpre_bnd, ?_, hunp_bnd, ?_, hmu_bnd⟩
  · rw [nuGap_def, flInner_fin_two, flInner_fin_two, flInner_fin_two, flInner_fin_two,
      flInner_fin_two, flNuPrimePrecond_def, hrtC0, hrtC1, hrC0, hrC1]
    simp [FloatingPoint.flSub_def, FloatingPoint.flMul_def, rPrev, rTildePrev, sPrev,
      sTildePrev, αPrev, δ, η, δs]; norm_num
  · rw [nuGap_def, flInner_fin_two, flInner_fin_two, flInner_fin_two, flInner_fin_two,
      flNuPrimeUnprecond_def, hrC0, hrC1]
    simp [FloatingPoint.flAdd_def, FloatingPoint.flSub_def, FloatingPoint.flMul_def,
      rPrev, sPrev, αPrev, δ, η, δs]; norm_num
  · rw [muGap_def, flInner_fin_two, flInner_fin_two, hpC0, hpC1, hrtC0, hrtC1]
    simp [sCurr, δ, η]; norm_num

end NonVacuity

end Papers.arxiv_2409_16796
