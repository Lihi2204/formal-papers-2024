module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.DDGScheme
public import Papers.arxiv_2402_08912.GaussLobatto
public import Papers.arxiv_2402_08912.GaussRadau

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.Algebra.Polynomial

/-!
# Upwind-Biased Projection, Composite Shishkin Interpolation, and Error Bounds

Formalizes Section 4.1 and Lemma 5 of Section 4.2 (`lines 483–636`) of `arXiv:2402.08912v1`:
the global Meng–Shu–Wu upwind-biased projection $P^{(\theta)} w$, its backward-recursive Legendre
construction, reduction to `gaussRadauProj` at $\theta = 1$, unique solvability for $\theta > 0$,
uniform $L^\infty$ stability and $L^\infty$ / $W^{1,\infty}$ / $W^{2,\infty}$ / $L^2$ Taylor error
bounds for $\frac{1}{2} < \theta \le 1$, and the composite Shishkin interpolant $\pi w$
(`compositeInterp`) with Remark 1 and global upwind-flux orthogonality.

## Main declarations

- `Papers.arxiv_2402_08912.IsUpwindBiasedProj`, `upwindBiasedCoeff`, `cellUpwindBiasedPoly`,
  `upwindBiasedProj`, `upwindBiasedProj_one`, `isUpwindBiasedProj_upwindBiasedProj`,
  `eq_upwindBiasedProj_of_isUpwindBiasedProj`, `existsUnique_isUpwindBiasedProj`.
- `Papers.arxiv_2402_08912.abs_upwindBiasedCoeff_le`, `upwindBiasedStabConst`,
  `abs_eval_cellUpwindBiasedPoly_le`, `upwindBiasedErrInfConst0`, `upwindBiasedErrInfConst1`,
  `upwindBiasedErrInfConst2`, `abs_sub_cellUpwindBiasedPoly_le`,
  `cellNorm_sub_upwindBiasedProj_le`, `abs_deriv_sub_cellUpwindBiasedPoly_le`,
  `abs_deriv_deriv_sub_cellUpwindBiasedPoly_le`, `not_uniform_bound_upwindBiasedProj_half`.
- `Papers.arxiv_2402_08912.cellCompositeInterpPoly`, `compositeInterp`,
  `leftLim_sub_compositeInterp_mid`, `rightLim_sub_compositeInterp_mid`,
  `nodeJump_sub_compositeInterp_mid`, `cellInner_compositeInterp_sub_eq_zero`,
  `upwindFlux_sub_compositeInterp_eq_zero`, `ddgEnergyNormSq_sub_compositeInterp`.

## Source correspondence

- Section 4.1 (`\label{eq:pi u}`, `\label{eq: C-1}`–`\label{eq: C-3}`, Remark 1 `\label{special}`,
  `\label{eq: Kk-11}`–`\label{eq: Kk-12}`, `lines 483–531`).
- Section 4.2, Lemma 5 (`\label{FFFFFFF}`, `lines 541–636`).

## Formalization Notes

- Lemma 5: unique solvability holds for all $\theta > 0$, whereas uniform
  $O(h^{k+1})$ / $O(h^{k+3/2})$ bounds require strict $\theta > \frac{1}{2}$ (`line 597`; the
  matrix displayed for $\mathbb{A}^{-1}$ at `lines 606–625` truncates the geometric series, and at
  $\theta = \frac{1}{2}$ the error grows as $O(N h^2)$, `not_uniform_bound_upwindBiasedProj_half`).
- Remark 1 (`\label{special}`, `\eqref{eq: Kk-11}`, `line 521`): $(w - \pi w)(x_{N/2}^-) = 0$ holds
  because $\pi w$ uses `P.coarseSubpartition`; on the full mesh, $(w - P^{(\theta)} w)(x_{N/2}^-)
  \ne 0$ in general for $\theta < 1$ (`leftLim_sub_upwindBiasedProj_mid_ne_zero`).
-/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial

/-! ### 1. Global Meng–Shu–Wu Upwind-Biased Projection (`\eqref{eq: C-1}`–`\eqref{eq: C-3}`) -/

private lemma fin_backward_induction {N : ℕ} (motive : Fin N → Prop)
    (step : ∀ j : Fin N, (∀ (hj : j.val + 1 < N), motive ⟨j.val + 1, hj⟩) → motive j)
    (j : Fin N) : motive j := by
  suffices ∀ d (i : Fin N), N - 1 - i.val = d → motive i from this _ j rfl
  intro d; induction d with
  | zero => intro i _; exact step i fun hi ↦ absurd hi (by have := i.isLt; omega)
  | succ _ ih => intro i _; exact step i fun hi ↦ ih ⟨i.val + 1, hi⟩ (by dsimp; omega)

private lemma integrableOn_poly_mul {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (j : Fin N)
    (p q : ℝ[X]) : IntegrableOn (fun x ↦ p.eval x * q.eval x) (P.cell j) :=
  ((p.continuous.mul q.continuous).continuousOn.integrableOn_compact
    (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)

private lemma leftLim_node_eq {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) {j : Fin (N + 1)} (hj : 0 < j.val) :
    leftLim w (P.node j) = w (P.node j) :=
  leftLim_eq_of_continuousOn_Icc (P.node_zero.symm.trans_lt (P.strictMono_node (Fin.lt_def.mpr hj)))
    (hw.mono (Set.Icc_subset_Icc_right (P.node_le_right j)))

private lemma rightLim_node_eq {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim w (P.node j) = w (P.node j) :=
  rightLim_eq_of_continuousOn_Icc ((P.strictMono_node (Fin.lt_def.mpr hj)).trans_eq P.node_last)
    (hw.mono (Set.Icc_subset_Icc_left (P.left_le_node j)))

private lemma leftLim_sub_of_traces {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {u v : ℝ → ℝ}
    (hu : HasCellTraces P u) (hv : HasCellTraces P v) {j : Fin (N + 1)} (hj : 0 < j.val) :
    leftLim (u - v) (P.node j) = leftLim u (P.node j) - leftLim v (P.node j) := by
  have hneg : -v = (-1 : ℝ) • v := by ext; simp
  rw [sub_eq_add_neg, hu.leftLim_add hv.neg hj, hneg, hv.leftLim_smul (-1 : ℝ) hj]; ring

private lemma rightLim_sub_of_traces {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {u v : ℝ → ℝ}
    (hu : HasCellTraces P u) (hv : HasCellTraces P v) {j : Fin (N + 1)} (hj : j.val < N) :
    rightLim (u - v) (P.node j) = rightLim u (P.node j) - rightLim v (P.node j) := by
  have hneg : -v = (-1 : ℝ) • v := by ext; simp
  rw [sub_eq_add_neg, hu.rightLim_add hv.neg hj, hneg, hv.rightLim_smul (-1 : ℝ) hj]; ring

private lemma upwindFlux_sub_of_traces {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (θ : ℝ)
    {u v : ℝ → ℝ} (hu : HasCellTraces P u) (hv : HasCellTraces P v) (j : Fin (N + 1)) :
    upwindFlux P θ (u - v) j = upwindFlux P θ u j - upwindFlux P θ v j := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), upwindFlux_zero, upwindFlux_zero, upwindFlux_zero, sub_zero]
  · by_cases hjN : j.val = N
    · have hl := leftLim_sub_of_traces P hu hv (j := Fin.last N) P.pos_N
      rw [P.node_last_eq] at hl
      rw [(Fin.ext hjN : j = Fin.last N), upwindFlux_last, upwindFlux_last, upwindFlux_last, hl]
    · have hp : 0 < j.val := by omega
      have hlt : j.val < N := by omega
      rw [upwindFlux_interior P θ _ hp hlt, upwindFlux_interior P θ _ hp hlt,
        upwindFlux_interior P θ _ hp hlt, upwindTrace_def, upwindTrace_def, upwindTrace_def,
        leftLim_sub_of_traces P hu hv hp, rightLim_sub_of_traces P hu hv hlt]; ring

section UpwindBiasedConstruction

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Variational predicate `IsUpwindBiasedProj` for `\eqref{eq: C-1}`–`\eqref{eq: C-3}`. -/
def IsUpwindBiasedProj (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (u : dgSpace P k) : Prop :=
  (∀ j : Fin N, ∀ v : ℝ[X], v.natDegree < k →
    cellInner P j u.1 (fun x ↦ v.eval x) = cellInner P j w (fun x ↦ v.eval x)) ∧
  (∀ j : Fin (N + 1), 0 < j.val → j.val < N → upwindTrace P θ u.1 j = upwindTrace P θ w j) ∧
  leftLim u.1 (P.node (Fin.last N)) = leftLim w (P.node (Fin.last N))
/-- Definitional unfolding of `IsUpwindBiasedProj`. -/
theorem isUpwindBiasedProj_def (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (u : dgSpace P k) :
    IsUpwindBiasedProj P k θ w u ↔
      (∀ j : Fin N, ∀ v : ℝ[X], v.natDegree < k →
        cellInner P j u.1 (fun x ↦ v.eval x) = cellInner P j w (fun x ↦ v.eval x)) ∧
      (∀ j : Fin (N + 1), 0 < j.val → j.val < N → upwindTrace P θ u.1 j = upwindTrace P θ w j) ∧
      leftLim u.1 (P.node (Fin.last N)) = leftLim w (P.node (Fin.last N)) := by rfl
@[simp, grind =] theorem isUpwindBiasedProj_iff (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (u : dgSpace P k) :
    IsUpwindBiasedProj P k θ w u ↔
      (∀ j : Fin N, ∀ v : ℝ[X], v.natDegree < k →
        cellInner P j u.1 (fun x ↦ v.eval x) = cellInner P j w (fun x ↦ v.eval x)) ∧
      (∀ j : Fin (N + 1), 0 < j.val → j.val < N → upwindTrace P θ u.1 j = upwindTrace P θ w j) ∧
      leftLim u.1 (P.node (Fin.last N)) = leftLim w (P.node (Fin.last N)) := by rfl

/-- Backward-recursive Legendre correction coefficient $c_{j, k}$ of $P^{(\theta)} w - P_h w$. -/
noncomputable def upwindBiasedCoeff (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) : ℝ :=
  if hj : j.val + 1 < N then
    let jNext : Fin N := ⟨j.val + 1, hj⟩
    ((1 - θ) / θ) * ((rightLim w (P.node jNext.castSucc) -
      (cellGaussRadauPoly P k w jNext).eval (P.node jNext.castSucc)) -
      (-1 : ℝ) ^ k * upwindBiasedCoeff k θ w jNext)
  else 0
termination_by N - 1 - j.val
decreasing_by omega
/-- Unfolded recursion equation for `upwindBiasedCoeff`. -/
theorem upwindBiasedCoeff_def (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    upwindBiasedCoeff P k θ w j =
      if hj : j.val + 1 < N then
        let jNext : Fin N := ⟨j.val + 1, hj⟩
        ((1 - θ) / θ) * ((rightLim w (P.node jNext.castSucc) -
          (cellGaussRadauPoly P k w jNext).eval (P.node jNext.castSucc)) -
          (-1 : ℝ) ^ k * upwindBiasedCoeff P k θ w jNext)
      else 0 := by rw [upwindBiasedCoeff]
/-- Non-terminal step (`j.val + 1 < N`) of `upwindBiasedCoeff`. -/
theorem upwindBiasedCoeff_of_lt (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) {j : Fin N} (hj : j.val + 1 < N) :
    upwindBiasedCoeff P k θ w j =
      ((1 - θ) / θ) * ((rightLim w (P.node (⟨j.val + 1, hj⟩ : Fin N).castSucc) -
        (cellGaussRadauPoly P k w ⟨j.val + 1, hj⟩).eval
          (P.node (⟨j.val + 1, hj⟩ : Fin N).castSucc)) -
        (-1 : ℝ) ^ k * upwindBiasedCoeff P k θ w ⟨j.val + 1, hj⟩) := by
  rw [upwindBiasedCoeff_def]; simp only [hj, ↓reduceDIte]
/-- Terminal value (`N ≤ j.val + 1`) of `upwindBiasedCoeff`. -/
theorem upwindBiasedCoeff_of_ge (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) {j : Fin N} (hj : N ≤ j.val + 1) :
    upwindBiasedCoeff P k θ w j = 0 := by
  rw [upwindBiasedCoeff_def]; simp only [show ¬ j.val + 1 < N by omega, ↓reduceDIte]
@[simp, grind =] theorem upwindBiasedCoeff_last (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) :
    upwindBiasedCoeff P k θ w ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩ = 0 :=
  upwindBiasedCoeff_of_ge P k θ w (by have := P.hN; simp; omega)

/-- Cellwise polynomial of the Meng–Shu–Wu upwind-biased projection $P^{(\theta)} w$ on cell `j`. -/
noncomputable def cellUpwindBiasedPoly (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) : ℝ[X] :=
  cellGaussRadauPoly P k w j +
    Polynomial.C (upwindBiasedCoeff P k θ w j) * (Polynomial.legendre k).comp (cellToRefPoly P j)
/-- Definitional unfolding of `cellUpwindBiasedPoly`. -/
theorem cellUpwindBiasedPoly_def (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    cellUpwindBiasedPoly P k θ w j = cellGaussRadauPoly P k w j +
      Polynomial.C (upwindBiasedCoeff P k θ w j) *
        (Polynomial.legendre k).comp (cellToRefPoly P j) := by rfl
/-- Pointwise evaluation formula for `cellUpwindBiasedPoly`. -/
theorem eval_cellUpwindBiasedPoly (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) (x : ℝ) :
    (cellUpwindBiasedPoly P k θ w j).eval x = (cellGaussRadauPoly P k w j).eval x +
      upwindBiasedCoeff P k θ w j * (Polynomial.legendre k).eval (cellAffineToRef P j x) := by
  rw [cellUpwindBiasedPoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, eval_cellToRefPoly]
private lemma natDegree_legendre_comp_le (k : ℕ) (j : Fin N) :
    ((Polynomial.legendre k).comp (cellToRefPoly P j)).natDegree ≤ k :=
  Polynomial.natDegree_comp_le.trans <| (Nat.mul_le_mul_right _ (Polynomial.natDegree_legendre k).le
    ).trans ((Nat.mul_le_mul_left _ (natDegree_cellToRefPoly_le P j)).trans (Nat.mul_one k).le)
/-- Natural-degree bound `(cellUpwindBiasedPoly P k θ w j).natDegree ≤ k`. -/
theorem natDegree_cellUpwindBiasedPoly_le (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    (cellUpwindBiasedPoly P k θ w j).natDegree ≤ k :=
  (Polynomial.natDegree_add_le _ _).trans <| max_le (natDegree_cellGaussRadauPoly_le P k w j)
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_legendre_comp_le P k j))
/-- Membership `cellUpwindBiasedPoly P k θ w j ∈ Polynomial.degreeLE ℝ k`. -/
theorem cellUpwindBiasedPoly_mem_degreeLE (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    cellUpwindBiasedPoly P k θ w j ∈ Polynomial.degreeLE ℝ k :=
  Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (natDegree_cellUpwindBiasedPoly_le P k θ w j))
@[simp, grind =] theorem eval_cellUpwindBiasedPoly_succ (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    (cellUpwindBiasedPoly P k θ w j).eval (P.node j.succ) =
      leftLim w (P.node j.succ) + upwindBiasedCoeff P k θ w j := by
  rw [eval_cellUpwindBiasedPoly, eval_cellGaussRadauPoly_succ, cellAffineToRef_succ,
    Polynomial.legendre_eval_one, mul_one]
@[simp, grind =] theorem eval_cellUpwindBiasedPoly_castSucc (k : ℕ) (θ : ℝ) (w : ℝ → ℝ)
    (j : Fin N) : (cellUpwindBiasedPoly P k θ w j).eval (P.node j.castSucc) =
      (cellGaussRadauPoly P k w j).eval (P.node j.castSucc) +
        (-1 : ℝ) ^ k * upwindBiasedCoeff P k θ w j := by
  rw [eval_cellUpwindBiasedPoly, cellAffineToRef_castSucc, Polynomial.legendre_eval_neg_one,
    mul_comm (upwindBiasedCoeff P k θ w j)]

/-- Global Meng–Shu–Wu upwind-biased projection `P^{(θ)} w : dgSpace P k`. -/
noncomputable def upwindBiasedProj (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) : dgSpace P k :=
  ⟨piecewisePoly P (cellUpwindBiasedPoly P k θ w),
    piecewisePoly_mem_dgSpace P (cellUpwindBiasedPoly_mem_degreeLE P k θ w)⟩
/-- Unfolded function-level definition of `upwindBiasedProj`. -/
theorem upwindBiasedProj_coe_def (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) :
    (upwindBiasedProj P k θ w : ℝ → ℝ) = piecewisePoly P (cellUpwindBiasedPoly P k θ w) := by rfl
@[simp, grind =] theorem dgCellPoly_upwindBiasedProj (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    dgCellPoly P (upwindBiasedProj P k θ w) j = cellUpwindBiasedPoly P k θ w j :=
  congr_fun (piecewisePoly_injective P (piecewisePoly_dgCellPoly P (upwindBiasedProj P k θ w))) j
/-- On `P.cell j`, `(upwindBiasedProj P k θ w).1` agrees with `cellUpwindBiasedPoly`. -/
theorem eqOn_upwindBiasedProj_cell (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    Set.EqOn (upwindBiasedProj P k θ w).1 (fun x ↦ (cellUpwindBiasedPoly P k θ w j).eval x)
      (P.cell j) := eqOn_piecewisePoly_cell P (cellUpwindBiasedPoly P k θ w) j
@[simp, grind =] theorem leftLim_upwindBiasedProj_succ (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    leftLim (upwindBiasedProj P k θ w).1 (P.node j.succ) =
      leftLim w (P.node j.succ) + upwindBiasedCoeff P k θ w j := by
  rw [upwindBiasedProj_coe_def, leftLim_piecewisePoly_succ, eval_cellUpwindBiasedPoly_succ]
@[simp, grind =] theorem rightLim_upwindBiasedProj_castSucc (k : ℕ) (θ : ℝ) (w : ℝ → ℝ)
    (j : Fin N) : rightLim (upwindBiasedProj P k θ w).1 (P.node j.castSucc) =
      (cellGaussRadauPoly P k w j).eval (P.node j.castSucc) +
        (-1 : ℝ) ^ k * upwindBiasedCoeff P k θ w j := by
  rw [upwindBiasedProj_coe_def, rightLim_piecewisePoly_castSucc, eval_cellUpwindBiasedPoly_castSucc]
/-- Terminal trace condition `\eqref{eq: C-3}`: `leftLim (P^{(θ)} w) (x_N) = leftLim w (x_N)`. -/
theorem leftLim_upwindBiasedProj_last (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) :
    leftLim (upwindBiasedProj P k θ w).1 (P.node (Fin.last N)) =
      leftLim w (P.node (Fin.last N)) := by
  let jLast : Fin N := ⟨N - 1, Nat.sub_lt P.hN Nat.zero_lt_one⟩
  rw [← (Fin.ext (Nat.sub_add_cancel P.hN) : jLast.succ = Fin.last N),
    leftLim_upwindBiasedProj_succ, upwindBiasedCoeff_last, add_zero]
@[simp, grind =] theorem upwindBiasedCoeff_one (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    upwindBiasedCoeff P k 1 w j = 0 := by rw [upwindBiasedCoeff_def]; split_ifs <;> simp
@[simp, grind =] theorem cellUpwindBiasedPoly_one (k : ℕ) (w : ℝ → ℝ) (j : Fin N) :
    cellUpwindBiasedPoly P k 1 w j = cellGaussRadauPoly P k w j := by
  simp [cellUpwindBiasedPoly_def]
/-- At `θ = 1` (`line 511`), `upwindBiasedProj P k 1 w` reduces to `gaussRadauProj P k w`. -/
@[simp, grind =] theorem upwindBiasedProj_one (k : ℕ) (w : ℝ → ℝ) :
    upwindBiasedProj P k 1 w = gaussRadauProj P k w := Subtype.ext <| by
  rw [upwindBiasedProj_coe_def, gaussRadauProj_coe_def]
  exact congrArg (piecewisePoly P) (funext (cellUpwindBiasedPoly_one P k w))

end UpwindBiasedConstruction

/-! ### 2. Lemma 5 Existence, Uniqueness, Linearity, and Polynomial Reproduction -/

section ExistenceUniquenessAndLinearity

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Single-cell orthogonality `\eqref{eq: C-1}` of `cellUpwindBiasedPoly` for any `θ : ℝ`. -/
theorem cellInner_cellUpwindBiasedPoly_eq (j : Fin N) {k : ℕ} (θ : ℝ) {w : ℝ → ℝ}
    (hw : IntegrableOn w (P.cell j)) {v : ℝ[X]} (hv : v.natDegree < k) :
    cellInner P j (fun x ↦ (cellUpwindBiasedPoly P k θ w j).eval x) (fun x ↦ v.eval x) =
      cellInner P j w (fun x ↦ v.eval x) := by
  let L : ℝ[X] := (Polynomial.legendre k).comp (cellToRefPoly P j)
  have h2 := integrableOn_poly_mul P j (Polynomial.C (upwindBiasedCoeff P k θ w j) * L) v
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at h2
  have hfun : (fun x ↦ (cellUpwindBiasedPoly P k θ w j).eval x) =
      (fun x ↦ (cellGaussRadauPoly P k w j).eval x) +
        fun x ↦ upwindBiasedCoeff P k θ w j * L.eval x := funext fun _ ↦ by
    rw [cellUpwindBiasedPoly_def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Pi.add_apply]
  rw [hfun, cellInner_add_left P j (integrableOn_poly_mul P j _ v) h2,
    cellInner_cellGaussRadauPoly_eq P j hw hv,
    show (fun x ↦ upwindBiasedCoeff P k θ w j * L.eval x) =
      upwindBiasedCoeff P k θ w j • fun x ↦ L.eval x from rfl,
    cellInner_smul_left, cellInner_legendre_comp_cellToRefPoly_eq_zero P j hv, mul_zero, add_zero]

/-- Interior upwind-trace exactness `\eqref{eq: C-2}` when `θ ≠ 0`. -/
theorem upwindTrace_upwindBiasedProj_interior {k : ℕ} {θ : ℝ} (hθ : θ ≠ 0) (w : ℝ → ℝ)
    {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) :
    upwindTrace P θ (upwindBiasedProj P k θ w).1 j = upwindTrace P θ w j := by
  let m : Fin N := ⟨j.val - 1, by omega⟩
  have hm_lt : m.val + 1 < N := by dsimp [m]; omega
  let mNext : Fin N := ⟨m.val + 1, hm_lt⟩
  have hm_cast : mNext.castSucc = j := Fin.ext (by dsimp [mNext, m]; omega)
  have hl : leftLim (upwindBiasedProj P k θ w).1 (P.node j) =
      leftLim w (P.node j) + upwindBiasedCoeff P k θ w m := by
    rw [← (Fin.ext (by dsimp [m]; omega) : m.succ = j), leftLim_upwindBiasedProj_succ]
  have hr : rightLim (upwindBiasedProj P k θ w).1 (P.node j) =
      (cellGaussRadauPoly P k w mNext).eval (P.node mNext.castSucc) +
        (-1 : ℝ) ^ k * upwindBiasedCoeff P k θ w mNext := by
    rw [← hm_cast, rightLim_upwindBiasedProj_castSucc]
  rw [upwindTrace_def, upwindTrace_def, hl, hr,
    show P.node j = P.node mNext.castSucc by rw [hm_cast],
    upwindBiasedCoeff_of_lt P k θ w hm_lt]; field_simp [hθ]; ring

/-- Lemma 5 (existence): `upwindBiasedProj` satisfies `IsUpwindBiasedProj` when `0 < θ`. -/
theorem isUpwindBiasedProj_upwindBiasedProj {k : ℕ} {θ : ℝ} (hθ : 0 < θ) {w : ℝ → ℝ}
    (hw : ∀ j : Fin N, IntegrableOn w (P.cell j)) :
    IsUpwindBiasedProj P k θ w (upwindBiasedProj P k θ w) :=
  ⟨fun j _ hv ↦ (cellInner_congr_eqOn P j (eqOn_upwindBiasedProj_cell P k θ w j)
      (Set.eqOn_refl _ _)).trans (cellInner_cellUpwindBiasedPoly_eq P j θ (hw j) hv),
    fun _ hj0 hjN ↦ upwindTrace_upwindBiasedProj_interior P hθ.ne' w hj0 hjN,
    leftLim_upwindBiasedProj_last P k θ w⟩

/-- Lemma 5 (uniqueness): for `0 < θ`, any two elements satisfying `IsUpwindBiasedProj` coincide. -/
theorem eq_of_isUpwindBiasedProj {k : ℕ} {θ : ℝ} (hθ : 0 < θ) {w : ℝ → ℝ} {u₁ u₂ : dgSpace P k}
    (hu₁ : IsUpwindBiasedProj P k θ w u₁) (hu₂ : IsUpwindBiasedProj P k θ w u₂) : u₁ = u₂ := by
  let q : Fin N → ℝ[X] := fun j ↦ dgCellPoly P u₁ j - dgCellPoly P u₂ j
  have hq_rep : ∀ j : Fin N, q j = Polynomial.C ((q j).eval (P.node j.succ)) *
      (Polynomial.legendre k).comp (cellToRefPoly P j) := fun j ↦ by
    refine eq_C_mul_legendre_comp_of_cellInner_eq_zero P j ((Polynomial.natDegree_sub_le _ _).trans
      (max_le (natDegree_dgCellPoly_le P u₁ j) (natDegree_dgCellPoly_le P u₂ j))) fun v hv ↦ ?_
    rw [show (fun x ↦ (q j).eval x) = (fun x ↦ (dgCellPoly P u₁ j).eval x) -
          fun x ↦ (dgCellPoly P u₂ j).eval x from funext fun _ ↦ Polynomial.eval_sub _ _ _,
      cellInner_sub_left P j (integrableOn_poly_mul P j _ v) (integrableOn_poly_mul P j _ v),
      ← cellInner_congr_eqOn P j (eqOn_dgCellPoly_cell P u₁ j) (Set.eqOn_refl _ _),
      ← cellInner_congr_eqOn P j (eqOn_dgCellPoly_cell P u₂ j) (Set.eqOn_refl _ _),
      hu₁.1 j v hv, hu₂.1 j v hv, sub_self]
  have hd_zero : ∀ j : Fin N, (q j).eval (P.node j.succ) = 0 :=
    fin_backward_induction (fun j ↦ (q j).eval (P.node j.succ) = 0) fun j ih ↦ by
      have hl : ∀ u : dgSpace P k, leftLim u.1 (P.node j.succ) =
          (dgCellPoly P u j).eval (P.node j.succ) := fun u ↦ by
        rw [← piecewisePoly_dgCellPoly P u, leftLim_piecewisePoly_succ]
      by_cases hj : j.val + 1 < N
      · let jNext : Fin N := ⟨j.val + 1, hj⟩
        have hqNext0 : q jNext = 0 := by rw [hq_rep jNext, ih hj, map_zero, zero_mul]
        have hr : ∀ u : dgSpace P k, rightLim u.1 (P.node j.succ) =
            (dgCellPoly P u jNext).eval (P.node j.succ) := fun u ↦ by
          rw [← (Fin.ext rfl : jNext.castSucc = j.succ), ← piecewisePoly_dgCellPoly P u,
            rightLim_piecewisePoly_castSucc]
        have hr_eq : rightLim u₁.1 (P.node j.succ) = rightLim u₂.1 (P.node j.succ) := by
          rw [hr u₁, hr u₂, ← sub_eq_zero, ← Polynomial.eval_sub]
          have hev : (q jNext).eval (P.node j.succ) = (0 : ℝ[X]).eval (P.node j.succ) :=
            congr_arg (Polynomial.eval (P.node j.succ)) hqNext0
          exact hev.trans Polynomial.eval_zero
        have htr := (hu₁.2.1 j.succ (Nat.succ_pos _) hj).trans
          (hu₂.2.1 j.succ (Nat.succ_pos _) hj).symm
        rw [upwindTrace_def, upwindTrace_def, hr_eq] at htr
        have hl_eq : leftLim u₁.1 (P.node j.succ) = leftLim u₂.1 (P.node j.succ) :=
          mul_left_cancel₀ hθ.ne' (by linarith)
        dsimp [q]; rw [Polynomial.eval_sub, ← hl u₁, ← hl u₂, hl_eq, sub_self]
      · dsimp [q]; rw [Polynomial.eval_sub, ← hl u₁, ← hl u₂,
          (Fin.ext (by have := j.isLt; simp; omega) : j.succ = Fin.last N),
          hu₁.2.2, hu₂.2.2, sub_self]
  refine (dgSpaceEquivPoly P k).injective ?_
  ext j : 1; apply Subtype.ext; change dgCellPoly P u₁ j = dgCellPoly P u₂ j
  have hqj : q j = 0 := by rw [hq_rep j, hd_zero j, map_zero, zero_mul]
  exact sub_eq_zero.mp hqj

/-- Characterization of `upwindBiasedProj` as the unique solution to `IsUpwindBiasedProj`. -/
theorem eq_upwindBiasedProj_of_isUpwindBiasedProj {k : ℕ} {θ : ℝ} (hθ : 0 < θ) {w : ℝ → ℝ}
    (hw : ∀ j : Fin N, IntegrableOn w (P.cell j)) {u : dgSpace P k}
    (hu : IsUpwindBiasedProj P k θ w u) : u = upwindBiasedProj P k θ w :=
  eq_of_isUpwindBiasedProj P hθ hu (isUpwindBiasedProj_upwindBiasedProj P hθ hw)
/-- Lemma 5: existence and uniqueness of `IsUpwindBiasedProj` for `0 < θ`. -/
theorem existsUnique_isUpwindBiasedProj (k : ℕ) {θ : ℝ} (hθ : 0 < θ) {w : ℝ → ℝ}
    (hw : ∀ j : Fin N, IntegrableOn w (P.cell j)) :
    ∃! u : dgSpace P k, IsUpwindBiasedProj P k θ w u :=
  ⟨upwindBiasedProj P k θ w, isUpwindBiasedProj_upwindBiasedProj P hθ hw,
    fun _ hu ↦ eq_upwindBiasedProj_of_isUpwindBiasedProj P hθ hw hu⟩

/-- Polynomial reproduction for `upwindBiasedCoeff`: vanishes on polynomials of degree `≤ k`. -/
theorem upwindBiasedCoeff_poly {k : ℕ} (θ : ℝ) {q : ℝ[X]} (hq : q.natDegree ≤ k) (j : Fin N) :
    upwindBiasedCoeff P k θ (fun x ↦ q.eval x) j = 0 :=
  fin_backward_induction (fun i ↦ upwindBiasedCoeff P k θ (fun x ↦ q.eval x) i = 0)
    (fun i ih ↦ by
      by_cases hi : i.val + 1 < N
      · rw [upwindBiasedCoeff_of_lt P k θ _ hi, ih hi, rightLim_eq_of_continuous q.continuous,
          cellGaussRadauPoly_poly P hq]; ring
      · exact upwindBiasedCoeff_of_ge P k θ _ (by omega)) j
/-- Exact polynomial reproduction of `cellUpwindBiasedPoly` for `q.natDegree ≤ k`. -/
theorem cellUpwindBiasedPoly_poly {k : ℕ} (θ : ℝ) {q : ℝ[X]} (hq : q.natDegree ≤ k) (j : Fin N) :
    cellUpwindBiasedPoly P k θ (fun x ↦ q.eval x) j = q := by
  rw [cellUpwindBiasedPoly_def, cellGaussRadauPoly_poly P hq, upwindBiasedCoeff_poly P θ hq,
    map_zero, zero_mul, add_zero]
/-- Exact polynomial reproduction of `upwindBiasedProj` for `q.natDegree ≤ k`. -/
theorem upwindBiasedProj_poly {k : ℕ} (θ : ℝ) {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    (upwindBiasedProj P k θ (fun x ↦ q.eval x) : ℝ → ℝ) = piecewisePoly P (fun _ ↦ q) :=
  congrArg (piecewisePoly P) (funext (cellUpwindBiasedPoly_poly P θ hq))
@[simp, grind =] theorem cellUpwindBiasedPoly_zero (k : ℕ) (θ : ℝ) (j : Fin N) :
    cellUpwindBiasedPoly P k θ 0 j = 0 := by
  simpa [Pi.zero_def] using cellUpwindBiasedPoly_poly P (k := k) θ (q := 0) (by simp) j
@[simp, grind =] theorem upwindBiasedProj_zero (k : ℕ) (θ : ℝ) : upwindBiasedProj P k θ 0 = 0 :=
  Subtype.ext <| by
    rw [upwindBiasedProj_coe_def,
      show cellUpwindBiasedPoly P k θ 0 = 0 from funext (cellUpwindBiasedPoly_zero P k θ),
      piecewisePoly_zero, Submodule.coe_zero]

/-- Additivity of `upwindBiasedCoeff` under `HasCellTraces`. -/
theorem upwindBiasedCoeff_add (k : ℕ) (θ : ℝ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) (j : Fin N) :
    upwindBiasedCoeff P k θ (u + v) j = upwindBiasedCoeff P k θ u j + upwindBiasedCoeff P k θ v j :=
  fin_backward_induction (fun i ↦ upwindBiasedCoeff P k θ (u + v) i =
      upwindBiasedCoeff P k θ u i + upwindBiasedCoeff P k θ v i) (fun i ih ↦ by
    by_cases hi : i.val + 1 < N
    · let iNext : Fin N := ⟨i.val + 1, hi⟩
      rw [upwindBiasedCoeff_of_lt P k θ (u + v) hi, upwindBiasedCoeff_of_lt P k θ u hi,
        upwindBiasedCoeff_of_lt P k θ v hi, ih hi, hu.rightLim_add hv (j := iNext.castSucc) hi,
        cellGaussRadauPoly_add P k hu hv iNext, Polynomial.eval_add]; ring
    · simp [upwindBiasedCoeff_of_ge P k θ _ (show N ≤ i.val + 1 by omega)]) j
/-- Scalar homogeneity of `upwindBiasedCoeff` under `HasCellTraces`. -/
theorem upwindBiasedCoeff_smul (k : ℕ) (θ c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u) (j : Fin N) :
    upwindBiasedCoeff P k θ (c • u) j = c * upwindBiasedCoeff P k θ u j :=
  fin_backward_induction (fun i ↦ upwindBiasedCoeff P k θ (c • u) i =
      c * upwindBiasedCoeff P k θ u i) (fun i ih ↦ by
    by_cases hi : i.val + 1 < N
    · let iNext : Fin N := ⟨i.val + 1, hi⟩
      rw [upwindBiasedCoeff_of_lt P k θ (c • u) hi, upwindBiasedCoeff_of_lt P k θ u hi, ih hi,
        hu.rightLim_smul c (j := iNext.castSucc) hi, cellGaussRadauPoly_smul P k c hu iNext,
        Polynomial.eval_smul, smul_eq_mul]; ring
    · simp [upwindBiasedCoeff_of_ge P k θ _ (show N ≤ i.val + 1 by omega)]) j
/-- Additivity of `cellUpwindBiasedPoly` under `HasCellTraces`. -/
theorem cellUpwindBiasedPoly_add (k : ℕ) (θ : ℝ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) (j : Fin N) : cellUpwindBiasedPoly P k θ (u + v) j =
      cellUpwindBiasedPoly P k θ u j + cellUpwindBiasedPoly P k θ v j := by
  rw [cellUpwindBiasedPoly_def, cellUpwindBiasedPoly_def, cellUpwindBiasedPoly_def,
    cellGaussRadauPoly_add P k hu hv j, upwindBiasedCoeff_add P k θ hu hv j, map_add]; ring
/-- Scalar homogeneity of `cellUpwindBiasedPoly` under `HasCellTraces`. -/
theorem cellUpwindBiasedPoly_smul (k : ℕ) (θ c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u)
    (j : Fin N) : cellUpwindBiasedPoly P k θ (c • u) j = c • cellUpwindBiasedPoly P k θ u j := by
  rw [cellUpwindBiasedPoly_def, cellUpwindBiasedPoly_def, cellGaussRadauPoly_smul P k c hu j,
    upwindBiasedCoeff_smul P k θ c hu j, smul_add, Polynomial.smul_eq_C_mul,
    Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]
/-- Subtraction linearity of `cellUpwindBiasedPoly` under `HasCellTraces`. -/
theorem cellUpwindBiasedPoly_sub (k : ℕ) (θ : ℝ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) (j : Fin N) : cellUpwindBiasedPoly P k θ (u - v) j =
      cellUpwindBiasedPoly P k θ u j - cellUpwindBiasedPoly P k θ v j := by
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by ext; simp,
    cellUpwindBiasedPoly_add P k θ hu (hv.smul (-1 : ℝ)) j,
    cellUpwindBiasedPoly_smul P k θ (-1 : ℝ) hv j, neg_one_smul, ← sub_eq_add_neg]
/-- Additivity of `upwindBiasedProj` under `HasCellTraces`. -/
theorem upwindBiasedProj_add (k : ℕ) (θ : ℝ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) :
    upwindBiasedProj P k θ (u + v) = upwindBiasedProj P k θ u + upwindBiasedProj P k θ v :=
  Subtype.ext <| by
    rw [Submodule.coe_add, upwindBiasedProj_coe_def, upwindBiasedProj_coe_def,
      upwindBiasedProj_coe_def, ← piecewisePoly_add]
    exact congrArg (piecewisePoly P) (funext (cellUpwindBiasedPoly_add P k θ hu hv))
/-- Scalar homogeneity of `upwindBiasedProj` under `HasCellTraces`. -/
theorem upwindBiasedProj_smul (k : ℕ) (θ c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u) :
    upwindBiasedProj P k θ (c • u) = c • upwindBiasedProj P k θ u :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, upwindBiasedProj_coe_def, upwindBiasedProj_coe_def,
      ← piecewisePoly_smul]
    exact congrArg (piecewisePoly P) (funext (cellUpwindBiasedPoly_smul P k θ c hu))
/-- Subtraction linearity of `upwindBiasedProj` under `HasCellTraces`. -/
theorem upwindBiasedProj_sub (k : ℕ) (θ : ℝ) {u v : ℝ → ℝ} (hu : HasCellTraces P u)
    (hv : HasCellTraces P v) :
    upwindBiasedProj P k θ (u - v) = upwindBiasedProj P k θ u - upwindBiasedProj P k θ v :=
  Subtype.ext <| by
    rw [Submodule.coe_sub, upwindBiasedProj_coe_def, upwindBiasedProj_coe_def,
      upwindBiasedProj_coe_def, ← piecewisePoly_sub]
    exact congrArg (piecewisePoly P) (funext (cellUpwindBiasedPoly_sub P k θ hu hv))

end ExistenceUniquenessAndLinearity

/-! ### 3. Stability, Lemma 5 Taylor Error Bounds (`1 / 2 < θ ≤ 1`), and `θ = 1 / 2` Sharpness -/

section StabilityAndLemma5

/-- Explicit mesh-independent $L^\infty$ stability constant for `upwindBiasedProj`. -/
noncomputable def upwindBiasedStabConst (k : ℕ) (θ : ℝ) : ℝ :=
  gaussRadauStabConst k + ((1 - θ) / (2 * θ - 1)) * (1 + gaussRadauStabConst k)
/-- Definitional unfolding of `upwindBiasedStabConst`. -/
theorem upwindBiasedStabConst_def (k : ℕ) (θ : ℝ) : upwindBiasedStabConst k θ =
    gaussRadauStabConst k + ((1 - θ) / (2 * θ - 1)) * (1 + gaussRadauStabConst k) := by rfl
/-- Strict positivity `0 < upwindBiasedStabConst k θ` for `1 / 2 < θ ≤ 1`. -/
theorem upwindBiasedStabConst_pos (k : ℕ) {θ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) :
    0 < upwindBiasedStabConst k θ := by
  rw [upwindBiasedStabConst_def]
  have := div_nonneg (show 0 ≤ 1 - θ by linarith) (show 0 ≤ 2 * θ - 1 by linarith)
  have := gaussRadauStabConst_pos k; nlinarith
/-- Explicit constant $C_0(k, \theta)$ in Lemma 5 (`\eqref{eq: interpolation-theory}`). -/
noncomputable def upwindBiasedErrInfConst0 (k : ℕ) (θ : ℝ) : ℝ :=
  (1 + (1 - θ) / (2 * θ - 1)) * gaussRadauErrInfConst0 k
/-- Definitional unfolding of `upwindBiasedErrInfConst0`. -/
theorem upwindBiasedErrInfConst0_def (k : ℕ) (θ : ℝ) :
    upwindBiasedErrInfConst0 k θ = (1 + (1 - θ) / (2 * θ - 1)) * gaussRadauErrInfConst0 k := by rfl
/-- Strict positivity `0 < upwindBiasedErrInfConst0 k θ` for `1 / 2 < θ ≤ 1`. -/
theorem upwindBiasedErrInfConst0_pos (k : ℕ) {θ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) :
    0 < upwindBiasedErrInfConst0 k θ := by
  rw [upwindBiasedErrInfConst0_def]
  have := div_nonneg (show 0 ≤ 1 - θ by linarith) (show 0 ≤ 2 * θ - 1 by linarith)
  exact mul_pos (by linarith) (gaussRadauErrInfConst0_pos k)
/-- Explicit first-derivative error constant $C_1(k, \theta)$ for `cellUpwindBiasedPoly`. -/
noncomputable def upwindBiasedErrInfConst1 (k : ℕ) (θ : ℝ) : ℝ :=
  gaussRadauErrInfConst1 k + 2 * (k : ℝ) ^ 2 * ((1 - θ) / (2 * θ - 1)) * gaussRadauErrInfConst0 k
/-- Definitional unfolding of `upwindBiasedErrInfConst1`. -/
theorem upwindBiasedErrInfConst1_def (k : ℕ) (θ : ℝ) : upwindBiasedErrInfConst1 k θ =
    gaussRadauErrInfConst1 k +
      2 * (k : ℝ) ^ 2 * ((1 - θ) / (2 * θ - 1)) * gaussRadauErrInfConst0 k := by rfl
/-- Strict positivity `0 < upwindBiasedErrInfConst1 k θ` for `1 / 2 < θ ≤ 1`. -/
theorem upwindBiasedErrInfConst1_pos (k : ℕ) {θ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) :
    0 < upwindBiasedErrInfConst1 k θ := by
  rw [upwindBiasedErrInfConst1_def]
  have := div_nonneg (show 0 ≤ 1 - θ by linarith) (show 0 ≤ 2 * θ - 1 by linarith)
  have := (gaussRadauErrInfConst0_pos k).le
  exact add_pos_of_pos_of_nonneg (gaussRadauErrInfConst1_pos k) (by positivity)
/-- Explicit second-derivative error constant $C_2(k, \theta)$ for `cellUpwindBiasedPoly`. -/
noncomputable def upwindBiasedErrInfConst2 (k : ℕ) (θ : ℝ) : ℝ :=
  gaussRadauErrInfConst2 k + 4 * (k : ℝ) ^ 4 * ((1 - θ) / (2 * θ - 1)) * gaussRadauErrInfConst0 k
/-- Definitional unfolding of `upwindBiasedErrInfConst2`. -/
theorem upwindBiasedErrInfConst2_def (k : ℕ) (θ : ℝ) : upwindBiasedErrInfConst2 k θ =
    gaussRadauErrInfConst2 k +
      4 * (k : ℝ) ^ 4 * ((1 - θ) / (2 * θ - 1)) * gaussRadauErrInfConst0 k := by rfl
/-- Strict positivity `0 < upwindBiasedErrInfConst2 k θ` for `1 / 2 < θ ≤ 1`. -/
theorem upwindBiasedErrInfConst2_pos (k : ℕ) {θ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) :
    0 < upwindBiasedErrInfConst2 k θ := by
  rw [upwindBiasedErrInfConst2_def]
  have := div_nonneg (show 0 ≤ 1 - θ by linarith) (show 0 ≤ 2 * θ - 1 by linarith)
  have := (gaussRadauErrInfConst0_pos k).le
  exact add_pos_of_pos_of_nonneg (gaussRadauErrInfConst2_pos k) (by positivity)

section PartitionBounds

private lemma bound_nonneg_of_Icc {a b : ℝ} {N : ℕ} (P : Partition1D a b N) {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y ∈ Set.Icc a b, |f y| ≤ M) : 0 ≤ M :=
  (abs_nonneg _).trans (hM _ (P.node_mem_Icc 0))

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Uniform geometric-series bound on `upwindBiasedCoeff` for `1 / 2 < θ ≤ 1`. -/
theorem abs_upwindBiasedCoeff_le {k : ℕ} {θ B : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) (hB : 0 ≤ B)
    {w : ℝ → ℝ} (hη : ∀ (m : ℕ) (hm : m + 1 < N),
      |rightLim w (P.node (⟨m + 1, hm⟩ : Fin N).castSucc) -
        (cellGaussRadauPoly P k w ⟨m + 1, hm⟩).eval
          (P.node (⟨m + 1, hm⟩ : Fin N).castSucc)| ≤ B)
    (j : Fin N) : |upwindBiasedCoeff P k θ w j| ≤ ((1 - θ) / (2 * θ - 1)) * B := by
  have h2θ : 0 < 2 * θ - 1 := by linarith
  have hθ_pos : 0 < θ := by linarith
  have h1θ : 0 ≤ 1 - θ := by linarith
  refine fin_backward_induction (fun i ↦ |upwindBiasedCoeff P k θ w i| ≤
    ((1 - θ) / (2 * θ - 1)) * B) (fun i ih ↦ ?_) j
  by_cases hi : i.val + 1 < N
  · rw [upwindBiasedCoeff_of_lt P k θ w hi, abs_mul, abs_of_nonneg (div_nonneg h1θ hθ_pos.le)]
    have hstep : |rightLim w (P.node (⟨i.val + 1, hi⟩ : Fin N).castSucc) -
          (cellGaussRadauPoly P k w ⟨i.val + 1, hi⟩).eval
            (P.node (⟨i.val + 1, hi⟩ : Fin N).castSucc) -
          (-1 : ℝ) ^ k * upwindBiasedCoeff P k θ w ⟨i.val + 1, hi⟩| ≤
        B + ((1 - θ) / (2 * θ - 1)) * B := by
      refine (abs_sub _ _).trans (add_le_add (hη i.val hi) ?_)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact ih hi
    have h1 : 1 + (1 - θ) / (2 * θ - 1) = θ / (2 * θ - 1) := by
      rw [one_add_div h2θ.ne']; congr 1; ring
    refine (mul_le_mul_of_nonneg_left hstep (div_nonneg h1θ hθ_pos.le)).trans_eq ?_
    calc (1 - θ) / θ * (B + (1 - θ) / (2 * θ - 1) * B)
      _ = (1 - θ) / θ * ((1 + (1 - θ) / (2 * θ - 1)) * B) := by ring
      _ = (1 - θ) / θ * θ / (2 * θ - 1) * B := by rw [h1]; ring
      _ = (1 - θ) / (2 * θ - 1) * B := by rw [div_mul_cancel₀ _ hθ_pos.ne']
  · rw [upwindBiasedCoeff_of_ge P k θ w (by omega), abs_zero]
    exact mul_nonneg (div_nonneg h1θ h2θ.le) hB

/-- Mesh-independent $L^\infty$ stability of `cellUpwindBiasedPoly` on `[a, b]` (`1/2 < θ ≤ 1`). -/
theorem abs_eval_cellUpwindBiasedPoly_le {k : ℕ} {θ M₀ : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {w : ℝ → ℝ} (hw_c : ContinuousOn w (Set.Icc a b))
    (hw_bd : ∀ x ∈ Set.Icc a b, |w x| ≤ M₀) (j : Fin N) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |(cellUpwindBiasedPoly P k θ w j).eval x| ≤ upwindBiasedStabConst k θ * M₀ := by
  have hM₀ := bound_nonneg_of_Icc P hw_bd; have hc_pos := gaussRadauStabConst_pos k
  have : 0 ≤ (1 - θ) / (2 * θ - 1) := div_nonneg (by linarith) (by linarith)
  have hcell_bd : ∀ i : Fin N, ∀ y ∈ P.closedCell i,
      |(cellGaussRadauPoly P k w i).eval y| ≤ gaussRadauStabConst k * M₀ := fun i _ hy ↦
    abs_eval_cellGaussRadauPoly_le P i (hw_c.mono (P.closedCell_subset_Icc i))
      (fun z hz ↦ hw_bd z (P.closedCell_subset_Icc i hz)) hy
  have hcoeff : |upwindBiasedCoeff P k θ w j| ≤
      ((1 - θ) / (2 * θ - 1)) * ((1 + gaussRadauStabConst k) * M₀) := by
    refine abs_upwindBiasedCoeff_le P hθ₁ hθ₂ (by positivity) (fun m hm ↦ ?_) j
    let mNext : Fin N := ⟨m + 1, hm⟩
    rw [rightLim_node_eq P hw_c (j := mNext.castSucc) hm]
    exact ((abs_sub _ _).trans (add_le_add
      (hw_bd _ (P.closedCell_subset_Icc mNext (P.left_mem_closedCell mNext)))
      (hcell_bd mNext _ (P.left_mem_closedCell mNext)))).trans_eq (by ring)
  have h2 : |upwindBiasedCoeff P k θ w j *
        (Polynomial.legendre k).eval (cellAffineToRef P j x)| ≤
      ((1 - θ) / (2 * θ - 1)) * ((1 + gaussRadauStabConst k) * M₀) := by
    rw [abs_mul]
    exact (mul_le_mul hcoeff
      (Polynomial.abs_legendre_eval_le_one k (cellAffineToRef_mem_Icc P j hx))
      (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
  rw [eval_cellUpwindBiasedPoly, upwindBiasedStabConst_def]
  exact ((abs_add_le _ _).trans (add_le_add (hcell_bd j x hx) h2)).trans_eq (by ring)

private lemma abs_eval_corrPoly_le (k : ℕ) {θ M : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M) (j : Fin N)
    {y : ℝ} (hy : y ∈ P.closedCell j) :
    |(Polynomial.C (upwindBiasedCoeff P k θ w j) *
        (Polynomial.legendre k).comp (cellToRefPoly P j)).eval y| ≤
      ((1 - θ) / (2 * θ - 1)) * (gaussRadauErrInfConst0 k * (P.maxStep) ^ (k + 1) * M) := by
  have hM_nn := bound_nonneg_of_Icc P hM
  have hc0 := (gaussRadauErrInfConst0_pos k).le; have := P.maxStep_nonneg
  have : 0 ≤ (1 - θ) / (2 * θ - 1) := div_nonneg (by linarith) (by linarith)
  have hcoeff : |upwindBiasedCoeff P k θ w j| ≤
      ((1 - θ) / (2 * θ - 1)) * (gaussRadauErrInfConst0 k * (P.maxStep) ^ (k + 1) * M) := by
    refine abs_upwindBiasedCoeff_le P hθ₁ hθ₂ (by positivity) (fun m hm ↦ ?_) j
    let mNext : Fin N := ⟨m + 1, hm⟩
    rw [rightLim_eq_of_continuous hw.continuous]
    exact (abs_sub_cellGaussRadauPoly_le P k mNext hw
      (fun z hz ↦ hM z (P.closedCell_subset_Icc mNext hz)) (P.left_mem_closedCell mNext)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (P.cellLen_pos mNext).le (P.cellLen_le_maxStep mNext) _) hc0) hM_nn)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, eval_cellToRefPoly, abs_mul]
  exact (mul_le_mul hcoeff (Polynomial.abs_legendre_eval_le_one k (cellAffineToRef_mem_Icc P j hy))
    (abs_nonneg _) (by positivity)).trans_eq (mul_one _)

/-- Lemma 5 (`\eqref{eq: interpolation-theory}`): cellwise $L^\infty$ Taylor error bound. -/
theorem abs_sub_cellUpwindBiasedPoly_le (k : ℕ) {θ M : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M)
    (j : Fin N) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |w x - (cellUpwindBiasedPoly P k θ w j).eval x| ≤
      upwindBiasedErrInfConst0 k θ * (P.maxStep) ^ (k + 1) * M := by
  have hgr := (abs_sub_cellGaussRadauPoly_le P k j hw
    (fun y hy ↦ hM y (P.closedCell_subset_Icc j hy)) hx).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (P.cellLen_pos j).le (P.cellLen_le_maxStep j) _)
      (gaussRadauErrInfConst0_pos k).le) (bound_nonneg_of_Icc P hM)
  rw [show w x - (cellUpwindBiasedPoly P k θ w j).eval x =
      (w x - (cellGaussRadauPoly P k w j).eval x) -
        (Polynomial.C (upwindBiasedCoeff P k θ w j) *
          (Polynomial.legendre k).comp (cellToRefPoly P j)).eval x by
    rw [cellUpwindBiasedPoly_def, Polynomial.eval_add]; ring, upwindBiasedErrInfConst0_def]
  exact ((abs_sub _ _).trans
    (add_le_add hgr (abs_eval_corrPoly_le P k hθ₁ hθ₂ hw hM j hx))).trans_eq (by ring)

/-- Tighter cellwise $L^2$ error bound with local factor `√(P.cellLen j)`. -/
theorem cellNorm_sub_upwindBiasedProj_le_sqrt_cellLen (k : ℕ) {θ M : ℝ} (hθ₁ : 1 / 2 < θ)
    (hθ₂ : θ ≤ 1) {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M) (j : Fin N) :
    cellNorm P j (w - (upwindBiasedProj P k θ w).1) ≤
      upwindBiasedErrInfConst0 k θ * Real.sqrt (P.cellLen j) * (P.maxStep) ^ (k + 1) * M := by
  have hh_pos := P.cellLen_pos j; have := P.maxStep_nonneg
  have := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le; have := bound_nonneg_of_Icc P hM
  have hint_sq : IntegrableOn
      (fun x ↦ (w x - (cellUpwindBiasedPoly P k θ w j).eval x) ^ 2) (P.cell j) :=
    (((hw.continuous.sub (cellUpwindBiasedPoly P k θ w j).continuous).pow 2
      ).continuousOn.integrableOn_compact (P.isCompact_closedCell j)).mono_set
      (P.cell_subset_closedCell j)
  rw [cellNorm_congr_eqOn P j (v := fun x ↦ w x - (cellUpwindBiasedPoly P k θ w j).eval x)
      fun x hx ↦ by dsimp only [Pi.sub_apply]; rw [eqOn_upwindBiasedProj_cell P k θ w j hx],
    cellNorm_def]
  refine (Real.sqrt_le_sqrt (cellNormSq_le_cellLen_mul_sq P j hint_sq fun x hx ↦
    abs_sub_cellUpwindBiasedPoly_le P k hθ₁ hθ₂ hw hM j
      (P.cell_subset_closedCell j hx))).trans_eq ?_
  rw [Real.sqrt_mul hh_pos.le, Real.sqrt_sq (by positivity)]; ring

/-- Lemma 5 (`\eqref{eq:interpolation-theory-1}`): cellwise $L^2$ error bound (`1/2 < θ ≤ 1`). -/
theorem cellNorm_sub_upwindBiasedProj_le (k : ℕ) {θ M : ℝ} (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1)
    {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M) (j : Fin N) :
    cellNorm P j (w - (upwindBiasedProj P k θ w).1) ≤
      upwindBiasedErrInfConst0 k θ * (P.maxStep) ^ ((k : ℝ) + 3 / 2) * M := by
  have hmax_pos := P.maxStep_pos; have hc0 := (upwindBiasedErrInfConst0_pos k hθ₁ hθ₂).le
  have hrpow : Real.sqrt P.maxStep * (P.maxStep) ^ (k + 1) = (P.maxStep) ^ ((k : ℝ) + 3 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast P.maxStep (k + 1), ← Real.rpow_add hmax_pos]
    congr 1; push_cast; ring
  exact (cellNorm_sub_upwindBiasedProj_le_sqrt_cellLen P k hθ₁ hθ₂ hw hM j).trans <|
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (P.cellLen_le_maxStep j)) hc0)
      (by positivity)) (bound_nonneg_of_Icc P hM)).trans_eq
      (by rw [mul_assoc (upwindBiasedErrInfConst0 k θ), hrpow])

/-- Cellwise first-derivative error bound (`1 ≤ k`, `1 / 2 < θ ≤ 1`). -/
theorem abs_deriv_sub_cellUpwindBiasedPoly_le {k : ℕ} (hk : 1 ≤ k) {θ M : ℝ}
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M)
    (j : Fin N) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv w x - (cellUpwindBiasedPoly P k θ w j).derivative.eval x| ≤
      upwindBiasedErrInfConst1 k θ * ((P.maxStep) ^ (k + 1) / P.cellLen j) * M := by
  have hh_pos := P.cellLen_pos j
  set E : ℝ[X] := Polynomial.C (upwindBiasedCoeff P k θ w j) *
    (Polynomial.legendre k).comp (cellToRefPoly P j)
  have hE_d1 := abs_eval_derivative_le_cell P j
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_legendre_comp_le P k j))
    (fun _ hy ↦ abs_eval_corrPoly_le P k hθ₁ hθ₂ hw hM j hy) hx
  have hstep_le : (P.cellLen j) ^ k ≤ (P.maxStep) ^ (k + 1) / P.cellLen j := by
    rw [le_div_iff₀ hh_pos, ← pow_succ]
    exact pow_le_pow_left₀ hh_pos.le (P.cellLen_le_maxStep j) (k + 1)
  have hgr_d1 := (abs_deriv_sub_cellGaussRadauPoly_le P hk j hw
    (fun y hy ↦ hM y (P.closedCell_subset_Icc j hy)) hx).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_le
      (gaussRadauErrInfConst1_pos k).le) (bound_nonneg_of_Icc P hM))
  rw [show deriv w x - (cellUpwindBiasedPoly P k θ w j).derivative.eval x =
      (deriv w x - (cellGaussRadauPoly P k w j).derivative.eval x) - E.derivative.eval x by
    rw [cellUpwindBiasedPoly_def, Polynomial.derivative_add, Polynomial.eval_add]; dsimp [E]; ring,
    upwindBiasedErrInfConst1_def]
  refine ((abs_sub _ _).trans (add_le_add hgr_d1 hE_d1)).trans_eq ?_; field_simp [hh_pos.ne']

/-- Uniform-step specialization (`P.cellLen j = P.maxStep`) of first-derivative error bound. -/
theorem abs_deriv_sub_cellUpwindBiasedPoly_le_of_uniform {k : ℕ} (hk : 1 ≤ k) {θ M : ℝ}
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M)
    (j : Fin N) (hunif : P.cellLen j = P.maxStep) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv w x - (cellUpwindBiasedPoly P k θ w j).derivative.eval x| ≤
      upwindBiasedErrInfConst1 k θ * (P.cellLen j) ^ k * M := by
  refine (abs_deriv_sub_cellUpwindBiasedPoly_le P hk hθ₁ hθ₂ hw hM j hx).trans_eq ?_
  rw [← hunif, pow_succ, mul_div_cancel_right₀ _ (P.cellLen_pos j).ne']

/-- Cellwise second-derivative error bound (`1 ≤ k`, `1 / 2 < θ ≤ 1`). -/
theorem abs_deriv_deriv_sub_cellUpwindBiasedPoly_le {k : ℕ} (hk : 1 ≤ k) {θ M : ℝ}
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M)
    (j : Fin N) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv (deriv w) x - (cellUpwindBiasedPoly P k θ w j).derivative.derivative.eval x| ≤
      upwindBiasedErrInfConst2 k θ * ((P.maxStep) ^ (k + 1) / (P.cellLen j) ^ 2) * M := by
  have hh_pos := P.cellLen_pos j; have hM_nn := bound_nonneg_of_Icc P hM
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hd2_zero : (cellUpwindBiasedPoly P 1 θ w j).derivative.derivative = 0 := by
      have hdeg1 : (cellUpwindBiasedPoly P 1 θ w j).derivative.natDegree = 0 :=
        Nat.eq_zero_of_le_zero <| (Polynomial.natDegree_derivative_le _).trans
          (Nat.sub_le_sub_right (natDegree_cellUpwindBiasedPoly_le P 1 θ w j) 1)
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg1, Polynomial.derivative_C]
    have h1_le_c2 : 1 ≤ upwindBiasedErrInfConst2 1 θ := by
      rw [upwindBiasedErrInfConst2_def, gaussRadauErrInfConst2_def]
      have : 0 ≤ (1 - θ) / (2 * θ - 1) := div_nonneg (by linarith) (by linarith)
      have := (gaussRadauErrInfConst0_pos 1).le
      have hnn : 0 ≤ 4 * (1 : ℝ) ^ 4 * gaussRadauErrInfConst0 1 +
          4 * (1 : ℝ) ^ 4 * ((1 - θ) / (2 * θ - 1)) * gaussRadauErrInfConst0 1 := by positivity
      norm_num at hnn ⊢; linarith
    have h1_le_step : 1 ≤ (P.maxStep) ^ 2 / (P.cellLen j) ^ 2 :=
      (one_le_div (sq_pos_of_pos hh_pos)).mpr
        (pow_le_pow_left₀ hh_pos.le (P.cellLen_le_maxStep j) 2)
    rw [hd2_zero, Polynomial.eval_zero, sub_zero, show deriv (deriv w) x = iteratedDeriv 2 w x by
      rw [iteratedDeriv_succ, iteratedDeriv_one]]
    exact (hM x (P.closedCell_subset_Icc j hx)).trans <|
      le_mul_of_one_le_left hM_nn (one_le_mul_of_one_le_of_one_le h1_le_c2 h1_le_step)
  · set E : ℝ[X] := Polynomial.C (upwindBiasedCoeff P k θ w j) *
      (Polynomial.legendre k).comp (cellToRefPoly P j)
    have hE_deg : E.natDegree ≤ k :=
      (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_legendre_comp_le P k j)
    have hE_d2 := abs_eval_derivative_le_cell P j
      ((Polynomial.natDegree_derivative_le E).trans ((Nat.sub_le _ _).trans hE_deg))
      (fun _ hy ↦ abs_eval_derivative_le_cell P j hE_deg
        (fun _ hz ↦ abs_eval_corrPoly_le P k hθ₁ hθ₂ hw hM j hz) hy) hx
    have hstep_le : (P.cellLen j) ^ (k - 1) ≤ (P.maxStep) ^ (k + 1) / (P.cellLen j) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hh_pos), ← pow_add, show k - 1 + 2 = k + 1 by omega]
      exact pow_le_pow_left₀ hh_pos.le (P.cellLen_le_maxStep j) (k + 1)
    have hgr_d2 := (abs_deriv_deriv_sub_cellGaussRadauPoly_le P hk2 j hw
      (fun y hy ↦ hM y (P.closedCell_subset_Icc j hy)) hx).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep_le
        (gaussRadauErrInfConst2_pos k).le) hM_nn)
    rw [show deriv (deriv w) x - (cellUpwindBiasedPoly P k θ w j).derivative.derivative.eval x =
        (deriv (deriv w) x - (cellGaussRadauPoly P k w j).derivative.derivative.eval x) -
          E.derivative.derivative.eval x by
      rw [cellUpwindBiasedPoly_def, Polynomial.derivative_add, Polynomial.derivative_add,
        Polynomial.eval_add]; dsimp [E]; ring, upwindBiasedErrInfConst2_def]
    refine ((abs_sub _ _).trans (add_le_add hgr_d2 hE_d2)).trans_eq ?_
    field_simp [hh_pos.ne']; ring

/-- `max`-form corollary of `abs_deriv_deriv_sub_cellUpwindBiasedPoly_le`. -/
theorem abs_deriv_deriv_sub_cellUpwindBiasedPoly_le_max {k : ℕ} (hk : 1 ≤ k) {θ M : ℝ}
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M)
    (j : Fin N) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv (deriv w) x - (cellUpwindBiasedPoly P k θ w j).derivative.derivative.eval x| ≤
      upwindBiasedErrInfConst2 k θ *
        max ((P.maxStep) ^ (k + 1) / (P.cellLen j) ^ 2) ((P.cellLen j) ^ (k - 1)) * M :=
  (abs_deriv_deriv_sub_cellUpwindBiasedPoly_le P hk hθ₁ hθ₂ hw hM j hx).trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (upwindBiasedErrInfConst2_pos k hθ₁ hθ₂).le) (bound_nonneg_of_Icc P hM)

/-- Uniform-step specialization (`P.cellLen j = P.maxStep`) of second-derivative error bound. -/
theorem abs_deriv_deriv_sub_cellUpwindBiasedPoly_le_of_uniform {k : ℕ} (hk : 1 ≤ k) {θ M : ℝ}
    (hθ₁ : 1 / 2 < θ) (hθ₂ : θ ≤ 1) {w : ℝ → ℝ} (hw : ContDiff ℝ (k + 1 : ℕ) w)
    (hM : ∀ y ∈ Set.Icc a b, |iteratedDeriv (k + 1) w y| ≤ M)
    (j : Fin N) (hunif : P.cellLen j = P.maxStep) {x : ℝ} (hx : x ∈ P.closedCell j) :
    |deriv (deriv w) x - (cellUpwindBiasedPoly P k θ w j).derivative.derivative.eval x| ≤
      upwindBiasedErrInfConst2 k θ * (P.cellLen j) ^ (k - 1) * M := by
  refine (abs_deriv_deriv_sub_cellUpwindBiasedPoly_le P hk hθ₁ hθ₂ hw hM j hx).trans_eq ?_
  rw [← hunif, show (P.cellLen j) ^ (k + 1) = (P.cellLen j) ^ (k - 1) * (P.cellLen j) ^ 2 by
    rw [← pow_add, show k - 1 + 2 = k + 1 by omega],
    mul_div_cancel_right₀ _ (sq_pos_of_pos (P.cellLen_pos j)).ne']

end PartitionBounds

/-- Uniform $N$-cell partition of $[0, 1]$ with nodes $x_i = i / N$. -/
noncomputable def uniformUnitPartition (N : ℕ) (hN : 1 ≤ N) : Partition1D 0 1 N where
  hN := hN
  node i := (i.val : ℝ) / (N : ℝ)
  node_zero := by simp
  node_last := by have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); simp [this]
  strictMono_node _ _ hij :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr (by omega))
@[simp, grind =] theorem uniformUnitPartition_node (N : ℕ) (hN : 1 ≤ N) (i : Fin (N + 1)) :
    (uniformUnitPartition N hN).node i = (i.val : ℝ) / (N : ℝ) := by rfl
@[simp, grind =] theorem uniformUnitPartition_cellLen (N : ℕ) (hN : 1 ≤ N) (j : Fin N) :
    (uniformUnitPartition N hN).cellLen j = 1 / (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Partition1D.cellLen_def, uniformUnitPartition_node, uniformUnitPartition_node, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one]; field_simp [hN0]; ring
@[simp, grind =] theorem uniformUnitPartition_maxStep (N : ℕ) (hN : 1 ≤ N) :
    (uniformUnitPartition N hN).maxStep = 1 / (N : ℝ) :=
  le_antisymm ((Partition1D.maxStep_le_iff _).mpr fun j ↦ (uniformUnitPartition_cellLen N hN j).le)
    ((uniformUnitPartition_cellLen N hN ⟨0, hN⟩).symm.trans_le
      ((uniformUnitPartition N hN).cellLen_le_maxStep ⟨0, hN⟩))

private lemma sub_eval_cellGaussRadauPoly_sq_one {a b : ℝ} {N : ℕ} (P : Partition1D a b N)
    (r : Fin N) (x : ℝ) : x ^ 2 - (cellGaussRadauPoly P 1 (fun y ↦ y ^ 2) r).eval x =
      (P.cellLen r) ^ 2 / 6 *
        ((Polynomial.legendre 2).eval (cellAffineToRef P r x) - cellAffineToRef P r x) := by
  let L1 : ℝ[X] := (Polynomial.legendre 1).comp (cellToRefPoly P r)
  let L2 : ℝ[X] := (Polynomial.legendre 2).comp (cellToRefPoly P r)
  let q : ℝ[X] := (Polynomial.C (2 * P.cellMid r) * Polynomial.X +
    Polynomial.C ((P.cellLen r) ^ 2 / 12 - (P.cellMid r) ^ 2)) +
      Polynomial.C ((P.cellLen r) ^ 2 / 6) * L1
  have hid : ∀ y, y ^ 2 - q.eval y = (P.cellLen r) ^ 2 / 6 * (L2.eval y - L1.eval y) := fun y ↦ by
    have hh_ne : P.cellLen r ≠ 0 := P.cellLen_ne_zero r
    simp only [q, L1, L2, Polynomial.legendre_two, Polynomial.legendre_one, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp, eval_cellToRefPoly, cellAffineToRef_apply]
    field_simp [hh_ne]; ring
  let p : ℝ[X] := cellGaussRadauPoly P 1 (fun y ↦ y ^ 2) r - q
  have hq_deg : q.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans <| max_le
    ((Polynomial.natDegree_add_C).trans_le
      ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
    ((Polynomial.natDegree_C_mul_le _ _).trans (natDegree_legendre_comp_le P 1 r))
  have hp_deg : p.natDegree ≤ 1 := (Polynomial.natDegree_sub_le _ _).trans
    (max_le (natDegree_cellGaussRadauPoly_le P 1 _ r) hq_deg)
  have hp_orth : ∀ v : ℝ[X], v.natDegree < 1 →
      cellInner P r (fun y ↦ p.eval y) (fun y ↦ v.eval y) = 0 := fun v hv ↦ by
    have hsq_int : IntegrableOn (fun y ↦ y ^ 2) (P.cell r) :=
      ((continuous_pow 2).continuousOn.integrableOn_compact
        (P.isCompact_closedCell r)).mono_set (P.cell_subset_closedCell r)
    have hsqv_int : IntegrableOn (fun y ↦ y ^ 2 * v.eval y) (P.cell r) :=
      (((continuous_pow 2).mul v.continuous).continuousOn.integrableOn_compact
        (P.isCompact_closedCell r)).mono_set (P.cell_subset_closedCell r)
    have hdiff : (fun y ↦ y ^ 2 - q.eval y) =
        ((P.cellLen r) ^ 2 / 6) • ((fun y ↦ L2.eval y) - fun y ↦ L1.eval y) := funext (hid ·)
    rw [show (fun y ↦ p.eval y) = (fun y ↦ (cellGaussRadauPoly P 1 (fun z ↦ z ^ 2) r).eval y) -
          fun y ↦ q.eval y from funext fun _ ↦ Polynomial.eval_sub _ _ _,
      cellInner_sub_left P r (integrableOn_poly_mul P r _ v) (integrableOn_poly_mul P r _ v),
      cellInner_cellGaussRadauPoly_eq P r hsq_int hv,
      ← cellInner_sub_left P r hsqv_int (integrableOn_poly_mul P r q v),
      show ((fun y ↦ y ^ 2) - fun y ↦ q.eval y) = fun y ↦ y ^ 2 - q.eval y from rfl, hdiff,
      cellInner_smul_left, cellInner_sub_left P r (integrableOn_poly_mul P r L2 v)
        (integrableOn_poly_mul P r L1 v),
      cellInner_legendre_comp_cellToRefPoly_eq_zero P r (hv.trans (by decide)),
      cellInner_legendre_comp_cellToRefPoly_eq_zero P r hv, sub_self, mul_zero]
  have hp_succ : p.eval (P.node r.succ) = 0 := by
    have h1 := hid (P.node r.succ)
    dsimp [L1, L2] at h1
    rw [Polynomial.eval_comp, Polynomial.eval_comp, eval_cellToRefPoly, cellAffineToRef_succ,
      Polynomial.legendre_eval_one, Polynomial.legendre_eval_one, sub_self, mul_zero] at h1
    dsimp [p]; rw [Polynomial.eval_sub, eval_cellGaussRadauPoly_succ,
      leftLim_eq_of_continuous (continuous_pow 2)]; linarith
  have hp0 : cellGaussRadauPoly P 1 (fun y ↦ y ^ 2) r = q := sub_eq_zero.mp <| by
    have hp_z : p = 0 := by
      rw [eq_C_mul_legendre_comp_of_cellInner_eq_zero P r hp_deg hp_orth, hp_succ, map_zero,
        zero_mul]
    exact hp_z
  rw [hp0, hid x]; dsimp [L1, L2]
  rw [Polynomial.eval_comp, Polynomial.eval_comp, eval_cellToRefPoly, Polynomial.legendre_one,
    Polynomial.eval_X]

private lemma sub_eval_cellGaussRadauPoly_sq_one_castSucc {a b : ℝ} {N : ℕ}
    (P : Partition1D a b N) (r : Fin N) :
    (P.node r.castSucc) ^ 2 -
      (cellGaussRadauPoly P 1 (fun y ↦ y ^ 2) r).eval (P.node r.castSucc) =
        (P.cellLen r) ^ 2 / 3 := by
  rw [sub_eval_cellGaussRadauPoly_sq_one P r (P.node r.castSucc), cellAffineToRef_castSucc,
    Polynomial.legendre_eval_neg_one]; ring

/-- At `θ = 1 / 2` (`k = 1`, `w(x) = x^2`), no mesh-independent constant `C` bounds
`|w(x) - (P^{(1/2)} w)(x)| ≤ C * h^2 * ‖w''‖_∞` uniformly across uniform partitions. -/
theorem not_uniform_bound_upwindBiasedProj_half :
    ¬ ∃ C : ℝ, ∀ (N : ℕ) (hN : 1 ≤ N) (j : Fin N) (x : ℝ),
      x ∈ (uniformUnitPartition N hN).cell j →
        |x ^ 2 - (upwindBiasedProj (uniformUnitPartition N hN) 1 (1 / 2) (fun y ↦ y ^ 2)).1 x| ≤
          C * ((uniformUnitPartition N hN).maxStep) ^ 2 * 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (1 : ℝ) (12 * C + 1))
  have hN : 1 ≤ N := (Nat.one_lt_cast.mp ((le_max_left (1 : ℝ) _).trans_lt hN_gt)).le
  have h12C : 12 * C + 1 < (N : ℝ) := (le_max_right (1 : ℝ) _).trans_lt hN_gt
  let P := uniformUnitPartition N hN
  have hc_val : ∀ j : Fin N, upwindBiasedCoeff P 1 (1 / 2) (fun y ↦ y ^ 2) j =
      ((N - 1 - j.val : ℕ) : ℝ) / 3 * (1 / (N : ℝ)) ^ 2 :=
    fin_backward_induction (fun j ↦ upwindBiasedCoeff P 1 (1 / 2) (fun y ↦ y ^ 2) j =
      ((N - 1 - j.val : ℕ) : ℝ) / 3 * (1 / (N : ℝ)) ^ 2) fun j ih ↦ by
      by_cases hj : j.val + 1 < N
      · rw [upwindBiasedCoeff_of_lt P 1 (1 / 2) _ hj, ih hj,
          rightLim_eq_of_continuous (continuous_pow 2),
          sub_eval_cellGaussRadauPoly_sq_one_castSucc P ⟨j.val + 1, hj⟩,
          uniformUnitPartition_cellLen N hN,
          show ((N - 1 - j.val : ℕ) : ℝ) = ((N - 1 - (j.val + 1) : ℕ) : ℝ) + 1 by
            exact_mod_cast (show N - 1 - j.val = (N - 1 - (j.val + 1)) + 1 by omega)]
        norm_num; ring
      · rw [upwindBiasedCoeff_of_ge P 1 (1 / 2) _ (by omega),
          show N - 1 - j.val = 0 by have := j.isLt; omega, Nat.cast_zero]; ring
  let j0 : Fin N := ⟨0, hN⟩
  let x0 : ℝ := cellAffineFromRef P j0 (1 / 2)
  have hx0_cell : x0 ∈ P.cell j0 := by
    dsimp only [x0]; rw [Partition1D.cell_def, cellAffineFromRef_apply]
    have := P.cellLen_pos j0; have := P.node_castSucc_sub_cellMid j0
    have := P.node_succ_sub_cellMid j0; exact ⟨by linarith, by linarith⟩
  have hbd := hC N hN j0 x0 hx0_cell
  rw [eqOn_upwindBiasedProj_cell P 1 (1 / 2) (fun y ↦ y ^ 2) j0 hx0_cell] at hbd
  dsimp only at hbd; rw [eval_cellUpwindBiasedPoly] at hbd
  have hdiff : x0 ^ 2 - ((cellGaussRadauPoly P 1 (fun y ↦ y ^ 2) j0).eval x0 +
        upwindBiasedCoeff P 1 (1 / 2) (fun y ↦ y ^ 2) j0 *
          (Polynomial.legendre 1).eval (cellAffineToRef P j0 x0)) =
      -((((N - 1 : ℕ) : ℝ) / 6 + 5 / 48) * (1 / (N : ℝ)) ^ 2) := by
    rw [sub_add_eq_sub_sub, sub_eval_cellGaussRadauPoly_sq_one P j0 x0, hc_val j0]
    simp only [P, x0, j0, Nat.sub_zero, cellAffineToRef_fromRef, uniformUnitPartition_cellLen N hN,
      Polynomial.legendre_two, Polynomial.legendre_one, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]; ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity), uniformUnitPartition_maxStep N hN] at hbd
  have : 0 < (1 / (N : ℝ)) ^ 2 := by positivity
  have : ((N - 1 : ℕ) : ℝ) / 6 + 5 / 48 ≤ 2 * C := by nlinarith
  have : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  linarith

end StabilityAndLemma5

/-! ### 4. Composite Shishkin Interpolation `\eqref{eq:pi u}`, Remark 1, and Upwind Flux -/

private lemma nodeJump_congr_cells {c d : ℝ} {m : ℕ} (Q : Partition1D c d m) {u v : ℝ → ℝ}
    (h : ∀ j : Fin m, Set.EqOn u v (Q.cell j)) (i : Fin (m + 1)) :
    nodeJump Q u i = nodeJump Q v i := by
  by_cases hi0 : i.val = 0
  · have hr := rightLim_congr_Ioo (Q.node_castSucc_lt_succ ⟨0, Q.hN⟩) (h ⟨0, Q.hN⟩)
    rw [show (⟨0, Q.hN⟩ : Fin m).castSucc = 0 from Fin.ext rfl, Q.node_zero_eq] at hr
    rw [(Fin.ext hi0 : i = 0), nodeJump_zero, nodeJump_zero, hr]
  · by_cases him : i.val = m
    · let jLast : Fin m := ⟨m - 1, Nat.sub_lt Q.hN Nat.zero_lt_one⟩
      have hl := leftLim_congr_Ioo (Q.node_castSucc_lt_succ jLast) (h jLast)
      rw [show jLast.succ = Fin.last m from Fin.ext (Nat.sub_add_cancel Q.hN), Q.node_last_eq] at hl
      rw [(Fin.ext him : i = Fin.last m), nodeJump_last, nodeJump_last, hl]
    · have hp : 0 < i.val := by omega
      have hl : i.val < m := by omega
      let jL : Fin m := ⟨i.val - 1, by omega⟩
      let jR : Fin m := ⟨i.val, hl⟩
      rw [nodeJump_interior Q u hp hl, nodeJump_interior Q v hp hl,
        ← (Fin.ext rfl : jR.castSucc = i), rightLim_congr_Ioo (Q.node_castSucc_lt_succ jR) (h jR),
        (Fin.ext rfl : jR.castSucc = i), ← (Fin.ext (by dsimp [jL]; omega) : jL.succ = i),
        leftLim_congr_Ioo (Q.node_castSucc_lt_succ jL) (h jL)]

section CompositeInterp

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N) (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)

/-- Cellwise polynomial of the composite Shishkin interpolation $\pi w$ (`\eqref{eq:pi u}`). -/
noncomputable def cellCompositeInterpPoly (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) : ℝ[X] :=
  if hj : j.val < M then
    cellUpwindBiasedPoly (P.coarseSubpartition M hM₁ hMN) k θ w ⟨j.val, hj⟩
  else cellGaussLobattoPoly P k w j
/-- Definitional unfolding of `cellCompositeInterpPoly`. -/
theorem cellCompositeInterpPoly_def (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    cellCompositeInterpPoly P M hM₁ hMN k θ w j =
      if hj : j.val < M then
        cellUpwindBiasedPoly (P.coarseSubpartition M hM₁ hMN) k θ w ⟨j.val, hj⟩
      else cellGaussLobattoPoly P k w j := by rfl
/-- Coarse-cell evaluation (`j.val < M`) of `cellCompositeInterpPoly`. -/
theorem cellCompositeInterpPoly_of_lt (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) {j : Fin N} (hj : j.val < M) :
    cellCompositeInterpPoly P M hM₁ hMN k θ w j =
      cellUpwindBiasedPoly (P.coarseSubpartition M hM₁ hMN) k θ w ⟨j.val, hj⟩ := by
  rw [cellCompositeInterpPoly_def]; simp only [hj, ↓reduceDIte]
/-- Fine-cell evaluation (`M ≤ j.val`) of `cellCompositeInterpPoly`. -/
theorem cellCompositeInterpPoly_of_ge (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) {j : Fin N} (hj : M ≤ j.val) :
    cellCompositeInterpPoly P M hM₁ hMN k θ w j = cellGaussLobattoPoly P k w j := by
  rw [cellCompositeInterpPoly_def]; simp only [show ¬ j.val < M by omega, ↓reduceDIte]
/-- Compatibility of `cellCompositeInterpPoly` with `P.fineSubpartition M hMN`. -/
theorem cellCompositeInterpPoly_fineSubpartition (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (i : Fin (N - M)) :
    cellCompositeInterpPoly P M hM₁ hMN k θ w ⟨M + i.val, by omega⟩ =
      cellGaussLobattoPoly (P.fineSubpartition M hMN) k w i := by
  rw [cellCompositeInterpPoly_of_ge P M hM₁ hMN k θ w (by simp),
    cellGaussLobattoPoly_fineSubpartition P M hMN k w i]
/-- Natural-degree bound `(cellCompositeInterpPoly P M hM₁ hMN k θ w j).natDegree ≤ k`. -/
theorem natDegree_cellCompositeInterpPoly_le (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    (cellCompositeInterpPoly P M hM₁ hMN k θ w j).natDegree ≤ k := by
  rw [cellCompositeInterpPoly_def]; split_ifs
  · exact natDegree_cellUpwindBiasedPoly_le _ k θ w _
  · exact natDegree_cellGaussLobattoPoly_le P k w j
/-- Membership `cellCompositeInterpPoly P M hM₁ hMN k θ w j ∈ Polynomial.degreeLE ℝ k`. -/
theorem cellCompositeInterpPoly_mem_degreeLE (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    cellCompositeInterpPoly P M hM₁ hMN k θ w j ∈ Polynomial.degreeLE ℝ k :=
  Polynomial.mem_degreeLE.mpr <| Polynomial.degree_le_natDegree.trans
    (WithBot.coe_le_coe.mpr (natDegree_cellCompositeInterpPoly_le P M hM₁ hMN k θ w j))

/-- Composite Shishkin interpolation operator $\pi w$ in `dgSpace P k` (`\eqref{eq:pi u}`). -/
noncomputable def compositeInterp (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) : dgSpace P k :=
  ⟨piecewisePoly P (cellCompositeInterpPoly P M hM₁ hMN k θ w),
    piecewisePoly_mem_dgSpace P (cellCompositeInterpPoly_mem_degreeLE P M hM₁ hMN k θ w)⟩
/-- Unfolded function-level definition of `compositeInterp`. -/
theorem compositeInterp_coe_def (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) :
    (compositeInterp P M hM₁ hMN k θ w : ℝ → ℝ) =
      piecewisePoly P (cellCompositeInterpPoly P M hM₁ hMN k θ w) := by rfl
@[simp, grind =] theorem dgCellPoly_compositeInterp (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    dgCellPoly P (compositeInterp P M hM₁ hMN k θ w) j =
      cellCompositeInterpPoly P M hM₁ hMN k θ w j :=
  congr_fun (piecewisePoly_injective P
    (piecewisePoly_dgCellPoly P (compositeInterp P M hM₁ hMN k θ w))) j
/-- On `P.cell j`, `(compositeInterp P M hM₁ hMN k θ w).1` agrees with `cellCompositeInterpPoly`. -/
theorem eqOn_compositeInterp_cell (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    Set.EqOn (compositeInterp P M hM₁ hMN k θ w).1
      (fun x ↦ (cellCompositeInterpPoly P M hM₁ hMN k θ w j).eval x) (P.cell j) :=
  eqOn_piecewisePoly_cell P (cellCompositeInterpPoly P M hM₁ hMN k θ w) j
/-- On coarse open cell `j : Fin M`, `compositeInterp` agrees with coarse `upwindBiasedProj`. -/
theorem eqOn_compositeInterp_coarse_cell (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin M) :
    Set.EqOn (compositeInterp P M hM₁ hMN k θ w).1
      (upwindBiasedProj (P.coarseSubpartition M hM₁ hMN) k θ w).1
      ((P.coarseSubpartition M hM₁ hMN).cell j) := fun x hx ↦ by
  rw [eqOn_compositeInterp_cell P M hM₁ hMN k θ w ⟨j.val, Nat.lt_trans j.isLt hMN⟩ hx,
    cellCompositeInterpPoly_of_lt P M hM₁ hMN k θ w j.isLt,
    eqOn_upwindBiasedProj_cell (P.coarseSubpartition M hM₁ hMN) k θ w j hx]
/-- On each fine open cell `j : Fin (N - M)`, `compositeInterp` agrees with `gaussLobattoProj P`. -/
theorem eqOn_compositeInterp_fine_cell (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) (j : Fin (N - M)) :
    Set.EqOn (compositeInterp P M hM₁ hMN k θ w).1 (gaussLobattoProj P k w).1
      ((P.fineSubpartition M hMN).cell j) := fun x hx ↦ by
  have hxP : x ∈ P.cell ⟨M + j.val, by omega⟩ := by rwa [← P.fineSubpartition_cell M hMN j]
  rw [eqOn_compositeInterp_cell P M hM₁ hMN k θ w ⟨M + j.val, by omega⟩ hxP,
    cellCompositeInterpPoly_of_ge P M hM₁ hMN k θ w (by simp),
    eqOn_gaussLobattoProj_cell P k w ⟨M + j.val, by omega⟩ hxP]

/-- Exact polynomial reproduction of `cellCompositeInterpPoly` for `q.natDegree ≤ k`. -/
theorem cellCompositeInterpPoly_poly {k : ℕ} (θ : ℝ) {q : ℝ[X]} (hq : q.natDegree ≤ k) (j : Fin N) :
    cellCompositeInterpPoly P M hM₁ hMN k θ (fun x ↦ q.eval x) j = q := by
  rw [cellCompositeInterpPoly_def]; split_ifs
  · exact cellUpwindBiasedPoly_poly _ θ hq _
  · exact cellGaussLobattoPoly_poly P hq j
/-- Exact polynomial reproduction of `compositeInterp` for `q.natDegree ≤ k`. -/
theorem compositeInterp_poly {k : ℕ} (θ : ℝ) {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    (compositeInterp P M hM₁ hMN k θ (fun x ↦ q.eval x) : ℝ → ℝ) = piecewisePoly P (fun _ ↦ q) :=
  congrArg (piecewisePoly P) (funext (cellCompositeInterpPoly_poly P M hM₁ hMN θ hq))
@[simp, grind =] theorem compositeInterp_zero (k : ℕ) (θ : ℝ) :
    compositeInterp P M hM₁ hMN k θ 0 = 0 := Subtype.ext <| by
  have h0 : cellCompositeInterpPoly P M hM₁ hMN k θ 0 = 0 := funext fun j ↦ by
    simpa [Pi.zero_def] using cellCompositeInterpPoly_poly P M hM₁ hMN (k := k) θ (q := 0)
      (by simp) j
  rw [compositeInterp_coe_def, h0, piecewisePoly_zero, Submodule.coe_zero]
/-- Additivity of `compositeInterp` under `HasCellTraces`. -/
theorem compositeInterp_add (k : ℕ) (θ : ℝ) {u v : ℝ → ℝ}
    (hu : HasCellTraces P u) (hv : HasCellTraces P v) :
    compositeInterp P M hM₁ hMN k θ (u + v) =
      compositeInterp P M hM₁ hMN k θ u + compositeInterp P M hM₁ hMN k θ v := Subtype.ext <| by
  rw [Submodule.coe_add, compositeInterp_coe_def, compositeInterp_coe_def, compositeInterp_coe_def,
    ← piecewisePoly_add]
  refine congrArg (piecewisePoly P) (funext fun j ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases hj : j.val < M
  · simp only [cellCompositeInterpPoly_of_lt P M hM₁ hMN k θ _ hj]
    exact cellUpwindBiasedPoly_add (P.coarseSubpartition M hM₁ hMN) k θ
      (fun i ↦ hu ⟨i.val, Nat.lt_trans i.isLt hMN⟩)
      (fun i ↦ hv ⟨i.val, Nat.lt_trans i.isLt hMN⟩) ⟨j.val, hj⟩
  · simp only [cellCompositeInterpPoly_of_ge P M hM₁ hMN k θ _ (show M ≤ j.val by omega),
      cellGaussLobattoPoly_add]
/-- Scalar homogeneity of `compositeInterp` under `HasCellTraces`. -/
theorem compositeInterp_smul (k : ℕ) (θ c : ℝ) {u : ℝ → ℝ} (hu : HasCellTraces P u) :
    compositeInterp P M hM₁ hMN k θ (c • u) = c • compositeInterp P M hM₁ hMN k θ u :=
  Subtype.ext <| by
    rw [Submodule.coe_smul, compositeInterp_coe_def, compositeInterp_coe_def, ← piecewisePoly_smul]
    refine congrArg (piecewisePoly P) (funext fun j ↦ ?_)
    dsimp only [Pi.smul_apply]
    by_cases hj : j.val < M
    · simp only [cellCompositeInterpPoly_of_lt P M hM₁ hMN k θ _ hj]
      exact cellUpwindBiasedPoly_smul (P.coarseSubpartition M hM₁ hMN) k θ c
        (fun i ↦ hu ⟨i.val, Nat.lt_trans i.isLt hMN⟩) ⟨j.val, hj⟩
    · simp only [cellCompositeInterpPoly_of_ge P M hM₁ hMN k θ _ (show M ≤ j.val by omega),
        cellGaussLobattoPoly_smul]
/-- Subtraction linearity of `compositeInterp` under `HasCellTraces`. -/
theorem compositeInterp_sub (k : ℕ) (θ : ℝ) {u v : ℝ → ℝ}
    (hu : HasCellTraces P u) (hv : HasCellTraces P v) :
    compositeInterp P M hM₁ hMN k θ (u - v) =
      compositeInterp P M hM₁ hMN k θ u - compositeInterp P M hM₁ hMN k θ v := by
  have hneg : (-1 : ℝ) • compositeInterp P M hM₁ hMN k θ v =
      -(compositeInterp P M hM₁ hMN k θ v) := by apply Subtype.ext; simp
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by ext; simp,
    compositeInterp_add P M hM₁ hMN k θ hu (hv.smul (-1 : ℝ)),
    compositeInterp_smul P M hM₁ hMN k θ (-1 : ℝ) hv, hneg, sub_eq_add_neg]

/-- Left-hand trace of `compositeInterp` at the transition node `x_M` matches `leftLim w (x_M)`. -/
@[simp, grind =] theorem leftLim_compositeInterp_mid (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) :
    leftLim (compositeInterp P M hM₁ hMN k θ w).1 (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) =
      leftLim w (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) := by
  let jM : Fin N := ⟨M - 1, by omega⟩
  have hsucc : jM.succ = ⟨M, Nat.lt_succ_of_lt hMN⟩ := Fin.ext (by dsimp [jM]; omega)
  let Pc := P.coarseSubpartition M hM₁ hMN
  let jMc : Fin M := ⟨M - 1, Nat.sub_lt hM₁ Nat.zero_lt_one⟩
  have hval := eval_cellUpwindBiasedPoly_succ Pc k θ w jMc
  rw [upwindBiasedCoeff_last, add_zero,
    (by simp [Pc, jMc, Nat.sub_add_cancel hM₁] : Pc.node jMc.succ =
      P.node ⟨M, Nat.lt_succ_of_lt hMN⟩)] at hval
  rw [← hsucc, compositeInterp_coe_def, leftLim_piecewisePoly_succ, hsucc,
    cellCompositeInterpPoly_of_lt P M hM₁ hMN k θ w (show jM.val < M by dsimp [jM]; omega)]
  exact hval
/-- Remark 1 (`\label{special}`, `\eqref{eq: Kk-11}`): `leftLim (w - πw) (x_M) = 0`. -/
theorem leftLim_sub_compositeInterp_mid (k : ℕ) (θ : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) :
    leftLim (w - (compositeInterp P M hM₁ hMN k θ w).1)
      (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) = 0 := by
  rw [leftLim_sub_of_traces P (hasCellTraces_of_continuousOn_Icc P hw) (hasCellTraces_dgSpace P _)
    (show 0 < (⟨M, Nat.lt_succ_of_lt hMN⟩ : Fin (N + 1)).val from hM₁),
    leftLim_compositeInterp_mid, sub_self]
/-- Right-hand trace of `compositeInterp` at any fine-submesh node `x_j` (`M ≤ j < N`). -/
theorem rightLim_compositeInterp_of_ge (k : ℕ) (θ : ℝ) (w : ℝ → ℝ)
    {j : Fin (N + 1)} (hjM : M ≤ j.val) (hjN : j.val < N) :
    rightLim (compositeInterp P M hM₁ hMN k θ w).1 (P.node j) = w (P.node j) := by
  let jCell : Fin N := ⟨j.val, hjN⟩
  rw [← (Fin.ext rfl : jCell.castSucc = j), compositeInterp_coe_def,
    rightLim_piecewisePoly_castSucc, cellCompositeInterpPoly_of_ge P M hM₁ hMN k θ w hjM,
    eval_cellGaussLobattoPoly_castSucc]
/-- Left-hand trace of `compositeInterp` at any fine-submesh node `x_j` (`M < j ≤ N`, `1 ≤ k`). -/
theorem leftLim_compositeInterp_of_gt {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) (w : ℝ → ℝ)
    {j : Fin (N + 1)} (hjM : M < j.val) :
    leftLim (compositeInterp P M hM₁ hMN k θ w).1 (P.node j) = w (P.node j) := by
  let jCell : Fin N := ⟨j.val - 1, by omega⟩
  rw [← (Fin.ext (by dsimp [jCell]; omega) : jCell.succ = j), compositeInterp_coe_def,
    leftLim_piecewisePoly_succ,
    cellCompositeInterpPoly_of_ge P M hM₁ hMN k θ w (show M ≤ jCell.val by dsimp [jCell]; omega),
    eval_cellGaussLobattoPoly_succ P hk]
/-- Remark 1 (`\label{special}`, `\eqref{eq: Kk-12}`): `rightLim (w - πw) (x_M) = 0`. -/
theorem rightLim_sub_compositeInterp_mid (k : ℕ) (θ : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) :
    rightLim (w - (compositeInterp P M hM₁ hMN k θ w).1)
      (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) = 0 := by
  rw [rightLim_sub_of_traces P (hasCellTraces_of_continuousOn_Icc P hw) (hasCellTraces_dgSpace P _)
      hMN, rightLim_node_eq P hw hMN, rightLim_compositeInterp_of_ge P M hM₁ hMN k θ w le_rfl hMN,
    sub_self]
/-- Remark 1 (`\label{special}`, `line 529`): transition-node jump `[(w - πw)]_M = 0`. -/
theorem nodeJump_sub_compositeInterp_mid (k : ℕ) (θ : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) :
    nodeJump P (w - (compositeInterp P M hM₁ hMN k θ w).1) ⟨M, Nat.lt_succ_of_lt hMN⟩ = 0 := by
  rw [nodeJump_interior P _ (show 0 < (⟨M, Nat.lt_succ_of_lt hMN⟩ : Fin (N + 1)).val from hM₁) hMN,
    rightLim_sub_compositeInterp_mid P M hM₁ hMN k θ hw,
    leftLim_sub_compositeInterp_mid P M hM₁ hMN k θ hw, sub_self]

/-- All node jumps `nodeJump P (w - πw) j` on `[x_M, b]` (`M ≤ j.val`, `1 ≤ k`) vanish. -/
theorem nodeJump_sub_compositeInterp_of_ge {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) {j : Fin (N + 1)} (hj : M ≤ j.val) :
    nodeJump P (w - (compositeInterp P M hM₁ hMN k θ w).1) j = 0 := by
  have hw_tr := hasCellTraces_of_continuousOn_Icc P hw
  have hc_tr := hasCellTraces_dgSpace P (compositeInterp P M hM₁ hMN k θ w)
  rcases eq_or_lt_of_le hj with hjeq | hjgt
  · rw [(Fin.ext hjeq.symm : j = ⟨M, Nat.lt_succ_of_lt hMN⟩)]
    exact nodeJump_sub_compositeInterp_mid P M hM₁ hMN k θ hw
  · by_cases hjN : j.val = N
    · have hl := leftLim_sub_of_traces P hw_tr hc_tr (j := Fin.last N) P.pos_N
      have hc_last := leftLim_compositeInterp_of_gt P M hM₁ hMN hk θ w
        (j := Fin.last N) (by simp [hMN])
      rw [P.node_last_eq] at hl hc_last
      rw [(Fin.ext hjN : j = Fin.last N), nodeJump_last, hl, hc_last,
        leftLim_eq_of_continuousOn_Icc P.lt_endpoints hw, sub_self, neg_zero]
    · have hjlt : j.val < N := by omega
      have hpos : 0 < j.val := by omega
      rw [nodeJump_interior P _ hpos hjlt, rightLim_sub_of_traces P hw_tr hc_tr hjlt,
        leftLim_sub_of_traces P hw_tr hc_tr hpos,
        rightLim_compositeInterp_of_ge P M hM₁ hMN k θ w hj hjlt,
        leftLim_compositeInterp_of_gt P M hM₁ hMN hk θ w hjgt,
        rightLim_node_eq P hw hjlt, leftLim_node_eq P hw hpos]; ring

/-- Coarse-cell orthogonality of `compositeInterp` (`j.val < M`, `v.natDegree < k`). -/
theorem cellInner_compositeInterp_sub_eq_zero {k : ℕ} (θ : ℝ) {w : ℝ → ℝ} {j : Fin N}
    (hj : j.val < M) (hw : IntegrableOn w (P.cell j)) {v : ℝ[X]} (hv : v.natDegree < k) :
    cellInner P j ((compositeInterp P M hM₁ hMN k θ w).1 - w) (fun x ↦ v.eval x) = 0 := by
  let Pc := P.coarseSubpartition M hM₁ hMN
  let jc : Fin M := ⟨j.val, hj⟩
  have h2 : IntegrableOn (fun x ↦ w x * v.eval x) (P.cell j) := by
    rw [Partition1D.cell_def,
      ← intervalIntegrable_iff_integrableOn_Ioo_of_le (P.node_castSucc_le_succ j)]
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (P.node_castSucc_le_succ j)).mpr
      (by rwa [← Partition1D.cell_def])).mul_continuousOn v.continuous.continuousOn
  have heq : Set.EqOn ((compositeInterp P M hM₁ hMN k θ w).1 - w)
      ((fun x ↦ (cellUpwindBiasedPoly Pc k θ w jc).eval x) - w) (P.cell j) := fun x hx ↦ by
    dsimp only [Pi.sub_apply]
    rw [eqOn_compositeInterp_cell P M hM₁ hMN k θ w j hx,
      cellCompositeInterpPoly_of_lt P M hM₁ hMN k θ w hj]
  rw [cellInner_congr_eqOn P j heq (Set.eqOn_refl _ _),
    cellInner_sub_left P j (integrableOn_poly_mul P j _ v) h2,
    show cellInner P j (fun x ↦ (cellUpwindBiasedPoly Pc k θ w jc).eval x) (fun x ↦ v.eval x) =
      cellInner P j w (fun x ↦ v.eval x) from cellInner_cellUpwindBiasedPoly_eq Pc jc θ hw hv,
    sub_self]
/-- Symmetric coarse-cell orthogonality `cellInner P j (w - πw) v = 0` (`j.val < M`). -/
theorem cellInner_sub_compositeInterp_eq_zero {k : ℕ} (θ : ℝ) {w : ℝ → ℝ} {j : Fin N}
    (hj : j.val < M) (hw : IntegrableOn w (P.cell j)) {v : ℝ[X]} (hv : v.natDegree < k) :
    cellInner P j (w - (compositeInterp P M hM₁ hMN k θ w).1) (fun x ↦ v.eval x) = 0 := by
  rw [show w - (compositeInterp P M hM₁ hMN k θ w).1 =
      (-1 : ℝ) • ((compositeInterp P M hM₁ hMN k θ w).1 - w) by ext; simp,
    cellInner_smul_left, cellInner_compositeInterp_sub_eq_zero P M hM₁ hMN θ hj hw hv, mul_zero]

/-- Exact agreement of `upwindFlux` of `compositeInterp` with `upwindFlux` of `w` at every node. -/
theorem upwindFlux_compositeInterp_eq {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (j : Fin (N + 1)) :
    upwindFlux P θ (compositeInterp P M hM₁ hMN k θ w).1 j = upwindFlux P θ w j := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), upwindFlux_zero, upwindFlux_zero]
  · by_cases hjN : j.val = N
    · have hc_last := leftLim_compositeInterp_of_gt P M hM₁ hMN hk θ w
        (j := Fin.last N) (by simp [hMN])
      rw [P.node_last_eq] at hc_last
      rw [(Fin.ext hjN : j = Fin.last N), upwindFlux_last, upwindFlux_last, hc_last,
        leftLim_eq_of_continuousOn_Icc P.lt_endpoints hw]
    · have hp : 0 < j.val := by omega
      have hl : j.val < N := by omega
      rw [upwindFlux_interior P θ _ hp hl, upwindFlux_interior P θ _ hp hl]
      by_cases hjM : j.val < M
      · let Pc := P.coarseSubpartition M hM₁ hMN
        let jc : Fin (M + 1) := ⟨j.val, Nat.lt_succ_of_lt hjM⟩
        let mL : Fin M := ⟨j.val - 1, by omega⟩
        let mR : Fin M := ⟨j.val, hjM⟩
        have hleft : leftLim (compositeInterp P M hM₁ hMN k θ w).1 (P.node j) =
            leftLim (upwindBiasedProj Pc k θ w).1 (Pc.node jc) := by
          have hc := leftLim_congr_Ioo (P.node_castSucc_lt_succ ⟨mL.val, Nat.lt_trans mL.isLt hMN⟩)
            (eqOn_compositeInterp_coarse_cell P M hM₁ hMN k θ w mL)
          rwa [(Fin.ext (by dsimp [mL]; omega) :
            (⟨mL.val, Nat.lt_trans mL.isLt hMN⟩ : Fin N).succ = j)] at hc
        have hright : rightLim (compositeInterp P M hM₁ hMN k θ w).1 (P.node j) =
            rightLim (upwindBiasedProj Pc k θ w).1 (Pc.node jc) :=
          rightLim_congr_Ioo (P.node_castSucc_lt_succ ⟨mR.val, Nat.lt_trans mR.isLt hMN⟩)
            (eqOn_compositeInterp_coarse_cell P M hM₁ hMN k θ w mR)
        have htr := upwindTrace_upwindBiasedProj_interior (k := k) Pc hθ.ne' w
          (show 0 < jc.val from hp) hjM
        rw [upwindTrace_def, upwindTrace_def] at htr
        rw [upwindTrace_def, upwindTrace_def, hleft, hright, htr,
          (P.coarseSubpartition_node M hM₁ hMN jc).trans (congrArg P.node (Fin.ext rfl))]
      · rcases eq_or_lt_of_le (show M ≤ j.val by omega) with hjeq | hjgt
        · rw [(Fin.ext hjeq.symm : j = ⟨M, Nat.lt_succ_of_lt hMN⟩), upwindTrace_def,
            upwindTrace_def, leftLim_compositeInterp_mid,
            rightLim_compositeInterp_of_ge P M hM₁ hMN k θ w le_rfl hMN, rightLim_node_eq P hw hMN]
        · rw [upwindTrace_def, upwindTrace_def,
            leftLim_compositeInterp_of_gt P M hM₁ hMN hk θ w hjgt,
            rightLim_compositeInterp_of_ge P M hM₁ hMN k θ w hjgt.le hl,
            leftLim_node_eq P hw hp, rightLim_node_eq P hw hl]
/-- Global upwind convective flux cancellation `upwindFlux P θ (w - πw) j = 0` at every node `j`. -/
theorem upwindFlux_sub_compositeInterp_eq_zero {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) (j : Fin (N + 1)) :
    upwindFlux P θ (w - (compositeInterp P M hM₁ hMN k θ w).1) j = 0 := by
  rw [upwindFlux_sub_of_traces P θ (hasCellTraces_of_continuousOn_Icc P hw)
    (hasCellTraces_dgSpace P _) j, upwindFlux_compositeInterp_eq P M hM₁ hMN hk hθ hw j, sub_self]
/-- Symmetric global upwind convective flux cancellation `upwindFlux P θ (πw - w) j = 0`. -/
theorem upwindFlux_compositeInterp_sub_eq_zero {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (hθ : 0 < θ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) (j : Fin (N + 1)) :
    upwindFlux P θ ((compositeInterp P M hM₁ hMN k θ w).1 - w) j = 0 := by
  rw [upwindFlux_sub_of_traces P θ (hasCellTraces_dgSpace P _)
    (hasCellTraces_of_continuousOn_Icc P hw) j,
    upwindFlux_compositeInterp_eq P M hM₁ hMN hk hθ hw j, sub_self]

/-- Coarse-submesh energy identity for `w - πw`: agrees with `w - P_c^{(θ)} w`. -/
theorem ddgCoarseEnergyNormSq_sub_compositeInterp (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ)
    (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) :
    ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 (w - (compositeInterp P M hM₁ hMN k θ w).1) =
      ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0
        (w - (upwindBiasedProj (P.coarseSubpartition M hM₁ hMN) k θ w).1) := by
  let Pc := P.coarseSubpartition M hM₁ hMN
  have hcells : ∀ j : Fin M, Set.EqOn (w - (compositeInterp P M hM₁ hMN k θ w).1)
      (w - (upwindBiasedProj Pc k θ w).1) (Pc.cell j) := fun j _ hx ↦
    congrArg (w _ - ·) (eqOn_compositeInterp_coarse_cell P M hM₁ hMN k θ w j hx)
  rw [ddgCoarseEnergyNormSq_def, ddgCoarseEnergyNormSq_def]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (ε * ·) (Finset.sum_congr rfl fun j _ ↦
      cellNormSq_congr_eqOn Pc j (eqOn_deriv_of_eqOn_Ioo (hcells j))))
    (congrArg (γ * ·) (Finset.sum_congr rfl fun j _ ↦ cellNormSq_congr_eqOn Pc j (hcells j))))
    (congrArg (ε * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [nodeJump_congr_cells Pc hcells i]))
/-- Fine-submesh energy identity for `w - πw`: agrees with `w - G_k w`. -/
theorem ddgFineEnergyNormSq_sub_compositeInterp (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ)
    (k : ℕ) (θ : ℝ) (w : ℝ → ℝ) :
    ddgFineEnergyNormSq P M hMN ε γ β0 (w - (compositeInterp P M hM₁ hMN k θ w).1) =
      ddgFineEnergyNormSq P M hMN ε γ β0 (w - (gaussLobattoProj P k w).1) := by
  let Pf := P.fineSubpartition M hMN
  have hcells : ∀ j : Fin (N - M), Set.EqOn (w - (compositeInterp P M hM₁ hMN k θ w).1)
      (w - (gaussLobattoProj P k w).1) (Pf.cell j) := fun j _ hx ↦
    congrArg (w _ - ·) (eqOn_compositeInterp_fine_cell P M hM₁ hMN k θ w j hx)
  rw [ddgFineEnergyNormSq_def, ddgFineEnergyNormSq_def]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg (ε * ·) (Finset.sum_congr rfl fun j _ ↦
      cellNormSq_congr_eqOn Pf j (eqOn_deriv_of_eqOn_Ioo (hcells j))))
    (congrArg (γ * ·) (Finset.sum_congr rfl fun j _ ↦ cellNormSq_congr_eqOn Pf j (hcells j))))
    (congrArg (ε * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [nodeJump_congr_cells Pf hcells i]))
/-- Exact global squared-energy decomposition of `w - πw` into coarse `P^{(θ)}` error plus fine
`G_k` error when `w` is continuous on `[a, b]` (by Remark 1). -/
theorem ddgEnergyNormSq_sub_compositeInterp (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ)
    (k : ℕ) (θ : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) :
    ddgEnergyNormSq P ε γ β0 (w - (compositeInterp P M hM₁ hMN k θ w).1) =
      ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0
          (w - (upwindBiasedProj (P.coarseSubpartition M hM₁ hMN) k θ w).1) +
        ddgFineEnergyNormSq P M hMN ε γ β0 (w - (gaussLobattoProj P k w).1) := by
  rw [ddgEnergyNormSq_eq_coarse_add_fine_of_zero_traces P M hM₁ hMN ε γ β0
      (leftLim_sub_compositeInterp_mid P M hM₁ hMN k θ hw)
      (rightLim_sub_compositeInterp_mid P M hM₁ hMN k θ hw),
    ddgCoarseEnergyNormSq_sub_compositeInterp, ddgFineEnergyNormSq_sub_compositeInterp]

end CompositeInterp

/-- On the 4-cell uniform partition of `[0, 1]` with `k = 1`, `θ = 2 / 3`, and `w(x) = x^2`,
`leftLim (w - P^{(2/3)} w) (x_2) = -1/64 ≠ 0` (showing Remark 1 requires `coarseSubpartition`). -/
theorem leftLim_sub_upwindBiasedProj_mid_ne_zero :
    let P₄ := uniformUnitPartition 4 (by decide)
    leftLim ((fun x ↦ x ^ 2) - (upwindBiasedProj P₄ 1 (2 / 3) (fun x ↦ x ^ 2)).1)
      (P₄.node ⟨2, by decide⟩) = -1 / 64 ∧ (-1 / 64 : ℝ) ≠ 0 := by
  refine ⟨?_, by norm_num⟩
  let P₄ := uniformUnitPartition 4 (by decide)
  let w : ℝ → ℝ := fun x ↦ x ^ 2
  have hc3 : upwindBiasedCoeff P₄ 1 (2 / 3) w ⟨3, by decide⟩ = 0 :=
    upwindBiasedCoeff_of_ge P₄ 1 (2 / 3) w (by decide)
  have hc2 : upwindBiasedCoeff P₄ 1 (2 / 3) w ⟨2, by decide⟩ = 1 / 96 := by
    rw [upwindBiasedCoeff_of_lt P₄ 1 (2 / 3) w (by decide), hc3,
      rightLim_eq_of_continuous (continuous_pow 2),
      sub_eval_cellGaussRadauPoly_sq_one_castSucc P₄ ⟨3, by decide⟩,
      uniformUnitPartition_cellLen 4 (by decide)]; norm_num
  have hc1 : upwindBiasedCoeff P₄ 1 (2 / 3) w ⟨1, by decide⟩ = 1 / 64 := by
    rw [upwindBiasedCoeff_of_lt P₄ 1 (2 / 3) w (by decide), hc2,
      rightLim_eq_of_continuous (continuous_pow 2),
      sub_eval_cellGaussRadauPoly_sq_one_castSucc P₄ ⟨2, by decide⟩,
      uniformUnitPartition_cellLen 4 (by decide)]; norm_num
  rw [leftLim_sub_of_traces P₄
      (hasCellTraces_of_continuousOn_Icc P₄ (continuous_pow 2).continuousOn)
      (hasCellTraces_dgSpace P₄ _) (j := ⟨2, by decide⟩) (by decide),
    show (⟨2, by decide⟩ : Fin 5) = (⟨1, by decide⟩ : Fin 4).succ from rfl,
    leftLim_upwindBiasedProj_succ, hc1]; ring

end Papers.arxiv_2402_08912
