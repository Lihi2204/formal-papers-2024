module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01548.Preliminaries
public import Papers.arxiv_2406_01548.UniformDiscretization

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Approximation Bounds and Error Guarantees for Symbolic Q-Learning

Formalization of Section VI of `main.tex` (`arXiv:2406.01548v1`),
establishing finite-horizon and infinite-horizon sandwich inclusions, discretization-gap error
bounds, and $\varepsilon$-precision guarantees linking continuous Q-value iteration to finite
symbolic interval Q-value iteration under standard Lean axioms:

1. **Coverage compatibility and Q-initialization ordering (Assumption 4)**:
   step-reachability cell covering `symTrans_step_cov_of_lipschitz` from Lipschitz dynamics and
   cell radii, enabled-action cell covering `symEnabled_act_cov_of_const` for constant admissible
   input sets, and the Q-initialization ordering predicate `IsQInitOrdered` (`isQInitOrdered_zero`
   for zero initialization).
2. **Finite-horizon and optimal Q-value sandwich theorems (Theorem 3)**: inductive bracketing
   $\underline{q}^{(k)}(i, j) \le q^{(k)}(\xi, v) \le \overline{q}^{(k)}(i, j)$ for all
   iterations $k \in \mathbb{N}$ (`thm3_qValue_sandwich` and `thm3_qValue_sandwich_of_lipschitz`)
   and infinite-horizon limit $\underline{q}^\star(i, j) \le q^\star(\xi, v) \le
   \overline{q}^\star(i, j)$ for $0 \le \gamma < 1$ (`thm3_optQValue_sandwich`,
   `thm3_optQValue_sandwich_of_bellman`).
3. **Repaired discretization error bounds (Theorem 5)**:
   recursive discretization error gains `symQGapState` and `symQGapAction`, geometric steady-state
   bounds `symQGapState_le_div` and `symQGapAction_le_div`, finite-horizon continuous-to-symbolic
   and interval-gap bounds `repaired_thm5_qGap_bound`, and infinite-horizon optimal Q-value error
   bounds `repaired_thm5_optQGap_bound`.
4. **Repaired $\varepsilon$-precision corollary and benchmark witness (Corollary 3)**:
   `repaired_cor3_precision` and full non-vacuity witness `plant2D_approximation_witness` on the
   two-dimensional nonlinear control plant `plant2DDyn`.

## Main declarations

* Coverage & Assumption 4: `symTrans_step_cov_of_lipschitz`, `symEnabled_act_cov_of_const`,
  `IsQInitOrdered`, `isQInitOrdered_def`, `isQInitOrdered_iff`, `isQInitOrdered_zero`.
* Theorem 3 (Q-value sandwich): `thm3_qValue_sandwich`, `thm3_qValue_sandwich_of_lipschitz`,
  `thm3_optQValue_sandwich`, `thm3_optQValue_sandwich_of_bellman`.
* Repaired Theorem 5 (discretization error bounds): `symQGapState`, `symQGapAction`,
  `symQGap_nonneg`, `symQGapState_le_div`, `symQGapAction_le_div`, `repaired_thm5_qGap_bound`,
  `repaired_thm5_optQGap_bound`.
* Repaired Corollary 3 & benchmark witness: `repaired_cor3_precision`,
  `plant2D_approximation_witness`.

## Source correspondence

* Section VI, Assumption 4: `IsQInitOrdered`, `isQInitOrdered_zero`.
* Section VI, Theorem 3: `thm3_qValue_sandwich`,
  `thm3_qValue_sandwich_of_lipschitz`, `thm3_optQValue_sandwich`.
* Section VI, Theorem 5: `symQGapState`, `symQGapAction`,
  `repaired_thm5_qGap_bound`, `repaired_thm5_optQGap_bound`.
* Section VI, Corollary 3 (`\label{Cor3}`, `\label{Eq34}`–`\label{Eq35}`):
  `repaired_cor3_precision`.

## Formalization Notes

* In Section VI (`\label{THM3}`, `\label{Eq14}` of `arXiv:2406.01548v1`), the upper bound
  $q^{(k)}(\xi, v) \le \overline{q}^{(k)}(s, a)$ requires enabled-action cover compatibility
  (`hact_cov`: every concrete admissible action $v' \in \mathcal{A}(\xi')$ for $\xi' \in s_{i'}$
  lies in some symbolically enabled cell $a_{j'}$ with $j' \in E(i')$); `thm3_qValue_sandwich`
  makes this hypothesis explicit and `symEnabled_act_cov_of_const` discharges it automatically when
  $\mathcal{A}(\xi) = \mathcal{A}$ and every symbolic action cell is enabled.
* In Section VI (`\label{THM5}`, `\label{Cor3}` of `arXiv:2406.01548v1`), cell
  radii $(\eta, \mu)$ around centers yield cell diameters $(2\eta, 2\mu)$ and reachable-ball
  diameters $2(L_{f\xi}\eta + L_{fv}\mu)$, giving recursive error gains `symQGapState` and
  `symQGapAction` with factor $2$ on `(contQLipState, contQLipAction)`. Each one-sided distance
  $|q^{(k)}(\xi, v) - \overline{q}^{(k)}(i, j)|$ and
  $|\underline{q}^{(k)}(i, j) - q^{(k)}(\xi, v)|$ is bounded by
  $\mathrm{symQGapState}^{(k)}\eta + \mathrm{symQGapAction}^{(k)}\mu$, while the interval width
  $|\underline{q}^{(k)}(i, j) - \overline{q}^{(k)}(i, j)|$ is bounded by
  $2(\mathrm{symQGapState}^{(k)}\eta + \mathrm{symQGapAction}^{(k)}\mu)$ in
  `repaired_thm5_qGap_bound` and `repaired_cor3_precision`.
-/

@[expose] public section
noncomputable section

open Filter Finset
open scoped BigOperators Topology

namespace Papers.arxiv_2406_01548

/-! ### Section VI: Coverage Compatibility and Assumption 4 (Initial Q-Ordering) -/

section CoverageAndInitOrdering

variable {n m : ℕ} {ιS ιA : Type*}

/-- Step-reachability cell covering: under `IsDynamicsLipschitz S A_adm f Lfξ Lfv`, if `S` is
covered by `⋃ i, cellState i`, each `cellAction j` lies in `A_adm ξ` for `ξ ∈ cellState i`, and
each cell lies within radius `η` or `μ` of its center, then for every enabled symbolic pair
`(i, j)` and concrete `(ξ, v) ∈ cellState i ×ˢ cellAction j.1`, the successor `f ξ v` belongs
to `cellState i'` for some `i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1`.
-/
theorem symTrans_step_cov_of_lipschitz [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hcov : S = ⋃ i, cellState i)
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hcenterS : ∀ i, centerState i ∈ cellState i)
    (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ) :
    ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
      ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
        ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
          f ξ v ∈ cellState i' := by
  have hsubS : ∀ i, cellState i ⊆ S := fun i x hx ↦ hcov ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
  intro i j ξ hξ v hv
  have hreach := f_mem_reachBall hf (hsubS i hξ) (hsubS i (hcenterS i))
    (hsubA i j.1 ξ hξ hv) (hsubA i j.1 (centerState i) (hcenterS i) (hcenterA j.1))
    (hradS i ξ hξ) (hradA j.1 v hv)
  have hmemS : f ξ v ∈ S := (mem_symEnabled_iff.mp j.2) hreach
  obtain ⟨i', hi'⟩ := Set.mem_iUnion.mp (hcov ▸ hmemS)
  exact ⟨i', mem_symTrans_iff.mpr ⟨f ξ v, hi', hreach⟩, hi'⟩

/-- Enabled-action cell covering for constant admissible input sets: when `A_adm` equals a
constant set `A = ⋃ j, cellAction j` on `S` and all symbolic actions are enabled at every state
(`symEnabled ... i' = Finset.univ`), every concrete admissible action `v' ∈ A_adm ξ'` at
`ξ' ∈ cellState i'` belongs to `cellAction j'` for some `j' ∈ symEnabled ... i'`. -/
theorem symEnabled_act_cov_of_const [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hsubS : ∀ i', cellState i' ⊆ S) (hconst : ∀ ξ ∈ S, A_adm ξ = A)
    (hcovA : A = ⋃ j, cellAction j)
    (huniv : ∀ i', symEnabled S f Lfξ Lfv η μ centerState centerAction i' = Finset.univ) :
    ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j' := by
  intro i' ξ' hξ' v' hv'
  rw [hconst ξ' (hsubS i' hξ'), hcovA, Set.mem_iUnion] at hv'
  obtain ⟨j', hj'⟩ := hv'
  exact ⟨j', huniv i' ▸ Finset.mem_univ j', hj'⟩

/-- Assumption 4: initial Q-value ordering
$\underline{q}^{(0)}(i, j) \le q^{(0)}(\xi, v) \le \overline{q}^{(0)}(i, j)$ across every
enabled symbolic pair `(i, j)` and concrete pair `(ξ, v) ∈ cellState i ×ˢ cellAction j.1`. -/
def IsQInitOrdered [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (qMin₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ)
    (q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ) :
    Prop :=
  ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
    ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
      qMin₀ ⟨i, j⟩ ≤ q₀ ξ v ∧ q₀ ξ v ≤ qMax₀ ⟨i, j⟩

/-- Definitional unfolding of `IsQInitOrdered`. -/
theorem isQInitOrdered_def [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ)
    (qMin₀ : (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ)
    (q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ) :
    IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction qMin₀ q₀ qMax₀ ↔
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          qMin₀ ⟨i, j⟩ ≤ q₀ ξ v ∧ q₀ ξ v ≤ qMax₀ ⟨i, j⟩ := Iff.rfl

/-- Pointwise characterization of `IsQInitOrdered`. -/
@[simp, grind =]
theorem isQInitOrdered_iff [Fintype ιA]
    {S : Set (Fin n → ℝ)} {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    {qMin₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    {q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ} :
    IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction qMin₀ q₀ qMax₀ ↔
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          qMin₀ ⟨i, j⟩ ≤ q₀ ξ v ∧ q₀ ξ v ≤ qMax₀ ⟨i, j⟩ := Iff.rfl

/-- Lower initial Q-bound extracted from `IsQInitOrdered`. -/
theorem IsQInitOrdered.lower [Fintype ιA]
    {S : Set (Fin n → ℝ)} {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    {qMin₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    {q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    (hord : IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction
      qMin₀ q₀ qMax₀)
    {i : ιS} {j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}}
    {ξ : Fin n → ℝ} (hξ : ξ ∈ cellState i) {v : Fin m → ℝ} (hv : v ∈ cellAction j.1) :
    qMin₀ ⟨i, j⟩ ≤ q₀ ξ v := (hord i j ξ hξ v hv).1

/-- Upper initial Q-bound extracted from `IsQInitOrdered`. -/
theorem IsQInitOrdered.upper [Fintype ιA]
    {S : Set (Fin n → ℝ)} {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    {qMin₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    {q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    (hord : IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction
      qMin₀ q₀ qMax₀)
    {i : ιS} {j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}}
    {ξ : Fin n → ℝ} (hξ : ξ ∈ cellState i) {v : Fin m → ℝ} (hv : v ∈ cellAction j.1) :
    q₀ ξ v ≤ qMax₀ ⟨i, j⟩ := (hord i j ξ hξ v hv).2

/-- Zero initializations `(fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ 0)` satisfy `IsQInitOrdered`. -/
theorem isQInitOrdered_zero [Fintype ιA]
    (S : Set (Fin n → ℝ)) (cellState : ιS → Set (Fin n → ℝ)) (cellAction : ιA → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv η μ : ℝ)
    (centerState : ιS → Fin n → ℝ) (centerAction : ιA → Fin m → ℝ) :
    IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction
      (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) :=
  fun _ _ _ _ _ _ ↦ ⟨le_rfl, le_rfl⟩

end CoverageAndInitOrdering

/-! ### Section VI: Theorem 3 (Q-Value Sandwich Inclusions) -/

section Theorem3Sandwich

variable {n m : ℕ} {ιS ιA : Type*}

/-- Theorem 3: for all iterations `k : ℕ`, enabled symbolic
pairs `(i, j)`, and continuous pairs `(ξ, v) ∈ cellState i ×ˢ cellAction j.1`, continuous
Q-value iteration `contQIter` is bracketed between lower and upper symbolic Q-value iterations:
$\underline{q}^{(k)}(i, j) \le q^{(k)}(\xi, v) \le \overline{q}^{(k)}(i, j)$. -/
theorem thm3_qValue_sandwich [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv Lgξ Lgv η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hneA : ∀ j, (cellAction j).Nonempty) (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j')
    (hq_bdd : ∀ k : ℕ, ∀ ξ ∈ S,
      BddAbove ((fun v ↦ contQIter f g A_adm γ q₀ k ξ v) '' A_adm ξ))
    {qMin₀ qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    (hq₀_ord : IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction
      qMin₀ q₀ qMax₀) :
    ∀ k : ℕ, ∀ i : ιS,
      ∀ j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i},
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMin₀ k ⟨i, j⟩ ≤
            contQIter f g A_adm γ q₀ k ξ v ∧
          contQIter f g A_adm γ q₀ k ξ v ≤
            symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMax₀ k ⟨i, j⟩ := by
  intro k
  induction k with
  | zero =>
      intro i j ξ hξ v hv
      exact hq₀_ord i j ξ hξ v hv
  | succ k ih =>
      intro i j ξ hξ v hv
      have hξS : ξ ∈ S := hsubS i hξ
      have hvA : v ∈ A_adm ξ := hsubA i j.1 ξ hξ hv
      have hfxS : f ξ v ∈ S := hinv ξ hξS v hvA
      have hrew := symRewardMin_le_reward_le_symRewardMax hg (hcompS i) (hcompA j.1)
        (hsubS i) (hsubA i j.1) hξ hv
      obtain ⟨i', hi', hfx_i'⟩ := hstep_cov i j ξ hξ v hv
      refine ⟨?_, ?_⟩
      · obtain ⟨j', _, hj'_max⟩ := Finset.exists_max_image
          (symEnabled S f Lfξ Lfv η μ centerState centerAction i').attach
          (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ qMin₀ k ⟨i', j''⟩)
          (hE i').attach
        obtain ⟨v', hv'⟩ := hneA j'.1
        have hv'A : v' ∈ A_adm (f ξ v) := hsubA i' j'.1 (f ξ v) hfx_i' hv'
        have hih_lo := (ih i' j' (f ξ v) hfx_i' v' hv').1
        have hle_cont : contQIter f g A_adm γ q₀ k (f ξ v) v' ≤
            sSup ((fun u ↦ contQIter f g A_adm γ q₀ k (f ξ v) u) '' A_adm (f ξ v)) :=
          le_csSup (hq_bdd k (f ξ v) hfxS) ⟨v', hv'A, rfl⟩
        have hsup_eq : (symEnabled S f Lfξ Lfv η μ centerState centerAction i').attach.sup'
            (hE i').attach
            (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMin₀ k ⟨i', j''⟩) =
            symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMin₀ k ⟨i', j'⟩ :=
          le_antisymm (Finset.sup'_le _ _ fun j'' hj'' ↦ hj'_max j'' hj'')
            (Finset.le_sup'
              (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                centerAction hE hΔ γ qMin₀ k ⟨i', j''⟩)
              (Finset.mem_attach _ j'))
        have hinf_le : (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).inf'
            (hΔ i j.1 j.2)
            (fun i'' ↦ (symEnabled S f Lfξ Lfv η μ centerState centerAction i'').attach.sup'
              (hE i'').attach
              (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                centerAction hE hΔ γ qMin₀ k ⟨i'', j''⟩)) ≤
            symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMin₀ k ⟨i', j'⟩ :=
          (Finset.inf'_le _ hi').trans_eq hsup_eq
        rw [symMinQIter_succ, contQIter_succ]
        have hmul := mul_le_mul_of_nonneg_left (hinf_le.trans (hih_lo.trans hle_cont)) hγ
        linarith [hrew.1]
      · have hsup_le : sSup ((fun u ↦ contQIter f g A_adm γ q₀ k (f ξ v) u) '' A_adm (f ξ v)) ≤
            (symEnabled S f Lfξ Lfv η μ centerState centerAction i').attach.sup'
              (hE i').attach
              (fun j' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
                hE hΔ γ qMax₀ k ⟨i', j'⟩) := by
          refine csSup_le ((hne_adm (f ξ v) hfxS).image _) ?_
          rintro _ ⟨u, hu, rfl⟩
          obtain ⟨j', hj', huj'⟩ := hact_cov i' (f ξ v) hfx_i' u hu
          exact (ih i' ⟨j', hj'⟩ (f ξ v) hfx_i' u huj').2.trans
            (Finset.le_sup' (fun j'' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ
              centerState centerAction hE hΔ γ qMax₀ k ⟨i', j''⟩)
              (Finset.mem_attach _ ⟨j', hj'⟩))
        have hle_outer := Finset.le_sup'
          (fun i'' ↦ (symEnabled S f Lfξ Lfv η μ centerState centerAction i'').attach.sup'
            (hE i'').attach
            (fun j' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMax₀ k ⟨i'', j'⟩)) hi'
        rw [contQIter_succ, symMaxQIter_succ]
        have hmul := mul_le_mul_of_nonneg_left (hsup_le.trans hle_outer) hγ
        linarith [hrew.2]

/-- Lipschitz-regularity version of Theorem 3 inferring
`BddAbove` of `contQIter` automatically via `contQIter_bddAbove`. -/
theorem thm3_qValue_sandwich_of_lipschitz [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp_adm : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hneA : ∀ j, (cellAction j).Nonempty) (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j')
    {qMin₀ qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    (hq₀_ord : IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction
      qMin₀ q₀ qMax₀) :
    ∀ k : ℕ, ∀ i : ιS,
      ∀ j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i},
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMin₀ k ⟨i, j⟩ ≤
            contQIter f g A_adm γ q₀ k ξ v ∧
          contQIter f g A_adm γ q₀ k ξ v ≤
            symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMax₀ k ⟨i, j⟩ :=
  thm3_qValue_sandwich hγ hinv hne_adm hg hsubS hcompS hneA hcompA hsubA hE hΔ hstep_cov
    hact_cov (fun k _ hξ ↦ contQIter_bddAbove hγ hinv hne_adm hcomp_adm hf hA hg hq₀ k hξ) hq₀_ord

/-- Infinite-horizon Theorem 3: for `0 ≤ γ < 1` on compact state-action sets,
any bounded continuous solution `qStar` of the continuous Bellman optimality equation is bracketed
between `symMinOptQValue` and `symMaxOptQValue`:
$\underline{q}^\star(i, j) \le q^\star(\xi, v) \le \overline{q}^\star(i, j)$. -/
theorem thm3_optQValue_sandwich_of_bellman [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp_adm : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hneA : ∀ j, (cellAction j).Nonempty) (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j')
    (hq_bdd : ∃ M : ℝ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |qStar ξ v| ≤ M)
    (hq_bell : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
      qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A_adm (f ξ v))) :
    ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
      ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
        symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ hγ₀ hγ₁ ⟨i, j⟩ ≤ qStar ξ v ∧
          qStar ξ v ≤ symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState
            centerAction hE hΔ hγ₀ hγ₁ ⟨i, j⟩ := by
  obtain ⟨Mg, hMg, hg_bound⟩ := exists_admissible_reward_bound_of_compact hS hAcomp hsub hg
  obtain ⟨qLim, ⟨C, _, hrate⟩, _, _, _, _, huniq⟩ := exists_contOptQ_limit hγ₀ hγ₁ hinv hne_adm
    hcomp_adm hf hA hg (isQInitLipschitz_zero S A_adm) hMg le_rfl hg_bound
    (fun _ _ _ _ ↦ by simp)
  have hsand := thm3_qValue_sandwich_of_lipschitz hγ₀ hinv hne_adm hcomp_adm hf hA hg
    (isQInitLipschitz_zero S A_adm) hsubS hcompS hneA hcompA hsubA hE hΔ hstep_cov hact_cov
    (isQInitOrdered_zero S cellState cellAction f Lfξ Lfv η μ centerState centerAction)
  intro i j ξ hξ v hv
  have hξS : ξ ∈ S := hsubS i hξ
  have hvA : v ∈ A_adm ξ := hsubA i j.1 ξ hξ hv
  have hq_eq : qStar ξ v = qLim ξ v := huniq qStar hq_bdd hq_bell ξ hξS v hvA
  have ht_cont : Tendsto (fun k ↦ contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v)
      atTop (𝓝 (qStar ξ v)) := by
    rw [hq_eq]
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ hrate k ξ hξS v hvA) ?_)
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁)
  have ht_min : Tendsto
      (fun k ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩)
      atTop (𝓝 (symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ ⟨i, j⟩)) :=
    (tendsto_pi_nhds.mp (symMinQIter_tendsto S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hE hΔ hγ₀ hγ₁ (fun _ ↦ 0))) ⟨i, j⟩
  have ht_max : Tendsto
      (fun k ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩)
      atTop (𝓝 (symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ ⟨i, j⟩)) :=
    (tendsto_pi_nhds.mp (symMaxQIter_tendsto S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hE hΔ hγ₀ hγ₁ (fun _ ↦ 0))) ⟨i, j⟩
  exact ⟨le_of_tendsto_of_tendsto' ht_min ht_cont fun k ↦ (hsand k i j ξ hξ v hv).1,
    le_of_tendsto_of_tendsto' ht_cont ht_max fun k ↦ (hsand k i j ξ hξ v hv).2⟩

/-- Infinite-horizon Theorem 3: existence of the unique
continuous optimal Q-function `qStar` from `exists_contOptQ_limit_of_compact` satisfying
$\underline{q}^\star(i, j) \le q^\star(\xi, v) \le \overline{q}^\star(i, j)$. -/
theorem thm3_optQValue_sandwich [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp_adm : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hneA : ∀ j, (cellAction j).Nonempty) (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j') :
    ∃ qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
      (∀ ξ ∈ S, ContinuousOn (fun v ↦ qStar ξ v) (A_adm ξ)) ∧
      (∀ ξ ∈ S, ∃ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ, qStar ξ v' ≤ qStar ξ v) ∧
      (∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
        qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A_adm (f ξ v))) ∧
      (∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ hγ₀ hγ₁ ⟨i, j⟩ ≤ qStar ξ v ∧
            qStar ξ v ≤ symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState
              centerAction hE hΔ hγ₀ hγ₁ ⟨i, j⟩) := by
  obtain ⟨qStar, ⟨C, hC, hrate⟩, _, hcont, hattain, hbell⟩ :=
    exists_contOptQ_limit_of_compact hγ₀ hγ₁ hS hAcomp hsub hinv hne_adm hcomp_adm hf hA hg
      (isQInitLipschitz_zero S A_adm)
  have hbdd : ∃ M : ℝ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |qStar ξ v| ≤ M := by
    refine ⟨C, fun ξ hξ v hv ↦ ?_⟩
    have h0 := hrate 0 ξ hξ v hv
    rw [contQIter_zero, pow_zero, mul_one, zero_sub, abs_neg] at h0
    exact h0
  exact ⟨qStar, hcont, hattain, hbell,
    thm3_optQValue_sandwich_of_bellman hγ₀ hγ₁ hS hAcomp hsub hinv hne_adm hcomp_adm hf hA hg
      hsubS hcompS hneA hcompA hsubA hE hΔ hstep_cov hact_cov hbdd hbell⟩

end Theorem3Sandwich

/-! ### Section VI: Repaired Theorem 5 (Discretization Error Bounds) -/

section RepairedTheorem5

variable {n m : ℕ} {ιS ιA : Type*}

/-- Recursive state-discretization error gain `symQGapState` for symbolic Q-iteration:
`0 ↦ Mξ₀`, `k + 1 ↦ γ * symQGapState ... k + 2 * contQLipState ... (k + 1)`. -/
def symQGapState (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ : ℝ) : ℕ → ℝ
  | 0 => Mξ₀
  | k + 1 =>
      γ * symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k +
        2 * contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1)

/-- Definitional unfolding of `symQGapState`. -/
theorem symQGapState_def (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ : ℝ) :
    symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ =
      Nat.rec Mξ₀ (fun k prev ↦
        γ * prev + 2 * contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1)) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [symQGapState, ih]

/-- Base value of `symQGapState` at `k = 0`. -/
@[simp, grind =]
theorem symQGapState_zero (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ : ℝ) :
    symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ 0 = Mξ₀ := rfl

/-- Step recurrence for `symQGapState` at `k + 1`. -/
@[simp, grind =]
theorem symQGapState_succ (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ : ℝ) (k : ℕ) :
    symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ (k + 1) =
      γ * symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k +
        2 * contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) := rfl

/-- Recursive action-discretization error gain `symQGapAction` for symbolic Q-iteration:
`0 ↦ Mv₀`, `k + 1 ↦ γ * symQGapAction ... k + 2 * contQLipAction ... (k + 1)`. -/
def symQGapAction (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ : ℝ) : ℕ → ℝ
  | 0 => Mv₀
  | k + 1 =>
      γ * symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k +
        2 * contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1)

/-- Definitional unfolding of `symQGapAction`. -/
theorem symQGapAction_def (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ : ℝ) :
    symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ =
      Nat.rec Mv₀ (fun k prev ↦
        γ * prev + 2 * contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1)) := by
  funext k; induction k with
  | zero => rfl
  | succ k ih => simp only [symQGapAction, ih]

/-- Base value of `symQGapAction` at `k = 0`. -/
@[simp, grind =]
theorem symQGapAction_zero (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ : ℝ) :
    symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ 0 = Mv₀ := rfl

/-- Step recurrence for `symQGapAction` at `k + 1`. -/
@[simp, grind =]
theorem symQGapAction_succ (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ : ℝ) (k : ℕ) :
    symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ (k + 1) =
      γ * symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k +
        2 * contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) := rfl

/-- Nonnegativity of `symQGapState` and `symQGapAction` when all parameters are nonnegative. -/
theorem symQGap_nonneg {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ Mv₀ : ℝ}
    (hγ : 0 ≤ γ) (hLfξ : 0 ≤ Lfξ) (hLfv : 0 ≤ Lfv) (hLA : 0 ≤ LA)
    (hLgξ : 0 ≤ Lgξ) (hLgv : 0 ≤ Lgv) (hLξ₀ : 0 ≤ Lξ₀) (hLv₀ : 0 ≤ Lv₀)
    (hMξ₀ : 0 ≤ Mξ₀) (hMv₀ : 0 ≤ Mv₀) :
    ∀ k : ℕ, 0 ≤ symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k ∧
      0 ≤ symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k
  | 0 => ⟨hMξ₀, hMv₀⟩
  | k + 1 => by
      obtain ⟨ihξ, ihv⟩ := symQGap_nonneg hγ hLfξ hLfv hLA hLgξ hLgv hLξ₀ hLv₀ hMξ₀ hMv₀ k
      have hlip := contQLip_nonneg hγ hLfξ hLfv hLA hLgξ hLgv hLξ₀ hLv₀ (k + 1)
      rw [symQGapState_succ, symQGapAction_succ]
      exact ⟨by positivity [hlip.1], by positivity [hlip.2]⟩

/-- Geometric steady-state upper bound on `symQGapState` when `0 ≤ γ < 1`, `Mξ₀ = 0`, and
`contQLipState ... t ≤ LξBound` for all `t`. -/
theorem symQGapState_le_div {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ LξBound : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hLξ : 0 ≤ LξBound)
    (hbound : ∀ t : ℕ, contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ t ≤ LξBound) :
    ∀ k : ℕ, symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ 0 k ≤ 2 * LξBound / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  intro k
  induction k with
  | zero =>
      rw [symQGapState_zero]
      positivity
  | succ k ih =>
      rw [symQGapState_succ]
      have h1 := mul_le_mul_of_nonneg_left ih hγ₀
      have h2 := hbound (k + 1)
      have heq : γ * (2 * LξBound / (1 - γ)) + 2 * LξBound = 2 * LξBound / (1 - γ) := by
        field_simp [h1γ.ne']
        ring
      linarith

/-- Geometric steady-state upper bound on `symQGapAction` when `0 ≤ γ < 1`, `Mv₀ = 0`, and
`contQLipAction ... t ≤ LvBound` for all `t`. -/
theorem symQGapAction_le_div {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ LvBound : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hLv : 0 ≤ LvBound)
    (hbound : ∀ t : ℕ, contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ t ≤ LvBound) :
    ∀ k : ℕ, symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ 0 k ≤ 2 * LvBound / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  intro k
  induction k with
  | zero =>
      rw [symQGapAction_zero]
      positivity
  | succ k ih =>
      rw [symQGapAction_succ]
      have h1 := mul_le_mul_of_nonneg_left ih hγ₀
      have h2 := hbound (k + 1)
      have heq : γ * (2 * LvBound / (1 - γ)) + 2 * LvBound = 2 * LvBound / (1 - γ) := by
        field_simp [h1γ.ne']
        ring
      linarith

private lemma reachBall_pair_dist {n m : ℕ} {ιS ιA : Type*}
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv η μ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) {i : ιS} {j : ιA}
    (hsubS : cellState i ⊆ S) (hsubA : ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hcenterS : centerState i ∈ cellState i) (hcenterA : centerAction j ∈ cellAction j)
    (hradS : ∀ x ∈ cellState i, ‖x - centerState i‖ ≤ η)
    (hradA : ∀ u ∈ cellAction j, ‖u - centerAction j‖ ≤ μ)
    {ξ xhat : Fin n → ℝ} (hξ : ξ ∈ cellState i) {v : Fin m → ℝ} (hv : v ∈ cellAction j)
    (hxhat : xhat ∈ reachBall f Lfξ Lfv η μ centerState centerAction i j) :
    ‖xhat - f ξ v‖ ≤ 2 * (Lfξ * η + Lfv * μ) := by
  rw [mem_reachBall_iff_norm] at hxhat
  have hlip := hf.bound (hsubS hξ) (hsubS hcenterS) (hsubA ξ hξ hv)
    (hsubA (centerState i) hcenterS hcenterA)
  have h1 := mul_le_mul_of_nonneg_left (hradS ξ hξ) hf.nonneg_state
  have h2 := mul_le_mul_of_nonneg_left (hradA v hv) hf.nonneg_action
  have htri := norm_sub_le_norm_sub_add_norm_sub xhat (f (centerState i) (centerAction j)) (f ξ v)
  rw [norm_sub_rev (f (centerState i) (centerAction j)) (f ξ v)] at htri
  linarith

private lemma bellman_q_spread {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ η μ : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp_adm : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (k : ℕ) {x₁ x₂ : Fin n → ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    {u₁ : Fin m → ℝ} (hu₁ : u₁ ∈ A_adm x₁)
    (hdist : ‖x₁ - x₂‖ ≤ 2 * (Lfξ * η + Lfv * μ)) :
    ∃ u₂ ∈ A_adm x₂,
      contQIter f g A_adm γ q₀ k x₁ u₁ - contQIter f g A_adm γ q₀ k x₂ u₂ ≤
        (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
          contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) *
          (2 * (Lfξ * η + Lfv * μ)) := by
  have hnonneg := contQLip_nonneg hγ hf.nonneg_state hf.nonneg_action hA.nonneg
    hg.nonneg_state hg.nonneg_action hq₀.1 hq₀.2.1 k
  have hC : 0 ≤ contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
      contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA :=
    add_nonneg hnonneg.1 (mul_nonneg hnonneg.2 hA.nonneg)
  obtain ⟨u₂, hu₂, hu₂_dist⟩ := hA.exists_near hx₁ hx₂ hu₁
  have hqlip := (le_abs_self _).trans
    (contQIter_lipschitz (g := g) (q₀ := q₀) hγ hinv hne_adm hcomp_adm hf hA hg hq₀
      k hx₁ hx₂ hu₁ hu₂)
  have hact := mul_le_mul_of_nonneg_left hu₂_dist hnonneg.2
  have hstep : contQIter f g A_adm γ q₀ k x₁ u₁ - contQIter f g A_adm γ q₀ k x₂ u₂ ≤
      (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
        contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * ‖x₁ - x₂‖ := by
    linarith
  exact ⟨u₂, hu₂, hstep.trans (mul_le_mul_of_nonneg_left hdist hC)⟩

/-- Repaired Theorem 5: finite-horizon continuous-to-symbolic
and symbolic-interval approximation error bounds in terms of `symQGapState` and `symQGapAction`.
Each one-sided distance $|q^{(k)}(\xi, v) - \overline{q}^{(k)}(i, j)|$ and
$|\underline{q}^{(k)}(i, j) - q^{(k)}(\xi, v)|$ is bounded by
$\mathrm{symQGapState}^{(k)}\eta + \mathrm{symQGapAction}^{(k)}\mu$, and the symbolic interval
gap $|\underline{q}^{(k)}(i, j) - \overline{q}^{(k)}(i, j)|$ is bounded by
$2(\mathrm{symQGapState}^{(k)}\eta + \mathrm{symQGapAction}^{(k)}\mu)$. -/
theorem repaired_thm5_qGap_bound [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ Mv₀ η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp_adm : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hcenterS : ∀ i, centerState i ∈ cellState i)
    (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j')
    {qMin₀ qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    (hq₀_ord : IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction
      qMin₀ q₀ qMax₀)
    (hq₀_gap :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        qMax₀ ⟨i, j⟩ - qMin₀ ⟨i, j⟩ ≤ Mξ₀ * η + Mv₀ * μ) :
    ∀ k : ℕ, ∀ i : ιS,
      ∀ j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i},
        |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ qMin₀ k ⟨i, j⟩ -
          symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ qMax₀ k ⟨i, j⟩| ≤
          2 * (symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
            symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ) ∧
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          |contQIter f g A_adm γ q₀ k ξ v -
            symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMax₀ k ⟨i, j⟩| ≤
            symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
              symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ ∧
          |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMin₀ k ⟨i, j⟩ -
            contQIter f g A_adm γ q₀ k ξ v| ≤
            symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
              symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ := by
  have hneS : ∀ i, (cellState i).Nonempty := fun i ↦ ⟨centerState i, hcenterS i⟩
  have hneA : ∀ j, (cellAction j).Nonempty := fun j ↦ ⟨centerAction j, hcenterA j⟩
  have hsand := thm3_qValue_sandwich_of_lipschitz hγ hinv hne_adm hcomp_adm hf hA hg hq₀
    hsubS hcompS hneA hcompA hsubA hE hΔ hstep_cov hact_cov hq₀_ord
  have hdiff : ∀ k : ℕ, ∀ i : ιS,
      ∀ j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i},
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMax₀ k ⟨i, j⟩ - contQIter f g A_adm γ q₀ k ξ v ≤
            symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
              symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ ∧
          contQIter f g A_adm γ q₀ k ξ v -
            symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMin₀ k ⟨i, j⟩ ≤
            symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
              symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ := by
    intro k
    induction k with
    | zero =>
        intro i j ξ hξ v hv
        have hlo := hq₀_ord.lower hξ hv
        have hhi := hq₀_ord.upper hξ hv
        have hgap := hq₀_gap i j
        simp only [symMaxQIter_zero, symMinQIter_zero, contQIter_zero,
          symQGapState_zero, symQGapAction_zero]
        exact ⟨by linarith, by linarith⟩
    | succ k ih =>
        intro i j ξ hξ v hv
        have hξS : ξ ∈ S := hsubS i hξ
        have hvA : v ∈ A_adm ξ := hsubA i j.1 ξ hξ hv
        have hfxS : f ξ v ∈ S := hinv ξ hξS v hvA
        have hrew_bd := symRewardMin_le_reward_le_symRewardMax hg (hcompS i) (hcompA j.1)
          (hsubS i) (hsubA i j.1) hξ hv
        have hrew_sp := symRewardMax_sub_symRewardMin_le hg (hneS i) (hcompS i) (hneA j.1)
          (hcompA j.1) (hsubS i) (hsubA i j.1) (hradS i) (hradA j.1)
        have hbdd_cont := contQIter_bddAbove (g := g) (q₀ := q₀)
          hγ hinv hne_adm hcomp_adm hf hA hg hq₀ k hfxS
        have hrec_eq :
            2 * (Lgξ * η + Lgv * μ) + γ * (
              (symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
                symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ) +
              (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
                contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) *
                (2 * (Lfξ * η + Lfv * μ))) =
            symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ (k + 1) * η +
              symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ (k + 1) * μ := by
          simp only [symQGapState_succ, symQGapAction_succ,
            contQLipState_succ, contQLipAction_succ]
          ring
        refine ⟨?_, ?_⟩
        · obtain ⟨i', hi', hi'_max⟩ :=
            (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).exists_max_image
              (fun i'' ↦ (symEnabled S f Lfξ Lfv η μ centerState centerAction i'').attach.sup'
                (hE i'').attach
                (fun j'' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                  centerAction hE hΔ γ qMax₀ k ⟨i'', j''⟩))
              (hΔ i j.1 j.2)
          obtain ⟨j', _, hj'_max⟩ := Finset.exists_max_image
            (symEnabled S f Lfξ Lfv η μ centerState centerAction i').attach
            (fun j'' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState
              centerAction hE hΔ γ qMax₀ k ⟨i', j''⟩)
            (hE i').attach
          obtain ⟨xhat, hxhat_i', hxhat_ball⟩ := mem_symTrans_iff.mp hi'
          have hdist_hat := reachBall_pair_dist hf (hsubS i) (hsubA i j.1) (hcenterS i)
            (hcenterA j.1) (hradS i) (hradA j.1) hξ hv hxhat_ball
          have hvhat_adm : centerAction j'.1 ∈ A_adm xhat :=
            hsubA i' j'.1 xhat hxhat_i' (hcenterA j'.1)
          obtain ⟨u', hu'_adm, hq_spread⟩ := bellman_q_spread (g := g) (q₀ := q₀)
            hγ hinv hne_adm hcomp_adm hf hA hg hq₀ k (hsubS i' hxhat_i') hfxS
            hvhat_adm hdist_hat
          have hih_hi := (ih i' j' xhat hxhat_i' (centerAction j'.1) (hcenterA j'.1)).1
          have hle_sup : contQIter f g A_adm γ q₀ k (f ξ v) u' ≤
              sSup ((fun u ↦ contQIter f g A_adm γ q₀ k (f ξ v) u) '' A_adm (f ξ v)) :=
            le_csSup hbdd_cont ⟨u', hu'_adm, rfl⟩
          have hsup_j : (symEnabled S f Lfξ Lfv η μ centerState centerAction i').attach.sup'
              (hE i').attach
              (fun j'' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                centerAction hE hΔ γ qMax₀ k ⟨i', j''⟩) =
              symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
                hE hΔ γ qMax₀ k ⟨i', j'⟩ :=
            le_antisymm (Finset.sup'_le _ _ fun j'' hj'' ↦ hj'_max j'' hj'')
              (Finset.le_sup'
                (fun j'' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                  centerAction hE hΔ γ qMax₀ k ⟨i', j''⟩)
                (Finset.mem_attach _ j'))
          have hsup_i : (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).sup'
              (hΔ i j.1 j.2)
              (fun i'' ↦ (symEnabled S f Lfξ Lfv η μ centerState centerAction i'').attach.sup'
                (hE i'').attach
                (fun j'' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                  centerAction hE hΔ γ qMax₀ k ⟨i'', j''⟩)) =
              symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
                hE hΔ γ qMax₀ k ⟨i', j'⟩ :=
            (le_antisymm (Finset.sup'_le _ _ fun i'' hi'' ↦ hi'_max i'' hi'')
              (Finset.le_sup'
                (fun i'' ↦ (symEnabled S f Lfξ Lfv η μ centerState centerAction i'').attach.sup'
                  (hE i'').attach
                  (fun j'' ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                    centerAction hE hΔ γ qMax₀ k ⟨i'', j''⟩))
                hi')).trans hsup_j
          rw [symMaxQIter_succ, contQIter_succ, hsup_i]
          have hfut : symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
                hE hΔ γ qMax₀ k ⟨i', j'⟩ -
              sSup ((fun u ↦ contQIter f g A_adm γ q₀ k (f ξ v) u) '' A_adm (f ξ v)) ≤
              (symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
                symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ) +
              (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
                contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) *
                (2 * (Lfξ * η + Lfv * μ)) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left hfut hγ
          linarith [hrew_bd.1, hrew_sp, hrec_eq]
        · obtain ⟨uStar, huStar_adm, huStar_max⟩ := exists_mem_attains_contQIter
            (g := g) (q₀ := q₀) hγ hinv hne_adm hcomp_adm hf hA hg hq₀ k hfxS
          have hsup_eq := sSup_contQIter_eq_of_isMaxOn hbdd_cont huStar_adm huStar_max
          obtain ⟨i_, hi_, hi__min⟩ :=
            (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).exists_min_image
              (fun i'' ↦ (symEnabled S f Lfξ Lfv η μ centerState centerAction i'').attach.sup'
                (hE i'').attach
                (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                  centerAction hE hΔ γ qMin₀ k ⟨i'', j''⟩))
              (hΔ i j.1 j.2)
          obtain ⟨xtilde, hxtilde_i_, hxtilde_ball⟩ := mem_symTrans_iff.mp hi_
          have hdist_tilde : ‖f ξ v - xtilde‖ ≤ 2 * (Lfξ * η + Lfv * μ) := by
            rw [norm_sub_rev]
            exact reachBall_pair_dist hf (hsubS i) (hsubA i j.1) (hcenterS i) (hcenterA j.1)
              (hradS i) (hradA j.1) hξ hv hxtilde_ball
          obtain ⟨vtilde, hvtilde_adm, hq_spread⟩ := bellman_q_spread (g := g) (q₀ := q₀)
            hγ hinv hne_adm hcomp_adm hf hA hg hq₀ k hfxS (hsubS i_ hxtilde_i_)
            huStar_adm hdist_tilde
          obtain ⟨j_, hj_, hvtilde_j_⟩ := hact_cov i_ xtilde hxtilde_i_ vtilde hvtilde_adm
          have hih_lo := (ih i_ ⟨j_, hj_⟩ xtilde hxtilde_i_ vtilde hvtilde_j_).2
          have hle_j : symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
                hE hΔ γ qMin₀ k ⟨i_, ⟨j_, hj_⟩⟩ ≤
              (symEnabled S f Lfξ Lfv η μ centerState centerAction i_).attach.sup'
                (hE i_).attach
                (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                  centerAction hE hΔ γ qMin₀ k ⟨i_, j''⟩) :=
            Finset.le_sup'
              (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                centerAction hE hΔ γ qMin₀ k ⟨i_, j''⟩)
              (Finset.mem_attach _ ⟨j_, hj_⟩)
          have hinf_i : (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1).inf'
              (hΔ i j.1 j.2)
              (fun i'' ↦ (symEnabled S f Lfξ Lfv η μ centerState centerAction i'').attach.sup'
                (hE i'').attach
                (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                  centerAction hE hΔ γ qMin₀ k ⟨i'', j''⟩)) =
              (symEnabled S f Lfξ Lfv η μ centerState centerAction i_).attach.sup'
                (hE i_).attach
                (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                  centerAction hE hΔ γ qMin₀ k ⟨i_, j''⟩) :=
            le_antisymm (Finset.inf'_le _ hi_)
              (Finset.le_inf' _ _ fun i'' hi'' ↦ hi__min i'' hi'')
          rw [contQIter_succ, symMinQIter_succ, hsup_eq, hinf_i]
          have hfut : contQIter f g A_adm γ q₀ k (f ξ v) uStar -
              (symEnabled S f Lfξ Lfv η μ centerState centerAction i_).attach.sup'
                (hE i_).attach
                (fun j'' ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState
                  centerAction hE hΔ γ qMin₀ k ⟨i_, j''⟩) ≤
              (symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
                symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ) +
              (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
                contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) *
                (2 * (Lfξ * η + Lfv * μ)) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left hfut hγ
          linarith [hrew_bd.2, hrew_sp, hrec_eq]
  intro k i j
  refine ⟨?_, fun ξ hξ v hv ↦ ?_⟩
  · obtain ⟨hs_lo, hs_hi⟩ := hsand k i j (centerState i) (hcenterS i) (centerAction j.1)
      (hcenterA j.1)
    obtain ⟨hd_hi, hd_lo⟩ := hdiff k i j (centerState i) (hcenterS i) (centerAction j.1)
      (hcenterA j.1)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs_lo.trans hs_hi))]
    linarith
  · obtain ⟨hs_lo, hs_hi⟩ := hsand k i j ξ hξ v hv
    obtain ⟨hd_hi, hd_lo⟩ := hdiff k i j ξ hξ v hv
    exact ⟨by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_hi)],
      by rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_lo)]⟩

/-- Infinite-horizon Repaired Theorem 5: when `0 ≤ γ < 1` and the continuous
Lipschitz sequences are uniformly bounded by `LξBound` and `LvBound`, the optimal continuous
Q-function `qStar` and optimal symbolic Q-functions `symMinOptQValue`, `symMaxOptQValue` satisfy
steady-state discretization error bounds. -/
theorem repaired_thm5_optQGap_bound [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv LξBound LvBound η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp_adm : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hcenterS : ∀ i, centerState i ∈ cellState i)
    (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j')
    (hη : 0 ≤ η) (hμ : 0 ≤ μ) (hLξ : 0 ≤ LξBound) (hLv : 0 ≤ LvBound)
    (hLξ_bd : ∀ t : ℕ, contQLipState γ Lfξ Lfv LA Lgξ Lgv 0 0 t ≤ LξBound)
    (hLv_bd : ∀ t : ℕ, contQLipAction γ Lfξ Lfv LA Lgξ Lgv 0 0 t ≤ LvBound) :
    ∃ qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
      (∀ ξ ∈ S, ContinuousOn (fun v ↦ qStar ξ v) (A_adm ξ)) ∧
      (∀ ξ ∈ S, ∃ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ, qStar ξ v' ≤ qStar ξ v) ∧
      (∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
        qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A_adm (f ξ v))) ∧
      (∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        |symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ hγ₀ hγ₁ ⟨i, j⟩ -
          symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ hγ₀ hγ₁ ⟨i, j⟩| ≤
          2 * ((2 * LξBound / (1 - γ)) * η + (2 * LvBound / (1 - γ)) * μ) ∧
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          |qStar ξ v - symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState
              centerAction hE hΔ hγ₀ hγ₁ ⟨i, j⟩| ≤
            (2 * LξBound / (1 - γ)) * η + (2 * LvBound / (1 - γ)) * μ ∧
          |symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ hγ₀ hγ₁ ⟨i, j⟩ - qStar ξ v| ≤
            (2 * LξBound / (1 - γ)) * η + (2 * LvBound / (1 - γ)) * μ) := by
  obtain ⟨qStar, ⟨C, _, hrate⟩, _, hcont, hattain, hbell⟩ :=
    exists_contOptQ_limit_of_compact hγ₀ hγ₁ hS hAcomp hsub hinv hne_adm hcomp_adm hf hA hg
      (isQInitLipschitz_zero S A_adm)
  have hfin := repaired_thm5_qGap_bound (Mξ₀ := 0) (Mv₀ := 0) hγ₀ hinv hne_adm hcomp_adm hf hA hg
    (isQInitLipschitz_zero S A_adm) hsubS hcompS hcompA hsubA hcenterS hcenterA hradS hradA
    hE hΔ hstep_cov hact_cov
    (isQInitOrdered_zero S cellState cellAction f Lfξ Lfv η μ centerState centerAction)
    (fun _ _ ↦ by norm_num)
  have hdiv_ξ := symQGapState_le_div hγ₀ hγ₁ hLξ hLξ_bd
  have hdiv_v := symQGapAction_le_div hγ₀ hγ₁ hLv hLv_bd
  refine ⟨qStar, hcont, hattain, hbell, fun i j ↦ ?_⟩
  have ht_min : Tendsto
      (fun k ↦ symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩)
      atTop (𝓝 (symMinOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ ⟨i, j⟩)) :=
    (tendsto_pi_nhds.mp (symMinQIter_tendsto S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hE hΔ hγ₀ hγ₁ (fun _ ↦ 0))) ⟨i, j⟩
  have ht_max : Tendsto
      (fun k ↦ symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩)
      atTop (𝓝 (symMaxOptQValue S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
        hE hΔ hγ₀ hγ₁ ⟨i, j⟩)) :=
    (tendsto_pi_nhds.mp (symMaxQIter_tendsto S cellState cellAction f g Lfξ Lfv η μ
      centerState centerAction hE hΔ hγ₀ hγ₁ (fun _ ↦ 0))) ⟨i, j⟩
  have hgap_k : ∀ k : ℕ,
      |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩ -
        symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩| ≤
        2 * ((2 * LξBound / (1 - γ)) * η + (2 * LvBound / (1 - γ)) * μ) := by
    intro k
    have h1 := (hfin k i j).1
    have h2 := mul_le_mul_of_nonneg_right (hdiv_ξ k) hη
    have h3 := mul_le_mul_of_nonneg_right (hdiv_v k) hμ
    linarith
  refine ⟨le_of_tendsto (ht_min.sub ht_max).abs (Eventually.of_forall hgap_k),
    fun ξ hξ v hv ↦ ?_⟩
  have hξS : ξ ∈ S := hsubS i hξ
  have hvA : v ∈ A_adm ξ := hsubA i j.1 ξ hξ hv
  have ht_cont : Tendsto (fun k ↦ contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v)
      atTop (𝓝 (qStar ξ v)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ hrate k ξ hξS v hvA) ?_)
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁)
  have hhi_k : ∀ k : ℕ,
      |contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v -
        symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩| ≤
        (2 * LξBound / (1 - γ)) * η + (2 * LvBound / (1 - γ)) * μ := by
    intro k
    have h1 := ((hfin k i j).2 ξ hξ v hv).1
    have h2 := mul_le_mul_of_nonneg_right (hdiv_ξ k) hη
    have h3 := mul_le_mul_of_nonneg_right (hdiv_v k) hμ
    linarith
  have hlo_k : ∀ k : ℕ,
      |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
          hE hΔ γ (fun _ ↦ 0) k ⟨i, j⟩ -
        contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v| ≤
        (2 * LξBound / (1 - γ)) * η + (2 * LvBound / (1 - γ)) * μ := by
    intro k
    have h1 := ((hfin k i j).2 ξ hξ v hv).2
    have h2 := mul_le_mul_of_nonneg_right (hdiv_ξ k) hη
    have h3 := mul_le_mul_of_nonneg_right (hdiv_v k) hμ
    linarith
  exact ⟨le_of_tendsto (ht_cont.sub ht_max).abs (Eventually.of_forall hhi_k),
    le_of_tendsto (ht_min.sub ht_cont).abs (Eventually.of_forall hlo_k)⟩

end RepairedTheorem5

/-! ### Section VI: Repaired Corollary 3 and Two-Dimensional Nonlinear Plant Witness -/

section RepairedCorollary3AndWitness

variable {n m : ℕ} {ιS ιA : Type*}

/-- Repaired Corollary 3: given horizon `N`,
uniform gain bounds `MξMax`, `MvMax` on `k ≤ N`, and discretization parameters `(η, μ)` satisfying
$2(M_\xi^{\max}\eta + M_v^{\max}\mu) \le \varepsilon$, all three Q-value approximation bounds hold
within $\varepsilon$ for every step $k \le N$. -/
theorem repaired_cor3_precision [Fintype ιS] [Fintype ιA]
    {S : Set (Fin n → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {cellState : ιS → Set (Fin n → ℝ)} {cellAction : ιA → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ Mv₀ η μ γ : ℝ}
    {centerState : ιS → Fin n → ℝ} {centerAction : ιA → Fin m → ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne_adm : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp_adm : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (hsubS : ∀ i, cellState i ⊆ S) (hcompS : ∀ i, IsCompact (cellState i))
    (hcompA : ∀ j, IsCompact (cellAction j))
    (hsubA : ∀ i j, ∀ ξ ∈ cellState i, cellAction j ⊆ A_adm ξ)
    (hcenterS : ∀ i, centerState i ∈ cellState i)
    (hcenterA : ∀ j, centerAction j ∈ cellAction j)
    (hradS : ∀ i, ∀ ξ ∈ cellState i, ‖ξ - centerState i‖ ≤ η)
    (hradA : ∀ j, ∀ v ∈ cellAction j, ‖v - centerAction j‖ ≤ μ)
    (hE : ∀ i, (symEnabled S f Lfξ Lfv η μ centerState centerAction i).Nonempty)
    (hΔ : ∀ i, ∀ j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i,
      (symTrans cellState f Lfξ Lfv η μ centerState centerAction i j).Nonempty)
    (hstep_cov :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          ∃ i' ∈ symTrans cellState f Lfξ Lfv η μ centerState centerAction i j.1,
            f ξ v ∈ cellState i')
    (hact_cov : ∀ i', ∀ ξ' ∈ cellState i', ∀ v' ∈ A_adm ξ',
      ∃ j' ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i', v' ∈ cellAction j')
    {qMin₀ qMax₀ :
      (Σ i : ιS, {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}) → ℝ}
    (hq₀_ord : IsQInitOrdered S cellState cellAction f Lfξ Lfv η μ centerState centerAction
      qMin₀ q₀ qMax₀)
    (hq₀_gap :
      ∀ i (j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i}),
        qMax₀ ⟨i, j⟩ - qMin₀ ⟨i, j⟩ ≤ Mξ₀ * η + Mv₀ * μ)
    (N : ℕ) {ε MξMax MvMax : ℝ} (hη : 0 ≤ η) (hμ : 0 ≤ μ)
    (hε : 2 * (MξMax * η + MvMax * μ) ≤ ε)
    (hmax : ∀ k ≤ N,
      symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k ≤ MξMax ∧
      symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k ≤ MvMax) :
    ∀ k ≤ N, ∀ i : ιS,
      ∀ j : {j : ιA // j ∈ symEnabled S f Lfξ Lfv η μ centerState centerAction i},
        |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ qMin₀ k ⟨i, j⟩ -
          symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
            hE hΔ γ qMax₀ k ⟨i, j⟩| ≤ ε ∧
        ∀ ξ ∈ cellState i, ∀ v ∈ cellAction j.1,
          |contQIter f g A_adm γ q₀ k ξ v -
            symMaxQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMax₀ k ⟨i, j⟩| ≤ ε ∧
          |symMinQIter S cellState cellAction f g Lfξ Lfv η μ centerState centerAction
              hE hΔ γ qMin₀ k ⟨i, j⟩ -
            contQIter f g A_adm γ q₀ k ξ v| ≤ ε := by
  have hthm5 := repaired_thm5_qGap_bound hγ hinv hne_adm hcomp_adm hf hA hg hq₀
    hsubS hcompS hcompA hsubA hcenterS hcenterA hradS hradA hE hΔ hstep_cov hact_cov
    hq₀_ord hq₀_gap
  intro k hk i j
  obtain ⟨hgap, hpt⟩ := hthm5 k i j
  obtain ⟨hMξ, hMv⟩ := hmax k hk
  have hB_le :
      symQGapState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mξ₀ k * η +
        symQGapAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mv₀ k * μ ≤
      MξMax * η + MvMax * μ :=
    add_le_add (mul_le_mul_of_nonneg_right hMξ hη) (mul_le_mul_of_nonneg_right hMv hμ)
  have hB_nonneg : 0 ≤ MξMax * η + MvMax * μ := by
    have h0 := (abs_nonneg _).trans
      ((hpt (centerState i) (hcenterS i) (centerAction j.1) (hcenterA j.1)).1)
    linarith
  have hB_le_ε : MξMax * η + MvMax * μ ≤ ε := by linarith
  refine ⟨hgap.trans (by linarith), fun ξ hξ v hv ↦ ?_⟩
  obtain ⟨hhi, hlo⟩ := hpt ξ hξ v hv
  exact ⟨hhi.trans (hB_le.trans hB_le_ε), hlo.trans (hB_le.trans hB_le_ε)⟩

private lemma plant2DDyn_norm_le_bound {ξ : Fin 2 → ℝ} (hξ : ξ ∈ plant2DState)
    {v : Fin 1 → ℝ} (hv : v ∈ plant2DAction) : ‖plant2DDyn ξ v‖ ≤ 3 / 5 := by
  have hξ0 := abs_le.mpr (Set.mem_univ_pi.mp hξ 0)
  have hξ1 := abs_le.mpr (Set.mem_univ_pi.mp hξ 1)
  have hv0 := abs_le.mpr (Set.mem_univ_pi.mp hv 0)
  have hcos := Real.abs_cos_le_one (3 * ξ 1)
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  fin_cases i
  · change |1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)| ≤ 3 / 5
    linarith [show |1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)| ≤
      1 / 2 * |ξ 0| + 1 / 10 * |Real.cos (3 * ξ 1)| by
        simpa [abs_mul] using abs_add_le (1 / 2 * ξ 0) (1 / 10 * Real.cos (3 * ξ 1))]
  · change |1 / 2 * ξ 1 + 1 / 100 * v 0| ≤ 3 / 5
    linarith [show |1 / 2 * ξ 1 + 1 / 100 * v 0| ≤ 1 / 2 * |ξ 1| + 1 / 100 * |v 0| by
      simpa [abs_mul] using abs_add_le (1 / 2 * ξ 1) (1 / 100 * v 0)]

private lemma plant2DDyn_lipschitz_const :
    IsDynamicsLipschitz plant2DState (fun _ ↦ plant2DAction) plant2DDyn (4 / 5) (1 / 100) := by
  refine ⟨by norm_num, by norm_num, fun ξ _ ξ' _ v _ v' _ ↦ ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  have h0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have h1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have hu : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
  fin_cases i
  · have hcos : |Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)| ≤ 3 * |ξ 1 - ξ' 1| := by
      simpa [← mul_sub, abs_mul] using Real.abs_cos_sub_cos_le (3 * ξ 1) (3 * ξ' 1)
    have habs : |1 / 2 * (ξ 0 - ξ' 0) + 1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1))| ≤
        1 / 2 * |ξ 0 - ξ' 0| + 1 / 10 * |Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)| := by
      simpa [abs_mul] using abs_add_le (1 / 2 * (ξ 0 - ξ' 0))
        (1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)))
    change |(1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)) -
        (1 / 2 * ξ' 0 + 1 / 10 * Real.cos (3 * ξ' 1))| ≤ 4 / 5 * ‖ξ - ξ'‖ + 1 / 100 * ‖v - v'‖
    rw [show (1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)) -
        (1 / 2 * ξ' 0 + 1 / 10 * Real.cos (3 * ξ' 1)) =
        1 / 2 * (ξ 0 - ξ' 0) + 1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)) by ring]
    nlinarith [norm_nonneg (v - v')]
  · have habs : |1 / 2 * (ξ 1 - ξ' 1) + 1 / 100 * (v 0 - v' 0)| ≤
        1 / 2 * |ξ 1 - ξ' 1| + 1 / 100 * |v 0 - v' 0| := by
      simpa [abs_mul] using abs_add_le (1 / 2 * (ξ 1 - ξ' 1)) (1 / 100 * (v 0 - v' 0))
    change |(1 / 2 * ξ 1 + 1 / 100 * v 0) - (1 / 2 * ξ' 1 + 1 / 100 * v' 0)| ≤
      4 / 5 * ‖ξ - ξ'‖ + 1 / 100 * ‖v - v'‖
    rw [show (1 / 2 * ξ 1 + 1 / 100 * v 0) - (1 / 2 * ξ' 1 + 1 / 100 * v' 0) =
        1 / 2 * (ξ 1 - ξ' 1) + 1 / 100 * (v 0 - v' 0) by ring]
    nlinarith [norm_nonneg (ξ - ξ')]

private lemma plant2DReward_lipschitz_const :
    IsRewardLipschitz plant2DState (fun _ ↦ plant2DAction) plant2DReward 4 0 := by
  refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' v _ v' _ ↦ ?_⟩
  have hξ0 := abs_le.mpr (Set.mem_univ_pi.mp hξ 0)
  have hξ1 := abs_le.mpr (Set.mem_univ_pi.mp hξ 1)
  have hξ'0 := abs_le.mpr (Set.mem_univ_pi.mp hξ' 0)
  have hξ'1 := abs_le.mpr (Set.mem_univ_pi.mp hξ' 1)
  have hd0 : |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 0
  have hd1 : |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := by simpa using norm_le_pi_norm (ξ - ξ') 1
  have ha0 : |ξ' 0 + ξ 0| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have ha1 : |ξ' 1 + ξ 1| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  have habs := abs_add_le ((ξ' 0 - ξ 0) * (ξ' 0 + ξ 0)) ((ξ' 1 - ξ 1) * (ξ' 1 + ξ 1))
  rw [abs_mul, abs_mul, abs_sub_comm (ξ' 0), abs_sub_comm (ξ' 1)] at habs
  have hm0 := mul_le_mul hd0 ha0 (abs_nonneg _) (norm_nonneg _)
  have hm1 := mul_le_mul hd1 ha1 (abs_nonneg _) (norm_nonneg _)
  change |-(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2)| ≤ 4 * ‖ξ - ξ'‖ + 0 * ‖v - v'‖
  rw [show -(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2) =
      (ξ' 0 - ξ 0) * (ξ' 0 + ξ 0) + (ξ' 1 - ξ 1) * (ξ' 1 + ξ 1) by ring]
  linarith

/-- Non-vacuity witness instantiating `thm3_qValue_sandwich_of_lipschitz`,
`thm3_optQValue_sandwich`, `repaired_thm5_qGap_bound`, `repaired_thm5_optQGap_bound`, and
`repaired_cor3_precision` on the two-dimensional nonlinear control plant `plant2DDyn` with uniform
box discretization (`η = 1 / 4`, `μ = 1 / 2`, `γ = 1 / 2`, `ε = 14`). -/
theorem plant2D_approximation_witness :
    let loS : Fin 2 → ℝ := fun _ ↦ -1
    let hiS : Fin 2 → ℝ := fun _ ↦ 1
    let NS : Fin 2 → ℕ := fun _ ↦ 4
    let loA : Fin 1 → ℝ := fun _ ↦ -1
    let hiA : Fin 1 → ℝ := fun _ ↦ 1
    let NA : Fin 1 → ℕ := fun _ ↦ 2
    let cellS := uniformBoxCell loS hiS NS
    let centerS := uniformBoxCenter loS hiS NS
    let cellA := uniformBoxCell loA hiA NA
    let centerA := uniformBoxCenter loA hiA NA
    let E := symEnabled plant2DState plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA
    let Δ := symTrans cellS plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA
    ∃ (hE : ∀ i, (E i).Nonempty) (hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty)
      (qStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ),
      (∀ ξ ∈ plant2DState, ∀ v ∈ plant2DAction,
        qStar ξ v = plant2DReward ξ v + (1 / 2 : ℝ) *
          sSup ((fun v' ↦ qStar (plant2DDyn ξ v) v') '' plant2DAction)) ∧
      (∀ i (j : {j // j ∈ E i}), ∀ ξ ∈ cellS i, ∀ v ∈ cellA j.1,
        symMinOptQValue plant2DState cellS cellA plant2DDyn plant2DReward
            (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
            (γ := 1 / 2) (by norm_num) (by norm_num) ⟨i, j⟩ ≤ qStar ξ v ∧
        qStar ξ v ≤
          symMaxOptQValue plant2DState cellS cellA plant2DDyn plant2DReward
            (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
            (γ := 1 / 2) (by norm_num) (by norm_num) ⟨i, j⟩ ∧
        |qStar ξ v -
          symMaxOptQValue plant2DState cellS cellA plant2DDyn plant2DReward
            (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
            (γ := 1 / 2) (by norm_num) (by norm_num) ⟨i, j⟩| ≤ 14 ∧
        |symMinOptQValue plant2DState cellS cellA plant2DDyn plant2DReward
            (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
            (γ := 1 / 2) (by norm_num) (by norm_num) ⟨i, j⟩ - qStar ξ v| ≤ 14) ∧
      (∀ k : ℕ, ∀ i, ∀ j : {j // j ∈ E i},
        |symMinQIter plant2DState cellS cellA plant2DDyn plant2DReward
            (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
            (1 / 2) (fun _ ↦ 0) k ⟨i, j⟩ -
          symMaxQIter plant2DState cellS cellA plant2DDyn plant2DReward
            (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
            (1 / 2) (fun _ ↦ 0) k ⟨i, j⟩| ≤ 14 ∧
        ∀ ξ ∈ cellS i, ∀ v ∈ cellA j.1,
          symMinQIter plant2DState cellS cellA plant2DDyn plant2DReward
              (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
              (1 / 2) (fun _ ↦ 0) k ⟨i, j⟩ ≤
            contQIter plant2DDyn plant2DReward (fun _ ↦ plant2DAction)
              (1 / 2) (fun _ _ ↦ 0) k ξ v ∧
          contQIter plant2DDyn plant2DReward (fun _ ↦ plant2DAction)
              (1 / 2) (fun _ _ ↦ 0) k ξ v ≤
            symMaxQIter plant2DState cellS cellA plant2DDyn plant2DReward
              (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
              (1 / 2) (fun _ ↦ 0) k ⟨i, j⟩ ∧
          |contQIter plant2DDyn plant2DReward (fun _ ↦ plant2DAction)
              (1 / 2) (fun _ _ ↦ 0) k ξ v -
            symMaxQIter plant2DState cellS cellA plant2DDyn plant2DReward
              (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
              (1 / 2) (fun _ ↦ 0) k ⟨i, j⟩| ≤ 14 ∧
          |symMinQIter plant2DState cellS cellA plant2DDyn plant2DReward
              (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
              (1 / 2) (fun _ ↦ 0) k ⟨i, j⟩ -
            contQIter plant2DDyn plant2DReward (fun _ ↦ plant2DAction)
              (1 / 2) (fun _ _ ↦ 0) k ξ v| ≤ 14) := by
  intro loS hiS NS loA hiA NA cellS centerS cellA centerA E Δ
  have hboxS : ∀ k : Fin 2, loS k ≤ hiS k := fun _ ↦ by norm_num [loS, hiS]
  have hboxA : ∀ k : Fin 1, loA k ≤ hiA k := fun _ ↦ by norm_num [loA, hiA]
  have hNS : ∀ k : Fin 2, 0 < NS k := fun _ ↦ by decide
  have hNA : ∀ k : Fin 1, 0 < NA k := fun _ ↦ by decide
  have hsubS : ∀ i, cellS i ⊆ plant2DState :=
    fun i ↦ uniformBoxCell_subset_box loS hiS NS i hNS hboxS
  have hsubA : ∀ j, cellA j ⊆ plant2DAction :=
    fun j ↦ uniformBoxCell_subset_box loA hiA NA j hNA hboxA
  have hcovS : plant2DState = ⋃ i, cellS i :=
    iUnion_uniformBoxCell_eq_box loS hiS NS hNS hboxS
  have hcovA : plant2DAction = ⋃ j, cellA j :=
    iUnion_uniformBoxCell_eq_box loA hiA NA hNA hboxA
  have hcenterS : ∀ i, centerS i ∈ cellS i :=
    fun i ↦ uniformBoxCenter_mem_uniformBoxCell loS hiS NS i hboxS
  have hcenterA : ∀ j, centerA j ∈ cellA j :=
    fun j ↦ uniformBoxCenter_mem_uniformBoxCell loA hiA NA j hboxA
  have hradS : ∀ i, ∀ ξ ∈ cellS i, ‖ξ - centerS i‖ ≤ 1 / 4 :=
    fun i ξ hξ ↦ norm_sub_uniformBoxCenter_le loS hiS NS i (by norm_num)
      (fun _ ↦ by norm_num [loS, hiS, NS]) hξ
  have hradA : ∀ j, ∀ v ∈ cellA j, ‖v - centerA j‖ ≤ 1 / 2 :=
    fun j v hv ↦ norm_sub_uniformBoxCenter_le loA hiA NA j (by norm_num)
      (fun _ ↦ by norm_num [loA, hiA, NA]) hv
  have hreach_sub : ∀ i j,
      reachBall plant2DDyn (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA i j ⊆
        plant2DState := by
    intro i j y hy; rw [mem_reachBall_iff_norm] at hy
    have hc_norm := plant2DDyn_norm_le_bound (hsubS i (hcenterS i)) (hsubA j (hcenterA j))
    have hy_norm : ‖y‖ ≤ 1 := by
      have htri := norm_add_le (y - plant2DDyn (centerS i) (centerA j))
        (plant2DDyn (centerS i) (centerA j))
      rw [sub_add_cancel] at htri; linarith
    refine Set.mem_univ_pi.mpr fun k ↦ ?_
    rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]; exact (norm_le_pi_norm y k).trans hy_norm
  have hE : ∀ i, (E i).Nonempty := symEnabled_nonempty_of_invariant hreach_sub
  have hΔ : ∀ i, ∀ j ∈ E i, (Δ i j).Nonempty :=
    fun _ _ hj ↦ symTrans_nonempty_of_enabled (by norm_num) hcovS hj
  have hstep_cov := symTrans_step_cov_of_lipschitz plant2DDyn_lipschitz_const hcovS
    (fun _ j _ _ ↦ hsubA j) hcenterS hcenterA hradS hradA
  have hact_cov := symEnabled_act_cov_of_const hsubS (fun _ _ ↦ rfl) hcovA
    (symEnabled_eq_univ_of_invariant hreach_sub)
  have hScomp : IsCompact plant2DState := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAcomp : IsCompact plant2DAction := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hneA_set : (plant2DAction).Nonempty :=
    ⟨0, Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
  have hlip_bd : ∀ t : ℕ,
      contQLipState (1 / 2) (4 / 5) (1 / 100) 0 4 0 0 0 t ≤ 20 / 3 ∧
      contQLipAction (1 / 2) (4 / 5) (1 / 100) 0 4 0 0 0 t ≤ 1 / 30 := by
    intro t; induction t with
    | zero => simp only [contQLipState_zero, contQLipAction_zero]; norm_num
    | succ t ih =>
        rw [contQLipState_succ, contQLipAction_succ]
        exact ⟨by linarith [ih.1], by linarith [ih.1]⟩
  have hgap_bd : ∀ k : ℕ,
      symQGapState (1 / 2) (4 / 5) (1 / 100) 0 4 0 0 0 0 k ≤ 80 / 3 ∧
      symQGapAction (1 / 2) (4 / 5) (1 / 100) 0 4 0 0 0 0 k ≤ 2 / 15 := by
    intro k; induction k with
    | zero => simp only [symQGapState_zero, symQGapAction_zero]; norm_num
    | succ k ih =>
        rw [symQGapState_succ, symQGapAction_succ]
        exact ⟨by linarith [ih.1, (hlip_bd (k + 1)).1],
          by linarith [ih.2, (hlip_bd (k + 1)).2]⟩
  obtain ⟨qStar, _, _, hbell, hopt_gap⟩ := repaired_thm5_optQGap_bound
    (S := plant2DState) (A := plant2DAction) (A_adm := fun _ ↦ plant2DAction)
    (cellState := cellS) (cellAction := cellA)
    (f := plant2DDyn) (g := plant2DReward)
    (Lfξ := 4 / 5) (Lfv := 1 / 100) (LA := 0) (Lgξ := 4) (Lgv := 0)
    (LξBound := 20 / 3) (LvBound := 1 / 30) (η := 1 / 4) (μ := 1 / 2) (γ := 1 / 2)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) (by norm_num) hScomp hAcomp (fun _ _ ↦ Set.Subset.rfl)
    (fun _ hξ _ hv ↦ plant2DDyn_mem_state hξ hv) (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp)
    plant2DDyn_lipschitz_const (isAdmissibleHausdorffLipschitz_const plant2DState plant2DAction)
    plant2DReward_lipschitz_const hsubS
    (fun i ↦ isCompact_uniformBoxCell loS hiS NS i)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    (fun _ j _ _ ↦ hsubA j) hcenterS hcenterA hradS hradA hE hΔ hstep_cov hact_cov
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun t ↦ (hlip_bd t).1) (fun t ↦ (hlip_bd t).2)
  have hnum_bd : (2 * (20 / 3 : ℝ) / (1 - 1 / 2)) * (1 / 4) +
      (2 * (1 / 30 : ℝ) / (1 - 1 / 2)) * (1 / 2) ≤ 14 := by norm_num
  have hqStar_bdd : ∃ M : ℝ, ∀ ξ ∈ plant2DState, ∀ v ∈ plant2DAction, |qStar ξ v| ≤ M := by
    let qMaxStar := symMaxOptQValue plant2DState cellS cellA plant2DDyn plant2DReward
      (4 / 5) (1 / 100) (1 / 4) (1 / 2) centerS centerA hE hΔ
      (γ := 1 / 2) (by norm_num) (by norm_num)
    let i₀ : (k : Fin 2) → Fin (NS k) := fun k ↦ ⟨0, hNS k⟩
    obtain ⟨j₀, hj₀⟩ := hE i₀
    have hne_idx :
        (Finset.univ : Finset ((i : (k : Fin 2) → Fin (NS k)) × ↥(E i))).Nonempty :=
      ⟨⟨i₀, ⟨j₀, hj₀⟩⟩, Finset.mem_univ _⟩
    let B : ℝ := Finset.univ.sup' hne_idx (fun p ↦ |qMaxStar p|)
    refine ⟨B + 14, fun ξ hξ v hv ↦ ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcovS ▸ hξ)
    obtain ⟨j, hjE, hj⟩ := hact_cov i ξ hi v hv
    have h1 := ((hopt_gap i ⟨j, hjE⟩).2 ξ hi v hj).1
    have h2 : |qMaxStar ⟨i, ⟨j, hjE⟩⟩| ≤ B :=
      Finset.le_sup' (fun p ↦ |qMaxStar p|) (Finset.mem_univ _)
    have habs : |qStar ξ v| ≤ |qStar ξ v - qMaxStar ⟨i, ⟨j, hjE⟩⟩| +
        |qMaxStar ⟨i, ⟨j, hjE⟩⟩| := by
      simpa using abs_add_le (qStar ξ v - qMaxStar ⟨i, ⟨j, hjE⟩⟩) (qMaxStar ⟨i, ⟨j, hjE⟩⟩)
    linarith
  have hopt_sand := thm3_optQValue_sandwich_of_bellman
    (S := plant2DState) (A := plant2DAction) (A_adm := fun _ ↦ plant2DAction)
    (cellState := cellS) (cellAction := cellA)
    (f := plant2DDyn) (g := plant2DReward) (qStar := qStar)
    (Lfξ := 4 / 5) (Lfv := 1 / 100) (LA := 0) (Lgξ := 4) (Lgv := 0)
    (η := 1 / 4) (μ := 1 / 2) (γ := 1 / 2)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) (by norm_num) hScomp hAcomp (fun _ _ ↦ Set.Subset.rfl)
    (fun _ hξ _ hv ↦ plant2DDyn_mem_state hξ hv) (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp)
    plant2DDyn_lipschitz_const (isAdmissibleHausdorffLipschitz_const plant2DState plant2DAction)
    plant2DReward_lipschitz_const hsubS
    (fun i ↦ isCompact_uniformBoxCell loS hiS NS i)
    (fun j ↦ uniformBoxCell_nonempty loA hiA NA j hboxA)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    (fun _ j _ _ ↦ hsubA j) hE hΔ hstep_cov hact_cov hqStar_bdd hbell
  have hsand_fin := thm3_qValue_sandwich_of_lipschitz
    (S := plant2DState) (A_adm := fun _ ↦ plant2DAction)
    (cellState := cellS) (cellAction := cellA)
    (f := plant2DDyn) (g := plant2DReward) (q₀ := fun _ _ ↦ 0)
    (Lfξ := 4 / 5) (Lfv := 1 / 100) (LA := 0) (Lgξ := 4) (Lgv := 0)
    (Lξ₀ := 0) (Lv₀ := 0) (η := 1 / 4) (μ := 1 / 2) (γ := 1 / 2)
    (centerState := centerS) (centerAction := centerA)
    (by norm_num) (fun _ hξ _ hv ↦ plant2DDyn_mem_state hξ hv)
    (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp)
    plant2DDyn_lipschitz_const (isAdmissibleHausdorffLipschitz_const plant2DState plant2DAction)
    plant2DReward_lipschitz_const (isQInitLipschitz_zero plant2DState _) hsubS
    (fun i ↦ isCompact_uniformBoxCell loS hiS NS i)
    (fun j ↦ uniformBoxCell_nonempty loA hiA NA j hboxA)
    (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
    (fun _ j _ _ ↦ hsubA j) hE hΔ hstep_cov hact_cov
    (isQInitOrdered_zero plant2DState cellS cellA plant2DDyn (4 / 5) (1 / 100)
      (1 / 4) (1 / 2) centerS centerA)
  refine ⟨hE, hΔ, qStar, hbell, fun i j ξ hξ v hv ↦ ?_, fun k i j ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := hopt_sand i j ξ hξ v hv
    obtain ⟨h1, h2⟩ := (hopt_gap i j).2 ξ hξ v hv
    exact ⟨hlo, hhi, h1.trans hnum_bd, h2.trans hnum_bd⟩
  · have hcor := repaired_cor3_precision
      (S := plant2DState) (A_adm := fun _ ↦ plant2DAction)
      (cellState := cellS) (cellAction := cellA)
      (f := plant2DDyn) (g := plant2DReward) (q₀ := fun _ _ ↦ 0)
      (Lfξ := 4 / 5) (Lfv := 1 / 100) (LA := 0) (Lgξ := 4) (Lgv := 0)
      (Lξ₀ := 0) (Lv₀ := 0) (Mξ₀ := 0) (Mv₀ := 0) (η := 1 / 4) (μ := 1 / 2) (γ := 1 / 2)
      (centerState := centerS) (centerAction := centerA)
      (by norm_num) (fun _ hξ _ hv ↦ plant2DDyn_mem_state hξ hv)
      (fun _ _ ↦ hneA_set) (fun _ _ ↦ hAcomp)
      plant2DDyn_lipschitz_const (isAdmissibleHausdorffLipschitz_const plant2DState plant2DAction)
      plant2DReward_lipschitz_const (isQInitLipschitz_zero plant2DState _) hsubS
      (fun i ↦ isCompact_uniformBoxCell loS hiS NS i)
      (fun j ↦ isCompact_uniformBoxCell loA hiA NA j)
      (fun _ j _ _ ↦ hsubA j) hcenterS hcenterA hradS hradA hE hΔ hstep_cov hact_cov
      (isQInitOrdered_zero plant2DState cellS cellA plant2DDyn (4 / 5) (1 / 100)
        (1 / 4) (1 / 2) centerS centerA)
      (fun _ _ ↦ by norm_num) k (ε := 14) (MξMax := 80 / 3) (MvMax := 2 / 15)
      (by norm_num) (by norm_num) (by norm_num) (fun t _ ↦ hgap_bd t)
    obtain ⟨hgap, hpt⟩ := hcor k le_rfl i j
    refine ⟨hgap, fun ξ hξ v hv ↦ ?_⟩
    obtain ⟨hs_lo, hs_hi⟩ := hsand_fin k i j ξ hξ v hv
    obtain ⟨hhi, hlo⟩ := hpt ξ hξ v hv
    exact ⟨hs_lo, hs_hi, hhi, hlo⟩

end RepairedCorollary3AndWitness

end Papers.arxiv_2406_01548

end
end

