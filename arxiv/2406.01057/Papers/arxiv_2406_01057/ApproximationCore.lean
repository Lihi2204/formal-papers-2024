module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Palash Dey, Ashlesha Hota, Sudeshna Kolay,
   Sipra Singh, "Knapsack with Vertex Cover, Set Cover, and Hitting Set", arXiv:2406.01057,
   https://arxiv.org/abs/2406.01057, DOI: https://doi.org/10.1016/j.tcs.2026.116321. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01057.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# LP Relaxations, Primal–Dual Approximations, and Duality Corollaries

Formalization of Section 4 (`\label{approximation}`, lines 817–1010 and 1130–1137) of Dey, Hota,
Kolay, and Singh, *Knapsack with Vertex Cover, Set Cover, and Hitting Set* (`arXiv:2406.01057`),
covering the naive LP integrality gap, the Knapsack-Cover LP and combined vs. separated duals,
primal–dual Algorithm 1, its phase-reversed repair achieving `max 2 f * OPT`,
and the `d`-Hitting Set and Vertex Cover corollaries.

## Main definitions

* **Naive LP relaxation**: `IsVCKTVLPRelaxFeasible`, `vcktvLPOpt`.
* **KC-LP & duals**: `knapsackCoverResidual`, `knapsackCoverCapValue`, `IsSetCoverKTVKCLPFeasible`,
  `IsSetCoverKTVCombinedDualFeasible`, `IsSetCoverKTVSeparatedDualFeasible`.
* **Primal–dual phases & algorithms**: `argminFinset`, `knapsackCoverPhase`,
  `knapsackCoverPhaseSteps`, `maxFreq`, `setCoverPDPhase`, `setCoverPDPhaseSteps`, `pdscApprox`,
  `pdscApproxSteps`, `reversedPDSCApprox`, `reversedPDSCApproxSteps`,
  `hittingSetReversedPDSCApprox`, `hittingSetPDSCApprox`, `vcktvApprox`, `starFourGraph`.

## Main results

* `vcktvLPOpt_le_vcktvOpt`, `vcktv_lp_integrality_gap`: naive LP relaxation and unbounded
  integrality gap (lines 840–854).
* `setCoverKTV_weak_duality`, `setCoverKTV_weak_duality_opt`,
  `separatedDual_violates_weak_duality`: combined dual weak duality and counterexample showing
  the source's separated dual constraints violate weak duality (lines 902–920).
* `knapsackCoverPhase_spec`, `setCoverPDPhase_spec`: phase specifications and iteration bounds.
* `pdscApprox_cost_le`, `pdscApprox_not_freq_approx`: Algorithm 1 achieves
  `(2 + f) * OPT` and does not satisfy `f * OPT` even for `f = 2`.
* `reversedPDSCApprox_cost_le`: phase-reversed repair recovers combined dual feasibility and
  `max 2 f * OPT`.
* `hittingSetKTV_reversedPDSCApprox_cost_le`, `hittingSetKTV_pdscApprox_cost_le`,
  `vcktv_reversedPDSCApprox_cost_le`: Corollaries `\label{hsdfactor}` and `\label{2factorvc}`.
-/

public section

namespace Papers.arxiv_2406_01057

/-! ### Shared Finite-Minimization and Double-Sum Helpers -/

/-- Canonical minimizer of `f` over a nonempty finite set `s`. -/
noncomputable def argminFinset {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) : ι :=
  (s.exists_min_image f hs).choose

/-- Membership of `argminFinset` in `s`. -/
theorem argminFinset_mem {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    argminFinset s hs f ∈ s := (s.exists_min_image f hs).choose_spec.1

/-- Minimality of `argminFinset` over `s`. -/
theorem argminFinset_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    {j : ι} (hj : j ∈ s) : f (argminFinset s hs f) ≤ f j :=
  (s.exists_min_image f hs).choose_spec.2 j hj

/-- Uniqueness criterion for `argminFinset`. -/
theorem argminFinset_eq_of_unique {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (huniq : ∀ j ∈ s, j ≠ i₀ → f i₀ < f j) : argminFinset s hs f = i₀ :=
  by_contra fun hne ↦ not_le_of_gt (huniq _ (argminFinset_mem hs f) hne) (argminFinset_le hs f hi₀)

/-- Swapping sums over set-element incidence `e ∈ U ∩ S i`. -/
theorem sum_filter_inter_swap {ι β : Type*} [DecidableEq β] (A : Finset ι)
    (U : Finset β) (S : ι → Finset β) (f : ι → β → ℝ) :
    ∑ i ∈ A, ∑ e ∈ U ∩ S i, f i e = ∑ e ∈ U, ∑ i ∈ A.filter (fun i ↦ e ∈ S i), f i e := by
  classical
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.filter_mem_eq_inter, Finset.sum_filter],
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm

private lemma sum_kc_swap {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset ι)
    (P : Finset ι → Prop) [DecidablePred P] (f : Finset ι → ι → ℝ) :
    ∑ i ∈ I, ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ P A ∧ i ∉ A), f A i =
      ∑ A ∈ Finset.univ.filter P, ∑ i ∈ I \ A, f A i := by
  classical
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_filter _ _, Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hPA : P A <;> simp [hPA, Finset.sdiff_eq_filter, Finset.sum_filter]

/-! ### Section 1: Naive LP Relaxation and Integrality Gap -/

section NaiveLP

variable {V : Type*}

/-- LP relaxation feasibility for `\vcktp`. -/
@[expose] def IsVCKTVLPRelaxFeasible [Fintype V] (G : SimpleGraph V) (α : V → ℝ) (d : ℝ)
    (x : V → ℝ) : Prop :=
  (∀ ⦃u v⦄, G.Adj u v → 1 ≤ x u + x v) ∧ d ≤ ∑ u : V, α u * x u ∧ ∀ u : V, 0 ≤ x u

/-- Characterization of `IsVCKTVLPRelaxFeasible`. -/
theorem isVCKTVLPRelaxFeasible_iff [Fintype V] {G : SimpleGraph V} {α : V → ℝ} {d : ℝ}
    {x : V → ℝ} :
    IsVCKTVLPRelaxFeasible G α d x ↔
      (∀ ⦃u v⦄, G.Adj u v → 1 ≤ x u + x v) ∧ d ≤ ∑ u : V, α u * x u ∧ ∀ u : V, 0 ≤ x u :=
  Iff.rfl

/-- Optimal objective value of the naive LP relaxation for `\vcktp`. -/
noncomputable def vcktvLPOpt [Fintype V] (G : SimpleGraph V) (w α : V → ℝ) (d : ℝ) : ℝ :=
  sInf {z : ℝ | ∃ x : V → ℝ, IsVCKTVLPRelaxFeasible G α d x ∧ ∑ u : V, w u * x u = z}

/-- Under nonnegative weights `w`, every LP-feasible `x` bounds `vcktvLPOpt` from above. -/
theorem vcktvLPOpt_le [Fintype V] {G : SimpleGraph V} {w α : V → ℝ} {d : ℝ} {x : V → ℝ}
    (hw : ∀ u, 0 ≤ w u) (hx : IsVCKTVLPRelaxFeasible G α d x) :
    vcktvLPOpt G w α d ≤ ∑ u : V, w u * x u :=
  csInf_le ⟨0, fun _ ⟨_, hy, h⟩ ↦ h ▸ Finset.sum_nonneg fun u _ ↦ mul_nonneg (hw u) (hy.2.2 u)⟩
    ⟨x, hx, rfl⟩

/-- Integral feasible solutions induce LP-feasible indicators, so `vcktvLPOpt ≤ vcktvOpt`. -/
theorem vcktvLPOpt_le_vcktvOpt [Fintype V] {G : SimpleGraph V} {w α : V → ℝ} {d : ℝ}
    (hw : ∀ u, 0 ≤ w u) (hfeas : ∃ U : Finset V, IsVCKTVFeasible G α d U) :
    vcktvLPOpt G w α d ≤ vcktvOpt G w α d := by
  classical
  refine le_vcktvOpt hfeas fun U hU ↦ ?_
  let x : V → ℝ := fun u ↦ if u ∈ U then 1 else 0
  have hx : IsVCKTVLPRelaxFeasible G α d x := ⟨fun u v huv ↦ by
    rcases hU.1 huv with hu | hv <;> simp [x, Finset.mem_coe.mp (by assumption)] <;>
      split_ifs <;> norm_num,
    (show ∑ u : V, α u * x u = ∑ u ∈ U, α u by simp [x, mul_ite]) ▸ hU.2,
    fun u ↦ by dsimp [x]; split_ifs <;> norm_num⟩
  exact (show ∑ u : V, w u * x u = ∑ u ∈ U, w u by simp [x, mul_ite]) ▸ vcktvLPOpt_le hw hx

/-- Unbounded integrality gap of the naive LP relaxation on `(⊥ : SimpleGraph (Fin 2))`. -/
theorem vcktv_lp_integrality_gap {d : ℝ} (hd : 1 ≤ d) :
    let G : SimpleGraph (Fin 2) := ⊥
    let w : Fin 2 → ℝ := ![0, 1]
    let α : Fin 2 → ℝ := ![d - 1, d]
    let x : Fin 2 → ℝ := ![1, 1 / d]
    vcktvOpt G w α d = 1 ∧ IsVCKTVLPRelaxFeasible G α d x ∧ ∑ u : Fin 2, w u * x u = 1 / d ∧
      vcktvLPOpt G w α d ≤ 1 / d ∧ d * vcktvLPOpt G w α d ≤ vcktvOpt G w α d := by
  intro G w α x
  have hd_pos : 0 < d := by linarith
  have hw_nn : ∀ u : Fin 2, 0 ≤ w u := fun u ↦ by fin_cases u <;> simp [w]
  have hU1 : IsVCKTVFeasible G α d ({1} : Finset (Fin 2)) :=
    ⟨fun _ _ huv ↦ False.elim huv, by simp [α]⟩
  have hopt : vcktvOpt G w α d = 1 := le_antisymm
    (by simpa [w] using vcktvOpt_le (G := G) (w := w) hU1)
    (le_vcktvOpt ⟨{1}, hU1⟩ fun U hU ↦ by
      have h1 : (1 : Fin 2) ∈ U := by_contra fun h1n ↦ by
        have hsub : U ⊆ ({0} : Finset (Fin 2)) := fun u hu ↦ by
          fin_cases u <;> [simp; exact absurd hu h1n]
        have hle : ∑ u ∈ U, α u ≤ max 0 (d - 1) := by
          rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp [α]
        linarith [hU.2, max_lt hd_pos (by linarith : d - 1 < d)]
      simpa [w] using Finset.single_le_sum (fun u _ ↦ hw_nn u) h1)
  have hx_feas : IsVCKTVLPRelaxFeasible G α d x := ⟨fun _ _ huv ↦ False.elim huv, by
    rw [Fin.sum_univ_two]; simp only [α, x, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [mul_one_div_cancel hd_pos.ne'],
    fun u ↦ by fin_cases u <;> [norm_num [x]; exact div_nonneg zero_le_one hd_pos.le]⟩
  have hx_cost : ∑ u : Fin 2, w u * x u = 1 / d := by rw [Fin.sum_univ_two]; simp [w, x]
  exact ⟨hopt, hx_feas, hx_cost, hx_cost ▸ vcktvLPOpt_le hw_nn hx_feas,
    (mul_le_mul_of_nonneg_left (hx_cost ▸ vcktvLPOpt_le hw_nn hx_feas) hd_pos.le).trans_eq
      ((mul_one_div_cancel hd_pos.ne').trans hopt.symm)⟩

end NaiveLP

/-! ### Section 2: Knapsack-Cover LP, Combined vs. Separated Duals, and Weak Duality -/

section KCLP

variable {ι β : Type*}

/-- Residual knapsack target `d_A = d - ∑ i ∈ A, α i`. -/
@[expose] def knapsackCoverResidual (α : ι → ℝ) (d : ℝ) (A : Finset ι) : ℝ :=
  d - ∑ i ∈ A, α i

/-- Residual target at the empty set equals `d`. -/
@[simp] theorem knapsackCoverResidual_empty (α : ι → ℝ) (d : ℝ) :
    knapsackCoverResidual α d ∅ = d := by simp [knapsackCoverResidual]

/-- Capped item value `α^A(i) = min (α i) (knapsackCoverResidual α d A)`. -/
@[expose] def knapsackCoverCapValue (α : ι → ℝ) (d : ℝ) (A : Finset ι) (i : ι) : ℝ :=
  min (α i) (knapsackCoverResidual α d A)

/-- Capped item value is bounded above by `α i`. -/
theorem knapsackCoverCapValue_le_self (α : ι → ℝ) (d : ℝ) (A : Finset ι) (i : ι) :
    knapsackCoverCapValue α d A i ≤ α i := min_le_left _ _

/-- Capped item value is bounded above by the residual target `d_A`. -/
theorem knapsackCoverCapValue_le_residual (α : ι → ℝ) (d : ℝ) (A : Finset ι) (i : ι) :
    knapsackCoverCapValue α d A i ≤ knapsackCoverResidual α d A := min_le_right _ _

/-- Capped item value is nonnegative when `0 ≤ α i` and `∑ j ∈ A, α j ≤ d`. -/
theorem knapsackCoverCapValue_nonneg {α : ι → ℝ} {d : ℝ} {A : Finset ι} {i : ι}
    (hα : 0 ≤ α i) (hA : ∑ j ∈ A, α j ≤ d) : 0 ≤ knapsackCoverCapValue α d A i :=
  le_min hα (sub_nonneg.mpr hA)

/-- Knapsack-cover LP relaxation feasibility for `\setcoverkp`. -/
@[expose] def IsSetCoverKTVKCLPFeasible [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (α : ι → ℝ) (d : ℝ) (x : ι → ℝ) : Prop :=
  (∀ e ∈ U, 1 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ e ∈ S i), x i) ∧
    (∀ A : Finset ι, ∑ i ∈ A, α i < d → knapsackCoverResidual α d A ≤
      ∑ i ∈ Finset.univ \ A, knapsackCoverCapValue α d A i * x i) ∧ ∀ i : ι, 0 ≤ x i

/-- Characterization of `IsSetCoverKTVKCLPFeasible`. -/
theorem isSetCoverKTVKCLPFeasible_iff [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {S : ι → Finset β} {α : ι → ℝ} {d : ℝ} {x : ι → ℝ} :
    IsSetCoverKTVKCLPFeasible U S α d x ↔
      (∀ e ∈ U, 1 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ e ∈ S i), x i) ∧
        (∀ A : Finset ι, ∑ i ∈ A, α i < d → knapsackCoverResidual α d A ≤
          ∑ i ∈ Finset.univ \ A, knapsackCoverCapValue α d A i * x i) ∧ ∀ i : ι, 0 ≤ x i :=
  Iff.rfl

/-- Every integral feasible solution `I` (under `0 ≤ α`) yields a KC-LP-feasible indicator. -/
theorem IsSetCoverKTVFeasible.indicator_isSetCoverKTVKCLPFeasible [Fintype ι] [DecidableEq ι]
    [DecidableEq β] {U : Finset β} {S : ι → Finset β} {α : ι → ℝ} {d : ℝ} {I : Finset ι}
    (hI : IsSetCoverKTVFeasible U S α d I) (hα : ∀ i, 0 ≤ α i) :
    IsSetCoverKTVKCLPFeasible U S α d (fun i ↦ if i ∈ I then 1 else 0) := by
  refine ⟨fun e he ↦ ?_, fun A hA ↦ ?_, fun i ↦ by dsimp only; split_ifs <;> norm_num⟩
  · obtain ⟨i, hiI, hei⟩ := (isSetCoverKTVFeasible_iff.mp hI).1 e he
    exact (show (1 : ℝ) ≤ if i ∈ I then 1 else 0 by simp [hiI]).trans (Finset.single_le_sum
      (f := fun i ↦ if i ∈ I then (1 : ℝ) else 0) (fun j _ ↦ by split_ifs <;> norm_num)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩))
  · have hsum : ∑ i ∈ Finset.univ \ A, knapsackCoverCapValue α d A i * (if i ∈ I then 1 else 0) =
        ∑ i ∈ I \ A, knapsackCoverCapValue α d A i := by
      simp_rw [show ∀ i, knapsackCoverCapValue α d A i * (if i ∈ I then (1 : ℝ) else 0) =
        if i ∈ I then knapsackCoverCapValue α d A i else 0 from fun i ↦ by split_ifs <;> simp,
        ← Finset.sum_filter]
      exact Finset.sum_congr (by ext i; simp [and_comm]) fun _ _ ↦ rfl
    rw [hsum]
    by_cases hex : ∃ i ∈ I \ A, knapsackCoverResidual α d A ≤ α i
    · obtain ⟨i₀, hi₀, hi₀le⟩ := hex
      exact (min_eq_right hi₀le) ▸ Finset.single_le_sum
        (fun i _ ↦ knapsackCoverCapValue_nonneg (hα i) hA.le) hi₀
    · push Not at hex
      rw [Finset.sum_congr rfl (fun i hi ↦ by
        rw [knapsackCoverCapValue, min_eq_left (hex i hi).le]), knapsackCoverResidual]
      have hsplit : ∑ i ∈ I \ (I ∩ A), α i + ∑ i ∈ I ∩ A, α i = ∑ i ∈ I, α i :=
        Finset.sum_sdiff Finset.inter_subset_left
      rw [Finset.sdiff_inter_self_left] at hsplit
      linarith [(isSetCoverKTVFeasible_iff.mp hI).2, Finset.sum_le_sum_of_subset_of_nonneg (f := α)
        (Finset.inter_subset_right : I ∩ A ⊆ A) fun i _ _ ↦ hα i]

/-- True (combined) dual LP feasibility for the knapsack-cover LP of `\setcoverkp`. -/
@[expose] def IsSetCoverKTVCombinedDualFeasible [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ)
    (yElem : β → ℝ) (ySet : Finset ι → ℝ) : Prop :=
  (∀ i : ι, ∑ e ∈ U ∩ S i, yElem e + ∑ A ∈ Finset.univ.filter
    (fun A : Finset ι ↦ ∑ j ∈ A, α j < d ∧ i ∉ A), knapsackCoverCapValue α d A i * ySet A ≤ w i) ∧
    (∀ e ∈ U, 0 ≤ yElem e) ∧ ∀ A : Finset ι, 0 ≤ ySet A

/-- Characterization of `IsSetCoverKTVCombinedDualFeasible`. -/
theorem isSetCoverKTVCombinedDualFeasible_iff [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    {yElem : β → ℝ} {ySet : Finset ι → ℝ} :
    IsSetCoverKTVCombinedDualFeasible U S w α d yElem ySet ↔
      (∀ i : ι, ∑ e ∈ U ∩ S i, yElem e + ∑ A ∈ Finset.univ.filter
        (fun A : Finset ι ↦ ∑ j ∈ A, α j < d ∧ i ∉ A),
          knapsackCoverCapValue α d A i * ySet A ≤ w i) ∧
        (∀ e ∈ U, 0 ≤ yElem e) ∧ ∀ A : Finset ι, 0 ≤ ySet A := Iff.rfl

/-- Separated dual LP constraints from the source dual formulation (`main.tex:915-920`). -/
@[expose] def IsSetCoverKTVSeparatedDualFeasible [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ)
    (yElem : β → ℝ) (ySet : Finset ι → ℝ) : Prop :=
  (∀ i : ι, ∑ e ∈ U ∩ S i, yElem e ≤ w i) ∧ (∀ i : ι, ∑ A ∈ Finset.univ.filter
    (fun A : Finset ι ↦ ∑ j ∈ A, α j < d ∧ i ∉ A), knapsackCoverCapValue α d A i * ySet A ≤ w i) ∧
    (∀ e ∈ U, 0 ≤ yElem e) ∧ ∀ A : Finset ι, 0 ≤ ySet A

/-- Characterization of `IsSetCoverKTVSeparatedDualFeasible`. -/
theorem isSetCoverKTVSeparatedDualFeasible_iff [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    {yElem : β → ℝ} {ySet : Finset ι → ℝ} :
    IsSetCoverKTVSeparatedDualFeasible U S w α d yElem ySet ↔
      (∀ i : ι, ∑ e ∈ U ∩ S i, yElem e ≤ w i) ∧ (∀ i : ι, ∑ A ∈ Finset.univ.filter
        (fun A : Finset ι ↦ ∑ j ∈ A, α j < d ∧ i ∉ A),
          knapsackCoverCapValue α d A i * ySet A ≤ w i) ∧
        (∀ e ∈ U, 0 ≤ yElem e) ∧ ∀ A : Finset ι, 0 ≤ ySet A := Iff.rfl

/-- **Weak Duality for the Combined KC Dual LP**. -/
theorem setCoverKTV_weak_duality [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    {x : ι → ℝ} {yElem : β → ℝ} {ySet : Finset ι → ℝ}
    (hx : IsSetCoverKTVKCLPFeasible U S α d x)
    (hy : IsSetCoverKTVCombinedDualFeasible U S w α d yElem ySet) :
    ∑ e ∈ U, yElem e + ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ ∑ j ∈ A, α j < d),
      knapsackCoverResidual α d A * ySet A ≤ ∑ i : ι, w i * x i := by
  have h1 : ∑ e ∈ U, yElem e ≤ ∑ i : ι, (∑ e ∈ U ∩ S i, yElem e) * x i := calc
    ∑ e ∈ U, yElem e ≤ ∑ e ∈ U, ∑ i ∈ Finset.univ.filter (fun i ↦ e ∈ S i), x i * yElem e :=
      Finset.sum_le_sum fun e he ↦ by
        have hm := mul_le_mul_of_nonneg_left (hx.1 e he) (hy.2.1 e he)
        rw [Finset.mul_sum] at hm; simpa [mul_comm] using hm
    _ = ∑ i : ι, ∑ e ∈ U ∩ S i, x i * yElem e :=
      (sum_filter_inter_swap (Finset.univ : Finset ι) U S fun i e ↦ x i * yElem e).symm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have h2 : ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ ∑ j ∈ A, α j < d),
        knapsackCoverResidual α d A * ySet A ≤ ∑ i : ι, (∑ A ∈ Finset.univ.filter
          (fun A : Finset ι ↦ ∑ j ∈ A, α j < d ∧ i ∉ A),
          knapsackCoverCapValue α d A i * ySet A) * x i := calc
    _ ≤ ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ ∑ j ∈ A, α j < d),
          ∑ i ∈ Finset.univ \ A, knapsackCoverCapValue α d A i * ySet A * x i :=
        Finset.sum_le_sum fun A hA ↦ by
          have hm := mul_le_mul_of_nonneg_right (hx.2.1 A (Finset.mem_filter.mp hA).2) (hy.2.2 A)
          rw [Finset.sum_mul] at hm; exact hm.trans_eq (Finset.sum_congr rfl fun _ _ ↦ by ring)
    _ = ∑ i : ι, ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ ∑ j ∈ A, α j < d ∧ i ∉ A),
          knapsackCoverCapValue α d A i * ySet A * x i :=
        (sum_kc_swap Finset.univ _ (fun A i ↦ knapsackCoverCapValue α d A i * ySet A * x i)).symm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  have hadd := add_le_add h1 h2
  rw [← Finset.sum_add_distrib] at hadd
  exact hadd.trans (Finset.sum_le_sum fun i _ ↦ (mul_le_mul_of_nonneg_right (hy.1 i)
    (hx.2.2 i)).trans_eq' (by ring))

/-- Integral weak duality: combined-dual objective is at most `setCoverKTVOpt U S w α d`. -/
theorem setCoverKTV_weak_duality_opt [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ} {yElem : β → ℝ} {ySet : Finset ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I)
    (hy : IsSetCoverKTVCombinedDualFeasible U S w α d yElem ySet) :
    ∑ e ∈ U, yElem e + ∑ A ∈ Finset.univ.filter (fun A : Finset ι ↦ ∑ j ∈ A, α j < d),
      knapsackCoverResidual α d A * ySet A ≤ setCoverKTVOpt U S w α d :=
  le_setCoverKTVOpt hfeas fun I hI ↦
    (show ∑ i : ι, w i * (if i ∈ I then (1 : ℝ) else 0) = ∑ i ∈ I, w i by simp [mul_ite]) ▸
      setCoverKTV_weak_duality (hI.indicator_isSetCoverKTVKCLPFeasible hα) hy

/-- Counterexample refuting weak duality for `IsSetCoverKTVSeparatedDualFeasible` (`2 > 1`). -/
theorem separatedDual_violates_weak_duality :
    let U : Finset (Fin 1) := {0}
    let S : Fin 1 → Finset (Fin 1) := fun _ ↦ {0}
    let w : Fin 1 → ℝ := fun _ ↦ 1
    let α : Fin 1 → ℝ := fun _ ↦ 1
    let yElem : Fin 1 → ℝ := fun _ ↦ 1
    let ySet : Finset (Fin 1) → ℝ := fun A ↦ if A = ∅ then 1 else 0
    IsSetCoverKTVSeparatedDualFeasible U S w α 1 yElem ySet ∧ setCoverKTVOpt U S w α 1 = 1 ∧
      ∑ e ∈ U, yElem e + ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 1) ↦ ∑ j ∈ A, α j < 1),
        knapsackCoverResidual α 1 A * ySet A = 2 ∧
      setCoverKTVOpt U S w α 1 < ∑ e ∈ U, yElem e +
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin 1) ↦ ∑ j ∈ A, α j < 1),
          knapsackCoverResidual α 1 A * ySet A := by
  intro U S w α yElem ySet
  have hflt : Finset.univ.filter (fun A : Finset (Fin 1) ↦ ∑ j ∈ A, α j < 1) = {∅} := by
    ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases Finset.subset_singleton_iff.mp (Finset.subset_univ A : A ⊆ {0}) with rfl | rfl <;>
      simp [α]
  have hsep : IsSetCoverKTVSeparatedDualFeasible U S w α 1 yElem ySet := by
    refine ⟨fun _ ↦ by simp [U, S, yElem, w], fun i ↦ ?_, fun _ _ ↦ by norm_num [yElem],
      fun A ↦ by dsimp [ySet]; split_ifs <;> norm_num⟩
    have hfi : Finset.univ.filter (fun A : Finset (Fin 1) ↦ ∑ j ∈ A, α j < 1 ∧ i ∉ A) = {∅} := by
      ext A; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rcases Finset.subset_singleton_iff.mp (Finset.subset_univ A : A ⊆ {0}) with rfl | rfl <;>
        simp [α, Subsingleton.elim i 0]
    rw [hfi]; simp [knapsackCoverCapValue, knapsackCoverResidual, α, ySet, w]
  have hI0 : IsSetCoverKTVFeasible U S α 1 ({0} : Finset (Fin 1)) :=
    ⟨fun e he ↦ ⟨0, Finset.mem_singleton_self _, by simp [S, Finset.mem_singleton.mp he]⟩,
      by simp [α]⟩
  have hopt : setCoverKTVOpt U S w α 1 = 1 := le_antisymm
    (by simpa [w] using setCoverKTVOpt_le (w := w) hI0)
    (le_setCoverKTVOpt ⟨{0}, hI0⟩ fun I hI ↦ by
      obtain ⟨i, hiI, _⟩ := (isSetCoverKTVFeasible_iff.mp hI).1 0 (Finset.mem_singleton_self _)
      simpa [w] using Finset.single_le_sum (f := w) (fun _ _ ↦ by norm_num [w]) hiI)
  have hdual : ∑ e ∈ U, yElem e + ∑ A ∈ Finset.univ.filter
      (fun A : Finset (Fin 1) ↦ ∑ j ∈ A, α j < 1), knapsackCoverResidual α 1 A * ySet A = 2 := by
    rw [hflt]; simp [U, yElem, ySet, knapsackCoverResidual]; norm_num
  exact ⟨hsep, hopt, hdual, by linarith⟩

end KCLP

/-! ### Section 3: Primal–Dual Phases, Algorithm 1, Repaired Algorithm, and Corollaries -/

section PrimalDualPhases

variable {ι β : Type*}

/-- Recursive worker for `knapsackCoverPhase`. -/
noncomputable def knapsackCoverPhaseAux [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (d : ℝ) :
    ℕ → Finset ι → (Finset ι → ℝ) → (ι → ℝ) → Finset ι × (Finset ι → ℝ) × ℕ
  | 0, A, ySet, _ => (A, ySet, 0)
  | k + 1, A, ySet, wRem =>
    if _hd : d ≤ ∑ i ∈ A, α i then (A, ySet, 0)
    else
      let cand := (Finset.univ \ A).filter (fun i ↦ 0 < knapsackCoverCapValue α d A i)
      if hc : cand.Nonempty then
        let iMin := argminFinset cand hc (fun i ↦ wRem i / knapsackCoverCapValue α d A i)
        let delta := wRem iMin / knapsackCoverCapValue α d A iMin
        let res := knapsackCoverPhaseAux α d k (insert iMin A)
          (Function.update ySet A (ySet A + delta))
          (fun j ↦ if j ∈ A then wRem j else wRem j - delta * knapsackCoverCapValue α d A j)
        (res.1, res.2.1, res.2.2 + 1)
      else (A, ySet, 0)

/-- Primal–dual Knapsack-Cover phase from `A₀`, `w'`, `α`, `d`, returning `(X, ySet)`. -/
noncomputable def knapsackCoverPhase [Fintype ι] [DecidableEq ι]
    (A₀ : Finset ι) (w' α : ι → ℝ) (d : ℝ) : Finset ι × (Finset ι → ℝ) :=
  let res := knapsackCoverPhaseAux α d (Fintype.card ι - A₀.card) A₀ 0 w'; (res.1, res.2.1)

/-- Number of iterations executed by `knapsackCoverPhase`. -/
noncomputable def knapsackCoverPhaseSteps [Fintype ι] [DecidableEq ι]
    (A₀ : Finset ι) (w' α : ι → ℝ) (d : ℝ) : ℕ :=
  (knapsackCoverPhaseAux α d (Fintype.card ι - A₀.card) A₀ 0 w').2.2

private lemma knapsackCoverPhaseAux_stop [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (d : ℝ) (k : ℕ)
    (A : Finset ι) (ySet : Finset ι → ℝ) (wRem : ι → ℝ) (hd : d ≤ ∑ i ∈ A, α i) :
    knapsackCoverPhaseAux α d (k + 1) A ySet wRem = (A, ySet, 0) := by
  dsimp [knapsackCoverPhaseAux]; split_ifs; rfl

private lemma knapsackCoverPhaseAux_step [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (d : ℝ) (k : ℕ)
    (A : Finset ι) (ySet : Finset ι → ℝ) (wRem : ι → ℝ) (hd : ¬ d ≤ ∑ i ∈ A, α i)
    (hc : ((Finset.univ \ A).filter fun i ↦ 0 < knapsackCoverCapValue α d A i).Nonempty)
    {iMin : ι} (hi : argminFinset ((Finset.univ \ A).filter fun i ↦
      0 < knapsackCoverCapValue α d A i) hc
      (fun i ↦ wRem i / knapsackCoverCapValue α d A i) = iMin) :
    knapsackCoverPhaseAux α d (k + 1) A ySet wRem =
      let delta := wRem iMin / knapsackCoverCapValue α d A iMin
      let res := knapsackCoverPhaseAux α d k (insert iMin A)
        (Function.update ySet A (ySet A + delta))
        (fun j ↦ if j ∈ A then wRem j else wRem j - delta * knapsackCoverCapValue α d A j)
      (res.1, res.2.1, res.2.2 + 1) := by
  dsimp [knapsackCoverPhaseAux]; split_ifs; subst hi; rfl

private lemma knapsackCoverPhaseAux_inv [Fintype ι] [DecidableEq ι]
    (w' α : ι → ℝ) (d : ℝ) (hα : ∀ i, 0 ≤ α i) (hd_univ : d ≤ ∑ i : ι, α i) :
    ∀ (fuel : ℕ) (A₀ A : Finset ι) (ySet : Finset ι → ℝ) (wRem : ι → ℝ),
      A₀ ⊆ A → Fintype.card ι - A.card ≤ fuel → (∀ i, 0 ≤ wRem i) → (∀ i ∈ A \ A₀, wRem i = 0) →
      (∀ B, 0 ≤ ySet B) → (∀ B, ySet B ≠ 0 → ∑ j ∈ B, α j < d ∧ B ⊂ A) →
      (∀ i, wRem i + ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d ∧ i ∉ B),
        knapsackCoverCapValue α d B i * ySet B = w' i) →
      let res := knapsackCoverPhaseAux α d fuel A ySet wRem
      A ⊆ res.1 ∧ d ≤ ∑ i ∈ res.1, α i ∧ res.2.2 ≤ Fintype.card ι - A.card ∧
        (∀ B, 0 ≤ res.2.1 B) ∧ (∀ i, ∑ B ∈ Finset.univ.filter
          (fun B : Finset ι ↦ ∑ j ∈ B, α j < d ∧ i ∉ B),
          knapsackCoverCapValue α d B i * res.2.1 B ≤ w' i) ∧
        (∀ i ∈ res.1 \ A₀, ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d ∧ i ∉ B),
          knapsackCoverCapValue α d B i * res.2.1 B = w' i) ∧
        ((res.1 = A ∧ res.2.1 = ySet ∧ res.2.2 = 0) ∨
          ∃ Xprev l, l ∉ Xprev ∧ A ⊆ Xprev ∧ insert l Xprev = res.1 ∧ ∑ j ∈ Xprev, α j < d ∧
            ∀ B, res.2.1 B ≠ ySet B → A ⊆ B ∧ B ⊆ Xprev ∧ ∑ j ∈ B, α j < d) := by
  intro fuel; induction fuel with
  | zero =>
    intro A₀ A ySet wRem _ hfuel hwRem htight hy_nn _ hbal
    have hA_eq := Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A) (by omega))
    dsimp [knapsackCoverPhaseAux]
    exact ⟨Finset.Subset.rfl, hA_eq ▸ hd_univ, Nat.zero_le _, hy_nn,
      fun i ↦ by linarith [hbal i, hwRem i],
      fun i hi ↦ by linarith [hbal i, htight i hi], Or.inl ⟨rfl, rfl, rfl⟩⟩
  | succ k ih =>
    intro A₀ A ySet wRem hA₀A hfuel hwRem htight hy_nn hy_sup hbal
    dsimp [knapsackCoverPhaseAux]; split_ifs with hd_le hc
    · exact ⟨Finset.Subset.rfl, hd_le, Nat.zero_le _, hy_nn, fun i ↦ by linarith [hbal i, hwRem i],
        fun i hi ↦ by linarith [hbal i, htight i hi], Or.inl ⟨rfl, rfl, rfl⟩⟩
    · have hlt : ∑ i ∈ A, α i < d := not_le.mp hd_le
      let cand := (Finset.univ \ A).filter (fun i ↦ 0 < knapsackCoverCapValue α d A i)
      change cand.Nonempty at hc
      let iMin := argminFinset cand hc (fun i ↦ wRem i / knapsackCoverCapValue α d A i)
      let delta := wRem iMin / knapsackCoverCapValue α d A iMin
      let A' := insert iMin A; let ySet' := Function.update ySet A (ySet A + delta)
      let wRem' := fun j ↦ if j ∈ A then wRem j else wRem j - delta * knapsackCoverCapValue α d A j
      have hiMin_notMem : iMin ∉ A :=
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (argminFinset_mem hc _)).1).2
      have hiMin_pos : 0 < knapsackCoverCapValue α d A iMin :=
        (Finset.mem_filter.mp (argminFinset_mem hc _)).2
      have hyA_zero : ySet A = 0 := by_contra fun hne ↦ (hy_sup A hne).2.false
      have hA'_card : A'.card = A.card + 1 := Finset.card_insert_of_notMem hiMin_notMem
      have hwRem'_nn : ∀ j, 0 ≤ wRem' j := fun j ↦ by
        dsimp [wRem']; split_ifs with hjA
        · exact hwRem j
        · by_cases hcp : 0 < knapsackCoverCapValue α d A j
          · linarith [(le_div_iff₀ hcp).mp (argminFinset_le hc
              (fun i ↦ wRem i / knapsackCoverCapValue α d A i)
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjA⟩, hcp⟩))]
          · simp [le_antisymm (not_lt.mp hcp) (knapsackCoverCapValue_nonneg (hα j) hlt.le), hwRem j]
      have htight' : ∀ j ∈ A' \ A₀, wRem' j = 0 := fun j hj ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with rfl | hjA
        · simp only [wRem', hiMin_notMem, ↓reduceIte]
          linarith [div_mul_cancel₀ (wRem iMin) hiMin_pos.ne']
        · simp [wRem', hjA, htight j (Finset.mem_sdiff.mpr ⟨hjA, (Finset.mem_sdiff.mp hj).2⟩)]
      have hy'_nn : ∀ B, 0 ≤ ySet' B := fun B ↦ by
        dsimp [ySet']; rw [Function.update_apply]; split_ifs
        exacts [add_nonneg (hy_nn A) (div_nonneg (hwRem iMin) hiMin_pos.le), hy_nn B]
      have hy'_sup : ∀ B, ySet' B ≠ 0 → ∑ j ∈ B, α j < d ∧ B ⊂ A' := fun B hB ↦ by
        dsimp [ySet'] at hB; rw [Function.update_apply] at hB; split_ifs at hB with hBA
        exacts [hBA ▸ ⟨hlt, Finset.ssubset_insert hiMin_notMem⟩,
          ⟨(hy_sup B hB).1, (hy_sup B hB).2.trans (Finset.ssubset_insert hiMin_notMem)⟩]
      have hbal' : ∀ i, wRem' i + ∑ B ∈ Finset.univ.filter
          (fun B : Finset ι ↦ ∑ j ∈ B, α j < d ∧ i ∉ B),
            knapsackCoverCapValue α d B i * ySet' B = w' i := fun i ↦ by
        let Fᵢ := Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d ∧ i ∉ B)
        have hF_split : ∑ B ∈ Fᵢ, knapsackCoverCapValue α d B i * ySet' B =
            ∑ B ∈ Fᵢ, knapsackCoverCapValue α d B i * ySet B +
              if i ∈ A then 0 else knapsackCoverCapValue α d A i * delta := by
          by_cases hiA : i ∈ A
          · simp only [hiA, ↓reduceIte, add_zero]
            exact Finset.sum_congr rfl fun B hB ↦ by dsimp [ySet']; rw [Function.update_of_ne
              (by rintro rfl; exact (Finset.mem_filter.mp hB).2.2 hiA)]
          · have hAm : A ∈ Fᵢ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hiA⟩
            have hrest : ∑ B ∈ Fᵢ.erase A, knapsackCoverCapValue α d B i * ySet' B =
                ∑ B ∈ Fᵢ.erase A, knapsackCoverCapValue α d B i * ySet B :=
              Finset.sum_congr rfl fun B hB ↦ by
                dsimp [ySet']; rw [Function.update_of_ne (Finset.mem_erase.mp hB).1]
            rw [← Finset.add_sum_erase Fᵢ _ hAm, ← Finset.add_sum_erase Fᵢ _ hAm, hrest]
            simp only [hiA, ↓reduceIte, ySet', Function.update_self, hyA_zero, zero_add]; ring
        rw [hF_split]; dsimp [wRem']; split_ifs <;> linarith [hbal i]
      obtain ⟨hsub, hcov, hsteps, hres_nn, hdual, htight_res, htail⟩ :=
        ih A₀ A' ySet' wRem' (hA₀A.trans (Finset.subset_insert _ _)) (by omega) hwRem'_nn htight'
          hy'_nn hy'_sup hbal'
      have hltA : A.card < Fintype.card ι := by_contra fun hno ↦ hd_le
        ((Finset.eq_univ_of_card A (le_antisymm (Finset.card_le_univ A) (by omega))) ▸ hd_univ)
      refine ⟨(Finset.subset_insert iMin A).trans hsub, hcov,
        (Nat.add_le_add_right hsteps 1).trans (by omega), hres_nn, hdual, htight_res, Or.inr ?_⟩
      rcases htail with ⟨hXeq, hyeq, _⟩ | ⟨Xprev, l, hl, hA'X, hins, hX_lt, hB_info⟩
      · refine ⟨A, iMin, hiMin_notMem, Finset.Subset.rfl, hXeq.symm, hlt, fun B hB ↦ ?_⟩
        rw [hyeq] at hB; dsimp [ySet'] at hB; rw [Function.update_apply] at hB
        split_ifs at hB with hBA
        · rw [hBA]; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, hlt⟩
        · exact False.elim (hB rfl)
      · refine ⟨Xprev, l, hl, (Finset.subset_insert iMin A).trans hA'X, hins, hX_lt, fun B hB ↦ ?_⟩
        by_cases hBy : (knapsackCoverPhaseAux α d k A' ySet' wRem').2.1 B ≠ ySet' B
        · exact ⟨(Finset.subset_insert iMin A).trans (hB_info B hBy).1, (hB_info B hBy).2⟩
        · push Not at hBy; rw [hBy] at hB; dsimp [ySet'] at hB; rw [Function.update_apply] at hB
          split_ifs at hB with hBA
          · rw [hBA]; exact ⟨Finset.Subset.rfl, (Finset.subset_insert iMin A).trans hA'X, hlt⟩
          · exact False.elim (hB rfl)
    · exfalso; have hlt : ∑ i ∈ A, α i < d := not_le.mp hd_le
      have hsplit := Finset.sum_sdiff (Finset.subset_univ A) (f := α)
      obtain ⟨i, hi, hi_pos⟩ : ∃ i ∈ Finset.univ \ A, 0 < α i := by
        by_contra hno; push Not at hno; linarith [Finset.sum_nonpos hno]
      exact hc ⟨i, Finset.mem_filter.mpr ⟨hi, lt_min hi_pos (sub_pos.mpr hlt)⟩⟩

/-- Correctness, dual feasibility, iteration bound, and `2`-factor residual cost bound for
`knapsackCoverPhase`. -/
theorem knapsackCoverPhase_spec [Fintype ι] [DecidableEq ι]
    {A₀ : Finset ι} {w' α : ι → ℝ} {d : ℝ}
    (hw' : ∀ i, 0 ≤ w' i) (hα : ∀ i, 0 ≤ α i) (hd_univ : d ≤ ∑ i : ι, α i) :
    A₀ ⊆ (knapsackCoverPhase A₀ w' α d).1 ∧ d ≤ ∑ i ∈ (knapsackCoverPhase A₀ w' α d).1, α i ∧
      knapsackCoverPhaseSteps A₀ w' α d ≤ Fintype.card ι - A₀.card ∧
      (∀ B, 0 ≤ (knapsackCoverPhase A₀ w' α d).2 B) ∧
      (∀ i, ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d ∧ i ∉ B),
        knapsackCoverCapValue α d B i * (knapsackCoverPhase A₀ w' α d).2 B ≤ w' i) ∧
      ∑ i ∈ (knapsackCoverPhase A₀ w' α d).1 \ A₀, w' i ≤
        2 * ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d),
          knapsackCoverResidual α d B * (knapsackCoverPhase A₀ w' α d).2 B := by
  have hinv := knapsackCoverPhaseAux_inv w' α d hα hd_univ (Fintype.card ι - A₀.card) A₀ A₀ 0 w'
    Finset.Subset.rfl le_rfl hw' (fun _ h ↦ False.elim (by simp at h)) (fun _ ↦ le_rfl)
    (fun _ h ↦ False.elim (h rfl)) (fun _ ↦ by simp)
  dsimp only at hinv; rcases hinv with ⟨hsub, hd_le, hsteps, hy_nn, hdual, htight, htail⟩
  refine ⟨hsub, hd_le, hsteps, hy_nn, hdual, ?_⟩
  rcases htail with ⟨hXeq, _, _⟩ | ⟨Xprev, l, hl, _, hins, hX_lt, hB_info⟩
  · change ∑ i ∈ (knapsackCoverPhaseAux α d _ A₀ 0 w').1 \ A₀, w' i ≤ _
    rw [hXeq, Finset.sdiff_self, Finset.sum_empty]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun B hB ↦
      mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hB).2.le) (hy_nn B))
  · set res := knapsackCoverPhaseAux α d (Fintype.card ι - A₀.card) A₀ 0 w'
    have hcost_eq : ∑ i ∈ res.1 \ A₀, w' i = ∑ B ∈ Finset.univ.filter
        (fun B : Finset ι ↦ ∑ j ∈ B, α j < d),
          res.2.1 B * ∑ i ∈ (res.1 \ A₀) \ B, knapsackCoverCapValue α d B i := by
      rw [Finset.sum_congr rfl fun i hi ↦ (htight i hi).symm, sum_kc_swap]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    change ∑ i ∈ res.1 \ A₀, w' i ≤ 2 * ∑ B ∈ Finset.univ.filter
      (fun B : Finset ι ↦ ∑ j ∈ B, α j < d), knapsackCoverResidual α d B * res.2.1 B
    rw [hcost_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun B _ ↦ ?_
    by_cases hBy : res.2.1 B = 0; · simp [hBy]
    obtain ⟨hA₀B, hBX, _⟩ := hB_info B hBy; have hl_notB : l ∉ B := fun hlB ↦ hl (hBX hlB)
    have hset : (res.1 \ A₀) \ B = insert l (Xprev \ B) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, ← hins]
      exact ⟨fun ⟨h1, hiB⟩ ↦ h1.1.elim (fun h ↦ Or.inl h) fun h ↦ Or.inr ⟨h, hiB⟩,
        fun h ↦ h.elim (fun h ↦ by subst h; exact ⟨⟨Or.inl rfl, fun ha ↦ hl_notB (hA₀B ha)⟩,
          hl_notB⟩) fun ⟨h1, h2⟩ ↦ ⟨⟨Or.inr h1, fun ha ↦ h2 (hA₀B ha)⟩, h2⟩⟩
    have hsum_cap : ∑ i ∈ (res.1 \ A₀) \ B, knapsackCoverCapValue α d B i ≤
        2 * knapsackCoverResidual α d B := by
      rw [hset, Finset.sum_insert (fun h ↦ hl (Finset.mem_sdiff.mp h).1)]
      have h1 := knapsackCoverCapValue_le_residual α d B l
      have h2 := Finset.sum_le_sum (s := Xprev \ B) fun i _ ↦ knapsackCoverCapValue_le_self α d B i
      have h3 := Finset.sum_sdiff hBX (f := α)
      rw [knapsackCoverResidual] at h1 ⊢; linarith
    exact (mul_le_mul_of_nonneg_left hsum_cap (hy_nn B)).trans_eq (by ring)

/-- Maximum element frequency across `U` relative to `S : ι → Finset β`. -/
@[expose] def maxFreq [Fintype ι] [DecidableEq β] (U : Finset β) (S : ι → Finset β) : ℕ :=
  U.sup fun e ↦ (Finset.univ.filter fun i ↦ e ∈ S i).card

/-- Every element `e ∈ U` appears in at most `maxFreq U S` sets. -/
theorem card_filter_mem_le_maxFreq [Fintype ι] [DecidableEq β] {U : Finset β}
    {S : ι → Finset β} {e : β} (he : e ∈ U) :
    (Finset.univ.filter fun i ↦ e ∈ S i).card ≤ maxFreq U S :=
  Finset.le_sup (f := fun e ↦ (Finset.univ.filter fun i ↦ e ∈ S i).card) he

private lemma sum_inter_mem_le_maxFreq_mul [Fintype ι] [DecidableEq β] {U : Finset β}
    {S : ι → Finset β} (X : Finset ι) {yElem : β → ℝ} (hy : ∀ e ∈ U, 0 ≤ yElem e) :
    ∑ i ∈ X, ∑ e ∈ U ∩ S i, yElem e ≤ (maxFreq U S : ℝ) * ∑ e ∈ U, yElem e := by
  calc ∑ i ∈ X, ∑ e ∈ U ∩ S i, yElem e
      = ∑ e ∈ U, ((X.filter (fun i ↦ e ∈ S i)).card : ℝ) * yElem e := by
        rw [sum_filter_inter_swap]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ e ∈ U, (maxFreq U S : ℝ) * yElem e := Finset.sum_le_sum fun e he ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
          ((Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
            (card_filter_mem_le_maxFreq he))) (hy e he)
    _ = (maxFreq U S : ℝ) * ∑ e ∈ U, yElem e := (Finset.mul_sum _ _ _).symm

/-- Recursive worker for `setCoverPDPhase`. -/
noncomputable def setCoverPDPhaseAux [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) :
    ℕ → Finset ι → (β → ℝ) → (ι → ℝ) → Finset ι × (β → ℝ) × ℕ
  | 0, A, yElem, _ => (A, yElem, 0)
  | k + 1, A, yElem, wRem =>
    let uncov := U \ A.biUnion S
    if hU : uncov.Nonempty then
      let e := hU.choose; let cand := Finset.univ.filter (fun i ↦ e ∈ S i)
      if hc : cand.Nonempty then
        let iMin := argminFinset cand hc wRem; let delta := wRem iMin
        let res := setCoverPDPhaseAux U S k (insert iMin A)
          (Function.update yElem e (yElem e + delta))
          (fun j ↦ if e ∈ S j then wRem j - delta else wRem j)
        (res.1, res.2.1, res.2.2 + 1)
      else (A, yElem, 0)
    else (A, yElem, 0)

/-- Primal–dual Set Cover phase from `A₀`, `U`, `S`, `w'`, returning `(A', yElem)`. -/
noncomputable def setCoverPDPhase [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (A₀ : Finset ι) (U : Finset β) (S : ι → Finset β) (w' : ι → ℝ) : Finset ι × (β → ℝ) :=
  let res := setCoverPDPhaseAux U S U.card A₀ 0 w'; (res.1, res.2.1)

/-- Number of iterations executed by `setCoverPDPhase`. -/
noncomputable def setCoverPDPhaseSteps [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (A₀ : Finset ι) (U : Finset β) (S : ι → Finset β) (w' : ι → ℝ) : ℕ :=
  (setCoverPDPhaseAux U S U.card A₀ 0 w').2.2

private lemma setCoverPDPhaseAux_stop [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (k : ℕ) (A : Finset ι) (yElem : β → ℝ) (wRem : ι → ℝ)
    (hU : ¬ (U \ A.biUnion S).Nonempty) :
    setCoverPDPhaseAux U S (k + 1) A yElem wRem = (A, yElem, 0) := by
  dsimp [setCoverPDPhaseAux]; split_ifs; rfl

private lemma setCoverPDPhaseAux_step [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (k : ℕ) (A : Finset ι) (yElem : β → ℝ) (wRem : ι → ℝ)
    (hU : (U \ A.biUnion S).Nonempty) {e : β} (he : hU.choose = e)
    (hc : (Finset.univ.filter fun i ↦ e ∈ S i).Nonempty) {iMin : ι}
    (hi : argminFinset (Finset.univ.filter fun i ↦ e ∈ S i) hc wRem = iMin) :
    setCoverPDPhaseAux U S (k + 1) A yElem wRem =
      let delta := wRem iMin
      let res := setCoverPDPhaseAux U S k (insert iMin A)
        (Function.update yElem e (yElem e + delta))
        (fun j ↦ if e ∈ S j then wRem j - delta else wRem j)
      (res.1, res.2.1, res.2.2 + 1) := by
  dsimp [setCoverPDPhaseAux]; subst he; split_ifs; subst hi; rfl

private lemma setCoverPDPhaseAux_inv [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w' : ι → ℝ) (hcov : IsSetCover U S Finset.univ) :
    ∀ (fuel : ℕ) (A₀ A : Finset ι) (yElem : β → ℝ) (wRem : ι → ℝ),
      A₀ ⊆ A → (U \ A.biUnion S).card ≤ fuel → (∀ i, 0 ≤ wRem i) → (∀ i ∈ A \ A₀, wRem i = 0) →
      (∀ e, 0 ≤ yElem e) → (∀ e, yElem e ≠ 0 → e ∈ U ∩ A.biUnion S) →
      (∀ i, wRem i + ∑ e ∈ U ∩ S i, yElem e = w' i) →
      let res := setCoverPDPhaseAux U S fuel A yElem wRem
      A ⊆ res.1 ∧ IsSetCover U S res.1 ∧ res.2.2 ≤ (U \ A.biUnion S).card ∧
        (∀ e ∈ U, 0 ≤ res.2.1 e) ∧ (∀ i, ∑ e ∈ U ∩ S i, res.2.1 e ≤ w' i) ∧
        (∀ i ∈ res.1 \ A₀, ∑ e ∈ U ∩ S i, res.2.1 e = w' i) := by
  intro fuel; induction fuel with
  | zero =>
    intro A₀ A yElem wRem _ hfuel hwRem htight hy_nn _ hbal
    have hcovA : IsSetCover U S A := by
      rw [isSetCover_iff_subset_biUnion, ← Finset.sdiff_eq_empty_iff_subset]
      exact Finset.card_eq_zero.mp (Nat.le_zero.mp hfuel)
    dsimp [setCoverPDPhaseAux]
    exact ⟨Finset.Subset.rfl, hcovA, Nat.zero_le _, fun e _ ↦ hy_nn e,
      fun i ↦ by linarith [hbal i, hwRem i], fun i hi ↦ by linarith [hbal i, htight i hi]⟩
  | succ k ih =>
    intro A₀ A yElem wRem hA₀A hfuel hwRem htight hy_nn hy_sup hbal
    dsimp [setCoverPDPhaseAux]; split_ifs with hU hc
    · let e := hU.choose; let cand := Finset.univ.filter (fun i ↦ e ∈ S i)
      change cand.Nonempty at hc
      let iMin := argminFinset cand hc wRem; let delta := wRem iMin
      let A' := insert iMin A; let yElem' := Function.update yElem e (yElem e + delta)
      let wRem' := fun j ↦ if e ∈ S j then wRem j - delta else wRem j
      have he_mem : e ∈ U \ A.biUnion S := hU.choose_spec
      have heU := (Finset.mem_sdiff.mp he_mem).1
      have he_notCov := (Finset.mem_sdiff.mp he_mem).2
      have heiMin : e ∈ S iMin := (Finset.mem_filter.mp (argminFinset_mem hc wRem)).2
      have he_cov' : e ∈ A'.biUnion S :=
        Finset.mem_biUnion.mpr ⟨iMin, Finset.mem_insert_self _ _, heiMin⟩
      have hlt_card : (U \ A'.biUnion S).card < (U \ A.biUnion S).card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl
          (Finset.biUnion_subset_biUnion_of_subset_left S (Finset.subset_insert _ _)),
          fun heq ↦ (Finset.mem_sdiff.mp (heq ▸ he_mem)).2 he_cov'⟩)
      have hye_zero : yElem e = 0 :=
        by_contra fun hne ↦ he_notCov (Finset.mem_inter.mp (hy_sup e hne)).2
      have hwRem'_nn : ∀ j, 0 ≤ wRem' j := fun j ↦ by
        dsimp [wRem']; split_ifs with hej
        · linarith [argminFinset_le hc wRem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hej⟩)]
        · exact hwRem j
      have htight' : ∀ j ∈ A' \ A₀, wRem' j = 0 := fun j hj ↦ by
        rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hj).1 with rfl | hjA
        · simp [wRem', heiMin, delta]
        · have hej : e ∉ S j := fun h ↦ he_notCov (Finset.mem_biUnion.mpr ⟨j, hjA, h⟩)
          simp [wRem', hej, htight j (Finset.mem_sdiff.mpr ⟨hjA, (Finset.mem_sdiff.mp hj).2⟩)]
      have hy'_nn : ∀ e', 0 ≤ yElem' e' := fun e' ↦ by
        dsimp [yElem']; rw [Function.update_apply]; split_ifs
        exacts [add_nonneg (hy_nn e) (hwRem iMin), hy_nn e']
      have hy'_sup : ∀ e', yElem' e' ≠ 0 → e' ∈ U ∩ A'.biUnion S := fun e' he' ↦ by
        dsimp [yElem'] at he'; rw [Function.update_apply] at he'; split_ifs at he' with hee
        · subst hee; exact Finset.mem_inter.mpr ⟨heU, he_cov'⟩
        · have h := Finset.mem_inter.mp (hy_sup e' he')
          exact Finset.mem_inter.mpr ⟨h.1, Finset.biUnion_subset_biUnion_of_subset_left S
            (Finset.subset_insert _ _) h.2⟩
      have hbal' : ∀ i, wRem' i + ∑ e' ∈ U ∩ S i, yElem' e' = w' i := fun i ↦ by
        by_cases hei : e ∈ S i
        · have hrest : ∑ e' ∈ (U ∩ S i).erase e, yElem' e' = ∑ e' ∈ (U ∩ S i).erase e, yElem e' :=
            Finset.sum_congr rfl fun e' he' ↦ by
              dsimp [yElem']; rw [Function.update_of_ne (Finset.mem_erase.mp he').1]
          have hsplit : ∑ e' ∈ U ∩ S i, yElem' e' = delta + ∑ e' ∈ U ∩ S i, yElem e' := by
            rw [← Finset.add_sum_erase (U ∩ S i) _ (Finset.mem_inter.mpr ⟨heU, hei⟩),
              ← Finset.add_sum_erase (U ∩ S i) _ (Finset.mem_inter.mpr ⟨heU, hei⟩), hrest]
            simp only [yElem', Function.update_self, hye_zero, zero_add, add_comm]
          rw [hsplit]; simp only [wRem', hei, ↓reduceIte]; linarith [hbal i]
        · have heq : ∑ e' ∈ U ∩ S i, yElem' e' = ∑ e' ∈ U ∩ S i, yElem e' :=
            Finset.sum_congr rfl fun e' he' ↦ by
              dsimp [yElem']
              rw [Function.update_of_ne (by rintro rfl; exact hei (Finset.mem_inter.mp he').2)]
          rw [heq]; simp only [wRem', hei, ↓reduceIte]; exact hbal i
      obtain ⟨hsub, hcov_res, hsteps, hres_nn, hdual, htight_res⟩ :=
        ih A₀ A' yElem' wRem' (hA₀A.trans (Finset.subset_insert _ _)) (by omega) hwRem'_nn htight'
          hy'_nn hy'_sup hbal'
      refine ⟨(Finset.subset_insert iMin A).trans hsub, hcov_res,
        (Nat.add_le_add_right hsteps 1).trans (by omega), hres_nn, hdual, htight_res⟩
    · exfalso
      obtain ⟨i, _, hei⟩ := (isSetCover_iff.mp hcov) hU.choose
        (Finset.mem_sdiff.mp hU.choose_spec).1
      exact hc ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hei⟩⟩
    · have hcovA : IsSetCover U S A := by
        rw [isSetCover_iff_subset_biUnion, ← Finset.sdiff_eq_empty_iff_subset,
          Finset.not_nonempty_iff_eq_empty.mp hU]
      exact ⟨Finset.Subset.rfl, hcovA, Nat.zero_le _, fun e _ ↦ hy_nn e,
        fun i ↦ by linarith [hbal i, hwRem i], fun i hi ↦ by linarith [hbal i, htight i hi]⟩

/-- Correctness, dual feasibility, iteration bound, and `maxFreq`-factor cost bound for
`setCoverPDPhase`. -/
theorem setCoverPDPhase_spec [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {A₀ : Finset ι} {U : Finset β} {S : ι → Finset β} {w' : ι → ℝ}
    (hw' : ∀ i, 0 ≤ w' i) (hcov : IsSetCover U S Finset.univ) :
    A₀ ⊆ (setCoverPDPhase A₀ U S w').1 ∧ IsSetCover U S (setCoverPDPhase A₀ U S w').1 ∧
      setCoverPDPhaseSteps A₀ U S w' ≤ U.card ∧
      (∀ e ∈ U, 0 ≤ (setCoverPDPhase A₀ U S w').2 e) ∧
      (∀ i, ∑ e ∈ U ∩ S i, (setCoverPDPhase A₀ U S w').2 e ≤ w' i) ∧
      (∀ i ∈ (setCoverPDPhase A₀ U S w').1 \ A₀,
        ∑ e ∈ U ∩ S i, (setCoverPDPhase A₀ U S w').2 e = w' i) ∧
      ∑ i ∈ (setCoverPDPhase A₀ U S w').1 \ A₀, w' i ≤
        (maxFreq U S : ℝ) * ∑ e ∈ U, (setCoverPDPhase A₀ U S w').2 e := by
  have hinv := setCoverPDPhaseAux_inv U S w' hcov U.card A₀ A₀ 0 w' Finset.Subset.rfl
    (Finset.card_le_card Finset.sdiff_subset) hw' (fun _ h ↦ False.elim (by simp at h))
    (fun _ ↦ le_rfl) (fun _ h ↦ False.elim (h rfl)) (fun _ ↦ by simp)
  dsimp only at hinv; rcases hinv with ⟨hsub, hcov_res, hsteps, hy_nn, hdual, htight⟩
  refine ⟨hsub, hcov_res, hsteps.trans (Finset.card_le_card Finset.sdiff_subset), hy_nn, hdual,
    htight, ?_⟩
  change ∑ i ∈ (setCoverPDPhaseAux U S U.card A₀ 0 w').1 \ A₀, w' i ≤ _
  rw [Finset.sum_congr rfl fun i hi ↦ (htight i hi).symm]
  exact sum_inter_mem_le_maxFreq_mul _ hy_nn

/-- Feasible target-value instances satisfy `d ≤ ∑ α` and full-universe coverability. -/
theorem feasible_univ_bounds [Fintype ι] {U : Finset β} {S : ι → Finset β} {α : ι → ℝ}
    {d : ℝ} (hα : ∀ i, 0 ≤ α i) (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I) :
    d ≤ ∑ i : ι, α i ∧ IsSetCover U S Finset.univ := by
  obtain ⟨I, hI⟩ := hfeas
  exact ⟨(isSetCoverKTVFeasible_iff.mp hI).2.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) fun i _ _ ↦ hα i),
    (isSetCoverKTVFeasible_iff.mp hI).1.mono (Finset.subset_univ I)⟩

/-- Any KC-only dual solution bounds `setCoverKTVOpt` from below. -/
theorem kc_phase_dual_opt [Fintype ι] [DecidableEq ι]
    {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ} (hα : ∀ i, 0 ≤ α i)
    (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I) {ySet : Finset ι → ℝ}
    (hy_nn : ∀ B, 0 ≤ ySet B)
    (hy_dual : ∀ i, ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d ∧ i ∉ B),
      knapsackCoverCapValue α d B i * ySet B ≤ w i) :
    ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d),
      knapsackCoverResidual α d B * ySet B ≤ setCoverKTVOpt U S w α d := by
  classical
  simpa using setCoverKTV_weak_duality_opt hα hfeas
    ⟨fun i ↦ by simpa using hy_dual i, fun _ _ ↦ le_rfl, hy_nn⟩

/-- Paper's Algorithm 1: `knapsackCoverPhase` then `setCoverPDPhase` on `w`. -/
noncomputable def pdscApprox [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ) : Finset ι :=
  (setCoverPDPhase (knapsackCoverPhase ∅ w α d).1 U S w).1

/-- Total iteration count of `pdscApprox`. -/
noncomputable def pdscApproxSteps [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ) : ℕ :=
  knapsackCoverPhaseSteps ∅ w α d + setCoverPDPhaseSteps (knapsackCoverPhase ∅ w α d).1 U S w

/-- Feasibility, iteration bound `≤ m + U.card`, and corrected `(2 + f)`-approximation bound for
Algorithm 1. -/
theorem pdscApprox_cost_le [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hα : ∀ i, 0 ≤ α i)
    (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I) :
    IsSetCoverKTVFeasible U S α d (pdscApprox U S w α d) ∧
      pdscApproxSteps U S w α d ≤ Fintype.card ι + U.card ∧
      ∑ i ∈ pdscApprox U S w α d, w i ≤ (2 + (maxFreq U S : ℝ)) * setCoverKTVOpt U S w α d := by
  obtain ⟨hd_univ, hcov_univ⟩ := feasible_univ_bounds hα hfeas
  obtain ⟨_, hXd, hk_steps, hySet_nn, hySet_dual, hX_cost⟩ :=
    knapsackCoverPhase_spec (A₀ := (∅ : Finset ι)) hw hα hd_univ
  set X := (knapsackCoverPhase ∅ w α d).1; set ySet := (knapsackCoverPhase ∅ w α d).2
  obtain ⟨hXA', hA'cov, hs_steps, hyElem_nn, hyElem_dual, _, hA'_cost⟩ :=
    setCoverPDPhase_spec (A₀ := X) (U := U) (S := S) hw hcov_univ
  set A' := (setCoverPDPhase X U S w).1; set yElem := (setCoverPDPhase X U S w).2
  have hdual1 := kc_phase_dual_opt hα hfeas hySet_nn hySet_dual
  have hdual2 : ∑ e ∈ U, yElem e ≤ setCoverKTVOpt U S w α d := by
    simpa using setCoverKTV_weak_duality_opt hα hfeas
      ⟨fun i ↦ by simpa using hyElem_dual i, hyElem_nn, fun _ ↦ le_rfl⟩
  rw [Finset.sdiff_empty] at hX_cost
  refine ⟨⟨hA'cov, hXd.trans (Finset.sum_le_sum_of_subset_of_nonneg hXA' fun i _ _ ↦ hα i)⟩,
    Nat.add_le_add (hk_steps.trans (Nat.sub_le _ _)) hs_steps, ?_⟩
  rw [pdscApprox, ← Finset.sum_sdiff hXA', add_comm]
  calc ∑ i ∈ X, w i + ∑ i ∈ A' \ X, w i
      ≤ 2 * ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d),
          knapsackCoverResidual α d B * ySet B + (maxFreq U S : ℝ) * ∑ e ∈ U, yElem e :=
        add_le_add hX_cost hA'_cost
    _ ≤ (2 + (maxFreq U S : ℝ)) * setCoverKTVOpt U S w α d := by
        have := add_le_add (mul_le_mul_of_nonneg_left hdual1 (by norm_num : (0 : ℝ) ≤ 2))
          (mul_le_mul_of_nonneg_left hdual2 (Nat.cast_nonneg (maxFreq U S)))
        linarith

/-- Repaired primal–dual algorithm: `setCoverPDPhase` FIRST on `w`, then `knapsackCoverPhase`
SECOND from `A₁` on residual weights `w'(i) = w(i) - ∑_{e ∈ U ∩ S i} yElem e`. -/
noncomputable def reversedPDSCApprox [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ) : Finset ι :=
  let sc := setCoverPDPhase ∅ U S w
  (knapsackCoverPhase sc.1 (fun i ↦ w i - ∑ e ∈ U ∩ S i, sc.2 e) α d).1

/-- Total iteration count of `reversedPDSCApprox`. -/
noncomputable def reversedPDSCApproxSteps [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (S : ι → Finset β) (w α : ι → ℝ) (d : ℝ) : ℕ :=
  let sc := setCoverPDPhase ∅ U S w
  setCoverPDPhaseSteps ∅ U S w +
    knapsackCoverPhaseSteps sc.1 (fun i ↦ w i - ∑ e ∈ U ∩ S i, sc.2 e) α d

/-- Feasibility, iteration bound `≤ m + U.card`, combined dual LP feasibility, and
`max 2 (maxFreq U S)`-approximation bound for `reversedPDSCApprox`. -/
theorem reversedPDSCApprox_cost_le [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {S : ι → Finset β} {w α : ι → ℝ} {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hα : ∀ i, 0 ≤ α i)
    (hfeas : ∃ I : Finset ι, IsSetCoverKTVFeasible U S α d I) :
    IsSetCoverKTVFeasible U S α d (reversedPDSCApprox U S w α d) ∧
      reversedPDSCApproxSteps U S w α d ≤ Fintype.card ι + U.card ∧
      (let yElem := (setCoverPDPhase ∅ U S w).2
       let ySet := (knapsackCoverPhase (setCoverPDPhase ∅ U S w).1
         (fun i ↦ w i - ∑ e ∈ U ∩ S i, yElem e) α d).2
       IsSetCoverKTVCombinedDualFeasible U S w α d yElem ySet) ∧
      ∑ i ∈ reversedPDSCApprox U S w α d, w i ≤
        max 2 (maxFreq U S : ℝ) * setCoverKTVOpt U S w α d := by
  obtain ⟨hd_univ, hcov_univ⟩ := feasible_univ_bounds hα hfeas
  obtain ⟨_, hA₁cov, hs_steps, hyElem_nn, hyElem_dual, hA₁_tight, _⟩ :=
    setCoverPDPhase_spec (A₀ := (∅ : Finset ι)) (U := U) (S := S) hw hcov_univ
  set A₁ := (setCoverPDPhase ∅ U S w).1; set yElem := (setCoverPDPhase ∅ U S w).2
  let w' : ι → ℝ := fun i ↦ w i - ∑ e ∈ U ∩ S i, yElem e
  obtain ⟨hA₁X, hXd, hk_steps, hySet_nn, hySet_dual, hX_cost⟩ :=
    knapsackCoverPhase_spec (A₀ := A₁) (w' := w') (fun i ↦ sub_nonneg.mpr (hyElem_dual i)) hα
      hd_univ
  set X := (knapsackCoverPhase A₁ w' α d).1; set ySet := (knapsackCoverPhase A₁ w' α d).2
  have hy_comb : IsSetCoverKTVCombinedDualFeasible U S w α d yElem ySet :=
    ⟨fun i ↦ by have hi := hySet_dual i; dsimp [w'] at hi; linarith, hyElem_nn, hySet_nn⟩
  have hwd := setCoverKTV_weak_duality_opt hα hfeas hy_comb
  have hw'_zero : ∑ i ∈ A₁, w' i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    have hs1 := hA₁_tight i (by simpa using hi); change w i - ∑ e ∈ U ∩ S i, yElem e = 0; linarith
  have hX_w'_le : ∑ i ∈ X, w' i ≤ 2 * ∑ B ∈ Finset.univ.filter
      (fun B : Finset ι ↦ ∑ j ∈ B, α j < d), knapsackCoverResidual α d B * ySet B := by
    rw [← Finset.sum_sdiff hA₁X, hw'_zero, add_zero]; exact hX_cost
  have hX_w_eq : ∑ i ∈ X, w i = ∑ i ∈ X, w' i + ∑ i ∈ X, ∑ e ∈ U ∩ S i, yElem e := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp [w']; ring
  refine ⟨⟨hA₁cov.mono hA₁X, hXd⟩, by
    change setCoverPDPhaseSteps ∅ U S w + knapsackCoverPhaseSteps A₁ w' α d ≤ _
    omega, hy_comb, ?_⟩
  rw [reversedPDSCApprox]; change ∑ i ∈ X, w i ≤ _; rw [hX_w_eq]
  have hm1 : 2 ≤ max (2 : ℝ) (maxFreq U S : ℝ) := le_max_left _ _
  have hm2 : (maxFreq U S : ℝ) ≤ max (2 : ℝ) (maxFreq U S : ℝ) := le_max_right _ _
  have hkc_nn : 0 ≤ ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d),
      knapsackCoverResidual α d B * ySet B := Finset.sum_nonneg fun B hB ↦
    mul_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hB).2.le) (hySet_nn B)
  have hadd := add_le_add hX_w'_le (sum_inter_mem_le_maxFreq_mul (S := S) X hyElem_nn)
  have hmul : 2 * ∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d),
      knapsackCoverResidual α d B * ySet B + (maxFreq U S : ℝ) * ∑ e ∈ U, yElem e ≤
      max 2 (maxFreq U S : ℝ) * (∑ B ∈ Finset.univ.filter (fun B : Finset ι ↦ ∑ j ∈ B, α j < d),
        knapsackCoverResidual α d B * ySet B + ∑ e ∈ U, yElem e) := by
    rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right hm1 hkc_nn)
      (mul_le_mul_of_nonneg_right hm2 (Finset.sum_nonneg hyElem_nn))
  exact hadd.trans (hmul.trans (mul_le_mul_of_nonneg_left (by linarith [hwd])
    (le_trans (by norm_num) hm1)))

end PrimalDualPhases

/-! ### Section 4: Counterexample to Algorithm 1's Claimed `f`-Approximation Factor -/

section CounterexampleAlgorithm1

/-- Phase 1 witness on `Fin 4`: `knapsackCoverPhase` selects `{0, 1}` on the benchmark weights
`![89, 99, 100, 99]`, values `![9, 10, 100, 0]`, and target `10`. -/
theorem knapsackCoverPhase_fin4_witness :
    let w : Fin 4 → ℝ := ![89, 99, 100, 99]
    let α : Fin 4 → ℝ := ![9, 10, 100, 0]
    (knapsackCoverPhase (∅ : Finset (Fin 4)) w α 10).1 = ({0, 1} : Finset (Fin 4)) := by
  intro w α
  rw [knapsackCoverPhase, show Fintype.card (Fin 4) - (∅ : Finset (Fin 4)).card = 4 by simp]
  have hd0 : ¬ (10 : ℝ) ≤ ∑ i ∈ (∅ : Finset (Fin 4)), α i := by simp
  have hc0 : ((Finset.univ \ (∅ : Finset (Fin 4))).filter
      fun i ↦ 0 < knapsackCoverCapValue α 10 ∅ i).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨by simp, by simp [knapsackCoverCapValue, α]⟩⟩
  have hmin0 : argminFinset ((Finset.univ \ (∅ : Finset (Fin 4))).filter
      fun i ↦ 0 < knapsackCoverCapValue α 10 ∅ i) hc0
      (fun i ↦ w i / knapsackCoverCapValue α 10 ∅ i) = 0 := by
    refine argminFinset_eq_of_unique hc0 _ (Finset.mem_filter.mpr
      ⟨by simp, by simp [knapsackCoverCapValue, α]⟩) fun j hj hj0 ↦ ?_
    have hjc := (Finset.mem_filter.mp hj).2
    fin_cases j
    · exact (hj0 rfl).elim
    · simp [knapsackCoverCapValue, knapsackCoverResidual, w, α]; norm_num
    · simp [knapsackCoverCapValue, knapsackCoverResidual, w, α]; norm_num
    · simp [knapsackCoverCapValue, knapsackCoverResidual, α] at hjc
  rw [knapsackCoverPhaseAux_step α 10 3 ∅ 0 w hd0 hc0 hmin0]; dsimp only
  have hd1 : ¬ (10 : ℝ) ≤ ∑ i ∈ insert (0 : Fin 4) ∅, α i := by simp [α]; norm_num
  have hc1 : ((Finset.univ \ insert (0 : Fin 4) ∅).filter
      fun i ↦ 0 < knapsackCoverCapValue α 10 (insert 0 ∅) i).Nonempty :=
    ⟨1, Finset.mem_filter.mpr
      ⟨by simp, by simp [knapsackCoverCapValue, knapsackCoverResidual, α]; norm_num⟩⟩
  have hmin1 : argminFinset ((Finset.univ \ insert (0 : Fin 4) ∅).filter
      fun i ↦ 0 < knapsackCoverCapValue α 10 (insert 0 ∅) i) hc1
      (fun i ↦ (if i ∈ (∅ : Finset (Fin 4)) then w i else
        w i - (w 0 / knapsackCoverCapValue α 10 ∅ 0) * knapsackCoverCapValue α 10 ∅ i) /
        knapsackCoverCapValue α 10 (insert 0 ∅) i) = 1 := by
    refine argminFinset_eq_of_unique hc1 _ (Finset.mem_filter.mpr
      ⟨by simp, by simp [knapsackCoverCapValue, knapsackCoverResidual, α]; norm_num⟩)
      fun j hj hj1 ↦ ?_
    have hjm := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2
    have hjc := (Finset.mem_filter.mp hj).2
    fin_cases j
    · simp at hjm
    · exact (hj1 rfl).elim
    · simp [knapsackCoverCapValue, knapsackCoverResidual, w, α]; norm_num
    · simp [knapsackCoverCapValue, knapsackCoverResidual, α] at hjc
  rw [knapsackCoverPhaseAux_step _ _ 2 _ _ _ hd1 hc1 hmin1]; dsimp only
  rw [knapsackCoverPhaseAux_stop _ _ 1 _ _ _ (by simp [α])]; ext i; fin_cases i <;> simp

/-- Exact optimum `100` on the benchmark `Fin 4` family whenever `{2}` covers `U` and every cover
omitting `2` contains `3`. -/
theorem setCoverKTVOpt_fin4_eq_100 {β : Type*} (U : Finset β) (S : Fin 4 → Finset β)
    (h2 : IsSetCover U S {2})
    (h3 : ∀ I : Finset (Fin 4), IsSetCover U S I → (2 : Fin 4) ∉ I → (3 : Fin 4) ∈ I) :
    setCoverKTVOpt U S ![89, 99, 100, 99] ![9, 10, 100, 0] 10 = 100 := by
  let w : Fin 4 → ℝ := ![89, 99, 100, 99]; let α : Fin 4 → ℝ := ![9, 10, 100, 0]
  have hw_nn : ∀ v, 0 ≤ w v := fun v ↦ by fin_cases v <;> norm_num [w]
  have hα_nn : ∀ v, 0 ≤ α v := fun v ↦ by fin_cases v <;> norm_num [α]
  have hI2 : IsSetCoverKTVFeasible U S α 10 {2} := ⟨h2, by simp [α]; norm_num⟩
  refine le_antisymm (by simpa [w] using setCoverKTVOpt_le (w := w) hI2)
    (le_setCoverKTVOpt ⟨{2}, hI2⟩ fun I hI ↦ ?_)
  by_cases h2I : (2 : Fin 4) ∈ I
  · exact (by simp [w] : (100 : ℝ) = w 2).symm ▸ Finset.single_le_sum (fun v _ ↦ hw_nn v) h2I
  · have h3I := h3 I hI.1 h2I
    have h01 : (0 : Fin 4) ∈ I ∨ (1 : Fin 4) ∈ I := by_contra fun hno ↦ by
      rw [not_or] at hno
      have hsub : I ⊆ ({3} : Finset (Fin 4)) := fun v hv ↦ by
        fin_cases v <;> [exact absurd hv hno.1; exact absurd hv hno.2; exact absurd hv h2I; simp]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub fun v _ _ ↦ hα_nn v
      have : ∑ v ∈ ({3} : Finset (Fin 4)), α v = 0 := by simp [α]
      linarith [hI.2]
    rcases h01 with h0I | h1I
    · have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w)
        (Finset.insert_subset_iff.mpr ⟨h0I, Finset.singleton_subset_iff.mpr h3I⟩)
        fun v _ _ ↦ hw_nn v
      have : ∑ v ∈ ({0, 3} : Finset (Fin 4)), w v = 188 := by simp [w]; norm_num
      linarith
    · have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := w)
        (Finset.insert_subset_iff.mpr ⟨h1I, Finset.singleton_subset_iff.mpr h3I⟩)
        fun v _ _ ↦ hw_nn v
      have : ∑ v ∈ ({1, 3} : Finset (Fin 4)), w v = 198 := by simp [w]; norm_num
      linarith

/-- 4-vertex star graph on `Fin 4` centered at vertex `2`. -/
@[expose] def starFourGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact h rfl⟩

/-- Decidable adjacency for `starFourGraph`. -/
instance instDecidableRelStarFourGraph : DecidableRel starFourGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2)))

/-- Counterexample refuting the source `f`-approximation claim for
`pdscApprox` on `starFourGraph` (`287 > 200 = 2 * 100`). -/
theorem pdscApprox_not_freq_approx :
    let U : Finset starFourGraph.edgeFinset := Finset.univ
    let S : Fin 4 → Finset starFourGraph.edgeFinset :=
      fun v ↦ Finset.univ.filter fun e ↦ v ∈ edgeFamily starFourGraph e
    let w : Fin 4 → ℝ := ![89, 99, 100, 99]
    let α : Fin 4 → ℝ := ![9, 10, 100, 0]
    maxFreq U S = 2 ∧ setCoverKTVOpt U S w α 10 = 100 ∧
      pdscApprox U S w α 10 = {0, 1, 3} ∧ ∑ i ∈ pdscApprox U S w α 10, w i = 287 ∧
      (maxFreq U S : ℝ) * setCoverKTVOpt U S w α 10 < ∑ i ∈ pdscApprox U S w α 10, w i := by
  intro U S w α
  have hfreq_eq : ∀ e : starFourGraph.edgeFinset,
      (Finset.univ.filter fun v : Fin 4 ↦ e ∈ S v).card = 2 := fun e ↦ by
    rw [show Finset.univ.filter (fun v : Fin 4 ↦ e ∈ S v) = edgeFamily starFourGraph e by
      ext v; simp [S]]
    exact card_edgeFamily starFourGraph e
  let e₃ : starFourGraph.edgeFinset :=
    ⟨s(3, 2), SimpleGraph.mem_edgeFinset.mpr (Or.inr ⟨rfl, by decide⟩)⟩
  have hmaxFreq : maxFreq U S = 2 := le_antisymm
    (Finset.sup_le fun e _ ↦ (hfreq_eq e).le)
    ((hfreq_eq e₃).symm.le.trans (Finset.le_sup
      (f := fun e ↦ (Finset.univ.filter fun i ↦ e ∈ S i).card) (Finset.mem_univ e₃)))
  have hopt_eq : setCoverKTVOpt U S w α 10 = 100 := setCoverKTVOpt_fin4_eq_100 U S
    (fun ⟨e, he⟩ _ ↦ ⟨2, Finset.mem_singleton_self _, by
      induction e using Sym2.ind with | _ u v =>
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (mem_edgeFamily_iff starFourGraph).mpr ?_⟩
      rcases SimpleGraph.mem_edgeFinset.mp he with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp⟩)
    (fun I hI h2 ↦ by
      obtain ⟨v, hvI, hvS⟩ := hI e₃ (Finset.mem_univ _)
      have hm := (mem_edgeFamily_iff starFourGraph).mp (Finset.mem_filter.mp hvS).2
      fin_cases v <;> simp [e₃] at hm <;> [exact absurd hvI h2; exact hvI])
  have huncov : U \ ({0, 1} : Finset (Fin 4)).biUnion S = {e₃} := by
    ext ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
    have huv : starFourGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    simp only [Finset.mem_sdiff, U, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_insert, Finset.mem_singleton, not_exists, not_and, S, Finset.mem_filter,
      mem_edgeFamily_iff]
    fin_cases u <;> fin_cases v <;> try exact absurd huv (by decide)
    all_goals simp [e₃]
  have hpdsc_eq : pdscApprox U S w α 10 = {0, 1, 3} := by
    rw [pdscApprox, knapsackCoverPhase_fin4_witness, setCoverPDPhase]
    obtain ⟨k, hk⟩ :=
      Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨e₃, Finset.mem_univ _⟩).ne'
    rw [hk]
    have hne : (U \ ({0, 1} : Finset (Fin 4)).biUnion S).Nonempty := by rw [huncov]; simp
    have hsome : hne.choose = e₃ := by
      let x := hne.choose
      have hm : x ∈ U \ ({0, 1} : Finset (Fin 4)).biUnion S := hne.choose_spec
      rw [huncov, Finset.mem_singleton] at hm; exact hm
    have hcand : Finset.univ.filter (fun i : Fin 4 ↦ e₃ ∈ S i) = {2, 3} := by
      ext i; fin_cases i <;> simp [S, e₃, mem_edgeFamily_iff]
    have hc : (Finset.univ.filter (fun i : Fin 4 ↦ e₃ ∈ S i)).Nonempty := by rw [hcand]; simp
    have hmin : argminFinset (Finset.univ.filter (fun i : Fin 4 ↦ e₃ ∈ S i)) hc w = 3 := by
      refine argminFinset_eq_of_unique hc w (by rw [hcand]; simp) fun j hj hj3 ↦ ?_
      rw [hcand] at hj; rcases Finset.mem_insert.mp hj with rfl | hj'
      exacts [by simp [w]; norm_num, absurd (Finset.mem_singleton.mp hj') hj3]
    rw [setCoverPDPhaseAux_step U S k _ 0 w hne hsome hc hmin]; dsimp only
    have hcov_all : U \ (insert (3 : Fin 4) ({0, 1} : Finset (Fin 4))).biUnion S = ∅ := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
        Finset.notMem_empty, iff_false]; rintro ⟨heU, hno⟩
      by_cases he : e = e₃
      · subst he; exact hno ⟨3, Or.inl rfl, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_edgeFamily_iff starFourGraph).mpr (by simp [e₃])⟩⟩
      · have hnot : e ∉ U \ ({0, 1} : Finset (Fin 4)).biUnion S := by
          rw [huncov, Finset.mem_singleton]; exact he
        rw [Finset.mem_sdiff, not_and, not_not] at hnot
        rcases Finset.mem_biUnion.mp (hnot heU) with ⟨v, hv, hvS⟩
        rcases Finset.mem_insert.mp hv with rfl | hv'
        exacts [hno ⟨0, Or.inr (Or.inl rfl), hvS⟩, hno ⟨v, Or.inr (Or.inr hv'), hvS⟩]
    cases k with
    | zero => dsimp [setCoverPDPhaseAux]; ext i; fin_cases i <;> simp
    | succ k' =>
      rw [setCoverPDPhaseAux_stop _ _ k' _ _ _ (by rw [hcov_all]; simp)]
      ext i; fin_cases i <;> simp
  have hcost_287 : ∑ i ∈ pdscApprox U S w α 10, w i = 287 := by rw [hpdsc_eq]; simp [w]; norm_num
  refine ⟨hmaxFreq, hopt_eq, hpdsc_eq, hcost_287, ?_⟩
  rw [hmaxFreq, hopt_eq, hcost_287]; norm_num

end CounterexampleAlgorithm1

/-! ### Section 5: Hitting Set and Vertex Cover Approximation Corollaries -/

section CorollariesHittingSetAndVC

variable {ι β : Type*}

/-- Hitting Set Knapsack approximation via `reversedPDSCApprox` on `dualFamily U F`. -/
noncomputable def hittingSetReversedPDSCApprox [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (F : ι → Finset β) (w α : β → ℝ) (target : ℝ) : Finset β :=
  (reversedPDSCApprox Finset.univ (dualFamily U F) (fun u ↦ w u.1) (fun u ↦ α u.1) target).image
    Subtype.val

/-- Hitting Set Knapsack approximation via `pdscApprox` on `dualFamily U F`. -/
noncomputable def hittingSetPDSCApprox [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (U : Finset β) (F : ι → Finset β) (w α : β → ℝ) (target : ℝ) : Finset β :=
  (pdscApprox Finset.univ (dualFamily U F) (fun u ↦ w u.1) (fun u ↦ α u.1) target).image
    Subtype.val

private lemma dual_isSetCoverKTVFeasible_iff [Fintype ι] [DecidableEq β]
    {U : Finset β} {F : ι → Finset β} {α : β → ℝ} {target : ℝ} (J' : Finset U) :
    IsSetCoverKTVFeasible Finset.univ (dualFamily U F) (fun u ↦ α u.1) target J' ↔
      IsHittingSetKTVFeasible U F α target (J'.image Subtype.val) := by
  rw [isSetCoverKTVFeasible_iff, isHittingSetKTVFeasible_iff, isSetCover_iff, isHittingSet_iff]
  have hsub : J'.image Subtype.val ⊆ U := fun x hx ↦
    let ⟨u, _, hu⟩ := Finset.mem_image.mp hx; hu ▸ u.2
  have hsum : ∑ u ∈ J', α u.1 = ∑ x ∈ J'.image Subtype.val, α x :=
    (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h).symm
  simp only [Finset.mem_univ, forall_true_left, mem_dualFamily_iff, Finset.mem_image]
  exact ⟨fun ⟨hcov, hval⟩ ↦
      ⟨hsub, fun i ↦ let ⟨u, huJ', huF⟩ := hcov i; ⟨u.1, huF, u, huJ', rfl⟩, hsum ▸ hval⟩,
    fun ⟨_, hhit, hval⟩ ↦
      ⟨fun i ↦ let ⟨x, hxF, u, huJ', hux⟩ := hhit i; ⟨u, huJ', hux.symm ▸ hxF⟩, hsum ▸ hval⟩⟩

private lemma dual_hittingSet_lift [Fintype ι] [DecidableEq β]
    {U : Finset β} {F : ι → Finset β} {α : β → ℝ} {target : ℝ} {J : Finset β}
    (hJ : IsHittingSetKTVFeasible U F α target J) :
    ∃ J' : Finset U, J'.image Subtype.val = J ∧
      IsSetCoverKTVFeasible Finset.univ (dualFamily U F) (fun u ↦ α u.1) target J' := by
  let J' : Finset U := Finset.univ.filter fun u : U ↦ u.1 ∈ J
  have himg : J'.image Subtype.val = J := by
    ext y; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Subtype.exists, exists_and_right, exists_eq_right, J']
    exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨(isHittingSetKTVFeasible_iff.mp hJ).1 hy, hy⟩⟩
  exact ⟨J', himg, (dual_isSetCoverKTVFeasible_iff J').mpr (himg ▸ hJ)⟩

private lemma maxFreq_dualFamily_le [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {F : ι → Finset β} {dMax : ℕ} (hF : IsBoundedRankFamily F dMax) :
    maxFreq (Finset.univ : Finset ι) (dualFamily U F) ≤ dMax :=
  Finset.sup_le fun i _ ↦
    (Finset.card_le_card_of_injOn Subtype.val
      (fun _ hu ↦ mem_dualFamily_iff.mp (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans ((isBoundedRankFamily_iff.mp hF) i)

private lemma setCoverKTVOpt_dual_eq_hittingSetKTVOpt [Fintype ι] [DecidableEq β]
    (U : Finset β) (F : ι → Finset β) (w α : β → ℝ) (target : ℝ)
    (hfeas : ∃ J : Finset β, IsHittingSetKTVFeasible U F α target J) :
    setCoverKTVOpt Finset.univ (dualFamily U F) (fun u ↦ w u.1) (fun u ↦ α u.1) target =
      hittingSetKTVOpt U F w α target := by
  obtain ⟨J₀, hJ₀⟩ := hfeas
  obtain ⟨J₀', _, hJ₀'⟩ := dual_hittingSet_lift hJ₀
  refine le_antisymm ?_ ?_
  · refine le_hittingSetKTVOpt ⟨J₀, hJ₀⟩ fun J hJ ↦ ?_
    obtain ⟨J', himg, hJ'⟩ := dual_hittingSet_lift hJ
    calc setCoverKTVOpt Finset.univ (dualFamily U F) (fun u ↦ w u.1) (fun u ↦ α u.1) target
        ≤ ∑ u ∈ J', w u.1 := setCoverKTVOpt_le hJ'
      _ = ∑ x ∈ J, w x := by
          rw [← himg]; exact (Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h).symm
  · refine le_setCoverKTVOpt ⟨J₀', hJ₀'⟩ fun J' hJ' ↦ ?_
    calc hittingSetKTVOpt U F w α target
        ≤ ∑ x ∈ J'.image Subtype.val, w x :=
          hittingSetKTVOpt_le ((dual_isSetCoverKTVFeasible_iff J').mp hJ')
      _ = ∑ u ∈ J', w u.1 := Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h

private lemma dual_hittingSet_opt_bounds [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {target : ℝ} {dMax : ℕ}
    (hF : IsBoundedRankFamily F dMax) (hw : ∀ j ∈ U, 0 ≤ w j)
    (hfeas : ∃ J : Finset β, IsHittingSetKTVFeasible U F α target J) :
    0 ≤ hittingSetKTVOpt U F w α target ∧
      setCoverKTVOpt Finset.univ (dualFamily U F) (fun u ↦ w u.1) (fun u ↦ α u.1) target =
        hittingSetKTVOpt U F w α target ∧
      (maxFreq (Finset.univ : Finset ι) (dualFamily U F) : ℝ) ≤ (dMax : ℝ) ∧
      ∃ I : Finset U, IsSetCoverKTVFeasible Finset.univ (dualFamily U F)
        (fun u ↦ α u.1) target I := by
  obtain ⟨J, hJ⟩ := hfeas; obtain ⟨J', _, hJ'⟩ := dual_hittingSet_lift hJ
  exact ⟨le_hittingSetKTVOpt ⟨J, hJ⟩ (fun K hK ↦ Finset.sum_nonneg fun x hx ↦
      hw x ((isHittingSetKTVFeasible_iff.mp hK).1 hx)),
    setCoverKTVOpt_dual_eq_hittingSetKTVOpt U F w α target ⟨J, hJ⟩,
    Nat.cast_le.mpr (maxFreq_dualFamily_le hF), ⟨J', hJ'⟩⟩

/-- **Hitting Set Knapsack `dMax`-approximation**:
`hittingSetReversedPDSCApprox` achieves `max 2 dMax * OPT` (`dMax`-approximation for `2 ≤ dMax`). -/
theorem hittingSetKTV_reversedPDSCApprox_cost_le [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {target : ℝ} {dMax : ℕ}
    (hF : IsBoundedRankFamily F dMax) (hw : ∀ j ∈ U, 0 ≤ w j) (hα : ∀ j ∈ U, 0 ≤ α j)
    (hfeas : ∃ J : Finset β, IsHittingSetKTVFeasible U F α target J) :
    IsHittingSetKTVFeasible U F α target (hittingSetReversedPDSCApprox U F w α target) ∧
      ∑ j ∈ hittingSetReversedPDSCApprox U F w α target, w j ≤
        max 2 (dMax : ℝ) * hittingSetKTVOpt U F w α target ∧
      (2 ≤ dMax → ∑ j ∈ hittingSetReversedPDSCApprox U F w α target, w j ≤
        (dMax : ℝ) * hittingSetKTVOpt U F w α target) := by
  obtain ⟨hopt_nn, hopt_eq, hmax, hfeas'⟩ := dual_hittingSet_opt_bounds hF hw hfeas
  obtain ⟨hrev_feas, _, _, hrev_cost⟩ :=
    reversedPDSCApprox_cost_le (fun u : U ↦ hw u.1 u.2) (fun u : U ↦ hα u.1 u.2) hfeas'
  have hmain : ∑ j ∈ hittingSetReversedPDSCApprox U F w α target, w j ≤
      max 2 (dMax : ℝ) * hittingSetKTVOpt U F w α target := by
    rw [hittingSetReversedPDSCApprox, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), ← hopt_eq]
    exact hrev_cost.trans (mul_le_mul_of_nonneg_right (max_le_max_left 2 hmax) (hopt_eq ▸ hopt_nn))
  exact ⟨(dual_isSetCoverKTVFeasible_iff _).mp hrev_feas, hmain, fun hd2 ↦
    (max_eq_right (by exact_mod_cast hd2 : (2 : ℝ) ≤ dMax)) ▸ hmain⟩

/-- `hittingSetPDSCApprox` achieves `(2 + dMax) * OPT`. -/
theorem hittingSetKTV_pdscApprox_cost_le [Fintype ι] [DecidableEq ι] [DecidableEq β]
    {U : Finset β} {F : ι → Finset β} {w α : β → ℝ} {target : ℝ} {dMax : ℕ}
    (hF : IsBoundedRankFamily F dMax) (hw : ∀ j ∈ U, 0 ≤ w j) (hα : ∀ j ∈ U, 0 ≤ α j)
    (hfeas : ∃ J : Finset β, IsHittingSetKTVFeasible U F α target J) :
    IsHittingSetKTVFeasible U F α target (hittingSetPDSCApprox U F w α target) ∧
      ∑ j ∈ hittingSetPDSCApprox U F w α target, w j ≤
        (2 + (dMax : ℝ)) * hittingSetKTVOpt U F w α target := by
  obtain ⟨hopt_nn, hopt_eq, hmax, hfeas'⟩ := dual_hittingSet_opt_bounds hF hw hfeas
  obtain ⟨hpd_feas, _, hpd_cost⟩ :=
    pdscApprox_cost_le (fun u : U ↦ hw u.1 u.2) (fun u : U ↦ hα u.1 u.2) hfeas'
  refine ⟨(dual_isSetCoverKTVFeasible_iff _).mp hpd_feas, ?_⟩
  rw [hittingSetPDSCApprox, Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h), ← hopt_eq]
  exact hpd_cost.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hmax) (hopt_eq ▸ hopt_nn))

/-- `2`-approximation algorithm for `\vcktp` via `reversedPDSCApprox` on
`dualFamily Finset.univ (edgeFamily G)`. -/
noncomputable def vcktvApprox {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (w α : V → ℝ) (d : ℝ) : Finset V :=
  hittingSetReversedPDSCApprox Finset.univ (edgeFamily G) w α d

/-- **Corollary 2**: `vcktvApprox G w α d` produces a feasible solution for
`\vcktp` of weight at most `2 * vcktvOpt G w α d`. -/
theorem vcktv_reversedPDSCApprox_cost_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {w α : V → ℝ} {d : ℝ}
    (hw : ∀ v, 0 ≤ w v) (hα : ∀ v, 0 ≤ α v) (hfeas : ∃ U : Finset V, IsVCKTVFeasible G α d U) :
    IsVCKTVFeasible G α d (vcktvApprox G w α d) ∧
      ∑ v ∈ vcktvApprox G w α d, w v ≤ 2 * vcktvOpt G w α d := by
  obtain ⟨U, hU⟩ := hfeas
  have hres := hittingSetKTV_reversedPDSCApprox_cost_le (isBoundedRankFamily_edgeFamily G)
    (fun v _ ↦ hw v) (fun v _ ↦ hα v)
    ⟨U, (isVCKTVFeasible_iff_isHittingSetKTVFeasible_edges G α d U).mp hU⟩
  refine ⟨(isVCKTVFeasible_iff_isHittingSetKTVFeasible_edges G α d _).mpr hres.1, ?_⟩
  rw [vcktvOpt_eq_hittingSetKTVOpt_edges G]
  exact hres.2.2 le_rfl

end CorollariesHittingSetAndVC

end Papers.arxiv_2406_01057
