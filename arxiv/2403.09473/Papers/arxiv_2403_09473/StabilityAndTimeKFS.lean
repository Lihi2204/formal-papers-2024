module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Couthures, Thomas Mongaillard,
   Vineeth S. Varma, Samson Lasaulce, Irinel-Constantin Morărescu, "Analysis of a continuous
   opinion and discrete action dynamics model coupled with an external dynamics" (compiled title:
   "Analysis of a continuous opinion and discrete action dynamics model coupled with an external
   observation dynamics"), arXiv:2403.09473v1, https://arxiv.org/abs/2403.09473, DOI:
   https://doi.org/10.23919/ECC64448.2024.10591291. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09473.SynchronizedBehavior

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Synchronized Equilibrium Stability and Boundary Counterexamples

Equilibrium fixed-point invariance, Lyapunov stability, basin and full-neighborhood convergence,
and boundary instability counterexamples for Proposition 6 (`main_arxiv.tex`, Section 4,
lines 372–405) of `arXiv:2403.09473v1`, plus the time-`k` Proposition 4 / Remark 1 counterexample
when an unsynchronized trajectory hits `θ(k) = 0`, under standard Lean axioms.

## Main declarations

- **Time-`k` FS Proposition 4 / Remark 1**:
  `Dynamics.isSynchronizedAction_of_isFullySynchronized_ne_zero`,
  `Dynamics.isFullySynchronized_coupledOpinion_succ_of_ne_zero`,
  `Dynamics.coupledEffectiveField_eq_of_isFullySynchronized_of_ne_zero`,
  `Dynamics.fs_time_k_prop4_remark1_counterexample`.
- **Equilibrium fixed-point invariance (Proposition 6)**:
  `Dynamics.coupledFullStep_fixedPoint_one_one`,
  `Dynamics.coupledFullStep_fixedPoint_neg_one_neg_one`.
- **Basin Lyapunov stability and convergence (`p_max ≤ pbar`, `pbar ≤ p_min`)**:
  `Dynamics.lyapunov_stable_one_one_on_basin_of_pMax_le`,
  `Dynamics.lyapunov_stable_neg_one_neg_one_on_basin_of_pMin_ge`.
- **Full-neighborhood Lyapunov stability and attractivity (`p_max < pbar`, `pbar < p_min`)**:
  `Dynamics.lyapunov_stable_and_tendsto_one_one_of_pMax_lt`,
  `Dynamics.lyapunov_stable_and_tendsto_neg_one_neg_one_of_pMin_gt`.
- **Boundary instability counterexamples (`p_max = pbar`, `p_min = pbar`, `1 / 2 < β < 1`)**:
  `Dynamics.equilibrium_one_one_unstable_at_pMax_eq_pbar`,
  `Dynamics.equilibrium_neg_one_neg_one_unstable_at_pMin_eq_pbar`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2403.09473v1`), Section 4:
  - Proposition 4 and Remark 1 at arbitrary time `k` (`θ_i(k) ≠ 0`):
    `Dynamics.isFullySynchronized_coupledOpinion_succ_of_ne_zero`,
    `Dynamics.coupledEffectiveField_eq_of_isFullySynchronized_of_ne_zero`.
  - Proposition 6 stable equilibrium claim (lines 372–405):
    `Dynamics.coupledFullStep_fixedPoint_one_one`,
    `Dynamics.coupledFullStep_fixedPoint_neg_one_neg_one`,
    `Dynamics.lyapunov_stable_one_one_on_basin_of_pMax_le`,
    `Dynamics.lyapunov_stable_neg_one_neg_one_on_basin_of_pMin_ge`,
    `Dynamics.lyapunov_stable_and_tendsto_one_one_of_pMax_lt`,
    `Dynamics.lyapunov_stable_and_tendsto_neg_one_neg_one_of_pMin_gt`.

## Formalization Notes

- Proposition 4 and Remark 1 (`main_arxiv.tex`, lines 332–343) state one-step FS propagation and
  `f(k) = (1 - β) q(k) + β q_p(k)` at an arbitrary time `k` solely from `θ(k)` being FS; this
  can fail at `k = 1` when opposite-sign non-FS initial opinions collide at `θ(1) = 0`,
  witnessed by `Dynamics.fs_time_k_prop4_remark1_counterexample`.
- Proposition 6 (`main_arxiv.tex`, lines 372–405) asserts that `(1_n, p_max)` (resp.
  `(-1_n, p_min)`) is a stable equilibrium under the non-strict inequality `p_max ≤ pbar` (resp.
  `p_min ≥ pbar`). While true on the positive/negative orthant and under strict `p_max < pbar`
  (resp. `pbar < p_min`), full-neighborhood Lyapunov stability fails at the equality boundary
  `p_max = pbar` (resp. `p_min = pbar`) for `1 / 2 < β < 1`, witnessed by
  `Dynamics.equilibrium_one_one_unstable_at_pMax_eq_pbar` and
  `Dynamics.equilibrium_neg_one_neg_one_unstable_at_pMin_eq_pbar`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_09473

namespace Dynamics

open Finset Filter

section TimeKFSRepairAndCounterexample

variable {V : Type*} [Fintype V]

/-- When an opinion profile `θ(k)` at time `k` is fully synchronized and everywhere nonzero (or
already synchronized in actions at `k = 0`), the corresponding action profile `q(k)` is
synchronized. -/
theorem isSynchronizedAction_of_isFullySynchronized_ne_zero (G : Digraph V)
    (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ)
    (hfs : IsFullySynchronized (coupledOpinion G β γ emin emax pbar θ₀ p₀ k))
    (hne : ∀ i : V, coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ≠ 0) :
    IsSynchronizedAction (coupledAction G β γ emin emax pbar θ₀ p₀ k) := by
  intro i j
  cases k with
  | zero =>
    simp only [coupledAction_zero]
    have h := hfs i j; simp only [coupledOpinion_zero] at h; rw [h]
  | succ k =>
    rw [coupledAction_succ, coupledAction_succ,
      opinionActionStep_eq_initOpinionAction_of_ne_zero _ (hne i),
      opinionActionStep_eq_initOpinionAction_of_ne_zero _ (hne j), hfs i j]

/-- Time-`k` Proposition 4 repair: if every vertex has positive in-degree and `θ(k)` is fully
synchronized and nonzero (or `q(k)` is already synchronized), then `θ(k + 1)` is fully
synchronized. -/
theorem isFullySynchronized_coupledOpinion_succ_of_ne_zero (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ)
    (hfs : IsFullySynchronized (coupledOpinion G β γ emin emax pbar θ₀ p₀ k))
    (hne : ∀ i : V, coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ≠ 0) :
    IsFullySynchronized (coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1)) := by
  rw [coupledOpinion_succ]
  exact isFullySynchronized_opinionStep G hdeg β hfs
    (isSynchronizedAction_of_isFullySynchronized_ne_zero G β γ emin emax pbar θ₀ p₀ k hfs hne) _

/-- Time-`k` Remark 1 repair: if every vertex has positive in-degree and `θ(k)` is fully
synchronized and nonzero, then `coupledEffectiveField ... k i = (1 - β) * q_i(k) + β * q_p(k)`. -/
theorem coupledEffectiveField_eq_of_isFullySynchronized_of_ne_zero (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) (β γ emin emax pbar : ℝ) (θ₀ : V → ℝ) (p₀ : ℝ) (k : ℕ)
    (hfs : IsFullySynchronized (coupledOpinion G β γ emin emax pbar θ₀ p₀ k))
    (hne : ∀ i : V, coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ≠ 0) (i : V) :
    coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i =
      (1 - β) * coupledAction G β γ emin emax pbar θ₀ p₀ k i +
        β * coupledEnvAction G β γ emin emax pbar θ₀ p₀ k := by
  have hqs := isSynchronizedAction_of_isFullySynchronized_ne_zero G β γ emin emax pbar θ₀ p₀ k
    hfs hne
  have hdeg_ne : (G.inDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
  have hsum : ∑ j ∈ inNeighborFinset G i,
      coupledAction G β γ emin emax pbar θ₀ p₀ k j =
      (G.inDegree i : ℝ) * coupledAction G β γ emin emax pbar θ₀ p₀ k i := by
    calc ∑ j ∈ inNeighborFinset G i, coupledAction G β γ emin emax pbar θ₀ p₀ k j
        = ∑ _j ∈ inNeighborFinset G i, coupledAction G β γ emin emax pbar θ₀ p₀ k i :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hqs j i]
      _ = (G.inDegree i : ℝ) * coupledAction G β γ emin emax pbar θ₀ p₀ k i := by
          rw [Finset.sum_const, card_inNeighborFinset, nsmul_eq_mul]
  rw [coupledEffectiveField_eq, effectiveField_def,
    ← sum_inNeighborFinset_action_eq G i (fun j _ ↦
      isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k j), hsum]
  congr 1
  field_simp [hdeg_ne]

/-- Counterexample disproving the literal time-`k` statements of Proposition 4 and Remark 1
(`main_arxiv.tex`, lines 332–343): on the connected loopless symmetric 4-vertex path graph
`0 - 1 - 2 - 3` with `β = 1 / 4`, `γ = 1 / 2`, `emin = 0`, `emax = 1`, `pbar = 10`, `p₀ = 0`,
and off-border initial opinions `θ₀ = (x₀, x₁, x₁, x₀)` hitting `0` simultaneously at `k = 1`,
`θ(1) = 0` is fully synchronized, yet `q(1) = (1, -1, -1, 1)` is not synchronized,
`coupledEffectiveField ... 1 0 ≠ (1 - β) * q_0(1) + β * q_p(1)` (violating Remark 1), and
`θ(2)` is not fully synchronized (violating time-`k` Proposition 4). -/
theorem fs_time_k_prop4_remark1_counterexample :
    let G : Digraph (Fin 4) := ⟨fun u v ↦ (u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)⟩
    let β : ℝ := 1 / 4
    let γ : ℝ := 1 / 2
    let emin : ℝ := 0
    let emax : ℝ := 1
    let pbar : ℝ := 10
    let p₀ : ℝ := 0
    ∃ θ₀ : Fin 4 → ℝ,
      G.IsLoopless ∧ G.IsSymmetric ∧
      (∀ u v : Fin 4, Relation.ReflTransGen G.Adj u v) ∧
      (∀ i : Fin 4, 0 < G.inDegree i) ∧
      IsOffBorderInitial pbar θ₀ p₀ ∧ 0 < β ∧ β < 1 ∧ 0 < γ ∧ γ < 1 ∧ emin < emax ∧
      IsFullySynchronized (coupledOpinion G β γ emin emax pbar θ₀ p₀ 1) ∧
      (coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 1 0 ≠
        (1 - β) * coupledAction G β γ emin emax pbar θ₀ p₀ 1 0 +
          β * coupledEnvAction G β γ emin emax pbar θ₀ p₀ 1) ∧
      ¬ IsFullySynchronized (coupledOpinion G β γ emin emax pbar θ₀ p₀ 2) := by
  classical
  intro G β γ emin emax pbar p₀
  have hdec : DecidableRel G.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
  have hl : G.IsLoopless := fun u h ↦ by rcases h with h | h <;> omega
  have hs : G.IsSymmetric := fun _ _ h ↦ h.symm
  have hconn : ∀ u v : Fin 4, Relation.ReflTransGen G.Adj u v := by
    have hto0 : ∀ x : Fin 4, Relation.ReflTransGen G.Adj x 0 := fun x ↦ by
      fin_cases x
      · exact .refl
      · exact .single (Or.inr rfl)
      · exact .head (b := (1 : Fin 4)) (Or.inr rfl) (.single (Or.inr rfl))
      · exact .head (b := (2 : Fin 4)) (Or.inr rfl)
          (.head (b := (1 : Fin 4)) (Or.inr rfl) (.single (Or.inr rfl)))
    have hfrom0 : ∀ y : Fin 4, Relation.ReflTransGen G.Adj 0 y := fun y ↦ by
      fin_cases y
      · exact .refl
      · exact .single (Or.inl rfl)
      · exact .head (b := (1 : Fin 4)) (Or.inl rfl) (.single (Or.inl rfl))
      · exact .head (b := (1 : Fin 4)) (Or.inl rfl)
          (.head (b := (2 : Fin 4)) (Or.inl rfl) (.single (Or.inl rfl)))
    exact fun u v ↦ (hto0 u).trans (hfrom0 v)
  have hd : ∀ i : Fin 4, G.inDegree i = ![1, 2, 2, 1] i := fun i ↦ by
    rw [← card_inNeighborFinset]
    fin_cases i
    · change #(inNeighborFinset G 0) = 1
      rw [Finset.card_eq_one]; refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_inNeighborFinset.mpr (Or.inr rfl), fun u hu ↦ by
          rw [mem_inNeighborFinset] at hu; fin_cases u <;> simp_all [G]⟩⟩
    · change #(inNeighborFinset G 1) = 2
      rw [Finset.card_eq_two]; refine ⟨0, 2, by decide, ?_⟩
      ext u; rw [Finset.mem_insert, Finset.mem_singleton, mem_inNeighborFinset]
      fin_cases u <;> simp [G]
    · change #(inNeighborFinset G 2) = 2
      rw [Finset.card_eq_two]; refine ⟨1, 3, by decide, ?_⟩
      ext u; rw [Finset.mem_insert, Finset.mem_singleton, mem_inNeighborFinset]
      fin_cases u <;> simp [G]
    · change #(inNeighborFinset G 3) = 1
      rw [Finset.card_eq_one]; refine ⟨2, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨mem_inNeighborFinset.mpr (Or.inl rfl), fun u hu ↦ by
          rw [mem_inNeighborFinset] at hu; fin_cases u <;> simp_all [G]⟩⟩
  have hdeg : ∀ i : Fin 4, 0 < G.inDegree i := fun i ↦ by
    rw [hd i]; fin_cases i <;> decide
  have hcont0 : Continuous (fun x : ℝ ↦ cubicOpinionMap (-1 / 2) x) := by
    rw [show (fun x : ℝ ↦ cubicOpinionMap (-1 / 2) x) = fun x ↦ x + (1 - x ^ 2) * (-1 / 2 - x)
      from funext fun x ↦ cubicOpinionMap_def (-1 / 2) x]; fun_prop
  have hmem0 : (0 : ℝ) ∈ Set.Icc (cubicOpinionMap (-1 / 2) 0) (cubicOpinionMap (-1 / 2) 1) := by
    rw [cubicOpinionMap_zero_right, cubicOpinionMap_one_right]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨x0, hx0_mem, hx0_root⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
    hcont0.continuousOn hmem0
  dsimp only at hx0_root
  have hx0_pos : 0 < x0 := lt_of_le_of_ne hx0_mem.1 (by
    rintro h; rw [← h, cubicOpinionMap_zero_right] at hx0_root; norm_num at hx0_root)
  have hx0_lt1 : x0 < 1 := lt_of_le_of_ne hx0_mem.2 (by
    rintro rfl; rw [cubicOpinionMap_one_right] at hx0_root; norm_num at hx0_root)
  have hcont1 : Continuous (fun x : ℝ ↦ cubicOpinionMap (1 / 4) x) := by
    rw [show (fun x : ℝ ↦ cubicOpinionMap (1 / 4) x) = fun x ↦ x + (1 - x ^ 2) * (1 / 4 - x)
      from funext fun x ↦ cubicOpinionMap_def (1 / 4) x]; fun_prop
  have hmem1 : (0 : ℝ) ∈ Set.Icc (cubicOpinionMap (1 / 4) (-1)) (cubicOpinionMap (1 / 4) 0) := by
    rw [cubicOpinionMap_neg_one_right, cubicOpinionMap_zero_right]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨x1, hx1_mem, hx1_root⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0)
    hcont1.continuousOn hmem1
  dsimp only at hx1_root
  have hx1_lt0 : x1 < 0 := lt_of_le_of_ne hx1_mem.2 (by
    rintro rfl; rw [cubicOpinionMap_zero_right] at hx1_root; norm_num at hx1_root)
  have hx1_gt_neg1 : -1 < x1 := lt_of_le_of_ne hx1_mem.1 (by
    rintro h; rw [← h, cubicOpinionMap_neg_one_right] at hx1_root; norm_num at hx1_root)
  let θ₀ : Fin 4 → ℝ := ![x0, x1, x1, x0]
  have hoff : IsOffBorderInitial pbar θ₀ p₀ := isOffBorderInitial_iff.mpr ⟨fun i ↦ by
    fin_cases i
    · change x0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x0 ≠ 0; exact ⟨⟨by linarith, hx0_lt1⟩, hx0_pos.ne'⟩
    · change x1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x1 ≠ 0; exact ⟨⟨hx1_gt_neg1, by linarith⟩, hx1_lt0.ne⟩
    · change x1 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x1 ≠ 0; exact ⟨⟨hx1_gt_neg1, by linarith⟩, hx1_lt0.ne⟩
    · change x0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x0 ≠ 0; exact ⟨⟨by linarith, hx0_lt1⟩, hx0_pos.ne'⟩,
    by norm_num [p₀, pbar]⟩
  have hq0_0 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 0 = 1 := by
    rw [coupledAction_zero]; exact initOpinionAction_of_pos hx0_pos
  have hq0_1 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 1 = -1 := by
    rw [coupledAction_zero]; exact initOpinionAction_of_neg hx1_lt0
  have hq0_2 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 2 = -1 := by
    rw [coupledAction_zero]; exact initOpinionAction_of_neg hx1_lt0
  have hq0_3 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 3 = 1 := by
    rw [coupledAction_zero]; exact initOpinionAction_of_pos hx0_pos
  have hqp0 : coupledEnvAction G β γ emin emax pbar θ₀ p₀ 0 = 1 := by
    rw [coupledEnvAction_zero]; exact initEnvAction_of_lt (by norm_num [p₀, pbar])
  have hp0_pos0 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 0 = 0 := by
    rw [posNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu; rw [mem_posNeighborFinset] at hu; fin_cases u
    · rcases hu.1 with h | h <;> simp at h
    · have h1 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 1 = 1 := hu.2; linarith
    · rcases hu.1 with h | h <;> simp at h
    · rcases hu.1 with h | h <;> simp at h
  have hp0_pos1 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 1 = 1 := by
    rw [posNeighborCount_def, Finset.card_eq_one]
    refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_posNeighborFinset.mpr ⟨Or.inl rfl, hq0_0⟩, fun u hu ↦ ?_⟩⟩
    rw [mem_posNeighborFinset] at hu
    fin_cases u
    · rfl
    · simp [G] at hu
    · have h2 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 2 = 1 := hu.2; linarith
    · simp [G] at hu
  have hp0_pos2 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 2 = 1 := by
    rw [posNeighborCount_def, Finset.card_eq_one]
    refine ⟨3, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_posNeighborFinset.mpr ⟨Or.inr rfl, hq0_3⟩, fun u hu ↦ ?_⟩⟩
    rw [mem_posNeighborFinset] at hu
    fin_cases u
    · simp [G] at hu
    · have h1 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 1 = 1 := hu.2; linarith
    · simp [G] at hu
    · rfl
  have hp0_pos3 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 0) 3 = 0 := by
    rw [posNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu; rw [mem_posNeighborFinset] at hu; fin_cases u
    · rcases hu.1 with h | h <;> simp at h
    · rcases hu.1 with h | h <;> simp at h
    · have h2 : coupledAction G β γ emin emax pbar θ₀ p₀ 0 2 = 1 := hu.2; linarith
    · rcases hu.1 with h | h <;> simp at h
  have hf0_0 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 0 = -1 / 2 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 0
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 0 j),
      hp0_pos0, hd 0, hqp0]; dsimp [β]; norm_num
  have hf0_1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 1 = 1 / 4 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 1
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 0 j),
      hp0_pos1, hd 1, hqp0]; dsimp [β]; norm_num
  have hf0_2 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 2 = 1 / 4 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 2
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 0 j),
      hp0_pos2, hd 2, hqp0]; dsimp [β]; norm_num
  have hf0_3 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 3 = -1 / 2 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 3
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 0 j),
      hp0_pos3, hd 3, hqp0]; dsimp [β]; norm_num
  have hθ1 : ∀ i : Fin 4, coupledOpinion G β γ emin emax pbar θ₀ p₀ 1 i = 0 := fun i ↦ by
    rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ 0 (hdeg i),
      coupledOpinion_zero]
    fin_cases i
    · change cubicOpinionMap (coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 0)
        (θ₀ 0) = 0
      rw [hf0_0]; exact hx0_root
    · change cubicOpinionMap (coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 1)
        (θ₀ 1) = 0
      rw [hf0_1]; exact hx1_root
    · change cubicOpinionMap (coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 2)
        (θ₀ 2) = 0
      rw [hf0_2]; exact hx1_root
    · change cubicOpinionMap (coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 0 3)
        (θ₀ 3) = 0
      rw [hf0_3]; exact hx0_root
  have hq1_0 : coupledAction G β γ emin emax pbar θ₀ p₀ 1 0 = 1 := by
    rw [coupledAction_succ, hθ1 0, opinionActionStep_zero, hq0_0]
  have hq1_1 : coupledAction G β γ emin emax pbar θ₀ p₀ 1 1 = -1 := by
    rw [coupledAction_succ, hθ1 1, opinionActionStep_zero, hq0_1]
  have hq1_2 : coupledAction G β γ emin emax pbar θ₀ p₀ 1 2 = -1 := by
    rw [coupledAction_succ, hθ1 2, opinionActionStep_zero, hq0_2]
  have hp1_lt : coupledPollution G β γ emin emax pbar θ₀ p₀ 1 < pbar := by
    rw [coupledPollution_succ, pollutionStep_def, coupledPollution_zero, Fin.sum_univ_four,
      hq0_0, hq0_1, hq0_2, hq0_3, agentEmission_one, agentEmission_neg_one]
    dsimp [p₀, γ, emin, emax, pbar]; norm_num
  have hqp1 : coupledEnvAction G β γ emin emax pbar θ₀ p₀ 1 = 1 :=
    coupledEnvAction_eq_one_of_lt hp1_lt
  have hp1_pos0 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 1) 0 = 0 := by
    rw [posNeighborCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro u hu; rw [mem_posNeighborFinset] at hu; fin_cases u
    · rcases hu.1 with h | h <;> simp at h
    · have h1 : coupledAction G β γ emin emax pbar θ₀ p₀ 1 1 = 1 := hu.2; linarith
    · rcases hu.1 with h | h <;> simp at h
    · rcases hu.1 with h | h <;> simp at h
  have hp1_pos1 : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ 1) 1 = 1 := by
    rw [posNeighborCount_def, Finset.card_eq_one]
    refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨mem_posNeighborFinset.mpr ⟨Or.inl rfl, hq1_0⟩, fun u hu ↦ ?_⟩⟩
    rw [mem_posNeighborFinset] at hu
    fin_cases u
    · rfl
    · simp [G] at hu
    · have h2 : coupledAction G β γ emin emax pbar θ₀ p₀ 1 2 = 1 := hu.2; linarith
    · simp [G] at hu
  have hf1_0 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 1 0 = -1 / 2 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 0
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 1 j),
      hp1_pos0, hd 0, hqp1]; dsimp [β]; norm_num
  have hf1_1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ 1 1 = 1 / 4 := by
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ 1
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ 1 j),
      hp1_pos1, hd 1, hqp1]; dsimp [β]; norm_num
  have hθ2_0 : coupledOpinion G β γ emin emax pbar θ₀ p₀ 2 0 = -1 / 2 := by
    rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ 1 (hdeg 0),
      hf1_0, hθ1 0, cubicOpinionMap_zero_right]
  have hθ2_1 : coupledOpinion G β γ emin emax pbar θ₀ p₀ 2 1 = 1 / 4 := by
    rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ 1 (hdeg 1),
      hf1_1, hθ1 1, cubicOpinionMap_zero_right]
  refine ⟨θ₀, hl, hs, hconn, hdeg, hoff, by norm_num [β], by norm_num [β],
    by norm_num [γ], by norm_num [γ], by norm_num [emin, emax],
    fun i j ↦ by rw [hθ1 i, hθ1 j], ?_, fun hfs2 ↦ ?_⟩
  · rw [hf1_0, hq1_0, hqp1]; dsimp [β]; norm_num
  · have heq := hfs2 0 1; rw [hθ2_0, hθ2_1] at heq; norm_num at heq

end TimeKFSRepairAndCounterexample

section PropositionSixStability

variable {V : Type*} [Fintype V]

/-- Fixed-point equilibrium `(1_V, 1_V, p_max, 1)` under `coupledFullStep` whenever `γ ≠ 1` and
`p_max ≤ pbar`. -/
theorem coupledFullStep_fixedPoint_one_one (G : Digraph V) {β γ emin emax pbar : ℝ}
    (hγ : γ ≠ 1) (hpMax : pMax (Fintype.card V) emax γ ≤ pbar) :
    coupledFullStep G β γ emin emax pbar
        (fun _ ↦ 1, fun _ ↦ 1, pMax (Fintype.card V) emax γ, 1) =
      (fun _ ↦ 1, fun _ ↦ 1, pMax (Fintype.card V) emax γ, 1) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hp_fix : pollutionStep γ emin emax (fun _ : V ↦ 1) (pMax (Fintype.card V) emax γ) =
      pMax (Fintype.card V) emax γ := by
    rw [pollutionStep_const_one γ emin emax (fun _ ↦ rfl), pMax_def]
    field_simp [h1γ]; ring
  have hqp_fix : envActionStep pbar 1 (pMax (Fintype.card V) emax γ) = 1 := by
    rcases lt_or_eq_of_le hpMax with hlt | heq
    · exact envActionStep_of_lt _ _ hlt
    · rw [heq, envActionStep_self]
  rw [coupledFullStep_def]
  refine Prod.ext (funext fun i ↦ opinionStep_of_eq_one G β _ _ rfl) (Prod.ext (funext fun i ↦ ?_)
    (Prod.ext hp_fix ?_))
  · change opinionActionStep 1 (opinionStep G β (fun _ ↦ 1) (fun _ ↦ 1) 1 i) = 1
    rw [opinionStep_of_eq_one G β _ _ rfl]; exact opinionActionStep_of_pos _ zero_lt_one
  · rw [hp_fix]; exact hqp_fix

/-- Fixed-point equilibrium `(-1_V, -1_V, p_min, -1)` under `coupledFullStep` whenever `γ ≠ 1`
and `pbar ≤ p_min`. -/
theorem coupledFullStep_fixedPoint_neg_one_neg_one (G : Digraph V) {β γ emin emax pbar : ℝ}
    (hγ : γ ≠ 1) (hpMin : pbar ≤ pMin (Fintype.card V) emin γ) :
    coupledFullStep G β γ emin emax pbar
        (fun _ ↦ -1, fun _ ↦ -1, pMin (Fintype.card V) emin γ, -1) =
      (fun _ ↦ -1, fun _ ↦ -1, pMin (Fintype.card V) emin γ, -1) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  have hp_fix : pollutionStep γ emin emax (fun _ : V ↦ -1) (pMin (Fintype.card V) emin γ) =
      pMin (Fintype.card V) emin γ := by
    rw [pollutionStep_const_neg_one γ emin emax (fun _ ↦ rfl), pMin_def]
    field_simp [h1γ]; ring
  have hqp_fix : envActionStep pbar (-1) (pMin (Fintype.card V) emin γ) = -1 := by
    rcases lt_or_eq_of_le hpMin with hlt | heq
    · exact envActionStep_of_gt _ _ hlt
    · rw [← heq, envActionStep_self]
  rw [coupledFullStep_def]
  refine Prod.ext (funext fun i ↦ opinionStep_of_eq_neg_one G β _ _ rfl)
    (Prod.ext (funext fun i ↦ ?_) (Prod.ext hp_fix ?_))
  · change opinionActionStep (-1) (opinionStep G β (fun _ ↦ -1) (fun _ ↦ -1) (-1) i) = -1
    rw [opinionStep_of_eq_neg_one G β _ _ rfl]; exact opinionActionStep_of_neg _ (by norm_num)
  · rw [hp_fix]; exact hqp_fix

private lemma affine_iter_sub_eq {u : ℕ → ℝ} {γ C : ℝ} (hγ : γ ≠ 1)
    (hstep : ∀ n : ℕ, u (n + 1) = γ * u n + C) (n : ℕ) :
    u n - C / (1 - γ) = γ ^ n * (u 0 - C / (1 - γ)) := by
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ.symm
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hstep n, pow_succ', mul_assoc, ← ih]
    field_simp [h1γ]
    ring

private lemma tendsto_affine_iter {u : ℕ → ℝ} {γ C : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hstep : ∀ n : ℕ, u (n + 1) = γ * u n + C) :
    Tendsto u atTop (nhds (C / (1 - γ))) := by
  have hgeom : Tendsto (fun n : ℕ ↦ γ ^ n * (u 0 - C / (1 - γ)) + C / (1 - γ))
      atTop (nhds (0 * (u 0 - C / (1 - γ)) + C / (1 - γ))) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ0.le hγ1).mul_const _).add_const _
  rw [zero_mul, zero_add] at hgeom
  refine hgeom.congr fun n ↦ ?_
  linarith [affine_iter_sub_eq hγ1.ne hstep n]

private lemma affine_iter_dist_le {u : ℕ → ℝ} {γ C : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hstep : ∀ k : ℕ, u (k + 1) = γ * u k + C) (k : ℕ) :
    |u k - C / (1 - γ)| ≤ |u 0 - C / (1 - γ)| := by
  rw [affine_iter_sub_eq hγ1.ne hstep k, abs_mul, abs_of_nonneg (pow_nonneg hγ0 k)]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hγ0 hγ1.le)

private lemma coupledState_one_one_of_pos_le_Ioc (G : Digraph V) (hdeg : ∀ i : V, 0 < G.inDegree i)
    {β γ emin emax pbar : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hpMax : pMax (Fintype.card V) emax γ ≤ pbar) {θ₀ : V → ℝ} {p₀ : ℝ}
    (hθ₀ : ∀ i : V, 0 < θ₀ i ∧ θ₀ i ≤ 1) (hp₀ : p₀ ≤ pbar) :
    ∀ k : ℕ,
      (∀ i : V, coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ∈ Set.Ioc (0 : ℝ) 1 ∧
        1 - coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i ≤
          1 - coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) ∧
      (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) ∧
      coupledPollution G β γ emin emax pbar θ₀ p₀ k ≤ pbar ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1 := by
  classical
  have hNemax : (Fintype.card V : ℝ) * emax ≤ (1 - γ) * pbar := by
    have hmul := (div_le_iff₀ (sub_pos.mpr hγ1)).mp hpMax; linarith [mul_comm pbar (1 - γ)]
  have step : ∀ k : ℕ,
      (∀ i : V, coupledOpinion G β γ emin emax pbar θ₀ p₀ k i ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) ∧
      coupledPollution G β γ emin emax pbar θ₀ p₀ k ≤ pbar ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = 1 := fun k ↦ by
    induction k with
    | zero =>
      refine ⟨fun i ↦ hθ₀ i, fun i ↦ ?_, hp₀, ?_⟩
      · rw [coupledAction_zero]; exact initOpinionAction_of_pos (hθ₀ i).1
      · rw [coupledEnvAction_zero]; exact initEnvAction_of_le hp₀
    | succ k ih =>
      obtain ⟨ihθ, ihq, ihp, ihqp⟩ := ih
      have hθ_succ : ∀ i : V,
          coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i ∈ Set.Ioc (0 : ℝ) 1 := by
        intro i
        have hf1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i = 1 := by
          have hpos_eq : posNeighborCount G
              (coupledAction G β γ emin emax pbar θ₀ p₀ k) i = G.inDegree i := by
            rw [posNeighborCount_def, ← card_inNeighborFinset]
            congr 1; ext j
            simp only [mem_posNeighborFinset, mem_inNeighborFinset, and_iff_left_iff_imp]
            intro _; exact ihq j
          have hdeg_ne : (G.inDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
          rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ i
            (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k j), hpos_eq, ihqp]
          field_simp [hdeg_ne]; ring
        rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k (hdeg i), hf1]
        set x := coupledOpinion G β γ emin emax pbar θ₀ p₀ k i
        have hx0 : 0 < x := (ihθ i).1
        have hx1 : x ≤ 1 := (ihθ i).2
        have hrem : 1 - cubicOpinionMap 1 x = x ^ 2 * (1 - x) := one_sub_cubicOpinionMap_one x
        have hinc : 0 ≤ cubicOpinionMap 1 x - x := by
          rw [cubicOpinionMap_sub_self]; exact mul_nonneg (by nlinarith) (sub_nonneg.mpr hx1)
        exact ⟨by linarith, by linarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]⟩
      have hq_succ : ∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i = 1 := fun i ↦
        coupledAction_eq_one_of_pos (hθ_succ i).1
      have hp_succ : coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) ≤ pbar := by
        rw [coupledPollution_succ, pollutionStep_const_one γ emin emax ihq]; nlinarith
      have hqp_succ : coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1) = 1 := by
        rcases lt_or_eq_of_le hp_succ with hlt | heq
        · exact coupledEnvAction_eq_one_of_lt hlt
        · rw [coupledEnvAction_succ, heq, envActionStep_self, ihqp]
      exact ⟨hθ_succ, hq_succ, hp_succ, hqp_succ⟩
  intro k; obtain ⟨hθk, hqk, hpk, hqpk⟩ := step k
  refine ⟨fun i ↦ ⟨hθk i, ?_⟩, hqk, hpk, hqpk⟩
  have hf1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i = 1 := by
    have hpos_eq : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i =
        G.inDegree i := by
      rw [posNeighborCount_def, ← card_inNeighborFinset]
      congr 1; ext j
      simp only [mem_posNeighborFinset, mem_inNeighborFinset, and_iff_left_iff_imp]
      intro _; exact hqk j
    have hdeg_ne : (G.inDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
    rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ i
      (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k j), hpos_eq, hqpk]
    field_simp [hdeg_ne]; ring
  rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k (hdeg i), hf1]
  have hinc : 0 ≤ cubicOpinionMap 1 (coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) -
      coupledOpinion G β γ emin emax pbar θ₀ p₀ k i := by
    rw [cubicOpinionMap_sub_self]
    exact mul_nonneg (by nlinarith [(hθk i).1, (hθk i).2]) (sub_nonneg.mpr (hθk i).2)
  linarith

/-- Proposition 6 (basin Lyapunov stability and convergence for `p_max ≤ pbar`): even without
`IsOffBorderInitial` (allowing `θ₀ i = 1` and `p₀ = pbar`), any state with `0 < θ₀ i ≤ 1` and
`p₀ ≤ pbar` stays within the `ε`-neighborhood of `(1_V, p_max)` and converges to `(1_V, p_max)`.
-/
theorem lyapunov_stable_one_one_on_basin_of_pMax_le (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) {β γ emin emax pbar : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hpMax : pMax (Fintype.card V) emax γ ≤ pbar) :
    ∀ ε > 0, ∃ δ > 0, ∀ (θ₀ : V → ℝ) (p₀ : ℝ),
      (∀ i : V, 0 < θ₀ i ∧ θ₀ i ≤ 1) → p₀ ≤ pbar →
      (∀ i : V, |θ₀ i - 1| < δ) → |p₀ - pMax (Fintype.card V) emax γ| < δ →
      (∀ k : ℕ, (∀ i : V, |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i - 1| < ε) ∧
        |coupledPollution G β γ emin emax pbar θ₀ p₀ k - pMax (Fintype.card V) emax γ| < ε) ∧
      (∀ i : V, Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)
        atTop (nhds 1)) ∧
      Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
        atTop (nhds (pMax (Fintype.card V) emax γ)) := by
  classical
  intro ε hε
  refine ⟨ε, hε, fun θ₀ p₀ hθ₀ hp₀ hθ_close hp_close ↦ ?_⟩
  have hinv := coupledState_one_one_of_pos_le_Ioc (G := G) hdeg (β := β) hγ0 hγ1 (emin := emin)
    hpMax hθ₀ hp₀
  have hdist_θ : ∀ k : ℕ, ∀ i : V,
      |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i - 1| ≤ |θ₀ i - 1| := fun k i ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hinv k
      have hk1 := hinv (k + 1)
      have h1 : |coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i - 1| =
          1 - coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hk1.1 i).1.2)]
      have h0 : |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i - 1| =
          1 - coupledOpinion G β γ emin emax pbar θ₀ p₀ k i := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hk.1 i).1.2)]
      linarith [(hk.1 i).2]
  have hp_step : ∀ k : ℕ, coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) =
      γ * coupledPollution G β γ emin emax pbar θ₀ p₀ k + (Fintype.card V : ℝ) * emax := fun k ↦ by
    rw [coupledPollution_succ, pollutionStep_const_one γ emin emax (hinv k).2.1]
  have hp_dist : ∀ k : ℕ,
      |coupledPollution G β γ emin emax pbar θ₀ p₀ k - pMax (Fintype.card V) emax γ| ≤
        |p₀ - pMax (Fintype.card V) emax γ| := fun k ↦ by
    rw [pMax_def]
    exact affine_iter_dist_le hγ0.le hγ1 hp_step k
  refine ⟨fun k ↦ ⟨fun i ↦ lt_of_le_of_lt (hdist_θ k i) (hθ_close i),
      lt_of_le_of_lt (hp_dist k) hp_close⟩, fun i ↦ ?_, ?_⟩
  · have hmono : Monotone (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) :=
      monotone_nat_of_le_succ fun k ↦ by linarith [((hinv k).1 i).2]
    have hbdd : BddAbove (Set.range fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) :=
      ⟨1, by rintro _ ⟨k, rfl⟩; exact ((hinv k).1 i).1.2⟩
    have hlim := tendsto_atTop_ciSup hmono hbdd
    set L := ⨆ k, coupledOpinion G β γ emin emax pbar θ₀ p₀ k i
    have hL_gt0 : 0 < L := lt_of_lt_of_le (hθ₀ i).1 (le_ciSup hbdd 0)
    have hu_step : ∀ k : ℕ,
        coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i =
          coupledOpinion G β γ emin emax pbar θ₀ p₀ k i +
            (1 - (coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) ^ 2) *
              (1 - coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) := fun k ↦ by
      have hf1 : coupledEffectiveField G β γ emin emax pbar θ₀ p₀ k i = 1 := by
        have hpos_eq : posNeighborCount G (coupledAction G β γ emin emax pbar θ₀ p₀ k) i =
            G.inDegree i := by
          rw [posNeighborCount_def, ← card_inNeighborFinset]
          congr 1; ext j
          simp only [mem_posNeighborFinset, mem_inNeighborFinset, and_iff_left_iff_imp]
          intro _; exact (hinv k).2.1 j
        have hdeg_ne : (G.inDegree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg i).ne'
        rw [coupledEffectiveField_eq, effectiveField_eq_two_mul_posNeighborCount G β _ i
          (fun j _ ↦ isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k j),
          hpos_eq, (hinv k).2.2.2]
        field_simp [hdeg_ne]; ring
      rw [coupledOpinion_succ_eq_cubicOpinionMap G β γ emin emax pbar θ₀ p₀ k (hdeg i),
        hf1, cubicOpinionMap_def]
    have hlim_succ : Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i)
        atTop (nhds L) := (tendsto_add_atTop_iff_nat 1).mpr hlim
    have hlim_rhs : Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i)
        atTop (nhds (L + (1 - L ^ 2) * (1 - L))) :=
      (hlim.add ((tendsto_const_nhds.sub (hlim.pow 2)).mul (tendsto_const_nhds.sub hlim))).congr
        fun k ↦ (hu_step k).symm
    have hfix : L + (1 - L ^ 2) * (1 - L) = L := tendsto_nhds_unique hlim_rhs hlim_succ
    have hfac : (1 + L) * (1 - L) ^ 2 = 0 := by linarith
    have hL1 : L = 1 := by
      rcases mul_eq_zero.mp hfac with h0 | h0
      · linarith
      · linarith [sq_eq_zero_iff.mp h0]
    rwa [hL1] at hlim
  · rw [pMax_def]; exact tendsto_affine_iter hγ0 hγ1 hp_step

/-- Proposition 6 (full-neighborhood Lyapunov stability and convergence for `p_max < pbar`): when
`p_max < pbar`, `(1_V, p_max)` is genuinely Lyapunov-stable and attracting on a full open
neighborhood in the state space `[-1, 1]^V × ℝ` (with no `θ₀ ≠ 1`, `IsOffBorderInitial`, or
`p₀ < pbar` side conditions). -/
theorem lyapunov_stable_and_tendsto_one_one_of_pMax_lt (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) {β γ emin emax pbar : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hpMax : pMax (Fintype.card V) emax γ < pbar) :
    ∀ ε > 0, ∃ δ > 0, ∀ (θ₀ : V → ℝ) (p₀ : ℝ),
      (∀ i : V, θ₀ i ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ i : V, |θ₀ i - 1| < δ) → |p₀ - pMax (Fintype.card V) emax γ| < δ →
      (∀ k : ℕ, (∀ i : V, |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i - 1| < ε) ∧
        |coupledPollution G β γ emin emax pbar θ₀ p₀ k - pMax (Fintype.card V) emax γ| < ε) ∧
      (∀ i : V, Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)
        atTop (nhds 1)) ∧
      Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
        atTop (nhds (pMax (Fintype.card V) emax γ)) := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hbasin⟩ := lyapunov_stable_one_one_on_basin_of_pMax_le G hdeg hγ0 hγ1
    hpMax.le ε hε
  refine ⟨min δ₀ (min (1 / 2) (pbar - pMax (Fintype.card V) emax γ)),
    lt_min hδ₀ (lt_min (by norm_num) (sub_pos.mpr hpMax)),
    fun θ₀ p₀ hIcc hθ_close hp_close ↦ ?_⟩
  have hlt1 : ∀ i : V, |θ₀ i - 1| < δ₀ := fun i ↦ lt_of_lt_of_le (hθ_close i) (min_le_left _ _)
  have hlt2 : ∀ i : V, |θ₀ i - 1| < 1 / 2 := fun i ↦
    lt_of_lt_of_le (hθ_close i) ((min_le_right _ _).trans (min_le_left _ _))
  have hpl1 : |p₀ - pMax (Fintype.card V) emax γ| < δ₀ :=
    lt_of_lt_of_le hp_close (min_le_left _ _)
  have hpl2 : |p₀ - pMax (Fintype.card V) emax γ| < pbar - pMax (Fintype.card V) emax γ :=
    lt_of_lt_of_le hp_close ((min_le_right _ _).trans (min_le_right _ _))
  have hθ₀_pos : ∀ i : V, 0 < θ₀ i := fun i ↦ by linarith [(abs_lt.mp (hlt2 i)).1]
  have hp₀_lt : p₀ < pbar := by linarith [(abs_lt.mp hpl2).2]
  exact hbasin θ₀ p₀ (fun i ↦ ⟨hθ₀_pos i, (hIcc i).2⟩) hp₀_lt.le hlt1 hpl1

private lemma initOpinionAction_neg_loc {x : ℝ} (hx : x ≠ 0) :
    initOpinionAction (-x) = -initOpinionAction x := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · rw [initOpinionAction_of_neg hlt, initOpinionAction_of_pos (neg_pos.mpr hlt), neg_neg]
  · rw [initOpinionAction_of_pos hgt, initOpinionAction_of_neg (neg_lt_zero.mpr hgt)]

private lemma opinionActionStep_neg_loc (q θ : ℝ) :
    opinionActionStep (-q) (-θ) = -opinionActionStep q θ := by
  rcases lt_trichotomy θ 0 with hlt | rfl | hgt
  · rw [opinionActionStep_of_neg _ hlt, opinionActionStep_of_pos _ (neg_pos.mpr hlt), neg_neg]
  · simp
  · rw [opinionActionStep_of_pos _ hgt, opinionActionStep_of_neg _ (neg_lt_zero.mpr hgt)]

private lemma initEnvAction_neg_loc {pbar p : ℝ} (hp : p ≠ pbar) :
    initEnvAction (-pbar) (-p) = -initEnvAction pbar p := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · rw [initEnvAction_of_lt hlt, initEnvAction_of_gt (neg_lt_neg hlt)]
  · rw [initEnvAction_of_gt hgt, initEnvAction_of_lt (neg_lt_neg hgt), neg_neg]

private lemma envActionStep_neg_loc (pbar qp p : ℝ) :
    envActionStep (-pbar) (-qp) (-p) = -envActionStep pbar qp p := by
  rcases lt_trichotomy p pbar with hlt | rfl | hgt
  · rw [envActionStep_of_lt _ _ hlt, envActionStep_of_gt _ _ (neg_lt_neg hlt)]
  · simp
  · rw [envActionStep_of_gt _ _ hgt, envActionStep_of_lt _ _ (neg_lt_neg hgt), neg_neg]

private lemma agentEmission_neg_loc {emin emax q : ℝ} (hq : IsBinaryAction q) :
    agentEmission (-emax) (-emin) (-q) = -agentEmission emin emax q := by
  rcases hq with rfl | rfl <;> simp

private lemma coupledState_neg_eq_of_ne (G : Digraph V)
    (β γ emin emax pbar : ℝ) {θ₀ : V → ℝ} {p₀ : ℝ}
    (hθ_ne : ∀ i : V, θ₀ i ≠ 0) (hp_ne : p₀ ≠ pbar) (k : ℕ) :
    (∀ i : V, coupledOpinion G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k i =
      -coupledOpinion G β γ emin emax pbar θ₀ p₀ k i) ∧
    (∀ i : V, coupledAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k i =
      -coupledAction G β γ emin emax pbar θ₀ p₀ k i) ∧
    coupledPollution G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k =
      -coupledPollution G β γ emin emax pbar θ₀ p₀ k ∧
    coupledEnvAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k =
      -coupledEnvAction G β γ emin emax pbar θ₀ p₀ k := by
  induction k with
  | zero =>
    refine ⟨fun _ ↦ rfl, fun i ↦ ?_, rfl, ?_⟩
    · rw [coupledAction_zero, coupledAction_zero, initOpinionAction_neg_loc (hθ_ne i)]
    · rw [coupledEnvAction_zero, coupledEnvAction_zero, initEnvAction_neg_loc hp_ne]
  | succ k ih =>
    obtain ⟨ihθ, ihq, ihp, ihqp⟩ := ih
    have hθ_succ : ∀ i : V,
        coupledOpinion G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) (k + 1) i =
          -coupledOpinion G β γ emin emax pbar θ₀ p₀ (k + 1) i := by
      intro i
      rw [coupledOpinion_succ, coupledOpinion_succ, opinionStep_def, opinionStep_def]
      have hsum : ∑ j ∈ inNeighborFinset G i,
          (coupledAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k j -
            coupledOpinion G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k i) =
          -(∑ j ∈ inNeighborFinset G i,
            (coupledAction G β γ emin emax pbar θ₀ p₀ k j -
              coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ihq j, ihθ i]; ring
      rw [hsum, ihθ i, ihqp]; ring
    have hq_succ : ∀ i : V,
        coupledAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) (k + 1) i =
          -coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i := fun i ↦ by
      rw [coupledAction_succ, coupledAction_succ, ihq i, hθ_succ i, opinionActionStep_neg_loc]
    have hp_succ :
        coupledPollution G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) (k + 1) =
          -coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) := by
      rw [coupledPollution_succ, coupledPollution_succ, pollutionStep_def, pollutionStep_def, ihp]
      have hsum : ∑ i : V, agentEmission (-emax) (-emin)
          (coupledAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) k i) =
          -(∑ i : V, agentEmission emin emax
            (coupledAction G β γ emin emax pbar θ₀ p₀ k i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hbi := isBinaryAction_coupledAction G β γ emin emax pbar θ₀ p₀ k i
        rw [ihq i, agentEmission_neg_loc hbi]
      rw [hsum]; ring
    have hqp_succ :
        coupledEnvAction G β γ (-emax) (-emin) (-pbar) (fun j ↦ -θ₀ j) (-p₀) (k + 1) =
          -coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1) := by
      rw [coupledEnvAction_succ, coupledEnvAction_succ, ihqp, hp_succ, envActionStep_neg_loc]
    exact ⟨hθ_succ, hq_succ, hp_succ, hqp_succ⟩

/-- Proposition 6 (basin Lyapunov stability and convergence for `pbar ≤ p_min`): any state with
`-1 ≤ θ₀ i < 0` and `pbar < p₀` stays within the `ε`-neighborhood of `(-1_V, p_min)` and
converges to `(-1_V, p_min)`. -/
theorem lyapunov_stable_neg_one_neg_one_on_basin_of_pMin_ge (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) {β γ emin emax pbar : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hpMin : pbar ≤ pMin (Fintype.card V) emin γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (θ₀ : V → ℝ) (p₀ : ℝ),
      (∀ i : V, -1 ≤ θ₀ i ∧ θ₀ i < 0) → pbar < p₀ →
      (∀ i : V, |θ₀ i + 1| < δ) → |p₀ - pMin (Fintype.card V) emin γ| < δ →
      (∀ k : ℕ, (∀ i : V, |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i + 1| < ε) ∧
        |coupledPollution G β γ emin emax pbar θ₀ p₀ k - pMin (Fintype.card V) emin γ| < ε) ∧
      (∀ i : V, Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)
        atTop (nhds (-1))) ∧
      Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
        atTop (nhds (pMin (Fintype.card V) emin γ)) := by
  intro ε hε
  have hpMax' : pMax (Fintype.card V) (-emin) γ ≤ -pbar := by
    rw [pMax_def, pMin_def] at *; linarith [show (Fintype.card V : ℝ) * (-emin) / (1 - γ) =
      -((Fintype.card V : ℝ) * emin / (1 - γ)) by ring]
  obtain ⟨δ, hδ, hstab⟩ := lyapunov_stable_one_one_on_basin_of_pMax_le G hdeg hγ0 hγ1
    hpMax' ε hε
  refine ⟨δ, hδ, fun θ₀ p₀ hθ₀ hp₀ hθ_close hp_close ↦ ?_⟩
  have hneg := coupledState_neg_eq_of_ne G β γ emin emax pbar
    (fun i ↦ (hθ₀ i).2.ne) hp₀.ne'
  have hpMax_eq : pMax (Fintype.card V) (-emin) γ = -pMin (Fintype.card V) emin γ := by
    rw [pMax_def, pMin_def]; ring
  have hθ_close' : ∀ i : V, |-θ₀ i - 1| < δ := fun i ↦ by
    rw [show -θ₀ i - 1 = -(θ₀ i + 1) by ring, abs_neg]; exact hθ_close i
  have hp_close' : |-p₀ - pMax (Fintype.card V) (-emin) γ| < δ := by
    rw [hpMax_eq, show -p₀ - -pMin (Fintype.card V) emin γ =
      -(p₀ - pMin (Fintype.card V) emin γ) by ring, abs_neg]; exact hp_close
  obtain ⟨hk', hθ', hp'⟩ := hstab (fun i ↦ -θ₀ i) (-p₀)
    (fun i ↦ ⟨neg_pos.mpr (hθ₀ i).2, by linarith [(hθ₀ i).1]⟩) (neg_lt_neg hp₀).le
    hθ_close' hp_close'
  refine ⟨fun k ↦ ⟨fun i ↦ ?_, ?_⟩, fun i ↦ ?_, ?_⟩
  · have := (hk' k).1 i
    rw [(hneg k).1 i, show -coupledOpinion G β γ emin emax pbar θ₀ p₀ k i - 1 =
      -(coupledOpinion G β γ emin emax pbar θ₀ p₀ k i + 1) by ring, abs_neg] at this
    exact this
  · have := (hk' k).2
    rw [(hneg k).2.2.1, hpMax_eq,
      show -coupledPollution G β γ emin emax pbar θ₀ p₀ k - -pMin (Fintype.card V) emin γ =
        -(coupledPollution G β γ emin emax pbar θ₀ p₀ k - pMin (Fintype.card V) emin γ) by ring,
      abs_neg] at this
    exact this
  · have hlim := (hθ' i).neg
    rw [show -(1 : ℝ) = -1 from rfl] at hlim
    exact hlim.congr fun k ↦ by linarith [(hneg k).1 i]
  · have hlim := hp'.neg
    rw [hpMax_eq, neg_neg] at hlim
    exact hlim.congr fun k ↦ by linarith [(hneg k).2.2.1]

/-- Proposition 6 (full-neighborhood Lyapunov stability and convergence for `pbar < p_min`): when
`pbar < p_min`, `(-1_V, p_min)` is genuinely Lyapunov-stable and attracting on a full open
neighborhood in the state space `[-1, 1]^V × ℝ` (with no `θ₀ ≠ -1`, `IsOffBorderInitial`, or
`pbar < p₀` side conditions). -/
theorem lyapunov_stable_and_tendsto_neg_one_neg_one_of_pMin_gt (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) {β γ emin emax pbar : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hpMin : pbar < pMin (Fintype.card V) emin γ) :
    ∀ ε > 0, ∃ δ > 0, ∀ (θ₀ : V → ℝ) (p₀ : ℝ),
      (∀ i : V, θ₀ i ∈ Set.Icc (-1 : ℝ) 1) →
      (∀ i : V, |θ₀ i + 1| < δ) → |p₀ - pMin (Fintype.card V) emin γ| < δ →
      (∀ k : ℕ, (∀ i : V, |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i + 1| < ε) ∧
        |coupledPollution G β γ emin emax pbar θ₀ p₀ k - pMin (Fintype.card V) emin γ| < ε) ∧
      (∀ i : V, Tendsto (fun k ↦ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i)
        atTop (nhds (-1))) ∧
      Tendsto (coupledPollution G β γ emin emax pbar θ₀ p₀)
        atTop (nhds (pMin (Fintype.card V) emin γ)) := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hbasin⟩ := lyapunov_stable_neg_one_neg_one_on_basin_of_pMin_ge G hdeg hγ0
    hγ1 hpMin.le ε hε
  refine ⟨min δ₀ (min (1 / 2) (pMin (Fintype.card V) emin γ - pbar)),
    lt_min hδ₀ (lt_min (by norm_num) (sub_pos.mpr hpMin)),
    fun θ₀ p₀ hIcc hθ_close hp_close ↦ ?_⟩
  have hlt1 : ∀ i : V, |θ₀ i + 1| < δ₀ := fun i ↦ lt_of_lt_of_le (hθ_close i) (min_le_left _ _)
  have hlt2 : ∀ i : V, |θ₀ i + 1| < 1 / 2 := fun i ↦
    lt_of_lt_of_le (hθ_close i) ((min_le_right _ _).trans (min_le_left _ _))
  have hpl1 : |p₀ - pMin (Fintype.card V) emin γ| < δ₀ :=
    lt_of_lt_of_le hp_close (min_le_left _ _)
  have hpl2 : |p₀ - pMin (Fintype.card V) emin γ| < pMin (Fintype.card V) emin γ - pbar :=
    lt_of_lt_of_le hp_close ((min_le_right _ _).trans (min_le_right _ _))
  have hθ₀_neg : ∀ i : V, θ₀ i < 0 := fun i ↦ by linarith [(abs_lt.mp (hlt2 i)).2]
  have hp₀_gt : pbar < p₀ := by linarith [(abs_lt.mp hpl2).1]
  exact hbasin θ₀ p₀ (fun i ↦ ⟨(hIcc i).1, hθ₀_neg i⟩) hp₀_gt hlt1 hpl1

private lemma not_lyapunov_stable_one_one_of_pMax_eq_pbar [Nonempty V] (G : Digraph V)
    (hdeg : ∀ i : V, 0 < G.inDegree i) {β γ emin emax pbar : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hβgt : 1 / 2 < β) (hβlt1 : β < 1)
    (hpMax : pMax (Fintype.card V) emax γ = pbar) :
    ∀ δ > 0, ∃ (θ₀ : V → ℝ) (p₀ : ℝ),
      (∀ i : V, θ₀ i ∈ Set.Icc (-1 : ℝ) 1) ∧
      IsOffBorderInitial pbar θ₀ p₀ ∧ IsFullySynchronized θ₀ ∧
      (∀ i : V, |θ₀ i - 1| < δ) ∧ |p₀ - pMax (Fintype.card V) emax γ| < δ ∧
      ∃ k : ℕ, ∀ i : V, 1 < |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i - 1| := by
  intro δ hδ
  let η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  have hη_le : η ≤ 1 / 2 := min_le_right _ _
  have hη_lt : η < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  let θ₀ : V → ℝ := fun _ ↦ 1 - η
  let p₀ : ℝ := pbar + δ / 2
  have hIcc0 : ∀ i : V, θ₀ i ∈ Set.Icc (-1 : ℝ) 1 := fun _ ↦ ⟨by linarith, by linarith⟩
  have hoff : IsOffBorderInitial pbar θ₀ p₀ :=
    ⟨fun _ ↦ ⟨⟨by linarith, by linarith⟩, by linarith⟩, by dsimp [p₀]; linarith⟩
  have hfs : IsFullySynchronized θ₀ := isFullySynchronized_const (1 - η)
  have hθ_close : ∀ i : V, |θ₀ i - 1| < δ := fun i ↦ by
    rw [show θ₀ i - 1 = -η by ring, abs_neg, abs_of_pos hη_pos]; exact hη_lt
  have hp_close : |p₀ - pMax (Fintype.card V) emax γ| < δ := by
    rw [hpMax, show p₀ - pbar = δ / 2 by ring, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  refine ⟨θ₀, p₀, hIcc0, hoff, hfs, hθ_close, hp_close, ?_⟩
  by_contra hno
  push Not at hno
  have hnonneg : ∀ k : ℕ, ∀ i : V, 0 ≤ coupledOpinion G β γ emin emax pbar θ₀ p₀ k i := by
    intro k i
    obtain ⟨j, hj⟩ := hno k
    have hsync := isFullySynchronized_coupledOpinion G hdeg β γ emin emax pbar hfs p₀ k i j
    have hIcck := coupledOpinion_mem_Icc G (by linarith : 0 ≤ β) hβlt1.le γ emin emax pbar p₀
      (hdeg j) (hIcc0 j) k
    have h1 : 1 - coupledOpinion G β γ emin emax pbar θ₀ p₀ k j ≤ 1 := by
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hIcck.2)] at hj
    linarith
  have hNemax : (Fintype.card V : ℝ) * emax = (1 - γ) * pbar := by
    rw [pMax_def] at hpMax
    have hmul := (div_eq_iff (sub_ne_zero.mpr hγ1.ne')).mp hpMax
    linarith [mul_comm pbar (1 - γ)]
  have hall : ∀ k : ℕ, (∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ k i = 1) ∧
      pbar < coupledPollution G β γ emin emax pbar θ₀ p₀ k ∧
      coupledEnvAction G β γ emin emax pbar θ₀ p₀ k = -1 := fun k ↦ by
    induction k with
    | zero =>
      have hp0_gt : pbar < coupledPollution G β γ emin emax pbar θ₀ p₀ 0 := by
        dsimp [p₀]; simp [half_pos hδ]
      refine ⟨fun i ↦ by rw [coupledAction_zero]; exact initOpinionAction_of_pos (by linarith),
        hp0_gt, by rw [coupledEnvAction_zero]; exact initEnvAction_of_gt hp0_gt⟩
    | succ k ih =>
      obtain ⟨ihq, ihp, _⟩ := ih
      have hp_succ : pbar < coupledPollution G β γ emin emax pbar θ₀ p₀ (k + 1) := by
        rw [coupledPollution_succ, pollutionStep_const_one γ emin emax ihq, hNemax]
        nlinarith
      have hqp_succ : coupledEnvAction G β γ emin emax pbar θ₀ p₀ (k + 1) = -1 :=
        coupledEnvAction_eq_neg_one_of_gt hp_succ
      have hq_succ : ∀ i : V, coupledAction G β γ emin emax pbar θ₀ p₀ (k + 1) i = 1 := by
        intro i
        rcases lt_or_eq_of_le (hnonneg (k + 1) i) with hpos | hzero
        · exact coupledAction_eq_one_of_pos hpos
        · rw [coupledAction_succ, ← hzero, opinionActionStep_zero, ihq i]
      exact ⟨hq_succ, hp_succ, hqp_succ⟩
  let i₀ : V := Classical.arbitrary V
  exact not_eventually_action_pair_one_neg_one G β γ emin emax pbar hoff hfs hdeg hγ0
    (by linarith) hβgt hβlt1 i₀ 0 fun k _ ↦ ⟨(hall k).1 i₀, (hall k).2.2⟩

/-- Counterexample disproving full-neighborhood Lyapunov stability of `(1_V, p_max)` in Proposition
6 at the boundary `p_max = pbar` when `1 / 2 < β < 1` (`main_arxiv.tex`, lines 372–405): on the
connected loopless symmetric 2-vertex complete digraph with `β = 3 / 4`, `γ = 1 / 2`, `emin = 0`,
`emax = 1`, and `pbar = 4 = p_max`, every `δ`-neighborhood contains an off-border FS initial state
leaving `|θ_i(k) - 1| > 1` (reaching `θ_i(k) < 0`). -/
theorem equilibrium_one_one_unstable_at_pMax_eq_pbar :
    let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
    let β : ℝ := 3 / 4
    let γ : ℝ := 1 / 2
    let emin : ℝ := 0
    let emax : ℝ := 1
    let pbar : ℝ := 4
    G.IsLoopless ∧ G.IsSymmetric ∧
      (∀ u v : Fin 2, Relation.ReflTransGen G.Adj u v) ∧
      (∀ i : Fin 2, 0 < G.inDegree i) ∧
      0 < γ ∧ γ < 1 ∧ 1 / 2 < β ∧ β < 1 ∧ emin < emax ∧
      pMax (Fintype.card (Fin 2)) emax γ = pbar ∧
      ∀ δ > 0, ∃ (θ₀ : Fin 2 → ℝ) (p₀ : ℝ),
        (∀ i : Fin 2, θ₀ i ∈ Set.Icc (-1 : ℝ) 1) ∧
        IsOffBorderInitial pbar θ₀ p₀ ∧ IsFullySynchronized θ₀ ∧
        (∀ i : Fin 2, |θ₀ i - 1| < δ) ∧ |p₀ - pMax (Fintype.card (Fin 2)) emax γ| < δ ∧
        ∃ k : ℕ, ∀ i : Fin 2, 1 < |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i - 1| := by
  classical
  intro G β γ emin emax pbar
  have hl : G.IsLoopless := fun _ h ↦ h rfl
  have hs : G.IsSymmetric := fun _ _ h ↦ h.symm
  have hconn : ∀ u v : Fin 2, Relation.ReflTransGen G.Adj u v := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact .refl
    · exact .single huv
  have hdeg : ∀ i : Fin 2, 0 < G.inDegree i := fun i ↦ by
    rw [← inNeighborFinset_nonempty_iff]
    fin_cases i
    · exact ⟨1, mem_inNeighborFinset.mpr (by decide)⟩
    · exact ⟨0, mem_inNeighborFinset.mpr (by decide)⟩
  have hpMax : pMax (Fintype.card (Fin 2)) emax γ = pbar := by
    rw [pMax_def, Fintype.card_fin]; norm_num [emax, γ, pbar]
  exact ⟨hl, hs, hconn, hdeg, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hpMax, not_lyapunov_stable_one_one_of_pMax_eq_pbar G hdeg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hpMax⟩

/-- Counterexample disproving full-neighborhood Lyapunov stability of `(-1_V, p_min)` in
Proposition 6 at the boundary `p_min = pbar` when `1 / 2 < β < 1` (`main_arxiv.tex`, lines
372–405): on the connected loopless symmetric 2-vertex complete digraph with `β = 3 / 4`,
`γ = 1 / 2`, `emin = 0`, `emax = 1`, and `pbar = 0 = p_min`, every `δ`-neighborhood contains an
off-border FS initial state leaving `|θ_i(k) + 1| > 1` (reaching `θ_i(k) > 0`). -/
theorem equilibrium_neg_one_neg_one_unstable_at_pMin_eq_pbar :
    let G : Digraph (Fin 2) := ⟨fun u v ↦ u ≠ v⟩
    let β : ℝ := 3 / 4
    let γ : ℝ := 1 / 2
    let emin : ℝ := 0
    let emax : ℝ := 1
    let pbar : ℝ := 0
    G.IsLoopless ∧ G.IsSymmetric ∧
      (∀ u v : Fin 2, Relation.ReflTransGen G.Adj u v) ∧
      (∀ i : Fin 2, 0 < G.inDegree i) ∧
      0 < γ ∧ γ < 1 ∧ 1 / 2 < β ∧ β < 1 ∧ emin < emax ∧
      pMin (Fintype.card (Fin 2)) emin γ = pbar ∧
      ∀ δ > 0, ∃ (θ₀ : Fin 2 → ℝ) (p₀ : ℝ),
        (∀ i : Fin 2, θ₀ i ∈ Set.Icc (-1 : ℝ) 1) ∧
        IsOffBorderInitial pbar θ₀ p₀ ∧ IsFullySynchronized θ₀ ∧
        (∀ i : Fin 2, |θ₀ i + 1| < δ) ∧ |p₀ - pMin (Fintype.card (Fin 2)) emin γ| < δ ∧
        ∃ k : ℕ, ∀ i : Fin 2, 1 < |coupledOpinion G β γ emin emax pbar θ₀ p₀ k i + 1| := by
  classical
  intro G β γ emin emax pbar
  have hl : G.IsLoopless := fun _ h ↦ h rfl
  have hs : G.IsSymmetric := fun _ _ h ↦ h.symm
  have hconn : ∀ u v : Fin 2, Relation.ReflTransGen G.Adj u v := fun u v ↦ by
    by_cases huv : u = v
    · subst huv; exact .refl
    · exact .single huv
  have hdeg : ∀ i : Fin 2, 0 < G.inDegree i := fun i ↦ by
    rw [← inNeighborFinset_nonempty_iff]
    fin_cases i
    · exact ⟨1, mem_inNeighborFinset.mpr (by decide)⟩
    · exact ⟨0, mem_inNeighborFinset.mpr (by decide)⟩
  have hpMin : pMin (Fintype.card (Fin 2)) emin γ = pbar := by
    rw [pMin_def, Fintype.card_fin]; norm_num [emin, γ, pbar]
  have hpMax' : pMax (Fintype.card (Fin 2)) (-emin) γ = -pbar := by
    rw [pMax_def, Fintype.card_fin]; norm_num [emin, γ, pbar]
  refine ⟨hl, hs, hconn, hdeg, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hpMin, fun δ hδ ↦ ?_⟩
  obtain ⟨θ₀', p₀', hIcc', hoff', hfs', hθ', hp', k, hk'⟩ :=
    not_lyapunov_stable_one_one_of_pMax_eq_pbar G hdeg (by norm_num : (0 : ℝ) < γ)
      (by norm_num : γ < 1) (by norm_num : (1 / 2 : ℝ) < β) (by norm_num : β < 1)
      (emin := -emax) hpMax' δ hδ
  let θ₀ : Fin 2 → ℝ := fun i ↦ -θ₀' i
  let p₀ : ℝ := -p₀'
  have hoff : IsOffBorderInitial pbar θ₀ p₀ :=
    ⟨fun i ↦ ⟨⟨by linarith [(hoff'.mem_Ioo i).2], by linarith [(hoff'.mem_Ioo i).1]⟩,
      neg_ne_zero.mpr (hoff'.opinion_ne_zero i)⟩, fun h ↦ hoff'.pollution_ne (by linarith)⟩
  have hneg := coupledState_neg_eq_of_ne G β γ emin emax pbar
    hoff.opinion_ne_zero hoff.pollution_ne k
  refine ⟨θ₀, p₀, fun i ↦ ⟨by linarith [(hIcc' i).2], by linarith [(hIcc' i).1]⟩, hoff,
    fun i j ↦ congrArg Neg.neg (hfs' i j), fun i ↦ ?_, ?_, k, fun i ↦ ?_⟩
  · rw [show θ₀ i + 1 = -(θ₀' i - 1) by simp [θ₀]; ring, abs_neg]; exact hθ' i
  · have hp_eq : p₀ - pMin (Fintype.card (Fin 2)) emin γ =
        -(p₀' - pMax (Fintype.card (Fin 2)) (-emin) γ) := by
      rw [hpMin, hpMax']; simp [p₀]; ring
    rw [hp_eq, abs_neg]; exact hp'
  · have hlt := hk' i
    rw [show θ₀' = fun j ↦ -θ₀ j by ext j; simp [θ₀], show p₀' = -p₀ by simp [p₀], hneg.1 i,
      show -coupledOpinion G β γ emin emax pbar θ₀ p₀ k i - 1 =
        -(coupledOpinion G β γ emin emax pbar θ₀ p₀ k i + 1) by ring, abs_neg] at hlt
    exact hlt

end PropositionSixStability

end Dynamics

end Papers.arxiv_2403_09473
