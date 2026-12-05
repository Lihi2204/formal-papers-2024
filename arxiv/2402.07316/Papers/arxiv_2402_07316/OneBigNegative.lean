module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07316.MovementBound
public import PaperLib.Analysis.ODE.LyapunovComparison

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Global Existence and Boundedness for One Big Negative Vortex

Formalization of Section 4 of `arXiv:2402.07316` under standard Lean
axioms:

* The mass hypothesis `OneBigNegativeMass`, where one vortex `i₀` has negative mass `m i₀ < 0`,
  all other vortices have positive mass, and `∑_{i ≠ i₀} m i < -m i₀`, together with proofs of
  `NoTranslationCondition` (`OneBigNegativeMass.noTranslation`) and `NoSpiralCondition`
  (`OneBigNegativeMass.noSpiral`).
* The subset virial `subsetVirial`, its centered quadratic identity
  `subsetVirial_eq_subsetMass_mul_sum_sub`, internal rotational cancellation
  `sum_mul_inner_sub_subset_vel_eq_zero`, and the external interaction differential bound
  `hasDerivWithinAt_subsetVirial` / `abs_deriv_subsetVirial_le`.
* Positive/negative coercivity of `subsetVirial` on collision clusters whether `i₀ ∉ S` or
  `i₀ ∈ S`, ruling out finite-time cluster collapse via Grönwall comparison
  (`not_collidesAt_cluster_of_oneBigNegative`).
* Uniform spatial boundedness from conservation of linear impulse and second moment
  (`secondMoment_ge_of_oneBigNegative_linearImpulse_eq_zero`, `bounded_of_oneBigNegative`).
* Reflection–time-reversal gluing (`IsPointVortexSolOn.conj_neg`, `IsPointVortexSolOn.glue_zero`)
  and Theorem 7 global existence, uniqueness, and boundedness on `[0, ∞)` and `ℝ`
  (`exists_global_forward_and_bounded_of_oneBigNegative`,
  `exists_global_and_bounded_of_oneBigNegative`, `oneBigNegative_fin`).
* Standing-assumption necessity & `n = 1` boundary check: `not_exists_sol_of_colliding_init` and
  `not_exists_sol_oneBigNegative_colliding_witness` confirm that the Section 1 standing assumption
  of pairwise-distinct initial positions (L126) is required, while `oneBigNegative_fin_one`
  handles the empty positive-mass sum at `n = 1` without dividing by `0`.

## Source correspondence

Compiled source `pointvorticesedited.tex` (`arXiv:2402.07316`):
* Section 4, Theorem 7 (`\label{thm:onebignegative}`, L293–295): `OneBigNegativeMass`,
  `exists_global_forward_and_bounded_of_oneBigNegative`,
  `exists_global_and_bounded_of_oneBigNegative`, `oneBigNegative_fin`, `oneBigNegative_fin_one`.
* Section 4, subset virial and `\eqref{ISODE}` (L298–308): `subsetVirial`, `subsetVirial_fin_eq`,
  `subsetVirial_eq_subsetMass_mul_sum_sub`, `norm_external_vortexVelocity_sub_le`,
  `hasDerivWithinAt_subsetVirial`, `abs_deriv_subsetVirial_le`.
* Section 4, cluster virial coercivity and Grönwall step (L312–337):
  `subsetVirial_pos_of_notMem`, `sum_norm_sub_sq_le_subsetVirial_of_notMem`,
  `neg_subsetVirial_ge_of_mem`, `neg_subsetVirial_pos_of_mem`,
  `sum_norm_sub_sq_le_neg_subsetVirial_of_mem`, `not_collidesAt_cluster_of_oneBigNegative`.
* Section 4, boundedness via center of mass and second moment (L339–351):
  `subsetCenter_erase_of_linearImpulse_eq_zero`,
  `secondMoment_ge_of_oneBigNegative_linearImpulse_eq_zero`, `bounded_of_oneBigNegative`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Metric Real Set
open scoped InnerProductSpace Topology

/-! ### Mass Hypothesis and Structural Consequences -/

section MassHypothesis

/-- Mass regime with a single dominant negative vortex `i₀`: `m i₀ < 0`, every other vortex has
strictly positive mass `0 < m i`, and `∑_{i ≠ i₀} m i < -m i₀`. -/
def OneBigNegativeMass {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ) (i₀ : ι) : Prop :=
  m i₀ < 0 ∧ (∀ i : ι, i ≠ i₀ → 0 < m i) ∧ ∑ i ∈ Finset.univ.erase i₀, m i < -m i₀

/-- Definitional unfolding of `OneBigNegativeMass`. -/
theorem oneBigNegativeMass_def {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℝ) (i₀ : ι) :
    OneBigNegativeMass m i₀ =
      (m i₀ < 0 ∧ (∀ i : ι, i ≠ i₀ → 0 < m i) ∧ ∑ i ∈ Finset.univ.erase i₀, m i < -m i₀) := by
  rfl

@[simp, grind =]
theorem oneBigNegativeMass_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i₀ : ι} :
    OneBigNegativeMass m i₀ ↔
      m i₀ < 0 ∧ (∀ i : ι, i ≠ i₀ → 0 < m i) ∧ ∑ i ∈ Finset.univ.erase i₀, m i < -m i₀ := by
  rfl

/-- Equivalent characterization of `OneBigNegativeMass` in terms of negative total mass
`∑ i, m i < 0`. -/
theorem oneBigNegativeMass_iff_sum_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} :
    OneBigNegativeMass m i₀ ↔
      m i₀ < 0 ∧ (∀ i : ι, i ≠ i₀ → 0 < m i) ∧ ∑ i : ι, m i < 0 := by
  rw [oneBigNegativeMass_iff, ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

namespace OneBigNegativeMass

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℝ} {i₀ : ι}

/-- The distinguished vortex `i₀` has strictly negative mass. -/
theorem neg_at (hm : OneBigNegativeMass m i₀) : m i₀ < 0 := hm.1

/-- Every vortex distinct from `i₀` has strictly positive mass. -/
theorem pos_of_ne (hm : OneBigNegativeMass m i₀) {i : ι} (hi : i ≠ i₀) : 0 < m i := hm.2.1 i hi

/-- The sum of all positive masses is strictly bounded by `-m i₀`. -/
theorem sum_erase_lt (hm : OneBigNegativeMass m i₀) :
    ∑ i ∈ Finset.univ.erase i₀, m i < -m i₀ := hm.2.2

/-- Total mass of the entire vortex system is strictly negative. -/
theorem sum_neg (hm : OneBigNegativeMass m i₀) : ∑ i : ι, m i < 0 :=
  (oneBigNegativeMass_iff_sum_neg.mp hm).2.2

/-- Any nonempty subset not containing `i₀` has strictly positive total mass. -/
theorem subsetMass_pos_of_notMem (hm : OneBigNegativeMass m i₀) {S : Finset ι}
    (hS : S.Nonempty) (hi₀ : i₀ ∉ S) :
    0 < subsetMass m S := by
  rw [subsetMass_apply]
  exact Finset.sum_pos (fun i hi ↦ hm.pos_of_ne fun h ↦ hi₀ (h ▸ hi)) hS

/-- Any subset containing `i₀` has strictly negative total mass, bounded above by
`∑ j, m j < 0`. -/
theorem subsetMass_le_sum_of_mem (hm : OneBigNegativeMass m i₀) {S : Finset ι} (hi₀ : i₀ ∈ S) :
    subsetMass m S ≤ ∑ j : ι, m j := by
  rw [subsetMass_apply, ← Finset.add_sum_erase S m hi₀,
    ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ i₀)]
  have hsub : S.erase i₀ ⊆ Finset.univ.erase i₀ :=
    Finset.erase_subset_erase i₀ (Finset.subset_univ S)
  have hle : ∑ j ∈ S.erase i₀, m j ≤ ∑ j ∈ Finset.univ.erase i₀, m j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
      (hm.pos_of_ne (Finset.ne_of_mem_erase hj)).le
  linarith

/-- Any subset containing `i₀` has strictly negative total mass. -/
theorem subsetMass_neg_of_mem (hm : OneBigNegativeMass m i₀) {S : Finset ι} (hi₀ : i₀ ∈ S) :
    subsetMass m S < 0 :=
  (hm.subsetMass_le_sum_of_mem hi₀).trans_lt hm.sum_neg

/-- `OneBigNegativeMass` implies `NoTranslationCondition`: every nonempty subset has nonzero
total mass. -/
theorem noTranslation (hm : OneBigNegativeMass m i₀) : NoTranslationCondition m := by
  refine noTranslationCondition_iff.mpr fun S hS ↦ ?_
  rw [← subsetMass_apply]
  by_cases hi₀ : i₀ ∈ S
  · exact (hm.subsetMass_neg_of_mem hi₀).ne
  · exact (hm.subsetMass_pos_of_notMem hS hi₀).ne'

/-- `OneBigNegativeMass` also implies `NoSpiralCondition`. -/
theorem noSpiral (hm : OneBigNegativeMass m i₀) : NoSpiralCondition m := by
  refine noSpiralCondition_iff.mpr fun k S hk hS_ne hS_disj ↦ ?_
  by_cases hex : ∃ c₀ : Fin k, i₀ ∈ S c₀
  · obtain ⟨c₀, hc₀⟩ := hex
    have hnot_mem : ∀ a : Fin k, a ≠ c₀ → i₀ ∉ S a := fun a ha hmem ↦
      Finset.disjoint_left.mp (hS_disj ha) hmem hc₀
    have hΩ_pos : ∀ a : Fin k, a ≠ c₀ → 0 < subsetMass m (S a) := fun a ha ↦
      hm.subsetMass_pos_of_notMem (hS_ne a) (hnot_mem a ha)
    let U : Finset ι := (Finset.univ.erase c₀).biUnion S
    have hU_sub_compl : U ⊆ Finset.univ \ S c₀ := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨a, ha, hxa⟩
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxc ↦
        Finset.disjoint_left.mp (hS_disj (Finset.ne_of_mem_erase ha)) hxa hxc⟩
    have hsum_pos_clusters :
        ∑ a ∈ Finset.univ.erase c₀, subsetMass m (S a) ≤ ∑ x ∈ Finset.univ \ S c₀, m x := by
      have hbi : ∑ x ∈ U, m x = ∑ a ∈ Finset.univ.erase c₀, subsetMass m (S a) := by
        rw [Finset.sum_biUnion]
        · simp only [subsetMass_apply]
        · intro a _ b _ hab
          exact hS_disj hab
      rw [← hbi]
      refine Finset.sum_le_sum_of_subset_of_nonneg hU_sub_compl fun x hx _ ↦ ?_
      refine (hm.pos_of_ne fun h ↦ ?_).le
      subst h
      exact (Finset.mem_sdiff.mp hx).2 hc₀
    let P : ℝ := ∑ a ∈ Finset.univ.erase c₀, subsetMass m (S a)
    have hP_pos : 0 < P := by
      have hne_er : (Finset.univ.erase c₀ : Finset (Fin k)).Nonempty := by
        by_cases h0 : (⟨0, by omega⟩ : Fin k) = c₀
        · refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩
          simp [← h0, Fin.ext_iff] at h
        · exact ⟨⟨0, by omega⟩, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ _⟩⟩
      exact Finset.sum_pos (fun a ha ↦ hΩ_pos a (Finset.ne_of_mem_erase ha)) hne_er
    have hΩc_lt : P < -subsetMass m (S c₀) := by
      have htot : subsetMass m (S c₀) + ∑ x ∈ Finset.univ \ S c₀, m x = ∑ x : ι, m x := by
        rw [subsetMass_apply, add_comm, Finset.sum_sdiff (Finset.subset_univ (S c₀))]
      have hle : P ≤ ∑ x ∈ Finset.univ \ S c₀, m x := hsum_pos_clusters
      linarith [hm.sum_neg]
    have hfull_sq : (∑ a : Fin k, subsetMass m (S a)) ^ 2 =
        (∑ a : Fin k, subsetMass m (S a) ^ 2) +
          2 * ∑ i : Fin k, ∑ j : Fin k,
            if i < j then subsetMass m (S i) * subsetMass m (S j) else 0 := by
      let f : Fin k → Fin k → ℝ := fun i j ↦
        if i = j then 0 else subsetMass m (S i) * subsetMass m (S j)
      have hoff : (1 / 2 : ℝ) * (∑ i : Fin k, ∑ j : Fin k, f i j) =
          ∑ i : Fin k, ∑ j : Fin k,
            if i < j then subsetMass m (S i) * subsetMass m (S j) else 0 := by
        rw [half_sum_offdiag_eq_ordered f
          (fun i j ↦ by
            dsimp only [f]
            by_cases h : i = j
            · subst h; simp
            · have hji : j ≠ i := fun h' ↦ h h'.symm
              simp [h, hji, mul_comm])
          (fun i ↦ by simp [f])]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]
        split_ifs with hlt heq
        · exact absurd heq hlt.ne
        · rfl
        · rfl
      have hsq : (∑ a : Fin k, subsetMass m (S a)) ^ 2 =
          ∑ i : Fin k, ∑ j : Fin k, subsetMass m (S i) * subsetMass m (S j) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
      have hsplit : (∑ i : Fin k, ∑ j : Fin k, subsetMass m (S i) * subsetMass m (S j)) =
          (∑ i : Fin k, subsetMass m (S i) ^ 2) + ∑ i : Fin k, ∑ j : Fin k, f i j := by
        have hdiag : (∑ i : Fin k, subsetMass m (S i) ^ 2) =
            ∑ i : Fin k, ∑ j : Fin k,
              if i = j then subsetMass m (S i) * subsetMass m (S j) else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [sq]
        rw [hdiag, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [f]
        split_ifs <;> ring
      linarith
    have hsum_S : ∑ a : Fin k, subsetMass m (S a) = subsetMass m (S c₀) + P :=
      (Finset.add_sum_erase Finset.univ (fun a ↦ subsetMass m (S a)) (Finset.mem_univ c₀)).symm
    have hsq_nn : 0 ≤ ∑ a ∈ Finset.univ.erase c₀, subsetMass m (S a) ^ 2 :=
      Finset.sum_nonneg fun a _ ↦ sq_nonneg _
    have hsum_sq : ∑ a : Fin k, subsetMass m (S a) ^ 2 =
        subsetMass m (S c₀) ^ 2 + ∑ a ∈ Finset.univ.erase c₀, subsetMass m (S a) ^ 2 :=
      (Finset.add_sum_erase Finset.univ (fun a ↦ subsetMass m (S a) ^ 2)
        (Finset.mem_univ c₀)).symm
    intro hzero
    rw [hzero, mul_zero, add_zero, hsum_S, hsum_sq] at hfull_sq
    nlinarith
  · push Not at hex
    have hΩ_pos : ∀ a : Fin k, 0 < subsetMass m (S a) := fun a ↦
      hm.subsetMass_pos_of_notMem (hS_ne a) (hex a)
    let i₁ : Fin k := ⟨0, by omega⟩
    let j₁ : Fin k := ⟨1, by omega⟩
    have hij₁ : i₁ < j₁ := by simp [i₁, j₁]
    have hterm_pos : 0 < subsetMass m (S i₁) * subsetMass m (S j₁) :=
      mul_pos (hΩ_pos i₁) (hΩ_pos j₁)
    have hterm_nn : ∀ i j : Fin k,
        0 ≤ (if i < j then subsetMass m (S i) * subsetMass m (S j) else 0) := fun i j ↦ by
      split_ifs
      · exact (mul_pos (hΩ_pos i) (hΩ_pos j)).le
      · exact le_rfl
    have hge : subsetMass m (S i₁) * subsetMass m (S j₁) ≤
        ∑ i : Fin k, ∑ j : Fin k,
          if i < j then subsetMass m (S i) * subsetMass m (S j) else 0 := by
      have h1 : subsetMass m (S i₁) * subsetMass m (S j₁) ≤
          ∑ j : Fin k, if i₁ < j then subsetMass m (S i₁) * subsetMass m (S j) else 0 := by
        simpa [hij₁] using Finset.single_le_sum
          (f := fun j ↦ if i₁ < j then subsetMass m (S i₁) * subsetMass m (S j) else 0)
          (fun j _ ↦ hterm_nn i₁ j) (Finset.mem_univ j₁)
      exact h1.trans <| Finset.single_le_sum
        (f := fun i ↦ ∑ j : Fin k, if i < j then subsetMass m (S i) * subsetMass m (S j) else 0)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hterm_nn i j) (Finset.mem_univ i₁)
    exact (hterm_pos.trans_le hge).ne'

end OneBigNegativeMass

end MassHypothesis

/-! ### Subset Virial and External Interaction Bound -/

section SubsetVirial

/-- Subset virial $\tilde{I}_S(x) = \frac{1}{2} \sum_{i \in S} \sum_{j \in S} m_i m_j
\|x_i - x_j\|^2$. -/
def subsetVirial {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) : ℝ :=
  (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖x i - x j‖ ^ 2

/-- Definitional unfolding of `subsetVirial`. -/
theorem subsetVirial_def {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    subsetVirial m x S = (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖x i - x j‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem subsetVirial_apply {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    subsetVirial m x S = (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖x i - x j‖ ^ 2 := by
  rfl

/-- On `Finset.univ`, `subsetVirial` agrees with the global `virialQuantity`. -/
theorem subsetVirial_univ {ι : Type*} [Fintype ι] (m : ι → ℝ) (x : ι → ℂ) :
    subsetVirial m x Finset.univ = virialQuantity m x := by
  rw [subsetVirial_apply, virialQuantity_apply]

/-- Translation invariance of `subsetVirial` under subtracting a constant vector. -/
theorem subsetVirial_sub_const {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (c : ℂ) (S : Finset ι) :
    subsetVirial m (fun i ↦ x i - c) S = subsetVirial m x S := by
  simp only [subsetVirial_apply, sub_sub_sub_cancel_right]

/-- Translation invariance of `subsetVirial` under adding a constant vector. -/
theorem subsetVirial_add_const {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (c : ℂ) (S : Finset ι) :
    subsetVirial m (fun i ↦ x i + c) S = subsetVirial m x S := by
  simp only [subsetVirial_apply, add_sub_add_right_eq_sub]

/-- Ordered upper-triangular sum representation of `subsetVirial` on `Fin n`. -/
theorem subsetVirial_fin_eq {n : ℕ} (m : Fin n → ℝ) (x : Fin n → ℂ) (S : Finset (Fin n)) :
    subsetVirial m x S =
      ∑ i ∈ S, ∑ j ∈ S, if i < j then m i * m j * ‖x i - x j‖ ^ 2 else 0 := by
  let g : Fin n → Fin n → ℝ := fun i j ↦
    if i ∈ S ∧ j ∈ S then m i * m j * ‖x i - x j‖ ^ 2 else 0
  have h1 : subsetVirial m x S = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, g i j := by
    rw [subsetVirial_def]
    congr 1
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [g, hi, hj]
      · intro j _ hj; simp [g, hj]
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [g, hi]
  rw [h1, half_sum_offdiag_eq_ordered g
    (fun i j ↦ by
      dsimp only [g]
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp [hi, hj, mul_comm (m i) (m j), norm_sub_rev])
    (fun i ↦ by simp [g])]
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun j hj ↦ by simp [g, hi, hj]
    · intro j _ hj; simp [g, hj]
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [g, hi]

/-- Algebraic expansion $\tilde{I}_S(x) = (\sum_{i \in S} m_i)(\sum_{i \in S} m_i \|x_i\|^2) -
\|\sum_{i \in S} m_i x_i\|^2$. -/
theorem subsetVirial_eq_subsetMass_mul_sum_sub {ι : Type*} (m : ι → ℝ) (x : ι → ℂ)
    (S : Finset ι) :
    subsetVirial m x S =
      subsetMass m S * (∑ i ∈ S, m i * ‖x i‖ ^ 2) - ‖∑ i ∈ S, m i • x i‖ ^ 2 := by
  have hnorm_sum : ‖∑ i ∈ S, m i • x i‖ ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x i, x j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hexp : ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖x i - x j‖ ^ 2 =
      2 * (∑ j ∈ S, m j) * (∑ i ∈ S, m i * ‖x i‖ ^ 2) -
        2 * ∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x i, x j⟫_ℝ := by
    have hterm : ∀ i j : ι, m i * m j * ‖x i - x j‖ ^ 2 =
        (m i * ‖x i‖ ^ 2) * m j + m i * (m j * ‖x j‖ ^ 2) -
          2 * (m i * m j * ⟪x i, x j⟫_ℝ) := fun i j ↦ by
      rw [norm_sub_sq_real]
      ring
    have h1 : ∑ i ∈ S, ∑ j ∈ S, (m i * ‖x i‖ ^ 2) * m j =
        (∑ j ∈ S, m j) * ∑ i ∈ S, m i * ‖x i‖ ^ 2 := by
      calc ∑ i ∈ S, ∑ j ∈ S, (m i * ‖x i‖ ^ 2) * m j
          = ∑ i ∈ S, (m i * ‖x i‖ ^ 2) * ∑ j ∈ S, m j :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ i ∈ S, m i * ‖x i‖ ^ 2) * ∑ j ∈ S, m j := (Finset.sum_mul _ _ _).symm
        _ = (∑ j ∈ S, m j) * ∑ i ∈ S, m i * ‖x i‖ ^ 2 := mul_comm _ _
    have h2 : ∑ i ∈ S, ∑ j ∈ S, m i * (m j * ‖x j‖ ^ 2) =
        (∑ i ∈ S, m i) * ∑ j ∈ S, m j * ‖x j‖ ^ 2 := by
      calc ∑ i ∈ S, ∑ j ∈ S, m i * (m j * ‖x j‖ ^ 2)
          = ∑ i ∈ S, m i * ∑ j ∈ S, m j * ‖x j‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = (∑ i ∈ S, m i) * ∑ j ∈ S, m j * ‖x j‖ ^ 2 := (Finset.sum_mul _ _ _).symm
    calc ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖x i - x j‖ ^ 2
        = ∑ i ∈ S, ∑ j ∈ S, ((m i * ‖x i‖ ^ 2) * m j + m i * (m j * ‖x j‖ ^ 2) -
            2 * (m i * m j * ⟪x i, x j⟫_ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (∑ i ∈ S, ∑ j ∈ S, (m i * ‖x i‖ ^ 2) * m j) +
            (∑ i ∈ S, ∑ j ∈ S, m i * (m j * ‖x j‖ ^ 2)) -
            2 * ∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x i, x j⟫_ℝ := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = 2 * (∑ j ∈ S, m j) * (∑ i ∈ S, m i * ‖x i‖ ^ 2) -
            2 * ∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x i, x j⟫_ℝ := by
          rw [h1, h2]
          ring
  rw [subsetVirial_def, subsetMass_apply, hexp, hnorm_sum]
  ring

/-- Internal rotational cancellation: $\sum_{i \in S} m_i \langle x_i, \sum_{k \in S} m_k
K(x_i - x_k) \rangle_{\mathbb{R}} = 0$. -/
theorem sum_mul_inner_sub_subset_vel_eq_zero {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    ∑ i ∈ S, m i * ⟪x i, ∑ k ∈ S, m k • vortexKernel (x i - x k)⟫_ℝ = 0 := by
  let A : ℝ := ∑ i ∈ S, ∑ k ∈ S, m i * m k * ⟪x i, vortexKernel (x i - x k)⟫_ℝ
  have hA_eq : (∑ i ∈ S, m i * ⟪x i, ∑ k ∈ S, m k • vortexKernel (x i - x k)⟫_ℝ) = A := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_right]
    ring
  rw [hA_eq]
  have hswap : A = -∑ i ∈ S, ∑ k ∈ S, m i * m k * ⟪x k, vortexKernel (x i - x k)⟫_ℝ := by
    calc A
        = ∑ k ∈ S, ∑ i ∈ S, m i * m k * ⟪x i, vortexKernel (x i - x k)⟫_ℝ := Finset.sum_comm
      _ = ∑ i ∈ S, ∑ k ∈ S, m k * m i * ⟪x k, vortexKernel (x k - x i)⟫_ℝ := rfl
      _ = -∑ i ∈ S, ∑ k ∈ S, m i * m k * ⟪x k, vortexKernel (x i - x k)⟫_ℝ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [vortexKernel_sub_comm (x k) (x i), inner_neg_right]
          ring
  have h2A : 2 * A =
      ∑ i ∈ S, ∑ k ∈ S, m i * m k * ⟪x i - x k, vortexKernel (x i - x k)⟫_ℝ := by
    calc 2 * A = A + A := two_mul A
      _ = (∑ i ∈ S, ∑ k ∈ S, m i * m k * ⟪x i, vortexKernel (x i - x k)⟫_ℝ) -
            ∑ i ∈ S, ∑ k ∈ S, m i * m k * ⟪x k, vortexKernel (x i - x k)⟫_ℝ := by
          dsimp only [A]
          linarith
      _ = ∑ i ∈ S, ∑ k ∈ S, m i * m k * ⟪x i - x k, vortexKernel (x i - x k)⟫_ℝ := by
          simp only [← Finset.sum_sub_distrib, inner_sub_left]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hzero : ∑ i ∈ S, ∑ k ∈ S, m i * m k * ⟪x i - x k, vortexKernel (x i - x k)⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun k _ ↦ by
      rw [inner_self_vortexKernel, mul_zero]
  linarith

/-- Pairwise difference bound on the external Biot–Savart velocity acting on `i, j ∈ S` when `S`
is `R`-separated from its complement. -/
theorem norm_external_vortexVelocity_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) {x : ι → ℂ} {S : Finset ι} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ a ∈ S, ∀ k ∉ S, R ≤ ‖x a - x k‖) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    ‖(∑ k ∈ Finset.univ \ S, m k • vortexKernel (x i - x k)) -
      (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x j - x k))‖ ≤
      (∑ k : ι, |m k|) * ‖x i - x j‖ / R ^ 2 := by
  rw [← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.univ \ S,
        (m k • vortexKernel (x i - x k) - m k • vortexKernel (x j - x k))‖
      ≤ ∑ k ∈ Finset.univ \ S,
          ‖m k • (vortexKernel (x i - x k) - vortexKernel (x j - x k))‖ := by
        simpa only [smul_sub] using norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.univ \ S, |m k| * (‖x i - x j‖ / R ^ 2) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hk_not : k ∉ S := (Finset.mem_sdiff.mp hk).2
        have hik : R ≤ ‖x i - x k‖ := hsep i hi k hk_not
        have hjk : R ≤ ‖x j - x k‖ := hsep j hj k hk_not
        have hik_ne : x i - x k ≠ 0 := norm_pos_iff.mp (hR.trans_le hik)
        have hjk_ne : x j - x k ≠ 0 := norm_pos_iff.mp (hR.trans_le hjk)
        rw [norm_vortexKernel_sub hik_ne hjk_ne, sub_sub_sub_cancel_right]
        refine div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) ?_
        calc R ^ 2 = R * R := sq R
          _ ≤ ‖x i - x k‖ * ‖x j - x k‖ := mul_le_mul hik hjk hR.le (hR.le.trans hik)
    _ = (∑ k ∈ Finset.univ \ S, |m k|) * (‖x i - x j‖ / R ^ 2) := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ k : ι, |m k|) * (‖x i - x j‖ / R ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact Finset.sum_le_univ_sum_of_nonneg fun k ↦ abs_nonneg _
    _ = (∑ k : ι, |m k|) * ‖x i - x j‖ / R ^ 2 := by ring

/-- Exact time derivative of `subsetVirial m (x ·) S` along any point-vortex trajectory, with all
internal vortex interactions inside `S` canceling identically. -/
theorem hasDerivWithinAt_subsetVirial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ} (hx : IsPointVortexSolOn m J x) (S : Finset ι)
    {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ subsetVirial m (x s) S)
      (∑ i ∈ S, ∑ j ∈ S, m i * m j *
        ⟪x t i - x t j,
          (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x t i - x t k)) -
            (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x t j - x t k))⟫_ℝ) J t := by
  have hpair : ∀ i j : ι,
      HasDerivWithinAt (fun s ↦ m i * m j * ‖x s i - x s j‖ ^ 2)
        (2 * (m i * m j *
          ⟪x t i - x t j, vortexVelocity m (x t) i - vortexVelocity m (x t) j⟫_ℝ)) J t := by
    intro i j
    have hsub : HasDerivWithinAt (fun s ↦ x s i - x s j)
        (vortexVelocity m (x t) i - vortexVelocity m (x t) j) J t :=
      (hx.hasDerivWithinAt ht i).fun_sub (hx.hasDerivWithinAt ht j)
    have hsq : HasDerivWithinAt (fun s ↦ ‖x s i - x s j‖ ^ 2)
        (2 * ⟪x t i - x t j, vortexVelocity m (x t) i - vortexVelocity m (x t) j⟫_ℝ) J t := by
      have hin := HasDerivWithinAt.inner ℝ hsub hsub
      simpa only [real_inner_self_eq_norm_sq] using hin.congr_deriv
        (by rw [real_inner_comm (vortexVelocity m (x t) i - vortexVelocity m (x t) j)
          (x t i - x t j), two_mul])
    exact (hsq.const_mul (m i * m j)).congr_deriv (by ring)
  have hsum : HasDerivWithinAt (fun s ↦ subsetVirial m (x s) S)
      ((1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, 2 * (m i * m j *
        ⟪x t i - x t j, vortexVelocity m (x t) i - vortexVelocity m (x t) j⟫_ℝ)) J t :=
    (HasDerivWithinAt.fun_sum fun i _ ↦
      HasDerivWithinAt.fun_sum fun j _ ↦ hpair i j).const_mul (1 / 2 : ℝ)
  refine hsum.congr_deriv ?_
  let vint : ι → ℂ := fun i ↦ ∑ k ∈ S, m k • vortexKernel (x t i - x t k)
  let vext : ι → ℂ := fun i ↦ ∑ k ∈ Finset.univ \ S, m k • vortexKernel (x t i - x t k)
  have hvel_split : ∀ i : ι, vortexVelocity m (x t) i = vint i + vext i := fun i ↦ by
    rw [vortexVelocity_apply, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  have hint_zero : ∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x t i - x t j, vint i - vint j⟫_ℝ = 0 := by
    have hexp : ∀ i j : ι, m i * m j * ⟪x t i - x t j, vint i - vint j⟫_ℝ =
        (m i * ⟪x t i, vint i⟫_ℝ) * m j + m i * (m j * ⟪x t j, vint j⟫_ℝ) -
          ⟪m i • x t i, m j • vint j⟫_ℝ - ⟪m j • x t j, m i • vint i⟫_ℝ := fun i j ↦ by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
      ring
    have hrot : ∑ i ∈ S, m i * ⟪x t i, vint i⟫_ℝ = 0 :=
      sum_mul_inner_sub_subset_vel_eq_zero m (x t) S
    have hmom : ∑ j ∈ S, m j • vint j = 0 :=
      sum_smul_sub_subset_vel_eq_zero m (x t) S
    have ht1 : ∑ i ∈ S, ∑ j ∈ S, (m i * ⟪x t i, vint i⟫_ℝ) * m j = 0 := by
      calc ∑ i ∈ S, ∑ j ∈ S, (m i * ⟪x t i, vint i⟫_ℝ) * m j
          = (∑ i ∈ S, m i * ⟪x t i, vint i⟫_ℝ) * ∑ j ∈ S, m j := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hrot, zero_mul]
    have ht2 : ∑ i ∈ S, ∑ j ∈ S, m i * (m j * ⟪x t j, vint j⟫_ℝ) = 0 := by
      calc ∑ i ∈ S, ∑ j ∈ S, m i * (m j * ⟪x t j, vint j⟫_ℝ)
          = (∑ i ∈ S, m i) * ∑ j ∈ S, m j * ⟪x t j, vint j⟫_ℝ := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hrot, mul_zero]
    have ht3 : ∑ i ∈ S, ∑ j ∈ S, ⟪m i • x t i, m j • vint j⟫_ℝ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← inner_sum, hmom, inner_zero_right]
    have ht4 : ∑ i ∈ S, ∑ j ∈ S, ⟪m j • x t j, m i • vint i⟫_ℝ = 0 := by
      rw [Finset.sum_comm]
      exact ht3
    calc ∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x t i - x t j, vint i - vint j⟫_ℝ
        = ∑ i ∈ S, ∑ j ∈ S, ((m i * ⟪x t i, vint i⟫_ℝ) * m j +
            m i * (m j * ⟪x t j, vint j⟫_ℝ) -
            ⟪m i • x t i, m j • vint j⟫_ℝ - ⟪m j • x t j, m i • vint i⟫_ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hexp i j
      _ = 0 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ht1, ht2, ht3, ht4]
          ring
  calc (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, 2 * (m i * m j *
          ⟪x t i - x t j, vortexVelocity m (x t) i - vortexVelocity m (x t) j⟫_ℝ)
      = ∑ i ∈ S, ∑ j ∈ S, m i * m j *
          ⟪x t i - x t j, (vint i - vint j) + (vext i - vext j)⟫_ℝ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hvel_split i, hvel_split j]
        have hadd : vint i + vext i - (vint j + vext j) =
            (vint i - vint j) + (vext i - vext j) := by abel
        rw [hadd]
        ring
    _ = (∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x t i - x t j, vint i - vint j⟫_ℝ) +
          ∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x t i - x t j, vext i - vext j⟫_ℝ := by
        simp only [inner_add_right, mul_add, Finset.sum_add_distrib]
    _ = ∑ i ∈ S, ∑ j ∈ S, m i * m j * ⟪x t i - x t j, vext i - vext j⟫_ℝ := by
        rw [hint_zero, zero_add]

/-- Quantitative bound on the derivative of `subsetVirial` when `S` is `R`-separated from its
complement:
$|d\tilde{I}_S/dt| \le \frac{(\sum_k |m_k|)^3}{R^2} \sum_{i,j \in S} \|x_i - x_j\|^2$. -/
theorem abs_deriv_subsetVirial_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ a ∈ S, ∀ k ∉ S, R ≤ ‖x a - x k‖) :
    |∑ i ∈ S, ∑ j ∈ S, m i * m j *
      ⟪x i - x j,
        (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x i - x k)) -
          (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x j - x k))⟫_ℝ| ≤
      ((∑ k : ι, |m k|) ^ 3 / R ^ 2) * ∑ i ∈ S, ∑ j ∈ S, ‖x i - x j‖ ^ 2 := by
  let M : ℝ := ∑ k : ι, |m k|
  have hM_ge : ∀ a : ι, |m a| ≤ M := fun a ↦
    Finset.single_le_sum (fun k _ ↦ abs_nonneg (m k)) (Finset.mem_univ a)
  calc |∑ i ∈ S, ∑ j ∈ S, m i * m j *
        ⟪x i - x j,
          (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x i - x k)) -
            (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x j - x k))⟫_ℝ|
      ≤ ∑ i ∈ S, ∑ j ∈ S, |m i * m j *
          ⟪x i - x j,
            (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x i - x k)) -
              (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x j - x k))⟫_ℝ| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (M ^ 3 / R ^ 2) * ‖x i - x j‖ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
        rw [abs_mul, abs_mul]
        have hcs := abs_real_inner_le_norm (x i - x j)
          ((∑ k ∈ Finset.univ \ S, m k • vortexKernel (x i - x k)) -
            (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x j - x k)))
        have hvext := norm_external_vortexVelocity_sub_le m hR hsep hi hj
        have hprod_m : |m i| * |m j| ≤ M * M :=
          mul_le_mul (hM_ge i) (hM_ge j) (abs_nonneg _) (by positivity)
        have hinner_bd : |⟪x i - x j,
            (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x i - x k)) -
              (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x j - x k))⟫_ℝ| ≤
            (M / R ^ 2) * ‖x i - x j‖ ^ 2 := by
          calc _ ≤ ‖x i - x j‖ *
                ‖(∑ k ∈ Finset.univ \ S, m k • vortexKernel (x i - x k)) -
                  (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x j - x k))‖ := hcs
            _ ≤ ‖x i - x j‖ * (M * ‖x i - x j‖ / R ^ 2) :=
                mul_le_mul_of_nonneg_left hvext (norm_nonneg _)
            _ = (M / R ^ 2) * ‖x i - x j‖ ^ 2 := by ring
        calc |m i| * |m j| * |⟪x i - x j, _⟫_ℝ|
            ≤ (M * M) * ((M / R ^ 2) * ‖x i - x j‖ ^ 2) :=
              mul_le_mul hprod_m hinner_bd (abs_nonneg _) (by positivity)
          _ = (M ^ 3 / R ^ 2) * ‖x i - x j‖ ^ 2 := by ring
    _ = (M ^ 3 / R ^ 2) * ∑ i ∈ S, ∑ j ∈ S, ‖x i - x j‖ ^ 2 := by
        simp only [← Finset.mul_sum]

end SubsetVirial

/-! ### Coercivity of `subsetVirial` and Exclusion of Finite-Time Collisions -/

section VirialCoercivity

/-- When `i₀ ∉ S`, `subsetVirial m y S` is strictly positive on any pairwise distinct
configuration `y` over `S` with `2 ≤ S.card`. -/
theorem subsetVirial_pos_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀) {S : Finset ι} (hS : 2 ≤ S.card)
    (hi₀ : i₀ ∉ S) {y : ι → ℂ} (hy : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → y a ≠ y b) :
    0 < subsetVirial m y S := by
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  have hma : 0 < m a := hm.pos_of_ne fun h ↦ hi₀ (h ▸ ha)
  have hmb : 0 < m b := hm.pos_of_ne fun h ↦ hi₀ (h ▸ hb)
  have hdist : 0 < ‖y a - y b‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy a ha b hb hab)))
  have hterm_pos : 0 < (1 / 2 : ℝ) * (m a * m b * ‖y a - y b‖ ^ 2) := by positivity
  have hnn : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ m i * m j * ‖y i - y j‖ ^ 2 := fun i hi j hj ↦ by
    have hmi : 0 < m i := hm.pos_of_ne fun h ↦ hi₀ (h ▸ hi)
    have hmj : 0 < m j := hm.pos_of_ne fun h ↦ hi₀ (h ▸ hj)
    positivity
  have hle_b : m a * m b * ‖y a - y b‖ ^ 2 ≤ ∑ j ∈ S, m a * m j * ‖y a - y j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j ↦ m a * m j * ‖y a - y j‖ ^ 2)
      (fun j hj ↦ hnn a ha j hj) hb
  have hle_a : ∑ j ∈ S, m a * m j * ‖y a - y j‖ ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖y i - y j‖ ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ ∑ j ∈ S, m i * m j * ‖y i - y j‖ ^ 2)
      (fun i hi ↦ Finset.sum_nonneg fun j hj ↦ hnn i hi j hj) ha
  rw [subsetVirial_apply]
  linarith

/-- Coercivity of `subsetVirial` when `i₀ ∉ S`: the sum of squared pairwise distances inside `S`
is controlled by `C * subsetVirial m y S`. -/
theorem sum_norm_sub_sq_le_subsetVirial_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀) {S : Finset ι} (hS : S.Nonempty)
    (hi₀ : i₀ ∉ S) :
    ∃ C > (0 : ℝ), ∀ y : ι → ℂ,
      ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2 ≤ C * subsetVirial m y S := by
  let m_min : ℝ := S.inf' hS m
  have hm_min_pos : 0 < m_min := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi ↦ hm.pos_of_ne fun h ↦ hi₀ (h ▸ hi)
  refine ⟨2 / m_min ^ 2, by positivity, fun y ↦ ?_⟩
  have hle : m_min ^ 2 * ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖y i - y j‖ ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ ?_
    have hmi : m_min ≤ m i := Finset.inf'_le m hi
    have hmj : m_min ≤ m j := Finset.inf'_le m hj
    have hprod : m_min ^ 2 ≤ m i * m j := by
      calc m_min ^ 2 = m_min * m_min := sq m_min
        _ ≤ m i * m j := mul_le_mul hmi hmj hm_min_pos.le (hm_min_pos.le.trans hmi)
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  rw [subsetVirial_apply]
  calc ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2
      = (1 / m_min ^ 2) * (m_min ^ 2 * ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2) := by
        field_simp
    _ ≤ (1 / m_min ^ 2) * ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖y i - y j‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 / m_min ^ 2) * ((1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖y i - y j‖ ^ 2) := by
        ring

/-- Quantitative quadratic lower bound on `-subsetVirial m y S` when `i₀ ∈ S`: translating `y i₀`
to `0` and bounding the positive-mass interaction terms via
`subsetVirial_eq_subsetMass_mul_sum_sub` yields
$(-m_{i_0} - \sum_{i \ne i_0} m_i) \sum_{i \in S \setminus \{i_0\}} m_i \|y_i - y_{i_0}\|^2
\le -\tilde{I}_S(y)$. -/
theorem neg_subsetVirial_ge_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀) {S : Finset ι} (hi₀ : i₀ ∈ S)
    (y : ι → ℂ) :
    (-m i₀ - ∑ i ∈ Finset.univ.erase i₀, m i) *
        (∑ i ∈ S.erase i₀, m i * ‖y i - y i₀‖ ^ 2) ≤ -subsetVirial m y S := by
  let z : ι → ℂ := fun i ↦ y i - y i₀
  have hz₀ : z i₀ = 0 := sub_self (y i₀)
  have htrans : subsetVirial m y S = subsetVirial m z S :=
    (subsetVirial_sub_const m y (y i₀) S).symm
  let S_pos : Finset ι := S.erase i₀
  have hsplit : subsetVirial m z S =
      m i₀ * (∑ i ∈ S_pos, m i * ‖z i‖ ^ 2) + subsetVirial m z S_pos := by
    rw [subsetVirial_apply, subsetVirial_apply, ← Finset.add_sum_erase S _ hi₀]
    rw [← Finset.add_sum_erase S _ hi₀]
    have hdiag : m i₀ * m i₀ * ‖z i₀ - z i₀‖ ^ 2 = 0 := by simp
    have hrow : ∑ j ∈ S_pos, m i₀ * m j * ‖z i₀ - z j‖ ^ 2 =
        m i₀ * ∑ j ∈ S_pos, m j * ‖z j‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hz₀, zero_sub, norm_neg, mul_assoc]
    have hcol : ∑ i ∈ S_pos, ∑ j ∈ S, m i * m j * ‖z i - z j‖ ^ 2 =
        m i₀ * (∑ i ∈ S_pos, m i * ‖z i‖ ^ 2) +
          ∑ i ∈ S_pos, ∑ j ∈ S_pos, m i * m j * ‖z i - z j‖ ^ 2 := by
      have hinner_split : ∀ i ∈ S_pos,
          ∑ j ∈ S, m i * m j * ‖z i - z j‖ ^ 2 =
            m i₀ * (m i * ‖z i‖ ^ 2) + ∑ j ∈ S_pos, m i * m j * ‖z i - z j‖ ^ 2 := fun i _ ↦ by
        rw [← Finset.add_sum_erase S _ hi₀, hz₀, sub_zero]
        ring
      calc ∑ i ∈ S_pos, ∑ j ∈ S, m i * m j * ‖z i - z j‖ ^ 2
          = ∑ i ∈ S_pos, (m i₀ * (m i * ‖z i‖ ^ 2) +
              ∑ j ∈ S_pos, m i * m j * ‖z i - z j‖ ^ 2) :=
            Finset.sum_congr rfl hinner_split
        _ = m i₀ * (∑ i ∈ S_pos, m i * ‖z i‖ ^ 2) +
              ∑ i ∈ S_pos, ∑ j ∈ S_pos, m i * m j * ‖z i - z j‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdiag, zero_add, hrow, hcol]
    ring
  have hpos_le : subsetVirial m z S_pos ≤
      (∑ i ∈ S_pos, m i) * (∑ i ∈ S_pos, m i * ‖z i‖ ^ 2) := by
    rw [subsetVirial_eq_subsetMass_mul_sum_sub, subsetMass_apply]
    linarith [sq_nonneg ‖∑ i ∈ S_pos, m i • z i‖]
  have hsum_le : ∑ i ∈ S_pos, m i ≤ ∑ i ∈ Finset.univ.erase i₀, m i :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase i₀ (Finset.subset_univ S))
      fun i hi _ ↦ (hm.pos_of_ne (Finset.ne_of_mem_erase hi)).le
  have hquad_nn : 0 ≤ ∑ i ∈ S_pos, m i * ‖z i‖ ^ 2 :=
    Finset.sum_nonneg fun i hi ↦
      mul_nonneg (hm.pos_of_ne (Finset.ne_of_mem_erase hi)).le (sq_nonneg _)
  rw [htrans, hsplit]
  have hmul_le : (∑ i ∈ S_pos, m i) * (∑ i ∈ S_pos, m i * ‖z i‖ ^ 2) ≤
      (∑ i ∈ Finset.univ.erase i₀, m i) * (∑ i ∈ S_pos, m i * ‖z i‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hsum_le hquad_nn
  dsimp only [z, S_pos] at hpos_le hmul_le ⊢
  linarith

/-- When `i₀ ∈ S` and `2 ≤ S.card`, `subsetVirial m y S` is strictly negative
(`0 < -subsetVirial`) for any configuration `y` pairwise distinct on `S`. -/
theorem neg_subsetVirial_pos_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀) {S : Finset ι} (hS : 2 ≤ S.card)
    (hi₀ : i₀ ∈ S) {y : ι → ℂ} (hy : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → y a ≠ y b) :
    0 < -subsetVirial m y S := by
  have hcard_er : 0 < (S.erase i₀).card := by
    rw [Finset.card_erase_of_mem hi₀]
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_er
  have ha_ne : a ≠ i₀ := Finset.ne_of_mem_erase ha
  have ha_S : a ∈ S := Finset.mem_of_mem_erase ha
  have hgap : 0 < -m i₀ - ∑ i ∈ Finset.univ.erase i₀, m i := sub_pos.mpr hm.sum_erase_lt
  have hma : 0 < m a := hm.pos_of_ne ha_ne
  have hdist : 0 < ‖y a - y i₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hy a ha_S i₀ hi₀ ha_ne)))
  have hle_sum : m a * ‖y a - y i₀‖ ^ 2 ≤ ∑ i ∈ S.erase i₀, m i * ‖y i - y i₀‖ ^ 2 :=
    Finset.single_le_sum (f := fun i ↦ m i * ‖y i - y i₀‖ ^ 2)
      (fun i hi ↦ mul_nonneg (hm.pos_of_ne (Finset.ne_of_mem_erase hi)).le (sq_nonneg _)) ha
  have hmain := neg_subsetVirial_ge_of_mem hm hi₀ y
  have hpos : 0 < (-m i₀ - ∑ i ∈ Finset.univ.erase i₀, m i) * (m a * ‖y a - y i₀‖ ^ 2) :=
    by positivity
  nlinarith

/-- Coercivity of `-subsetVirial` when `i₀ ∈ S` (`2 ≤ S.card`): all pairwise squared distances
inside `S` are controlled by `C * (-subsetVirial m y S)`. -/
theorem sum_norm_sub_sq_le_neg_subsetVirial_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀) {S : Finset ι} (hS : 2 ≤ S.card)
    (hi₀ : i₀ ∈ S) :
    ∃ C > (0 : ℝ), ∀ y : ι → ℂ,
      ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2 ≤ C * (-subsetVirial m y S) := by
  let S_pos : Finset ι := S.erase i₀
  have hS_pos_ne : S_pos.Nonempty := Finset.card_pos.mp (by
    dsimp [S_pos]; rw [Finset.card_erase_of_mem hi₀]; omega)
  let m_min : ℝ := S_pos.inf' hS_pos_ne m
  have hm_min_pos : 0 < m_min := by
    rw [Finset.lt_inf'_iff]
    exact fun i hi ↦ hm.pos_of_ne (Finset.ne_of_mem_erase hi)
  let Δ : ℝ := -m i₀ - ∑ i ∈ Finset.univ.erase i₀, m i
  have hΔ_pos : 0 < Δ := sub_pos.mpr hm.sum_erase_lt
  have hS_card_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  refine ⟨4 * (S.card : ℝ) / (Δ * m_min), by positivity, fun y ↦ ?_⟩
  have htri_sum : ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2 ≤
      4 * (S.card : ℝ) * ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2 := by
    have hpair : ∀ i j : ι, ‖y i - y j‖ ^ 2 ≤ 2 * ‖y i - y i₀‖ ^ 2 + 2 * ‖y j - y i₀‖ ^ 2 := by
      intro i j
      have h1 : ‖y i - y j‖ ≤ ‖y i - y i₀‖ + ‖y j - y i₀‖ := by
        calc ‖y i - y j‖ = ‖(y i - y i₀) - (y j - y i₀)‖ := by congr 1; ring
          _ ≤ ‖y i - y i₀‖ + ‖y j - y i₀‖ := norm_sub_le _ _
      have h2 : ‖y i - y j‖ ^ 2 ≤ (‖y i - y i₀‖ + ‖y j - y i₀‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖y i - y i₀‖ - ‖y j - y i₀‖)]
    have hsum_S : ∑ i ∈ S, ‖y i - y i₀‖ ^ 2 = ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2 := by
      rw [← Finset.add_sum_erase S _ hi₀, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    calc ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2
        ≤ ∑ i ∈ S, ∑ j ∈ S, (2 * ‖y i - y i₀‖ ^ 2 + 2 * ‖y j - y i₀‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
      _ = 2 * (S.card : ℝ) * (∑ i ∈ S, ‖y i - y i₀‖ ^ 2) +
            2 * (S.card : ℝ) * (∑ j ∈ S, ‖y j - y i₀‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = 4 * (S.card : ℝ) * ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2 := by
          rw [hsum_S]
          ring
  have hlow : Δ * m_min * ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2 ≤ -subsetVirial m y S := by
    have h1 : m_min * ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2 ≤
        ∑ i ∈ S_pos, m i * ‖y i - y i₀‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le m hi) (sq_nonneg _)
    calc Δ * m_min * ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2
        = Δ * (m_min * ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2) := by ring
      _ ≤ Δ * ∑ i ∈ S_pos, m i * ‖y i - y i₀‖ ^ 2 :=
          mul_le_mul_of_nonneg_left h1 hΔ_pos.le
      _ ≤ -subsetVirial m y S := neg_subsetVirial_ge_of_mem hm hi₀ y
  have hpos_den : 0 < Δ * m_min := mul_pos hΔ_pos hm_min_pos
  calc ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2
      ≤ 4 * (S.card : ℝ) * ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2 := htri_sum
    _ = (4 * (S.card : ℝ) / (Δ * m_min)) * (Δ * m_min * ∑ i ∈ S_pos, ‖y i - y i₀‖ ^ 2) := by
        field_simp
    _ ≤ (4 * (S.card : ℝ) / (Δ * m_min)) * (-subsetVirial m y S) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)

private lemma tendsto_finset_sum_zero {α : Type*} (A : Finset α) {l : Filter ℝ}
    (g : α → ℝ → ℝ) (hg : ∀ u ∈ A, Tendsto (g u) l (𝓝 0)) :
    Tendsto (fun t ↦ ∑ u ∈ A, g u t) l (𝓝 0) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert u B hu ih =>
    simp only [Finset.sum_insert hu]
    simpa using (hg u (Finset.mem_insert_self u B)).add
      (ih fun v hv ↦ hg v (Finset.mem_insert_of_mem hv))

/-- Grönwall differential inequality contradiction ruling out an isolated collision cluster `S`
(`2 ≤ S.card`) at finite time `T > 0` under `OneBigNegativeMass m i₀`. -/
theorem not_collidesAt_cluster_of_oneBigNegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀) {T : ℝ} (hT : 0 < T) {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ico 0 T) x) {S : Finset ι} (hS : 2 ≤ S.card)
    {R δ : ℝ} (hR : 0 < R) (hδ : δ ∈ Ioo 0 T)
    (hsep : ∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∉ S, R ≤ ‖x t a - x t b‖)
    (hcoll : ∀ a ∈ S, ∀ b ∈ S, CollidesAt x T a b) :
    False := by
  let sgn : ℝ := if i₀ ∈ S then -1 else 1
  let W : ℝ → ℝ := fun t ↦ sgn * subsetVirial m (x t) S
  have hcoerc : ∃ C > (0 : ℝ),
      (∀ y : ι → ℂ, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → y a ≠ y b) → 0 < sgn * subsetVirial m y S) ∧
      ∀ y : ι → ℂ, ∑ i ∈ S, ∑ j ∈ S, ‖y i - y j‖ ^ 2 ≤ C * (sgn * subsetVirial m y S) := by
    by_cases hi₀ : i₀ ∈ S
    · obtain ⟨C, hC_pos, hC_le⟩ := sum_norm_sub_sq_le_neg_subsetVirial_of_mem hm hS hi₀
      refine ⟨C, hC_pos, fun y hy ↦ ?_, fun y ↦ ?_⟩
      · simpa [sgn, hi₀] using neg_subsetVirial_pos_of_mem hm hS hi₀ hy
      · simpa [sgn, hi₀] using hC_le y
    · have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨C, hC_pos, hC_le⟩ := sum_norm_sub_sq_le_subsetVirial_of_notMem hm hS_ne hi₀
      refine ⟨C, hC_pos, fun y hy ↦ ?_, fun y ↦ ?_⟩
      · simpa [sgn, hi₀] using subsetVirial_pos_of_notMem hm hS hi₀ hy
      · simpa [sgn, hi₀] using hC_le y
  obtain ⟨C_coerc, hCc_pos, hW_pos_cfg, hW_coerc⟩ := hcoerc
  let t₀ : ℝ := T - δ / 2
  have ht₀_pos : 0 < t₀ := by dsimp [t₀]; linarith [hδ.1, hδ.2]
  have ht₀_lt : t₀ < T := by dsimp [t₀]; linarith [hδ.1]
  have ht₀_Ico : t₀ ∈ Ico 0 T := ⟨ht₀_pos.le, ht₀_lt⟩
  have ht₀_ge : T - δ ≤ t₀ := by dsimp [t₀]; linarith [hδ.1]
  have hsub_δ : Ico t₀ T ⊆ Ico (T - δ) T := fun s hs ↦ ⟨ht₀_ge.trans hs.1, hs.2⟩
  let d_vir : ℝ → ℝ := fun s ↦
    ∑ i ∈ S, ∑ j ∈ S, m i * m j *
      ⟪x s i - x s j,
        (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x s i - x s k)) -
          (∑ k ∈ Finset.univ \ S, m k • vortexKernel (x s j - x s k))⟫_ℝ
  let K : ℝ := ((∑ k : ι, |m k|) ^ 3 / R ^ 2) * C_coerc
  have hK_nn : 0 ≤ K := by positivity
  have hW_deriv : ∀ s ∈ Ico t₀ T, HasDerivAt W (sgn * d_vir s) s := by
    intro s hs
    have hs_pos : 0 < s := ht₀_pos.trans_le hs.1
    have hnhds : Ico 0 T ∈ 𝓝 s :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hs_pos, hs.2⟩) Ioo_subset_Ico_self
    exact ((hasDerivWithinAt_subsetVirial hx S ⟨hs_pos.le, hs.2⟩).hasDerivAt hnhds).const_mul sgn
  have hW_t₀_pos : 0 < W t₀ :=
    hW_pos_cfg (x t₀) fun a _ b _ hab ↦ hx.pairwise_ne ht₀_Ico hab
  have hW_lower : ∀ t ∈ Ico t₀ T, W t₀ * Real.exp (-(K * (T - t₀))) ≤ W t := by
    intro t ht
    have hIcc_sub : Icc t₀ t ⊆ Ico t₀ T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hV_cont : ContinuousOn (fun s ↦ -W s) (Icc t₀ t) := fun s hs ↦
      ((hW_deriv s (hIcc_sub hs)).neg).continuousAt.continuousWithinAt
    have hV_deriv : ∀ s ∈ Ico t₀ t,
        HasDerivWithinAt (fun s ↦ -W s) (-(sgn * d_vir s)) (Ici s) s := fun s hs ↦
      ((hW_deriv s (hIcc_sub (Ico_subset_Icc_self hs))).neg).hasDerivWithinAt
    have hV_le : ∀ s ∈ Ico t₀ t, -(sgn * d_vir s) ≤ -K * (-W s) := by
      intro s hs
      have hs_δ : s ∈ Ico (T - δ) T := hsub_δ (hIcc_sub (Ico_subset_Icc_self hs))
      have habs_sgn : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have habs : |sgn * d_vir s| ≤ K * W s := by
        rw [abs_mul, habs_sgn, one_mul]
        calc |d_vir s|
            ≤ ((∑ k : ι, |m k|) ^ 3 / R ^ 2) * ∑ i ∈ S, ∑ j ∈ S, ‖x s i - x s j‖ ^ 2 :=
              abs_deriv_subsetVirial_le hR (hsep s hs_δ)
          _ ≤ ((∑ k : ι, |m k|) ^ 3 / R ^ 2) * (C_coerc * W s) :=
              mul_le_mul_of_nonneg_left (hW_coerc (x s)) (by positivity)
          _ = K * W s := by dsimp [K]; ring
      have hneg_le : -(K * W s) ≤ sgn * d_vir s := (abs_le.mp habs).1
      have hring : -K * (-W s) = K * W s := by ring
      linarith
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      hV_cont hV_deriv hV_le ⟨ht.1, le_rfl⟩
    have hexp_ge : Real.exp (-(K * (T - t₀))) ≤ Real.exp (-(K * (t - t₀))) :=
      Real.exp_le_exp.mpr (by nlinarith [ht.2])
    have hWt : W t₀ * Real.exp (-(K * (t - t₀))) ≤ W t := by linarith
    exact (mul_le_mul_of_nonneg_left hexp_ge hW_t₀_pos.le).trans hWt
  have hvir_tend : Tendsto (fun t ↦ subsetVirial m (x t) S) (𝓝[<] T) (𝓝 0) := by
    have hsum_tend : Tendsto
        (fun t ↦ ∑ i ∈ S, ∑ j ∈ S, m i * m j * ‖x t i - x t j‖ ^ 2) (𝓝[<] T) (𝓝 0) :=
      tendsto_finset_sum_zero S _ fun i hi ↦
        tendsto_finset_sum_zero S _ fun j hj ↦ by
          have hc : Tendsto (fun t ↦ ‖x t i - x t j‖ ^ 2) (𝓝[<] T) (𝓝 0) := by
            simpa using ((collidesAt_iff.mp (hcoll i hi j hj)).norm).pow 2
          simpa using hc.const_mul (m i * m j)
    simpa [subsetVirial_apply] using hsum_tend.const_mul (1 / 2 : ℝ)
  have hW_tend : Tendsto W (𝓝[<] T) (𝓝 0) := by
    simpa [W] using hvir_tend.const_mul sgn
  have hev : ∀ᶠ t in 𝓝[<] T, W t₀ * Real.exp (-(K * (T - t₀))) ≤ W t :=
    Filter.mem_of_superset (Ico_mem_nhdsLT ht₀_lt) hW_lower
  have hle_zero : W t₀ * Real.exp (-(K * (T - t₀))) ≤ 0 :=
    ge_of_tendsto hW_tend hev
  have hpos_floor : 0 < W t₀ * Real.exp (-(K * (T - t₀))) :=
    mul_pos hW_t₀_pos (Real.exp_pos _)
  linarith

/-- Global forward existence and uniqueness on `[0, ∞)` under `OneBigNegativeMass m i₀`. -/
theorem exists_global_forward_of_oneBigNegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀)
    {x₀ : ι → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace ι) :
    ∃ x : ℝ → ι → ℂ, x 0 = x₀ ∧ IsPointVortexSolOn m (Ici 0) x ∧
      ∀ y : ℝ → ι → ℂ, y 0 = x₀ → IsPointVortexSolOn m (Ici 0) y → EqOn y x (Ici 0) := by
  rcases exists_global_or_maximal_collision m hx₀ with
    hglob | ⟨T_max, hT, x, hset, h0, hx, _, _, _⟩
  · exact hglob
  · exfalso
    obtain ⟨_, S, R, δ, hS, hR, hδ, _, _, hsep, hcoll⟩ :=
      exists_isolated_collision_cluster_of_forwardExistenceSet_eq hm.noTranslation hT hx
        (h0.symm ▸ hset)
    exact not_collidesAt_cluster_of_oneBigNegative hm hT hx hS hR hδ hsep
      fun a ha b hb ↦ (hcoll a ha b hb).1

end VirialCoercivity

/-! ### Uniform Boundedness via Center of Mass and Second Moment -/

section Boundedness

/-- When total linear impulse vanishes (`linearImpulse m y = 0`), the center of mass of
`Finset.univ.erase i₀` equals `(-m i₀ / subsetMass m (Finset.univ.erase i₀)) • y i₀`. -/
theorem subsetCenter_erase_of_linearImpulse_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (i₀ : ι) {y : ι → ℂ} (himp : linearImpulse m y = 0) :
    subsetCenter m y (Finset.univ.erase i₀) =
      (-m i₀ / subsetMass m (Finset.univ.erase i₀)) • y i₀ := by
  have hsum : ∑ i ∈ Finset.univ.erase i₀, m i • y i = (-m i₀) • y i₀ := by
    rw [linearImpulse_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at himp
    simpa [neg_smul] using eq_neg_of_add_eq_zero_right himp
  rw [subsetCenter_apply, hsum, smul_smul, div_eq_inv_mul]

/-- Lower bound on the centered second moment under `OneBigNegativeMass m i₀` when
`Finset.univ.erase i₀` is nonempty and `linearImpulse m y = 0`:
$(m_{i_0} + m_{i_0}^2 / M_+) \|y_{i_0}\|^2 \le I(y)$ with strictly positive coefficient
$m_{i_0} + m_{i_0}^2 / M_+ > 0$. -/
theorem secondMoment_ge_of_oneBigNegative_linearImpulse_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀)
    (hS : (Finset.univ.erase i₀).Nonempty) {y : ι → ℂ} (himp : linearImpulse m y = 0) :
    0 < m i₀ + m i₀ ^ 2 / subsetMass m (Finset.univ.erase i₀) ∧
      (m i₀ + m i₀ ^ 2 / subsetMass m (Finset.univ.erase i₀)) * ‖y i₀‖ ^ 2 ≤
        secondMoment m y := by
  let S_pos : Finset ι := Finset.univ.erase i₀
  let M_pos : ℝ := subsetMass m S_pos
  have hM_pos : 0 < M_pos := hm.subsetMass_pos_of_notMem hS (Finset.notMem_erase i₀ Finset.univ)
  have hM_lt : M_pos < -m i₀ := by simpa [M_pos, S_pos, subsetMass_apply] using hm.sum_erase_lt
  have hcoeff_pos : 0 < m i₀ + m i₀ ^ 2 / M_pos := by
    have heq : m i₀ + m i₀ ^ 2 / M_pos = (-m i₀) * (-m i₀ - M_pos) / M_pos := by
      field_simp
      ring
    rw [heq]
    have h1 : 0 < -m i₀ := neg_pos.mpr hm.neg_at
    have h2 : 0 < -m i₀ - M_pos := sub_pos.mpr hM_lt
    positivity
  have hvir_nn : 0 ≤ subsetVirial m y S_pos := by
    rw [subsetVirial_apply]
    refine mul_nonneg (by positivity)
      (Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j hj ↦ ?_)
    have hmi : 0 < m i := hm.pos_of_ne (Finset.ne_of_mem_erase hi)
    have hmj : 0 < m j := hm.pos_of_ne (Finset.ne_of_mem_erase hj)
    positivity
  have hsum_y : ∑ i ∈ S_pos, m i • y i = (-m i₀) • y i₀ := by
    rw [linearImpulse_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at himp
    simpa [S_pos, neg_smul] using eq_neg_of_add_eq_zero_right himp
  have hcs : (m i₀ ^ 2 / M_pos) * ‖y i₀‖ ^ 2 ≤ ∑ i ∈ S_pos, m i * ‖y i‖ ^ 2 := by
    rw [subsetVirial_eq_subsetMass_mul_sum_sub] at hvir_nn
    change 0 ≤ M_pos * (∑ i ∈ S_pos, m i * ‖y i‖ ^ 2) - ‖∑ i ∈ S_pos, m i • y i‖ ^ 2 at hvir_nn
    rw [hsum_y, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hvir_nn
    rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
    linarith
  refine ⟨hcoeff_pos, ?_⟩
  rw [secondMoment_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
  change (m i₀ + m i₀ ^ 2 / M_pos) * ‖y i₀‖ ^ 2 ≤
    m i₀ * ‖y i₀‖ ^ 2 + ∑ i ∈ S_pos, m i * ‖y i‖ ^ 2
  linarith

/-- Every point-vortex solution on a convex time domain `J` (`t₀ ∈ J`) under
`OneBigNegativeMass m i₀` is uniformly bounded on `J`. -/
theorem bounded_of_oneBigNegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀) {J : Set ℝ} (hJ : Convex ℝ J)
    {t₀ : ℝ} (ht₀ : t₀ ∈ J) {x : ℝ → ι → ℂ} (hx : IsPointVortexSolOn m J x) :
    ∃ B : ℝ, ∀ t ∈ J, ∀ i : ι, ‖x t i‖ ≤ B := by
  let c : ℂ := centerOfMass m (x t₀)
  let y : ℝ → ι → ℂ := fun t i ↦ x t i + (-c)
  have hy : IsPointVortexSolOn m J y := hx.add_const (-c)
  have hm_sum_ne : ∑ i : ι, m i ≠ 0 := hm.sum_neg.ne
  have hy_imp : ∀ t ∈ J, linearImpulse m (y t) = 0 := by
    intro t ht
    have hcons : linearImpulse m (x t) = linearImpulse m (x t₀) := hx.linearImpulse_eq hJ ht ht₀
    calc linearImpulse m (y t)
        = (∑ i : ι, m i • x t i) - (∑ i : ι, m i) • c := by
          simp only [y, linearImpulse_apply, ← sub_eq_add_neg, smul_sub, Finset.sum_sub_distrib,
            Finset.sum_smul]
      _ = linearImpulse m (x t₀) - linearImpulse m (x t₀) := by
          rw [← linearImpulse_apply, hcons]
          dsimp only [c]
          rw [centerOfMass_apply, smul_inv_smul₀ hm_sum_ne]
      _ = 0 := sub_self _
  have hy_mom : ∀ t ∈ J, secondMoment m (y t) = secondMoment m (y t₀) := fun t ht ↦
    hy.secondMoment_eq hJ ht ht₀
  let S_pos : Finset ι := Finset.univ.erase i₀
  by_cases hS : S_pos.Nonempty
  · obtain ⟨hc₀_pos, hc₀_t₀⟩ :=
      secondMoment_ge_of_oneBigNegative_linearImpulse_eq_zero hm hS (hy_imp t₀ ht₀)
    let c₀ : ℝ := m i₀ + m i₀ ^ 2 / subsetMass m S_pos
    let I₀ : ℝ := secondMoment m (y t₀)
    have hI₀_nn : 0 ≤ I₀ := le_trans (by positivity) hc₀_t₀
    let m_min : ℝ := S_pos.inf' hS m
    have hm_min_pos : 0 < m_min := by
      rw [Finset.lt_inf'_iff]
      exact fun j hj ↦ hm.pos_of_ne (Finset.ne_of_mem_erase hj)
    let B₀ : ℝ := Real.sqrt (I₀ / c₀)
    let B₁ : ℝ := Real.sqrt ((I₀ + (-m i₀) * (I₀ / c₀)) / m_min)
    refine ⟨‖c‖ + max B₀ B₁, fun t ht i ↦ ?_⟩
    have hx_le : ‖x t i‖ ≤ ‖c‖ + ‖y t i‖ := by
      have heq : x t i = c + y t i := by dsimp [y]; abel
      rw [heq]
      exact norm_add_le c (y t i)
    have hy_i₀_sq : ‖y t i₀‖ ^ 2 ≤ I₀ / c₀ := by
      have hle := (secondMoment_ge_of_oneBigNegative_linearImpulse_eq_zero hm hS (hy_imp t ht)).2
      rw [hy_mom t ht] at hle
      exact (le_div_iff₀ hc₀_pos).mpr (by dsimp [c₀, I₀, S_pos] at hle ⊢; linarith)
    rcases eq_or_ne i i₀ with rfl | hi_ne
    · have hy_le : ‖y t i‖ ≤ B₀ :=
        Real.le_sqrt_of_sq_le hy_i₀_sq
      linarith [le_max_left B₀ B₁]
    · have hi_mem : i ∈ S_pos := Finset.mem_erase.mpr ⟨hi_ne, Finset.mem_univ i⟩
      have hsum_pos : m_min * ‖y t i‖ ^ 2 ≤ ∑ j ∈ S_pos, m j * ‖y t j‖ ^ 2 := by
        calc m_min * ‖y t i‖ ^ 2 ≤ m i * ‖y t i‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (Finset.inf'_le m hi_mem) (sq_nonneg _)
          _ ≤ ∑ j ∈ S_pos, m j * ‖y t j‖ ^ 2 :=
              Finset.single_le_sum (f := fun j ↦ m j * ‖y t j‖ ^ 2)
                (fun j hj ↦ mul_nonneg (hm.pos_of_ne (Finset.ne_of_mem_erase hj)).le (sq_nonneg _))
                hi_mem
      have hmom_split : m i₀ * ‖y t i₀‖ ^ 2 + ∑ j ∈ S_pos, m j * ‖y t j‖ ^ 2 = I₀ := by
        dsimp only [I₀, S_pos]
        rw [← hy_mom t ht, secondMoment_apply,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hneg_m : 0 < -m i₀ := neg_pos.mpr hm.neg_at
      have hpos_sq : ‖y t i‖ ^ 2 ≤ (I₀ + (-m i₀) * (I₀ / c₀)) / m_min := by
        rw [le_div_iff₀ hm_min_pos]
        nlinarith
      have hy_le : ‖y t i‖ ≤ B₁ := Real.le_sqrt_of_sq_le hpos_sq
      linarith [le_max_right B₀ B₁]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨‖c‖, fun t ht i ↦ ?_⟩
    have hi_eq : i = i₀ := by
      by_contra hne
      have : i ∈ S_pos := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      rw [hS] at this
      exact Finset.notMem_empty i this
    subst hi_eq
    have himp_t := hy_imp t ht
    rw [linearImpulse_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      show Finset.univ.erase i = S_pos from rfl, hS, Finset.sum_empty, add_zero] at himp_t
    have hy0 : y t i = 0 := (smul_eq_zero.mp himp_t).resolve_left hm.neg_at.ne
    have hxc : x t i = c := by
      have : x t i + (-c) = 0 := hy0
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using this)
    rw [hxc]

end Boundedness

/-! ### Reflection–Time-Reversal Symmetry and Global Solutions -/

section MainTheorems

/-- Complex conjugation negates `vortexKernel` of the conjugated argument:
$\overline{K(\overline{z})} = -K(z)$. -/
theorem vortexKernel_conj (z : ℂ) : star (vortexKernel (star z)) = -vortexKernel z := by
  change (starRingEnd ℂ) (vortexKernel (star z)) = -vortexKernel z
  rw [vortexKernel_eq_I_div_conj, vortexKernel_eq_I_div_conj, star_star, map_div₀,
    Complex.conj_I, neg_div]
  rfl

/-- Simultaneous spatial conjugation and time reversal $t \mapsto -t$ sends a forward solution on
`[0, ∞)` to a backward solution on `(-∞, 0]` with the **same** masses `m`. -/
theorem IsPointVortexSolOn.conj_neg {ι : Type*} [Fintype ι] {m : ι → ℝ} {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ici 0) x) :
    IsPointVortexSolOn m (Iic 0) (fun t j ↦ star (x (-t) j)) := by
  refine isPointVortexSolOn_iff.mpr
    ⟨fun t ht j k hjk heq ↦ hx.pairwise_ne (neg_nonneg.mpr ht) hjk (star_injective heq),
      fun t ht j ↦ ?_⟩
  have hmaps : MapsTo (fun s : ℝ ↦ -s) (Iic 0) (Ici 0) := fun s hs ↦ neg_nonneg.mpr hs
  have hneg_d : HasDerivWithinAt (fun s : ℝ ↦ -s) (-1) (Iic 0) t :=
    (hasDerivAt_id' t).neg.hasDerivWithinAt
  have hcomp := (hx.hasDerivWithinAt (neg_nonneg.mpr ht) j).scomp t hneg_d hmaps
  have hconj := Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt t hcomp
  refine hconj.congr_deriv ?_
  simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, starRingEnd_apply, neg_smul,
    one_smul, map_neg, vortexVelocity_apply, map_sum, Complex.real_smul, map_mul]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsub : x (-t) j - x (-t) k = star (star (x (-t) j) - star (x (-t) k)) := by
    rw [star_sub, star_star, star_star]
  have hm_star : star ((m k : ℝ) : ℂ) = (m k : ℂ) := Complex.conj_ofReal (m k)
  rw [hsub, hm_star, vortexKernel_conj]
  ring

/-- Gluing a forward solution on `[0, ∞)` and a backward solution on `(-∞, 0]` agreeing at `0`
produces a global solution on `ℝ` (`Set.univ`). -/
theorem IsPointVortexSolOn.glue_zero {ι : Type*} [Fintype ι] {m : ι → ℝ}
    {x_pos x_neg : ℝ → ι → ℂ}
    (hpos : IsPointVortexSolOn m (Ici 0) x_pos) (hneg : IsPointVortexSolOn m (Iic 0) x_neg)
    (h0 : x_pos 0 = x_neg 0) :
    IsPointVortexSolOn m univ (fun t ↦ if 0 ≤ t then x_pos t else x_neg t) := by
  let x : ℝ → ι → ℂ := fun t ↦ if 0 ≤ t then x_pos t else x_neg t
  have hx_Ici : EqOn x x_pos (Ici 0) := fun t (ht : 0 ≤ t) ↦ by simp [x, ht]
  have hx_Iic : EqOn x x_neg (Iic 0) := fun t (ht : t ≤ 0) ↦ by
    rcases eq_or_lt_of_le ht with rfl | hlt
    · simp [x, h0]
    · simp [x, not_le.mpr hlt]
  refine isPointVortexSolOn_iff.mpr ⟨fun t _ ↦ ?_, fun t _ j ↦ ?_⟩
  · change Pairwise fun j k ↦ x t j ≠ x t k
    by_cases ht : 0 ≤ t
    · rw [hx_Ici ht]
      exact hpos.pairwise_ne ht
    · have ht' : t ≤ 0 := le_of_not_ge ht
      rw [hx_Iic ht']
      exact hneg.pairwise_ne ht'
  · rcases lt_trichotomy 0 t with hgt | rfl | hlt
    · have hnhds : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds hgt
      have hd := (hpos.hasDerivWithinAt hgt.le j).congr (fun s hs ↦ congr_fun (hx_Ici hs) j)
        (congr_fun (hx_Ici hgt.le) j)
      rw [← hx_Ici hgt.le] at hd
      exact (hd.hasDerivAt hnhds).hasDerivWithinAt
    · have hd_pos : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x 0) j) (Ici 0) 0 := by
        have hd := (hpos.hasDerivWithinAt le_rfl j).congr (fun s hs ↦ congr_fun (hx_Ici hs) j)
          (congr_fun (hx_Ici le_rfl) j)
        rwa [← hx_Ici le_rfl] at hd
      have hd_neg : HasDerivWithinAt (fun s ↦ x s j) (vortexVelocity m (x 0) j) (Iic 0) 0 := by
        have hd := (hneg.hasDerivWithinAt le_rfl j).congr (fun s hs ↦ congr_fun (hx_Iic hs) j)
          (congr_fun (hx_Iic le_rfl) j)
        rwa [← hx_Iic le_rfl] at hd
      have hunion : Iic (0 : ℝ) ∪ Ici 0 = univ := Iic_union_Ici
      simpa only [hunion] using hd_neg.union hd_pos
    · have hnhds : Iic (0 : ℝ) ∈ 𝓝 t := Iic_mem_nhds hlt
      have hd := (hneg.hasDerivWithinAt hlt.le j).congr (fun s hs ↦ congr_fun (hx_Iic hs) j)
        (congr_fun (hx_Iic hlt.le) j)
      rw [← hx_Iic hlt.le] at hd
      exact (hd.hasDerivAt hnhds).hasDerivWithinAt

/-- Global forward existence, uniqueness, and uniform spatial boundedness on `[0, ∞)` under
`OneBigNegativeMass m i₀`. -/
theorem exists_global_forward_and_bounded_of_oneBigNegative {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀)
    {x₀ : ι → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace ι) :
    ∃ x : ℝ → ι → ℂ, x 0 = x₀ ∧ IsPointVortexSolOn m (Ici 0) x ∧
      (∀ y : ℝ → ι → ℂ, y 0 = x₀ → IsPointVortexSolOn m (Ici 0) y → EqOn y x (Ici 0)) ∧
      ∃ B : ℝ, ∀ t ∈ Ici 0, ∀ i : ι, ‖x t i‖ ≤ B := by
  obtain ⟨x, h0, hx, huniq⟩ := exists_global_forward_of_oneBigNegative hm hx₀
  exact ⟨x, h0, hx, huniq, bounded_of_oneBigNegative hm (convex_Ici 0) (le_rfl : (0 : ℝ) ≤ 0) hx⟩

/-- Two-sided global existence, uniqueness, and uniform spatial boundedness on all of `ℝ` under
`OneBigNegativeMass m i₀`. -/
theorem exists_global_and_bounded_of_oneBigNegative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {i₀ : ι} (hm : OneBigNegativeMass m i₀)
    {x₀ : ι → ℂ} (hx₀ : x₀ ∈ vortexConfigSpace ι) :
    ∃ x : ℝ → ι → ℂ, IsPointVortexSolOn m univ x ∧ x 0 = x₀ ∧
      (∀ y : ℝ → ι → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x) ∧
      ∃ B : ℝ, ∀ t : ℝ, ∀ i : ι, ‖x t i‖ ≤ B := by
  have hx₀_star : (fun j ↦ star (x₀ j)) ∈ vortexConfigSpace ι :=
    mem_vortexConfigSpace_iff.mpr fun j k hjk heq ↦
      (mem_vortexConfigSpace_iff.mp hx₀) hjk (star_injective heq)
  obtain ⟨x_pos, hpos0, hpos, _⟩ := exists_global_forward_of_oneBigNegative hm hx₀
  obtain ⟨x_rev, hrev0, hrev, _⟩ := exists_global_forward_of_oneBigNegative hm hx₀_star
  let x_neg : ℝ → ι → ℂ := fun t j ↦ star (x_rev (-t) j)
  have hneg : IsPointVortexSolOn m (Iic 0) x_neg := hrev.conj_neg
  have hneg0 : x_neg 0 = x₀ := by
    ext j
    simp [x_neg, hrev0]
  let x : ℝ → ι → ℂ := fun t ↦ if 0 ≤ t then x_pos t else x_neg t
  have hx : IsPointVortexSolOn m univ x := hpos.glue_zero hneg (hpos0.trans hneg0.symm)
  have hx0 : x 0 = x₀ := by simp [x, hpos0]
  obtain ⟨B, hB⟩ := bounded_of_oneBigNegative hm convex_univ (mem_univ (0 : ℝ)) hx
  refine ⟨x, hx, hx0, fun y hy hy0 ↦ ?_, B, fun t i ↦ hB t (mem_univ t) i⟩
  ext t j
  exact congr_fun (hy.eqOn_of_convex convex_univ hx (mem_univ 0) (hy0.trans hx0.symm) (mem_univ t))
    j

/-- Indexed `Fin n` global existence, uniqueness, and boundedness when `m ⟨0, hn⟩ < 0`, all
remaining masses are positive, and `∑_{j > 0} m j < -m ⟨0, hn⟩`. -/
theorem oneBigNegative_fin {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ)
    (hm₀ : m ⟨0, hn⟩ < 0)
    (hm_pos : ∀ i : Fin n, 0 < i.val → 0 < m i)
    (hm_sum : (∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < j.val), m i) < -m ⟨0, hn⟩)
    (x₀ : Fin n → ℂ) (hx₀ : Pairwise fun i j ↦ x₀ i ≠ x₀ j) :
    ∃ x : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ x ∧ x 0 = x₀ ∧
      (∀ y : ℝ → Fin n → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = x) ∧
      ∃ B : ℝ, ∀ t : ℝ, ∀ i : Fin n, ‖x t i‖ ≤ B := by
  have hm : OneBigNegativeMass m ⟨0, hn⟩ := by
    refine oneBigNegativeMass_iff.mpr ⟨hm₀, fun i hi ↦ ?_, ?_⟩
    · exact hm_pos i (Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0))
    · have hset : Finset.univ.erase (⟨0, hn⟩ : Fin n) =
          Finset.univ.filter (fun j : Fin n ↦ 0 < j.val) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and]
        exact ⟨fun hne ↦ Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0),
          fun hpos heq ↦ by simp [heq] at hpos⟩
      rwa [hset]
  exact exists_global_and_bounded_of_oneBigNegative hm (mem_vortexConfigSpace_iff.mpr hx₀)

end MainTheorems

/-! ### Non-Distinct Initial Positions and Single-Vortex Edge Case -/

section NecessityAndEdgeCases

/-- If two distinct vortices occupy the same initial position `x₀ i = x₀ j`, no point-vortex
solution on any time set `J` containing `0` can start at `x₀`. -/
theorem not_exists_sol_of_colliding_init {ι : Type*} [Fintype ι] (m : ι → ℝ)
    {J : Set ℝ} (h0 : (0 : ℝ) ∈ J) {x₀ : ι → ℂ} {i j : ι} (hij : i ≠ j) (hcoll : x₀ i = x₀ j) :
    ¬ ∃ x : ℝ → ι → ℂ, x 0 = x₀ ∧ IsPointVortexSolOn m J x := by
  rintro ⟨x, rfl, hx⟩
  exact hx.pairwise_ne h0 hij hcoll

/-- Concrete two-vortex witness satisfying `OneBigNegativeMass` (`m = ![-3, 1]`) for which
coincident initial positions `x₀ = ![0, 0]` admit no forward solution on `[0, ∞)`. -/
theorem not_exists_sol_oneBigNegative_colliding_witness :
    OneBigNegativeMass ![-3, (1 : ℝ)] (0 : Fin 2) ∧
      ¬ ∃ x : ℝ → Fin 2 → ℂ, x 0 = ![0, 0] ∧ IsPointVortexSolOn ![-3, 1] (Ici 0) x := by
  refine ⟨?_, ?_⟩
  · refine oneBigNegativeMass_iff.mpr ⟨by norm_num, fun i hi ↦ ?_, ?_⟩
    · fin_cases i
      · exact absurd rfl hi
      · norm_num
    · have her : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
      rw [her]
      norm_num
  · exact not_exists_sol_of_colliding_init ![-3, 1] (le_rfl : (0 : ℝ) ≤ 0) (i := 0) (j := 1)
      (by decide) rfl

/-- Single-vortex (`n = 1`) specialization: any `m : Fin 1 → ℝ` with `m 0 < 0` satisfies
`OneBigNegativeMass m 0` (the positive-mass sum is the empty sum `0 < -m 0`), and every initial
configuration `x₀ : Fin 1 → ℂ` evolves as the unique stationary bounded global solution
`fun _ ↦ x₀`. -/
theorem oneBigNegative_fin_one {m : Fin 1 → ℝ} (hm₀ : m 0 < 0) (x₀ : Fin 1 → ℂ) :
    OneBigNegativeMass m 0 ∧
      (∑ i ∈ Finset.univ.filter (fun j : Fin 1 ↦ 0 < j.val), m i) = 0 ∧
      IsPointVortexSolOn m univ (fun _ : ℝ ↦ x₀) ∧
      (∀ y : ℝ → Fin 1 → ℂ, IsPointVortexSolOn m univ y → y 0 = x₀ → y = fun _ : ℝ ↦ x₀) ∧
      ∀ t : ℝ, ∀ i : Fin 1, ‖(fun _ : ℝ ↦ x₀) t i‖ ≤ ‖x₀ 0‖ := by
  have hfilt : (Finset.univ.filter (fun j : Fin 1 ↦ 0 < j.val)) = ∅ := by decide
  have her : (Finset.univ.erase (0 : Fin 1)) = ∅ := by decide
  have hm : OneBigNegativeMass m 0 := by
    refine oneBigNegativeMass_iff.mpr ⟨hm₀, fun i hi ↦ ?_, ?_⟩
    · exact absurd (Subsingleton.elim i 0) hi
    · rw [her, Finset.sum_empty]
      linarith
  have hsol : IsPointVortexSolOn m univ (fun _ : ℝ ↦ x₀) := by
    refine isPointVortexSolOn_iff.mpr
      ⟨fun _ _ i j hij ↦ absurd (Subsingleton.elim i j) hij, fun t _ j ↦ ?_⟩
    have hvel : vortexVelocity m x₀ j = 0 := by
      rw [vortexVelocity_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Subsingleton.elim k j, sub_self, vortexKernel_zero, smul_zero]
    rw [hvel]
    exact hasDerivWithinAt_const t univ (x₀ j)
  refine ⟨hm, by rw [hfilt, Finset.sum_empty], hsol, fun y hy hy0 ↦ ?_, fun _ i ↦ ?_⟩
  · ext t j
    exact congr_fun (hy.eqOn_of_convex convex_univ hsol (mem_univ 0) hy0 (mem_univ t)) j
  · rw [Subsingleton.elim i 0]

end NecessityAndEdgeCases

end Papers.arxiv_2402_07316

end
