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

public import Papers.arxiv_2402_07316.KernelTaylor
public import Papers.arxiv_2402_07316.MassConditions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort

/-!
# Movement Bounds and Isolated Collision Clusters under No Translation

Formalization of Section 3 of `arXiv:2402.07316` under standard Lean
axioms:

* Subset centers of mass `subsetCenter`, internal momentum cancellation along `IsPointVortexSolOn`,
  and external velocity norm estimates (`hasDerivWithinAt_subsetCenter`,
  `norm_deriv_subsetCenter_le`).
* The quantitative cluster movement bound Lemma 5 (`movement_bound_subset`,
  `movement_bound_subset_Icc`, `movement_bound_subset_symm`), proved by strong induction on
  cluster cardinality using a spatial gap partition, time reversal, and a hitting-time
  continuity contradiction.
* The global movement bound Theorem 6 (`movement_bound`, `movement_bound_symm`).
* Left-hand trajectory limits at a breakdown time (`tendsto_limit_of_isPointVortexSolOn_Ico`), the
  collision equivalence relation (`CollidesAt`, `equivalence_collidesAt`,
  `collidesAt_iff_limit_eq`, `collidesAt_of_liminf_zero`), and the existence of an isolated
  collision cluster (`exists_isolated_collision_cluster`).

## Source correspondence

Compiled source `pointvorticesedited.tex` (`arXiv:2402.07316`):
* Section 3, Lemma 5 (`\label{lem:movementbound}`, L239–268): `subsetCenter`,
  `exists_pairwise_dist_ge_of_dist_center`, `sum_smul_sub_subset_vel_eq_zero`,
  `hasDerivWithinAt_subsetCenter`, `norm_deriv_subsetCenter_le`, `movement_bound_subset`,
  `movement_bound_subset_Icc`, `movement_bound_subset_symm`.
* Section 3, Theorem 6 (`\label{thm:movementbound}`, L271–273): `movement_bound`,
  `movement_bound_symm`.
* Section 3 breakdown & collision-cluster discussion (L276–290):
  `tendsto_limit_of_isPointVortexSolOn_Ico`, `CollidesAt`, `equivalence_collidesAt`,
  `collidesAt_iff_limit_eq`, `collidesAt_of_liminf_zero`, `exists_isolated_collision_cluster`,
  `exists_isolated_collision_cluster_of_forwardExistenceSet_eq`.

## Formalization Notes

* In the proof of Lemma 5 (`pointvorticesedited.tex` L257 and L265), the numerator of the
  pair-distance and split-gap lower bounds writes $\sum_{k \in S} m_k$ without absolute value;
  when $\sum_{k \in S} m_k < 0$, this factor is negative
  (`not_split_lower_bound_pos_without_abs`), and must be $\left|\sum_{k \in S} m_k\right|$ as
  used in `exists_pairwise_dist_ge_of_dist_center` and `movement_bound_subset`. Also, L240
  assumes an ODE solution on `[t₁, t₁ + T)` while L244 states the bound for `s ∈ [t₁, t₁ + T]`;
  `movement_bound_subset` proves `[t₁, t₁ + T)` and `movement_bound_subset_Icc` proves
  `[t₁, t₁ + T]` under closed-interval hypotheses.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Metric Real Set
open scoped Topology

/-! ### Cluster Center of Mass and Internal Momentum Cancellation -/

section SubsetCenter

/-- Center of mass $x_S = (\sum_{i \in S} m_i)^{-1} \sum_{i \in S} m_i x_i$ of a subset `S`
(totalized to `0` when `subsetMass m S = 0`). -/
def subsetCenter {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) : ℂ :=
  (subsetMass m S)⁻¹ • ∑ i ∈ S, m i • x i

/-- Definitional unfolding of `subsetCenter`. -/
theorem subsetCenter_def {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    subsetCenter m x S = (subsetMass m S)⁻¹ • ∑ i ∈ S, m i • x i := by rfl

/-- Evaluation formula for `subsetCenter`. -/
@[simp, grind =]
theorem subsetCenter_apply {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    subsetCenter m x S = (subsetMass m S)⁻¹ • ∑ i ∈ S, m i • x i := by rfl

/-- Centered mass-weighted position sum $\sum_{j \in S} m_j (x_j - x_S) = 0$ whenever
`subsetMass m S ≠ 0`. -/
theorem sum_sub_subsetCenter_eq_zero {ι : Type*} {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι}
    (hmS : subsetMass m S ≠ 0) :
    ∑ j ∈ S, m j • (x j - subsetCenter m x S) = 0 := by
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [← subsetMass_apply m S, subsetCenter_apply, smul_inv_smul₀ hmS, sub_self]

/-- Weighted deviation identity
$(\sum_{j \in S} m_j)(x_i - x_S) = \sum_{j \in S} m_j (x_i - x_j)$ when `subsetMass m S ≠ 0`. -/
theorem subsetMass_smul_sub_subsetCenter {ι : Type*} {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι}
    (hmS : subsetMass m S ≠ 0) (i : ι) :
    subsetMass m S • (x i - subsetCenter m x S) = ∑ j ∈ S, m j • (x i - x j) := by
  calc subsetMass m S • (x i - subsetCenter m x S)
      = (∑ j ∈ S, m j) • x i - (∑ j ∈ S, m j) • subsetCenter m x S := by
        rw [subsetMass_apply, smul_sub]
    _ = ∑ j ∈ S, m j • x i - ∑ j ∈ S, m j • x j := by
        rw [Finset.sum_smul, ← subsetMass_apply m S, subsetCenter_apply, smul_inv_smul₀ hmS]
    _ = ∑ j ∈ S, m j • (x i - x j) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_sub]

/-- Lower bound relating the distance of `x i` from `subsetCenter m x S` to the farthest member of
a nonempty subset `S` with nonzero total mass. -/
theorem exists_pairwise_dist_ge_of_dist_center {ι : Type*} {m : ι → ℝ} {x : ι → ℂ}
    {S : Finset ι} (hS : S.Nonempty) (hmS : subsetMass m S ≠ 0) (i : ι) :
    ∃ j ∈ S, (|subsetMass m S| / ∑ k ∈ S, |m k|) * ‖x i - subsetCenter m x S‖ ≤ ‖x i - x j‖ := by
  obtain ⟨j, hjS, hjmax⟩ := Finset.exists_max_image S (fun k ↦ ‖x i - x k‖) hS
  refine ⟨j, hjS, ?_⟩
  have hsum_pos : 0 < ∑ k ∈ S, |m k| := by
    have hlt : 0 < |subsetMass m S| := abs_pos.mpr hmS
    have hle : |subsetMass m S| ≤ ∑ k ∈ S, |m k| := by
      rw [subsetMass_apply]
      exact Finset.abs_sum_le_sum_abs m S
    exact hlt.trans_le hle
  have hbound : |subsetMass m S| * ‖x i - subsetCenter m x S‖ ≤ (∑ k ∈ S, |m k|) * ‖x i - x j‖ :=
    calc |subsetMass m S| * ‖x i - subsetCenter m x S‖
        = ‖subsetMass m S • (x i - subsetCenter m x S)‖ := by
          rw [norm_smul, Real.norm_eq_abs]
      _ = ‖∑ k ∈ S, m k • (x i - x k)‖ := by rw [subsetMass_smul_sub_subsetCenter hmS i]
      _ ≤ ∑ k ∈ S, ‖m k • (x i - x k)‖ := norm_sum_le _ _
      _ = ∑ k ∈ S, |m k| * ‖x i - x k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k ∈ S, |m k| * ‖x i - x j‖ :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hjmax k hk) (abs_nonneg _)
      _ = (∑ k ∈ S, |m k|) * ‖x i - x j‖ := by rw [← Finset.sum_mul]
  rw [div_mul_eq_mul_div, div_le_iff₀ hsum_pos]
  linarith

/-- Internal momentum cancellation: $\sum_{i \in S} m_i \sum_{k \in S} m_k K(x_i - x_k) = 0$
by skew-symmetry of `vortexKernel`. -/
theorem sum_smul_sub_subset_vel_eq_zero {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    ∑ i ∈ S, m i • ∑ k ∈ S, m k • vortexKernel (x i - x k) = 0 := by
  let A : ℂ := ∑ i ∈ S, m i • ∑ k ∈ S, m k • vortexKernel (x i - x k)
  have hswap : A = -A := by
    calc A
        = ∑ i ∈ S, ∑ k ∈ S, (m i * m k) • vortexKernel (x i - x k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul]
      _ = ∑ k ∈ S, ∑ i ∈ S, (m i * m k) • vortexKernel (x i - x k) := Finset.sum_comm
      _ = ∑ i ∈ S, ∑ k ∈ S, (m k * m i) • vortexKernel (x k - x i) := rfl
      _ = ∑ i ∈ S, ∑ k ∈ S, -((m i * m k) • vortexKernel (x i - x k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [vortexKernel_sub_comm (x k) (x i), smul_neg, mul_comm (m k) (m i)]
      _ = -∑ i ∈ S, ∑ k ∈ S, (m i * m k) • vortexKernel (x i - x k) := by
          simp only [Finset.sum_neg_distrib]
      _ = -A := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [smul_smul]
  have h2 : A + A = 0 := eq_neg_iff_add_eq_zero.mp hswap
  have hmul : (2 : ℂ) * A = 0 := by rw [two_mul]; exact h2
  exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero

/-- Derivative of `subsetCenter m (x ·) S` along any point-vortex solution, with all internal
interactions inside `S` canceling identically. -/
theorem hasDerivWithinAt_subsetCenter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ} (hx : IsPointVortexSolOn m J x)
    (S : Finset ι) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ subsetCenter m (x s) S)
      ((subsetMass m S)⁻¹ • ∑ i ∈ S, m i •
        ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x t i - x t j)) J t := by
  have hsum : HasDerivWithinAt (fun s ↦ ∑ i ∈ S, m i • x s i)
      (∑ i ∈ S, m i • vortexVelocity m (x t) i) J t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ (hx.hasDerivWithinAt ht i).fun_const_smul (m i)
  have hcen : HasDerivWithinAt (fun s ↦ subsetCenter m (x s) S)
      ((subsetMass m S)⁻¹ • ∑ i ∈ S, m i • vortexVelocity m (x t) i) J t :=
    hsum.fun_const_smul (subsetMass m S)⁻¹
  refine hcen.congr_deriv ?_
  congr 1
  have hsplit : ∀ i : ι,
      vortexVelocity m (x t) i =
        (∑ j ∈ S, m j • vortexKernel (x t i - x t j)) +
          ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x t i - x t j) := fun i ↦ by
    rw [vortexVelocity_apply, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
  calc ∑ i ∈ S, m i • vortexVelocity m (x t) i
      = ∑ i ∈ S, m i • ((∑ j ∈ S, m j • vortexKernel (x t i - x t j)) +
          ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x t i - x t j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hsplit i]
    _ = (∑ i ∈ S, m i • ∑ j ∈ S, m j • vortexKernel (x t i - x t j)) +
          ∑ i ∈ S, m i • ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x t i - x t j) := by
          simp only [smul_add, Finset.sum_add_distrib]
    _ = ∑ i ∈ S, m i • ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x t i - x t j) := by
          rw [sum_smul_sub_subset_vel_eq_zero, zero_add]

/-- Norm bound on the external velocity of `subsetCenter` when `S` is `R`-separated from its
complement. -/
theorem norm_deriv_subsetCenter_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {x : ι → ℂ} {S : Finset ι} {R : ℝ} (hR : 0 < R)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, R ≤ ‖x i - x j‖) :
    ‖(subsetMass m S)⁻¹ • ∑ i ∈ S, m i •
        ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j)‖ ≤
      (∑ i ∈ S, |m i|) * (∑ j : ι, |m j|) / (|subsetMass m S| * R) := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  have hsum_in :
      ‖∑ i ∈ S, m i • ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j)‖ ≤
        (∑ i ∈ S, |m i|) * ((∑ j : ι, |m j|) / R) := by
    calc ‖∑ i ∈ S, m i • ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j)‖
        ≤ ∑ i ∈ S, ‖m i • ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j)‖ :=
          norm_sum_le _ _
      _ = ∑ i ∈ S, |m i| * ‖∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ i ∈ S, |m i| * ((∑ j : ι, |m j|) / R) := by
          refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc ‖∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j)‖
              ≤ ∑ j ∈ Finset.univ \ S, ‖m j • vortexKernel (x i - x j)‖ := norm_sum_le _ _
            _ = ∑ j ∈ Finset.univ \ S, |m j| * ‖x i - x j‖⁻¹ := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs, norm_vortexKernel]
            _ ≤ ∑ j ∈ Finset.univ \ S, |m j| * R⁻¹ := by
                refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact inv_anti₀ hR (hsep i hi j (Finset.mem_sdiff.mp hj).2)
            _ = (∑ j ∈ Finset.univ \ S, |m j|) * R⁻¹ := by rw [← Finset.sum_mul]
            _ ≤ (∑ j : ι, |m j|) * R⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg _
            _ = (∑ j : ι, |m j|) / R := by rw [div_eq_mul_inv]
      _ = (∑ i ∈ S, |m i|) * ((∑ j : ι, |m j|) / R) := by rw [← Finset.sum_mul]
  calc |subsetMass m S|⁻¹ *
        ‖∑ i ∈ S, m i • ∑ j ∈ Finset.univ \ S, m j • vortexKernel (x i - x j)‖
      ≤ |subsetMass m S|⁻¹ * ((∑ i ∈ S, |m i|) * ((∑ j : ι, |m j|) / R)) :=
        mul_le_mul_of_nonneg_left hsum_in (by positivity)
    _ = (∑ i ∈ S, |m i|) * (∑ j : ι, |m j|) / (|subsetMass m S| * R) := by ring

end SubsetCenter

/-! ### Quantitative Cluster Movement Bound (Lemma 5 and Theorem 6) -/

section MovementBound

/-- Negating all masses preserves `NoTranslationCondition`. -/
theorem NoTranslationCondition.neg {ι : Type*} {m : ι → ℝ} (hm : NoTranslationCondition m) :
    NoTranslationCondition (-m) := by
  refine noTranslationCondition_iff.mpr fun S hS h0 ↦ (noTranslationCondition_iff.mp hm) S hS ?_
  have hneg : ∑ i ∈ S, (-m) i = -(∑ i ∈ S, m i) := by
    simp only [Pi.neg_apply, Finset.sum_neg_distrib]
  rw [hneg, neg_eq_zero] at h0
  exact h0

/-- Given two elements `i, j ∈ S` at distance at least `D > 0` (`1 < S.card`), there exists a
nonempty partition `S = A ⊔ B` whose cross-cluster pairwise distances are at least
`D / (S.card - 1)`. -/
private lemma exists_partition_dist_ge_of_pair {ι : Type*} [DecidableEq ι] {x : ι → ℂ}
    {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) {D : ℝ} (hD : 0 < D)
    (hdist : D ≤ ‖x i - x j‖) :
    ∃ A B : Finset ι, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A ∪ B = S ∧
      ∀ a ∈ A, ∀ b ∈ B, D / ((S.card : ℝ) - 1) ≤ ‖x a - x b‖ := by
  classical
  let d : ι → ℝ := fun u ↦ ‖x u - x i‖
  let V : Finset ℝ := S.image d
  let l : List ℝ := V.sort (· ≤ ·)
  have hl_nodup : l.Nodup := Finset.sort_nodup V (· ≤ ·)
  have hl_sorted : l.Pairwise (· ≤ ·) := Finset.pairwise_sort V (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ V := Finset.mem_image.mpr ⟨i, hi, by simp [d]⟩
  have hdj_mem : d j ∈ V := Finset.mem_image.mpr ⟨j, hj, rfl⟩
  have h0_l : (0 : ℝ) ∈ l := (Finset.mem_sort (· ≤ ·)).mpr h0_mem
  have hdj_l : d j ∈ l := (Finset.mem_sort (· ≤ ·)).mpr hdj_mem
  have hdj_pos : 0 < d j := hD.trans_le (by simpa [d, norm_sub_rev] using hdist)
  have hV_card_ge : 2 ≤ l.length := by
    have h0_ne : (0 : ℝ) ≠ d j := hdj_pos.ne
    have hsub : ({0, d j} : Finset ℝ) ⊆ V := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> assumption
    have hc : ({0, d j} : Finset ℝ).card = 2 := Finset.card_pair h0_ne
    have hle := Finset.card_le_card hsub
    rw [hc, ← Finset.length_sort (· ≤ ·)] at hle
    exact hle
  have hV_card_le : l.length ≤ S.card := by
    rw [Finset.length_sort]
    exact Finset.card_image_le
  let k : ℕ := l.length
  have hk_pos : 0 < k - 1 := by omega
  let f : ℕ → ℝ := fun q ↦ if h : q < k then l[q] else 0
  have hf_eq : ∀ q (hq : q < k), f q = l[q] := fun q hq ↦ dite_eq_left_of_eq_true (eq_true hq)
  have hl0 : l[0] = 0 := by
    obtain ⟨q, hq, hq0⟩ := List.mem_iff_getElem.mp h0_l
    have h0_le : l[0] ≤ l[q] := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hl_sorted) 0 q (by omega) hq hqp
    have hnn : (0 : ℝ) ≤ l[0] := by
      have hm : l[0] ∈ V := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
      rcases Finset.mem_image.mp hm with ⟨u, _, hdu⟩
      rw [← hdu]
      exact norm_nonneg (x u - x i)
    linarith
  have hlk : D ≤ l[k - 1] := by
    obtain ⟨q, hq, hqd⟩ := List.mem_iff_getElem.mp hdj_l
    have hq_le : l[q] ≤ l[k - 1] := by
      rcases eq_or_lt_of_le (Nat.le_pred_of_lt hq) with hqe | hqlt
      · have hq_eq : q = k - 1 := by dsimp [k]; omega
        subst hq_eq
        exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hl_sorted) q (k - 1) hq (by omega) hqlt
    have hdj_ge : D ≤ d j := by simpa [d, norm_sub_rev] using hdist
    linarith
  have hsum_tel : ∑ p ∈ Finset.range (k - 1), (f (p + 1) - f p) = l[k - 1] - l[0] := by
    rw [Finset.sum_range_sub f (k - 1), hf_eq (k - 1) (by omega), hf_eq 0 (by omega)]
  have hex_gap : ∃ p : ℕ, ∃ hp : p + 1 < k, D / ((k : ℝ) - 1) ≤ l[p + 1] - l[p] := by
    by_contra hno
    push Not at hno
    have hlt_sum : ∑ p ∈ Finset.range (k - 1), (f (p + 1) - f p) <
        ∑ _p ∈ Finset.range (k - 1), (D / ((k : ℝ) - 1)) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk_pos.ne')
        fun p hp ↦ ?_
      have hp_lt : p + 1 < k := by
        have := Finset.mem_range.mp hp
        omega
      rw [hf_eq (p + 1) hp_lt, hf_eq p (by omega)]
      exact hno p hp_lt
    have hsum_const : ∑ _p ∈ Finset.range (k - 1), (D / ((k : ℝ) - 1)) = D := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hV_card_ge
        linarith
      rw [hk_cast, mul_div_cancel₀ D hk1_ne]
    linarith
  obtain ⟨p, hp, hgap⟩ := hex_gap
  have hS_ge : (k : ℝ) - 1 ≤ (S.card : ℝ) - 1 := by
    have : (k : ℝ) ≤ S.card := by exact_mod_cast hV_card_le
    linarith
  have hk1_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hV_card_ge
    linarith
  have hgap_S : D / ((S.card : ℝ) - 1) ≤ l[p + 1] - l[p] := by
    calc D / ((S.card : ℝ) - 1) ≤ D / ((k : ℝ) - 1) :=
          div_le_div_of_nonneg_left hD.le hk1_pos hS_ge
      _ ≤ l[p + 1] - l[p] := hgap
  let A : Finset ι := S.filter fun u ↦ d u ≤ l[p]
  let B : Finset ι := S.filter fun u ↦ l[p + 1] ≤ d u
  have hlt_p : l[p] < l[p + 1] := by
    have := (List.pairwise_iff_getElem.mp hl_sorted) p (p + 1) (by omega) hp (Nat.lt_succ_self p)
    refine lt_of_le_of_ne this fun heq ↦ ?_
    have hp_eq := hl_nodup.getElem_inj_iff.mp heq
    omega
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · have hm : l[p] ∈ V := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    obtain ⟨a, haS, had⟩ := Finset.mem_image.mp hm
    exact ⟨a, Finset.mem_filter.mpr ⟨haS, had.le⟩⟩
  · have hm : l[p + 1] ∈ V := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    obtain ⟨b, hbS, hbd⟩ := Finset.mem_image.mp hm
    exact ⟨b, Finset.mem_filter.mpr ⟨hbS, hbd.ge⟩⟩
  · refine Finset.disjoint_left.mpr fun u huA huB ↦ ?_
    have h1 := (Finset.mem_filter.mp huA).2
    have h2 := (Finset.mem_filter.mp huB).2
    linarith
  · ext u
    simp only [Finset.mem_union, Finset.mem_filter, A, B]
    constructor
    · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
    · intro hu
      have hdu_l : d u ∈ l := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem d hu)
      obtain ⟨q, hq, hqd⟩ := List.mem_iff_getElem.mp hdu_l
      rcases le_or_gt q p with hqp | hqp
      · left
        refine ⟨hu, ?_⟩
        rw [← hqd]
        rcases eq_or_lt_of_le hqp with rfl | hlt
        · exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hl_sorted) q p hq (by omega) hlt
      · right
        refine ⟨hu, ?_⟩
        rw [← hqd]
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hqp) with hqe | hlt
        · subst hqe
          exact le_rfl
        · exact (List.pairwise_iff_getElem.mp hl_sorted) (p + 1) q hp hq hlt
  · intro a ha b hb
    have ha_le : d a ≤ l[p] := (Finset.mem_filter.mp ha).2
    have hb_ge : l[p + 1] ≤ d b := (Finset.mem_filter.mp hb).2
    have hrev : d b - d a ≤ ‖x a - x b‖ := by
      dsimp only [d]
      calc ‖x b - x i‖ - ‖x a - x i‖
          ≤ ‖(x b - x i) - (x a - x i)‖ := norm_sub_norm_le _ _
        _ = ‖x b - x a‖ := by ring_nf
        _ = ‖x a - x b‖ := norm_sub_rev _ _
    linarith

/-- Local subset movement predicate for a subset `S` with constant `C`. -/
private def SubsetMoveBound {ι : Type*} [Fintype ι] (m : ι → ℝ) (S : Finset ι) (C : ℝ) : Prop :=
  ∀ {T : ℝ}, 0 < T → ∀ {t₁ : ℝ} {x : ℝ → ι → ℂ},
    IsPointVortexSolOn m (Ico t₁ (t₁ + T)) x →
    (∀ s ∈ Ico t₁ (t₁ + T), ∀ i ∈ S, ∀ j ∉ S, Real.sqrt T < ‖x s i - x s j‖) →
    ∀ s ∈ Ico t₁ (t₁ + T), ∀ i ∈ S, ‖x s i - x t₁ i‖ < C * Real.sqrt T

/-- Closed-interval bound propagation across a well-separated binary partition `S = A ⊔ B`:
if `A` and `B` satisfy `SubsetMoveBound` with constants `C_A, C_B > 0` and start separated by at
least `(C_A + C_B + 3) √T`, they remain `2 √T` separated on `[0, L)` and every vortex in `S`
moves by at most `(max C_A C_B) √T` over `[0, L]`. -/
private lemma move_bound_Icc_of_split_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {m' : ι → ℝ}
    {S A B : Finset ι} (hAB_union : A ∪ B = S) {C_A C_B : ℝ}
    (hCA_pos : 0 < C_A) (hCB_pos : 0 < C_B)
    (hA_bound : SubsetMoveBound m' A C_A) (hB_bound : SubsetMoveBound m' B C_B)
    {T L : ℝ} (hL_pos : 0 < L) (hLT : L ≤ T) {y : ℝ → ι → ℂ}
    (hy : IsPointVortexSolOn m' (Icc 0 L) y)
    (hsep_ext : ∀ u ∈ Ico 0 L, ∀ i ∈ S, ∀ j ∉ S, Real.sqrt T < ‖y u i - y u j‖)
    (hgap0 : ∀ a ∈ A, ∀ b ∈ B, (C_A + C_B + 3) * Real.sqrt T ≤ ‖y 0 a - y 0 b‖) :
    ∀ i ∈ S, ‖y L i - y 0 i‖ ≤ max C_A C_B * Real.sqrt T := by
  have hT_pos : 0 < T := hL_pos.trans_le hLT
  have hsqrtT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hsep_AB : ∀ u ∈ Ico 0 L, ∀ a ∈ A, ∀ b ∈ B, 2 * Real.sqrt T < ‖y u a - y u b‖ := by
    by_contra hno
    push Not at hno
    obtain ⟨u₀, hu₀, a₀, ha₀, b₀, hb₀, hle₀⟩ := hno
    let F : Set ℝ :=
      ⋃ a ∈ A, ⋃ b ∈ B, {u ∈ Icc 0 u₀ | ‖y u a - y u b‖ ≤ 2 * Real.sqrt T}
    have hIcc_sub : Icc 0 u₀ ⊆ Icc 0 L := Icc_subset_Icc_right hu₀.2.le
    have hF_closed : IsClosed F := by
      refine isClosed_biUnion_finset fun a _ ↦ isClosed_biUnion_finset fun b _ ↦ ?_
      have hcont : ContinuousOn (fun u ↦ ‖y u a - y u b‖) (Icc 0 u₀) :=
        (((hy.continuousOn a).sub (hy.continuousOn b)).norm).mono hIcc_sub
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hF_ne : F.Nonempty := by
      refine ⟨u₀, mem_iUnion₂.mpr ⟨a₀, ha₀, mem_iUnion₂.mpr ⟨b₀, hb₀, ⟨hu₀.1, le_rfl⟩, hle₀⟩⟩⟩
    have hF_bdd : BddBelow F := ⟨0, fun u hu ↦ by
      rcases mem_iUnion₂.mp hu with ⟨_, _, hu'⟩
      rcases mem_iUnion₂.mp hu' with ⟨_, _, hu'', _⟩
      exact hu''.1⟩
    let u_star : ℝ := sInf F
    have hu_mem : u_star ∈ F := hF_closed.csInf_mem hF_ne hF_bdd
    rcases mem_iUnion₂.mp hu_mem with ⟨a₁, ha₁, hu_mem'⟩
    rcases mem_iUnion₂.mp hu_mem' with ⟨b₁, hb₁, hu_Icc, hle_star⟩
    have hu_star_pos : 0 < u_star := by
      refine lt_of_le_of_ne hu_Icc.1 fun h0 ↦ ?_
      have h0_le : ‖y 0 a₁ - y 0 b₁‖ ≤ 2 * Real.sqrt T := by simpa [← h0] using hle_star
      have h0_ge := hgap0 a₁ ha₁ b₁ hb₁
      nlinarith
    have hu_star_lt : u_star < T := hu_Icc.2.trans_lt (hu₀.2.trans_le hLT)
    have hsqrt_le : Real.sqrt u_star ≤ Real.sqrt T := Real.sqrt_le_sqrt hu_star_lt.le
    have hIco_sub : Ico 0 u_star ⊆ Ico 0 L := Ico_subset_Ico_right (hu_Icc.2.trans hu₀.2.le)
    have hsep_before : ∀ u ∈ Ico 0 u_star, ∀ a ∈ A, ∀ b ∈ B, 2 * Real.sqrt T < ‖y u a - y u b‖ := by
      intro u hu a ha b hb
      by_contra hnot
      push Not at hnot
      have hu_F : u ∈ F := mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr
        ⟨b, hb, ⟨hu.1, hu.2.le.trans hu_Icc.2⟩, hnot⟩⟩
      exact (csInf_le hF_bdd hu_F).not_gt hu.2
    have hA_sep : ∀ u ∈ Ico 0 (0 + u_star), ∀ a ∈ A, ∀ j ∉ A,
        Real.sqrt u_star < ‖y u a - y u j‖ := by
      intro u hu a ha j hjA
      rw [zero_add] at hu
      by_cases hjS : j ∈ S
      · have hjB : j ∈ B := by
          rw [← hAB_union, Finset.mem_union] at hjS
          exact hjS.resolve_left hjA
        have hlt := hsep_before u hu a ha j hjB
        linarith
      · exact hsqrt_le.trans_lt
          (hsep_ext u (hIco_sub hu) a (hAB_union ▸ Finset.mem_union_left B ha) j hjS)
    have hB_sep : ∀ u ∈ Ico 0 (0 + u_star), ∀ b ∈ B, ∀ j ∉ B,
        Real.sqrt u_star < ‖y u b - y u j‖ := by
      intro u hu b hb j hjB
      rw [zero_add] at hu
      by_cases hjS : j ∈ S
      · have hjA : j ∈ A := by
          rw [← hAB_union, Finset.mem_union] at hjS
          exact hjS.resolve_right hjB
        have hlt := hsep_before u hu j hjA b hb
        rw [norm_sub_rev] at hlt
        linarith
      · exact hsqrt_le.trans_lt
          (hsep_ext u (hIco_sub hu) b (hAB_union ▸ Finset.mem_union_right A hb) j hjS)
    have hy_0u : IsPointVortexSolOn m' (Ico 0 (0 + u_star)) y := by
      rw [zero_add]
      exact hy.mono (hIco_sub.trans Ico_subset_Icc_self)
    have hA_on : ∀ u ∈ Ico 0 u_star, ‖y u a₁ - y 0 a₁‖ ≤ C_A * Real.sqrt T := fun u hu ↦ by
      have hlt := hA_bound hu_star_pos hy_0u hA_sep u (by rwa [zero_add]) a₁ ha₁
      exact hlt.le.trans (mul_le_mul_of_nonneg_left hsqrt_le hCA_pos.le)
    have hB_on : ∀ u ∈ Ico 0 u_star, ‖y u b₁ - y 0 b₁‖ ≤ C_B * Real.sqrt T := fun u hu ↦ by
      have hlt := hB_bound hu_star_pos hy_0u hB_sep u (by rwa [zero_add]) b₁ hb₁
      exact hlt.le.trans (mul_le_mul_of_nonneg_left hsqrt_le hCB_pos.le)
    have hIcc_star : Icc 0 u_star ⊆ Icc 0 L := Icc_subset_Icc_right (hu_Icc.2.trans hu₀.2.le)
    have hne_bot : (𝓝[Ico 0 u_star] u_star).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hu_star_pos.ne]
      exact ⟨hu_star_pos.le, le_rfl⟩
    have hA_star : ‖y u_star a₁ - y 0 a₁‖ ≤ C_A * Real.sqrt T := by
      have hcont : ContinuousWithinAt (fun u ↦ ‖y u a₁ - y 0 a₁‖) (Ico 0 u_star) u_star :=
        ((((hy.continuousOn a₁).mono hIcc_star).sub continuousOn_const).norm.continuousWithinAt
          ⟨hu_star_pos.le, le_rfl⟩).mono Ico_subset_Icc_self
      exact le_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun u hu ↦ hA_on u hu)
    have hB_star : ‖y u_star b₁ - y 0 b₁‖ ≤ C_B * Real.sqrt T := by
      have hcont : ContinuousWithinAt (fun u ↦ ‖y u b₁ - y 0 b₁‖) (Ico 0 u_star) u_star :=
        ((((hy.continuousOn b₁).mono hIcc_star).sub continuousOn_const).norm.continuousWithinAt
          ⟨hu_star_pos.le, le_rfl⟩).mono Ico_subset_Icc_self
      exact le_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun u hu ↦ hB_on u hu)
    have htri : ‖y 0 a₁ - y 0 b₁‖ ≤
        ‖y 0 a₁ - y u_star a₁‖ + ‖y u_star a₁ - y u_star b₁‖ + ‖y u_star b₁ - y 0 b₁‖ := by
      calc ‖y 0 a₁ - y 0 b₁‖
          = ‖(y 0 a₁ - y u_star a₁) + (y u_star a₁ - y u_star b₁) + (y u_star b₁ - y 0 b₁)‖ := by
            congr 1; ring
        _ ≤ ‖(y 0 a₁ - y u_star a₁) + (y u_star a₁ - y u_star b₁)‖ + ‖y u_star b₁ - y 0 b₁‖ :=
            norm_add_le _ _
        _ ≤ ‖y 0 a₁ - y u_star a₁‖ + ‖y u_star a₁ - y u_star b₁‖ + ‖y u_star b₁ - y 0 b₁‖ := by
            gcongr; exact norm_add_le _ _
    rw [norm_sub_rev (y 0 a₁) (y u_star a₁)] at htri
    have h0_ge := hgap0 a₁ ha₁ b₁ hb₁
    nlinarith
  -- Now apply `hA_bound` and `hB_bound` on `Ico 0 L` and pass to `u → L⁻`.
  have hsqrtL_le : Real.sqrt L ≤ Real.sqrt T := Real.sqrt_le_sqrt hLT
  have hy_Ico : IsPointVortexSolOn m' (Ico 0 (0 + L)) y := by
    rw [zero_add]
    exact hy.mono Ico_subset_Icc_self
  have hA_sep_L : ∀ u ∈ Ico 0 (0 + L), ∀ a ∈ A, ∀ j ∉ A, Real.sqrt L < ‖y u a - y u j‖ := by
    intro u hu a ha j hjA
    rw [zero_add] at hu
    by_cases hjS : j ∈ S
    · have hjB : j ∈ B := by
        rw [← hAB_union, Finset.mem_union] at hjS
        exact hjS.resolve_left hjA
      have hlt := hsep_AB u hu a ha j hjB
      linarith
    · exact hsqrtL_le.trans_lt (hsep_ext u hu a (hAB_union ▸ Finset.mem_union_left B ha) j hjS)
  have hB_sep_L : ∀ u ∈ Ico 0 (0 + L), ∀ b ∈ B, ∀ j ∉ B, Real.sqrt L < ‖y u b - y u j‖ := by
    intro u hu b hb j hjB
    rw [zero_add] at hu
    by_cases hjS : j ∈ S
    · have hjA : j ∈ A := by
        rw [← hAB_union, Finset.mem_union] at hjS
        exact hjS.resolve_right hjB
      have hlt := hsep_AB u hu j hjA b hb
      rw [norm_sub_rev] at hlt
      linarith
    · exact hsqrtL_le.trans_lt (hsep_ext u hu b (hAB_union ▸ Finset.mem_union_right A hb) j hjS)
  intro i hiS
  have hne_bot : (𝓝[Ico 0 L] L).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hL_pos.ne]
    exact ⟨hL_pos.le, le_rfl⟩
  have hcont : ContinuousWithinAt (fun u ↦ ‖y u i - y 0 i‖) (Ico 0 L) L :=
    (((hy.continuousOn i).sub continuousOn_const).norm.continuousWithinAt
      ⟨hL_pos.le, le_rfl⟩).mono Ico_subset_Icc_self
  refine le_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun u hu ↦ ?_)
  rw [← hAB_union, Finset.mem_union] at hiS
  rcases hiS with hiA | hiB
  · have hlt := hA_bound hL_pos hy_Ico hA_sep_L u (by rwa [zero_add]) i hiA
    calc ‖y u i - y 0 i‖ ≤ C_A * Real.sqrt L := hlt.le
      _ ≤ max C_A C_B * Real.sqrt T :=
          mul_le_mul (le_max_left _ _) hsqrtL_le (Real.sqrt_nonneg _)
            (le_max_of_le_left hCA_pos.le)
  · have hlt := hB_bound hL_pos hy_Ico hB_sep_L u (by rwa [zero_add]) i hiB
    calc ‖y u i - y 0 i‖ ≤ C_B * Real.sqrt L := hlt.le
      _ ≤ max C_A C_B * Real.sqrt T :=
          mul_le_mul (le_max_right _ _) hsqrtL_le (Real.sqrt_nonneg _)
            (le_max_of_le_right hCB_pos.le)

/-- Strong-induction worker for Lemma 5, quantified over all `m` satisfying
`NoTranslationCondition m`. -/
private lemma movement_bound_subset_aux :
    ∀ k : ℕ, ∀ {ι : Type*} [Fintype ι] {m : ι → ℝ},
      NoTranslationCondition m → ∀ S : Finset ι, S.card ≤ k →
        ∃ C_S > (0 : ℝ), SubsetMoveBound m S C_S := by
  intro k
  induction k with
  | zero =>
    intro ι _ m hm S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hS
    refine ⟨1, zero_lt_one, fun {_} _ {_} {_} _ _ _ _ i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
  | succ k ih =>
    intro ι _ m hm S hcard
    classical
    rcases le_or_gt S.card 1 with hle1 | hgt1
    · -- Base cases `|S| = 0` or `|S| = 1`.
      rcases Nat.lt_or_eq_of_le hle1 with h0 | h1
      · exact ih hm S (by omega)
      · obtain ⟨i₀, hS_eq⟩ := Finset.card_eq_one.mp h1
        let C_S : ℝ := (∑ j : ι, |m j|) + 1
        have hC_pos : 0 < C_S := by
          have : 0 ≤ ∑ j : ι, |m j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
          linarith
        refine ⟨C_S, hC_pos, fun {T} hT {t₁} {x} hx hsep s hs i hi ↦ ?_⟩
        rw [hS_eq, Finset.mem_singleton] at hi
        subst hi
        have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
        have hvel : ∀ u ∈ Ico t₁ (t₁ + T),
            ‖vortexVelocity m (x u) i‖ ≤ (∑ j : ι, |m j|) / Real.sqrt T := by
          intro u hu
          rw [vortexVelocity_eq_sum_erase]
          calc ‖∑ j ∈ Finset.univ.erase i, m j • vortexKernel (x u i - x u j)‖
              ≤ ∑ j ∈ Finset.univ.erase i, ‖m j • vortexKernel (x u i - x u j)‖ :=
                norm_sum_le _ _
            _ = ∑ j ∈ Finset.univ.erase i, |m j| * ‖x u i - x u j‖⁻¹ := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [norm_smul, Real.norm_eq_abs, norm_vortexKernel]
            _ ≤ ∑ j ∈ Finset.univ.erase i, |m j| * (Real.sqrt T)⁻¹ := by
                refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hj_ne : j ∉ S := by
                  rw [hS_eq, Finset.mem_singleton]
                  exact (Finset.mem_erase.mp hj).1
                have hiS : i ∈ S := by rw [hS_eq]; exact Finset.mem_singleton_self i
                exact inv_anti₀ hsqrt_pos (hsep u hu i hiS j hj_ne).le
            _ = (∑ j ∈ Finset.univ.erase i, |m j|) * (Real.sqrt T)⁻¹ := by rw [← Finset.sum_mul]
            _ ≤ (∑ j : ι, |m j|) * (Real.sqrt T)⁻¹ := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ abs_nonneg _
            _ = (∑ j : ι, |m j|) / Real.sqrt T := by rw [div_eq_mul_inv]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ hx.hasDerivWithinAt hu i) hvel (convex_Ico t₁ (t₁ + T))
          ⟨le_rfl, by linarith⟩ hs
        have hst : ‖s - t₁‖ ≤ T := by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        have hdiv_T : ((∑ j : ι, |m j|) / Real.sqrt T) * T = (∑ j : ι, |m j|) * Real.sqrt T := by
          calc ((∑ j : ι, |m j|) / Real.sqrt T) * T
              = (∑ j : ι, |m j|) * (T / Real.sqrt T) := by ring
            _ = (∑ j : ι, |m j|) * Real.sqrt T := by rw [Real.div_sqrt]
        calc ‖x s i - x t₁ i‖
            ≤ ((∑ j : ι, |m j|) / Real.sqrt T) * ‖s - t₁‖ := hmvt
          _ ≤ ((∑ j : ι, |m j|) / Real.sqrt T) * T :=
              mul_le_mul_of_nonneg_left hst (by positivity)
          _ = (∑ j : ι, |m j|) * Real.sqrt T := hdiv_T
          _ < C_S * Real.sqrt T := by
              dsimp only [C_S]
              nlinarith
    · -- Inductive step `1 < |S|`: gather a common constant `M_sub` for all proper subsets of `S`
      -- and both `m` and `-m`.
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hmS : subsetMass m S ≠ 0 := by
        rw [subsetMass_apply]
        exact (noTranslationCondition_iff.mp hm) S hS_ne
      have hproper_fwd : ∀ A ∈ S.powerset.erase S,
          ∃ C_A > (0 : ℝ), SubsetMoveBound m A C_A := fun A hA ↦ by
        have hsub : A ⊂ S := (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA)).ssubset_of_ne
          (Finset.ne_of_mem_erase hA)
        have hA_le : A.card ≤ k := by have := Finset.card_lt_card hsub; omega
        exact ih hm A hA_le
      have hproper_bwd : ∀ A ∈ S.powerset.erase S,
          ∃ C_A > (0 : ℝ), SubsetMoveBound (-m) A C_A := fun A hA ↦ by
        have hsub : A ⊂ S := (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hA)).ssubset_of_ne
          (Finset.ne_of_mem_erase hA)
        have hA_le : A.card ≤ k := by have := Finset.card_lt_card hsub; omega
        exact ih hm.neg A hA_le
      let C_f : Finset ι → ℝ := fun A ↦
        if hA : A ∈ S.powerset.erase S then Classical.choose (hproper_fwd A hA) else 1
      let C_b : Finset ι → ℝ := fun A ↦
        if hA : A ∈ S.powerset.erase S then Classical.choose (hproper_bwd A hA) else 1
      have hCf_pos : ∀ A ∈ S.powerset.erase S, 0 < C_f A := fun A hA ↦ by
        have heq : C_f A = Classical.choose (hproper_fwd A hA) :=
          dite_eq_left_of_eq_true (eq_true hA)
        rw [heq]
        exact (Classical.choose_spec (hproper_fwd A hA)).1
      have hCb_pos : ∀ A ∈ S.powerset.erase S, 0 < C_b A := fun A hA ↦ by
        have heq : C_b A = Classical.choose (hproper_bwd A hA) :=
          dite_eq_left_of_eq_true (eq_true hA)
        rw [heq]
        exact (Classical.choose_spec (hproper_bwd A hA)).1
      let M_sub : ℝ := 1 + ∑ A ∈ S.powerset.erase S, (C_f A + C_b A)
      have hM_pos : 0 < M_sub := by
        have hsum_nn : 0 ≤ ∑ A ∈ S.powerset.erase S, (C_f A + C_b A) :=
          Finset.sum_nonneg fun A hA ↦ add_nonneg (hCf_pos A hA).le (hCb_pos A hA).le
        dsimp only [M_sub]
        linarith
      have hsub_fwd : ∀ {A : Finset ι}, A ⊂ S → SubsetMoveBound m A M_sub := by
        intro A hA
        have hmem : A ∈ S.powerset.erase S :=
          Finset.mem_erase.mpr ⟨hA.ne, Finset.mem_powerset.mpr hA.subset⟩
        have hspec := Classical.choose_spec (hproper_fwd A hmem)
        have hCf_eq : C_f A = Classical.choose (hproper_fwd A hmem) :=
          dite_eq_left_of_eq_true (eq_true hmem)
        have hle : C_f A ≤ M_sub := by
          have hterm : C_f A ≤ C_f A + C_b A := le_add_of_nonneg_right (hCb_pos A hmem).le
          have hsum_le : C_f A + C_b A ≤ ∑ B ∈ S.powerset.erase S, (C_f B + C_b B) :=
            Finset.single_le_sum (f := fun B ↦ C_f B + C_b B)
              (fun B hB ↦ add_nonneg (hCf_pos B hB).le (hCb_pos B hB).le) hmem
          dsimp only [M_sub]
          linarith
        intro T hT t₁ x hx hsep s hs i hi
        have hlt := hspec.2 hT hx hsep s hs i hi
        rw [← hCf_eq] at hlt
        exact hlt.trans_le (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
      have hsub_bwd : ∀ {A : Finset ι}, A ⊂ S → SubsetMoveBound (-m) A M_sub := by
        intro A hA
        have hmem : A ∈ S.powerset.erase S :=
          Finset.mem_erase.mpr ⟨hA.ne, Finset.mem_powerset.mpr hA.subset⟩
        have hspec := Classical.choose_spec (hproper_bwd A hmem)
        have hCb_eq : C_b A = Classical.choose (hproper_bwd A hmem) :=
          dite_eq_left_of_eq_true (eq_true hmem)
        have hle : C_b A ≤ M_sub := by
          have hterm : C_b A ≤ C_f A + C_b A := le_add_of_nonneg_left (hCf_pos A hmem).le
          have hsum_le : C_f A + C_b A ≤ ∑ B ∈ S.powerset.erase S, (C_f B + C_b B) :=
            Finset.single_le_sum (f := fun B ↦ C_f B + C_b B)
              (fun B hB ↦ add_nonneg (hCf_pos B hB).le (hCb_pos B hB).le) hmem
          dsimp only [M_sub]
          linarith
        intro T hT t₁ x hx hsep s hs i hi
        have hlt := hspec.2 hT hx hsep s hs i hi
        rw [← hCb_eq] at hlt
        exact hlt.trans_le (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
      let C_cm : ℝ := (∑ u ∈ S, |m u|) * (∑ j : ι, |m j|) / |subsetMass m S|
      let ratio : ℝ := |subsetMass m S| / ∑ u ∈ S, |m u|
      have hsum_S_pos : 0 < ∑ u ∈ S, |m u| :=
        (abs_pos.mpr hmS).trans_le (by rw [subsetMass_apply]; exact Finset.abs_sum_le_sum_abs m S)
      have hratio_pos : 0 < ratio := div_pos (abs_pos.mpr hmS) hsum_S_pos
      have hCard1_pos : 0 < (S.card : ℝ) - 1 := by
        have : (1 : ℝ) < S.card := by exact_mod_cast hgt1
        linarith
      let C_S : ℝ := max (M_sub + 1)
        (max (3 * C_cm + 1) (3 * ((S.card : ℝ) - 1) * (2 * M_sub + 3) / ratio + 1))
      have hCS_pos : 0 < C_S := by positivity
      have hM_lt_CS : M_sub < C_S := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hcm_lt : 3 * C_cm < C_S :=
        lt_of_lt_of_le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
      have hsplit_ge : 3 * ((S.card : ℝ) - 1) * (2 * M_sub + 3) / ratio < C_S :=
        lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
      refine ⟨C_S, hCS_pos, fun {T} hT {t₁} {x} hx hsep s hs i hi ↦ ?_⟩
      by_contra hbig
      push Not at hbig
      have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
      have hs_gt : t₁ < s := lt_of_le_of_ne hs.1 fun hst ↦ by
        rw [← hst, sub_self, norm_zero] at hbig
        nlinarith
      -- Bound movement of `subsetCenter m (x ·) S` on `[t₁, t₁ + T)`.
      have hcm_bound : ‖subsetCenter m (x s) S - subsetCenter m (x t₁) S‖ ≤ C_cm * Real.sqrt T := by
        have hvel_cm : ∀ u ∈ Ico t₁ (t₁ + T),
            ‖(subsetMass m S)⁻¹ • ∑ a ∈ S, m a •
              ∑ b ∈ Finset.univ \ S, m b • vortexKernel (x u a - x u b)‖ ≤
              C_cm / Real.sqrt T := by
          intro u hu
          have hle := norm_deriv_subsetCenter_le hsqrt_pos (m := m) (x := x u) (S := S)
            fun a ha b hb ↦ (hsep u hu a ha b hb).le
          calc _ ≤ (∑ a ∈ S, |m a|) * (∑ j : ι, |m j|) / (|subsetMass m S| * Real.sqrt T) := hle
            _ = C_cm / Real.sqrt T := by dsimp [C_cm]; ring
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ hasDerivWithinAt_subsetCenter hx S hu) hvel_cm (convex_Ico t₁ (t₁ + T))
          ⟨le_rfl, by linarith⟩ hs
        have hst : ‖s - t₁‖ ≤ T := by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.1)]
          linarith [hs.2]
        calc ‖subsetCenter m (x s) S - subsetCenter m (x t₁) S‖
            ≤ (C_cm / Real.sqrt T) * ‖s - t₁‖ := hmvt
          _ ≤ (C_cm / Real.sqrt T) * T := by
              refine mul_le_mul_of_nonneg_left hst ?_
              have hCcm_nn : 0 ≤ C_cm := by positivity
              exact div_nonneg hCcm_nn hsqrt_pos.le
          _ = C_cm * (T / Real.sqrt T) := by ring
          _ = C_cm * Real.sqrt T := by rw [Real.div_sqrt]
      have htri_cm :
          (C_S / 3) * Real.sqrt T ≤ ‖x s i - subsetCenter m (x s) S‖ ∨
            (C_S / 3) * Real.sqrt T ≤ ‖x t₁ i - subsetCenter m (x t₁) S‖ := by
        by_contra hboth
        push Not at hboth
        have h1 : ‖x s i - x t₁ i‖ ≤
            ‖x s i - subsetCenter m (x s) S‖ +
              ‖subsetCenter m (x s) S - subsetCenter m (x t₁) S‖ +
              ‖x t₁ i - subsetCenter m (x t₁) S‖ := by
          calc ‖x s i - x t₁ i‖
              = ‖(x s i - subsetCenter m (x s) S) +
                  (subsetCenter m (x s) S - subsetCenter m (x t₁) S) +
                  (subsetCenter m (x t₁) S - x t₁ i)‖ := by congr 1; ring
            _ ≤ ‖(x s i - subsetCenter m (x s) S) +
                  (subsetCenter m (x s) S - subsetCenter m (x t₁) S)‖ +
                  ‖subsetCenter m (x t₁) S - x t₁ i‖ := norm_add_le _ _
            _ ≤ ‖x s i - subsetCenter m (x s) S‖ +
                  ‖subsetCenter m (x s) S - subsetCenter m (x t₁) S‖ +
                  ‖x t₁ i - subsetCenter m (x t₁) S‖ := by
                  rw [norm_sub_rev (subsetCenter m (x t₁) S) (x t₁ i)]
                  gcongr
                  exact norm_add_le _ _
        nlinarith
      have hgap_coeff : (2 * M_sub + 3) * Real.sqrt T ≤
          (ratio * (C_S / 3) * Real.sqrt T) / ((S.card : ℝ) - 1) := by
        rw [le_div_iff₀ hCard1_pos]
        have : ((S.card : ℝ) - 1) * (2 * M_sub + 3) ≤ ratio * (C_S / 3) := by
          have h1 : 3 * ((S.card : ℝ) - 1) * (2 * M_sub + 3) < C_S * ratio :=
            (div_lt_iff₀ hratio_pos).mp hsplit_ge
          linarith
        nlinarith
      -- Split into forward (`τ = t₁`) and backward (`τ = s`) cases.
      let L : ℝ := s - t₁
      have hL_pos : 0 < L := sub_pos.mpr hs_gt
      have hLT : L ≤ T := by linarith [hs.2]
      rcases htri_cm with hs_far | ht1_far
      · -- Backward branch from `τ = s` to `t₁` via `y u = x (s - u)`.
        obtain ⟨j, hj, hpair⟩ := exists_pairwise_dist_ge_of_dist_center hS_ne hmS i
        have hD_le : ratio * (C_S / 3) * Real.sqrt T ≤ ‖x s i - x s j‖ := by
          calc ratio * (C_S / 3) * Real.sqrt T
              ≤ ratio * ‖x s i - subsetCenter m (x s) S‖ := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs_far hratio_pos.le
            _ ≤ ‖x s i - x s j‖ := hpair
        obtain ⟨A, B, hA_ne, hB_ne, hAB_disj, hAB_union, hAB_gap⟩ :=
          exists_partition_dist_ge_of_pair hi hj (by positivity) hD_le
        have hA_sub : A ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hAB_union ▸ Finset.subset_union_left, ?_⟩
          intro heq
          obtain ⟨b, hb⟩ := hB_ne
          have hbS : b ∈ S := hAB_union ▸ Finset.mem_union_right A hb
          rw [← heq] at hbS
          exact Finset.disjoint_left.mp hAB_disj hbS hb
        have hB_sub : B ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hAB_union ▸ Finset.subset_union_right, ?_⟩
          intro heq
          obtain ⟨a, ha⟩ := hA_ne
          have haS : a ∈ S := hAB_union ▸ Finset.mem_union_left B ha
          rw [← heq] at haS
          exact Finset.disjoint_left.mp hAB_disj ha haS
        have hmaps : Icc 0 L ⊆ (fun u ↦ s - u) ⁻¹' Ico t₁ (t₁ + T) := fun u hu ↦
          ⟨by linarith [hu.2], by linarith [hu.1, hs.2]⟩
        let y : ℝ → ι → ℂ := fun u ↦ x (s - u)
        have hy : IsPointVortexSolOn (-m) (Icc 0 L) y := (hx.reverse s).mono hmaps
        have hsep_ext : ∀ u ∈ Ico 0 L, ∀ a ∈ S, ∀ b ∉ S, Real.sqrt T < ‖y u a - y u b‖ :=
          fun u hu a ha b hb ↦ hsep (s - u) (hmaps (Ico_subset_Icc_self hu)) a ha b hb
        have hgap0 : ∀ a ∈ A, ∀ b ∈ B,
            (M_sub + M_sub + 3) * Real.sqrt T ≤ ‖y 0 a - y 0 b‖ := by
          intro a ha b hb
          simpa [y, two_mul] using hgap_coeff.trans (hAB_gap a ha b hb)
        have hres := move_bound_Icc_of_split_gap hAB_union hM_pos hM_pos (hsub_bwd hA_sub)
          (hsub_bwd hB_sub) hL_pos hLT hy hsep_ext hgap0 i hi
        have heq_norm : ‖y L i - y 0 i‖ = ‖x s i - x t₁ i‖ := by
          dsimp only [y, L]
          rw [sub_sub_cancel, sub_zero, norm_sub_rev]
        rw [heq_norm] at hres
        have : C_S * Real.sqrt T ≤ max M_sub M_sub * Real.sqrt T := hbig.trans hres
        rw [max_self] at this
        nlinarith
      · -- Forward branch from `τ = t₁` to `s` via `y u = x (u + t₁)`.
        obtain ⟨j, hj, hpair⟩ := exists_pairwise_dist_ge_of_dist_center hS_ne hmS i
        have hD_le : ratio * (C_S / 3) * Real.sqrt T ≤ ‖x t₁ i - x t₁ j‖ := by
          calc ratio * (C_S / 3) * Real.sqrt T
              ≤ ratio * ‖x t₁ i - subsetCenter m (x t₁) S‖ := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ht1_far hratio_pos.le
            _ ≤ ‖x t₁ i - x t₁ j‖ := hpair
        obtain ⟨A, B, hA_ne, hB_ne, hAB_disj, hAB_union, hAB_gap⟩ :=
          exists_partition_dist_ge_of_pair hi hj (by positivity) hD_le
        have hA_sub : A ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hAB_union ▸ Finset.subset_union_left, ?_⟩
          intro heq
          obtain ⟨b, hb⟩ := hB_ne
          have hbS : b ∈ S := hAB_union ▸ Finset.mem_union_right A hb
          rw [← heq] at hbS
          exact Finset.disjoint_left.mp hAB_disj hbS hb
        have hB_sub : B ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hAB_union ▸ Finset.subset_union_right, ?_⟩
          intro heq
          obtain ⟨a, ha⟩ := hA_ne
          have haS : a ∈ S := hAB_union ▸ Finset.mem_union_left B ha
          rw [← heq] at haS
          exact Finset.disjoint_left.mp hAB_disj ha haS
        have hmaps : Icc 0 L ⊆ (fun u ↦ u + t₁) ⁻¹' Ico t₁ (t₁ + T) := fun u hu ↦
          ⟨by linarith [hu.1], by linarith [hu.2, hs.2]⟩
        let y : ℝ → ι → ℂ := fun u ↦ x (u + t₁)
        have hy : IsPointVortexSolOn m (Icc 0 L) y := (hx.shift t₁).mono hmaps
        have hsep_ext : ∀ u ∈ Ico 0 L, ∀ a ∈ S, ∀ b ∉ S, Real.sqrt T < ‖y u a - y u b‖ :=
          fun u hu a ha b hb ↦ hsep (u + t₁) (hmaps (Ico_subset_Icc_self hu)) a ha b hb
        have hgap0 : ∀ a ∈ A, ∀ b ∈ B,
            (M_sub + M_sub + 3) * Real.sqrt T ≤ ‖y 0 a - y 0 b‖ := by
          intro a ha b hb
          simpa [y, two_mul] using hgap_coeff.trans (hAB_gap a ha b hb)
        have hres := move_bound_Icc_of_split_gap hAB_union hM_pos hM_pos (hsub_fwd hA_sub)
          (hsub_fwd hB_sub) hL_pos hLT hy hsep_ext hgap0 i hi
        have heq_norm : ‖y L i - y 0 i‖ = ‖x s i - x t₁ i‖ := by
          dsimp only [y, L]
          rw [sub_add_cancel, zero_add]
        rw [heq_norm] at hres
        have : C_S * Real.sqrt T ≤ max M_sub M_sub * Real.sqrt T := hbig.trans hres
        rw [max_self] at this
        nlinarith

/-- **Lemma 5**: under `NoTranslationCondition m`, each vortex in
a subset `S` moves by at most $C_S \sqrt{T}$ over `[t₁, t₁ + T)` provided all vortices in `S`
stay separated from `Sᶜ` by more than $\sqrt{T}$. -/
theorem movement_bound_subset {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : NoTranslationCondition m) (S : Finset ι) :
    ∃ C_S > (0 : ℝ), ∀ {T : ℝ}, 0 < T → ∀ {t₁ : ℝ} {x : ℝ → ι → ℂ},
      IsPointVortexSolOn m (Ico t₁ (t₁ + T)) x →
      (∀ s ∈ Ico t₁ (t₁ + T), ∀ i ∈ S, ∀ j ∉ S, Real.sqrt T < ‖x s i - x s j‖) →
      ∀ s ∈ Ico t₁ (t₁ + T), ∀ i ∈ S, ‖x s i - x t₁ i‖ < C_S * Real.sqrt T :=
  movement_bound_subset_aux S.card hm S le_rfl

/-- Closed-interval form of Lemma 5 on `[t₁, t₁ + T]`. -/
theorem movement_bound_subset_Icc {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : NoTranslationCondition m) (S : Finset ι) :
    ∃ C_S > (0 : ℝ), ∀ {T : ℝ}, 0 < T → ∀ {t₁ : ℝ} {x : ℝ → ι → ℂ},
      IsPointVortexSolOn m (Icc t₁ (t₁ + T)) x →
      (∀ s ∈ Icc t₁ (t₁ + T), ∀ i ∈ S, ∀ j ∉ S, Real.sqrt T < ‖x s i - x s j‖) →
      ∀ s ∈ Icc t₁ (t₁ + T), ∀ i ∈ S, ‖x s i - x t₁ i‖ < C_S * Real.sqrt T := by
  obtain ⟨C₀, hC₀_pos, hbound⟩ := movement_bound_subset hm S
  refine ⟨C₀ + 1, by linarith, fun {T} hT {t₁} {x} hx hsep s hs i hi ↦ ?_⟩
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hIco : ∀ u ∈ Ico t₁ (t₁ + T), ‖x u i - x t₁ i‖ ≤ C₀ * Real.sqrt T := fun u hu ↦
    (hbound hT (hx.mono Ico_subset_Icc_self)
      (fun v hv a ha b hb ↦ hsep v (Ico_subset_Icc_self hv) a ha b hb) u hu i hi).le
  have hne_bot : (𝓝[Ico t₁ (t₁ + T)] (t₁ + T)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (by linarith)]
    exact ⟨by linarith, le_rfl⟩
  have hcont : ContinuousWithinAt (fun u ↦ ‖x u i - x t₁ i‖) (Ico t₁ (t₁ + T)) (t₁ + T) :=
    (((hx.continuousOn i).sub continuousOn_const).norm.continuousWithinAt
      ⟨by linarith, le_rfl⟩).mono Ico_subset_Icc_self
  have hle_all : ‖x s i - x t₁ i‖ ≤ C₀ * Real.sqrt T := by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact le_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun u hu ↦ hIco u hu)
    · exact hIco s ⟨hs.1, hlt⟩
  nlinarith

/-- Symmetric two-time oscillation bound from Lemma 5 on `[t₁, t₁ + T)`. -/
theorem movement_bound_subset_symm {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : NoTranslationCondition m) (S : Finset ι) :
    ∃ C_S > (0 : ℝ), ∀ {T : ℝ}, 0 < T → ∀ {t₁ : ℝ} {x : ℝ → ι → ℂ},
      IsPointVortexSolOn m (Ico t₁ (t₁ + T)) x →
      (∀ s ∈ Ico t₁ (t₁ + T), ∀ i ∈ S, ∀ j ∉ S, Real.sqrt T < ‖x s i - x s j‖) →
      ∀ s₁ ∈ Ico t₁ (t₁ + T), ∀ s₂ ∈ Ico t₁ (t₁ + T), ∀ i ∈ S,
        ‖x s₁ i - x s₂ i‖ < 2 * C_S * Real.sqrt T := by
  obtain ⟨C_S, hC_pos, hbound⟩ := movement_bound_subset hm S
  refine ⟨C_S, hC_pos, fun {T} hT {t₁} {x} hx hsep s₁ hs₁ s₂ hs₂ i hi ↦ ?_⟩
  have h1 := hbound hT hx hsep s₁ hs₁ i hi
  have h2 := hbound hT hx hsep s₂ hs₂ i hi
  calc ‖x s₁ i - x s₂ i‖
      = ‖(x s₁ i - x t₁ i) - (x s₂ i - x t₁ i)‖ := by congr 1; ring
    _ ≤ ‖x s₁ i - x t₁ i‖ + ‖x s₂ i - x t₁ i‖ := norm_sub_le _ _
    _ < C_S * Real.sqrt T + C_S * Real.sqrt T := add_lt_add h1 h2
    _ = 2 * C_S * Real.sqrt T := by ring

/-- **Theorem 6**: under `NoTranslationCondition m`, there exists a
constant `C > 0` depending only on `m` such that every solution on `[t₁, t₁ + T)` satisfies
$\|x_i(s) - x_i(t_1)\| < C \sqrt{T}$ for all `s ∈ [t₁, t₁ + T)` and `i : ι`. -/
theorem movement_bound {ι : Type*} [Fintype ι] {m : ι → ℝ} (hm : NoTranslationCondition m) :
    ∃ C > (0 : ℝ), ∀ {T : ℝ}, 0 < T → ∀ {t₁ : ℝ} {x : ℝ → ι → ℂ},
      IsPointVortexSolOn m (Ico t₁ (t₁ + T)) x →
      ∀ s ∈ Ico t₁ (t₁ + T), ∀ i : ι, ‖x s i - x t₁ i‖ < C * Real.sqrt T := by
  obtain ⟨C, hC_pos, hbound⟩ := movement_bound_subset hm Finset.univ
  refine ⟨C, hC_pos, fun {T} hT {t₁} {x} hx s hs i ↦ ?_⟩
  exact hbound hT hx (fun _ _ _ _ j hj ↦ False.elim (hj (Finset.mem_univ j))) s hs i
    (Finset.mem_univ i)

/-- Symmetric Cauchy bound from Theorem 6 on `[t₁, T)`: any two positions at times `s₁, s₂`
differ by less than $2 C \sqrt{T - t_1}$. -/
theorem movement_bound_symm {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : NoTranslationCondition m) :
    ∃ C > (0 : ℝ), ∀ {t₁ T : ℝ} {x : ℝ → ι → ℂ},
      IsPointVortexSolOn m (Ico t₁ T) x →
      ∀ s₁ ∈ Ico t₁ T, ∀ s₂ ∈ Ico t₁ T, ∀ i : ι,
        ‖x s₁ i - x s₂ i‖ < 2 * C * Real.sqrt (T - t₁) := by
  obtain ⟨C, hC_pos, hbound⟩ := movement_bound hm
  refine ⟨C, hC_pos, fun {t₁} {T} {x} hx s₁ hs₁ s₂ hs₂ i ↦ ?_⟩
  have hT_pos : 0 < T - t₁ := sub_pos.mpr (hs₁.1.trans_lt hs₁.2)
  have heq : Ico t₁ (t₁ + (T - t₁)) = Ico t₁ T := by rw [add_sub_cancel]
  have hx' : IsPointVortexSolOn m (Ico t₁ (t₁ + (T - t₁))) x := heq ▸ hx
  have h1 := hbound hT_pos hx' s₁ (heq ▸ hs₁) i
  have h2 := hbound hT_pos hx' s₂ (heq ▸ hs₂) i
  calc ‖x s₁ i - x s₂ i‖
      = ‖(x s₁ i - x t₁ i) - (x s₂ i - x t₁ i)‖ := by congr 1; ring
    _ ≤ ‖x s₁ i - x t₁ i‖ + ‖x s₂ i - x t₁ i‖ := norm_sub_le _ _
    _ < C * Real.sqrt (T - t₁) + C * Real.sqrt (T - t₁) := add_lt_add h1 h2
    _ = 2 * C * Real.sqrt (T - t₁) := by ring

/-- **Necessity of the absolute value in L257 / L265 of Lemma 5**: for the two-vortex system
`m = ![-2, 1]` satisfying `NoTranslationCondition m`, the subset `S = Finset.univ` has negative
total mass `∑ k ∈ S, m k = -1`, so the un-absoluted split-gap expression
`(∑ k ∈ S, m k) / (∑ k ∈ S, |m k|) * (C_S / (3 * (S.card - 1))) * √T` is strictly negative for
any `C_S > 0` and `T > 0`, whereas `|∑ k ∈ S, m k| / (∑ k ∈ S, |m k|) > 0`. -/
theorem not_split_lower_bound_pos_without_abs :
    let m : Fin 2 → ℝ := ![-2, 1]
    let S : Finset (Fin 2) := Finset.univ
    NoTranslationCondition m ∧
      (0 : ℝ) < |∑ k ∈ S, m k| / (∑ k ∈ S, |m k|) ∧
      ∀ C_S T : ℝ, 0 < C_S → 0 < T →
        (∑ k ∈ S, m k) / (∑ k ∈ S, |m k|) * (C_S / (3 * ((S.card : ℝ) - 1))) *
          Real.sqrt T < 0 := by
  intro m S
  have hm : NoTranslationCondition m := by
    refine noTranslationCondition_iff.mpr fun A hA ↦ ?_
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
    · have hEq : A = Finset.univ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hEq, Fin.sum_univ_two]; norm_num [m]
    · have hEq : A = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hEq, Finset.sum_singleton]; norm_num [m]
    · have hEq : A = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hEq, Finset.sum_singleton]; norm_num [m]
    · obtain ⟨i, hi⟩ := hA; fin_cases i <;> contradiction
  have hsum : ∑ k ∈ S, m k = -1 := by
    rw [Fin.sum_univ_two]; norm_num [m]
  have habs : ∑ k ∈ S, |m k| = 3 := by
    rw [Fin.sum_univ_two]; norm_num [m]
  have hcard : S.card = 2 := by decide
  refine ⟨hm, ?_, fun C_S T hCS hT ↦ ?_⟩
  · rw [hsum, habs]; norm_num
  · rw [hsum, habs, hcard]
    have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
    have hpos : 0 < (C_S / (3 * ((2 : ℝ) - 1))) * Real.sqrt T := by positivity
    nlinarith

end MovementBound

/-! ### Left-Hand Limits, Collision Equivalence, and Isolated Collision Clusters -/

section CollisionClusters

/-- Under `NoTranslationCondition m`, every vortex trajectory of a solution on `[0, T)` (`0 < T`)
converges to a finite limiting position `x_lim i : ℂ` as `t → T⁻`. -/
theorem tendsto_limit_of_isPointVortexSolOn_Ico {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : NoTranslationCondition m) {T : ℝ} (hT : 0 < T) {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ico 0 T) x) :
    ∃ x_lim : ι → ℂ, ∀ i : ι, Tendsto (fun t ↦ x t i) (𝓝[<] T) (𝓝 (x_lim i)) := by
  obtain ⟨C, hC_pos, hsymm⟩ := movement_bound_symm hm
  have hcauchy : ∀ i : ι, Cauchy (Filter.map (fun t ↦ x t i) (𝓝[<] T)) := by
    intro i
    rw [Metric.cauchy_iff]
    refine ⟨Filter.NeBot.map inferInstance _, fun ε hε ↦ ?_⟩
    let r : ℝ := min (T / 2) ((ε / (4 * C)) ^ 2)
    have hr_pos : 0 < r := lt_min (by positivity) (sq_pos_of_pos (by positivity))
    let t₁ : ℝ := T - r
    have ht₁_nn : 0 ≤ t₁ := by
      have : r ≤ T / 2 := min_le_left _ _
      dsimp [t₁]
      linarith
    have ht₁_lt : t₁ < T := by
      dsimp [t₁]
      linarith
    have hmem : Ico t₁ T ∈ 𝓝[<] T := Ico_mem_nhdsLT ht₁_lt
    refine ⟨(fun t ↦ x t i) '' Ico t₁ T, Filter.image_mem_map hmem, ?_⟩
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩
    have hx_sub : IsPointVortexSolOn m (Ico t₁ T) x := hx.mono (Ico_subset_Ico_left ht₁_nn)
    have hlt := hsymm hx_sub s₁ hs₁ s₂ hs₂ i
    have hr_le : r ≤ (ε / (4 * C)) ^ 2 := min_le_right _ _
    have hsqrt_le : Real.sqrt (T - t₁) ≤ ε / (4 * C) := by
      have heq : T - t₁ = r := by dsimp [t₁]; ring
      rw [heq]
      exact (Real.sqrt_le_sqrt hr_le).trans_eq (Real.sqrt_sq (by positivity))
    have hhalf : 2 * C * (ε / (4 * C)) = ε / 2 := by
      have hC_ne : C ≠ 0 := hC_pos.ne'
      calc 2 * C * (ε / (4 * C)) = (C / C) * (ε / 2) := by ring
        _ = 1 * (ε / 2) := by rw [div_self hC_ne]
        _ = ε / 2 := one_mul _
    calc dist (x s₁ i) (x s₂ i) = ‖x s₁ i - x s₂ i‖ := dist_eq_norm _ _
      _ < 2 * C * Real.sqrt (T - t₁) := hlt
      _ ≤ 2 * C * (ε / (4 * C)) := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      _ = ε / 2 := hhalf
      _ < ε := half_lt_self hε
  have hlim : ∀ i : ι, ∃ z : ℂ, Tendsto (fun t ↦ x t i) (𝓝[<] T) (𝓝 z) := fun i ↦
    CompleteSpace.complete (hcauchy i)
  exact ⟨fun i ↦ Classical.choose (hlim i), fun i ↦ Classical.choose_spec (hlim i)⟩

/-- Two vortices `i` and `j` **collide at time `T`** along trajectory `x` if
$\lim_{t \to T^-} (x_i(t) - x_j(t)) = 0$. -/
def CollidesAt {ι : Type*} (x : ℝ → ι → ℂ) (T : ℝ) (i j : ι) : Prop :=
  Tendsto (fun t ↦ x t i - x t j) (𝓝[<] T) (𝓝 0)

/-- Definitional unfolding of `CollidesAt`. -/
theorem collidesAt_def {ι : Type*} (x : ℝ → ι → ℂ) (T : ℝ) (i j : ι) :
    CollidesAt x T i j = Tendsto (fun t ↦ x t i - x t j) (𝓝[<] T) (𝓝 0) := by rfl

/-- Characterization of `CollidesAt`. -/
@[simp, grind =]
theorem collidesAt_iff {ι : Type*} {x : ℝ → ι → ℂ} {T : ℝ} {i j : ι} :
    CollidesAt x T i j ↔ Tendsto (fun t ↦ x t i - x t j) (𝓝[<] T) (𝓝 0) := by rfl

/-- `CollidesAt x T` is an equivalence relation on vortex indices. -/
theorem equivalence_collidesAt {ι : Type*} (x : ℝ → ι → ℂ) (T : ℝ) :
    Equivalence (CollidesAt x T) where
  refl i := by
    simp only [collidesAt_iff, sub_self]
    exact tendsto_const_nhds
  symm h := by
    rw [collidesAt_iff] at h ⊢
    simpa only [neg_sub, neg_zero] using h.neg
  trans h₁ h₂ := by
    rw [collidesAt_iff] at h₁ h₂ ⊢
    simpa only [sub_add_sub_cancel, add_zero] using h₁.add h₂

/-- Given left-hand limits `x_lim` at `T`, two vortices collide at `T` if and only if their
limiting positions coincide. -/
theorem collidesAt_iff_limit_eq {ι : Type*} {x : ℝ → ι → ℂ} {T : ℝ} {x_lim : ι → ℂ}
    (hx_lim : ∀ i : ι, Tendsto (fun t ↦ x t i) (𝓝[<] T) (𝓝 (x_lim i))) (i j : ι) :
    CollidesAt x T i j ↔ x_lim i = x_lim j := by
  rw [collidesAt_iff]
  have hsub : Tendsto (fun t ↦ x t i - x t j) (𝓝[<] T) (𝓝 (x_lim i - x_lim j)) :=
    (hx_lim i).sub (hx_lim j)
  constructor
  · intro h
    exact sub_eq_zero.mp (tendsto_nhds_unique hsub h)
  · intro h
    rwa [h, sub_self] at hsub

/-- Under `NoTranslationCondition m`, if $\liminf_{t \to T^-} \|x_i(t) - x_j(t)\| = 0$, then `i`
and `j` collide at `T` ($\lim_{t \to T^-} (x_i(t) - x_j(t)) = 0$). -/
theorem collidesAt_of_liminf_zero {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : NoTranslationCondition m) {T : ℝ} (hT : 0 < T) {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ico 0 T) x) {i j : ι}
    (hliminf : ∀ ε > (0 : ℝ), ∀ t₀ < T, ∃ t ∈ Ico t₀ T, ‖x t i - x t j‖ < ε) :
    CollidesAt x T i j := by
  obtain ⟨x_lim, hx_lim⟩ := tendsto_limit_of_isPointVortexSolOn_Ico hm hT hx
  refine (collidesAt_iff_limit_eq hx_lim i j).mpr ?_
  have hdist_tend : Tendsto (fun t ↦ ‖x t i - x t j‖) (𝓝[<] T) (𝓝 ‖x_lim i - x_lim j‖) :=
    ((hx_lim i).sub (hx_lim j)).norm
  by_contra hne
  have hpos : 0 < ‖x_lim i - x_lim j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hev : ∀ᶠ t in 𝓝[<] T, ‖x_lim i - x_lim j‖ / 2 < ‖x t i - x t j‖ :=
    hdist_tend (Ioi_mem_nhds (half_lt_self hpos))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  let t₀ : ℝ := T - r / 2
  have ht₀_lt : t₀ < T := by dsimp [t₀]; linarith
  obtain ⟨t, ht_Ico, ht_lt⟩ := hliminf (‖x_lim i - x_lim j‖ / 2) (half_pos hpos) t₀ ht₀_lt
  have ht_dist : dist t T < r := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_Ico.2), neg_sub]
    dsimp [t₀] at ht_Ico
    linarith [ht_Ico.1]
  have hgt : ‖x_lim i - x_lim j‖ / 2 < ‖x t i - x t j‖ := hr ⟨ht_dist, ht_Ico.2⟩
  linarith

/-- Existence of an isolated collision cluster `S` (`2 ≤ S.card`) with scale separation `R > 0`
on `[T - δ, T)` given a collision breakdown condition as `t → T⁻`. -/
theorem exists_isolated_collision_cluster_of_liminf {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : NoTranslationCondition m) {T : ℝ} (hT : 0 < T) {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ico 0 T) x)
    (hcoll : ∀ ε > (0 : ℝ), ∀ t₀ < T, ∃ t ∈ Ico t₀ T, ∃ j k : ι, j ≠ k ∧ ‖x t j - x t k‖ < ε) :
    ∃ (x_lim : ι → ℂ) (S : Finset ι) (R δ : ℝ),
      2 ≤ S.card ∧ 0 < R ∧ δ ∈ Ioo 0 T ∧
      (∀ i : ι, Tendsto (fun t ↦ x t i) (𝓝[<] T) (𝓝 (x_lim i))) ∧
      (∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∈ S, ‖x t a - x t b‖ ≤ R / 100) ∧
      (∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∉ S, R ≤ ‖x t a - x t b‖) ∧
      (∀ a ∈ S, ∀ b ∈ S, CollidesAt x T a b ∧ x_lim a = x_lim b) := by
  classical
  obtain ⟨x_lim, hx_lim⟩ := tendsto_limit_of_isPointVortexSolOn_Ico hm hT hx
  have hex_pair : ∃ i₀ j₀ : ι, i₀ ≠ j₀ ∧ x_lim i₀ = x_lim j₀ := by
    by_contra hno
    push Not at hno
    by_cases hcard : Fintype.card ι < 2
    · obtain ⟨_, _, j, k, hjk, _⟩ := hcoll 1 zero_lt_one 0 hT
      have h2 : 2 ≤ Fintype.card ι :=
        Fintype.one_lt_card_iff.mpr ⟨j, k, hjk⟩
      omega
    · have h2 : 2 ≤ Fintype.card ι := Nat.le_of_not_lt hcard
      obtain ⟨j₁, k₁, hj₁k₁⟩ := Fintype.one_lt_card_iff.mp h2
      let P : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
      have hP_ne : P.Nonempty := ⟨(j₁, k₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₁k₁⟩⟩
      let d_min : ℝ := P.inf' hP_ne fun p ↦ ‖x_lim p.1 - x_lim p.2‖
      have hd_pos : 0 < d_min := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (hno p.1 p.2 (Finset.mem_filter.mp hp).2))
      have hpi : Tendsto x (𝓝[<] T) (𝓝 x_lim) := tendsto_pi_nhds.mpr hx_lim
      have hev : ∀ᶠ t in 𝓝[<] T, dist (x t) x_lim < d_min / 3 :=
        hpi (Metric.ball_mem_nhds x_lim (by positivity))
      rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
      obtain ⟨r, hr_pos, hr⟩ := hev
      let t₀ : ℝ := T - r / 2
      have ht₀_lt : t₀ < T := by dsimp [t₀]; linarith
      obtain ⟨t, ht_Ico, j, k, hjk, hlt⟩ := hcoll (d_min / 3) (by positivity) t₀ ht₀_lt
      have ht_dist : dist t T < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_Ico.2), neg_sub]
        dsimp [t₀] at ht_Ico
        linarith [ht_Ico.1]
      have hx_close : dist (x t) x_lim < d_min / 3 := hr ⟨ht_dist, ht_Ico.2⟩
      have hj_close : ‖x t j - x_lim j‖ < d_min / 3 :=
        (norm_le_pi_norm (x t - x_lim) j).trans_lt (by simpa [dist_eq_norm] using hx_close)
      have hk_close : ‖x t k - x_lim k‖ < d_min / 3 :=
        (norm_le_pi_norm (x t - x_lim) k).trans_lt (by simpa [dist_eq_norm] using hx_close)
      have hd_le : d_min ≤ ‖x_lim j - x_lim k‖ :=
        Finset.inf'_le (fun p : ι × ι ↦ ‖x_lim p.1 - x_lim p.2‖)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (j, k), hjk⟩)
      have htri : ‖x_lim j - x_lim k‖ ≤
          ‖x_lim j - x t j‖ + ‖x t j - x t k‖ + ‖x t k - x_lim k‖ := by
        calc ‖x_lim j - x_lim k‖
            = ‖(x_lim j - x t j) + (x t j - x t k) + (x t k - x_lim k)‖ := by congr 1; ring
          _ ≤ ‖(x_lim j - x t j) + (x t j - x t k)‖ + ‖x t k - x_lim k‖ := norm_add_le _ _
          _ ≤ ‖x_lim j - x t j‖ + ‖x t j - x t k‖ + ‖x t k - x_lim k‖ := by
              gcongr; exact norm_add_le _ _
      rw [norm_sub_rev (x_lim j) (x t j)] at htri
      linarith
  obtain ⟨i₀, j₀, hij₀, hlim₀⟩ := hex_pair
  let S : Finset ι := Finset.univ.filter fun k ↦ x_lim k = x_lim i₀
  have hi₀_S : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hj₀_S : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlim₀.symm⟩
  have hS_card : 2 ≤ S.card := by
    have hsub : ({i₀, j₀} : Finset ι) ⊆ S := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> assumption
    calc 2 = ({i₀, j₀} : Finset ι).card := (Finset.card_pair hij₀).symm
      _ ≤ S.card := Finset.card_le_card hsub
  let Out : Finset ι := Finset.univ \ S
  let R : ℝ := if hOut : Out.Nonempty then
    (Out.inf' hOut fun b ↦ ‖x_lim i₀ - x_lim b‖) / 2 else 1
  have hR_pos : 0 < R := by
    dsimp only [R]
    split_ifs with hOut
    · refine half_pos ?_
      rw [Finset.lt_inf'_iff]
      intro b hb
      have hb_not : b ∉ S := (Finset.mem_sdiff.mp hb).2
      have hne : x_lim i₀ ≠ x_lim b := fun heq ↦
        hb_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩)
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    · exact zero_lt_one
  have hpi : Tendsto x (𝓝[<] T) (𝓝 x_lim) := tendsto_pi_nhds.mpr hx_lim
  have hev : ∀ᶠ t in 𝓝[<] T, dist (x t) x_lim < R / 200 :=
    hpi (Metric.ball_mem_nhds x_lim (by positivity))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨r, hr_pos, hr⟩ := hev
  let δ : ℝ := min (T / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt : δ < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have hclose : ∀ t ∈ Ico (T - δ) T, ∀ k : ι, ‖x t k - x_lim k‖ ≤ R / 200 := by
    intro t ht k
    have ht_dist : dist t T < r := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2), neg_sub]
      have hδr : δ ≤ r / 2 := min_le_right _ _
      linarith [ht.1]
    have hx_close : dist (x t) x_lim < R / 200 := hr ⟨ht_dist, ht.2⟩
    exact (norm_le_pi_norm (x t - x_lim) k).trans (by simpa [dist_eq_norm] using hx_close.le)
  refine ⟨x_lim, S, R, δ, hS_card, hR_pos, ⟨hδ_pos, hδ_lt⟩, hx_lim, ?_, ?_, ?_⟩
  · intro t ht a ha b hb
    have ha_eq : x_lim a = x_lim i₀ := (Finset.mem_filter.mp ha).2
    have hb_eq : x_lim b = x_lim i₀ := (Finset.mem_filter.mp hb).2
    have ha_cl := hclose t ht a
    have hb_cl := hclose t ht b
    calc ‖x t a - x t b‖
        = ‖(x t a - x_lim a) - (x t b - x_lim b)‖ := by rw [ha_eq, hb_eq]; ring_nf
      _ ≤ ‖x t a - x_lim a‖ + ‖x t b - x_lim b‖ := norm_sub_le _ _
      _ ≤ R / 200 + R / 200 := add_le_add ha_cl hb_cl
      _ = R / 100 := by ring
  · intro t ht a ha b hb
    have ha_eq : x_lim a = x_lim i₀ := (Finset.mem_filter.mp ha).2
    have hb_Out : b ∈ Out := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩
    have hOut_ne : Out.Nonempty := ⟨b, hb_Out⟩
    have hR_eq : R = (Out.inf' hOut_ne fun u ↦ ‖x_lim i₀ - x_lim u‖) / 2 :=
      dite_eq_left_of_eq_true (eq_true hOut_ne)
    have h2R_le : 2 * R ≤ ‖x_lim a - x_lim b‖ := by
      rw [ha_eq, hR_eq]
      have hinf := Finset.inf'_le (fun u : ι ↦ ‖x_lim i₀ - x_lim u‖) hb_Out
      linarith
    have ha_cl := hclose t ht a
    have hb_cl := hclose t ht b
    have htri : ‖x_lim a - x_lim b‖ ≤
        ‖x_lim a - x t a‖ + ‖x t a - x t b‖ + ‖x t b - x_lim b‖ := by
      calc ‖x_lim a - x_lim b‖
          = ‖(x_lim a - x t a) + (x t a - x t b) + (x t b - x_lim b)‖ := by congr 1; ring
        _ ≤ ‖(x_lim a - x t a) + (x t a - x t b)‖ + ‖x t b - x_lim b‖ := norm_add_le _ _
        _ ≤ ‖x_lim a - x t a‖ + ‖x t a - x t b‖ + ‖x t b - x_lim b‖ := by
            gcongr; exact norm_add_le _ _
    rw [norm_sub_rev (x_lim a) (x t a)] at htri
    linarith
  · intro a ha b hb
    have ha_eq : x_lim a = x_lim i₀ := (Finset.mem_filter.mp ha).2
    have hb_eq : x_lim b = x_lim i₀ := (Finset.mem_filter.mp hb).2
    have heq : x_lim a = x_lim b := ha_eq.trans hb_eq.symm
    exact ⟨(collidesAt_iff_limit_eq hx_lim a b).mpr heq, heq⟩

/-- **Isolated collision-cluster decomposition** (end of Section 3, L276–290): if a
point-vortex solution `x` on `[0, T)` (`0 < T`) under `NoTranslationCondition m` cannot be
extended past `T`, there exist limiting positions `x_lim`, a colliding cluster `S` (`2 ≤ S.card`),
a separation scale `R > 0`, and `δ ∈ (0, T)` such that on `[T - δ, T)`, all pairs in `S` have
distance `≤ R / 100`, all pairs between `S` and `Sᶜ` have distance `≥ R`, and every pair in `S`
collides at `T`. -/
theorem exists_isolated_collision_cluster {ι : Type*} [Fintype ι] {m : ι → ℝ}
    (hm : NoTranslationCondition m) {T : ℝ} (hT : 0 < T) {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ico 0 T) x)
    (hmax : ∀ T' > T, ¬ ∃ y : ℝ → ι → ℂ, IsPointVortexSolOn m (Ico 0 T') y ∧ EqOn x y (Ico 0 T)) :
    ∃ (x_lim : ι → ℂ) (S : Finset ι) (R δ : ℝ),
      2 ≤ S.card ∧ 0 < R ∧ δ ∈ Ioo 0 T ∧
      (∀ i : ι, Tendsto (fun t ↦ x t i) (𝓝[<] T) (𝓝 (x_lim i))) ∧
      (∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∈ S, ‖x t a - x t b‖ ≤ R / 100) ∧
      (∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∉ S, R ≤ ‖x t a - x t b‖) ∧
      (∀ a ∈ S, ∀ b ∈ S, CollidesAt x T a b ∧ x_lim a = x_lim b) :=
  exists_isolated_collision_cluster_of_liminf hm hT hx
    (exists_collision_of_not_extendable hT hx hmax)

/-- **Isolated collision-cluster decomposition** stated via `ODE.forwardExistenceSet`. -/
theorem exists_isolated_collision_cluster_of_forwardExistenceSet_eq {ι : Type*} [Fintype ι]
    {m : ι → ℝ} (hm : NoTranslationCondition m) {T : ℝ} (hT : 0 < T) {x : ℝ → ι → ℂ}
    (hx : IsPointVortexSolOn m (Ico 0 T) x)
    (hset : ODE.forwardExistenceSet (vortexVelocity m) (vortexConfigSpace ι) (x 0) = Ico 0 T) :
    ∃ (x_lim : ι → ℂ) (S : Finset ι) (R δ : ℝ),
      2 ≤ S.card ∧ 0 < R ∧ δ ∈ Ioo 0 T ∧
      (∀ i : ι, Tendsto (fun t ↦ x t i) (𝓝[<] T) (𝓝 (x_lim i))) ∧
      (∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∈ S, ‖x t a - x t b‖ ≤ R / 100) ∧
      (∀ t ∈ Ico (T - δ) T, ∀ a ∈ S, ∀ b ∉ S, R ≤ ‖x t a - x t b‖) ∧
      (∀ a ∈ S, ∀ b ∈ S, CollidesAt x T a b ∧ x_lim a = x_lim b) :=
  exists_isolated_collision_cluster_of_liminf hm hT hx
    (exists_collision_of_forwardExistenceSet_eq hT hx hset)

end CollisionClusters

end Papers.arxiv_2402_07316

end
