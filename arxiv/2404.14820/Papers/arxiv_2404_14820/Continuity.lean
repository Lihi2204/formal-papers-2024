module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14820.MonotonicityAndInvariance
public import Papers.arxiv_2404_14820.Preliminary

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice

/-!
# Continuity of Frontier Distances and Efficiency Measures

Formalizes the continuity of the least-distance functions and natural efficiency measures in
Section 4 (`\label{Theorem11}`, `manuscript_0419.tex:644-685, 1471-1552`) of Hori and Sekitani
(`arXiv:2404.14820`):

- `continuousOn_DNatMinus`, `continuousOn_DNatPlus`, `continuousOn_F_SNat`, `continuousOn_F_BNat`:
  continuity of `D^{♮-}`, `D^{♮+}`, `F_S^♮`, `F_B^♮` on `nonnegNzDomain`.
- `continuousOn_posDomain_measures`: continuity of `D^-`, `D^+`, `F_S`, `F_B` on `posDomain`.
-/

public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2404_14820

section RayUnitContinuity

private lemma continuous_finset_sum_real {α β : Type*} [TopologicalSpace β]
    (s : Finset α) (f : α → β → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous fun b ↦ ∑ a ∈ s, f a b := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have hEq : (fun b ↦ ∑ x ∈ insert a t, f x b) = fun b ↦ f a b + ∑ x ∈ t, f x b := by
      ext b; exact Finset.sum_insert hat
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma simplex_coord_bound {k c : ℕ} {M : Matrix (Fin k) (Fin c) ℝ}
    (hCon : ∀ w : Fin k → ℝ, IsNonnegVec w → (∀ a, (Mᵀ *ᵥ w) a ≤ 0) → IsPosVec w ∨ w = 0)
    (hNonempty : ∃ w : Fin k → ℝ, IsPosVec w ∧ ∀ a, (Mᵀ *ᵥ w) a ≤ 0)
    (idx : Fin k) :
    ∃ cMin > 0, ∀ w : Fin k → ℝ, IsNonnegVec w → (∀ a, (Mᵀ *ᵥ w) a ≤ 0) →
      ∀ l : Fin k, w l ≤ w idx / cMin := by
  let S : Set (Fin k → ℝ) := {w | IsNonnegVec w ∧ (∀ a, (Mᵀ *ᵥ w) a ≤ 0) ∧ ∑ l, w l = 1}
  have hClosed : IsClosed S := by
    have h1 : IsClosed {w : Fin k → ℝ | IsNonnegVec w} := by
      have hEq1 : {w : Fin k → ℝ | IsNonnegVec w} =
          ⋂ l : Fin k, (fun w : Fin k → ℝ ↦ w l) ⁻¹' Set.Ici 0 := by
        ext w; simp [isNonnegVec_iff]
      rw [hEq1]
      exact isClosed_iInter fun l ↦ isClosed_Ici.preimage (continuous_apply l)
    have h2 : IsClosed {w : Fin k → ℝ | ∀ a, (Mᵀ *ᵥ w) a ≤ 0} := by
      have hEq : {w : Fin k → ℝ | ∀ a, (Mᵀ *ᵥ w) a ≤ 0} =
          ⋂ a : Fin c, (fun w : Fin k → ℝ ↦ (Mᵀ *ᵥ w) a) ⁻¹' Set.Iic 0 := by
        ext w; simp
      rw [hEq]
      refine isClosed_iInter fun a ↦ isClosed_Iic.preimage ?_
      have hEqF : (fun w : Fin k → ℝ ↦ (Mᵀ *ᵥ w) a) = fun w ↦ ∑ l : Fin k, M l a * w l := rfl
      rw [hEqF]
      exact continuous_finset_sum_real Finset.univ (fun l (w : Fin k → ℝ) ↦ M l a * w l)
        fun l _ ↦ continuous_const.mul (continuous_apply l)
    have h3 : IsClosed {w : Fin k → ℝ | ∑ l : Fin k, w l = 1} := by
      have hEq : {w : Fin k → ℝ | ∑ l : Fin k, w l = 1} =
          (fun w : Fin k → ℝ ↦ ∑ l : Fin k, w l) ⁻¹' {1} := rfl
      rw [hEq]
      exact isClosed_singleton.preimage
        (continuous_finset_sum_real Finset.univ (fun l (w : Fin k → ℝ) ↦ w l)
          fun l _ ↦ continuous_apply l)
    exact h1.inter (h2.inter h3)
  have hSub : S ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    intro w ⟨hw, _, hSum⟩ l _
    refine ⟨hw l, ?_⟩
    rw [← hSum]
    exact Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ l)
  have hCompact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hClosed hSub
  have hSNe : S.Nonempty := by
    obtain ⟨w₀, hw₀Pos, hw₀M⟩ := hNonempty
    let sumW : ℝ := ∑ l, w₀ l
    have hk0 : 0 < sumW :=
      Finset.sum_pos' (fun l _ ↦ (hw₀Pos l).le) ⟨idx, Finset.mem_univ _, hw₀Pos idx⟩
    refine ⟨(1 / sumW) • w₀, fun l ↦ mul_nonneg (div_nonneg zero_le_one hk0.le) (hw₀Pos l).le,
      fun a ↦ ?_, ?_⟩
    · rw [Matrix.mulVec_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hk0.le) (hw₀M a)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, one_div]
      exact inv_mul_cancel₀ hk0.ne'
  obtain ⟨wMin, hwMinMem, hwMin⟩ :=
    hCompact.exists_isMinOn hSNe (continuous_apply idx).continuousOn
  have hwMinNe : wMin ≠ 0 := by
    intro h0
    have hSum := hwMinMem.2.2
    simp [h0] at hSum
  have hwMinPos : IsPosVec wMin := (hCon wMin hwMinMem.1 hwMinMem.2.1).resolve_right hwMinNe
  refine ⟨wMin idx, hwMinPos idx, fun w hw hwM l ↦ ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hSumPos : 0 < ∑ j : Fin k, w j := by
      have hex : ∃ j₀, 0 < w j₀ := by
        by_contra hAll; push Not at hAll
        exact hw0 (funext fun j ↦ le_antisymm (hAll j) (hw j))
      obtain ⟨j₀, hj₀⟩ := hex
      exact Finset.sum_pos' (fun j _ ↦ hw j) ⟨j₀, Finset.mem_univ _, hj₀⟩
    let wNorm : Fin k → ℝ := (1 / ∑ j, w j) • w
    have hwNormMem : wNorm ∈ S := by
      refine ⟨fun j ↦ mul_nonneg (div_nonneg zero_le_one hSumPos.le) (hw j), fun a ↦ ?_, ?_⟩
      · rw [Matrix.mulVec_smul]
        exact mul_nonpos_of_nonneg_of_nonpos (div_nonneg zero_le_one hSumPos.le) (hwM a)
      · simp only [wNorm, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, one_div]
        exact inv_mul_cancel₀ hSumPos.ne'
    have hLeMin : wMin idx ≤ wNorm idx := hwMin hwNormMem
    have hLeSum : ∑ j, w j ≤ w idx / wMin idx := by
      rw [le_div_iff₀ (hwMinPos idx)]
      have h1 : (∑ j, w j) * wMin idx ≤ (∑ j, w j) * wNorm idx :=
        mul_le_mul_of_nonneg_left hLeMin hSumPos.le
      have h2 : (∑ j, w j) * wNorm idx = w idx := by
        simp [wNorm, mul_inv_cancel_left₀ hSumPos.ne']
      linarith
    exact (Finset.single_le_sum (fun j _ ↦ hw j) (Finset.mem_univ l)).trans hLeSum

private lemma pi_dist_coord_le {k : ℕ} {a b : Fin k → ℝ} (l : Fin k) :
    |a l - b l| ≤ dist a b := by
  simpa [Real.dist_eq] using dist_le_pi_dist a b l

private lemma dist_fst_le_prod {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.1 q.1 ≤ dist p q :=
  (le_max_left _ _).trans_eq (Prod.dist_eq (x := p) (y := q)).symm

private lemma dist_snd_le_prod {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (p q : α × β) : dist p.2 q.2 ≤ dist p q :=
  (le_max_right _ _).trans_eq (Prod.dist_eq (x := p) (y := q)).symm

private lemma continuousWithinAt_rayMaxInUnit {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (i : Fin m) :
    ContinuousWithinAt (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ rayMaxInUnit X Y P Q xy.1 xy.2 i)
      (nonnegNzDomain X Y P Q) (x, y) := by
  obtain ⟨_, v₀, u₀, hCone₀, hv₀i, hEq₀, hMin₀⟩ :=
    rayMaxInUnit_eq_dual (fun j ↦ (hX j).1) hV hVne hxy.1 i
  have hyS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.2.2.1 hxy.2.2.2.2
  obtain ⟨r₀, hr₀⟩ := hyS
  have hyr₀ : 0 < y r₀ := mem_supportIdx_iff.mp hr₀
  obtain ⟨cV, hcVPos, hcV⟩ := simplex_coord_bound hV (exists_v_pos_of_vcon hV hVne) i
  obtain ⟨cU, hcUPos, hcU⟩ :=
    simplex_coord_bound (fun u hu huQ ↦ (Classical.em (u = 0)).symm.imp
      (fun hne ↦ hU.2 u hu huQ hne) id) (exists_u_pos_of_ucon hU) r₀
  let C_v : ℝ := 1 / cV
  let M_x : ℝ := ∑ k : Fin m, (|x k| + 1)
  let M_u : ℝ := C_v * M_x / (y r₀ / 2)
  let C_u : ℝ := M_u / cU
  let K : ℝ := ∑ _k : Fin m, max C_v (v₀ _k) + ∑ _r : Fin s, max C_u (u₀ _r)
  have hKPos : 0 < K := by
    have hm0 : 0 ≤ max C_v (v₀ 0) := le_max_of_le_left (div_nonneg zero_le_one hcVPos.le)
    have hV1 : 0 < max C_v (v₀ 0) :=
      lt_of_lt_of_le (one_div_pos.mpr hcVPos) (le_max_left _ _)
    have hS1 : 0 < ∑ k : Fin m, max C_v (v₀ k) :=
      Finset.sum_pos' (fun k _ ↦ le_max_of_le_left (div_nonneg zero_le_one hcVPos.le))
        ⟨0, Finset.mem_univ _, hV1⟩
    have hS2 : 0 ≤ ∑ r : Fin s, max C_u (u₀ r) :=
      Finset.sum_nonneg fun r _ ↦ le_max_of_le_right (hCone₀.2.1 r)
    linarith
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  let delta : ℝ := min 1 (min (y r₀ / 2) (eps / K))
  refine ⟨delta, lt_min zero_lt_one (lt_min (half_pos hyr₀) (div_pos heps hKPos)), ?_⟩
  rintro ⟨x', y'⟩ hx'y' hDist
  have hDist1 : dist (x', y') (x, y) < 1 := lt_of_lt_of_le hDist (min_le_left _ _)
  have hDistY : dist (x', y') (x, y) < y r₀ / 2 :=
    lt_of_lt_of_le hDist ((min_le_right _ _).trans (min_le_left _ _))
  have hDistEps : dist (x', y') (x, y) < eps / K :=
    lt_of_lt_of_le hDist ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, v', u', hCone', hv'i, hEq', hMin'⟩ :=
    rayMaxInUnit_eq_dual (fun j ↦ (hX j).1) hV hVne hx'y'.1 i
  have hv'Bound : ∀ k : Fin m, 0 ≤ v' k ∧ v' k ≤ C_v := fun k ↦
    ⟨hCone'.1 k, by simpa [C_v, hv'i] using hcV v' hCone'.1 hCone'.2.2.2.1 k⟩
  have hy'r₀ : y r₀ / 2 < y' r₀ := by
    have h1 : |y' r₀ - y r₀| ≤ dist (x', y') (x, y) :=
      (pi_dist_coord_le (a := y') (b := y) r₀).trans (dist_snd_le_prod (x', y') (x, y))
    have h2 : |y' r₀ - y r₀| < y r₀ / 2 := h1.trans_lt hDistY
    linarith [(abs_lt.mp h2).1]
  have hx'Bound : ∀ k, |x' k| ≤ |x k| + 1 := fun k ↦ by
    have h1 : |x' k - x k| ≤ dist (x', y') (x, y) :=
      (pi_dist_coord_le (a := x') (b := x) k).trans (dist_fst_le_prod (x', y') (x, y))
    have h2 : |x' k - x k| < 1 := h1.trans_lt hDist1
    have h3 : |x' k| - |x k| ≤ |x' k - x k| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hNonneg' : 0 ≤ rayMaxInUnit X Y P Q x' y' i := by
    rw [hEq']
    exact sub_nonneg.mpr (coneDualValid_pps_le hCone' hx'y'.1)
  have hu'Dot : u' ⬝ᵥ y' ≤ C_v * M_x := by
    have hLe : u' ⬝ᵥ y' ≤ v' ⬝ᵥ x' := by linarith [hNonneg', hEq']
    have hvx : v' ⬝ᵥ x' ≤ ∑ k, C_v * (|x k| + 1) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc v' k * x' k ≤ v' k * |x' k| := mul_le_mul_of_nonneg_left (le_abs_self _) (hCone'.1 k)
        _ ≤ C_v * (|x k| + 1) :=
          mul_le_mul (hv'Bound k).2 (hx'Bound k) (abs_nonneg _) (div_nonneg zero_le_one hcVPos.le)
    rw [← Finset.mul_sum] at hvx
    exact hLe.trans hvx
  have hu'r₀ : u' r₀ ≤ M_u := by
    have hTerm : u' r₀ * (y r₀ / 2) ≤ u' ⬝ᵥ y' := by
      have h1 : u' r₀ * (y r₀ / 2) ≤ u' r₀ * y' r₀ :=
        mul_le_mul_of_nonneg_left hy'r₀.le (hCone'.2.1 r₀)
      have h2 : u' r₀ * y' r₀ ≤ ∑ r, u' r * y' r :=
        Finset.single_le_sum (fun r _ ↦ mul_nonneg (hCone'.2.1 r) (hx'y'.2.2.2.1 r))
          (Finset.mem_univ r₀)
      exact h1.trans h2
    exact (le_div_iff₀ (half_pos hyr₀)).mpr (hTerm.trans hu'Dot)
  have hu'Bound : ∀ r : Fin s, 0 ≤ u' r ∧ u' r ≤ C_u := fun r ↦
    ⟨hCone'.2.1 r, (hcU u' hCone'.2.1 hCone'.2.2.2.2 r).trans
      (div_le_div_of_nonneg_right hu'r₀ hcUPos.le)⟩
  have hUpper : rayMaxInUnit X Y P Q x' y' i - rayMaxInUnit X Y P Q x y i ≤
      K * dist (x', y') (x, y) := by
    have hLe : rayMaxInUnit X Y P Q x' y' i ≤ v₀ ⬝ᵥ x' - u₀ ⬝ᵥ y' := by
      rw [hEq']
      exact hMin' v₀ u₀ hCone₀ hv₀i
    have hDiff : (v₀ ⬝ᵥ x' - u₀ ⬝ᵥ y') - (v₀ ⬝ᵥ x - u₀ ⬝ᵥ y) =
        v₀ ⬝ᵥ (x' - x) + u₀ ⬝ᵥ (y - y') := by
      simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 : v₀ ⬝ᵥ (x' - x) ≤ (∑ k, max C_v (v₀ k)) * dist (x', y') (x, y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc v₀ k * (x' k - x k) ≤ v₀ k * |x' k - x k| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hCone₀.1 k)
        _ ≤ max C_v (v₀ k) * dist (x', y') (x, y) :=
          mul_le_mul (le_max_right _ _)
            ((pi_dist_coord_le (a := x') (b := x) k).trans (dist_fst_le_prod (x', y') (x, y)))
            (abs_nonneg _) (le_max_of_le_right (hCone₀.1 k))
    have h2 : u₀ ⬝ᵥ (y - y') ≤ (∑ r, max C_u (u₀ r)) * dist (x', y') (x, y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      calc u₀ r * (y r - y' r) ≤ u₀ r * |y r - y' r| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hCone₀.2.1 r)
        _ ≤ max C_u (u₀ r) * dist (x', y') (x, y) :=
          mul_le_mul (le_max_right _ _)
            ((pi_dist_coord_le (a := y) (b := y') r).trans
              ((dist_snd_le_prod (x, y) (x', y')).trans_eq (dist_comm _ _)))
            (abs_nonneg _) (le_max_of_le_right (hCone₀.2.1 r))
    dsimp only [K]
    linarith
  have hLower : rayMaxInUnit X Y P Q x y i - rayMaxInUnit X Y P Q x' y' i ≤
      K * dist (x', y') (x, y) := by
    have hLe : rayMaxInUnit X Y P Q x y i ≤ v' ⬝ᵥ x - u' ⬝ᵥ y := by
      rw [hEq₀]
      exact hMin₀ v' u' hCone' hv'i
    have hDiff : (v' ⬝ᵥ x - u' ⬝ᵥ y) - (v' ⬝ᵥ x' - u' ⬝ᵥ y') =
        v' ⬝ᵥ (x - x') + u' ⬝ᵥ (y' - y) := by
      simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 : v' ⬝ᵥ (x - x') ≤ (∑ k, max C_v (v₀ k)) * dist (x', y') (x, y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc v' k * (x k - x' k) ≤ v' k * |x k - x' k| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hv'Bound k).1
        _ ≤ max C_v (v₀ k) * dist (x', y') (x, y) :=
          mul_le_mul ((hv'Bound k).2.trans (le_max_left _ _))
            ((pi_dist_coord_le (a := x) (b := x') k).trans
              ((dist_fst_le_prod (x, y) (x', y')).trans_eq (dist_comm _ _)))
            (abs_nonneg _) (le_max_of_le_right (hCone₀.1 k))
    have h2 : u' ⬝ᵥ (y' - y) ≤ (∑ r, max C_u (u₀ r)) * dist (x', y') (x, y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      calc u' r * (y' r - y r) ≤ u' r * |y' r - y r| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hu'Bound r).1
        _ ≤ max C_u (u₀ r) * dist (x', y') (x, y) :=
          mul_le_mul ((hu'Bound r).2.trans (le_max_left _ _))
            ((pi_dist_coord_le (a := y') (b := y) r).trans (dist_snd_le_prod (x', y') (x, y)))
            (abs_nonneg _) (le_max_of_le_right (hCone₀.2.1 r))
    dsimp only [K]
    linarith
  have hKDist : K * dist (x', y') (x, y) < eps := by
    calc K * dist (x', y') (x, y) < K * (eps / K) := mul_lt_mul_of_pos_left hDistEps hKPos
      _ = eps := mul_div_cancel₀ eps hKPos.ne'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma continuousWithinAt_rayMaxOutUnit {n m s p q : ℕ} [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) (r : Fin s) :
    ContinuousWithinAt (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ rayMaxOutUnit X Y P Q xy.1 xy.2 r)
      (nonnegNzDomain X Y P Q) (x, y) := by
  obtain ⟨_, v₀, u₀, hCone₀, hu₀r, hEq₀, hMin₀⟩ :=
    rayMaxOutUnit_eq_dual hX hV hVne hU hxy.1 r
  have hxS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.1 hxy.2.2.1
  obtain ⟨i₀, hi₀⟩ := hxS
  have hxi₀ : 0 < x i₀ := mem_supportIdx_iff.mp hi₀
  obtain ⟨cU, hcUPos, hcU⟩ :=
    simplex_coord_bound (fun u hu huQ ↦ (Classical.em (u = 0)).symm.imp
      (fun hne ↦ hU.2 u hu huQ hne) id) (exists_u_pos_of_ucon hU) r
  obtain ⟨cV, hcVPos, hcV⟩ := simplex_coord_bound hV (exists_v_pos_of_vcon hV hVne) i₀
  let C_u : ℝ := 1 / cU
  let M_v : ℝ := (∑ k, v₀ k * (|x k| + 1)) + (∑ l, (C_u + u₀ l) * (|y l| + 1))
  let C_v : ℝ := (M_v / (x i₀ / 2)) / cV
  let K : ℝ := ∑ k : Fin m, max C_v (v₀ k) + ∑ l : Fin s, max C_u (u₀ l)
  have hKPos : 0 < K := by
    have hU1 : 0 < max C_u (u₀ 0) :=
      lt_of_lt_of_le (one_div_pos.mpr hcUPos) (le_max_left _ _)
    have hS1 : 0 ≤ ∑ k : Fin m, max C_v (v₀ k) :=
      Finset.sum_nonneg fun k _ ↦ le_max_of_le_right (hCone₀.1 k)
    have hS2 : 0 < ∑ l : Fin s, max C_u (u₀ l) :=
      Finset.sum_pos' (fun l _ ↦ le_max_of_le_right (hCone₀.2.1 l))
        ⟨0, Finset.mem_univ _, hU1⟩
    linarith
  rw [Metric.continuousWithinAt_iff]
  intro eps heps
  let delta : ℝ := min 1 (min (x i₀ / 2) (eps / K))
  refine ⟨delta, lt_min zero_lt_one (lt_min (half_pos hxi₀) (div_pos heps hKPos)), ?_⟩
  rintro ⟨x', y'⟩ hx'y' hDist
  have hDist1 : dist (x', y') (x, y) < 1 := lt_of_lt_of_le hDist (min_le_left _ _)
  have hDistX : dist (x', y') (x, y) < x i₀ / 2 :=
    lt_of_lt_of_le hDist ((min_le_right _ _).trans (min_le_left _ _))
  have hDistEps : dist (x', y') (x, y) < eps / K :=
    lt_of_lt_of_le hDist ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨_, v', u', hCone', hu'r, hEq', hMin'⟩ :=
    rayMaxOutUnit_eq_dual hX hV hVne hU hx'y'.1 r
  have hu'Bound : ∀ l : Fin s, 0 ≤ u' l ∧ u' l ≤ C_u := fun l ↦
    ⟨hCone'.2.1 l, by simpa [C_u, hu'r] using hcU u' hCone'.2.1 hCone'.2.2.2.2 l⟩
  have hx'i₀ : x i₀ / 2 < x' i₀ := by
    have h1 : |x' i₀ - x i₀| ≤ dist (x', y') (x, y) :=
      (pi_dist_coord_le (a := x') (b := x) i₀).trans (dist_fst_le_prod (x', y') (x, y))
    have h2 : |x' i₀ - x i₀| < x i₀ / 2 := h1.trans_lt hDistX
    linarith [(abs_lt.mp h2).1]
  have hx'Bound : ∀ k, |x' k| ≤ |x k| + 1 := fun k ↦ by
    have h1 : |x' k - x k| ≤ dist (x', y') (x, y) :=
      (pi_dist_coord_le (a := x') (b := x) k).trans (dist_fst_le_prod (x', y') (x, y))
    have h2 : |x' k - x k| < 1 := h1.trans_lt hDist1
    have h3 : |x' k| - |x k| ≤ |x' k - x k| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hy'Bound : ∀ l, |y' l| ≤ |y l| + 1 := fun l ↦ by
    have h1 : |y' l - y l| ≤ dist (x', y') (x, y) :=
      (pi_dist_coord_le (a := y') (b := y) l).trans (dist_snd_le_prod (x', y') (x, y))
    have h2 : |y' l - y l| < 1 := h1.trans_lt hDist1
    have h3 : |y' l| - |y l| ≤ |y' l - y l| := abs_sub_abs_le_abs_sub _ _
    linarith
  have hv'Dot : v' ⬝ᵥ x' ≤ M_v := by
    have hLe : v' ⬝ᵥ x' - u' ⬝ᵥ y' ≤ v₀ ⬝ᵥ x' - u₀ ⬝ᵥ y' :=
      hMin' v₀ u₀ hCone₀ hu₀r
    have hvx : v₀ ⬝ᵥ x' ≤ ∑ k, v₀ k * (|x k| + 1) :=
      Finset.sum_le_sum fun k _ ↦
        (mul_le_mul_of_nonneg_left (le_abs_self _) (hCone₀.1 k)).trans
          (mul_le_mul_of_nonneg_left (hx'Bound k) (hCone₀.1 k))
    have hNonnegU₀ : 0 ≤ u₀ ⬝ᵥ y' :=
      Finset.sum_nonneg fun l _ ↦ mul_nonneg (hCone₀.2.1 l) (hx'y'.2.2.2.1 l)
    have huy : u' ⬝ᵥ y' - u₀ ⬝ᵥ y' ≤ ∑ l, (C_u + u₀ l) * (|y l| + 1) := by
      calc u' ⬝ᵥ y' - u₀ ⬝ᵥ y'
          ≤ u' ⬝ᵥ y' + u₀ ⬝ᵥ y' := by linarith
        _ = ∑ l, (u' l + u₀ l) * y' l := by
            simp only [dotProduct, ← Finset.sum_add_distrib, add_mul]
        _ ≤ ∑ l, (C_u + u₀ l) * (|y l| + 1) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            calc (u' l + u₀ l) * y' l ≤ (u' l + u₀ l) * |y' l| :=
                mul_le_mul_of_nonneg_left (le_abs_self _)
                  (add_nonneg (hu'Bound l).1 (hCone₀.2.1 l))
              _ ≤ (C_u + u₀ l) * (|y l| + 1) :=
                mul_le_mul (add_le_add (hu'Bound l).2 le_rfl) (hy'Bound l) (abs_nonneg _)
                  (add_nonneg (div_nonneg zero_le_one hcUPos.le) (hCone₀.2.1 l))
    dsimp only [M_v]
    linarith
  have hv'i₀ : v' i₀ ≤ M_v / (x i₀ / 2) := by
    have hTerm : v' i₀ * (x i₀ / 2) ≤ v' ⬝ᵥ x' := by
      have h1 : v' i₀ * (x i₀ / 2) ≤ v' i₀ * x' i₀ :=
        mul_le_mul_of_nonneg_left hx'i₀.le (hCone'.1 i₀)
      have h2 : v' i₀ * x' i₀ ≤ ∑ k, v' k * x' k :=
        Finset.single_le_sum (fun k _ ↦ mul_nonneg (hCone'.1 k) (hx'y'.2.1 k))
          (Finset.mem_univ i₀)
      exact h1.trans h2
    exact (le_div_iff₀ (half_pos hxi₀)).mpr (hTerm.trans hv'Dot)
  have hv'Bound : ∀ k : Fin m, 0 ≤ v' k ∧ v' k ≤ C_v := fun k ↦
    ⟨hCone'.1 k, (hcV v' hCone'.1 hCone'.2.2.2.1 k).trans
      (div_le_div_of_nonneg_right hv'i₀ hcVPos.le)⟩
  have hUpper : rayMaxOutUnit X Y P Q x' y' r - rayMaxOutUnit X Y P Q x y r ≤
      K * dist (x', y') (x, y) := by
    have hLe : rayMaxOutUnit X Y P Q x' y' r ≤ v₀ ⬝ᵥ x' - u₀ ⬝ᵥ y' := by
      rw [hEq']
      exact hMin' v₀ u₀ hCone₀ hu₀r
    have hDiff : (v₀ ⬝ᵥ x' - u₀ ⬝ᵥ y') - (v₀ ⬝ᵥ x - u₀ ⬝ᵥ y) =
        v₀ ⬝ᵥ (x' - x) + u₀ ⬝ᵥ (y - y') := by
      simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 : v₀ ⬝ᵥ (x' - x) ≤ (∑ k, max C_v (v₀ k)) * dist (x', y') (x, y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc v₀ k * (x' k - x k) ≤ v₀ k * |x' k - x k| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hCone₀.1 k)
        _ ≤ max C_v (v₀ k) * dist (x', y') (x, y) :=
          mul_le_mul (le_max_right _ _)
            ((pi_dist_coord_le (a := x') (b := x) k).trans (dist_fst_le_prod (x', y') (x, y)))
            (abs_nonneg _) (le_max_of_le_right (hCone₀.1 k))
    have h2 : u₀ ⬝ᵥ (y - y') ≤ (∑ l, max C_u (u₀ l)) * dist (x', y') (x, y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      calc u₀ l * (y l - y' l) ≤ u₀ l * |y l - y' l| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hCone₀.2.1 l)
        _ ≤ max C_u (u₀ l) * dist (x', y') (x, y) :=
          mul_le_mul (le_max_right _ _)
            ((pi_dist_coord_le (a := y) (b := y') l).trans
              ((dist_snd_le_prod (x, y) (x', y')).trans_eq (dist_comm _ _)))
            (abs_nonneg _) (le_max_of_le_right (hCone₀.2.1 l))
    dsimp only [K]
    linarith
  have hLower : rayMaxOutUnit X Y P Q x y r - rayMaxOutUnit X Y P Q x' y' r ≤
      K * dist (x', y') (x, y) := by
    have hLe : rayMaxOutUnit X Y P Q x y r ≤ v' ⬝ᵥ x - u' ⬝ᵥ y := by
      rw [hEq₀]
      exact hMin₀ v' u' hCone' hu'r
    have hDiff : (v' ⬝ᵥ x - u' ⬝ᵥ y) - (v' ⬝ᵥ x' - u' ⬝ᵥ y') =
        v' ⬝ᵥ (x - x') + u' ⬝ᵥ (y' - y) := by
      simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 : v' ⬝ᵥ (x - x') ≤ (∑ k, max C_v (v₀ k)) * dist (x', y') (x, y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      calc v' k * (x k - x' k) ≤ v' k * |x k - x' k| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hv'Bound k).1
        _ ≤ max C_v (v₀ k) * dist (x', y') (x, y) :=
          mul_le_mul ((hv'Bound k).2.trans (le_max_left _ _))
            ((pi_dist_coord_le (a := x) (b := x') k).trans
              ((dist_fst_le_prod (x, y) (x', y')).trans_eq (dist_comm _ _)))
            (abs_nonneg _) (le_max_of_le_right (hCone₀.1 k))
    have h2 : u' ⬝ᵥ (y' - y) ≤ (∑ l, max C_u (u₀ l)) * dist (x', y') (x, y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l _ ↦ ?_
      calc u' l * (y' l - y l) ≤ u' l * |y' l - y l| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hu'Bound l).1
        _ ≤ max C_u (u₀ l) * dist (x', y') (x, y) :=
          mul_le_mul ((hu'Bound l).2.trans (le_max_left _ _))
            ((pi_dist_coord_le (a := y') (b := y) l).trans (dist_snd_le_prod (x', y') (x, y)))
            (abs_nonneg _) (le_max_of_le_right (hCone₀.2.1 l))
    dsimp only [K]
    linarith
  have hKDist : K * dist (x', y') (x, y) < eps := by
    calc K * dist (x', y') (x, y) < K * (eps / K) := mul_lt_mul_of_pos_left hDistEps hKPos
      _ = eps := mul_div_cancel₀ eps hKPos.ne'
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end RayUnitContinuity

section DistanceAndMeasureContinuity

private lemma rayMaxInUnit_eq_zero_of_mem_strongFrontier {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j)) (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hSF : (x, y) ∈ strongFrontier (pps X Y P Q))
    (i : Fin m) :
    rayMaxInUnit X Y P Q x y i = 0 := by
  obtain ⟨hInT, v, u, hCone, hvi, hEq, _⟩ :=
    rayMaxInUnit_eq_dual hX hV hVne hSF.1 i
  have hNonneg : 0 ≤ rayMaxInUnit X Y P Q x y i := by
    rw [hEq]; exact sub_nonneg.mpr (coneDualValid_pps_le hCone hSF.1)
  by_contra hNe
  have hPos : 0 < rayMaxInUnit X Y P Q x y i := lt_of_le_of_ne hNonneg (Ne.symm hNe)
  refine hSF.2 (x - rayMaxInUnit X Y P Q x y i • Pi.single i 1, y) (fun k ↦ ?_)
    (fun _ ↦ le_rfl) ?_ hInT
  · by_cases hk : k = i
    · subst hk; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      linarith
    · simp [hk]
  · left; intro hEqPt
    have hi := congrFun hEqPt i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hi
    linarith

private lemma rayMaxOutUnit_eq_zero_of_mem_strongFrontier {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hSF : (x, y) ∈ strongFrontier (pps X Y P Q))
    (r : Fin s) :
    rayMaxOutUnit X Y P Q x y r = 0 := by
  obtain ⟨hOutT, v, u, hCone, hur, hEq, _⟩ :=
    rayMaxOutUnit_eq_dual hX hV hVne hU hSF.1 r
  have hNonneg : 0 ≤ rayMaxOutUnit X Y P Q x y r := by
    rw [hEq]; exact sub_nonneg.mpr (coneDualValid_pps_le hCone hSF.1)
  by_contra hNe
  have hPos : 0 < rayMaxOutUnit X Y P Q x y r := lt_of_le_of_ne hNonneg (Ne.symm hNe)
  refine hSF.2 (x, y + rayMaxOutUnit X Y P Q x y r • Pi.single r 1) (fun _ ↦ le_rfl)
    (fun l ↦ ?_) ?_ hOutT
  · by_cases hl : l = r
    · subst hl; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      linarith
    · simp [hl]
  · right; intro hEqPt
    have hr := congrFun hEqPt r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at hr
    linarith

private lemma rayMaxInUnit_pos_of_notMem_strongFrontier {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q)
    (hNotSF : (x, y) ∉ strongFrontier (pps X Y P Q)) (i : Fin m) :
    0 < rayMaxInUnit X Y P Q x y i := by
  obtain ⟨_, v, u, hCone, hvi, hEq, _⟩ :=
    rayMaxInUnit_eq_dual (fun j ↦ (hX j).1) hV hVne hxy.1 i
  have hNonneg : 0 ≤ rayMaxInUnit X Y P Q x y i := by
    rw [hEq]; exact sub_nonneg.mpr (coneDualValid_pps_le hCone hxy.1)
  refine lt_of_le_of_ne hNonneg fun hZero ↦ hNotSF ?_
  have hvNe : v ≠ 0 := fun h0 ↦ by have := congrFun h0 i; simp [hvi] at this
  have hvPos : IsPosVec v := (hV v hCone.1 hCone.2.2.2.1).resolve_right hvNe
  have hvxPos : 0 < v ⬝ᵥ x := dotProduct_pos_of_isPosVec_nonneg_ne_zero hvPos hxy.2.1 hxy.2.2.1
  have huNe : u ≠ 0 := fun h0 ↦ by
    have : u ⬝ᵥ y = 0 := by simp [h0]
    linarith
  have huPos : IsPosVec u := hU.2 u hCone.2.1 hCone.2.2.2.2 huNe
  refine ⟨hxy.1, fun ⟨x', y'⟩ hx' hy' hNe hx'T ↦ ?_⟩
  have hLe := coneDualValid_pps_le hCone hx'T
  have hvLe : v ⬝ᵥ x' ≤ v ⬝ᵥ x :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx' k) (hvPos k).le
  have huLe : u ⬝ᵥ y ≤ u ⬝ᵥ y' :=
    Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hy' l) (huPos l).le
  rcases hNe with hNex | hNey
  · have hex : ∃ k, x' k < x k := by
      by_contra hAll; push Not at hAll
      exact hNex (funext fun k ↦ le_antisymm (hx' k) (hAll k))
    obtain ⟨k₀, hk₀⟩ := hex
    have hvLt : v ⬝ᵥ x' < v ⬝ᵥ x :=
      Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hx' k) (hvPos k).le)
        ⟨k₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hk₀ (hvPos k₀)⟩
    linarith
  · have hex : ∃ l, y l < y' l := by
      by_contra hAll; push Not at hAll
      exact hNey (funext fun l ↦ le_antisymm (hAll l) (hy' l))
    obtain ⟨l₀, hl₀⟩ := hex
    have huLt : u ⬝ᵥ y < u ⬝ᵥ y' :=
      Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left (hy' l) (huPos l).le)
        ⟨l₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hl₀ (huPos l₀)⟩
    linarith

private lemma rayMaxOutUnit_pos_of_notMem_strongFrontier {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q)
    (hNotSF : (x, y) ∉ strongFrontier (pps X Y P Q)) (r : Fin s) :
    0 < rayMaxOutUnit X Y P Q x y r := by
  obtain ⟨_, v, u, hCone, hur, hEq, _⟩ :=
    rayMaxOutUnit_eq_dual hX hV hVne hU hxy.1 r
  have hNonneg : 0 ≤ rayMaxOutUnit X Y P Q x y r := by
    rw [hEq]; exact sub_nonneg.mpr (coneDualValid_pps_le hCone hxy.1)
  refine lt_of_le_of_ne hNonneg fun hZero ↦ hNotSF ?_
  have huNe : u ≠ 0 := fun h0 ↦ by have := congrFun h0 r; simp [hur] at this
  have huPos : IsPosVec u := hU.2 u hCone.2.1 hCone.2.2.2.2 huNe
  have huyPos : 0 < u ⬝ᵥ y :=
    dotProduct_pos_of_isPosVec_nonneg_ne_zero huPos hxy.2.2.2.1 hxy.2.2.2.2
  have hvNe : v ≠ 0 := fun h0 ↦ by
    have : v ⬝ᵥ x = 0 := by simp [h0]
    linarith
  have hvPos : IsPosVec v := (hV v hCone.1 hCone.2.2.2.1).resolve_right hvNe
  refine ⟨hxy.1, fun ⟨x', y'⟩ hx' hy' hNe hx'T ↦ ?_⟩
  have hLe := coneDualValid_pps_le hCone hx'T
  have hvLe : v ⬝ᵥ x' ≤ v ⬝ᵥ x :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hx' k) (hvPos k).le
  have huLe : u ⬝ᵥ y ≤ u ⬝ᵥ y' :=
    Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hy' l) (huPos l).le
  rcases hNe with hNex | hNey
  · have hex : ∃ k, x' k < x k := by
      by_contra hAll; push Not at hAll
      exact hNex (funext fun k ↦ le_antisymm (hx' k) (hAll k))
    obtain ⟨k₀, hk₀⟩ := hex
    have hvLt : v ⬝ᵥ x' < v ⬝ᵥ x :=
      Finset.sum_lt_sum (fun k _ ↦ mul_le_mul_of_nonneg_left (hx' k) (hvPos k).le)
        ⟨k₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hk₀ (hvPos k₀)⟩
    linarith
  · have hex : ∃ l, y l < y' l := by
      by_contra hAll; push Not at hAll
      exact hNey (funext fun l ↦ le_antisymm (hAll l) (hy' l))
    obtain ⟨l₀, hl₀⟩ := hex
    have huLt : u ⬝ᵥ y < u ⬝ᵥ y' :=
      Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left (hy' l) (huPos l).le)
        ⟨l₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hl₀ (huPos l₀)⟩
    linarith

private lemma finset_inf'_subset_eq {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : A ⊆ B) (hA : A.Nonempty) (hB : B.Nonempty) (f : α → ℝ)
    (hGt : ∃ a₀ ∈ A, ∀ b ∈ B \ A, f a₀ < f b) :
    B.inf' hB f = A.inf' hA f := by
  refine le_antisymm ?_ ?_
  · obtain ⟨a, haMem, haEq⟩ := Finset.exists_mem_eq_inf' hA f
    rw [haEq]
    exact Finset.inf'_le f (hAB haMem)
  · rw [Finset.le_inf'_iff]
    intro b hb
    by_cases hbA : b ∈ A
    · exact Finset.inf'_le f hbA
    · obtain ⟨a₀, ha₀, hLt⟩ := hGt
      exact (Finset.inf'_le f ha₀).trans (hLt b (Finset.mem_sdiff.mpr ⟨hb, hbA⟩)).le

private lemma finset_inf'_congr_same {α : Type*} {s : Finset α} (hs : s.Nonempty)
    {f g : α → ℝ} (h : ∀ a ∈ s, f a = g a) : s.inf' hs f = s.inf' hs g := by
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro a ha
    rw [← h a ha]
    exact Finset.inf'_le f ha
  · rw [Finset.le_inf'_iff]
    intro a ha
    rw [h a ha]
    exact Finset.inf'_le g ha

/-- Continuity of `D^{♮-}` on `nonnegNzDomain` (`manuscript_0419.tex:1545-1546`). -/
theorem continuousOn_DNatMinus {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ DNatMinus X Y P Q xy.1 xy.2)
      (nonnegNzDomain X Y P Q) := by
  rintro ⟨x, y⟩ hxy
  rw [ContinuousWithinAt]
  let S := nonnegNzDomain X Y P Q
  have hxS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.1 hxy.2.2.1
  by_cases hSF : (x, y) ∈ strongFrontier (pps X Y P Q)
  · have hDM0 : DNatMinus X Y P Q x y = 0 :=
      (DNatMinus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy).mpr hSF
    rw [hDM0]
    obtain ⟨i₀, hi₀⟩ := hxS
    have hxi₀ : 0 < x i₀ := mem_supportIdx_iff.mp hi₀
    have hUnit0 : rayMaxInUnit X Y P Q x y i₀ = 0 :=
      rayMaxInUnit_eq_zero_of_mem_strongFrontier (fun j ↦ (hX j).1) hV hVne hSF i₀
    have hTendUpper : Filter.Tendsto
        (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ rayMaxInUnit X Y P Q xy.1 xy.2 i₀ / xy.1 i₀)
        (𝓝[S] (x, y)) (𝓝 0) := by
      have hNum := continuousWithinAt_rayMaxInUnit hX hV hVne hU hxy i₀
      have hDen : ContinuousWithinAt (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ xy.1 i₀) S (x, y) :=
        ((continuous_apply i₀).comp continuous_fst).continuousWithinAt
      have hDiv := hNum.div hDen hxi₀.ne'
      change Filter.Tendsto (fun xy ↦ rayMaxInUnit X Y P Q xy.1 xy.2 i₀ / xy.1 i₀)
        (𝓝[S] (x, y)) (𝓝 (rayMaxInUnit X Y P Q x y i₀ / x i₀)) at hDiv
      rw [hUnit0, zero_div] at hDiv
      exact hDiv
    have hEvMem : ∀ᶠ xy in 𝓝[S] (x, y), xy ∈ S := eventually_mem_nhdsWithin
    have hEvPos : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y), 0 < xy.1 i₀ :=
      ((continuous_apply i₀).comp continuous_fst).continuousWithinAt.eventually (Ioi_mem_nhds hxi₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendUpper ?_ ?_
    · exact hEvMem.mono fun xy hxy' ↦ DNatMinus_nonneg hX hV hVne hU hxy'
    · filter_upwards [hEvMem, hEvPos] with xy hxy' hPos
      have h8 := lemma8 hX hV hVne hU hxy'
      dsimp only at h8
      rw [h8.1.2, ← rayMaxIn_eq_rayMaxInUnit_div (fun j ↦ (hX j).1) hV hVne hxy'.1 hPos]
      exact Finset.inf'_le (rayMaxIn X Y P Q xy.1 xy.2) (mem_supportIdx_iff.mpr hPos)
  · obtain ⟨iMin, hiMin, hiMinEq⟩ := Finset.exists_mem_eq_inf' hxS (rayMaxIn X Y P Q x y)
    have h8 := lemma8 hX hV hVne hU hxy
    dsimp only at h8
    have hDMEq : DNatMinus X Y P Q x y = (supportIdx x).inf' hxS (rayMaxIn X Y P Q x y) := h8.1.2
    have hxiMin : 0 < x iMin := mem_supportIdx_iff.mp hiMin
    have hEvMem : ∀ᶠ xy in 𝓝[S] (x, y), xy ∈ S := eventually_mem_nhdsWithin
    have hEvSub : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
        supportIdx x ⊆ supportIdx xy.1 := by
      have hAll : ∀ i ∈ supportIdx x,
          ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y), i ∈ supportIdx xy.1 := by
        intro i hi
        have hPos : 0 < x i := mem_supportIdx_iff.mp hi
        exact (((continuous_apply i).comp continuous_fst).continuousWithinAt.eventually
          (Ioi_mem_nhds hPos)).mono fun xy h ↦ mem_supportIdx_iff.mpr h
      rw [← Finset.eventually_all] at hAll
      exact hAll.mono fun xy h i hi ↦ h i hi
    have hTendMin : Filter.Tendsto
        (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ rayMaxInUnit X Y P Q xy.1 xy.2 iMin / xy.1 iMin)
        (𝓝[S] (x, y)) (𝓝 (rayMaxIn X Y P Q x y iMin)) := by
      have hNum := continuousWithinAt_rayMaxInUnit hX hV hVne hU hxy iMin
      have hDen : ContinuousWithinAt (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ xy.1 iMin) S (x, y) :=
        ((continuous_apply iMin).comp continuous_fst).continuousWithinAt
      rw [rayMaxIn_eq_rayMaxInUnit_div (fun j ↦ (hX j).1) hV hVne hxy.1 hxiMin]
      exact hNum.div hDen hxiMin.ne'
    have hEvMinLt : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
        rayMaxInUnit X Y P Q xy.1 xy.2 iMin / xy.1 iMin < DNatMinus X Y P Q x y + 1 :=
      hTendMin.eventually (Iio_mem_nhds (by linarith [hDMEq, hiMinEq]))
    have hEvOffGt : ∀ i : Fin m, i ∉ supportIdx x →
        ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
          i ∈ supportIdx xy.1 →
          DNatMinus X Y P Q x y + 1 < rayMaxInUnit X Y P Q xy.1 xy.2 i / xy.1 i := by
      intro i hiNot
      have hxi0 : x i = 0 := le_antisymm (not_lt.mp (by simpa using hiNot)) (hxy.2.1 i)
      have hUnitPos : 0 < rayMaxInUnit X Y P Q x y i :=
        rayMaxInUnit_pos_of_notMem_strongFrontier hX hV hVne hU hxy hSF i
      let c : ℝ := rayMaxInUnit X Y P Q x y i / 2
      have hcPos : 0 < c := half_pos hUnitPos
      let B : ℝ := max 1 (DNatMinus X Y P Q x y + 1)
      have hBPos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hEvUnit : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
          c < rayMaxInUnit X Y P Q xy.1 xy.2 i :=
        (continuousWithinAt_rayMaxInUnit hX hV hVne hU hxy i).eventually
          (Ioi_mem_nhds (half_lt_self hUnitPos))
      have hEvX : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
          xy.1 i < c / B := by
        have hCont : ContinuousWithinAt (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ xy.1 i) S (x, y) :=
          ((continuous_apply i).comp continuous_fst).continuousWithinAt
        exact hCont.eventually (Iio_mem_nhds (by simpa [hxi0] using div_pos hcPos hBPos))
      filter_upwards [hEvUnit, hEvX] with xy hUgt hXlt hiMem
      have hxyPos : 0 < xy.1 i := mem_supportIdx_iff.mp hiMem
      have h1 : DNatMinus X Y P Q x y + 1 ≤ B := le_max_right _ _
      have h2 : B < rayMaxInUnit X Y P Q xy.1 xy.2 i / xy.1 i := by
        rw [lt_div_iff₀ hxyPos]
        have h3 : B * xy.1 i < B * (c / B) := mul_lt_mul_of_pos_left hXlt hBPos
        have h4 : B * (c / B) = c := mul_div_cancel₀ c hBPos.ne'
        linarith
      exact lt_of_le_of_lt h1 h2
    have hEvAllOff : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
        ∀ i, i ∉ supportIdx x → i ∈ supportIdx xy.1 →
          DNatMinus X Y P Q x y + 1 < rayMaxInUnit X Y P Q xy.1 xy.2 i / xy.1 i := by
      rw [Filter.eventually_all]
      intro i
      by_cases hi : i ∈ supportIdx x
      · exact Filter.Eventually.of_forall fun _ hNot ↦ absurd hi hNot
      · exact (hEvOffGt i hi).mono fun _ h _ ↦ h
    have hEqEv : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
        DNatMinus X Y P Q xy.1 xy.2 =
          (supportIdx x).inf' hxS (fun i ↦ rayMaxInUnit X Y P Q xy.1 xy.2 i / xy.1 i) := by
      filter_upwards [hEvMem, hEvSub, hEvMinLt, hEvAllOff] with xy hxy' hSub hMinLt hOffGt
      have h8' := lemma8 hX hV hVne hU hxy'
      dsimp only at h8'
      have hxyS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy'.2.1 hxy'.2.2.1
      have hSubEq : (supportIdx xy.1).inf' hxyS (rayMaxIn X Y P Q xy.1 xy.2) =
          (supportIdx xy.1).inf' hxyS (fun i ↦ rayMaxInUnit X Y P Q xy.1 xy.2 i / xy.1 i) := by
        refine finset_inf'_congr_same hxyS fun i hi ↦ ?_
        exact rayMaxIn_eq_rayMaxInUnit_div (fun j ↦ (hX j).1) hV hVne hxy'.1
          (mem_supportIdx_iff.mp hi)
      rw [h8'.1.2, hSubEq]
      refine finset_inf'_subset_eq hSub hxS hxyS _ ⟨iMin, hiMin, fun j hj ↦ ?_⟩
      obtain ⟨hj1, hj2⟩ := Finset.mem_sdiff.mp hj
      exact hMinLt.trans (hOffGt j hj2 hj1)
    have hTendInf : Filter.Tendsto
        (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦
          (supportIdx x).inf' hxS (fun i ↦ rayMaxInUnit X Y P Q xy.1 xy.2 i / xy.1 i))
        (𝓝[S] (x, y)) (𝓝 (DNatMinus X Y P Q x y)) := by
      have hEqTarget : DNatMinus X Y P Q x y =
          (supportIdx x).inf' hxS (fun i ↦ rayMaxInUnit X Y P Q x y i / x i) := by
        rw [hDMEq]
        refine finset_inf'_congr_same hxS fun i hi ↦ ?_
        exact rayMaxIn_eq_rayMaxInUnit_div (fun j ↦ (hX j).1) hV hVne hxy.1
          (mem_supportIdx_iff.mp hi)
      rw [hEqTarget]
      refine ContinuousWithinAt.finset_inf'_apply hxS fun i hi ↦ ?_
      have hxi : 0 < x i := mem_supportIdx_iff.mp hi
      exact (continuousWithinAt_rayMaxInUnit hX hV hVne hU hxy i).div
        ((continuous_apply i).comp continuous_fst).continuousWithinAt hxi.ne'
    exact hTendInf.congr' (hEqEv.mono fun _ h ↦ h.symm)

/-- Continuity of `D^{♮+}` on `nonnegNzDomain` (`manuscript_0419.tex:1545-1546`). -/
theorem continuousOn_DNatPlus {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ DNatPlus X Y P Q xy.1 xy.2)
      (nonnegNzDomain X Y P Q) := by
  rintro ⟨x, y⟩ hxy
  rw [ContinuousWithinAt]
  let S := nonnegNzDomain X Y P Q
  have hyS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.2.2.1 hxy.2.2.2.2
  by_cases hSF : (x, y) ∈ strongFrontier (pps X Y P Q)
  · have hDP0 : DNatPlus X Y P Q x y = 0 :=
      (DNatPlus_eq_zero_iff_mem_strongFrontier hX hV hVne hU hxy).mpr hSF
    rw [hDP0]
    obtain ⟨r₀, hr₀⟩ := hyS
    have hyr₀ : 0 < y r₀ := mem_supportIdx_iff.mp hr₀
    have hUnit0 : rayMaxOutUnit X Y P Q x y r₀ = 0 :=
      rayMaxOutUnit_eq_zero_of_mem_strongFrontier hX hV hVne hU hSF r₀
    have hTendUpper : Filter.Tendsto
        (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ rayMaxOutUnit X Y P Q xy.1 xy.2 r₀ / xy.2 r₀)
        (𝓝[S] (x, y)) (𝓝 0) := by
      have hNum := continuousWithinAt_rayMaxOutUnit hX hV hVne hU hxy r₀
      have hDen : ContinuousWithinAt (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ xy.2 r₀) S (x, y) :=
        ((continuous_apply r₀).comp continuous_snd).continuousWithinAt
      have hDiv := hNum.div hDen hyr₀.ne'
      change Filter.Tendsto (fun xy ↦ rayMaxOutUnit X Y P Q xy.1 xy.2 r₀ / xy.2 r₀)
        (𝓝[S] (x, y)) (𝓝 (rayMaxOutUnit X Y P Q x y r₀ / y r₀)) at hDiv
      rw [hUnit0, zero_div] at hDiv
      exact hDiv
    have hEvMem : ∀ᶠ xy in 𝓝[S] (x, y), xy ∈ S := eventually_mem_nhdsWithin
    have hEvPos : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y), 0 < xy.2 r₀ :=
      ((continuous_apply r₀).comp continuous_snd).continuousWithinAt.eventually (Ioi_mem_nhds hyr₀)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendUpper ?_ ?_
    · exact hEvMem.mono fun xy hxy' ↦ DNatPlus_nonneg hX hV hVne hU hxy'
    · filter_upwards [hEvMem, hEvPos] with xy hxy' hPos
      have h8 := lemma8 hX hV hVne hU hxy'
      dsimp only at h8
      rw [h8.2.2, ← rayMaxOut_eq_rayMaxOutUnit_div hX hV hVne hU hxy'.1 hPos]
      exact Finset.inf'_le (rayMaxOut X Y P Q xy.1 xy.2) (mem_supportIdx_iff.mpr hPos)
  · obtain ⟨rMin, hrMin, hrMinEq⟩ := Finset.exists_mem_eq_inf' hyS (rayMaxOut X Y P Q x y)
    have h8 := lemma8 hX hV hVne hU hxy
    dsimp only at h8
    have hDPEq : DNatPlus X Y P Q x y = (supportIdx y).inf' hyS (rayMaxOut X Y P Q x y) := h8.2.2
    have hyrMin : 0 < y rMin := mem_supportIdx_iff.mp hrMin
    have hEvMem : ∀ᶠ xy in 𝓝[S] (x, y), xy ∈ S := eventually_mem_nhdsWithin
    have hEvSub : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
        supportIdx y ⊆ supportIdx xy.2 := by
      have hAll : ∀ r ∈ supportIdx y,
          ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y), r ∈ supportIdx xy.2 := by
        intro r hr
        have hPos : 0 < y r := mem_supportIdx_iff.mp hr
        exact (((continuous_apply r).comp continuous_snd).continuousWithinAt.eventually
          (Ioi_mem_nhds hPos)).mono fun xy h ↦ mem_supportIdx_iff.mpr h
      rw [← Finset.eventually_all] at hAll
      exact hAll.mono fun xy h r hr ↦ h r hr
    have hTendMin : Filter.Tendsto
        (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ rayMaxOutUnit X Y P Q xy.1 xy.2 rMin / xy.2 rMin)
        (𝓝[S] (x, y)) (𝓝 (rayMaxOut X Y P Q x y rMin)) := by
      have hNum := continuousWithinAt_rayMaxOutUnit hX hV hVne hU hxy rMin
      have hDen : ContinuousWithinAt (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ xy.2 rMin) S (x, y) :=
        ((continuous_apply rMin).comp continuous_snd).continuousWithinAt
      rw [rayMaxOut_eq_rayMaxOutUnit_div hX hV hVne hU hxy.1 hyrMin]
      exact hNum.div hDen hyrMin.ne'
    have hEvMinLt : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
        rayMaxOutUnit X Y P Q xy.1 xy.2 rMin / xy.2 rMin < DNatPlus X Y P Q x y + 1 :=
      hTendMin.eventually (Iio_mem_nhds (by linarith [hDPEq, hrMinEq]))
    have hEvOffGt : ∀ r : Fin s, r ∉ supportIdx y →
        ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
          r ∈ supportIdx xy.2 →
          DNatPlus X Y P Q x y + 1 < rayMaxOutUnit X Y P Q xy.1 xy.2 r / xy.2 r := by
      intro r hrNot
      have hyr0 : y r = 0 := le_antisymm (not_lt.mp (by simpa using hrNot)) (hxy.2.2.2.1 r)
      have hUnitPos : 0 < rayMaxOutUnit X Y P Q x y r :=
        rayMaxOutUnit_pos_of_notMem_strongFrontier hX hV hVne hU hxy hSF r
      let c : ℝ := rayMaxOutUnit X Y P Q x y r / 2
      have hcPos : 0 < c := half_pos hUnitPos
      let B : ℝ := max 1 (DNatPlus X Y P Q x y + 1)
      have hBPos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hEvUnit : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
          c < rayMaxOutUnit X Y P Q xy.1 xy.2 r :=
        (continuousWithinAt_rayMaxOutUnit hX hV hVne hU hxy r).eventually
          (Ioi_mem_nhds (half_lt_self hUnitPos))
      have hEvY : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
          xy.2 r < c / B := by
        have hCont : ContinuousWithinAt (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ xy.2 r) S (x, y) :=
          ((continuous_apply r).comp continuous_snd).continuousWithinAt
        exact hCont.eventually (Iio_mem_nhds (by simpa [hyr0] using div_pos hcPos hBPos))
      filter_upwards [hEvUnit, hEvY] with xy hUgt hYlt hrMem
      have hxyPos : 0 < xy.2 r := mem_supportIdx_iff.mp hrMem
      have h1 : DNatPlus X Y P Q x y + 1 ≤ B := le_max_right _ _
      have h2 : B < rayMaxOutUnit X Y P Q xy.1 xy.2 r / xy.2 r := by
        rw [lt_div_iff₀ hxyPos]
        have h3 : B * xy.2 r < B * (c / B) := mul_lt_mul_of_pos_left hYlt hBPos
        have h4 : B * (c / B) = c := mul_div_cancel₀ c hBPos.ne'
        linarith
      exact lt_of_le_of_lt h1 h2
    have hEvAllOff : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
        ∀ r, r ∉ supportIdx y → r ∈ supportIdx xy.2 →
          DNatPlus X Y P Q x y + 1 < rayMaxOutUnit X Y P Q xy.1 xy.2 r / xy.2 r := by
      rw [Filter.eventually_all]
      intro r
      by_cases hr : r ∈ supportIdx y
      · exact Filter.Eventually.of_forall fun _ hNot ↦ absurd hr hNot
      · exact (hEvOffGt r hr).mono fun _ h _ ↦ h
    have hEqEv : ∀ᶠ xy : (Fin m → ℝ) × (Fin s → ℝ) in 𝓝[S] (x, y),
        DNatPlus X Y P Q xy.1 xy.2 =
          (supportIdx y).inf' hyS (fun r ↦ rayMaxOutUnit X Y P Q xy.1 xy.2 r / xy.2 r) := by
      filter_upwards [hEvMem, hEvSub, hEvMinLt, hEvAllOff] with xy hxy' hSub hMinLt hOffGt
      have h8' := lemma8 hX hV hVne hU hxy'
      dsimp only at h8'
      have hxyS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy'.2.2.2.1 hxy'.2.2.2.2
      have hSubEq : (supportIdx xy.2).inf' hxyS (rayMaxOut X Y P Q xy.1 xy.2) =
          (supportIdx xy.2).inf' hxyS (fun r ↦ rayMaxOutUnit X Y P Q xy.1 xy.2 r / xy.2 r) := by
        refine finset_inf'_congr_same hxyS fun r hr ↦ ?_
        exact rayMaxOut_eq_rayMaxOutUnit_div hX hV hVne hU hxy'.1 (mem_supportIdx_iff.mp hr)
      rw [h8'.2.2, hSubEq]
      refine finset_inf'_subset_eq hSub hyS hxyS _ ⟨rMin, hrMin, fun l hl ↦ ?_⟩
      obtain ⟨hl1, hl2⟩ := Finset.mem_sdiff.mp hl
      exact hMinLt.trans (hOffGt l hl2 hl1)
    have hTendInf : Filter.Tendsto
        (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦
          (supportIdx y).inf' hyS (fun r ↦ rayMaxOutUnit X Y P Q xy.1 xy.2 r / xy.2 r))
        (𝓝[S] (x, y)) (𝓝 (DNatPlus X Y P Q x y)) := by
      have hEqTarget : DNatPlus X Y P Q x y =
          (supportIdx y).inf' hyS (fun r ↦ rayMaxOutUnit X Y P Q x y r / y r) := by
        rw [hDPEq]
        refine finset_inf'_congr_same hyS fun r hr ↦ ?_
        exact rayMaxOut_eq_rayMaxOutUnit_div hX hV hVne hU hxy.1 (mem_supportIdx_iff.mp hr)
      rw [hEqTarget]
      refine ContinuousWithinAt.finset_inf'_apply hyS fun r hr ↦ ?_
      have hyr : 0 < y r := mem_supportIdx_iff.mp hr
      exact (continuousWithinAt_rayMaxOutUnit hX hV hVne hU hxy r).div
        ((continuous_apply r).comp continuous_snd).continuousWithinAt hyr.ne'
    exact hTendInf.congr' (hEqEv.mono fun _ h ↦ h.symm)

/-- Continuity of `F_S^♮` on `nonnegNzDomain` (`manuscript_0419.tex:1545-1546`). -/
theorem continuousOn_F_SNat {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ F_SNat X Y P Q xy.1 xy.2)
      (nonnegNzDomain X Y P Q) := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  let G : (Fin m → ℝ) × (Fin s → ℝ) → ℝ := fun xy ↦
    max (1 - DNatMinus X Y P Q xy.1 xy.2 / (m : ℝ))
      (1 / (1 + DNatPlus X Y P Q xy.1 xy.2 / (s : ℝ)))
  have hG : ContinuousOn G (nonnegNzDomain X Y P Q) := by
    have h1 : ContinuousOn (fun xy ↦ 1 - DNatMinus X Y P Q xy.1 xy.2 / (m : ℝ))
        (nonnegNzDomain X Y P Q) :=
      continuousOn_const.sub ((continuousOn_DNatMinus hX hV hVne hU).div_const (m : ℝ))
    have h2 : ContinuousOn (fun xy ↦ 1 / (1 + DNatPlus X Y P Q xy.1 xy.2 / (s : ℝ)))
        (nonnegNzDomain X Y P Q) :=
      continuousOn_const.div₀
        (continuousOn_const.add ((continuousOn_DNatPlus hX hV hVne hU).div_const (s : ℝ)))
        fun xy hxy ↦ (add_pos_of_pos_of_nonneg zero_lt_one
          (div_nonneg (DNatPlus_nonneg hX hV hVne hU hxy) hs.le)).ne'
    exact ContinuousOn.sup h1 h2
  exact hG.congr fun ⟨x, y⟩ hxy ↦ (lemma9 hX hV hVne hU hxy).1.1

/-- Continuity of `F_B^♮` on `nonnegNzDomain` (`manuscript_0419.tex:1545-1546`). -/
theorem continuousOn_F_BNat {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ F_BNat X Y P Q xy.1 xy.2)
      (nonnegNzDomain X Y P Q) := by
  have hs : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  let G : (Fin m → ℝ) × (Fin s → ℝ) → ℝ := fun xy ↦
    max (1 - DNatMinus X Y P Q xy.1 xy.2 / (m : ℝ))
      (1 - DNatPlus X Y P Q xy.1 xy.2 / ((s : ℝ) * (1 + DNatPlus X Y P Q xy.1 xy.2)))
  have hG : ContinuousOn G (nonnegNzDomain X Y P Q) := by
    have h1 : ContinuousOn (fun xy ↦ 1 - DNatMinus X Y P Q xy.1 xy.2 / (m : ℝ))
        (nonnegNzDomain X Y P Q) :=
      continuousOn_const.sub ((continuousOn_DNatMinus hX hV hVne hU).div_const (m : ℝ))
    have hDP := continuousOn_DNatPlus (Y := Y) hX hV hVne hU
    have h2 : ContinuousOn
        (fun xy ↦ 1 - DNatPlus X Y P Q xy.1 xy.2 / ((s : ℝ) * (1 + DNatPlus X Y P Q xy.1 xy.2)))
        (nonnegNzDomain X Y P Q) :=
      continuousOn_const.sub (hDP.div₀ (continuousOn_const.mul (continuousOn_const.add hDP))
        fun xy hxy ↦ (mul_pos hs (by linarith [DNatPlus_nonneg hX hV hVne hU hxy])).ne')
    exact ContinuousOn.sup h1 h2
  exact hG.congr fun ⟨x, y⟩ hxy ↦ (lemma9 hX hV hVne hU hxy).2.1

/-- Continuity of `D^-`, `D^+`, `F_S`, `F_B` on `posDomain`. -/
theorem continuousOn_posDomain_measures {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q) :
    ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ DMinus X Y P Q xy.1 xy.2)
        (posDomain X Y P Q) ∧
      ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ DPlus X Y P Q xy.1 xy.2)
        (posDomain X Y P Q) ∧
      ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ F_S X Y P Q xy.1 xy.2)
        (posDomain X Y P Q) ∧
      ContinuousOn (fun xy : (Fin m → ℝ) × (Fin s → ℝ) ↦ F_B X Y P Q xy.1 xy.2)
        (posDomain X Y P Q) := by
  have hSub := posDomain_subset_nonnegNzDomain X Y P Q
  refine ⟨(continuousOn_DNatMinus hX hV hVne hU).mono hSub |>.congr fun ⟨x, y⟩ h ↦ ?_,
    (continuousOn_DNatPlus hX hV hVne hU).mono hSub |>.congr fun ⟨x, y⟩ h ↦ ?_,
    (continuousOn_F_SNat hX hV hVne hU).mono hSub |>.congr fun ⟨x, y⟩ h ↦ ?_,
    (continuousOn_F_BNat hX hV hVne hU).mono hSub |>.congr fun ⟨x, y⟩ h ↦ ?_⟩
  · exact DMinus_eq_DNatMinus_of_pos X Y P Q y h.2.1
  · exact DPlus_eq_DNatPlus_of_pos X Y P Q x h.2.2
  · exact F_S_eq_F_SNat_of_pos X Y P Q h.2.1 h.2.2
  · exact F_B_eq_F_BNat_of_pos X Y P Q h.2.1 h.2.2

end DistanceAndMeasureContinuity

end Papers.arxiv_2404_14820
