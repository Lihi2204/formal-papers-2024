module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Papers.arxiv_2403_11526.Defs

import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Probability.Cdf
import TauCeti.Probability.Quantile
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Static Properties of Eulerian, Lagrangian, and Empirical Reconstructions

This module establishes the static analytical identities and estimates for the piecewise-constant
Eulerian and Lagrangian discrete densities, empirical and Eulerian probability measures, their
cumulative distributions and quantile pseudo-inverses, and exact total variations on $\mathbb{R}$.

## Main declarations

* `Papers.arxiv_2403_11526.integral_eulerianDensity_eq_one`,
  `Papers.arxiv_2403_11526.setIntegral_invLagrangianDensity_Icc`,
  `Papers.arxiv_2403_11526.setIntegral_abs_invLagrangianDensity_sub_Icc`: cell evaluation,
  pointwise bounds, unit mass of $\rho^{E,N}$, and $L^1([0, 1])$ identities for $y^{L,N}$.
* `Papers.arxiv_2403_11526.boundedVariationOn_eulerianDensity`,
  `Papers.arxiv_2403_11526.boundedVariationOn_lagrangianDensity`,
  `Papers.arxiv_2403_11526.eVariationOn_eulerianDensity_univ`,
  `Papers.arxiv_2403_11526.eVariationOn_lagrangianDensity_eq_eulerianDensity`: exact total
  variation formulas on $\mathbb{R}$ for $\rho^{E,N}$ and $\rho^{L,N}$.
* `Papers.arxiv_2403_11526.cumulDist_eulerianMeasure_apply`,
  `Papers.arxiv_2403_11526.lipschitzWith_one_cumulDist_eulerianMeasure`,
  `Papers.arxiv_2403_11526.pseudoInverse_eulerianMeasure_eq`,
  `Papers.arxiv_2403_11526.cumulDist_empiricalMeasure_apply`,
  `Papers.arxiv_2403_11526.pseudoInverse_empiricalMeasure_eq`,
  `Papers.arxiv_2403_11526.setIntegral_lagrangianDensity_eq_integral_sq`,
  `Papers.arxiv_2403_11526.wasserstein1_empiricalMeasure_eulerianMeasure`: explicit cumulative
  distribution and quantile formulas, Eulerian--Lagrangian composition and $L^2$ identities, and
  the exact 1-Wasserstein distance between $\rho^{D,N}$ and $\rho^{E,N}$.

## Source correspondence (`arXiv:2403.11526v1`)

* Inverse Lagrangian $L^1([0, 1])$ norm and $L^1([0, 1])$ difference
  identity.
* Discrete total variation formula and equality of
  Eulerian and Lagrangian total variations.
* Explicit cumulative distributions and pseudo-inverses and empirical--Eulerian $W_1$ distance.

## Formalization Notes

* In Eq. (3.10) (`main.tex:1267`), the identities
  $\rho^{L,N}(t, F_{\rho^{E,N}}(t, \xi)) = \rho^{E,N}(t, \xi)$ and
  $y^{L,N}(t, F_{\rho^{E,N}}(t, \xi)) = y^{E,N}(t, \xi)$ require $\xi \ge x_0^N(t)$: for
  $\xi < x_0^N(t)$, $F_{\rho^{E,N}}(t, \xi) = 0 \in [0, 1 / N)$ yields
  $\rho^{L,N}(t, 0) = \rho_0^N(t) > 0$ whereas $\rho^{E,N}(t, \xi) = 0$.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

/-! ### Private piecewise-constant step-sum infrastructure -/

private def stepSum (N : ℕ) (a : Fin (N + 1) → ℝ) (c : Fin N → ℝ) (ξ : ℝ) : ℝ :=
  ∑ j : Fin N, indicator (Ico (a j.castSucc) (a j.succ)) (fun _ ↦ c j) ξ

private def lagrangianGrid (N : ℕ) (i : Fin (N + 1)) : ℝ :=
  (i.val : ℝ) / N

private lemma strictMono_lagrangianGrid {N : ℕ} (hN : 0 < N) :
    StrictMono (lagrangianGrid N) := by
  intro i j hij
  dsimp [lagrangianGrid]
  have hlt : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
  exact div_lt_div_of_pos_right hlt (Nat.cast_pos.mpr hN)

private lemma lagrangianGrid_zero (N : ℕ) : lagrangianGrid N 0 = 0 := by
  simp [lagrangianGrid]

private lemma lagrangianGrid_last {N : ℕ} (hN : 0 < N) :
    lagrangianGrid N (Fin.last N) = 1 := by
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp [lagrangianGrid, hne]

private lemma lagrangianGrid_castSucc (N : ℕ) (j : Fin N) :
    lagrangianGrid N j.castSucc = (j.val : ℝ) / N := by
  simp [lagrangianGrid]

private lemma lagrangianGrid_succ (N : ℕ) (j : Fin N) :
    lagrangianGrid N j.succ = ((j.val : ℝ) + 1) / N := by
  simp [lagrangianGrid]

private lemma eulerianDensity_eq_stepSum (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) :
    eulerianDensity N x t ξ = stepSum N (x t) (discreteDensity N x t) ξ := by
  rw [eulerianDensity_apply, stepSum]

private lemma invEulerianDensity_eq_stepSum (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) :
    invEulerianDensity N x t ξ = stepSum N (x t) (invDiscreteDensity N x t) ξ := by
  rw [invEulerianDensity_apply, stepSum]

private lemma lagrangianDensity_eq_stepSum (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t z : ℝ) :
    lagrangianDensity N x t z = stepSum N (lagrangianGrid N) (discreteDensity N x t) z := by
  rw [lagrangianDensity_apply, stepSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lagrangianGrid_castSucc, lagrangianGrid_succ]

private lemma invLagrangianDensity_eq_stepSum (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t z : ℝ) :
    invLagrangianDensity N x t z = stepSum N (lagrangianGrid N) (invDiscreteDensity N x t) z := by
  rw [invLagrangianDensity_apply, stepSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lagrangianGrid_castSucc, lagrangianGrid_succ]

private lemma stepSum_of_mem_Ico {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (c : Fin N → ℝ) {j : Fin N} {ξ : ℝ} (hξ : ξ ∈ Ico (a j.castSucc) (a j.succ)) :
    stepSum N a c ξ = c j := by
  rw [stepSum, Finset.sum_eq_single j]
  · exact indicator_of_mem hξ _
  · intro k _ hkj
    refine indicator_of_notMem (fun hmem ↦ ?_) _
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hle : a k.succ ≤ a j.castSucc := ha.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      linarith [hmem.2, hξ.1]
    · have hle : a j.succ ≤ a k.castSucc := ha.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      linarith [hξ.2, hmem.1]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma stepSum_of_notMem_Ico {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (c : Fin N → ℝ) {ξ : ℝ} (hξ : ξ ∉ Ico (a 0) (a (Fin.last N))) :
    stepSum N a c ξ = 0 := by
  rw [stepSum]
  refine Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (fun hmem ↦ hξ ?_) _
  exact ⟨(ha.monotone (Fin.zero_le j.castSucc)).trans hmem.1,
    hmem.2.trans_le (ha.monotone (Fin.le_last j.succ))⟩

private lemma exists_mem_Ico_of_strictMono {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a)
    {ξ : ℝ} (hξ : ξ ∈ Ico (a 0) (a (Fin.last N))) :
    ∃ j : Fin N, ξ ∈ Ico (a j.castSucc) (a j.succ) := by
  induction N with
  | zero =>
    have heq : (0 : Fin 1) = Fin.last 0 := rfl
    rw [heq] at hξ
    exact absurd hξ.1 (not_le_of_gt hξ.2)
  | succ m ih =>
    rcases lt_or_ge ξ (a (Fin.last m).castSucc) with hlt | hge
    · let a' : Fin (m + 1) → ℝ := fun i ↦ a i.castSucc
      have ha' : StrictMono a' := fun i j hij ↦ ha (Fin.castSucc_lt_castSucc_iff.mpr hij)
      obtain ⟨j, hj⟩ := ih ha' ⟨hξ.1, hlt⟩
      refine ⟨j.castSucc, ?_⟩
      simpa [a', Fin.castSucc_succ] using hj
    · exact ⟨Fin.last m, hge, hξ.2⟩

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun ξ ↦ ∑ i ∈ s, f i ξ) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfn : (fun ξ ↦ ∑ j ∈ insert i s, f j ξ) = fun ξ ↦ f i ξ + ∑ j ∈ s, f j ξ :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hfn]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ ξ, ∑ i ∈ s, f i ξ) = ∑ i ∈ s, ∫ ξ, f i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfn : (fun ξ ↦ ∑ j ∈ insert i s, f j ξ) = fun ξ ↦ f i ξ + ∑ j ∈ s, f j ξ :=
      funext fun _ ↦ Finset.sum_insert hi
    rw [hfn, integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_finset_sum_real s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]

private lemma integrable_stepSum (N : ℕ) (a : Fin (N + 1) → ℝ) (c : Fin N → ℝ) :
    Integrable (stepSum N a c) volume := by
  unfold stepSum
  refine integrable_finset_sum_real _ fun j _ ↦ ?_
  exact (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico

private lemma integral_stepSum {N : ℕ} {a : Fin (N + 1) → ℝ} (ha : StrictMono a)
    (c : Fin N → ℝ) :
    ∫ ξ, stepSum N a c ξ = ∑ j : Fin N, c j * (a j.succ - a j.castSucc) := by
  unfold stepSum
  rw [integral_finset_sum_real _ fun j _ ↦
    (integrableOn_const measure_Ico_lt_top.ne).integrable_indicator measurableSet_Ico]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt : a j.castSucc < a j.succ := ha Fin.castSucc_lt_succ
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico,
    max_eq_left (sub_nonneg.mpr hlt.le), smul_eq_mul, mul_comm]

private lemma sum_fin_succ_sub_castSucc {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ j : Fin N, (f j.succ - f j.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp [Fin.last]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i ↦ f i.castSucc)
    simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hprev
    rw [hprev, Fin.succ_last]
    ring

private lemma eVariationOn_eq_edist_of_const_lt {s : Set ℝ} {p : ℝ} (hp : p ∈ s)
    (hmax : ∀ x ∈ s, x ≤ p) (hne : ∃ x₀ ∈ s, x₀ < p) {g : ℝ → ℝ} {v₀ : ℝ}
    (hg : ∀ x ∈ s, x < p → g x = v₀) :
    eVariationOn g s = edist (g p) v₀ := by
  refine le_antisymm ?_ ?_
  · rw [eVariationOn.eVariationOn_eq_strictMonoOn]
    refine iSup_le fun ⟨n, u, u_mono, u_mem⟩ ↦ ?_
    dsimp only
    cases n with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ]
      have hsum0 : ∑ i ∈ Finset.range m, edist (g (u (i + 1))) (g (u i)) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        have hi_le : i ≤ m + 1 := by omega
        have hi1_le : i + 1 ≤ m + 1 := by omega
        have hm1_le : m + 1 ≤ m + 1 := le_rfl
        have hu_top : u (m + 1) ≤ p := hmax _ (u_mem (m + 1) hm1_le)
        have hui1 : u (i + 1) < p := (u_mono hi1_le hm1_le (by omega)).trans_le hu_top
        have hui : u i < p := (u_mono hi_le hi1_le (by omega)).trans hui1
        rw [hg _ (u_mem _ hi1_le) hui1, hg _ (u_mem _ hi_le) hui, edist_self]
      rw [hsum0, zero_add]
      have hm_le : m ≤ m + 1 := by omega
      have hm1_le : m + 1 ≤ m + 1 := le_rfl
      have hu_top : u (m + 1) ≤ p := hmax _ (u_mem (m + 1) hm1_le)
      have hum : u m < p := (u_mono hm_le hm1_le (by omega)).trans_le hu_top
      rw [hg _ (u_mem m hm_le) hum]
      rcases hu_top.eq_or_lt with heq | hlt
      · rw [heq]
      · rw [hg _ (u_mem (m + 1) hm1_le) hlt, edist_self]
        exact bot_le
  · obtain ⟨x₀, hx₀, hlt⟩ := hne
    rw [← hg x₀ hx₀ hlt]
    exact eVariationOn.edist_le g hp hx₀

private lemma eVariationOn_stepSum_univ {N : ℕ} (hN : 0 < N) {a : Fin (N + 1) → ℝ}
    (ha : StrictMono a) (c : Fin N → ℝ) :
    eVariationOn (stepSum N a c) univ =
      ENNReal.ofReal
        (|c ⟨0, hN⟩| +
          (∑ j : Fin (N - 1),
            |c ⟨j.val + 1, by omega⟩ - c ⟨j.val, by omega⟩|) +
          |c ⟨N - 1, by omega⟩|) := by
  let f := stepSum N a c
  have h_univ : (univ : Set ℝ) = Iic (a 0) ∪ Ici (a 0) := (Iic_union_Ici).symm
  have h_split1 : eVariationOn f univ =
      eVariationOn f (Iic (a 0)) + eVariationOn f (Ici (a 0)) := by
    rw [h_univ]
    exact eVariationOn.union f
      ⟨(le_rfl : a 0 ∈ Iic (a 0)), fun _ hx ↦ hx⟩
      ⟨(le_rfl : a 0 ∈ Ici (a 0)), fun _ hx ↦ hx⟩
  have ha0N : a 0 ≤ a (Fin.last N) := ha.monotone (Fin.zero_le _)
  have h_ici : Ici (a 0) = Icc (a 0) (a (Fin.last N)) ∪ Ici (a (Fin.last N)) := by
    ext ξ
    simp only [mem_Ici, mem_union, mem_Icc]
    constructor
    · intro h
      rcases le_total ξ (a (Fin.last N)) with hle | hge
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr hge
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact ha0N.trans h
  have h_split2 : eVariationOn f (Ici (a 0)) =
      eVariationOn f (Icc (a 0) (a (Fin.last N))) + eVariationOn f (Ici (a (Fin.last N))) := by
    rw [h_ici]
    exact eVariationOn.union f
      ⟨⟨ha0N, le_rfl⟩, fun _ hx ↦ hx.2⟩
      ⟨(le_rfl : a (Fin.last N) ∈ Ici (a (Fin.last N))), fun _ hx ↦ hx⟩
  have h_right : eVariationOn f (Ici (a (Fin.last N))) = 0 := by
    rw [eVariationOn.eq_zero_iff]
    intro x hx y hy
    have hx0 : f x = 0 := stepSum_of_notMem_Ico ha c (fun h ↦ not_lt_of_ge hx h.2)
    have hy0 : f y = 0 := stepSum_of_notMem_Ico ha c (fun h ↦ not_lt_of_ge hy h.2)
    rw [hx0, hy0, edist_self]
  have h_left : eVariationOn f (Iic (a 0)) = ENNReal.ofReal |c ⟨0, hN⟩| := by
    have h0_eq : stepSum N a c (a 0) = c ⟨0, hN⟩ := by
      have hcast : (⟨0, hN⟩ : Fin N).castSucc = 0 := rfl
      refine stepSum_of_mem_Ico ha c (j := ⟨0, hN⟩) ?_
      rw [hcast]
      exact ⟨le_rfl, hcast ▸ ha Fin.castSucc_lt_succ⟩
    rw [eVariationOn_eq_edist_of_const_lt (s := Iic (a 0)) (le_rfl : a 0 ∈ Iic (a 0))
      (fun _ hx ↦ hx) ⟨a 0 - 1, by simp, by linarith⟩
      (fun x _ hlt ↦ stepSum_of_notMem_Ico ha c (fun h ↦ not_le_of_gt hlt h.1)),
      h0_eq, edist_dist, Real.dist_eq, sub_zero]
  let I : ℕ → ℝ := fun i ↦ a ⟨min i N, by omega⟩
  have hI_mono : Monotone I := fun i j hij ↦
    ha.monotone (Fin.mk_le_mk.mpr (min_le_min_right N hij))
  have hI0 : I 0 = a 0 := by simp [I]
  have hIN : I N = a (Fin.last N) := by simp [I, Fin.last]
  have h_mid_sum : eVariationOn f (Icc (a 0) (a (Fin.last N))) =
      ∑ i ∈ Finset.range N, eVariationOn f (Icc (I i) (I (i + 1))) := by
    rw [← hI0, ← hIN, ← eVariationOn.sum' f hI_mono]
  have h_cell : ∀ (i : ℕ) (hi : i < N),
      eVariationOn f (Icc (I i) (I (i + 1))) =
        edist (stepSum N a c (a ⟨i + 1, by omega⟩)) (c ⟨i, hi⟩) := by
    intro i hi
    let k : Fin N := ⟨i, hi⟩
    have hIi : I i = a k.castSucc := by simp [I, k, min_eq_left hi.le]
    have hIi1 : I (i + 1) = a k.succ := by simp [I, k, min_eq_left (by omega : i + 1 ≤ N)]
    have hlt : a k.castSucc < a k.succ := ha Fin.castSucc_lt_succ
    rw [hIi, hIi1]
    exact eVariationOn_eq_edist_of_const_lt (s := Icc (a k.castSucc) (a k.succ))
      ⟨hlt.le, le_rfl⟩ (fun _ hx ↦ hx.2) ⟨a k.castSucc, ⟨le_rfl, hlt.le⟩, hlt⟩
      (fun x hx hxlt ↦ stepSum_of_mem_Ico ha c ⟨hx.1, hxlt⟩)
  have h_range_split : ∑ i ∈ Finset.range N, eVariationOn f (Icc (I i) (I (i + 1))) =
      (∑ j : Fin (N - 1), ENNReal.ofReal |c ⟨j.val + 1, by omega⟩ - c ⟨j.val, by omega⟩|) +
        ENNReal.ofReal |c ⟨N - 1, by omega⟩| := by
    have hN_eq : N = (N - 1) + 1 := (Nat.sub_add_cancel hN).symm
    conv_lhs => rw [hN_eq, Finset.sum_range_succ]
    congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjN : j.val < N := by omega
      have hj1N : j.val + 1 < N := by omega
      rw [h_cell j.val hjN]
      let k1 : Fin N := ⟨j.val + 1, hj1N⟩
      have hk1_cast : k1.castSucc = ⟨j.val + 1, by omega⟩ := rfl
      have hfk1 : stepSum N a c (a ⟨j.val + 1, by omega⟩) = c k1 := by
        rw [← hk1_cast]
        exact stepSum_of_mem_Ico ha c ⟨le_rfl, ha Fin.castSucc_lt_succ⟩
      rw [hfk1, edist_dist, Real.dist_eq]
    · rw [h_cell (N - 1) (by omega)]
      have hlast : (⟨N - 1 + 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by
        ext
        simp [Fin.last]
        omega
      have hflast : stepSum N a c (a (Fin.last N)) = 0 :=
        stepSum_of_notMem_Ico ha c (fun h ↦ lt_irrefl _ h.2)
      rw [hlast, hflast, edist_dist, Real.dist_eq, zero_sub, abs_neg]
  rw [h_split1, h_split2, h_right, add_zero, h_left, h_mid_sum, h_range_split, ← add_assoc]
  have hsum_nonneg : 0 ≤ ∑ j : Fin (N - 1),
      |c ⟨j.val + 1, by omega⟩ - c ⟨j.val, by omega⟩| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
    ← ENNReal.ofReal_add (abs_nonneg _) hsum_nonneg,
    ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) hsum_nonneg) (abs_nonneg _)]

/-! ### Discrete, Eulerian, and Lagrangian evaluation, bounds, and $L^1$ identities -/

/-- Positivity of the discrete local density $\rho_j^N(t)$ when $N > 0$ and vehicle positions are
strictly increasing. -/
theorem discreteDensity_pos {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) (j : Fin N) :
    0 < discreteDensity N x t j := by
  rw [discreteDensity_apply]
  have hgap : 0 < x t j.succ - x t j.castSucc := sub_pos.mpr (hmono Fin.castSucc_lt_succ)
  exact div_pos (div_pos zero_lt_one (Nat.cast_pos.mpr hN)) hgap

/-- Positivity of the inverse discrete density $y_j^N(t)$ when $N > 0$ and vehicle positions are
strictly increasing. -/
theorem invDiscreteDensity_pos {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) (j : Fin N) :
    0 < invDiscreteDensity N x t j := by
  rw [invDiscreteDensity_apply]
  have hgap : 0 < x t j.succ - x t j.castSucc := sub_pos.mpr (hmono Fin.castSucc_lt_succ)
  exact div_pos hgap (div_pos zero_lt_one (Nat.cast_pos.mpr hN))

/-- Algebraic simplification $y_j^N(t) = N (x_{j+1}(t) - x_j(t))$ of the inverse discrete
density. -/
theorem invDiscreteDensity_eq_mul_sub (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) (j : Fin N) :
    invDiscreteDensity N x t j = (N : ℝ) * (x t j.succ - x t j.castSucc) := by
  rw [invDiscreteDensity_apply, one_div, div_inv_eq_mul, mul_comm]

/-- Product identity $\rho_j^N(t) y_j^N(t) = 1$ for $N > 0$ and strictly increasing vehicle
positions. -/
theorem discreteDensity_mul_invDiscreteDensity {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ}
    {t : ℝ} (hmono : StrictMono (x t)) (j : Fin N) :
    discreteDensity N x t j * invDiscreteDensity N x t j = 1 := by
  rw [invDiscreteDensity_eq_one_div_discreteDensity,
    mul_one_div_cancel (discreteDensity_pos hN hmono j).ne']

/-- Under minimum inter-vehicle spacing $x_{j+1}(t) - x_j(t) \ge 1 / N$ with $N > 0$, every
discrete density satisfies $\rho_j^N(t) \le 1$. -/
theorem discreteDensity_le_one {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hx : IsInitialVehicleConfig N (x t)) (j : Fin N) :
    discreteDensity N x t j ≤ 1 := by
  rw [discreteDensity_apply]
  have hgap : (1 : ℝ) / N ≤ x t j.succ - x t j.castSucc :=
    (isInitialVehicleConfig_iff N (x t)).mp hx j
  have hpos : (0 : ℝ) < (1 : ℝ) / N := div_pos zero_lt_one (Nat.cast_pos.mpr hN)
  exact div_le_one_of_le₀ hgap (hpos.le.trans hgap)

/-- Under minimum inter-vehicle spacing $x_{j+1}(t) - x_j(t) \ge 1 / N$ with $N > 0$, every
inverse discrete density satisfies $1 \le y_j^N(t)$. -/
theorem one_le_invDiscreteDensity {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hx : IsInitialVehicleConfig N (x t)) (j : Fin N) :
    1 ≤ invDiscreteDensity N x t j := by
  rw [invDiscreteDensity_apply]
  have hpos : (0 : ℝ) < (1 : ℝ) / N := div_pos zero_lt_one (Nat.cast_pos.mpr hN)
  exact (one_le_div hpos).mpr ((isInitialVehicleConfig_iff N (x t)).mp hx j)

/-- Pointwise evaluation of `eulerianDensity` on the $j$-th vehicle cell $[x_j(t), x_{j+1}(t))$. -/
theorem eulerianDensity_of_mem_Ico {N : ℕ} {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ}
    (hmono : StrictMono (x t)) {j : Fin N} (hξ : ξ ∈ Ico (x t j.castSucc) (x t j.succ)) :
    eulerianDensity N x t ξ = discreteDensity N x t j := by
  rw [eulerianDensity_eq_stepSum]
  exact stepSum_of_mem_Ico hmono (discreteDensity N x t) hξ

/-- Vanishing of `eulerianDensity` outside $[x_0(t), x_N(t))$. -/
theorem eulerianDensity_of_notMem_Ico {N : ℕ} {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ}
    (hmono : StrictMono (x t)) (hξ : ξ ∉ Ico (x t 0) (x t (Fin.last N))) :
    eulerianDensity N x t ξ = 0 := by
  rw [eulerianDensity_eq_stepSum]
  exact stepSum_of_notMem_Ico hmono (discreteDensity N x t) hξ

/-- Vanishing of `eulerianDensity` to the left of $x_0(t)$. -/
theorem eulerianDensity_of_lt_first {N : ℕ} {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ}
    (hmono : StrictMono (x t)) (hξ : ξ < x t 0) :
    eulerianDensity N x t ξ = 0 :=
  eulerianDensity_of_notMem_Ico hmono (fun h ↦ not_le_of_gt hξ h.1)

/-- Vanishing of `eulerianDensity` on $[x_N(t), +\infty)$. -/
theorem eulerianDensity_of_last_le {N : ℕ} {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ}
    (hmono : StrictMono (x t)) (hξ : x t (Fin.last N) ≤ ξ) :
    eulerianDensity N x t ξ = 0 :=
  eulerianDensity_of_notMem_Ico hmono (fun h ↦ not_lt_of_ge hξ h.2)

/-- Pointwise evaluation of `invEulerianDensity` on $[x_j(t), x_{j+1}(t))$. -/
theorem invEulerianDensity_of_mem_Ico {N : ℕ} {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ}
    (hmono : StrictMono (x t)) {j : Fin N} (hξ : ξ ∈ Ico (x t j.castSucc) (x t j.succ)) :
    invEulerianDensity N x t ξ = invDiscreteDensity N x t j := by
  rw [invEulerianDensity_eq_stepSum]
  exact stepSum_of_mem_Ico hmono (invDiscreteDensity N x t) hξ

/-- Vanishing of `invEulerianDensity` outside $[x_0(t), x_N(t))$. -/
theorem invEulerianDensity_of_notMem_Ico {N : ℕ} {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ}
    (hmono : StrictMono (x t)) (hξ : ξ ∉ Ico (x t 0) (x t (Fin.last N))) :
    invEulerianDensity N x t ξ = 0 := by
  rw [invEulerianDensity_eq_stepSum]
  exact stepSum_of_notMem_Ico hmono (invDiscreteDensity N x t) hξ

/-- Pointwise evaluation of `lagrangianDensity` on $[j / N, (j + 1) / N)$. -/
theorem lagrangianDensity_of_mem_Ico {N : ℕ} (hN : 0 < N) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ)
    {j : Fin N} {z : ℝ} (hz : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    lagrangianDensity N x t z = discreteDensity N x t j := by
  rw [lagrangianDensity_eq_stepSum]
  refine stepSum_of_mem_Ico (strictMono_lagrangianGrid hN) (discreteDensity N x t) ?_
  rwa [lagrangianGrid_castSucc, lagrangianGrid_succ]

/-- Vanishing of `lagrangianDensity` outside $[0, 1)$ when $N > 0$. -/
theorem lagrangianDensity_of_notMem_Ico {N : ℕ} (hN : 0 < N) (x : ℝ → Fin (N + 1) → ℝ)
    (t : ℝ) {z : ℝ} (hz : z ∉ Ico (0 : ℝ) 1) :
    lagrangianDensity N x t z = 0 := by
  rw [lagrangianDensity_eq_stepSum]
  refine stepSum_of_notMem_Ico (strictMono_lagrangianGrid hN) (discreteDensity N x t) ?_
  rwa [lagrangianGrid_zero, lagrangianGrid_last hN]

/-- Pointwise evaluation of `invLagrangianDensity` on $[j / N, (j + 1) / N)$. -/
theorem invLagrangianDensity_of_mem_Ico {N : ℕ} (hN : 0 < N) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ)
    {j : Fin N} {z : ℝ} (hz : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    invLagrangianDensity N x t z = invDiscreteDensity N x t j := by
  rw [invLagrangianDensity_eq_stepSum]
  refine stepSum_of_mem_Ico (strictMono_lagrangianGrid hN) (invDiscreteDensity N x t) ?_
  rwa [lagrangianGrid_castSucc, lagrangianGrid_succ]

/-- Vanishing of `invLagrangianDensity` outside $[0, 1)$ when $N > 0$. -/
theorem invLagrangianDensity_of_notMem_Ico {N : ℕ} (hN : 0 < N) (x : ℝ → Fin (N + 1) → ℝ)
    (t : ℝ) {z : ℝ} (hz : z ∉ Ico (0 : ℝ) 1) :
    invLagrangianDensity N x t z = 0 := by
  rw [invLagrangianDensity_eq_stepSum]
  refine stepSum_of_notMem_Ico (strictMono_lagrangianGrid hN) (invDiscreteDensity N x t) ?_
  rwa [lagrangianGrid_zero, lagrangianGrid_last hN]

/-- Non-negativity of `eulerianDensity` when $N > 0$ and vehicle positions are strictly
increasing. -/
theorem eulerianDensity_nonneg {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) (ξ : ℝ) :
    0 ≤ eulerianDensity N x t ξ := by
  rw [eulerianDensity_apply]
  exact Finset.sum_nonneg fun j _ ↦
    indicator_nonneg (fun _ _ ↦ (discreteDensity_pos hN hmono j).le) ξ

/-- Upper bound $\rho^{E,N}(t, \xi) \le 1$ under `IsInitialVehicleConfig N (x t)` with $N > 0$. -/
theorem eulerianDensity_le_one {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hx : IsInitialVehicleConfig N (x t)) (ξ : ℝ) :
    eulerianDensity N x t ξ ≤ 1 := by
  have hmono := hx.strictMono hN
  by_cases hξ : ξ ∈ Ico (x t 0) (x t (Fin.last N))
  · obtain ⟨j, hj⟩ := exists_mem_Ico_of_strictMono hmono hξ
    rw [eulerianDensity_of_mem_Ico hmono hj]
    exact discreteDensity_le_one hN hx j
  · rw [eulerianDensity_of_notMem_Ico hmono hξ]
    exact zero_le_one

/-- Membership $\rho^{E,N}(t, \xi) \in [0, 1]$ under `IsInitialVehicleConfig N (x t)` with
$N > 0$. -/
theorem eulerianDensity_mem_Icc {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hx : IsInitialVehicleConfig N (x t)) (ξ : ℝ) :
    eulerianDensity N x t ξ ∈ Icc 0 1 :=
  ⟨eulerianDensity_nonneg hN (hx.strictMono hN) ξ, eulerianDensity_le_one hN hx ξ⟩

/-- Non-negativity of `lagrangianDensity` when $N > 0$ and vehicle positions are strictly
increasing. -/
theorem lagrangianDensity_nonneg {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) (z : ℝ) :
    0 ≤ lagrangianDensity N x t z := by
  rw [lagrangianDensity_apply]
  exact Finset.sum_nonneg fun j _ ↦
    indicator_nonneg (fun _ _ ↦ (discreteDensity_pos hN hmono j).le) z

/-- Upper bound $\rho^{L,N}(t, z) \le 1$ under `IsInitialVehicleConfig N (x t)` with $N > 0$. -/
theorem lagrangianDensity_le_one {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hx : IsInitialVehicleConfig N (x t)) (z : ℝ) :
    lagrangianDensity N x t z ≤ 1 := by
  by_cases hz : z ∈ Ico (0 : ℝ) 1
  · have hz' : z ∈ Ico (lagrangianGrid N 0) (lagrangianGrid N (Fin.last N)) := by
      rwa [lagrangianGrid_zero, lagrangianGrid_last hN]
    obtain ⟨j, hj⟩ := exists_mem_Ico_of_strictMono (strictMono_lagrangianGrid hN) hz'
    rw [lagrangianGrid_castSucc, lagrangianGrid_succ] at hj
    rw [lagrangianDensity_of_mem_Ico hN x t hj]
    exact discreteDensity_le_one hN hx j
  · rw [lagrangianDensity_of_notMem_Ico hN x t hz]
    exact zero_le_one

/-- Lebesgue integrability of `eulerianDensity` on $\mathbb{R}$. -/
theorem integrable_eulerianDensity (N : ℕ) (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    Integrable (eulerianDensity N x t) volume := by
  have hfn : eulerianDensity N x t = stepSum N (x t) (discreteDensity N x t) :=
    funext (eulerianDensity_eq_stepSum N x t)
  rw [hfn]
  exact integrable_stepSum N (x t) (discreteDensity N x t)

/-- Unit total mass $\int_{\mathbb{R}} \rho^{E,N}(t, \xi)\,d\xi = 1$ of the Eulerian discrete
density when $N > 0$ and vehicle positions are strictly increasing. -/
theorem integral_eulerianDensity_eq_one {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) :
    ∫ ξ, eulerianDensity N x t ξ = 1 := by
  have hfn : eulerianDensity N x t = stepSum N (x t) (discreteDensity N x t) :=
    funext (eulerianDensity_eq_stepSum N x t)
  rw [hfn, integral_stepSum hmono]
  have hterm : ∀ j : Fin N,
      discreteDensity N x t j * (x t j.succ - x t j.castSucc) = (1 : ℝ) / N := fun j ↦ by
    rw [discreteDensity_apply,
      div_mul_cancel₀ _ (sub_pos.mpr (hmono Fin.castSucc_lt_succ)).ne']
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')

/-- Integral of the inverse Lagrangian density $y^{L,N}(t, \cdot)$ on $[0, 1]$ equals the vehicle
support span $x_N(t) - x_0(t)$ when $N > 0$. -/
theorem setIntegral_invLagrangianDensity_Icc {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    ∫ z in Icc (0 : ℝ) 1, invLagrangianDensity N x t z = x t (Fin.last N) - x t 0 := by
  have heq : ∫ z in Icc (0 : ℝ) 1, invLagrangianDensity N x t z =
      ∫ z, stepSum N (lagrangianGrid N) (invDiscreteDensity N x t) z := by
    rw [← setIntegral_congr_set Ico_ae_eq_Icc]
    have hind : indicator (Ico (0 : ℝ) 1) (invLagrangianDensity N x t) =
        fun z ↦ stepSum N (lagrangianGrid N) (invDiscreteDensity N x t) z := by
      ext z
      by_cases hz : z ∈ Ico (0 : ℝ) 1
      · rw [indicator_of_mem hz, invLagrangianDensity_eq_stepSum]
      · rw [indicator_of_notMem hz, ← invLagrangianDensity_eq_stepSum,
          invLagrangianDensity_of_notMem_Ico hN x t hz]
    rw [← integral_indicator measurableSet_Ico, hind]
  rw [heq, integral_stepSum (strictMono_lagrangianGrid hN)]
  have hterm : ∀ j : Fin N,
      invDiscreteDensity N x t j *
          (lagrangianGrid N j.succ - lagrangianGrid N j.castSucc) =
        x t j.succ - x t j.castSucc := fun j ↦ by
    have hlen : lagrangianGrid N j.succ - lagrangianGrid N j.castSucc = (1 : ℝ) / N := by
      rw [lagrangianGrid_succ, lagrangianGrid_castSucc]
      ring
    rw [hlen, invDiscreteDensity_apply,
      div_mul_cancel₀ _ (one_div_ne_zero (Nat.cast_ne_zero.mpr hN.ne'))]
  simp_rw [hterm]
  exact sum_fin_succ_sub_castSucc (x t)

/-- $L^1([0, 1])$ norm identity $\|y^{L,N}(t)\|_{L^1([0, 1])} = x_N(t) - x_0(t)$ when $N > 0$ and
vehicle positions are strictly increasing. -/
theorem setIntegral_abs_invLagrangianDensity_Icc {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) :
    ∫ z in Icc (0 : ℝ) 1, |invLagrangianDensity N x t z| = x t (Fin.last N) - x t 0 := by
  have hcongr : ∫ z in Icc (0 : ℝ) 1, |invLagrangianDensity N x t z| =
      ∫ z in Icc (0 : ℝ) 1, invLagrangianDensity N x t z := by
    refine setIntegral_congr_fun measurableSet_Icc fun z _ ↦ abs_of_nonneg ?_
    rw [invLagrangianDensity_apply]
    exact Finset.sum_nonneg fun j _ ↦
      indicator_nonneg (fun _ _ ↦ (invDiscreteDensity_pos hN hmono j).le) z
  rw [hcongr, setIntegral_invLagrangianDensity_Icc hN x t]

/-- $L^1([0, 1])$ difference identity
$\int_{[0, 1]} |y^{L,N}(t, z) - \tilde{y}^{L,N}(t, z)|\,dz =
  \frac{1}{N} \sum_{j=0}^{N-1} |y_j^N(t) - \tilde{y}_j^N(t)|$ for $N > 0$. -/
theorem setIntegral_abs_invLagrangianDensity_sub_Icc {N : ℕ} (hN : 0 < N)
    (x xTilde : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    ∫ z in Icc (0 : ℝ) 1, |invLagrangianDensity N x t z - invLagrangianDensity N xTilde t z| =
      (1 / (N : ℝ)) *
        ∑ j : Fin N, |invDiscreteDensity N x t j - invDiscreteDensity N xTilde t j| := by
  let d : Fin N → ℝ := fun j ↦ |invDiscreteDensity N x t j - invDiscreteDensity N xTilde t j|
  have hfn : ∀ z : ℝ,
      |invLagrangianDensity N x t z - invLagrangianDensity N xTilde t z| =
        stepSum N (lagrangianGrid N) d z := by
    intro z
    by_cases hz : z ∈ Ico (0 : ℝ) 1
    · have hz' : z ∈ Ico (lagrangianGrid N 0) (lagrangianGrid N (Fin.last N)) := by
        rwa [lagrangianGrid_zero, lagrangianGrid_last hN]
      obtain ⟨j, hj⟩ := exists_mem_Ico_of_strictMono (strictMono_lagrangianGrid hN) hz'
      have hj' : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) := by
        rwa [lagrangianGrid_castSucc, lagrangianGrid_succ] at hj
      rw [invLagrangianDensity_of_mem_Ico hN x t hj',
        invLagrangianDensity_of_mem_Ico hN xTilde t hj',
        stepSum_of_mem_Ico (strictMono_lagrangianGrid hN) d hj]
    · have hz' : z ∉ Ico (lagrangianGrid N 0) (lagrangianGrid N (Fin.last N)) := by
        rwa [lagrangianGrid_zero, lagrangianGrid_last hN]
      rw [invLagrangianDensity_of_notMem_Ico hN x t hz,
        invLagrangianDensity_of_notMem_Ico hN xTilde t hz, sub_self, abs_zero,
        stepSum_of_notMem_Ico (strictMono_lagrangianGrid hN) d hz']
  have heq : ∫ z in Icc (0 : ℝ) 1,
        |invLagrangianDensity N x t z - invLagrangianDensity N xTilde t z| =
      ∫ z, stepSum N (lagrangianGrid N) d z := by
    rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Ico (0 : ℝ) 1
    · rw [indicator_of_mem hz, hfn z]
    · have hz' : z ∉ Ico (lagrangianGrid N 0) (lagrangianGrid N (Fin.last N)) := by
        rwa [lagrangianGrid_zero, lagrangianGrid_last hN]
      rw [indicator_of_notMem hz, stepSum_of_notMem_Ico (strictMono_lagrangianGrid hN) d hz']
  rw [heq, integral_stepSum (strictMono_lagrangianGrid hN), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlen : lagrangianGrid N j.succ - lagrangianGrid N j.castSucc = 1 / (N : ℝ) := by
    rw [lagrangianGrid_succ, lagrangianGrid_castSucc]
    ring
  rw [hlen, mul_comm]

/-- $L^1([0, 1])$ difference of inverse Lagrangian densities expressed directly in terms of
inter-vehicle gap differences:
$\int_{[0, 1]} |y^{L,N}(t, z) - \tilde{y}^{L,N}(t, z)|\,dz =
  \sum_{j=0}^{N-1} |(x_{j+1}(t) - x_j(t)) - (\tilde{x}_{j+1}(t) - \tilde{x}_j(t))|$. -/
theorem setIntegral_abs_invLagrangianDensity_sub_eq_sum_gap_diff {N : ℕ} (hN : 0 < N)
    (x xTilde : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    ∫ z in Icc (0 : ℝ) 1, |invLagrangianDensity N x t z - invLagrangianDensity N xTilde t z| =
      ∑ j : Fin N, |x t j.succ - x t j.castSucc - (xTilde t j.succ - xTilde t j.castSucc)| := by
  rw [setIntegral_abs_invLagrangianDensity_sub_Icc hN x xTilde t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [invDiscreteDensity_eq_mul_sub, invDiscreteDensity_eq_mul_sub, ← mul_sub, abs_mul,
    abs_of_pos hN_pos, ← mul_assoc, one_div_mul_cancel hN_pos.ne', one_mul]

/-! ### Exact total variation formulas on $\mathbb{R}$ -/

/-- Exact extended total variation of `eulerianDensity` on $\mathbb{R}$ when $N > 0$ and vehicle
positions are strictly increasing. -/
theorem eVariationOn_eulerianDensity_univ {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ}
    {t : ℝ} (hmono : StrictMono (x t)) :
    eVariationOn (eulerianDensity N x t) univ =
      ENNReal.ofReal
        (discreteDensity N x t ⟨0, hN⟩ +
          (∑ j : Fin (N - 1),
            |discreteDensity N x t ⟨j.val + 1, by omega⟩ -
              discreteDensity N x t ⟨j.val, by omega⟩|) +
          discreteDensity N x t ⟨N - 1, by omega⟩) := by
  have hfn : eulerianDensity N x t = stepSum N (x t) (discreteDensity N x t) :=
    funext (eulerianDensity_eq_stepSum N x t)
  rw [hfn, eVariationOn_stepSum_univ hN hmono,
    abs_of_pos (discreteDensity_pos hN hmono ⟨0, hN⟩),
    abs_of_pos (discreteDensity_pos hN hmono ⟨N - 1, by omega⟩)]

/-- Exact extended total variation of `lagrangianDensity` on $\mathbb{R}$ when $N > 0$ and vehicle
positions are strictly increasing. -/
theorem eVariationOn_lagrangianDensity_univ {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ}
    {t : ℝ} (hmono : StrictMono (x t)) :
    eVariationOn (lagrangianDensity N x t) univ =
      ENNReal.ofReal
        (discreteDensity N x t ⟨0, hN⟩ +
          (∑ j : Fin (N - 1),
            |discreteDensity N x t ⟨j.val + 1, by omega⟩ -
              discreteDensity N x t ⟨j.val, by omega⟩|) +
          discreteDensity N x t ⟨N - 1, by omega⟩) := by
  have hfn : lagrangianDensity N x t =
      stepSum N (lagrangianGrid N) (discreteDensity N x t) :=
    funext (lagrangianDensity_eq_stepSum N x t)
  rw [hfn, eVariationOn_stepSum_univ hN (strictMono_lagrangianGrid hN),
    abs_of_pos (discreteDensity_pos hN hmono ⟨0, hN⟩),
    abs_of_pos (discreteDensity_pos hN hmono ⟨N - 1, by omega⟩)]

/-- Exact equality $\mathrm{TV}(\rho^{L,N}(t); \mathbb{R}) = \mathrm{TV}(\rho^{E,N}(t); \mathbb{R})$
between the total variations of the Lagrangian and Eulerian discrete densities on $\mathbb{R}$. -/
theorem eVariationOn_lagrangianDensity_eq_eulerianDensity {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) :
    eVariationOn (lagrangianDensity N x t) univ =
      eVariationOn (eulerianDensity N x t) univ := by
  rw [eVariationOn_lagrangianDensity_univ hN hmono, eVariationOn_eulerianDensity_univ hN hmono]

/-- Bounded variation on $\mathbb{R}$ of the Eulerian discrete density when $N > 0$ and vehicle
positions are strictly increasing. -/
theorem boundedVariationOn_eulerianDensity {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ}
    {t : ℝ} (hmono : StrictMono (x t)) :
    BoundedVariationOn (eulerianDensity N x t) univ := by
  rw [BoundedVariationOn, eVariationOn_eulerianDensity_univ hN hmono]
  exact ENNReal.ofReal_ne_top

/-- Bounded variation on $\mathbb{R}$ of the Lagrangian discrete density when $N > 0$. -/
theorem boundedVariationOn_lagrangianDensity {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t : ℝ) :
    BoundedVariationOn (lagrangianDensity N x t) univ := by
  have hfn : lagrangianDensity N x t =
      stepSum N (lagrangianGrid N) (discreteDensity N x t) :=
    funext (lagrangianDensity_eq_stepSum N x t)
  rw [BoundedVariationOn, hfn, eVariationOn_stepSum_univ hN (strictMono_lagrangianGrid hN)]
  exact ENNReal.ofReal_ne_top

/-! ### Eulerian cumulative distribution, pseudo-inverse, and pushforward identities -/

private lemma sum_ite_fin {N : ℕ} (j : Fin N) (c : ℝ) :
    ((∑ k : Fin N, if k < j then c else 0) = (j.val : ℝ) * c) ∧
      ((∑ k : Fin N, if k ≤ j then c else 0) = ((j.val : ℝ) + 1) * c) := by
  constructor
  · simp_rw [Fin.lt_def, Fin.sum_univ_eq_sum_range (fun k ↦ if k < j.val then c else 0) N,
      ← Finset.sum_filter, show (Finset.range N).filter (· < j.val) = Finset.range j.val from by
        ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · simp_rw [Fin.le_def, Fin.sum_univ_eq_sum_range (fun k ↦ if k ≤ j.val then c else 0) N,
      ← Finset.sum_filter, show (Finset.range N).filter (· ≤ j.val) = Finset.range (j.val + 1)
        from by ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

private lemma sum_indicator_disj_grid {N : ℕ} (j : Fin N) {z : ℝ} (f : Fin N → ℝ)
    (hz : z ∈ Ioc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    (∑ k : Fin N, indicator (Ioc ((k.val : ℝ) / N) (((k.val : ℝ) + 1) / N)) (fun _ ↦ f k) z) =
      f j := by
  rw [Finset.sum_eq_single j (fun k _ hkj ↦ indicator_of_notMem (fun hm ↦ by
    have hle : ∀ {p q : Fin N}, p < q → ((p.val : ℝ) + 1) / N ≤ (q.val : ℝ) / N := fun h ↦
      div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)
    rcases lt_or_gt_of_ne hkj with hk | hk <;> linarith [hle hk, hm.1, hm.2, hz.1, hz.2]) _)
    (fun hm ↦ absurd (Finset.mem_univ j) hm), indicator_of_mem hz]

private lemma one_div_N_div_discreteDensity {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) (j : Fin N) :
    ((1 : ℝ) / N) / discreteDensity N x t j = x t j.succ - x t j.castSucc := by
  have hgap := (sub_pos.mpr (hmono (Fin.castSucc_lt_succ (i := j)))).ne'
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'; rw [discreteDensity_apply]; field_simp

private lemma exists_lagrangianGrid_mem_Ico {N : ℕ} (hN : 0 < N) {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    ∃ j : Fin N, z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) := by
  obtain ⟨j, hj⟩ := exists_mem_Ico_of_strictMono (strictMono_lagrangianGrid hN)
    ⟨(lagrangianGrid_zero N).symm ▸ hz.1, (lagrangianGrid_last hN).symm ▸ hz.2⟩
  exact ⟨j, by rwa [lagrangianGrid_castSucc, lagrangianGrid_succ] at hj⟩

private lemma pseudoInverse_eq_of_le {μ : Measure ℝ} {z ξ₀ : ℝ} (h1 : z ≤ cumulDist μ ξ₀)
    (h2 : ∀ ξ, z ≤ cumulDist μ ξ → ξ₀ ≤ ξ) : pseudoInverse μ z = ξ₀ := by
  rw [pseudoInverse_apply]; exact le_antisymm (csInf_le ⟨ξ₀, h2⟩ h1) (le_csInf ⟨ξ₀, h1⟩ h2)

private lemma cumulDist_eulerianMeasure_eq_setIntegral_Iic {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) (ξ : ℝ) :
    cumulDist (eulerianMeasure N x t) ξ = ∫ y in Iic ξ, eulerianDensity N x t y := by
  have := isProbabilityMeasure_eulerianMeasure hN x t hmono
  rw [cumulDist_eq_measureReal_Iic, measureReal_def, eulerianMeasure_apply_set N x t
      measurableSet_Iic, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_eulerianDensity N x t).integrableOn
      (Eventually.of_forall fun y ↦ eulerianDensity_nonneg hN hmono y),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun y _ ↦
      eulerianDensity_nonneg hN hmono y)]

/-- The cumulative distribution of `eulerianMeasure N x t` vanishes strictly to the left of
$x_0(t)$ when $N > 0$ and vehicle positions are strictly increasing. -/
theorem cumulDist_eulerianMeasure_eq_zero_of_lt {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t)) (hξ : ξ < x t 0) :
    cumulDist (eulerianMeasure N x t) ξ = 0 := by
  rw [cumulDist_eulerianMeasure_eq_setIntegral_Iic hN hmono ξ,
    setIntegral_congr_fun measurableSet_Iic (g := 0) fun y hy ↦
      eulerianDensity_of_lt_first hmono (lt_of_le_of_lt hy hξ)]; simp

/-- The cumulative distribution of `eulerianMeasure N x t` equals $1$ on $[x_N(t), +\infty)$ when
$N > 0$ and vehicle positions are strictly increasing. -/
theorem cumulDist_eulerianMeasure_eq_one_of_le {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t))
    (hξ : x t (Fin.last N) ≤ ξ) :
    cumulDist (eulerianMeasure N x t) ξ = 1 := by
  rw [cumulDist_eulerianMeasure_eq_setIntegral_Iic hN hmono ξ,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      eulerianDensity_of_last_le hmono (hξ.trans (not_le.mp hy).le),
    integral_eulerianDensity_eq_one hN hmono]

private lemma cumulDist_eulerianMeasure_of_mem_Ico {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t)) {j : Fin N}
    (hξ : ξ ∈ Ico (x t j.castSucc) (x t j.succ)) :
    cumulDist (eulerianMeasure N x t) ξ =
      (j.val : ℝ) / N + discreteDensity N x t j * (ξ - x t j.castSucc) := by
  rw [cumulDist_eulerianMeasure_eq_setIntegral_Iic hN hmono ξ,
    ← integral_indicator measurableSet_Iic,
    show indicator (Iic ξ) (eulerianDensity N x t) = fun y ↦ ∑ k : Fin N,
      indicator (Ico (x t k.castSucc) (x t k.succ) ∩ Iic ξ)
        (fun _ ↦ discreteDensity N x t k) y from funext fun y ↦ by
      by_cases hy : y ∈ Iic ξ
      · rw [indicator_of_mem hy, eulerianDensity_apply]; exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases hk : y ∈ Ico (x t k.castSucc) (x t k.succ) <;> simp [hk, hy]
      · simp [hy],
    integral_finset_sum_real Finset.univ fun k _ ↦ (integrableOn_const
      ((measure_mono inter_subset_left).trans_lt measure_Ico_lt_top).ne).integrable_indicator
      (measurableSet_Ico.inter measurableSet_Iic)]
  have hterm : ∀ k : Fin N, ∫ y, indicator (Ico (x t k.castSucc) (x t k.succ) ∩ Iic ξ)
        (fun _ ↦ discreteDensity N x t k) y = (if k < j then (1 : ℝ) / N else 0) +
        (if k = j then discreteDensity N x t j * (ξ - x t j.castSucc) else 0) := fun k ↦ by
    rw [integral_indicator (measurableSet_Ico.inter measurableSet_Iic), setIntegral_const]
    rcases lt_trichotomy k j with hlt | rfl | hgt
    · have hgap := sub_pos.mpr (hmono (Fin.castSucc_lt_succ (i := k)))
      rw [show Ico (x t k.castSucc) (x t k.succ) ∩ Iic ξ = Ico (x t k.castSucc) (x t k.succ) from
          inter_eq_left.mpr fun y hy ↦ hy.2.le.trans ((hmono.monotone
            (Fin.succ_le_castSucc_iff.mpr hlt)).trans hξ.1), Real.volume_real_Ico,
        max_eq_left hgap.le, smul_eq_mul, mul_comm, discreteDensity_apply,
        div_mul_cancel₀ _ hgap.ne']; simp [hlt, hlt.ne]
    · rw [show Ico (x t k.castSucc) (x t k.succ) ∩ Iic ξ = Icc (x t k.castSucc) ξ from
          Set.ext fun y ↦ ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans_lt hξ.2⟩, h.2⟩⟩,
        Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr hξ.1), smul_eq_mul, mul_comm]; simp
    · rw [show Ico (x t k.castSucc) (x t k.succ) ∩ Iic ξ = ∅ from
          eq_empty_iff_forall_notMem.mpr fun y hy ↦ not_lt_of_ge (hy.1.1.trans hy.2)
            (hξ.2.trans_le (hmono.monotone (Fin.succ_le_castSucc_iff.mpr hgt))),
        measureReal_empty, zero_smul]; simp [not_lt_of_gt hgt, hgt.ne']
  simp_rw [hterm, Finset.sum_add_distrib, (sum_ite_fin j _).1, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, mul_one_div]

/-- Explicit piecewise-linear formula for `cumulDist (eulerianMeasure N x t)` on $\mathbb{R}$ when
$N > 0$ and vehicle positions are strictly increasing. -/
theorem cumulDist_eulerianMeasure_apply {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) (ξ : ℝ) :
    cumulDist (eulerianMeasure N x t) ξ =
      (∑ j : Fin N, indicator (Ico (x t j.castSucc) (x t j.succ))
          (fun _ ↦ (j.val : ℝ) / N + discreteDensity N x t j * (ξ - x t j.castSucc)) ξ) +
        indicator (Ici (x t (Fin.last N))) (fun _ ↦ (1 : ℝ)) ξ := by
  let c : Fin N → ℝ := fun j ↦ (j.val : ℝ) / N + discreteDensity N x t j * (ξ - x t j.castSucc)
  change _ = stepSum N (x t) c ξ + _
  by_cases hlt : ξ < x t 0
  · rw [cumulDist_eulerianMeasure_eq_zero_of_lt hN hmono hlt,
      stepSum_of_notMem_Ico hmono _ (fun h ↦ not_le_of_gt hlt h.1), indicator_of_notMem
        (fun h ↦ not_le_of_gt hlt ((hmono.monotone (Fin.zero_le (Fin.last N))).trans h)) _,
      add_zero]
  · push Not at hlt; rcases lt_or_ge ξ (x t (Fin.last N)) with hltN | hgeN
    · obtain ⟨j, hj⟩ := exists_mem_Ico_of_strictMono hmono ⟨hlt, hltN⟩
      rw [cumulDist_eulerianMeasure_of_mem_Ico hN hmono hj, stepSum_of_mem_Ico hmono _ hj,
        indicator_of_notMem (fun h ↦ not_lt_of_ge h hltN) _, add_zero]
    · rw [cumulDist_eulerianMeasure_eq_one_of_le hN hmono hgeN, stepSum_of_notMem_Ico hmono _
        (fun h ↦ not_lt_of_ge hgeN h.2), indicator_of_mem hgeN, zero_add]

/-- Global $1$-Lipschitz regularity of `cumulDist (eulerianMeasure N x t)` under
`IsInitialVehicleConfig N (x t)` and $N > 0$. -/
theorem lipschitzWith_one_cumulDist_eulerianMeasure {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hx : IsInitialVehicleConfig N (x t)) :
    LipschitzWith 1 (cumulDist (eulerianMeasure N x t)) := by
  have hmono := hx.strictMono hN; have := isProbabilityMeasure_eulerianMeasure hN x t hmono
  refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, dist_comm a b]; exact this b a (le_of_not_ge hab)
  have hmcdf : cumulDist (eulerianMeasure N x t) a ≤ cumulDist (eulerianMeasure N x t) b := by
    rw [cumulDist_apply, cumulDist_apply]; exact (cdf (eulerianMeasure N x t)).mono hab
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm (cumulDist _ a),
    abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hmcdf),
    cumulDist_apply, cumulDist_apply, ← Measure.measureReal_Ioc_eq_cdf_sub _ hab,
    measureReal_def, eulerianMeasure_apply_set N x t measurableSet_Ioc]
  exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hab) ((setLIntegral_mono_ae (by simp)
    (Eventually.of_forall fun ξ _ ↦ ENNReal.ofReal_le_one.mpr
      (eulerianDensity_le_one hN hx ξ))).trans_eq (by simp [Real.volume_Ioc]))

private lemma cumulDist_eulerianMeasure_lt_cell {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t)) {k : Fin N}
    (hk : ξ ∈ Ico (x t k.castSucc) (x t k.succ)) :
    cumulDist (eulerianMeasure N x t) ξ < ((k.val : ℝ) + 1) / N := by
  rw [cumulDist_eulerianMeasure_of_mem_Ico hN hmono hk]
  have hstep : discreteDensity N x t k * (ξ - x t k.castSucc) < (1 : ℝ) / N :=
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hk.2 _) (discreteDensity_pos hN hmono k)).trans_eq
      (by rw [discreteDensity_apply, div_mul_cancel₀ _
        (sub_pos.mpr (hmono (Fin.castSucc_lt_succ (i := k)))).ne'])
  linarith [show ((k.val : ℝ) + 1) / N = (k.val : ℝ) / N + (1 : ℝ) / N by ring]

private lemma pseudoInverse_eulerianMeasure_mem_Ico {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {j : Fin N} {z : ℝ}
    (hz : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    x t j.castSucc + (z - (j.val : ℝ) / N) / discreteDensity N x t j ∈
      Ico (x t j.castSucc) (x t j.succ) := by
  have hρ := discreteDensity_pos hN hmono j
  refine ⟨le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hz.1) hρ.le), ?_⟩
  have hlt := div_lt_div_of_pos_right (by linarith [hz.2,
    show ((j.val : ℝ) + 1) / N = (j.val : ℝ) / N + (1 : ℝ) / N by ring] :
    z - (j.val : ℝ) / N < 1 / N) hρ
  rw [one_div_N_div_discreteDensity hN hmono j] at hlt; linarith

private lemma pseudoInverse_eulerianMeasure_of_mem_Ico {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {j : Fin N} {z : ℝ}
    (hz0 : 0 < z) (hz : z ∈ Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    pseudoInverse (eulerianMeasure N x t) z =
      x t j.castSucc + (z - (j.val : ℝ) / N) / discreteDensity N x t j := by
  let ξ₀ := x t j.castSucc + (z - (j.val : ℝ) / N) / discreteDensity N x t j
  have hρ := discreteDensity_pos hN hmono j
  have hξ₀_mem := pseudoInverse_eulerianMeasure_mem_Ico hN hmono hz
  have hFξ₀ : cumulDist (eulerianMeasure N x t) ξ₀ = z := by
    rw [cumulDist_eulerianMeasure_of_mem_Ico hN hmono hξ₀_mem, add_sub_cancel_left,
      mul_div_cancel₀ _ hρ.ne']; ring
  refine pseudoInverse_eq_of_le hFξ₀.symm.le fun ξ hξ ↦ ?_
  by_contra hlt; push Not at hlt; refine not_lt_of_ge hξ ?_
  by_cases h0 : ξ < x t 0
  · rwa [cumulDist_eulerianMeasure_eq_zero_of_lt hN hmono h0]
  · obtain ⟨k, hk⟩ := exists_mem_Ico_of_strictMono hmono
      ⟨not_lt.mp h0, hlt.trans (hξ₀_mem.2.trans_le (hmono.monotone (Fin.le_last j.succ)))⟩
    rcases lt_trichotomy k j with hkj | rfl | hjk
    · exact (cumulDist_eulerianMeasure_lt_cell hN hmono hk).trans_le
        ((div_le_div_of_nonneg_right (by exact_mod_cast hkj) (Nat.cast_nonneg N)).trans hz.1)
    · rw [cumulDist_eulerianMeasure_of_mem_Ico hN hmono hk, ← hFξ₀,
        cumulDist_eulerianMeasure_of_mem_Ico hN hmono hξ₀_mem]
      linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hlt (x t k.castSucc)) hρ]
    · linarith [hξ₀_mem.2, hk.1, hmono.monotone (Fin.succ_le_castSucc_iff.mpr hjk)]

private lemma pseudoInverse_eulerianMeasure_one {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) :
    pseudoInverse (eulerianMeasure N x t) 1 = x t (Fin.last N) := by
  refine pseudoInverse_eq_of_le
    (cumulDist_eulerianMeasure_eq_one_of_le hN hmono le_rfl).symm.le fun ξ hξ ↦ ?_
  by_contra hlt; push Not at hlt; refine not_lt_of_ge hξ ?_
  by_cases h0 : ξ < x t 0
  · rw [cumulDist_eulerianMeasure_eq_zero_of_lt hN hmono h0]; exact zero_lt_one
  · obtain ⟨k, hk⟩ := exists_mem_Ico_of_strictMono hmono ⟨not_lt.mp h0, hlt⟩
    exact (cumulDist_eulerianMeasure_lt_cell hN hmono hk).trans_le
      (div_le_one_of_le₀ (by exact_mod_cast k.isLt) (Nat.cast_nonneg N))

/-- Explicit piecewise-linear formula for `pseudoInverse (eulerianMeasure N x t) z` for
$z \in (0, 1]$ when $N > 0$ and vehicle positions are strictly increasing. (At $z = 0$,
`pseudoInverse` evaluates to `sInf univ = 0`.) -/
theorem pseudoInverse_eulerianMeasure_eq {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    pseudoInverse (eulerianMeasure N x t) z =
      (∑ j : Fin N, indicator (Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N))
          (fun _ ↦ x t j.castSucc + (z - (j.val : ℝ) / N) / discreteDensity N x t j) z) +
        indicator ({1} : Set ℝ) (fun _ ↦ x t (Fin.last N)) z := by
  let c : Fin N → ℝ := fun j ↦ x t j.castSucc + (z - (j.val : ℝ) / N) / discreteDensity N x t j
  rw [show (∑ j : Fin N, indicator (Ico ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N))
      (fun _ ↦ c j) z) = stepSum N (lagrangianGrid N) c z from by
    simp_rw [stepSum, lagrangianGrid_castSucc, lagrangianGrid_succ]]
  rcases hz.2.eq_or_lt with rfl | hz1
  · rw [pseudoInverse_eulerianMeasure_one hN hmono, indicator_of_mem (mem_singleton 1),
      stepSum_of_notMem_Ico (strictMono_lagrangianGrid hN) c
        (by rw [lagrangianGrid_last hN]; exact fun h ↦ lt_irrefl _ h.2), zero_add]
  · obtain ⟨j, hj'⟩ := exists_lagrangianGrid_mem_Ico hN ⟨hz.1.le, hz1⟩
    rw [pseudoInverse_eulerianMeasure_of_mem_Ico hN hmono hz.1 hj',
      stepSum_of_mem_Ico (strictMono_lagrangianGrid hN) c
        (by rwa [lagrangianGrid_castSucc, lagrangianGrid_succ]),
      indicator_of_notMem (fun hm ↦ hz1.ne (mem_singleton_iff.mp hm)) _, add_zero]

private lemma stepSum_comp_pseudoInverse {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ}
    (hmono : StrictMono (x t)) (c : Fin N → ℝ) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    stepSum N (lagrangianGrid N) c z =
      stepSum N (x t) c (pseudoInverse (eulerianMeasure N x t) z) := by
  rcases hz.2.eq_or_lt with rfl | hz1
  · rw [pseudoInverse_eulerianMeasure_one hN hmono,
      stepSum_of_notMem_Ico (strictMono_lagrangianGrid hN) c
        (by rw [lagrangianGrid_last hN]; exact fun h ↦ lt_irrefl _ h.2),
      stepSum_of_notMem_Ico hmono c (fun h ↦ lt_irrefl _ h.2)]
  · obtain ⟨j, hj'⟩ := exists_lagrangianGrid_mem_Ico hN ⟨hz.1.le, hz1⟩
    have hmem := pseudoInverse_eulerianMeasure_of_mem_Ico hN hmono hz.1 hj' ▸
      pseudoInverse_eulerianMeasure_mem_Ico hN hmono hj'
    rw [stepSum_of_mem_Ico (strictMono_lagrangianGrid hN) c
        (by rwa [lagrangianGrid_castSucc, lagrangianGrid_succ]), stepSum_of_mem_Ico hmono c hmem]

private lemma stepSum_comp_cumulDist_of_le {N : ℕ} (hN : 0 < N) {x : ℝ → Fin (N + 1) → ℝ}
    {t ξ : ℝ} (hmono : StrictMono (x t)) (c : Fin N → ℝ) (hξ : x t 0 ≤ ξ) :
    stepSum N (lagrangianGrid N) c (cumulDist (eulerianMeasure N x t) ξ) =
      stepSum N (x t) c ξ := by
  rcases lt_or_ge ξ (x t (Fin.last N)) with hltN | hgeN
  · obtain ⟨j, hj⟩ := exists_mem_Ico_of_strictMono hmono ⟨hξ, hltN⟩
    have hF : cumulDist (eulerianMeasure N x t) ξ ∈
        Ico (lagrangianGrid N j.castSucc) (lagrangianGrid N j.succ) := by
      rw [lagrangianGrid_castSucc, lagrangianGrid_succ, cumulDist_eulerianMeasure_of_mem_Ico hN
        hmono hj]
      exact ⟨le_add_of_nonneg_right
        (mul_nonneg (discreteDensity_pos hN hmono j).le (sub_nonneg.mpr hj.1)),
        by rw [← cumulDist_eulerianMeasure_of_mem_Ico hN hmono hj]
           exact cumulDist_eulerianMeasure_lt_cell hN hmono hj⟩
    rw [stepSum_of_mem_Ico (strictMono_lagrangianGrid hN) c hF, stepSum_of_mem_Ico hmono c hj]
  · rw [cumulDist_eulerianMeasure_eq_one_of_le hN hmono hgeN,
      stepSum_of_notMem_Ico (strictMono_lagrangianGrid hN) c
        (by rw [lagrangianGrid_last hN]; exact fun h ↦ lt_irrefl _ h.2),
      stepSum_of_notMem_Ico hmono c (fun h ↦ not_lt_of_ge hgeN h.2)]

/-- Pushforward relation $\rho^{L,N}(t, z) = \rho^{E,N}(t, X_{\rho^{E,N}}(t, z))$ for all
$z \in (0, 1]$ when $N > 0$ and vehicle positions are strictly increasing. -/
theorem eulerianDensity_comp_pseudoInverse_eulerianMeasure {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    lagrangianDensity N x t z =
      eulerianDensity N x t (pseudoInverse (eulerianMeasure N x t) z) := by
  simpa only [lagrangianDensity_eq_stepSum, eulerianDensity_eq_stepSum] using
    stepSum_comp_pseudoInverse hN hmono _ hz

/-- Pushforward relation $y^{L,N}(t, z) = y^{E,N}(t, X_{\rho^{E,N}}(t, z))$ for all
$z \in (0, 1]$ when $N > 0$ and vehicle positions are strictly increasing. -/
theorem invEulerianDensity_comp_pseudoInverse_eulerianMeasure {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    invLagrangianDensity N x t z =
      invEulerianDensity N x t (pseudoInverse (eulerianMeasure N x t) z) := by
  simpa only [invLagrangianDensity_eq_stepSum, invEulerianDensity_eq_stepSum] using
    stepSum_comp_pseudoInverse hN hmono _ hz

/-- Pullback relation $\rho^{L,N}(t, F_{\rho^{E,N}}(t, \xi)) = \rho^{E,N}(t, \xi)$ for all
$\xi \ge x_0(t)$ when $N > 0$ and vehicle positions are strictly increasing. -/
theorem lagrangianDensity_comp_cumulDist_eulerianMeasure_of_le {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t)) (hξ : x t 0 ≤ ξ) :
    lagrangianDensity N x t (cumulDist (eulerianMeasure N x t) ξ) =
      eulerianDensity N x t ξ := by
  simpa only [lagrangianDensity_eq_stepSum, eulerianDensity_eq_stepSum] using
    stepSum_comp_cumulDist_of_le hN hmono _ hξ

/-- Pullback relation $y^{L,N}(t, F_{\rho^{E,N}}(t, \xi)) = y^{E,N}(t, \xi)$ for all
$\xi \ge x_0(t)$ when $N > 0$ and vehicle positions are strictly increasing. -/
theorem invLagrangianDensity_comp_cumulDist_eulerianMeasure_of_le {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t)) (hξ : x t 0 ≤ ξ) :
    invLagrangianDensity N x t (cumulDist (eulerianMeasure N x t) ξ) =
      invEulerianDensity N x t ξ := by
  simpa only [invLagrangianDensity_eq_stepSum, invEulerianDensity_eq_stepSum] using
    stepSum_comp_cumulDist_of_le hN hmono _ hξ

/-- Counterexample witness showing that the pullback identity
$\rho^{L,N}(t, F_{\rho^{E,N}}(t, \xi)) = \rho^{E,N}(t, \xi)$ fails for every $\xi < x_0(t)$:
the left-hand side equals $\rho_0^N(t) > 0$, whereas the right-hand side vanishes. -/
theorem not_lagrangianDensity_comp_cumulDist_eulerianMeasure_lt {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t)) (hξ : ξ < x t 0) :
    lagrangianDensity N x t (cumulDist (eulerianMeasure N x t) ξ) ≠
      eulerianDensity N x t ξ := by
  have hmem : (0 : ℝ) ∈ Ico (((⟨0, hN⟩ : Fin N).val : ℝ) / N)
      ((((⟨0, hN⟩ : Fin N).val : ℝ) + 1) / N) := by
    simp only [Nat.cast_zero, zero_div, zero_add]
    exact ⟨le_rfl, div_pos zero_lt_one (by positivity)⟩
  rw [cumulDist_eulerianMeasure_eq_zero_of_lt hN hmono hξ,
    lagrangianDensity_of_mem_Ico hN x t hmem, eulerianDensity_of_lt_first hmono hξ]
  exact (discreteDensity_pos hN hmono ⟨0, hN⟩).ne'

/-- Integral identity
$\int_{[0, 1]} \rho^{L,N}(t, z)\,dz = \int_{\mathbb{R}} \rho^{E,N}(t, \xi)^2\,d\xi$
for $N > 0$ and strictly increasing vehicle positions. -/
theorem setIntegral_lagrangianDensity_eq_integral_sq {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) :
    ∫ z in Icc (0 : ℝ) 1, lagrangianDensity N x t z =
      ∫ ξ, (eulerianDensity N x t ξ) ^ 2 := by
  have hlhs : ∫ z in Icc (0 : ℝ) 1, lagrangianDensity N x t z =
      ∑ j : Fin N, discreteDensity N x t j * (1 / (N : ℝ)) := by
    rw [← setIntegral_congr_set Ico_ae_eq_Icc, ← integral_indicator measurableSet_Ico,
      show indicator (Ico (0 : ℝ) 1) (lagrangianDensity N x t) =
        stepSum N (lagrangianGrid N) (discreteDensity N x t) from funext fun z ↦ by
          by_cases hz : z ∈ Ico (0 : ℝ) 1
          · rw [indicator_of_mem hz, lagrangianDensity_eq_stepSum]
          · rw [indicator_of_notMem hz, ← lagrangianDensity_eq_stepSum,
              lagrangianDensity_of_notMem_Ico hN x t hz],
      integral_stepSum (strictMono_lagrangianGrid hN)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [lagrangianGrid_succ, lagrangianGrid_castSucc]; ring
  have hrhs : ∫ ξ, (eulerianDensity N x t ξ) ^ 2 =
      ∑ j : Fin N, discreteDensity N x t j * (1 / (N : ℝ)) := by
    rw [show (fun ξ ↦ (eulerianDensity N x t ξ) ^ 2) =
        stepSum N (x t) (fun j ↦ (discreteDensity N x t j) ^ 2) from funext fun ξ ↦ by
          rw [eulerianDensity_eq_stepSum]; by_cases hξ : ξ ∈ Ico (x t 0) (x t (Fin.last N))
          · obtain ⟨j, hj⟩ := exists_mem_Ico_of_strictMono hmono hξ
            rw [stepSum_of_mem_Ico hmono _ hj, stepSum_of_mem_Ico hmono _ hj]
          · rw [stepSum_of_notMem_Ico hmono _ hξ, stepSum_of_notMem_Ico hmono _ hξ,
              zero_pow two_ne_zero],
      integral_stepSum hmono]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [sq, mul_assoc, discreteDensity_apply,
      div_mul_cancel₀ _ (sub_pos.mpr (hmono Fin.castSucc_lt_succ)).ne']
  rw [hlhs, hrhs]

/-! ### Empirical cumulative distribution, pseudo-inverse, and empirical--Eulerian $W_1$ -/

private lemma cumulDist_empiricalMeasure_eq_sum {N : ℕ} (hN : 0 < N)
    (x : ℝ → Fin (N + 1) → ℝ) (t ξ : ℝ) :
    cumulDist (empiricalMeasure N x t) ξ =
      ∑ j : Fin N, if x t j.castSucc ≤ ξ then (1 : ℝ) / N else 0 := by
  have := isProbabilityMeasure_empiricalMeasure hN x t
  rw [cumulDist_eq_measureReal_Iic, measureReal_def, empiricalMeasure_apply_set, ENNReal.toReal_sum]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      by_cases hle : x t j.castSucc ≤ ξ <;> simp [Measure.dirac_apply' _ measurableSet_Iic, hle]
  · exact fun _ _ ↦ ENNReal.mul_ne_top
      (ENNReal.div_ne_top ENNReal.one_ne_top (Nat.cast_ne_zero.mpr hN.ne')) (measure_ne_top _ _)

/-- The cumulative distribution of `empiricalMeasure N x t` vanishes strictly to the left of
$x_0(t)$ when $N > 0$ and vehicle positions are strictly increasing. -/
theorem cumulDist_empiricalMeasure_eq_zero_of_lt {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t)) (hξ : ξ < x t 0) :
    cumulDist (empiricalMeasure N x t) ξ = 0 := by
  rw [cumulDist_empiricalMeasure_eq_sum hN]; exact Finset.sum_eq_zero fun j _ ↦
    by simp [not_le_of_gt (hξ.trans_le (hmono.monotone (Fin.zero_le j.castSucc)))]

/-- The cumulative distribution of `empiricalMeasure N x t` equals $1$ on $[x_N(t), +\infty)$ when
$N > 0$ and vehicle positions are strictly increasing. -/
theorem cumulDist_empiricalMeasure_eq_one_of_le {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t ξ : ℝ} (hmono : StrictMono (x t))
    (hξ : x t (Fin.last N) ≤ ξ) :
    cumulDist (empiricalMeasure N x t) ξ = 1 := by
  rw [cumulDist_empiricalMeasure_eq_sum hN]
  simp_rw [show ∀ j : Fin N, (if x t j.castSucc ≤ ξ then (1 : ℝ) / N else 0) = 1 / N from
    fun j ↦ ite_eq_left ((hmono.monotone (Fin.le_last j.castSucc)).trans hξ),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')

/-- Explicit piecewise-constant formula for `cumulDist (empiricalMeasure N x t)` on $\mathbb{R}$
when $N > 0$ and vehicle positions are strictly increasing. -/
theorem cumulDist_empiricalMeasure_apply {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) (ξ : ℝ) :
    cumulDist (empiricalMeasure N x t) ξ =
      (∑ j : Fin N, indicator (Ico (x t j.castSucc) (x t j.succ))
          (fun _ ↦ ((j.val : ℝ) + 1) / N) ξ) +
        indicator (Ici (x t (Fin.last N))) (fun _ ↦ (1 : ℝ)) ξ := by
  let c : Fin N → ℝ := fun j ↦ ((j.val : ℝ) + 1) / N
  change _ = stepSum N (x t) c ξ + _
  by_cases hlt : ξ < x t 0
  · rw [cumulDist_empiricalMeasure_eq_zero_of_lt hN hmono hlt,
      stepSum_of_notMem_Ico hmono _ (fun h ↦ not_le_of_gt hlt h.1), indicator_of_notMem
        (fun h ↦ not_le_of_gt hlt ((hmono.monotone (Fin.zero_le (Fin.last N))).trans h)) _,
      add_zero]
  · push Not at hlt; rcases lt_or_ge ξ (x t (Fin.last N)) with hltN | hgeN
    · obtain ⟨j, hj⟩ := exists_mem_Ico_of_strictMono hmono ⟨hlt, hltN⟩
      rw [cumulDist_empiricalMeasure_eq_sum hN]
      simp_rw [show ∀ k : Fin N, (if x t k.castSucc ≤ ξ then (1 : ℝ) / N else 0) =
          if k ≤ j then (1 : ℝ) / N else 0 from fun k ↦ by
        by_cases hk : k ≤ j
        · simp [hk, (hmono.monotone (Fin.castSucc_le_castSucc_iff.mpr hk)).trans hj.1]
        · simp [hk, not_le_of_gt (hj.2.trans_le
            (hmono.monotone (Fin.succ_le_castSucc_iff.mpr (lt_of_not_ge hk))))],
        (sum_ite_fin j _).2, mul_one_div]
      rw [stepSum_of_mem_Ico hmono _ hj, indicator_of_notMem (fun h ↦ not_lt_of_ge h hltN) _,
        add_zero]
    · rw [cumulDist_empiricalMeasure_eq_one_of_le hN hmono hgeN, stepSum_of_notMem_Ico hmono _
        (fun h ↦ not_lt_of_ge hgeN h.2), indicator_of_mem hgeN, zero_add]

private lemma pseudoInverse_empiricalMeasure_of_mem_Ioc {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {j : Fin N} {z : ℝ}
    (hz : z ∈ Ioc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) :
    pseudoInverse (empiricalMeasure N x t) z = x t j.castSucc := by
  refine pseudoInverse_eq_of_le ?_ fun ξ hξ ↦ ?_
  · rw [cumulDist_empiricalMeasure_eq_sum hN]; refine hz.2.trans ?_
    rw [← mul_one_div ((j.val : ℝ) + 1) N, ← (sum_ite_fin j ((1 : ℝ) / N)).2]
    refine Finset.sum_le_sum fun k _ ↦ ?_; split_ifs with hk hxk
    · exact le_rfl
    · exact absurd (hmono.monotone (Fin.castSucc_le_castSucc_iff.mpr hk)) hxk
    · positivity
    · exact le_rfl
  · by_contra hlt; push Not at hlt
    have hF_le : cumulDist (empiricalMeasure N x t) ξ ≤ (j.val : ℝ) / N := by
      rw [cumulDist_empiricalMeasure_eq_sum hN, ← mul_one_div (j.val : ℝ) N,
        ← (sum_ite_fin j ((1 : ℝ) / N)).1]
      refine Finset.sum_le_sum fun k _ ↦ ?_; split_ifs with hxk hk
      · exact le_rfl
      · exact absurd (hxk.trans_lt hlt)
          (not_lt_of_ge (hmono.monotone (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp hk))))
      · positivity
      · exact le_rfl
    exact not_lt_of_ge hξ (hF_le.trans_lt hz.1)

/-- Explicit piecewise-constant formula for `pseudoInverse (empiricalMeasure N x t) z` on $(0, 1]$
when $N > 0$ and vehicle positions are strictly increasing. -/
theorem pseudoInverse_empiricalMeasure_eq {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) {z : ℝ}
    (hz : z ∈ Ioc (0 : ℝ) 1) :
    pseudoInverse (empiricalMeasure N x t) z = ∑ j : Fin N,
      indicator (Ioc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N)) (fun _ ↦ x t j.castSucc) z := by
  have hex : ∃ j : Fin N, z ∈ Ioc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) := by
    rcases hz.2.eq_or_lt with rfl | hz1
    · exact ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
        (div_lt_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast Nat.sub_lt hN zero_lt_one),
        by rw [show ((N - 1 : ℕ) : ℝ) + 1 = N by exact_mod_cast Nat.sub_add_cancel hN,
          div_self (Nat.cast_ne_zero.mpr hN.ne')]⟩
    · obtain ⟨k, hk⟩ := exists_lagrangianGrid_mem_Ico hN ⟨hz.1.le, hz1⟩
      rcases hk.1.eq_or_lt with hkeq | hklt
      · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun hk0 ↦ by
          rw [hk0, Nat.cast_zero, zero_div] at hkeq; exact hz.1.ne' hkeq.symm
        exact ⟨⟨k.val - 1, by omega⟩, hkeq ▸ div_lt_div_of_pos_right
          (by exact_mod_cast Nat.sub_lt hk_pos zero_lt_one : ((k.val - 1 : ℕ) : ℝ) < k.val)
          (Nat.cast_pos.mpr hN),
          by rw [show ((k.val - 1 : ℕ) : ℝ) + 1 = k.val by exact_mod_cast Nat.sub_add_cancel hk_pos,
            hkeq]⟩
      · exact ⟨k, hklt, hk.2.le⟩
  obtain ⟨j, hj⟩ := hex
  rw [pseudoInverse_empiricalMeasure_of_mem_Ioc hN hmono hj,
    (sum_indicator_disj_grid j (fun k ↦ x t k.castSucc) hj).symm]

/-- Exact $1$-Wasserstein distance
$W_1(\rho^{D,N}(t), \rho^{E,N}(t)) = \frac{x_N(t) - x_0(t)}{2 N}$ between the empirical Dirac
measure and the Eulerian discrete density measure when $N > 0$ and vehicle positions are strictly
increasing. -/
theorem wasserstein1_empiricalMeasure_eulerianMeasure {N : ℕ} (hN : 0 < N)
    {x : ℝ → Fin (N + 1) → ℝ} {t : ℝ} (hmono : StrictMono (x t)) :
    wasserstein1 (empiricalMeasure N x t) (eulerianMeasure N x t) =
      (x t (Fin.last N) - x t 0) / (2 * N) := by
  rw [wasserstein1_eq_setIntegral_abs_pseudoInverse_sub
      (isCompactProbMeasure_empiricalMeasure hN x t)
      (isCompactProbMeasure_eulerianMeasure hN x t hmono),
    ← setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Ioo]
  let g : ℝ → ℝ := fun z ↦ ∑ j : Fin N,
    indicator (Ioo ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N))
      (fun z ↦ (z - (j.val : ℝ) / N) / discreteDensity N x t j) z
  have hS_null : volume ((Finset.univ.image (lagrangianGrid N) : Finset ℝ) : Set ℝ) = 0 :=
    (Finset.finite_toSet _).measure_zero volume
  have hae : indicator (Ioo (0 : ℝ) 1) (fun z ↦ |pseudoInverse (empiricalMeasure N x t) z -
      pseudoInverse (eulerianMeasure N x t) z|) =ᵐ[volume] g := by
    filter_upwards [compl_mem_ae_iff.mpr hS_null] with z hzS
    by_cases hz : z ∈ Ioo (0 : ℝ) 1
    · obtain ⟨j, hj⟩ := exists_lagrangianGrid_mem_Ico hN ⟨hz.1.le, hz.2⟩
      have hj_ne : z ≠ (j.val : ℝ) / N := fun heq ↦ hzS (heq ▸ lagrangianGrid_castSucc N j ▸
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      have hj_oo : z ∈ Ioo ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) :=
        ⟨lt_of_le_of_ne hj.1 hj_ne.symm, hj.2⟩
      rw [indicator_of_mem hz, pseudoInverse_empiricalMeasure_of_mem_Ioc hN hmono ⟨hj_oo.1,
          hj_oo.2.le⟩, pseudoInverse_eulerianMeasure_of_mem_Ico hN hmono hz.1 hj,
        sub_add_cancel_left, abs_neg,
        abs_of_nonneg (div_nonneg (sub_nonneg.mpr hj.1) (discreteDensity_pos hN hmono j).le)]
      dsimp [g]; rw [Finset.sum_eq_single j (fun k _ hkj ↦ indicator_of_notMem (fun hm ↦ by
        have hle : ∀ {p q : Fin N}, p < q → ((p.val : ℝ) + 1) / N ≤ (q.val : ℝ) / N := fun h ↦
          div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg N)
        rcases lt_or_gt_of_ne hkj with hk | hk <;>
          linarith [hle hk, hm.1, hm.2, hj_oo.1, hj_oo.2]) _)
        (fun hm ↦ absurd (Finset.mem_univ j) hm), indicator_of_mem hj_oo]
    · rw [indicator_of_notMem hz]; exact (Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem
        (fun (hm : z ∈ Ioo _ _) ↦ hz ⟨(by positivity : (0 : ℝ) ≤ (j.val : ℝ) / N).trans_lt hm.1,
          hm.2.trans_le (div_le_one_of_le₀ (by exact_mod_cast j.isLt) (Nat.cast_nonneg N))⟩)
        _).symm
  rw [integral_congr_ae hae, show (∫ z, g z) = ∑ j : Fin N, ∫ z,
      indicator (Ioo ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N))
        (fun z ↦ (z - (j.val : ℝ) / N) / discreteDensity N x t j) z from
    integral_finset_sum_real Finset.univ fun j _ ↦ ((Continuous.div_const
      (continuous_id.sub continuous_const) _).continuousOn.integrableOn_Icc.mono_set
      Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo]
  have hterm : ∀ j : Fin N, ∫ z, indicator (Ioo ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N))
      (fun z ↦ (z - (j.val : ℝ) / N) / discreteDensity N x t j) z =
      (x t j.succ - x t j.castSucc) / (2 * N) := fun j ↦ by
    let a : ℝ := (j.val : ℝ) / N; let b : ℝ := ((j.val : ℝ) + 1) / N
    have hderiv : ∀ z ∈ uIcc a b,
        HasDerivAt (fun w ↦ ((w - a) * (w - a)) / 2) (z - a) z := fun z _ ↦ by
      have hd : HasDerivAt (fun w ↦ w - a) 1 z := (hasDerivAt_id z).sub_const a
      convert (hd.fun_mul hd).div_const 2 using 1; ring
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (div_le_div_of_nonneg_right (by linarith)
        (Nat.cast_nonneg N)), intervalIntegral.integral_div,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.sub continuous_const).intervalIntegrable a b),
      sub_self, zero_mul, zero_div, sub_zero, ← sq, show b - a = (1 : ℝ) / N by dsimp [a, b]; ring,
      show ((1 / (N : ℝ)) ^ 2 / 2) / discreteDensity N x t j =
        ((1 / (N : ℝ)) / discreteDensity N x t j) * (1 / (2 * (N : ℝ))) by ring,
      one_div_N_div_discreteDensity hN hmono j, mul_one_div]
  simp_rw [hterm, ← Finset.sum_div, sum_fin_succ_sub_castSucc]

end Papers.arxiv_2403_11526
