module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel R. Barrenechea, Tristan Pryer, Alex
   Trenam, "A nodally bound-preserving discontinuous Galerkin method for the drift-diffusion
   equation", arXiv:2410.05040v1, https://arxiv.org/abs/2410.05040v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_05040.ParabolicPDE

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Order.ProjIcc
import PaperLib.Analysis.Sobolev.Duality.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Section 2: Parabolic Maximum Principle (`lem:parabolic-maximum-principle`)

Proves the repaired two-sided parabolic maximum principle (`0 ≤ u(t) ≤ M` a.e.) for weak solutions
of the drift-diffusion PDE `\eqref{eq:drift-diffusion}` on bounded open domains `Ω ⊂ ℝ^d` when
`Δψ ≤ 0` a.e. and `0 ≤ u₀ ≤ M` a.e. (`M ≥ 0`), via Rothe's backward-Euler time-stepping method
(`SemiDiscrete`), weak compactness in `L²(0, T; H¹₀(Ω))`, and localized space-time indicator
testing.

## Source correspondence

Anchored to `BAIL_proceedings_clean.tex`:
* `\label{lem:parabolic-maximum-principle}`: `parabolic_maximum_principle`,
  `driftDiffusionSol_maximum_principle`, `driftDiffusionSolLinfty_maximum_principle`.

## Source clarifications

In Lemma `lem:parabolic-maximum-principle` (`BAIL_proceedings_clean.tex`, lines 389–400), the
claimed lower bound `0 ≤ inf_Ω u₀ ≤ inf_Ω u(t)` does not hold in general under homogeneous
Dirichlet boundary conditions `u(t) ∈ H¹₀(Ω)` (see `ErrataWitnesses.lean` on `Ω = (0, 1)` with
`u₀ ≡ 1`), and for `u₀ ∈ L^∞(Ω)` the continuous representative lives in `C([0, T]; L²(Ω))` rather
than `C([0, T]; H¹₀(Ω))`. The theorems below prove the sharp two-sided a.e. bound `0 ≤ u(t) ≤ M`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_05040

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval NNReal RealInnerProductSpace Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

private abbrev L2Ω' {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

private abbrev H10Ω' {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  TauCeti.W1p0 volume Ω 2

private abbrev valΩ' {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))} (v : H10Ω' Ω) : L2Ω' Ω :=
  TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)

/-! ### 1. Time Grid and Abstract Rothe Approximation -/

section RotheGrid

private def stepSize (T : ℝ) (N : ℕ) : ℝ := T / ((N : ℝ) + 1)

private def tGrid (T : ℝ) (N k : ℕ) : ℝ := (k : ℝ) * stepSize T N

private def rotheCell (T : ℝ) (N : ℕ) (k : Fin (N + 1)) : Set ℝ :=
  Ioc (tGrid T N k) (tGrid T N (k + 1))

private lemma stepSize_pos {T : ℝ} (hT : 0 < T) (N : ℕ) : 0 < stepSize T N :=
  div_pos hT (by positivity)

private lemma tGrid_zero (T : ℝ) (N : ℕ) : tGrid T N 0 = 0 := by simp [tGrid]

private lemma tGrid_top (T : ℝ) (N : ℕ) : tGrid T N (N + 1) = T := by
  have hne : (N : ℝ) + 1 ≠ 0 := by positivity
  simp [tGrid, stepSize, mul_div_cancel₀ _ hne]

private lemma tGrid_succ_sub (T : ℝ) (N k : ℕ) :
    tGrid T N (k + 1) - tGrid T N k = stepSize T N := by
  simp only [tGrid, Nat.cast_add, Nat.cast_one]; ring

private lemma tGrid_le_of_le {T : ℝ} (hT : 0 < T) (N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    tGrid T N i ≤ tGrid T N j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (stepSize_pos hT N).le

private lemma tGrid_mem_Icc {T : ℝ} (hT : 0 < T) (N : ℕ) {k : ℕ} (hk : k ≤ N + 1) :
    tGrid T N k ∈ Icc 0 T :=
  ⟨(tGrid_zero T N).symm ▸ tGrid_le_of_le hT N (Nat.zero_le k),
    (tGrid_le_of_le hT N hk).trans (tGrid_top T N).le⟩

private lemma measurableSet_rotheCell {T : ℝ} {N : ℕ} {k : Fin (N + 1)} :
    MeasurableSet (rotheCell T N k) :=
  measurableSet_Ioc

private lemma measure_restrict_Ioo_ne_top (T : ℝ) (s : Set ℝ) :
    (volume.restrict (Ioo 0 T)) s ≠ ⊤ :=
  (((measure_mono (Set.subset_univ s)).trans_eq
    (Measure.restrict_apply_univ (Ioo 0 T))).trans_lt measure_Ioo_lt_top).ne

private lemma rotheCell_pairwise_disjoint {T : ℝ} (hT : 0 < T) (N : ℕ) :
    Pairwise fun i j : Fin (N + 1) ↦ Disjoint (rotheCell T N i) (rotheCell T N j) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact Ioc_disjoint_Ioc_of_le (tGrid_le_of_le hT N (Nat.succ_le_of_lt h))
  · exact (Ioc_disjoint_Ioc_of_le (tGrid_le_of_le hT N (Nat.succ_le_of_lt h))).symm

private lemma rotheCell_restrict_eq {T : ℝ} (hT : 0 < T) (N : ℕ) (k : Fin (N + 1)) :
    (volume.restrict (Ioo 0 T)).restrict (rotheCell T N k) =
      volume.restrict (rotheCell T N k) := by
  rw [rotheCell, Measure.restrict_restrict measurableSet_Ioc]
  refine Measure.restrict_congr_set ?_
  have hsub : Ioc (tGrid T N k) (tGrid T N (k + 1)) \ Ioo 0 T ⊆ {T} := by
    intro t ⟨htIoc, htnot⟩
    have h0 : 0 ≤ tGrid T N k := (tGrid_mem_Icc hT N k.isLt.le).1
    have hb : tGrid T N (k + 1) ≤ T := (tGrid_mem_Icc hT N (Nat.succ_le_of_lt k.isLt)).2
    by_contra hne
    exact htnot ⟨h0.trans_lt htIoc.1, lt_of_le_of_ne (htIoc.2.trans hb) hne⟩
  have hnull : Ioc (tGrid T N k) (tGrid T N (k + 1)) \ Ioo 0 T =ᵐ[volume] (∅ : Set ℝ) :=
    ae_eq_empty.mpr (measure_mono_null hsub (measure_singleton T))
  have hae := union_ae_eq_left_of_ae_eq_empty
    (s := Ioc (tGrid T N k) (tGrid T N (k + 1)) ∩ Ioo 0 T) hnull
  rw [Set.inter_union_sdiff] at hae
  exact hae.symm

private lemma rotheCell_measureReal {T : ℝ} (hT : 0 < T) (N : ℕ) (k : Fin (N + 1)) :
    (volume.restrict (Ioo 0 T)).real (rotheCell T N k) = stepSize T N := by
  rw [measureReal_def, ← Measure.restrict_apply_univ (s := rotheCell T N k),
    rotheCell_restrict_eq hT N k, Measure.restrict_apply_univ, rotheCell, Real.volume_Ioc,
    tGrid_succ_sub, ENNReal.toReal_ofReal (stepSize_pos hT N).le]

private lemma iUnion_rotheCell_eq_Ioc {T : ℝ} (hT : 0 < T) (N : ℕ) :
    (⋃ k : Fin (N + 1), rotheCell T N k) = Ioc 0 T := by
  ext t
  simp only [mem_iUnion, rotheCell, mem_Ioc]
  refine ⟨fun ⟨k, hk1, hk2⟩ ↦ ⟨(tGrid_mem_Icc hT N k.isLt.le).1.trans_lt hk1,
      hk2.trans (tGrid_mem_Icc hT N (Nat.succ_le_of_lt k.isLt)).2⟩, fun ⟨ht0, htT⟩ ↦ ?_⟩
  have hτ := stepSize_pos hT N
  set m : ℕ := Nat.ceil (t / stepSize T N)
  have hm_pos : 0 < m := Nat.ceil_pos.2 (div_pos ht0 hτ)
  rcases Nat.exists_eq_succ_of_ne_zero hm_pos.ne' with ⟨k, hk_eq⟩
  have htop : ((N + 1 : ℕ) : ℝ) * stepSize T N = T := by
    simpa [tGrid] using tGrid_top T N
  have hm_le : m ≤ N + 1 := Nat.ceil_le.2 ((div_le_iff₀ hτ).mpr (htT.trans_eq htop.symm))
  have hk_lt : k < N + 1 := by omega
  have hm_lt : k < m := by omega
  have hk_lt_m : (k : ℝ) < t / stepSize T N := Nat.lt_ceil.mp hm_lt
  have hle_k1 : t / stepSize T N ≤ ((k + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  refine ⟨⟨k, hk_lt⟩, (lt_div_iff₀ hτ).mp hk_lt_m, ?_⟩
  have hk1 := (div_le_iff₀ hτ).mp hle_k1
  simpa only [tGrid, Fin.val_mk, Nat.cast_add, Nat.cast_one] using hk1

end RotheGrid

section AbstractRothe

private lemma continuous_memLp_Ioo' {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {g : ℝ → E} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioo 0 T)) :=
  (ContinuousOn.memLp_top_restrict_of_subset_isCompact hg.continuousOn isCompact_Icc
    measurableSet_Ioo Ioo_subset_Icc_self).mono_exponent le_top

private def rotheLpAbs {V : Type*} [NormedAddCommGroup V]
    {T : ℝ} (_hT : 0 < T) (N : ℕ) (v : Fin (N + 1) → V) :
    Lp V 2 (volume.restrict (Ioo 0 T)) :=
  ∑ k : Fin (N + 1), indicatorConstLp 2 (measurableSet_rotheCell (T := T) (N := N) (k := k))
    (measure_restrict_Ioo_ne_top T _) (v k)

private lemma norm_rotheLpAbs_sq_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {T : ℝ} (hT : 0 < T) (N : ℕ) (v : Fin (N + 1) → V) :
    ‖rotheLpAbs hT N v‖ ^ 2 = stepSize T N * ∑ k : Fin (N + 1), ‖v k‖ ^ 2 := by
  rw [rotheLpAbs, ← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine (Finset.sum_eq_single i ?_ (fun hi ↦ (hi (Finset.mem_univ i)).elim)).trans ?_
  · intro j _ hji
    rw [L2.inner_indicatorConstLp_indicatorConstLp measurableSet_rotheCell measurableSet_rotheCell
      (measure_restrict_Ioo_ne_top T _) (measure_restrict_Ioo_ne_top T _),
      (rotheCell_pairwise_disjoint hT N hji.symm).inter_eq, measureReal_empty, zero_smul]
  · rw [L2.inner_indicatorConstLp_indicatorConstLp measurableSet_rotheCell measurableSet_rotheCell
      (measure_restrict_Ioo_ne_top T _) (measure_restrict_Ioo_ne_top T _), inter_self,
      rotheCell_measureReal hT N i, smul_eq_mul, real_inner_self_eq_norm_sq]

private lemma inner_indicatorConstLp_rotheLpAbs {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {T : ℝ} (hT : 0 < T) (N : ℕ) (v : Fin (N + 1) → V)
    {a b : ℝ} (vE : V) :
    ⟪indicatorConstLp 2 (measurableSet_Ioo (a := a) (b := b))
        (measure_restrict_Ioo_ne_top T _) vE, rotheLpAbs hT N v⟫_ℝ =
      ∑ k : Fin (N + 1),
        (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k) * ⟪vE, v k⟫_ℝ := by
  rw [rotheLpAbs, inner_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [L2.inner_indicatorConstLp_indicatorConstLp measurableSet_Ioo measurableSet_rotheCell
    (measure_restrict_Ioo_ne_top T _) (measure_restrict_Ioo_ne_top T _), smul_eq_mul]

private lemma inner_indicatorConstLp_Ioo_eq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {T a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (vE : V)
    (u : Lp V 2 (volume.restrict (Ioo 0 T))) :
    ⟪indicatorConstLp 2 (measurableSet_Ioo (a := a) (b := b))
        (measure_restrict_Ioo_ne_top T _) vE, u⟫_ℝ =
      ∫ s in Ioo a b, ⟪vE, u s⟫_ℝ := by
  rw [L2.inner_indicatorConstLp_eq_setIntegral_inner,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 (Ioo_subset_Ioo ha hb)]

private def variationalTestFnAbs {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) (φ : ℝ → V) (t : ℝ) : V :=
  (InnerProductSpace.toDual ℝ V).symm (Aop.flip (φ t) - ι.gelfandDual (ι (deriv φ t)))

private lemma continuous_variationalTestFnAbs {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) {φ : ℝ → V} (hφ : ContDiff ℝ 1 φ) :
    Continuous (variationalTestFnAbs ι Aop φ) :=
  (InnerProductSpace.toDual ℝ V).symm.continuous.comp
    ((Aop.flip.continuous.comp hφ.continuous).sub
      ((ι.gelfandDual.comp ι).continuous.comp (hφ.continuous_deriv le_rfl)))

private lemma inner_variationalTestFnAbs_eq {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) (φ : ℝ → V) (t : ℝ) (v : V) :
    ⟪variationalTestFnAbs ι Aop φ t, v⟫_ℝ =
      Aop v (φ t) - ⟪ι v, ι (deriv φ t)⟫_ℝ := by
  dsimp only [variationalTestFnAbs]
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [sub_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.gelfandDual_apply,
    real_inner_comm]

private def variationalTestRepAbs {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) (T : ℝ) {φ : ℝ → V}
    (hφ : ContDiff ℝ 1 φ) : Lp V 2 (volume.restrict (Ioo 0 T)) :=
  (continuous_memLp_Ioo' (continuous_variationalTestFnAbs ι Aop hφ)).toLp
    (variationalTestFnAbs ι Aop φ)

private lemma variationalTestRepAbs_ae {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) (T : ℝ) {φ : ℝ → V}
    (hφ : ContDiff ℝ 1 φ) :
    (variationalTestRepAbs ι Aop T hφ : ℝ → V) =ᵐ[volume.restrict (Ioo 0 T)]
      variationalTestFnAbs ι Aop φ :=
  (continuous_memLp_Ioo' (T := T) (continuous_variationalTestFnAbs ι Aop hφ)).coeFn_toLp

private lemma variationalTestRepAbs_inner_eq {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) (T : ℝ) {φ : ℝ → V}
    (hφ : ContDiff ℝ 1 φ) (u : Lp V 2 (volume.restrict (Ioo 0 T))) :
    ⟪variationalTestRepAbs ι Aop T hφ, u⟫_ℝ =
      ∫ t in Ioo 0 T, (Aop (u t) (φ t) - ⟪ι (u t), ι (deriv φ t)⟫_ℝ) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [variationalTestRepAbs_ae ι Aop T hφ] with t ht
  rw [ht, inner_variationalTestFnAbs_eq]

private lemma variationalTestRepAbs_inner_cell {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) {T : ℝ} (hT : 0 < T)
    {φ : ℝ → V} (hφ : ContDiff ℝ 1 φ) (N : ℕ) (k : Fin (N + 1)) (v : V) :
    ⟪variationalTestRepAbs ι Aop T hφ,
        indicatorConstLp 2 (measurableSet_rotheCell (T := T) (N := N) (k := k))
          (measure_restrict_Ioo_ne_top T _) v⟫_ℝ =
      ∫ t in (tGrid T N k)..(tGrid T N (k + 1)),
        (Aop v (φ t) - ⟪ι v, ι (deriv φ t)⟫_ℝ) := by
  rw [real_inner_comm, L2.inner_indicatorConstLp_eq_setIntegral_inner,
    rotheCell_restrict_eq hT N k,
    intervalIntegral.integral_of_le (tGrid_le_of_le hT N (Nat.le_succ k))]
  change ∫ t in rotheCell T N k, ⟪v, variationalTestRepAbs ι Aop T hφ t⟫_ℝ =
    ∫ t in rotheCell T N k, (Aop v (φ t) - ⟪ι v, ι (deriv φ t)⟫_ℝ)
  have hae := variationalTestRepAbs_ae ι Aop T hφ
  have hsub : volume.restrict (rotheCell T N k) ≤ volume.restrict (Ioo 0 T) := by
    rw [← rotheCell_restrict_eq hT N k]; exact Measure.restrict_le_self
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp (ae_mono hsub hae)] with t hth htc
  rw [real_inner_comm, hth htc, inner_variationalTestFnAbs_eq]

private lemma tendsto_variationalTestRepAbs_rotheLpAbs {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) {T : ℝ} (hT : 0 < T) (u₀ : H)
    (uSeq : ∀ _N : ℕ, ℕ → H) (uH1 : ∀ N : ℕ, Fin (N + 1) → V) (R : ℝ)
    (hR : ∀ N : ℕ, ‖rotheLpAbs hT N (uH1 N)‖ ^ 2 ≤ R)
    (hu0 : ∀ N : ℕ, uSeq N 0 = u₀)
    (hsuc : ∀ N : ℕ, ∀ k : Fin (N + 1), uSeq N (k + 1) = ι (uH1 N k))
    (hdisc : ∀ N : ℕ, ∀ k : Fin (N + 1), ∀ z : V,
      ⟪uSeq N (k + 1), ι z⟫_ℝ + stepSize T N * Aop (uH1 N k) z = ⟪uSeq N k, ι z⟫_ℝ)
    {φ : ℝ → V} (hφ : ContDiff ℝ 1 φ) (hφT : φ T = 0) :
    Tendsto (fun N ↦ ⟪variationalTestRepAbs ι Aop T hφ, rotheLpAbs hT N (uH1 N)⟫_ℝ) atTop
      (𝓝 ⟪u₀, ι (φ 0)⟫_ℝ) := by
  obtain ⟨Cd, hCd_mem⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hφ.continuous_deriv le_rfl).continuousOn
  have hR_nn : 0 ≤ R := (sq_nonneg _).trans (hR 0)
  set C := ‖Aop‖ * max Cd 0 * T * Real.sqrt T * Real.sqrt R
  have hbound : ∀ N : ℕ,
      |⟪variationalTestRepAbs ι Aop T hφ, rotheLpAbs hT N (uH1 N)⟫_ℝ - ⟪u₀, ι (φ 0)⟫_ℝ| ≤
        C / ((N : ℝ) + 1) := by
    intro N
    set τ := stepSize T N
    have hτ := stepSize_pos hT N
    have hsum_eq : ⟪variationalTestRepAbs ι Aop T hφ, rotheLpAbs hT N (uH1 N)⟫_ℝ =
        ∑ k : Fin (N + 1), ∫ t in (tGrid T N k)..(tGrid T N (k + 1)),
          (Aop (uH1 N k) (φ t) - ⟪ι (uH1 N k), ι (deriv φ t)⟫_ℝ) := by
      rw [rotheLpAbs, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦
        variationalTestRepAbs_inner_cell ι Aop hT hφ N k (uH1 N k)
    have hcell : ∀ k : Fin (N + 1),
        (∫ t in (tGrid T N k)..(tGrid T N (k + 1)),
          (Aop (uH1 N k) (φ t) - ⟪ι (uH1 N k), ι (deriv φ t)⟫_ℝ)) =
        (∫ t in (tGrid T N k)..(tGrid T N (k + 1)), Aop (uH1 N k) (φ t - φ (tGrid T N k))) +
          (⟪uSeq N k, ι (φ (tGrid T N k))⟫_ℝ -
            ⟪uSeq N (k + 1), ι (φ (tGrid T N (k + 1)))⟫_ℝ) := by
      intro k
      have hc₁ : IntervalIntegrable (fun t ↦ Aop (uH1 N k) (φ t)) volume
          (tGrid T N k) (tGrid T N (k + 1)) :=
        ((Aop (uH1 N k)).continuous.comp hφ.continuous).intervalIntegrable _ _
      have hc₂ : IntervalIntegrable (fun t ↦ ⟪ι (uH1 N k), ι (deriv φ t)⟫_ℝ) volume
          (tGrid T N k) (tGrid T N (k + 1)) :=
        (((innerSL ℝ (ι (uH1 N k))).comp ι).continuous.comp
          (hφ.continuous_deriv le_rfl)).intervalIntegrable _ _
      have hftc : ∫ t in (tGrid T N k)..(tGrid T N (k + 1)), ⟪ι (uH1 N k), ι (deriv φ t)⟫_ℝ =
          ⟪ι (uH1 N k), ι (φ (tGrid T N (k + 1)))⟫_ℝ -
            ⟪ι (uH1 N k), ι (φ (tGrid T N k))⟫_ℝ := by
        have hid : ∀ t, ⟪ι (uH1 N k), ι (deriv φ t)⟫_ℝ =
            ((innerSL ℝ (ι (uH1 N k))).comp ι) (deriv φ t) := fun _ ↦ rfl
        simp_rw [hid]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ ((innerSL ℝ (ι (uH1 N k))).comp ι).hasFDerivAt.comp_hasDerivAt t
            ((hφ.differentiable one_ne_zero t).hasDerivAt)) hc₂
      have hdisc_k : τ * Aop (uH1 N k) (φ (tGrid T N k)) =
          ⟪uSeq N k, ι (φ (tGrid T N k))⟫_ℝ - ⟪uSeq N (k + 1), ι (φ (tGrid T N k))⟫_ℝ := by
        linarith [hdisc N k (φ (tGrid T N k))]
      have hconst : ∫ _ in (tGrid T N k)..(tGrid T N (k + 1)), Aop (uH1 N k) (φ (tGrid T N k)) =
          τ * Aop (uH1 N k) (φ (tGrid T N k)) := by
        rw [intervalIntegral.integral_const, tGrid_succ_sub, smul_eq_mul]
      rw [intervalIntegral.integral_sub hc₁ hc₂, hftc]
      have hsub_int :
          ∫ t in (tGrid T N k)..(tGrid T N (k + 1)), Aop (uH1 N k) (φ t - φ (tGrid T N k)) =
          (∫ t in (tGrid T N k)..(tGrid T N (k + 1)), Aop (uH1 N k) (φ t)) -
            τ * Aop (uH1 N k) (φ (tGrid T N k)) := by
        rw [← hconst, ← intervalIntegral.integral_sub hc₁ intervalIntegrable_const]
        exact intervalIntegral.integral_congr fun t _ ↦ by simp only [map_sub]
      rw [hsub_int, hdisc_k, hsuc N k]
      ring
    have htele : ∑ k : Fin (N + 1),
        (⟪uSeq N k, ι (φ (tGrid T N k))⟫_ℝ - ⟪uSeq N (k + 1), ι (φ (tGrid T N (k + 1)))⟫_ℝ) =
        ⟪u₀, ι (φ 0)⟫_ℝ := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ ⟪uSeq N k, ι (φ (tGrid T N k))⟫_ℝ -
        ⟪uSeq N (k + 1), ι (φ (tGrid T N (k + 1)))⟫_ℝ), Finset.sum_range_sub',
        tGrid_zero, tGrid_top, hφT, map_zero, inner_zero_right, sub_zero, hu0 N]
    have herr : ∀ k : Fin (N + 1),
        ‖∫ t in (tGrid T N k)..(tGrid T N (k + 1)), Aop (uH1 N k) (φ t - φ (tGrid T N k))‖ ≤
          (‖Aop‖ * max Cd 0 * τ ^ 2) * ‖uH1 N k‖ := by
      intro k
      have hk_mem := tGrid_mem_Icc hT N k.isLt.le
      have hle_k := tGrid_le_of_le hT N (Nat.le_succ k)
      have hsub_Icc := ordConnected_Icc.uIcc_subset hk_mem
        (tGrid_mem_Icc hT N (Nat.succ_le_of_lt k.isLt))
      have hbound_t : ∀ t ∈ Ι (tGrid T N k) (tGrid T N (k + 1)),
          ‖Aop (uH1 N k) (φ t - φ (tGrid T N k))‖ ≤ (‖Aop‖ * max Cd 0 * τ) * ‖uH1 N k‖ := by
        intro t ht
        have hftc_φ : φ t - φ (tGrid T N k) = ∫ s in (tGrid T N k)..t, deriv φ s :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun s _ ↦ (hφ.differentiable one_ne_zero s).hasDerivAt)
            ((hφ.continuous_deriv le_rfl).intervalIntegrable _ _)).symm
        have hφ_diff : ‖φ t - φ (tGrid T N k)‖ ≤ max Cd 0 * |t - tGrid T N k| := by
          rw [hftc_φ]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          exact (hCd_mem s (ordConnected_Icc.uIcc_subset hk_mem
            (hsub_Icc (uIoc_subset_uIcc ht)) (uIoc_subset_uIcc hs))).trans (le_max_left _ _)
        have hdt : |t - tGrid T N k| ≤ τ := by
          rw [uIoc_of_le hle_k] at ht
          rw [abs_of_pos (sub_pos.mpr ht.1)]
          dsimp only [τ]
          rw [← tGrid_succ_sub T N k]
          linarith [ht.2]
        calc ‖Aop (uH1 N k) (φ t - φ (tGrid T N k))‖
            ≤ ‖Aop‖ * ‖uH1 N k‖ * ‖φ t - φ (tGrid T N k)‖ := Aop.le_opNorm₂ _ _
          _ ≤ ‖Aop‖ * ‖uH1 N k‖ * (max Cd 0 * τ) := by
              gcongr; exact hφ_diff.trans (mul_le_mul_of_nonneg_left hdt (le_max_right _ _))
          _ = (‖Aop‖ * max Cd 0 * τ) * ‖uH1 N k‖ := by ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound_t
      rw [abs_of_nonneg (sub_nonneg.mpr hle_k), tGrid_succ_sub] at hint
      exact hint.trans_eq (by ring)
    have hcs : ∑ k : Fin (N + 1), τ * ‖uH1 N k‖ ≤ Real.sqrt T * Real.sqrt R := by
      refine (Real.le_sqrt_of_sq_le ?_).trans_eq (Real.sqrt_mul hT.le R)
      rw [← Finset.mul_sum, mul_pow]
      have hsq := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (N + 1))))
        (f := fun k ↦ ‖uH1 N k‖)
      rw [Finset.card_fin] at hsq
      have htau_card : τ * ((N : ℝ) + 1) = T := by
        have hne : (N : ℝ) + 1 ≠ 0 := by positivity
        simp only [τ, stepSize, div_mul_cancel₀ _ hne]
      have hrothe_sq : τ * ∑ k : Fin (N + 1), ‖uH1 N k‖ ^ 2 ≤ R := by
        rw [← norm_rotheLpAbs_sq_eq hT N (uH1 N)]
        exact hR N
      calc τ ^ 2 * (∑ k : Fin (N + 1), ‖uH1 N k‖) ^ 2
          ≤ τ ^ 2 * (↑(N + 1) * ∑ k : Fin (N + 1), ‖uH1 N k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (τ * ((N : ℝ) + 1)) * (τ * ∑ k : Fin (N + 1), ‖uH1 N k‖ ^ 2) := by push_cast; ring
        _ ≤ T * R := mul_le_mul htau_card.le hrothe_sq
            (mul_nonneg hτ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hT.le
    rw [hsum_eq]
    simp_rw [hcell]
    rw [Finset.sum_add_distrib, htele, add_sub_cancel_right, ← Real.norm_eq_abs]
    calc ‖∑ k : Fin (N + 1), ∫ t in (tGrid T N k)..(tGrid T N (k + 1)),
            Aop (uH1 N k) (φ t - φ (tGrid T N k))‖
        ≤ ∑ k : Fin (N + 1), ‖∫ t in (tGrid T N k)..(tGrid T N (k + 1)),
            Aop (uH1 N k) (φ t - φ (tGrid T N k))‖ := norm_sum_le _ _
      _ ≤ ∑ k : Fin (N + 1), (‖Aop‖ * max Cd 0 * τ ^ 2) * ‖uH1 N k‖ :=
          Finset.sum_le_sum fun k _ ↦ herr k
      _ = (‖Aop‖ * max Cd 0 * τ) * ∑ k : Fin (N + 1), τ * ‖uH1 N k‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (‖Aop‖ * max Cd 0 * τ) * (Real.sqrt T * Real.sqrt R) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = C / ((N : ℝ) + 1) := by simp only [C, τ, stepSize]; ring
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_)
  have hden : Tendsto (fun N : ℕ ↦ (N : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop
  simpa only [div_zero] using (tendsto_const_nhds (x := C)).div_atTop hden

private lemma rothe_weak_subseq_converges_abs {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : V →L[ℝ] H) (Aop : V →L[ℝ] StrongDual ℝ V) {T : ℝ} (hT : 0 < T) (u₀ : H)
    (uSeq : ∀ _N : ℕ, ℕ → H) (uH1 : ∀ N : ℕ, Fin (N + 1) → V) (R : ℝ) (hRnn : 0 ≤ R)
    (hR : ∀ N : ℕ, stepSize T N * ∑ k : Fin (N + 1), ‖uH1 N k‖ ^ 2 ≤ R ^ 2)
    (hu0 : ∀ N : ℕ, uSeq N 0 = u₀)
    (hsuc : ∀ N : ℕ, ∀ k : Fin (N + 1), uSeq N (k + 1) = ι (uH1 N k))
    (hdisc : ∀ N : ℕ, ∀ k : Fin (N + 1), ∀ z : V,
      ⟪uSeq N (k + 1), ι z⟫_ℝ + stepSize T N * Aop (uH1 N k) z = ⟪uSeq N k, ι z⟫_ℝ) :
    ∃ (u_inf : ℝ → V) (σ : ℕ → ℕ),
      MemLp u_inf 2 (volume.restrict (Ioo 0 T)) ∧
      StrictMono σ ∧
      (∀ φ : ℝ → V, ContDiff ℝ 1 φ → φ T = 0 →
        ∫ t in Ioo 0 T, (Aop (u_inf t) (φ t) - ⟪ι (u_inf t), ι (deriv φ t)⟫_ℝ) =
          ⟪u₀, ι (φ 0)⟫_ℝ) ∧
      (∀ a b : ℝ, 0 ≤ a → b ≤ T → ∀ vE : V,
        Tendsto (fun n ↦ ∑ k : Fin (σ n + 1),
          (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T (σ n) k) *
            ⟪vE, uH1 (σ n) k⟫_ℝ)
          atTop (𝓝 (∫ s in Ioo a b, ⟪vE, u_inf s⟫_ℝ))) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hRLp : ∀ N : ℕ, ‖rotheLpAbs hT N (uH1 N)‖ ^ 2 ≤ R ^ 2 := fun N ↦
    (norm_rotheLpAbs_sq_eq hT N (uH1 N)).le.trans (hR N)
  let E := Lp V 2 (volume.restrict (Ioo 0 T))
  let Φ := InnerProductSpace.toDual ℝ E
  have hball : ∀ N : ℕ, StrongDual.toWeakDual (Φ (rotheLpAbs hT N (uH1 N))) ∈
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) R := fun N ↦ by
    change WeakDual.toStrongDual (StrongDual.toWeakDual (Φ (rotheLpAbs hT N (uH1 N)))) ∈
      Metric.closedBall (0 : StrongDual ℝ E) R
    rw [StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall, dist_zero_right,
      LinearIsometryEquiv.norm_map]
    exact le_of_sq_le_sq (hRLp N) hRnn
  obtain ⟨f_lim, -, σ, hσ, hf_tend⟩ :=
    (WeakDual.isSeqCompact_closedBall ℝ E 0 R) hball
  let u_inf : E := Φ.symm (WeakDual.toStrongDual f_lim)
  have hweak_conv : ∀ G : E,
      Tendsto (fun n ↦ ⟪G, rotheLpAbs hT (σ n) (uH1 (σ n))⟫_ℝ) atTop (𝓝 ⟪G, u_inf⟫_ℝ) := fun G ↦ by
    have hev := (WeakDual.eval_continuous (𝕜 := ℝ) (E := E) G).tendsto f_lim |>.comp hf_tend
    have hlim : ⟪G, u_inf⟫_ℝ = f_lim G := by
      rw [real_inner_comm]
      exact congrArg (fun L : StrongDual ℝ E ↦ L G) (Φ.apply_symm_apply _)
    rw [hlim]
    simpa only [Function.comp_def, StrongDual.toWeakDual_apply, Φ,
      InnerProductSpace.toDual_apply_apply, real_inner_comm] using hev
  refine ⟨(u_inf : ℝ → V), σ, Lp.memLp u_inf, hσ, fun φ hφ hφT ↦ ?_,
      fun a b ha hb vE ↦ ?_⟩
  · rw [← variationalTestRepAbs_inner_eq ι Aop T hφ u_inf]
    exact tendsto_nhds_unique (hweak_conv (variationalTestRepAbs ι Aop T hφ))
      ((tendsto_variationalTestRepAbs_rotheLpAbs ι Aop hT u₀ uSeq uH1 (R ^ 2) hRLp hu0 hsuc
        hdisc hφ hφT).comp hσ.tendsto_atTop)
  · have hlim := hweak_conv (indicatorConstLp 2 (measurableSet_Ioo (a := a) (b := b))
      (measure_restrict_Ioo_ne_top T _) vE)
    rw [← inner_indicatorConstLp_Ioo_eq ha hb vE u_inf]
    simp_rw [← inner_indicatorConstLp_rotheLpAbs hT _ _ vE]
    exact hlim

end AbstractRothe

/-! ### 2. Rothe Convergence and Maximum Principle (`lem:parabolic-maximum-principle`) -/

section MaximumPrinciple

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private noncomputable def rotheU1 {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) (u₀ : L2Ω' Ω) (N : ℕ) (k : Fin (N + 1)) : H10Ω' Ω :=
  semiDiscreteSeqH1 (isCoercive_cAL_of_laplacian_nonpos hΔ (stepSize_pos hT N)) u₀ k

private lemma norm_semiDiscreteSeqH1_sq {ψ : TauCeti.Wkp volume Ω ⊤ 2} {τ : ℝ}
    (hcoerc : IsCoercive (cAL ψ τ)) (u₀ : L2Ω' Ω) (k : ℕ) :
    ‖semiDiscreteSeqH1 hcoerc u₀ k‖ ^ 2 =
      ‖semiDiscreteSeq hcoerc u₀ (k + 1)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (semiDiscreteSeqH1 hcoerc u₀ k : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
  have hlo := min_mul_norm_sq_le_semiDiscreteNormSq (1 : ℝ) (semiDiscreteSeqH1 hcoerc u₀ k)
  have hhi := semiDiscreteNormSq_le_max_mul_norm_sq (1 : ℝ) (semiDiscreteSeqH1 hcoerc u₀ k)
  rw [min_self] at hlo
  rw [max_self] at hhi
  rw [semiDiscreteNormSq_def, ← semiDiscreteSeq_succ] at hlo hhi
  simp only [one_mul] at hlo hhi
  exact le_antisymm hlo hhi

private lemma rotheU1_sum_norm_sq_le {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) (u₀ : L2Ω' Ω) (N : ℕ) :
    stepSize T N * ∑ k : Fin (N + 1), ‖rotheU1 hΔ hT u₀ N k‖ ^ 2 ≤ (T + 1 / 2) * ‖u₀‖ ^ 2 := by
  let τ := stepSize T N
  have hτ := stepSize_pos hT N
  let hcoerc := isCoercive_cAL_of_laplacian_nonpos hΔ hτ
  have hsplit : τ * ∑ k : Fin (N + 1), ‖rotheU1 hΔ hT u₀ N k‖ ^ 2 =
      (∑ k : Fin (N + 1), τ * ‖semiDiscreteSeq hcoerc u₀ (k + 1)‖ ^ 2) +
        τ * ∑ k : Fin (N + 1),
          ‖TauCeti.W1p.gradient (semiDiscreteSeqH1 hcoerc u₀ k : TauCeti.W1p volume Ω 2)‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change τ * ‖semiDiscreteSeqH1 hcoerc u₀ k‖ ^ 2 = _
    rw [norm_semiDiscreteSeqH1_sq]
    ring
  have hval_sum : ∑ k : Fin (N + 1), τ * ‖semiDiscreteSeq hcoerc u₀ (k + 1)‖ ^ 2 ≤
      T * ‖u₀‖ ^ 2 := by
    have hk_le : ∀ k : Fin (N + 1), ‖semiDiscreteSeq hcoerc u₀ (k + 1)‖ ^ 2 ≤ ‖u₀‖ ^ 2 := fun k ↦ by
      have hstab := semiDiscrete_sum_sq_grad_le hcoerc hΔ hτ.le u₀ (k + 1)
      have hnn : 0 ≤ τ * ∑ j ∈ Finset.range (k + 1),
          ‖TauCeti.W1p.gradient (semiDiscreteSeqH1 hcoerc u₀ j : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
        mul_nonneg hτ.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    calc ∑ k : Fin (N + 1), τ * ‖semiDiscreteSeq hcoerc u₀ (k + 1)‖ ^ 2
        ≤ ∑ _k : Fin (N + 1), τ * ‖u₀‖ ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hk_le k) hτ.le
      _ = ((N : ℝ) + 1) * τ * ‖u₀‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
      _ = T * ‖u₀‖ ^ 2 := by
          have hne : (N : ℝ) + 1 ≠ 0 := by positivity
          simp only [τ, stepSize, mul_div_cancel₀ _ hne]
  have hgrad_sum :
      τ * ∑ k : Fin (N + 1),
          ‖TauCeti.W1p.gradient (semiDiscreteSeqH1 hcoerc u₀ k : TauCeti.W1p volume Ω 2)‖ ^ 2 ≤
        (1 / 2) * ‖u₀‖ ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      ‖TauCeti.W1p.gradient (semiDiscreteSeqH1 hcoerc u₀ k : TauCeti.W1p volume Ω 2)‖ ^ 2)]
    have hstab := semiDiscrete_sum_sq_grad_le hcoerc hΔ hτ.le u₀ (N + 1)
    linarith [sq_nonneg ‖semiDiscreteSeq hcoerc u₀ (N + 1)‖]
  rw [show stepSize T N = τ from rfl, hsplit]
  linarith

private noncomputable def rotheU0Seq {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) (u₀ : L2Ω' Ω) (N : ℕ) : ℕ → L2Ω' Ω :=
  semiDiscreteSeq (isCoercive_cAL_of_laplacian_nonpos hΔ (stepSize_pos hT N)) u₀

private lemma rotheStep_eq {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) (u₀ : L2Ω' Ω) (N : ℕ) (k : Fin (N + 1)) (z : H10Ω' Ω) :
    ⟪rotheU0Seq hΔ hT u₀ N (k + 1), TauCeti.W1p0.valueL z⟫_ℝ +
        stepSize T N * driftDiffusionOp ψ (rotheU1 hΔ hT u₀ N k) z =
      ⟪rotheU0Seq hΔ hT u₀ N k, TauCeti.W1p0.valueL z⟫_ℝ := by
  have hs := semiDiscreteSeq_spec
    (isCoercive_cAL_of_laplacian_nonpos hΔ (stepSize_pos hT N)) u₀ k z
  rw [cA_def] at hs
  simpa only [rotheU0Seq, rotheU1, semiDiscreteSeq_succ, TauCeti.W1p0.valueL_apply,
    driftDiffusionOp_apply] using hs

private lemma rothe_subseq_limit {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) (u₀ : L2Ω' Ω) :
    ∃ (u_inf : ℝ → H10Ω' Ω) (σ : ℕ → ℕ),
      StrictMono σ ∧
      IsDriftDiffusionVariationalSol ψ T u₀ u_inf ∧
      ∀ a b : ℝ, 0 ≤ a → b ≤ T → ∀ vE : H10Ω' Ω,
        Tendsto (fun n ↦ ∑ k : Fin (σ n + 1),
          (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T (σ n) k) *
            ⟪vE, rotheU1 hΔ hT u₀ (σ n) k⟫_ℝ)
          atTop (𝓝 (∫ s in Ioo a b, ⟪vE, u_inf s⟫_ℝ)) := by
  have : SeparableSpace (H10Ω' Ω) := TauCeti.W1p0.separableSpace ENNReal.ofNat_ne_top
  have hR_bd : ∀ N : ℕ, stepSize T N * ∑ k : Fin (N + 1), ‖rotheU1 hΔ hT u₀ N k‖ ^ 2 ≤
      (Real.sqrt ((T + 1 / 2) * ‖u₀‖ ^ 2)) ^ 2 := fun N ↦
    (rotheU1_sum_norm_sq_le hΔ hT u₀ N).trans_eq (Real.sq_sqrt (by positivity)).symm
  have hu0 : ∀ N : ℕ, rotheU0Seq hΔ hT u₀ N 0 = u₀ := fun N ↦ semiDiscreteSeq_zero _ _
  have hsuc : ∀ N : ℕ, ∀ k : Fin (N + 1),
      rotheU0Seq hΔ hT u₀ N (k + 1) = TauCeti.W1p0.valueL (rotheU1 hΔ hT u₀ N k) :=
    fun N k ↦ (semiDiscreteSeq_succ _ _ _).trans (TauCeti.W1p0.valueL_apply _).symm
  have hdisc : ∀ N : ℕ, ∀ k : Fin (N + 1), ∀ z : H10Ω' Ω,
      ⟪rotheU0Seq hΔ hT u₀ N (k + 1), TauCeti.W1p0.valueL z⟫_ℝ +
        stepSize T N * driftDiffusionOp ψ (rotheU1 hΔ hT u₀ N k) z =
      ⟪rotheU0Seq hΔ hT u₀ N k, TauCeti.W1p0.valueL z⟫_ℝ :=
    rotheStep_eq hΔ hT u₀
  obtain ⟨u_inf, σ, hmem, hσ, hvar_fn, hconv⟩ := rothe_weak_subseq_converges_abs
    (V := H10Ω' Ω) (H := L2Ω' Ω) TauCeti.W1p0.valueL (driftDiffusionOp ψ) hT u₀
    (rotheU0Seq hΔ hT u₀) (rotheU1 hΔ hT u₀)
    (Real.sqrt ((T + 1 / 2) * ‖u₀‖ ^ 2)) (Real.sqrt_nonneg _) hR_bd hu0 hsuc hdisc
  refine ⟨u_inf, σ, hσ, (isDriftDiffusionVariationalSol_iff ψ T u₀ _).mpr
    ⟨hmem, fun φ hφ hφT ↦ ?_⟩, hconv⟩
  simpa only [driftDiffusionOp_apply, TauCeti.W1p0.valueL_apply] using hvar_fn φ hφ hφT

private lemma rothe_weak_subseq_converges {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) {u₀ : L2Ω' Ω} {u : ℝ → H10Ω' Ω} {u' : ℝ → StrongDual ℝ (H10Ω' Ω)}
    {w : ℝ → L2Ω' Ω} (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ a b : ℝ, 0 ≤ a → b ≤ T → ∀ vE : H10Ω' Ω,
        Tendsto (fun n ↦ ∑ k : Fin (σ n + 1),
          (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T (σ n) k) *
            ⟪vE, rotheU1 hΔ hT u₀ (σ n) k⟫_ℝ)
          atTop (𝓝 (∫ s in Ioo a b, ⟪vE, u s⟫_ℝ)) := by
  obtain ⟨u_inf, σ, hσ, hvar, hconv⟩ := rothe_subseq_limit hΔ hT u₀
  obtain ⟨u'_lim, w_lim, hU_lim⟩ := exists_weakSol_of_variationalSol hT hvar
  have hu_ae : u_inf =ᵐ[volume.restrict (Ioo 0 T)] u := isDriftDiffusionWeakSol_ae_eq hU_lim hU
  refine ⟨σ, hσ, fun a b ha hb vE ↦ ?_⟩
  have heq : ∫ s in Ioo a b, ⟪vE, u_inf s⟫_ℝ = ∫ s in Ioo a b, ⟪vE, u s⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha hb) hu_ae] with s hs
    rw [hs]
  rw [← heq]
  exact hconv a b ha hb vE

private lemma exists_Ioo_subset_Icc_ball {T t δ : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) (hδ : 0 < δ) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ ∀ s ∈ Ioo a b, s ∈ Icc 0 T ∧ dist s t < δ := by
  by_cases htT : t < T
  · refine ⟨t, min T (t + δ / 2), ht.1, lt_min htT (by linarith), min_le_left _ _, fun s hs ↦ ?_⟩
    refine ⟨⟨ht.1.trans hs.1.le, hs.2.le.trans (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]; linarith [hs.2.trans_le (min_le_right _ _)]
  · have hteq : t = T := le_antisymm ht.2 (not_lt.mp htT)
    refine ⟨max 0 (T - δ / 2), T, le_max_left _ _, max_lt hT (by linarith), le_rfl, fun s hs ↦ ?_⟩
    refine ⟨⟨(le_max_left _ _).trans hs.1.le, hs.2.le⟩, ?_⟩
    rw [hteq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2), neg_sub]
    linarith [(le_max_right 0 (T - δ / 2)).trans_lt hs.1]

private lemma continuousOn_bounds_of_setIntegral_Ioo {T C : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 T))
    (hint : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
      0 ≤ ∫ s in Ioo a b, g s ∧ ∫ s in Ioo a b, g s ≤ (b - a) * C) :
    ∀ t ∈ Icc 0 T, 0 ≤ g t ∧ g t ≤ C := by
  intro t ht
  have hint_ab : ∀ {a b : ℝ}, 0 ≤ a → b ≤ T → IntegrableOn g (Ioo a b) volume := fun ha0 hbT ↦
    hg.integrableOn_Icc.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha0 hbT))
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp (hg t ht) (-g t / 2) (by linarith)
    obtain ⟨a, b, ha0, hab, hbT, hIoo⟩ := exists_Ioo_subset_Icc_ball hT ht hδ
    have hle : ∫ s in Ioo a b, g s ≤ ∫ _ in Ioo a b, (g t / 2) := by
      refine setIntegral_mono_on (hint_ab ha0 hbT) (integrableOn_const measure_Ioo_lt_top.ne)
        measurableSet_Ioo fun s hs ↦ ?_
      have hd := hdist (hIoo s hs).1 (hIoo s hs).2
      rw [Real.dist_eq] at hd; linarith [le_abs_self (g s - g t)]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul] at hle
    have hneg : (b - a) * (g t / 2) < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hab) (by linarith)
    linarith [(hint a b ha0 hab hbT).1]
  · by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ, hdist⟩ :=
      Metric.continuousWithinAt_iff.mp (hg t ht) ((g t - C) / 2) (by linarith)
    obtain ⟨a, b, ha0, hab, hbT, hIoo⟩ := exists_Ioo_subset_Icc_ball hT ht hδ
    have hge : ∫ _ in Ioo a b, ((C + g t) / 2) ≤ ∫ s in Ioo a b, g s := by
      refine setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne) (hint_ab ha0 hbT)
        measurableSet_Ioo fun s hs ↦ ?_
      have hd := hdist (hIoo s hs).1 (hIoo s hs).2
      rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le hab.le, smul_eq_mul] at hge
    have hlt : (b - a) * C < (b - a) * ((C + g t) / 2) :=
      mul_lt_mul_of_pos_left (by linarith) (sub_pos.mpr hab)
    linarith [(hint a b ha0 hab hbT).2]

private lemma ae_nonneg_le_of_forall_setIntegral
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {M : ℝ} (hM : 0 ≤ M) (f : L2Ω' Ω)
    (hE : ∀ E : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet E →
      0 ≤ ∫ x in E, f x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x in E, f x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ f x ∧ f x ≤ M := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  let μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let g := (Lp.aestronglyMeasurable f).mk f
  have hfg : (f : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[μ] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_int : Integrable g μ := ((Lp.memLp f).integrable one_le_two).congr hfg
  have hnonneg : ∀ᵐ x ∂μ, 0 ≤ g x := by
    let E := {x | 0 < -g x}
    have hEm : MeasurableSet E := measurableSet_lt measurable_const
      (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable.neg
    have hμE : μ E = 0 := by
      by_contra hnz
      have hgt := setIntegral_gt_gt (f := fun x ↦ -g x) le_rfl hg_int.neg.integrableOn hnz
      have heq : ∫ x in E, -g x ∂μ = -∫ x in E, f x ∂μ := by
        rw [integral_neg, setIntegral_congr_ae hEm (hfg.symm.mono fun x hx _ ↦ hx)]
      linarith [(hE E hEm).1]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμE] with x hx
    change ¬(0 < -g x) at hx; linarith
  have hle : ∀ᵐ x ∂μ, g x ≤ M := by
    let E := {x | M < g x}
    have hEm : MeasurableSet E := measurableSet_lt measurable_const
      (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hμE : μ E = 0 := by
      by_contra hnz
      have hgt := setIntegral_gt_gt hM hg_int.integrableOn hnz
      have heq : ∫ x in E, g x ∂μ = ∫ x in E, f x ∂μ :=
        setIntegral_congr_ae hEm (hfg.symm.mono fun x hx _ ↦ hx)
      linarith [(hE E hEm).2]
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hμE] with x hx
    change ¬(M < g x) at hx; exact not_lt.mp hx
  filter_upwards [hfg, hnonneg, hle] with x hxg h1 h2
  rw [hxg]; exact ⟨h1, h2⟩

private lemma setIntegral_solW_bounds
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) {M : ℝ} (hM : 0 ≤ M) {u₀ : L2Ω' Ω}
    (h₀_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ u₀ x)
    (h₀_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u₀ x ≤ M)
    {u : ℝ → H10Ω' Ω} {u' : ℝ → StrongDual ℝ (H10Ω' Ω)} {w : ℝ → L2Ω' Ω}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w)
    (t : Icc 0 T) (E : Set (EuclideanSpace ℝ (Fin d))) (hEm : MeasurableSet E) :
    0 ≤ ∫ x in E, w t x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
      ∫ x in E, w t x
        ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
        M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hbdd
  obtain ⟨σ, -, hconv⟩ := rothe_weak_subseq_converges hΔ hT hU
  let χE : L2Ω' Ω := indicatorConstLp 2 hEm (measure_ne_top _ _) (1 : ℝ)
  let vE : H10Ω' Ω :=
    (InnerProductSpace.toDual ℝ (H10Ω' Ω)).symm ((innerSL ℝ χE).comp TauCeti.W1p0.valueL)
  have hvE_apply : ∀ v : H10Ω' Ω,
      ⟪vE, v⟫_ℝ = ∫ x in E, valΩ' v x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro v
    rw [InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, L2.inner_indicatorConstLp_one, TauCeti.W1p0.valueL_apply]
  let g : ℝ → ℝ := fun s ↦ ⟪χE, w (projIcc 0 T hT.le s)⟫_ℝ
  have hg_cont : ContinuousOn g (Icc 0 T) :=
    (innerSL ℝ χE).continuous.comp_continuousOn
      (hU.continuousOn_w.comp
        (Continuous.continuousOn (continuous_subtype_val.comp continuous_projIcc))
        fun s _ ↦ (projIcc 0 T hT.le s).2)
  have hg_int : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
      0 ≤ ∫ s in Ioo a b, g s ∧
        ∫ s in Ioo a b, g s ≤
          (b - a) * (M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E) := by
    intro a b ha hab hb
    have hFab_rothe : ∀ N : ℕ,
        0 ≤ (∑ k : Fin (N + 1),
            (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k) *
              ⟪vE, rotheU1 hΔ hT u₀ N k⟫_ℝ) ∧
          (∑ k : Fin (N + 1),
            (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k) *
              ⟪vE, rotheU1 hΔ hT u₀ N k⟫_ℝ) ≤
            (b - a) * (M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E) := by
      intro N
      have hinner_eq : (∑ k : Fin (N + 1),
          (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k) *
            ⟪vE, rotheU1 hΔ hT u₀ N k⟫_ℝ) =
          ∑ k : Fin (N + 1),
            (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k) *
              ∫ x in E, valΩ' (rotheU1 hΔ hT u₀ N k) x
                ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hvE_apply]
      have hsum_meas : ∑ k : Fin (N + 1),
          (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k) = b - a := by
        have hbiU := measure_biUnion_finset
          (f := fun k : Fin (N + 1) ↦ Ioo a b ∩ rotheCell T N k)
          (fun i _ j _ hij ↦ (rotheCell_pairwise_disjoint hT N hij).mono
            inter_subset_right inter_subset_right)
          (fun _ _ ↦ measurableSet_Ioo.inter measurableSet_Ioc)
          (s := (Finset.univ : Finset (Fin (N + 1)))) (μ := volume.restrict (Ioo 0 T))
        have hbiU_eq : (⋃ k ∈ (Finset.univ : Finset (Fin (N + 1))),
            Ioo a b ∩ rotheCell T N k) = Ioo a b := by
          rw [← inter_iUnion₂]
          simp only [Finset.mem_univ, iUnion_true]
          rw [iUnion_rotheCell_eq_Ioc hT N,
            inter_eq_left.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc ha hb))]
        rw [hbiU_eq] at hbiU
        simp only [measureReal_def]
        rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _), ← hbiU,
          Measure.restrict_apply measurableSet_Ioo,
          inter_eq_left.2 (Ioo_subset_Ioo ha hb), Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
      have hstep_bd : ∀ k : Fin (N + 1),
          0 ≤ ∫ x in E, valΩ' (rotheU1 hΔ hT u₀ N k) x
              ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
            ∫ x in E, valΩ' (rotheU1 hΔ hT u₀ N k) x
              ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) ≤
              M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E := by
        intro k
        have hmp := semiDiscreteSeq_nonneg_le_ae hΔ (stepSize_pos hT N) hM h₀_nonneg h₀_le (k + 1)
        rw [semiDiscreteSeq_succ] at hmp
        change ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ valΩ' (rotheU1 hΔ hT u₀ N k) x ∧ valΩ' (rotheU1 hΔ hT u₀ N k) x ≤ M at hmp
        refine ⟨setIntegral_nonneg_of_ae (hmp.mono fun _ hx ↦ hx.1), ?_⟩
        calc ∫ x in E, valΩ' (rotheU1 hΔ hT u₀ N k) x
              ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
            ≤ ∫ _ in E, M ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
              setIntegral_mono_ae ((Lp.memLp _).integrable one_le_two).integrableOn
                (integrableOn_const (measure_ne_top _ _)) (hmp.mono fun _ hx ↦ hx.2)
          _ = M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hinner_eq]
      refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg ENNReal.toReal_nonneg (hstep_bd k).1, ?_⟩
      calc ∑ k : Fin (N + 1),
              (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k) *
                ∫ x in E, valΩ' (rotheU1 hΔ hT u₀ N k) x
                  ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
          ≤ ∑ k : Fin (N + 1),
              (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k) *
                (M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E) :=
              Finset.sum_le_sum fun k _ ↦
                mul_le_mul_of_nonneg_left (hstep_bd k).2 ENNReal.toReal_nonneg
        _ = (∑ k : Fin (N + 1),
              (volume.restrict (Ioo 0 T)).real (Ioo a b ∩ rotheCell T N k)) *
              (M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E) :=
              (Finset.sum_mul _ _ _).symm
        _ = (b - a) * (M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E) := by
              rw [hsum_meas]
    have hFab_lim : (∫ s in Ioo a b, ⟪vE, u s⟫_ℝ) = ∫ s in Ioo a b, g s := by
      have hae_u := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl) hU.value_ae_eq_w
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [(ae_restrict_iff' (measurableSet_Ioo (a := a) (b := b))).mp hae_u]
        with s hsw hsI
      rw [hvE_apply, valΩ', ← TauCeti.W1p0.valueL_apply, hsw hsI]
      simp only [g, projIcc_of_mem hT.le (Ioo_subset_Icc_self (Ioo_subset_Ioo ha hb hsI)),
        χE, L2.inner_indicatorConstLp_one]
    have hconv_ab := hconv a b ha hb vE
    have hle1 : 0 ≤ ∫ s in Ioo a b, ⟪vE, u s⟫_ℝ :=
      ge_of_tendsto hconv_ab (Eventually.of_forall fun n ↦ (hFab_rothe (σ n)).1)
    have hle2 : ∫ s in Ioo a b, ⟪vE, u s⟫_ℝ ≤
        (b - a) * (M * (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).real E) :=
      le_of_tendsto hconv_ab (Eventually.of_forall fun n ↦ (hFab_rothe (σ n)).2)
    rw [hFab_lim] at hle1 hle2
    exact ⟨hle1, hle2⟩
  have hgt := continuousOn_bounds_of_setIntegral_Ioo hT hg_cont hg_int t.1 t.2
  simpa only [g, projIcc_of_mem hT.le t.2, χE, L2.inner_indicatorConstLp_one] using hgt

/-- **Lemma `lem:parabolic-maximum-principle` (Repaired two-sided bound)**: if `Ω` is bounded,
`Δψ ≤ 0` a.e. on `Ω`, `0 < T`, `0 ≤ M`, and `u₀ ∈ L²(Ω)` satisfies `0 ≤ u₀ ≤ M` a.e. on `Ω`, then
any weak solution `(u, u', w)` of `\eqref{eq:drift-diffusion}` satisfies:
* `0 ≤ w(t) ≤ M` a.e. on `Ω` for every `t ∈ [0, T]`; and
* `0 ≤ u(t) ≤ M` a.e. on `Ω` for almost every `t ∈ (0, T)`. -/
theorem parabolic_maximum_principle
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) {M : ℝ} (hM : 0 ≤ M)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₀_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ u₀ x)
    (h₀_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u₀ x ≤ M)
    {u : ℝ → TauCeti.W1p0 volume Ω 2}
    {u' : ℝ → StrongDual ℝ (TauCeti.W1p0 volume Ω 2)}
    {w : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hU : IsDriftDiffusionWeakSol ψ T u₀ u u' w) :
    (∀ t : Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ w t x ∧ w t x ≤ M) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ TauCeti.W1p.value (u t : TauCeti.W1p volume Ω 2) x ∧
        TauCeti.W1p.value (u t : TauCeti.W1p volume Ω 2) x ≤ M) := by
  have hwt_bound : ∀ t : Icc 0 T,
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ w t x ∧ w t x ≤ M := fun t ↦
    ae_nonneg_le_of_forall_setIntegral hbdd hM (w t) fun E hEm ↦
      setIntegral_solW_bounds hbdd hΔ hT hM h₀_nonneg h₀_le hU t E hEm
  refine ⟨hwt_bound, ?_⟩
  filter_upwards [hU.value_ae_eq_w, ae_restrict_mem (measurableSet_Ioo (a := 0) (b := T))]
    with t ht htI
  have ht_Icc : t ∈ Icc 0 T := Ioo_subset_Icc_self htI
  rw [TauCeti.W1p0.valueL_apply] at ht
  filter_upwards [Lp.ext_iff.mp ht, hwt_bound ⟨t, ht_Icc⟩] with x hx1 hx2
  rw [hx1]
  exact hx2

/-- **Lemma `lem:parabolic-maximum-principle`** specialized to the canonical weak solution
`(driftDiffusionSolU, driftDiffusionSolDeriv, driftDiffusionSolW)`. -/
theorem driftDiffusionSol_maximum_principle
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) {M : ℝ} (hM : 0 ≤ M)
    {u₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₀_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ u₀ x)
    (h₀_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u₀ x ≤ M) :
    (∀ t : Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ driftDiffusionSolW ψ hT u₀ t x ∧ driftDiffusionSolW ψ hT u₀ t x ≤ M) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ TauCeti.W1p.value (driftDiffusionSolU ψ hT u₀ t : TauCeti.W1p volume Ω 2) x ∧
        TauCeti.W1p.value (driftDiffusionSolU ψ hT u₀ t : TauCeti.W1p volume Ω 2) x ≤ M) :=
  parabolic_maximum_principle hbdd hΔ hT hM h₀_nonneg h₀_le (driftDiffusionSol_spec ψ hT u₀)

/-- **Lemma `lem:parabolic-maximum-principle`** for `L^∞(Ω)` initial data `0 ≤ u₀ ≤ M` a.e. -/
theorem driftDiffusionSolLinfty_maximum_principle
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ψ : TauCeti.Wkp volume Ω ⊤ 2}
    (hΔ : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), laplacianWkp ψ x ≤ 0)
    {T : ℝ} (hT : 0 < T) {M : ℝ} (hM : 0 ≤ M)
    {u₀ : Lp ℝ ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₀_nonneg : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ u₀ x)
    (h₀_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u₀ x ≤ M) :
    (∀ t : Icc 0 T, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ driftDiffusionSolLinftyW hbdd ψ hT u₀ t x ∧
        driftDiffusionSolLinftyW hbdd ψ hT u₀ t x ≤ M) ∧
    (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ TauCeti.W1p.value
          (driftDiffusionSolLinftyU hbdd ψ hT u₀ t : TauCeti.W1p volume Ω 2) x ∧
        TauCeti.W1p.value
          (driftDiffusionSolLinftyU hbdd ψ hT u₀ t : TauCeti.W1p volume Ω 2) x ≤ M) :=
  parabolic_maximum_principle hbdd hΔ hT hM
    ((lpTopToL2_ae_eq hbdd u₀).and h₀_nonneg |>.mono fun _ ⟨h1, h2⟩ ↦ h1 ▸ h2)
    ((lpTopToL2_ae_eq hbdd u₀).and h₀_le |>.mono fun _ ⟨h1, h2⟩ ↦ h1 ▸ h2)
    (driftDiffusionSolLinfty_spec hbdd ψ hT u₀)

end MaximumPrinciple

end Papers.arxiv_2410_05040

end
