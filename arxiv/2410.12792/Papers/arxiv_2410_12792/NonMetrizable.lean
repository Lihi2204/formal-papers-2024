module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis David Rivera, "A convergence not
   metrizable", arXiv:2410.12792 (v2), https://arxiv.org/abs/2410.12792v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Baire.BaireClassOne
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2410_12792.Defs

import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UrysohnsLemma

/-!
# Non-Metrizability of Pointwise Convergence on Function Spaces

This module formalizes the main proposition and complete proof of Luis David Rivera,
*A convergence not metrizable* (`arXiv:2410.12792v2`):

> If $(M, d_M)$ is a complete, nonempty, strongly second countable metric space and $(N, d_N)$ is a
> metric space having a non-unitary path-component, then there does not exist a metric $d$ on
> $\mathcal{F}(M, N) = (M \to N)$ whose sequential convergence coincides with pointwise convergence.

## Main declarations

- `Papers.arxiv_2410_12792.stepIndicator`: piecewise constant function equal to `a` on `D` and `b`
  on `Dᶜ`.
- `Papers.arxiv_2410_12792.not_continuousAt_stepIndicator`: when `D` and `Dᶜ` are both dense and
  `a ≠ b` in a $T_2$ space, `stepIndicator D a b` is discontinuous at every point of `M`.
- `Papers.arxiv_2410_12792.finitePrefixApprox`,
  `Papers.arxiv_2410_12792.tendsto_finitePrefixApprox`: finite-prefix approximations `φ_n` and
  their pointwise convergence to `φ`.
- `Papers.arxiv_2410_12792.exists_continuous_tendsto_singleton_approx`,
  `Papers.arxiv_2410_12792.exists_pairwiseDisjoint_ball_radius`,
  `Papers.arxiv_2410_12792.exists_continuous_tendsto_finitePrefixApprox`: Urysohn continuous
  approximations to `φ_n` along a continuous path joining `b` to `a`.
- `Papers.arxiv_2410_12792.isMeagre_setOf_not_continuousAt`,
  `Papers.arxiv_2410_12792.not_isMeagre_univ_of_baireSpace`: Baire class one generic continuity
  (meagre discontinuity locus) and Baire category non-meagreness of nonempty Baire spaces.
- `Papers.arxiv_2410_12792.not_exists_metric_tendsto_iff_pointwise`: main non-metrizability
  proposition.
- `Papers.arxiv_2410_12792.not_exists_metric_tendsto_iff_pointwise_real`: specialization to
  `ℝ → ℝ`.

## Source correspondence

- `A_convergence_not_metrizable.tex`:
  - Lines 104–110: Main Proposition.
  - Lines 122–131: Construction and everywhere-discontinuity of `φ`.
  - Lines 132–142: Finite-prefix sequence `φ_n` converging pointwise to `φ`.
  - Lines 143–186: Urysohn continuous approximations `f_m^1` (case `n = 1`) and `f_m^n`
    (general `n`).
  - Lines 187–196: Closure of `C(M, N)` under sequential pointwise limits (`IsBaireClassOne φ`).
  - Lines 197–202: Meagreness of the discontinuity set of `φ` and Baire Category Theorem
    contradiction.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped Topology

namespace Papers.arxiv_2410_12792

/-! ### Piecewise indicator `φ` and finite-prefix approximations `φ_n` -/

/-- Piecewise constant function equal to `a` on `D` and `b` on `Dᶜ`. -/
@[expose]
noncomputable def stepIndicator {M N : Type*} (D : Set M) (a b : N) (x : M) : N := by
  classical exact if x ∈ D then a else b

/-- Definitional unfolding of `stepIndicator`. -/
theorem stepIndicator_def {M N : Type*} (D : Set M) (a b : N) (x : M) :
    stepIndicator D a b x = by classical exact if x ∈ D then a else b :=
  rfl

/-- Evaluation of `stepIndicator D a b` at a point `x ∈ D`. -/
@[simp]
theorem stepIndicator_of_mem {M N : Type*} {D : Set M} {a b : N} {x : M} (hx : x ∈ D) :
    stepIndicator D a b x = a := by
  classical
  simp [stepIndicator, hx]

/-- Evaluation of `stepIndicator D a b` at a point `x ∉ D`. -/
@[simp]
theorem stepIndicator_of_notMem {M N : Type*} {D : Set M} {a b : N} {x : M} (hx : x ∉ D) :
    stepIndicator D a b x = b := by
  classical
  simp [stepIndicator, hx]

/-- When `D` and `Dᶜ` are both dense in `M` and `a ≠ b` in a $T_2$ space `N`, the piecewise
indicator `stepIndicator D a b` is discontinuous at every point `x : M`. -/
theorem not_continuousAt_stepIndicator {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [T2Space N] {D : Set M} (hD : Dense D) (hDc : Dense Dᶜ) {a b : N} (hab : a ≠ b) (x : M) :
    ¬ ContinuousAt (stepIndicator D a b) x := by
  intro hc
  obtain ⟨U, V, hUo, hVo, haU, hbV, hUV⟩ := t2_separation hab
  by_cases hx : x ∈ D
  · have hfx : stepIndicator D a b x ∈ U := by rwa [stepIndicator_of_mem hx]
    have hpre : stepIndicator D a b ⁻¹' U ∈ 𝓝 x := hc.preimage_mem_nhds (hUo.mem_nhds hfx)
    obtain ⟨y, hyc, hyU⟩ := hDc.inter_nhds_nonempty hpre
    have hfy : stepIndicator D a b y = b := stepIndicator_of_notMem hyc
    exact disjoint_left.1 hUV (hfy ▸ hyU) hbV
  · have hfx : stepIndicator D a b x ∈ V := by rwa [stepIndicator_of_notMem hx]
    have hpre : stepIndicator D a b ⁻¹' V ∈ 𝓝 x := hc.preimage_mem_nhds (hVo.mem_nhds hfx)
    obtain ⟨y, hyD, hyV⟩ := hD.inter_nhds_nonempty hpre
    have hfy : stepIndicator D a b y = a := stepIndicator_of_mem hyD
    exact disjoint_left.1 hUV haU (hfy ▸ hyV)

/-- Initial segment `{e 0, ..., e n}` of a sequence `e : ℕ → M`. -/
def finitePrefixSet {M : Type*} (e : ℕ → M) (n : ℕ) : Set M :=
  e '' Iic n

/-- Membership characterization for `finitePrefixSet e n`. -/
@[simp]
theorem mem_finitePrefixSet_iff {M : Type*} {e : ℕ → M} {n : ℕ} {x : M} :
    x ∈ finitePrefixSet e n ↔ ∃ k ≤ n, e k = x :=
  Iff.rfl

/-- Each finite prefix set `finitePrefixSet e n` is finite. -/
theorem finite_finitePrefixSet {M : Type*} (e : ℕ → M) (n : ℕ) :
    (finitePrefixSet e n).Finite :=
  (finite_Iic n).image e

/-- Finite-prefix approximation `φ_n` taking value `a` on `{e 0, ..., e n}` and `b` elsewhere. -/
noncomputable def finitePrefixApprox {M N : Type*} (e : ℕ → M) (a b : N) (n : ℕ) : M → N :=
  stepIndicator (finitePrefixSet e n) a b

/-- The sequence of finite-prefix approximations `finitePrefixApprox e a b n` converges pointwise
to `stepIndicator (range e) a b` as `n → ∞`. -/
theorem tendsto_finitePrefixApprox {M N : Type*} [TopologicalSpace N] (e : ℕ → M) (a b : N)
    (x : M) :
    Tendsto (fun n ↦ finitePrefixApprox e a b n x) atTop (𝓝 (stepIndicator (range e) a b x)) := by
  by_cases hx : x ∈ range e
  · obtain ⟨k, rfl⟩ := hx
    rw [stepIndicator_of_mem (mem_range_self k)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    symm
    exact stepIndicator_of_mem ⟨k, hn, rfl⟩
  · rw [stepIndicator_of_notMem hx]
    have hconst : ∀ n, finitePrefixApprox e a b n x = b := by
      intro n
      apply stepIndicator_of_notMem
      rintro ⟨k, _, rfl⟩
      exact hx (mem_range_self k)
    simp only [hconst]
    exact tendsto_const_nhds

/-! ### Urysohn continuous approximations along a path -/

private noncomputable def liftToUnitInterval {M : Type*} [TopologicalSpace M] (u : C(M, ℝ))
    (hu : ∀ x, u x ∈ Icc (0 : ℝ) 1) : C(M, unitInterval) :=
  ⟨fun x ↦ ⟨u x, hu x⟩, u.continuous.subtype_mk hu⟩

/-- Single-point Urysohn approximation (`n = 1` case of the paper): given `x₀ : M` and a path
`γ : Path b a`, there exists a sequence of continuous functions `f : ℕ → C(M, N)` converging
pointwise to `stepIndicator {x₀} a b`. -/
theorem exists_continuous_tendsto_singleton_approx {M N : Type*} [MetricSpace M]
    [TopologicalSpace N] (x₀ : M) {a b : N} (γ : Path b a) :
    ∃ f : ℕ → C(M, N), ∀ x : M, Tendsto (fun m ↦ f m x) atTop (𝓝 (stepIndicator {x₀} a b x)) := by
  have hex : ∀ m : ℕ, ∃ g : C(M, N),
      EqOn g (fun _ ↦ a) (closedBall x₀ (((m : ℝ) + 2)⁻¹)) ∧
      EqOn g (fun _ ↦ b) (ball x₀ (((m : ℝ) + 1)⁻¹))ᶜ := by
    intro m
    let F : Set M := closedBall x₀ (((m : ℝ) + 2)⁻¹)
    let G : Set M := (ball x₀ (((m : ℝ) + 1)⁻¹))ᶜ
    have hFc : IsClosed F := isClosed_closedBall
    have hGc : IsClosed G := isOpen_ball.isClosed_compl
    have hlt : ((m : ℝ) + 2)⁻¹ < ((m : ℝ) + 1)⁻¹ := by
      gcongr
      linarith
    have hdisj : Disjoint G F := by
      rw [disjoint_left]
      intro x hxG hxF
      apply hxG
      rw [mem_ball]
      rw [mem_closedBall] at hxF
      exact hxF.trans_lt hlt
    obtain ⟨u, huG, huF, hu01⟩ := exists_continuous_zero_one_of_isClosed hGc hFc hdisj
    let g : C(M, N) := γ.toContinuousMap.comp (liftToUnitInterval u hu01)
    refine ⟨g, fun x hxF ↦ ?_, fun x hxG ↦ ?_⟩
    · have hux : (liftToUnitInterval u hu01) x = 1 := Subtype.ext (huF hxF)
      change γ ((liftToUnitInterval u hu01) x) = a
      rw [hux, γ.target]
    · have hux : (liftToUnitInterval u hu01) x = 0 := Subtype.ext (huG hxG)
      change γ ((liftToUnitInterval u hu01) x) = b
      rw [hux, γ.source]
  choose f hfF hfG using hex
  refine ⟨f, fun x ↦ ?_⟩
  by_cases hx : x = x₀
  · subst hx
    rw [stepIndicator_of_mem (mem_singleton x)]
    have hconst : ∀ m : ℕ, f m x = a := by
      intro m
      apply hfF m
      rw [mem_closedBall, dist_self]
      positivity
    simp only [hconst]
    exact tendsto_const_nhds
  · rw [stepIndicator_of_notMem (mem_singleton_iff.not.2 hx)]
    have hpos : 0 < dist x x₀ := dist_pos.2 hx
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hpos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with m hm
    symm
    apply hfG m
    rw [mem_compl_iff, mem_ball, not_lt]
    have hle : ((m : ℝ) + 1)⁻¹ ≤ ((M₀ : ℝ) + 1)⁻¹ := by
      gcongr
    have hM₀' : ((M₀ : ℝ) + 1)⁻¹ < dist x x₀ := by simpa [one_div] using hM₀
    exact (hle.trans_lt hM₀').le

/-- For an injective sequence `e : ℕ → M` in a metric space and any `n : ℕ`, there exist `δ > 0`
and `p : ℕ` with `((p : ℝ) + 1)⁻¹ < δ` such that the open balls `B(e i, δ)` for `i ≤ n` are
pairwise disjoint. -/
theorem exists_pairwiseDisjoint_ball_radius {M : Type*} [MetricSpace M] {e : ℕ → M}
    (he : Injective e) (n : ℕ) :
    ∃ (δ : ℝ) (p : ℕ), 0 < δ ∧ ((p : ℝ) + 1)⁻¹ < δ ∧
      ∀ i ≤ n, ∀ j ≤ n, i ≠ j → Disjoint (ball (e i) δ) (ball (e j) δ) := by
  by_cases hn : n = 0
  · refine ⟨1, 1, zero_lt_one, by norm_num, fun i hi j hj hij ↦ ?_⟩
    omega
  · let S : Finset (ℕ × ℕ) := (Finset.Iic n ×ˢ Finset.Iic n).filter (fun q ↦ q.1 ≠ q.2)
    have hS_ne : S.Nonempty := by
      refine ⟨(0, 1), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, zero_ne_one⟩⟩
      · exact Finset.mem_Iic.2 (Nat.zero_le n)
      · exact Finset.mem_Iic.2 (Nat.one_le_iff_ne_zero.2 hn)
    let dmin : ℝ := S.inf' hS_ne (fun q ↦ dist (e q.1) (e q.2))
    have hdmin_pos : 0 < dmin := by
      rw [Finset.lt_inf'_iff]
      intro q hq
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.1 hq).2
      exact dist_pos.2 (fun h ↦ hne (he h))
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt (half_pos hdmin_pos)
    refine ⟨dmin / 2, p, half_pos hdmin_pos, by simpa [one_div] using hp, fun i hi j hj hij ↦ ?_⟩
    have hij_mem : (i, j) ∈ S :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_Iic.2 hi, Finset.mem_Iic.2 hj⟩, hij⟩
    have hdle : dmin ≤ dist (e i) (e j) := Finset.inf'_le _ hij_mem
    rw [disjoint_left]
    intro x hxi hxj
    rw [mem_ball] at hxi hxj
    have htri : dist (e i) (e j) ≤ dist (e i) x + dist x (e j) := dist_triangle _ _ _
    rw [dist_comm (e i) x] at htri
    linarith

/-- General finite-prefix Urysohn approximation: given an injective sequence `e : ℕ → M`, a path
`γ : Path b a`, and `n : ℕ`, there exists a sequence of continuous functions `f : ℕ → C(M, N)`
converging pointwise to `finitePrefixApprox e a b n`. -/
theorem exists_continuous_tendsto_finitePrefixApprox {M N : Type*} [MetricSpace M]
    [TopologicalSpace N] {e : ℕ → M} (he : Injective e) {a b : N} (γ : Path b a) (n : ℕ) :
    ∃ f : ℕ → C(M, N),
      ∀ x : M, Tendsto (fun m ↦ f m x) atTop (𝓝 (finitePrefixApprox e a b n x)) := by
  obtain ⟨δ, p, hδ, hpδ, _⟩ := exists_pairwiseDisjoint_ball_radius he n
  have hex : ∀ m : ℕ, ∃ g : C(M, N),
      EqOn g (fun _ ↦ a) (⋃ i ∈ Finset.Iic n, closedBall (e i) (((m : ℝ) + (p : ℝ) + 2)⁻¹)) ∧
      EqOn g (fun _ ↦ b) (⋃ i ∈ Finset.Iic n, ball (e i) (((m : ℝ) + (p : ℝ) + 1)⁻¹))ᶜ := by
    intro m
    let F : Set M := ⋃ i ∈ Finset.Iic n, closedBall (e i) (((m : ℝ) + (p : ℝ) + 2)⁻¹)
    let G : Set M := (⋃ i ∈ Finset.Iic n, ball (e i) (((m : ℝ) + (p : ℝ) + 1)⁻¹))ᶜ
    have hFc : IsClosed F :=
      (Finset.Iic n).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall
    have hGc : IsClosed G := (isOpen_biUnion fun _ _ ↦ isOpen_ball).isClosed_compl
    have hlt : ((m : ℝ) + (p : ℝ) + 2)⁻¹ < ((m : ℝ) + (p : ℝ) + 1)⁻¹ := by
      gcongr
      linarith
    have hdisj : Disjoint G F := by
      rw [disjoint_left]
      intro x hxG hxF
      apply hxG
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hxF
      rw [mem_closedBall] at hxi
      exact mem_iUnion₂.2 ⟨i, hi, mem_ball.2 (hxi.trans_lt hlt)⟩
    obtain ⟨u, huG, huF, hu01⟩ := exists_continuous_zero_one_of_isClosed hGc hFc hdisj
    let g : C(M, N) := γ.toContinuousMap.comp (liftToUnitInterval u hu01)
    refine ⟨g, fun x hxF ↦ ?_, fun x hxG ↦ ?_⟩
    · have hux : (liftToUnitInterval u hu01) x = 1 := Subtype.ext (huF hxF)
      change γ ((liftToUnitInterval u hu01) x) = a
      rw [hux, γ.target]
    · have hux : (liftToUnitInterval u hu01) x = 0 := Subtype.ext (huG hxG)
      change γ ((liftToUnitInterval u hu01) x) = b
      rw [hux, γ.source]
  choose f hfF hfG using hex
  refine ⟨f, fun x ↦ ?_⟩
  by_cases hx : x ∈ finitePrefixSet e n
  · rw [finitePrefixApprox, stepIndicator_of_mem hx]
    obtain ⟨i, hi, rfl⟩ := hx
    have hconst : ∀ m : ℕ, f m (e i) = a := by
      intro m
      apply hfF m
      refine mem_iUnion₂.2 ⟨i, Finset.mem_Iic.2 hi, ?_⟩
      rw [mem_closedBall, dist_self]
      positivity
    simp only [hconst]
    exact tendsto_const_nhds
  · rw [finitePrefixApprox, stepIndicator_of_notMem hx]
    have hne_all : ∀ i ∈ Finset.Iic n, 0 < dist x (e i) := by
      intro i hi
      refine dist_pos.2 fun h ↦ hx ⟨i, Finset.mem_Iic.1 hi, h.symm⟩
    have hIic_ne : (Finset.Iic n).Nonempty := ⟨0, Finset.mem_Iic.2 (Nat.zero_le n)⟩
    let rmin : ℝ := (Finset.Iic n).inf' hIic_ne (fun i ↦ dist x (e i))
    have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hIic_ne).2 hne_all
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hrmin_pos
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop M₀] with m hm
    symm
    apply hfG m
    rw [mem_compl_iff, mem_iUnion₂]
    rintro ⟨i, hi, hball⟩
    rw [mem_ball] at hball
    have hrle : rmin ≤ dist x (e i) := Finset.inf'_le _ hi
    have hm' : (M₀ : ℝ) ≤ m := Nat.cast_le.2 hm
    have hle : ((m : ℝ) + (p : ℝ) + 1)⁻¹ ≤ ((M₀ : ℝ) + 1)⁻¹ := by
      gcongr
      linarith
    have hM₀' : ((M₀ : ℝ) + 1)⁻¹ < rmin := by simpa [one_div] using hM₀
    linarith

/-! ### Metric closure of `C(M, N)`, Baire class one, and Baire Category contradiction -/

/-- Set of underlying functions `M → N` arising from continuous maps `C(M, N)`. -/
def continuousFunSet (M N : Type*) [TopologicalSpace M] [TopologicalSpace N] : Set (M → N) :=
  range (fun f : C(M, N) ↦ (f : M → N))

private theorem mem_closure_of_tendsto_aux {α : Type*} [TopologicalSpace α] {s : Set α}
    {u : ℕ → α} {g : α} (hu_mem : ∀ m, u m ∈ closure s) (hu_tend : Tendsto u atTop (𝓝 g)) :
    g ∈ closure s :=
  isClosed_closure.mem_of_tendsto hu_tend (Eventually.of_forall hu_mem)

private theorem exists_seq_in_set_of_mem_metric_closure {α : Type*} (d : MetricSpace α)
    {s : Set α} {g : α} (hg : g ∈ @closure α d.toUniformSpace.toTopologicalSpace s) :
    ∃ u : ℕ → α, (∀ n, u n ∈ s) ∧
      @Tendsto ℕ α u atTop (@nhds α d.toUniformSpace.toTopologicalSpace g) := by
  let _ : MetricSpace α := d
  exact mem_closure_iff_seq_limit.1 hg

/-- If `d` is a metric on `M → N` whose sequential convergence is equivalent to pointwise
convergence, then `continuousFunSet M N` is sequentially closed under pointwise limits in its
`d`-closure. -/
theorem mem_closure_continuousFunSet_of_tendsto_pointwise {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (d : MetricSpace (M → N))
    (hd : ∀ (u : ℕ → M → N) (f : M → N),
      @Tendsto ℕ (M → N) u atTop (@nhds (M → N) d.toUniformSpace.toTopologicalSpace f) ↔
        ∀ x : M, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)))
    {u : ℕ → M → N} {g : M → N}
    (hu_mem : ∀ m, u m ∈
      @closure (M → N) d.toUniformSpace.toTopologicalSpace (continuousFunSet M N))
    (hu_pt : ∀ x : M, Tendsto (fun m ↦ u m x) atTop (𝓝 (g x))) :
    g ∈ @closure (M → N) d.toUniformSpace.toTopologicalSpace (continuousFunSet M N) :=
  @mem_closure_of_tendsto_aux (M → N) d.toUniformSpace.toTopologicalSpace (continuousFunSet M N)
    u g hu_mem ((hd u g).2 hu_pt)

/-- Under the same equivalence between `d`-convergence and pointwise convergence, every element
in the `d`-closure of `continuousFunSet M N` is of Baire class one. -/
theorem isBaireClassOne_of_mem_closure_continuousFunSet {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (d : MetricSpace (M → N))
    (hd : ∀ (u : ℕ → M → N) (f : M → N),
      @Tendsto ℕ (M → N) u atTop (@nhds (M → N) d.toUniformSpace.toTopologicalSpace f) ↔
        ∀ x : M, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)))
    {g : M → N}
    (hg : g ∈ @closure (M → N) d.toUniformSpace.toTopologicalSpace (continuousFunSet M N)) :
    IsBaireClassOne g := by
  obtain ⟨u, hu_mem, hu_tend⟩ := exists_seq_in_set_of_mem_metric_closure d hg
  choose f hf using hu_mem
  exact isBaireClassOne_iff.2 ⟨fun n x ↦ f n x, fun n ↦ (f n).continuous,
    fun x ↦ by simpa only [hf] using (hd u g).1 hu_tend x⟩

/-- **Lima Ch. VI Proposition 15**: for any Baire class one map `φ : M → N` into a
pseudometrizable space `N`, the set `{x : M | ¬ ContinuousAt φ x}` of discontinuity points of `φ`
is meagre in `M`. -/
theorem isMeagre_setOf_not_continuousAt {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [PseudoMetrizableSpace N] {φ : M → N} (hφ : IsBaireClassOne φ) :
    IsMeagre {x : M | ¬ ContinuousAt φ x} := by
  have hcompl : {x : M | ¬ ContinuousAt φ x}ᶜ = {x : M | ContinuousAt φ x} := by
    ext x
    simp
  rw [IsMeagre, hcompl]
  exact hφ.mem_residual_continuousAt

/-- **Baire Category Theorem consequence**: in a nonempty Baire space `M`, the whole space `univ`
is not meagre in `M`. -/
theorem not_isMeagre_univ_of_baireSpace {M : Type*} [TopologicalSpace M] [BaireSpace M]
    [Nonempty M] :
    ¬ IsMeagre (univ : Set M) := by
  intro hmeag
  rw [IsMeagre, compl_univ] at hmeag
  have hdense : Dense (∅ : Set M) := dense_of_mem_residual hmeag
  have hemp : (∅ : Set M).Nonempty := hdense.nonempty
  simp at hemp

/-! ### Main Proposition -/

/-- **Main Proposition**: Let `(M, d_M)` be a complete, nonempty, strongly second countable metric
space and let `(N, d_N)` be a metric space having a non-unitary path-component. Then there does
not exist a metric `d` on `M → N` (`𝓕(M, N)`) such that convergence of sequences in `(M → N, d)`
is equivalent to pointwise convergence of sequences of functions in `M → N`. -/
theorem not_exists_metric_tendsto_iff_pointwise
    {M N : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    (hM : IsStronglySecondCountable M) [MetricSpace N]
    (hN : ∃ y : N, (pathComponent y).Nontrivial) :
    ¬ ∃ d : MetricSpace (M → N), ∀ (u : ℕ → M → N) (f : M → N),
      @Tendsto ℕ (M → N) u atTop (@nhds (M → N) d.toUniformSpace.toTopologicalSpace f) ↔
        ∀ x : M, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) := by
  rintro ⟨d, hd⟩
  obtain ⟨e, he_inj, he_dense, he_compl_dense⟩ := hM.exists_injective_enumeration
  obtain ⟨a, b, hab, hj⟩ := exists_nontrivial_pathComponent_iff.1 hN
  obtain ⟨γ⟩ := hj.symm
  let φ : M → N := stepIndicator (range e) a b
  let φn : ℕ → M → N := finitePrefixApprox e a b
  have hφn_clos : ∀ n : ℕ,
      φn n ∈ @closure (M → N) d.toUniformSpace.toTopologicalSpace (continuousFunSet M N) := by
    intro n
    obtain ⟨f, hf⟩ := exists_continuous_tendsto_finitePrefixApprox he_inj γ n
    exact mem_closure_continuousFunSet_of_tendsto_pointwise d hd
      (fun m ↦ @subset_closure (M → N) d.toUniformSpace.toTopologicalSpace (continuousFunSet M N)
        (f m) ⟨f m, rfl⟩) hf
  have hφ_clos : φ ∈ @closure (M → N) d.toUniformSpace.toTopologicalSpace (continuousFunSet M N) :=
    mem_closure_continuousFunSet_of_tendsto_pointwise d hd hφn_clos
      (tendsto_finitePrefixApprox e a b)
  have hφ_b1 : IsBaireClassOne φ :=
    isBaireClassOne_of_mem_closure_continuousFunSet d hd hφ_clos
  have hmeag_disc : IsMeagre {x : M | ¬ ContinuousAt φ x} :=
    isMeagre_setOf_not_continuousAt hφ_b1
  have hdisc_univ : {x : M | ¬ ContinuousAt φ x} = univ :=
    eq_univ_of_forall (not_continuousAt_stepIndicator he_dense he_compl_dense hab)
  rw [hdisc_univ] at hmeag_disc
  exact not_isMeagre_univ_of_baireSpace hmeag_disc

/-- Intended-domain specialization on `ℝ → ℝ`: there is no metric on `ℝ → ℝ` whose sequential
convergence agrees with pointwise convergence. -/
theorem not_exists_metric_tendsto_iff_pointwise_real :
    ¬ ∃ d : MetricSpace (ℝ → ℝ), ∀ (u : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      @Tendsto ℕ (ℝ → ℝ) u atTop (@nhds (ℝ → ℝ) d.toUniformSpace.toTopologicalSpace f) ↔
        ∀ x : ℝ, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x)) :=
  not_exists_metric_tendsto_iff_pointwise isStronglySecondCountable_real
    exists_nontrivial_pathComponent_real

end Papers.arxiv_2410_12792
