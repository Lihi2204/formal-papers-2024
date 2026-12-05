module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Ivanov, D. Kamburova, N. Zlateva, "On
   Long Orbit Empty Value (LOEV) principle", arXiv:2407.07189, https://arxiv.org/abs/2407.07189,
   DOI: https://doi.org/10.1080/02331934.2026.2661838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2407_07189.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Papers.arxiv_2407_07189.TopologicalLoev

/-!
# LOEV Principle in $\Sigma_g$-Semicomplete Premetric Spaces (Section 3, Forward Direction)

This module formalizes, under standard Lean axioms, the forward half of Section 3
(`\label{sec:semicomplete}`) of M. Ivanov, D. Kamburova, and N. Zlateva, *On Long Orbit Empty
Value (LOEV) principle* (`arXiv:2407.07189`):

- **Completely regular premetric construction (`\label{eq:g-def}`)**:
  `completelyRegularPremetric`, its `[0, 1]` bounds, premetric and convergence properties from
  nested neighborhood bases and continuous separating functions, and existence on any first
  countable `T₃.₅` space (`exists_isPremetricFn_t35Space`).
- **LOEV principle in $\Sigma_g$-semicomplete premetric spaces (`\label{LOEV}`)**:
  `loev_semicomplete`.
- **Caristi's theorem (`\label{th:Caristi}`)**: `caristi_semicomplete`.
- **Takahashi's theorem (`\label{th:Takahashi}`)**: `takahashi_semicomplete`.
- **Ekeland's variational principle (`\label{th:Ekeland}`) and lower semicontinuity from above**:
  `IsLowerSemicontinuousFromAbove`, `LowerSemicontinuous.isLowerSemicontinuousFromAbove`,
  `ekeland_semicomplete`, and `ekeland_semicomplete_lscFromAbove`.
- **Asymmetric non-triangle-inequality witness on `ℝ`**: `asymmetricPremetric` and joint
  intended-domain instantiation of the variational principles.

## Main declarations

- `Papers.«arxiv-2407.07189».completelyRegularPremetric`,
  `Papers.«arxiv-2407.07189».completelyRegularPremetric_nonneg`,
  `Papers.«arxiv-2407.07189».completelyRegularPremetric_le_one`,
  `Papers.«arxiv-2407.07189».isPremetricFn_completelyRegularPremetric`,
  `Papers.«arxiv-2407.07189».tendsto_of_tendsto_completelyRegularPremetric_zero`,
  `Papers.«arxiv-2407.07189».exists_isPremetricFn_t35Space`
- `Papers.«arxiv-2407.07189».loev_semicomplete`
- `Papers.«arxiv-2407.07189».caristi_semicomplete`
- `Papers.«arxiv-2407.07189».takahashi_semicomplete`
- `Papers.«arxiv-2407.07189».IsLowerSemicontinuousFromAbove`,
  `Papers.«arxiv-2407.07189».LowerSemicontinuous.isLowerSemicontinuousFromAbove`,
  `Papers.«arxiv-2407.07189».ekeland_semicomplete`,
  `Papers.«arxiv-2407.07189».ekeland_semicomplete_lscFromAbove`
- `Papers.«arxiv-2407.07189».asymmetricPremetric`,
  `Papers.«arxiv-2407.07189».isPremetricFn_asymmetricPremetric`,
  `Papers.«arxiv-2407.07189».isSigmaComplete_asymmetricPremetric`,
  `Papers.«arxiv-2407.07189».isSigmaSemicomplete_asymmetricPremetric`,
  `Papers.«arxiv-2407.07189».asymmetricPremetric_asymm`,
  `Papers.«arxiv-2407.07189».asymmetricPremetric_not_triangle`,
  `Papers.«arxiv-2407.07189».asymmetricPremetric_variational_witness`

## Source correspondence

- `LOEV-arxive.tex`, Section 3 (`\label{eq:g-def}`, lines 303–309):
  `completelyRegularPremetric`, `exists_isPremetricFn_t35Space`.
- `LOEV-arxive.tex`, Section 3, Theorem 3.2 (`\label{LOEV}`, lines 323–340): `loev_semicomplete`.
- `LOEV-arxive.tex`, Section 3, Theorem 3.5 (`\label{th:Caristi}`, `\label{CK_condition}`,
  lines 439–464): `caristi_semicomplete`.
- `LOEV-arxive.tex`, Section 3, Theorem 3.7 (`\label{th:Takahashi}`, `\label{eq:Takahashi}`,
  lines 480–498): `takahashi_semicomplete`.
- `LOEV-arxive.tex`, Section 3, Theorem 3.9 (`\label{th:Ekeland}`, `\label{eq:Ekeland}`,
  lines 513–535): `IsLowerSemicontinuousFromAbove`, `ekeland_semicomplete`,
  `ekeland_semicomplete_lscFromAbove`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2407_07189

/-! ### Completely Regular Premetric Construction -/

section CompletelyRegularPremetric

private lemma summable_half_pow_succ : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) := by
  simp_rw [pow_succ']
  exact summable_geometric_two.mul_left (1 / 2)

private lemma tsum_half_pow_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]
  norm_num

/-- Premetric function built from a family `p : X → ℕ → X → unitInterval` of separating
functions via the weighted series $\sum_{k=0}^\infty p_k(x, y) / 2^{k+1}$. -/
noncomputable def completelyRegularPremetric {X : Type*} (p : X → ℕ → X → unitInterval)
    (x y : X) : ℝ :=
  ∑' k : ℕ, (p x k y : ℝ) / (2 : ℝ) ^ (k + 1)

theorem completelyRegularPremetric_def {X : Type*} (p : X → ℕ → X → unitInterval) :
    completelyRegularPremetric p =
      fun x y ↦ ∑' k : ℕ, (p x k y : ℝ) / (2 : ℝ) ^ (k + 1) := rfl

@[simp, grind =]
theorem completelyRegularPremetric_apply {X : Type*} (p : X → ℕ → X → unitInterval)
    (x y : X) :
    completelyRegularPremetric p x y = ∑' k : ℕ, (p x k y : ℝ) / (2 : ℝ) ^ (k + 1) := rfl

private lemma summable_completelyRegular_term {X : Type*} (p : X → ℕ → X → unitInterval)
    (x y : X) : Summable (fun k : ℕ ↦ (p x k y : ℝ) / (2 : ℝ) ^ (k + 1)) := by
  refine Summable.of_nonneg_of_le (fun k ↦ div_nonneg (unitInterval.nonneg _) (by positivity))
    (fun k ↦ ?_) summable_half_pow_succ
  rw [one_div_pow]
  exact div_le_div_of_nonneg_right (unitInterval.le_one _) (by positivity)

/-- `completelyRegularPremetric p x y` is nonnegative. -/
theorem completelyRegularPremetric_nonneg {X : Type*} (p : X → ℕ → X → unitInterval)
    (x y : X) : 0 ≤ completelyRegularPremetric p x y := by
  rw [completelyRegularPremetric_apply]
  exact tsum_nonneg fun k ↦ div_nonneg (unitInterval.nonneg _) (by positivity)

/-- `completelyRegularPremetric p x y` is bounded above by `1`. -/
theorem completelyRegularPremetric_le_one {X : Type*} (p : X → ℕ → X → unitInterval)
    (x y : X) : completelyRegularPremetric p x y ≤ 1 := by
  rw [completelyRegularPremetric_apply, ← tsum_half_pow_succ]
  refine (summable_completelyRegular_term p x y).tsum_le_tsum (fun k ↦ ?_)
    summable_half_pow_succ
  rw [one_div_pow]
  exact div_le_div_of_nonneg_right (unitInterval.le_one _) (by positivity)

/-- If `U` has singleton intersections `(⋂ k, U x k) = {x}` and `p x k` are continuous
functions to `[0, 1]` vanishing at `x` and equal to `1` outside `U x k`, then
`completelyRegularPremetric p` is a premetric function. -/
theorem isPremetricFn_completelyRegularPremetric {X : Type*} [TopologicalSpace X]
    {U : X → ℕ → Set X} {p : X → ℕ → X → unitInterval}
    (hU_inter : ∀ x, (⋂ k, U x k) = {x})
    (hp_cont : ∀ x k, Continuous (p x k))
    (hp_self : ∀ x k, p x k x = 0)
    (hp_eqOn : ∀ x k, Set.EqOn (p x k) 1 (U x k)ᶜ) :
    IsPremetricFn (completelyRegularPremetric p) := by
  rw [isPremetricFn_iff]
  refine ⟨completelyRegularPremetric_nonneg p, fun x y ↦ ⟨fun h0 ↦ ?_, ?_⟩, fun x ↦ ?_⟩
  · have hy_mem : ∀ k : ℕ, y ∈ U x k := by
      intro k
      by_contra hnot
      have hp1 : (p x k y : ℝ) = 1 := congrArg Subtype.val (hp_eqOn x k hnot)
      have hterm_le : (p x k y : ℝ) / (2 : ℝ) ^ (k + 1) ≤ completelyRegularPremetric p x y := by
        rw [completelyRegularPremetric_apply]
        exact (summable_completelyRegular_term p x y).le_tsum k
          (fun m _ ↦ div_nonneg (unitInterval.nonneg _) (by positivity))
      rw [h0, hp1] at hterm_le
      have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
      linarith
    have hy_inter : y ∈ ⋂ k, U x k := Set.mem_iInter.2 hy_mem
    rw [hU_inter x, Set.mem_singleton_iff] at hy_inter
    exact hy_inter.symm
  · rintro rfl
    simp_rw [completelyRegularPremetric_apply, hp_self]
    simp
  · simp_rw [completelyRegularPremetric_def]
    refine continuous_tsum (fun k ↦ ?_) summable_half_pow_succ fun k y ↦ ?_
    · exact (continuous_subtype_val.comp (hp_cont x k)).div_const _
    · rw [Real.norm_of_nonneg (div_nonneg (unitInterval.nonneg _) (by positivity)), one_div_pow]
      exact div_le_div_of_nonneg_right (unitInterval.le_one _) (by positivity)

/-- If `U x` is a countable neighborhood basis at `x` and `p x k` equals `1` outside `U x k`,
then `completelyRegularPremetric p x (u n) → 0` implies `u n → x`. -/
theorem tendsto_of_tendsto_completelyRegularPremetric_zero {X : Type*} [TopologicalSpace X]
    {U : X → ℕ → Set X} {p : X → ℕ → X → unitInterval}
    (hU_basis : ∀ x, ∀ V ∈ nhds x, ∃ k, U x k ⊆ V)
    (hp_eqOn : ∀ x k, Set.EqOn (p x k) 1 (U x k)ᶜ)
    {x : X} {u : ℕ → X}
    (hu : Filter.Tendsto (fun n ↦ completelyRegularPremetric p x (u n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds x) := by
  rw [tendsto_nhds]
  intro V hV hxV
  obtain ⟨k, hk⟩ := hU_basis x V (hV.mem_nhds hxV)
  have hpos : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
  filter_upwards [hu (Iio_mem_nhds hpos)] with n hn
  apply hk
  by_contra hnot
  have hp1 : (p x k (u n) : ℝ) = 1 := congrArg Subtype.val (hp_eqOn x k hnot)
  have hle : (p x k (u n) : ℝ) / (2 : ℝ) ^ (k + 1) ≤
      completelyRegularPremetric p x (u n) := by
    rw [completelyRegularPremetric_apply]
    exact (summable_completelyRegular_term p x (u n)).le_tsum k
      (fun m _ ↦ div_nonneg (unitInterval.nonneg _) (by positivity))
  rw [hp1] at hle
  have hlt : completelyRegularPremetric p x (u n) < 1 / (2 : ℝ) ^ (k + 1) := hn
  linarith

/-- Every first countable `T₃.₅` space admits a premetric function `g : X → X → ℝ` taking
values in `[0, 1]` and detecting convergence via `g x (u n) → 0 → u n → x`. -/
theorem exists_isPremetricFn_t35Space {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [T35Space X] :
    ∃ g : X → X → ℝ,
      (∀ x y, 0 ≤ g x y ∧ g x y ≤ 1) ∧
      IsPremetricFn g ∧
      (∀ x (u : ℕ → X),
        Filter.Tendsto (fun n ↦ g x (u n)) Filter.atTop (nhds 0) →
        Filter.Tendsto u Filter.atTop (nhds x)) := by
  classical
  choose B hB using fun x : X ↦ (nhds x).exists_antitone_basis
  let U : X → ℕ → Set X := fun x k ↦ interior (B x k)
  have hU_open : ∀ x k, IsOpen (U x k) := fun _ _ ↦ isOpen_interior
  have hU_mem : ∀ x k, x ∈ U x k := fun x k ↦ mem_interior_iff_mem_nhds.2 ((hB x).mem k)
  have hU_basis : ∀ x, ∀ V ∈ nhds x, ∃ k, U x k ⊆ V := fun x V hV ↦ by
    obtain ⟨k, hk⟩ := (hB x).mem_iff.1 hV
    exact ⟨k, interior_subset.trans hk⟩
  have hU_inter : ∀ x, (⋂ k, U x k) = {x} := fun x ↦ by
    ext y
    simp only [Set.mem_iInter, Set.mem_singleton_iff]
    constructor
    · intro hy
      by_contra hyx
      obtain ⟨k, hk⟩ := hU_basis x {y}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hyx))
      exact hk (hy k) rfl
    · rintro rfl k
      exact hU_mem y k
  have hsep : ∀ x k, ∃ f : X → unitInterval,
      Continuous f ∧ f x = 0 ∧ Set.EqOn f 1 (U x k)ᶜ := fun x k ↦
    CompletelyRegularSpace.completely_regular_isOpen x (U x k) (hU_open x k) (hU_mem x k)
  choose p hp_cont hp_self hp_eqOn using hsep
  refine ⟨completelyRegularPremetric p, fun x y ↦
    ⟨completelyRegularPremetric_nonneg p x y, completelyRegularPremetric_le_one p x y⟩, ?_, ?_⟩
  · exact isPremetricFn_completelyRegularPremetric hU_inter hp_cont hp_self hp_eqOn
  · exact fun x u hu ↦ tendsto_of_tendsto_completelyRegularPremetric_zero hU_basis hp_eqOn hu

end CompletelyRegularPremetric

/-! ### LOEV Principle in $\Sigma_g$-Semicomplete Premetric Spaces -/

section LoevSemicomplete

/-- LOEV principle in a $\Sigma_g$-semicomplete premetric space: if `S` satisfies $(\ast_2)$ at
`x₀`, then either there exists an infinite `S`-orbit starting at `x₀` of infinite `g`-length, or
there exists a finite or infinite `S`-orbit starting at `x₀` of finite `g`-length whose closure is
not contained in `domSet S`. -/
theorem loev_semicomplete {X : Type*} [TopologicalSpace X] {g : X → X → ℝ}
    (hg : IsPremetricFn g) (hsc : IsSigmaSemicomplete g) {S : X → Set X} {x₀ : X}
    (hS : SatisfiesStar2 S x₀) :
    (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ ¬ HasFiniteGLength g u) ∨
      ((∃ n : ℕ, ∃ u : Fin (n + 1) → X,
        IsFiniteOrbit S x₀ n u ∧ ¬ closure (Set.range u) ⊆ domSet S) ∨
       (∃ u : ℕ → X, IsInfiniteOrbit S x₀ u ∧ HasFiniteGLength g u ∧
         ¬ closure (Set.range u) ⊆ domSet S)) := by
  rcases loev_induction hS.isNonStationary hg.nonneg hg.eq_zero_iff x₀ with
    ⟨n, u, hu_fin, hu_empty⟩ | ⟨u, hu_inf, hu_jump⟩
  · refine Or.inr (Or.inl ⟨n, u, hu_fin, fun hsub ↦ ?_⟩)
    have hmem : u (Fin.last n) ∈ domSet S := hsub (subset_closure (Set.mem_range_self _))
    exact notMem_domSet_iff.2 hu_empty hmem
  · by_cases hlen : HasFiniteGLength g u
    · refine Or.inr (Or.inr ⟨u, hu_inf, hlen, fun hsub ↦ ?_⟩)
      obtain ⟨φ, hφ_mono, x, hlim⟩ := hsc u (isSigmaCauchy_iff.2 hlen)
      have hx_cl : x ∈ closure (Set.range u) :=
        mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ Set.mem_range_self (φ k))
      obtain ⟨y, hy⟩ := mem_domSet_iff.1 (hsub hx_cl)
      have hpos : 0 < g y x := hg.pos_of_ne (hS.isNonStationary.ne_of_mem hy)
      obtain ⟨ψ, hψ_mono, hyψ⟩ :=
        (satisfiesStar2_iff.1 hS).2 u hu_inf φ hφ_mono x hlim y hy
      have hsup : Filter.Tendsto (fun i ↦ orbitStepSup g S (u i)) Filter.atTop (nhds 0) :=
        tendsto_orbitStepSup_zero_of_lt hu_jump hlen.tendsto_zero
      have hgy_zero : Filter.Tendsto (fun j ↦ g y (u (φ (ψ j)))) Filter.atTop (nhds 0) :=
        tendsto_of_orbitStepSup_tendsto_zero hg.nonneg hyψ
          (hsup.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      have hgy_lim : Filter.Tendsto (fun j ↦ g y (u (φ (ψ j)))) Filter.atTop (nhds (g y x)) :=
        ((hg.continuous_right y).tendsto x).comp (hlim.comp hψ_mono.tendsto_atTop)
      have heq : g y x = 0 := tendsto_nhds_unique hgy_lim hgy_zero
      linarith
    · exact Or.inl ⟨u, hu_inf, hlen⟩

end LoevSemicomplete

/-! ### Variational Principles in $\Sigma_g$-Semicomplete Spaces -/

section VariationalPrinciples

private def strictDescent {X : Type*} (f : X → WithTop ℝ) (g : X → X → ℝ) (c : ℝ)
    (x : X) : Set X :=
  {y | f y + ((c * g y x : ℝ) : WithTop ℝ) < f x}

private lemma mem_strictDescent_iff {X : Type*} {f : X → WithTop ℝ} {g : X → X → ℝ}
    {c : ℝ} {x y : X} :
    y ∈ strictDescent f g c x ↔ f y + ((c * g y x : ℝ) : WithTop ℝ) < f x := Iff.rfl

private lemma isNonStationary_strictDescent {X : Type*} [TopologicalSpace X]
    {f : X → WithTop ℝ} {g : X → X → ℝ} (hg : IsPremetricFn g) (c : ℝ) :
    IsNonStationary (strictDescent f g c) := by
  rw [isNonStationary_iff]
  intro x hx
  rw [mem_strictDescent_iff, hg.self x, mul_zero, WithTop.coe_zero, add_zero] at hx
  exact lt_irrefl _ hx

private lemma satisfiesStar_strictDescent {X : Type*} [TopologicalSpace X]
    {f : X → WithTop ℝ} {g : X → X → ℝ} (hg : IsPremetricFn g)
    (hf_lsc : LowerSemicontinuous f) (c : ℝ) :
    SatisfiesStar (strictDescent f g c) := by
  rw [satisfiesStar_iff]
  refine ⟨isNonStationary_strictDescent hg c, fun x y hy u hu ↦ ?_⟩
  rw [mem_strictDescent_iff] at hy
  have hyt : f y ≠ ⊤ := (WithTop.add_ne_top.1 (lt_of_lt_of_le hy le_top).ne).1
  obtain ⟨ry, hry⟩ := eq_coe_of_mem_effDom hyt
  have hcont : Continuous (fun z ↦ c * g y z) := continuous_const.mul (hg.continuous_right y)
  have hlsc : LowerSemicontinuous (fun z ↦ f z - ((c * g y z : ℝ) : WithTop ℝ)) :=
    LowerSemicontinuous.sub_coe hf_lsc hcont
  have hlt_x : (ry : WithTop ℝ) < f x - ((c * g y x : ℝ) : WithTop ℝ) := by
    cases hx : f x with
    | top =>
      rw [sub_eq_add_neg, WithTop.top_add]
      exact WithTop.coe_lt_top ry
    | coe rx =>
      rw [hx, hry, ← WithTop.coe_add, WithTop.coe_lt_coe] at hy
      rw [sub_eq_add_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
        WithTop.coe_lt_coe]
      linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hu (hlsc x _ hlt_x))
  refine ⟨fun k ↦ k + N, fun a b hab ↦ Nat.add_lt_add_right hab N, fun k ↦ ?_⟩
  have hk : (ry : WithTop ℝ) < f (u (k + N)) - ((c * g y (u (k + N)) : ℝ) : WithTop ℝ) :=
    hN (k + N) (Nat.le_add_left N k)
  rw [mem_strictDescent_iff]
  dsimp only
  cases huz : f (u (k + N)) with
  | top =>
    rw [hry, ← WithTop.coe_add]
    exact WithTop.coe_lt_top _
  | coe rz =>
    rw [huz, sub_eq_add_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add,
      WithTop.coe_lt_coe] at hk
    rw [hry, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith

private lemma strictDescent_step_lt {X : Type*} {f : X → WithTop ℝ} {g : X → X → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hg_nn : ∀ a b, 0 ≤ g a b) {x y : X}
    (hy : y ∈ strictDescent f g c x) : f y < f x := by
  have hnn : (0 : WithTop ℝ) ≤ ((c * g y x : ℝ) : WithTop ℝ) :=
    WithTop.coe_nonneg.2 (mul_nonneg hc (hg_nn y x))
  exact lt_of_le_of_lt (le_add_of_nonneg_right hnn) hy

private lemma range_subset_sublevel_of_finiteOrbit {X : Type*} {f : X → WithTop ℝ}
    {g : X → X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg_nn : ∀ a b, 0 ≤ g a b)
    {x₀ : X} {r₀ : ℝ} (hr₀ : f x₀ = (r₀ : WithTop ℝ)) {n : ℕ} {u : Fin (n + 1) → X}
    (hu : IsFiniteOrbit (strictDescent f g c) x₀ n u) :
    Set.range u ⊆ {z | f z ≤ (r₀ : WithTop ℝ)} := by
  rintro _ ⟨i, rfl⟩
  change f (u i) ≤ (r₀ : WithTop ℝ)
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp [Fin.zero_eta, hu.head, hr₀]
  | succ k ih =>
    have hk_lt : k < n := by omega
    have hstep : f (u ⟨k + 1, hk⟩) < f (u ⟨k, by omega⟩) :=
      strictDescent_step_lt hc hg_nn (hu.step ⟨k, hk_lt⟩)
    exact hstep.le.trans (ih (by omega))

private lemma range_subset_sublevel_of_infiniteOrbit {X : Type*} {f : X → WithTop ℝ}
    {g : X → X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg_nn : ∀ a b, 0 ≤ g a b)
    {x₀ : X} {r₀ : ℝ} (hr₀ : f x₀ = (r₀ : WithTop ℝ)) {u : ℕ → X}
    (hu : IsInfiniteOrbit (strictDescent f g c) x₀ u) :
    Set.range u ⊆ {z | f z ≤ (r₀ : WithTop ℝ)} := by
  rintro _ ⟨k, rfl⟩
  change f (u k) ≤ (r₀ : WithTop ℝ)
  induction k with
  | zero => rw [hu.head, hr₀]
  | succ k ih => exact (strictDescent_step_lt hc hg_nn (hu.step k)).le.trans ih

private lemma hasFiniteGLength_of_infiniteOrbit_strictDescent {X : Type*}
    {f : X → WithTop ℝ} {g : X → X → ℝ} (hg_nn : ∀ a b, 0 ≤ g a b)
    (hf_bdd : IsBddBelowTop f) {c : ℝ} (hc : 0 < c) {x₀ : X} {r₀ : ℝ}
    (hr₀ : f x₀ = (r₀ : WithTop ℝ)) {u : ℕ → X}
    (hu : IsInfiniteOrbit (strictDescent f g c) x₀ u) :
    HasFiniteGLength g u := by
  obtain ⟨m, hm⟩ := isBddBelowTop_iff.1 hf_bdd
  have htel : ∀ n : ℕ,
      f (u n) + ((c * ∑ i ∈ Finset.range n, g (u (i + 1)) (u i) : ℝ) : WithTop ℝ) ≤
        f x₀ := by
    intro n
    induction n with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, mul_zero, hu.head]
      simp
    | succ n ih =>
      have hstep : f (u (n + 1)) + ((c * g (u (n + 1)) (u n) : ℝ) : WithTop ℝ) ≤
          f (u n) := (mem_strictDescent_iff.1 (hu.step n)).le
      calc
        f (u (n + 1)) +
            ((c * ∑ i ∈ Finset.range (n + 1), g (u (i + 1)) (u i) : ℝ) : WithTop ℝ)
          = (f (u (n + 1)) + ((c * g (u (n + 1)) (u n) : ℝ) : WithTop ℝ)) +
              ((c * ∑ i ∈ Finset.range n, g (u (i + 1)) (u i) : ℝ) : WithTop ℝ) := by
            rw [Finset.sum_range_succ, mul_add, WithTop.coe_add,
              add_comm ((c * ∑ i ∈ Finset.range n, _ : ℝ) : WithTop ℝ), add_assoc]
        _ ≤ f (u n) +
              ((c * ∑ i ∈ Finset.range n, g (u (i + 1)) (u i) : ℝ) : WithTop ℝ) := by
            gcongr
        _ ≤ f x₀ := ih
  have hsum_le : ∀ n : ℕ, ∑ i ∈ Finset.range n, g (u (i + 1)) (u i) ≤ (r₀ - m) / c :=
    fun n ↦ by
      have hcoe :
          ((m + c * ∑ i ∈ Finset.range n, g (u (i + 1)) (u i) : ℝ) : WithTop ℝ) ≤
            (r₀ : WithTop ℝ) := by
        rw [WithTop.coe_add, ← hr₀]
        exact (add_le_add (hm (u n)) le_rfl).trans (htel n)
      have hreal : m + c * ∑ i ∈ Finset.range n, g (u (i + 1)) (u i) ≤ r₀ :=
        WithTop.coe_le_coe.1 hcoe
      exact (le_div_iff₀ hc).2 (by linarith)
  exact hasFiniteGLength_iff.2 (summable_of_sum_range_le (fun i ↦ hg_nn _ _) hsum_le)

private lemma strictDescent_half_contradiction {X : Type*} [TopologicalSpace X]
    {g : X → X → ℝ} (hg : IsPremetricFn g) (hsc : IsSigmaSemicomplete g)
    {f : X → WithTop ℝ} (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : IsBddBelowTop f)
    (hstep : ∀ x ∈ effDom f, ∃ y : X, y ≠ x ∧ f y + (g y x : WithTop ℝ) ≤ f x) :
    False := by
  let S : X → Set X := strictDescent f g (1 / 2)
  have hmem_dom : ∀ x ∈ effDom f, x ∈ domSet S := by
    intro x hx
    obtain ⟨rx, hrx⟩ := eq_coe_of_mem_effDom hx
    obtain ⟨y, hy_ne, hy_ineq⟩ := hstep x hx
    have hg_pos : 0 < g y x := hg.pos_of_ne hy_ne
    have hyt : f y ≠ ⊤ := by
      have hlt : f y + (g y x : WithTop ℝ) < ⊤ :=
        lt_of_le_of_lt hy_ineq (hrx ▸ WithTop.coe_lt_top rx)
      exact (WithTop.add_ne_top.1 hlt.ne).1
    obtain ⟨ry, hry⟩ := eq_coe_of_mem_effDom hyt
    rw [hry, hrx, ← WithTop.coe_add, WithTop.coe_le_coe] at hy_ineq
    refine ⟨y, ?_⟩
    rw [mem_strictDescent_iff, hry, hrx, ← WithTop.coe_add, WithTop.coe_lt_coe]
    linarith
  obtain ⟨x₀, r₀, hr₀⟩ := hf_prop.exists_eq_coe
  have hS2 : SatisfiesStar2 S x₀ :=
    (satisfiesStar_strictDescent hg hf_lsc (1 / 2)).satisfiesStar2 x₀
  have hcl_sub : IsClosed {z | f z ≤ (r₀ : WithTop ℝ)} :=
    LowerSemicontinuous.isClosed_sublevel hf_lsc r₀
  rcases loev_semicomplete hg hsc hS2 with
    ⟨u, hu_inf, hinf_len⟩ | (⟨n, u, hu_fin, hu_cl⟩ | ⟨u, hu_inf, _, hu_cl⟩)
  · exact hinf_len (hasFiniteGLength_of_infiniteOrbit_strictDescent hg.nonneg hf_bdd
      (by positivity) hr₀ hu_inf)
  · refine hu_cl fun z hz ↦ hmem_dom z ?_
    have hz_le : f z ≤ (r₀ : WithTop ℝ) := hcl_sub.closure_subset_iff.2
      (range_subset_sublevel_of_finiteOrbit (by positivity) hg.nonneg hr₀ hu_fin) hz
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hz_le
  · refine hu_cl fun z hz ↦ hmem_dom z ?_
    have hz_le : f z ≤ (r₀ : WithTop ℝ) := hcl_sub.closure_subset_iff.2
      (range_subset_sublevel_of_infiniteOrbit (by positivity) hg.nonneg hr₀ hu_inf) hz
    exact ne_top_of_le_ne_top WithTop.coe_ne_top hz_le

/-- Caristi's fixed-point theorem in a $\Sigma_g$-semicomplete premetric space: if
`f : X → WithTop ℝ` is proper, lower semicontinuous, and bounded below, and every `x` admits
`y ∈ T x` with `f y + g y x ≤ f x`, then `T` has a fixed point. -/
theorem caristi_semicomplete {X : Type*} [TopologicalSpace X] {g : X → X → ℝ}
    (hg : IsPremetricFn g) (hsc : IsSigmaSemicomplete g) {T : X → Set X}
    {f : X → WithTop ℝ} (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f)
    (hf_bdd : IsBddBelowTop f)
    (hCK : ∀ x : X, ∃ y ∈ T x, f y + (g y x : WithTop ℝ) ≤ f x) :
    ∃ xbar : X, xbar ∈ T xbar := by
  by_contra! hno
  refine strictDescent_half_contradiction hg hsc hf_prop hf_lsc hf_bdd fun x _ ↦ ?_
  obtain ⟨y, hyT, hy_ineq⟩ := hCK x
  exact ⟨y, fun heq ↦ hno x (heq ▸ hyT), hy_ineq⟩

/-- Takahashi's minimization theorem in a $\Sigma_g$-semicomplete premetric space: if
`f : X → WithTop ℝ` is proper, lower semicontinuous, and bounded below, and every non-minimizer
`x` admits `y ≠ x` with `f y + g y x ≤ f x`, then `f` attains its infimum `realInf f`. -/
theorem takahashi_semicomplete {X : Type*} [TopologicalSpace X] {g : X → X → ℝ}
    (hg : IsPremetricFn g) (hsc : IsSigmaSemicomplete g) {f : X → WithTop ℝ}
    (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBddBelowTop f)
    (hTak : ∀ x : X, (realInf f : WithTop ℝ) < f x →
      ∃ y : X, y ≠ x ∧ f y + (g y x : WithTop ℝ) ≤ f x) :
    ∃ v : X, f v = (realInf f : WithTop ℝ) := by
  by_contra! hno
  refine strictDescent_half_contradiction hg hsc hf_prop hf_lsc hf_bdd fun x _ ↦ ?_
  exact hTak x ((coe_realInf_le hf_bdd x).lt_of_ne (Ne.symm (hno x)))

/-- A function `f : X → WithTop ℝ` is lower semicontinuous from above if whenever `u : ℕ → X`
lies in `effDom f`, tends to `x`, and satisfies `f (u (n + 1)) < f (u n)` for all `n`, one
has `f x ≤ f (u n)` for all `n`. -/
def IsLowerSemicontinuousFromAbove {X : Type*} [TopologicalSpace X] (f : X → WithTop ℝ) :
    Prop :=
  ∀ (u : ℕ → X) (x : X),
    (∀ n, u n ∈ effDom f) →
    Filter.Tendsto u Filter.atTop (nhds x) →
    (∀ n, f (u (n + 1)) < f (u n)) →
    ∀ n, f x ≤ f (u n)

theorem isLowerSemicontinuousFromAbove_def {X : Type*} [TopologicalSpace X]
    (f : X → WithTop ℝ) :
    IsLowerSemicontinuousFromAbove f =
      (∀ (u : ℕ → X) (x : X),
        (∀ n, u n ∈ effDom f) →
        Filter.Tendsto u Filter.atTop (nhds x) →
        (∀ n, f (u (n + 1)) < f (u n)) →
        ∀ n, f x ≤ f (u n)) := rfl

@[simp, grind =]
theorem isLowerSemicontinuousFromAbove_iff {X : Type*} [TopologicalSpace X]
    {f : X → WithTop ℝ} :
    IsLowerSemicontinuousFromAbove f ↔
      ∀ (u : ℕ → X) (x : X),
        (∀ n, u n ∈ effDom f) →
        Filter.Tendsto u Filter.atTop (nhds x) →
        (∀ n, f (u (n + 1)) < f (u n)) →
        ∀ n, f x ≤ f (u n) := Iff.rfl

/-- Every lower semicontinuous function `f : X → WithTop ℝ` is lower semicontinuous from
above. -/
theorem LowerSemicontinuous.isLowerSemicontinuousFromAbove {X : Type*} [TopologicalSpace X]
    {f : X → WithTop ℝ} (hf : LowerSemicontinuous f) :
    IsLowerSemicontinuousFromAbove f := by
  intro u x hu_dom hu_lim hu_dec n
  obtain ⟨r, hr⟩ := eq_coe_of_mem_effDom (hu_dom n)
  have hle : ∀ k ≥ n, f (u k) ≤ (r : WithTop ℝ) := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => simpa using hr.le
    | succ d ih => exact (hu_dec (n + d)).le.trans (ih (by omega))
  have hx_mem : x ∈ {z | f z ≤ (r : WithTop ℝ)} :=
    (LowerSemicontinuous.isClosed_sublevel hf r).mem_of_tendsto hu_lim
      (Filter.eventually_atTop.2 ⟨n, hle⟩)
  exact hr ▸ hx_mem

/-- Ekeland's variational principle in a $\Sigma_g$-semicomplete premetric space for functions
that are lower semicontinuous from above: if `f : X → WithTop ℝ` is proper, lower
semicontinuous from above, and bounded below, then for any `ε > 0` there exists `v : X` with
`f v ≤ f x + ε * g x v` for all `x`. -/
theorem ekeland_semicomplete_lscFromAbove {X : Type*} [TopologicalSpace X] {g : X → X → ℝ}
    (hg : IsPremetricFn g) (hsc : IsSigmaSemicomplete g) {f : X → WithTop ℝ}
    (hf_prop : IsProper f) (hf_lsc : IsLowerSemicontinuousFromAbove f)
    (hf_bdd : IsBddBelowTop f) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : X, ∀ x : X, f v ≤ f x + ((ε * g x v : ℝ) : WithTop ℝ) := by
  by_contra! hno
  let S : X → Set X := strictDescent f g ε
  have hdom_all : ∀ x : X, x ∈ domSet S := fun x ↦ by
    obtain ⟨y, hy⟩ := hno x
    exact ⟨y, hy⟩
  obtain ⟨x₀, r₀, hr₀⟩ := hf_prop.exists_eq_coe
  have hS2 : SatisfiesStar2 S x₀ := by
    rw [satisfiesStar2_iff]
    refine ⟨isNonStationary_strictDescent hg ε, fun u hu φ hφ x hlim y hy ↦ ?_⟩
    have hu_dec : ∀ i, f (u (i + 1)) < f (u i) := fun i ↦
      strictDescent_step_lt hε.le hg.nonneg (hu.step i)
    have hu_dom : ∀ i, u i ∈ effDom f := fun i ↦ by
      have hi : f (u i) ≤ (r₀ : WithTop ℝ) := by
        induction i with
        | zero => rw [hu.head, hr₀]
        | succ i ih => exact (hu_dec i).le.trans ih
      exact ne_top_of_le_ne_top WithTop.coe_ne_top hi
    have hv_dec : ∀ n, f (u (φ (n + 1))) < f (u (φ n)) := by
      have hanti : StrictAnti (f ∘ u) := strictAnti_nat_of_succ_lt hu_dec
      intro n
      exact hanti (hφ (Nat.lt_succ_self n))
    have hfx_le : ∀ n, f x ≤ f (u (φ n)) :=
      hf_lsc (u ∘ φ) x (fun n ↦ hu_dom (φ n)) hlim hv_dec
    have hfx_lt_top : f x < ⊤ :=
      (hfx_le 0).trans_lt (mem_effDom_iff_lt_top.1 (hu_dom (φ 0)))
    obtain ⟨rx, hrx⟩ := eq_coe_of_mem_effDom hfx_lt_top.ne
    rw [mem_strictDescent_iff] at hy
    have hy_lt_top : f y ≠ ⊤ := (WithTop.add_ne_top.1 (lt_of_lt_of_le hy le_top).ne).1
    obtain ⟨ry, hry⟩ := eq_coe_of_mem_effDom hy_lt_top
    rw [hry, hrx, ← WithTop.coe_add, WithTop.coe_lt_coe] at hy
    have hcont_lim : Filter.Tendsto (fun n ↦ ry + ε * g y (u (φ n))) Filter.atTop
        (nhds (ry + ε * g y x)) :=
      tendsto_const_nhds.add
        (tendsto_const_nhds.mul (((hg.continuous_right y).tendsto x).comp hlim))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hcont_lim (Iio_mem_nhds hy))
    refine ⟨fun j ↦ j + N, fun a b hab ↦ Nat.add_lt_add_right hab N, fun j ↦ ?_⟩
    have hj_lt : ry + ε * g y (u (φ (j + N))) < rx := hN (j + N) (Nat.le_add_left N j)
    rw [mem_strictDescent_iff, hry, ← WithTop.coe_add]
    exact (WithTop.coe_lt_coe.2 hj_lt).trans_le (hrx ▸ hfx_le (j + N))
  rcases loev_semicomplete hg hsc hS2 with
    ⟨u, hu_inf, hinf_len⟩ | (⟨n, u, _, hu_cl⟩ | ⟨u, _, _, hu_cl⟩)
  · exact hinf_len (hasFiniteGLength_of_infiniteOrbit_strictDescent hg.nonneg hf_bdd
      hε hr₀ hu_inf)
  · exact hu_cl fun z _ ↦ hdom_all z
  · exact hu_cl fun z _ ↦ hdom_all z

/-- Ekeland's variational principle in a $\Sigma_g$-semicomplete premetric space: if
`f : X → WithTop ℝ` is proper, lower semicontinuous, and bounded below, then for any `ε > 0`
there exists `v : X` with `f v ≤ f x + ε * g x v` for all `x`. -/
theorem ekeland_semicomplete {X : Type*} [TopologicalSpace X] {g : X → X → ℝ}
    (hg : IsPremetricFn g) (hsc : IsSigmaSemicomplete g) {f : X → WithTop ℝ}
    (hf_prop : IsProper f) (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsBddBelowTop f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : X, ∀ x : X, f v ≤ f x + ((ε * g x v : ℝ) : WithTop ℝ) :=
  ekeland_semicomplete_lscFromAbove hg hsc hf_prop
    (LowerSemicontinuous.isLowerSemicontinuousFromAbove hf_lsc) hf_bdd hε

end VariationalPrinciples

/-! ### Asymmetric Non-Triangle-Inequality Premetric Witness on `ℝ` -/

section AsymmetricPremetricWitness

/-- Asymmetric premetric on `ℝ` violating the triangle inequality:
`if y ≤ x then |x - y| + (x - y) ^ 2 else 2 * |x - y| + (x - y) ^ 2`. -/
noncomputable def asymmetricPremetric (x y : ℝ) : ℝ :=
  if y ≤ x then |x - y| + (x - y) ^ 2 else 2 * |x - y| + (x - y) ^ 2

theorem asymmetricPremetric_def :
    asymmetricPremetric = fun x y : ℝ ↦
      if y ≤ x then |x - y| + (x - y) ^ 2 else 2 * |x - y| + (x - y) ^ 2 := rfl

@[simp, grind =]
theorem asymmetricPremetric_apply (x y : ℝ) :
    asymmetricPremetric x y =
      if y ≤ x then |x - y| + (x - y) ^ 2 else 2 * |x - y| + (x - y) ^ 2 := rfl

private lemma asymmetricPremetric_eq_max (x y : ℝ) :
    asymmetricPremetric x y = max (x - y) 0 + 2 * max (y - x) 0 + (x - y) ^ 2 := by
  rw [asymmetricPremetric_apply]
  split_ifs with hyx
  · rw [abs_of_nonneg (sub_nonneg.2 hyx), max_eq_left (sub_nonneg.2 hyx),
      max_eq_right (sub_nonpos.2 hyx)]
    ring
  · have hxy : x < y := lt_of_not_ge hyx
    rw [abs_of_neg (sub_neg.2 hxy), max_eq_right (sub_nonpos.2 hxy.le),
      max_eq_left (sub_nonneg.2 hxy.le)]
    ring

private lemma dist_le_asymmetricPremetric (x y : ℝ) :
    dist x y ≤ asymmetricPremetric x y := by
  rw [Real.dist_eq, asymmetricPremetric_apply]
  split_ifs
  · linarith [sq_nonneg (x - y)]
  · linarith [abs_nonneg (x - y), sq_nonneg (x - y)]

/-- `asymmetricPremetric` is a premetric function on `ℝ`. -/
theorem isPremetricFn_asymmetricPremetric : IsPremetricFn asymmetricPremetric := by
  rw [isPremetricFn_iff]
  refine ⟨fun x y ↦ le_trans dist_nonneg (dist_le_asymmetricPremetric x y), fun x y ↦ ?_,
    fun x ↦ ?_⟩
  · constructor
    · intro h0
      have hle : dist x y ≤ 0 := h0 ▸ dist_le_asymmetricPremetric x y
      exact dist_eq_zero.1 (le_antisymm hle dist_nonneg)
    · rintro rfl
      simp [asymmetricPremetric_apply]
  · simp_rw [asymmetricPremetric_eq_max]
    exact (((continuous_const.sub continuous_id).max continuous_const).add
      (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))).add
      ((continuous_const.sub continuous_id).pow 2)

/-- `(ℝ, asymmetricPremetric)` is $\Sigma_g$-complete. -/
theorem isSigmaComplete_asymmetricPremetric : IsSigmaComplete asymmetricPremetric := by
  intro u hu
  have hdist : IsSigmaCauchy (dist : ℝ → ℝ → ℝ) u := by
    rw [isSigmaCauchy_iff, hasFiniteGLength_iff]
    exact Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun i ↦ dist_le_asymmetricPremetric (u (i + 1)) (u i)) hu.hasFiniteGLength.summable
  exact isSigmaComplete_dist u hdist

/-- `(ℝ, asymmetricPremetric)` is $\Sigma_g$-semicomplete. -/
theorem isSigmaSemicomplete_asymmetricPremetric : IsSigmaSemicomplete asymmetricPremetric :=
  isSigmaComplete_asymmetricPremetric.isSigmaSemicomplete

/-- `asymmetricPremetric` is asymmetric: `asymmetricPremetric 1 0 ≠ asymmetricPremetric 0 1`. -/
theorem asymmetricPremetric_asymm :
    asymmetricPremetric 1 0 ≠ asymmetricPremetric 0 1 := by
  simp [asymmetricPremetric_apply]

/-- `asymmetricPremetric` violates the triangle inequality at `2, 1, 0`. -/
theorem asymmetricPremetric_not_triangle :
    asymmetricPremetric 2 1 + asymmetricPremetric 1 0 < asymmetricPremetric 2 0 := by
  simp [asymmetricPremetric_apply]
  norm_num

/-- Joint intended-domain witness theorem instantiating `ekeland_semicomplete` (for `|x|` and
`3 * |x|`), `takahashi_semicomplete`, and `caristi_semicomplete` on `(ℝ, asymmetricPremetric)`.
Here `3 * |x|` has slope `3 > 2` needed to satisfy the non-trivial Takahashi and Caristi descent
inequalities under the left slope `2` of `asymmetricPremetric`. -/
theorem asymmetricPremetric_variational_witness :
    let fAbs : ℝ → WithTop ℝ := fun x ↦ ((|x| : ℝ) : WithTop ℝ)
    let f3 : ℝ → WithTop ℝ := fun x ↦ ((3 * |x| : ℝ) : WithTop ℝ)
    let T : ℝ → Set ℝ := fun x ↦
      if 0 < x then {x - min x 1 / 2}
      else if x < 0 then {x + min (-x) 1 / 2}
      else {0}
    (∃ v : ℝ, ∀ x : ℝ, fAbs v ≤ fAbs x + ((asymmetricPremetric x v : ℝ) : WithTop ℝ)) ∧
    (∃ v : ℝ, ∀ x : ℝ, f3 v ≤ f3 x + ((asymmetricPremetric x v : ℝ) : WithTop ℝ)) ∧
    (∃ v : ℝ, f3 v = (realInf f3 : WithTop ℝ)) ∧
    (∃ xbar : ℝ, xbar ∈ T xbar) := by
  intro fAbs f3 T
  have hfAbs_prop : IsProper fAbs := ⟨0, WithTop.coe_ne_top⟩
  have hfAbs_lsc : LowerSemicontinuous fAbs := by
    rw [lowerSemicontinuous_withTop_iff_isClosed_sublevel]
    intro r
    have heq : {x : ℝ | fAbs x ≤ (r : WithTop ℝ)} = {x : ℝ | |x| ≤ r} := by
      ext x; exact WithTop.coe_le_coe
    rw [heq]
    exact isClosed_le continuous_abs continuous_const
  have hfAbs_bdd : IsBddBelowTop fAbs := ⟨0, fun x ↦ WithTop.coe_le_coe.2 (abs_nonneg x)⟩
  have hf3_prop : IsProper f3 := ⟨0, WithTop.coe_ne_top⟩
  have hf3_lsc : LowerSemicontinuous f3 := by
    rw [lowerSemicontinuous_withTop_iff_isClosed_sublevel]
    intro r
    have heq : {x : ℝ | f3 x ≤ (r : WithTop ℝ)} = {x : ℝ | 3 * |x| ≤ r} := by
      ext x; exact WithTop.coe_le_coe
    rw [heq]
    exact isClosed_le (continuous_const.mul continuous_abs) continuous_const
  have hf3_bdd : IsBddBelowTop f3 :=
    ⟨0, fun x ↦ WithTop.coe_le_coe.2 (mul_nonneg (by norm_num) (abs_nonneg x))⟩
  have hdescent : ∀ x : ℝ, x ≠ 0 →
      ∃ y ∈ T x, y ≠ x ∧ f3 y + (asymmetricPremetric y x : WithTop ℝ) ≤ f3 x := by
    intro x hx
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · let t : ℝ := min (-x) 1 / 2
      have ht_pos : 0 < t := div_pos (lt_min (neg_pos.2 hneg) one_pos) (by norm_num)
      have ht_half : t ≤ 1 / 2 := by dsimp [t]; linarith [min_le_right (-x) 1]
      have ht_x : t ≤ (-x) / 2 := by dsimp [t]; linarith [min_le_left (-x) 1]
      let y : ℝ := x + t
      have hy_mem : y ∈ T x := by simp [T, hneg.not_gt, hneg, y, t]
      have hy_ne : y ≠ x := by linarith
      have hxy : x ≤ y := by linarith
      have hy_neg : y < 0 := by linarith
      refine ⟨y, hy_mem, hy_ne, ?_⟩
      change ((3 * |y| : ℝ) : WithTop ℝ) + (asymmetricPremetric y x : WithTop ℝ) ≤
        ((3 * |x| : ℝ) : WithTop ℝ)
      rw [← WithTop.coe_add, WithTop.coe_le_coe, asymmetricPremetric_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hxy h, abs_of_neg hneg, abs_of_neg hy_neg,
        abs_of_nonneg (sub_nonneg.2 hxy)]
      have hsq : t ^ 2 ≤ t := by nlinarith
      nlinarith
    · exact absurd rfl hx
    · let t : ℝ := min x 1 / 2
      have ht_pos : 0 < t := div_pos (lt_min hpos one_pos) (by norm_num)
      have ht_half : t ≤ 1 / 2 := by dsimp [t]; linarith [min_le_right x 1]
      have ht_x : t ≤ x / 2 := by dsimp [t]; linarith [min_le_left x 1]
      let y : ℝ := x - t
      have hy_mem : y ∈ T x := by simp [T, hpos, y, t]
      have hy_ne : y ≠ x := by linarith
      have hxy : ¬ x ≤ y := by linarith
      have hy_pos : 0 < y := by linarith
      refine ⟨y, hy_mem, hy_ne, ?_⟩
      change ((3 * |y| : ℝ) : WithTop ℝ) + (asymmetricPremetric y x : WithTop ℝ) ≤
        ((3 * |x| : ℝ) : WithTop ℝ)
      rw [← WithTop.coe_add, WithTop.coe_le_coe, asymmetricPremetric_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hxy, abs_of_pos hpos, abs_of_pos hy_pos,
        abs_of_neg (sub_neg.2 (not_le.1 hxy))]
      have hsq : t ^ 2 ≤ t := by nlinarith
      nlinarith
  have hekAbs := ekeland_semicomplete isPremetricFn_asymmetricPremetric
    isSigmaSemicomplete_asymmetricPremetric hfAbs_prop hfAbs_lsc hfAbs_bdd one_pos
  have hek3 := ekeland_semicomplete isPremetricFn_asymmetricPremetric
    isSigmaSemicomplete_asymmetricPremetric hf3_prop hf3_lsc hf3_bdd one_pos
  have htak3 := takahashi_semicomplete isPremetricFn_asymmetricPremetric
    isSigmaSemicomplete_asymmetricPremetric hf3_prop hf3_lsc hf3_bdd (fun x hx ↦ by
      have hx0 : x ≠ 0 := by
        rintro rfl
        have hinf : realInf f3 = 0 :=
          le_antisymm (realInf_le_of_eq hf3_bdd (x := 0) (by simp [f3]))
            (le_realInf hf3_prop fun z ↦
              WithTop.coe_le_coe.2 (mul_nonneg (by norm_num) (abs_nonneg z)))
        have hf30 : f3 0 = ((0 : ℝ) : WithTop ℝ) := by simp [f3]
        rw [hinf, hf30] at hx
        exact lt_irrefl _ hx
      obtain ⟨y, _, hy_ne, hy_le⟩ := hdescent x hx0
      exact ⟨y, hy_ne, hy_le⟩)
  have hcar3 := caristi_semicomplete (T := T) isPremetricFn_asymmetricPremetric
    isSigmaSemicomplete_asymmetricPremetric hf3_prop hf3_lsc hf3_bdd (fun x ↦ by
      by_cases hx0 : x = 0
      · subst hx0
        refine ⟨0, by simp [T], ?_⟩
        simp [f3]
      · obtain ⟨y, hy_mem, _, hy_le⟩ := hdescent x hx0
        exact ⟨y, hy_mem, hy_le⟩)
  refine ⟨?_, ?_, htak3, hcar3⟩
  · simpa only [one_mul] using hekAbs
  · simpa only [one_mul] using hek3

end AsymmetricPremetricWitness

end Papers.arxiv_2407_07189
