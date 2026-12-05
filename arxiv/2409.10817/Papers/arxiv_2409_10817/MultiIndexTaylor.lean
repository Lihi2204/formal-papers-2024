module

public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2409_10817.MultiIndexDeriv

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Multi-Index Taylor Polynomials, Remainders, and Interpolation Bounds

This module provides multi-index Taylor expansions and remainder estimates on
`TauCeti.CoordinateSpace d` for Masato Hoshino's *"A note on the Taylor estimates of iterated
paraproducts"* (`arXiv:2409.10817v1`):

* `multiIndexLt`, `multiIndexEq`: finite sets of multi-indices with `|k| < θ` and `|k| = m`.
* `taylorPoly`, `taylorRemainder`: the Taylor polynomial and remainder
  $\Omega^\theta(f)(y, x) = f(y) - \sum_{|k| < \theta} \frac{(y-x)^k}{k!} \partial^k f(x)$
  from `(1.1)` (`\eqref{1:def:Omegaalpha}`).
* `taylorRemainder_mul`: the Leibniz identity for $\Omega^\theta(fg)$ used in Lemma 2.9 (`lmm2`).
* `norm_taylorRemainder_le_of_sup`, `norm_taylorRemainder_le_pred_of_sup`, `rpow_interp_bound`:
  integral remainder estimates and $r$-power interpolation (`\eqref{2:ineq:Omega1Taylor}`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Metric TauCeti
open scoped ContDiff

namespace Papers.arxiv_2409_10817

section TaylorRemainder

variable {d : ℕ}

/-- Finite set of multi-indices `k : MultiIndex d` with `|k| < θ`. -/
def multiIndexLt (d : ℕ) (θ : ℝ) : Finset (MultiIndex d) :=
  (MultiIndex.iicFinset fun _ : Fin d ↦ Nat.ceil (max θ 0)).filter
    fun k ↦ (k.degree : ℝ) < θ

/-- Membership characterization for `multiIndexLt d θ`. -/
@[simp]
theorem mem_multiIndexLt_iff {θ : ℝ} {k : MultiIndex d} :
    k ∈ multiIndexLt d θ ↔ (k.degree : ℝ) < θ := by
  simp only [multiIndexLt, Finset.mem_filter, MultiIndex.mem_iicFinset_iff,
    and_iff_right_iff_imp]
  intro hk j
  have h1 : (k j : ℝ) ≤ (k.degree : ℝ) := by exact_mod_cast MultiIndex.apply_le_degree k j
  have h2 : (k j : ℝ) ≤ max θ 0 := h1.trans (hk.le.trans (le_max_left θ 0))
  exact_mod_cast (Nat.le_ceil _ |>.trans' h2)

/-- `multiIndexLt d θ` is empty when `θ ≤ 0`. -/
theorem multiIndexLt_eq_empty {θ : ℝ} (hθ : θ ≤ 0) : multiIndexLt d θ = ∅ := by
  ext k
  simp only [mem_multiIndexLt_iff, Finset.notMem_empty, iff_false, not_lt]
  exact hθ.trans (Nat.cast_nonneg _)

/-- Finite set of multi-indices `k : MultiIndex d` with exact degree `|k| = m`. -/
def multiIndexEq (d m : ℕ) : Finset (MultiIndex d) :=
  (MultiIndex.iicFinset fun _ : Fin d ↦ m).filter fun k ↦ k.degree = m

/-- Membership characterization for `multiIndexEq d m`. -/
@[simp]
theorem mem_multiIndexEq_iff {m : ℕ} {k : MultiIndex d} :
    k ∈ multiIndexEq d m ↔ k.degree = m := by
  simp only [multiIndexEq, Finset.mem_filter, MultiIndex.mem_iicFinset_iff,
    and_iff_right_iff_imp]
  intro hk j
  exact hk ▸ MultiIndex.apply_le_degree k j

/-- For `m < θ ≤ m + 1`, `multiIndexLt d θ` consists of all multi-indices with `|k| ≤ m`. -/
theorem mem_multiIndexLt_iff_le {m : ℕ} {θ : ℝ} (hm₁ : (m : ℝ) < θ) (hm₂ : θ ≤ (m + 1 : ℝ))
    {k : MultiIndex d} : k ∈ multiIndexLt d θ ↔ k.degree ≤ m := by
  rw [mem_multiIndexLt_iff]
  constructor
  · intro hk
    have hlt : k.degree < m + 1 := by exact_mod_cast hk.trans_le hm₂
    exact Nat.lt_succ_iff.1 hlt
  · intro hk
    have hle : (k.degree : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    exact hle.trans_lt hm₁

/-- Decomposition of `multiIndexLt d θ` by exact degree when `m < θ ≤ m + 1`. -/
theorem multiIndexLt_eq_biUnion {m : ℕ} {θ : ℝ} (hm₁ : (m : ℝ) < θ) (hm₂ : θ ≤ (m + 1 : ℝ)) :
    multiIndexLt d θ = (Finset.range (m + 1)).biUnion (multiIndexEq d) := by
  ext k
  simp only [mem_multiIndexLt_iff_le hm₁ hm₂, Finset.mem_biUnion, Finset.mem_range,
    mem_multiIndexEq_iff]
  exact ⟨fun h ↦ ⟨k.degree, Nat.lt_succ_of_le h, rfl⟩,
    fun ⟨_, hj, h⟩ ↦ h ▸ Nat.lt_succ_iff.1 hj⟩

/-- Taylor polynomial of order `< θ`:
$\sum_{|k| < \theta} \frac{(y - x)^k}{k!} \partial^k f(x)$. -/
def taylorPoly {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ) (f : CoordinateSpace d → F) (y x : CoordinateSpace d) : F :=
  ∑ k ∈ multiIndexLt d θ,
    ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k f x

/-- Definition unfolding of `taylorPoly`. -/
theorem taylorPoly_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ) (f : CoordinateSpace d → F) (y x : CoordinateSpace d) :
    taylorPoly θ f y x =
      ∑ k ∈ multiIndexLt d θ,
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k f x :=
  rfl

/-- Taylor remainder $\Omega^\theta(f)(y, x) = f(y) - \sum_{|k| < \theta} \frac{(y-x)^k}{k!}
\partial^k f(x)$. -/
def taylorRemainder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ) (f : CoordinateSpace d → F) (y x : CoordinateSpace d) : F :=
  f y - taylorPoly θ f y x

/-- Definition unfolding of `taylorRemainder`. -/
theorem taylorRemainder_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ) (f : CoordinateSpace d → F) (y x : CoordinateSpace d) :
    taylorRemainder θ f y x = f y - taylorPoly θ f y x :=
  rfl

/-- For `θ ≤ 0`, `taylorRemainder θ f y x = f y`. -/
@[simp]
theorem taylorRemainder_of_nonpos {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : ℝ} (hθ : θ ≤ 0) (f : CoordinateSpace d → F) (y x : CoordinateSpace d) :
    taylorRemainder θ f y x = f y := by
  simp [taylorRemainder, taylorPoly, multiIndexLt_eq_empty hθ]

/-- For `0 < θ ≤ 1`, `taylorRemainder θ f y x = f y - f x`. -/
theorem taylorRemainder_of_Ioc_zero_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : ℝ} (hθ₁ : 0 < θ) (hθ₂ : θ ≤ 1) (f : CoordinateSpace d → F) (y x : CoordinateSpace d) :
    taylorRemainder θ f y x = f y - f x := by
  have hlt : multiIndexLt d θ = {0} := by
    ext k
    rw [mem_multiIndexLt_iff_le (m := 0) (by simpa using hθ₁) (by simpa using hθ₂),
      Finset.mem_singleton, Nat.le_zero, MultiIndex.degree_eq_zero_iff]
  simp [taylorRemainder, taylorPoly, hlt]

/-- Linearity of `taylorRemainder` in `f` for `C^{\lceil \max \theta 0 \rceil}` functions. -/
theorem taylorRemainder_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (θ : ℝ) {f g : CoordinateSpace d → F}
    (hf : ContDiff ℝ (Nat.ceil (max θ 0)) f) (hg : ContDiff ℝ (Nat.ceil (max θ 0)) g)
    (y x : CoordinateSpace d) :
    taylorRemainder θ (f + g) y x = taylorRemainder θ f y x + taylorRemainder θ g y x := by
  simp only [taylorRemainder, taylorPoly, Pi.add_apply]
  have hsum : ∑ k ∈ multiIndexLt d θ,
      ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k (f + g) x =
      ∑ k ∈ multiIndexLt d θ,
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k f x +
      ∑ k ∈ multiIndexLt d θ,
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k g x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k.degree ≤ Nat.ceil (max θ 0) := by
      have hk1 : (k.degree : ℝ) < θ := mem_multiIndexLt_iff.1 hk
      exact_mod_cast hk1.le.trans (le_max_left θ 0) |>.trans (Nat.le_ceil _)
    rw [partialDeriv_add k (hf.of_le (by exact_mod_cast hk_le))
      (hg.of_le (by exact_mod_cast hk_le)), Pi.add_apply, smul_add]
  rw [hsum]
  abel

/-- Homogeneity of `taylorRemainder` under scalar multiplication. -/
@[simp]
theorem taylorRemainder_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (θ : ℝ) (c : 𝕜) (f : CoordinateSpace d → F) (y x : CoordinateSpace d) :
    taylorRemainder θ (c • f) y x = c • taylorRemainder θ f y x := by
  simp only [taylorRemainder, taylorPoly, Pi.smul_apply, partialDeriv_const_smul,
    Finset.smul_sum, smul_sub]
  congr 2
  ext k
  exact smul_comm ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) c (partialDeriv k f x)

/-- Finite-sum additivity of `taylorRemainder`. -/
theorem taylorRemainder_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} (s : Finset ι) (θ : ℝ) {f : ι → CoordinateSpace d → F}
    (hf : ∀ i ∈ s, ContDiff ℝ (Nat.ceil (max θ 0)) (f i)) (y x : CoordinateSpace d) :
    taylorRemainder θ (∑ i ∈ s, f i) y x = ∑ i ∈ s, taylorRemainder θ (f i) y x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorRemainder, taylorPoly]
  | insert i s hi ih =>
    have hs_fun : ContDiff ℝ (Nat.ceil (max θ 0)) (fun z ↦ ∑ j ∈ s, f j z) :=
      ContDiff.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hs : ContDiff ℝ (Nat.ceil (max θ 0)) (∑ j ∈ s, f j) := by
      simpa only [← Finset.sum_fn s f] using hs_fun
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      taylorRemainder_add θ (hf i (Finset.mem_insert_self i s)) hs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Splitting `taylorRemainder θ` by separating degree `m` when `(m : ℝ) < θ ≤ (m + 1 : ℝ)`:
$\Omega^\theta(f)(y, x) = \Omega^{\theta - 1}(f)(y, x) - \sum_{|k| = m} \frac{(y-x)^k}{k!}
\partial^k f(x)$. -/
theorem taylorRemainder_eq_sub_sum_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {θ : ℝ} (hm₁ : (m : ℝ) < θ) (hm₂ : θ ≤ (m + 1 : ℝ))
    (f : CoordinateSpace d → F) (y x : CoordinateSpace d) :
    taylorRemainder θ f y x = taylorRemainder (θ - 1) f y x -
      ∑ k ∈ multiIndexEq d m,
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k f x := by
  have hpart : multiIndexLt d θ = multiIndexLt d (θ - 1) ∪ multiIndexEq d m := by
    ext k
    rw [Finset.mem_union, mem_multiIndexLt_iff_le hm₁ hm₂, mem_multiIndexLt_iff,
      mem_multiIndexEq_iff]
    constructor
    · intro hk
      rcases eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inr rfl
      · left
        have : (k.degree : ℝ) ≤ (m : ℝ) - 1 := by
          exact_mod_cast (by omega : (k.degree : ℤ) ≤ (m : ℤ) - 1)
        linarith
    · rintro (hk | hk)
      · have hlt : (k.degree : ℝ) < (m : ℝ) := hk.trans_le (by linarith)
        exact (Nat.cast_lt.1 hlt).le
      · exact hk.le
  have hdisj : Disjoint (multiIndexLt d (θ - 1)) (multiIndexEq d m) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [mem_multiIndexLt_iff] at hk₁
    rw [mem_multiIndexEq_iff] at hk₂
    linarith [show (k.degree : ℝ) = (m : ℝ) from by exact_mod_cast hk₂]
  simp only [taylorRemainder, taylorPoly, hpart, Finset.sum_union hdisj]
  abel

/-- **Leibniz identity for Taylor remainders**:
$\Omega^\theta(fg)(y, x) = \Omega^\theta(f)(y, x) g(y) +
\sum_{|k| < \theta} \frac{(y-x)^k}{k!} \partial^k f(x) \Omega^{\theta - |k|}(g)(y, x)$. -/
theorem taylorRemainder_mul {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (θ : ℝ) {f g : CoordinateSpace d → A}
    (hf : ContDiff ℝ (Nat.ceil (max θ 0)) f) (hg : ContDiff ℝ (Nat.ceil (max θ 0)) g)
    (y x : CoordinateSpace d) :
    taylorRemainder θ (fun z ↦ f z * g z) y x =
      taylorRemainder θ f y x * g y +
        ∑ k ∈ multiIndexLt d θ,
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (partialDeriv k f x * taylorRemainder (θ - k.degree) g y x) := by
  by_cases hθ : θ ≤ 0
  · simp [multiIndexLt_eq_empty hθ, hθ]
  push Not at hθ
  have hpoly : taylorPoly θ (fun z ↦ f z * g z) y x =
      ∑ k₁ ∈ multiIndexLt d θ,
        ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁) •
          (partialDeriv k₁ f x * taylorPoly (θ - k₁.degree) g y x) := by
    rw [taylorPoly]
    have hmul : ∀ k ∈ multiIndexLt d θ,
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
          partialDeriv k (fun z ↦ f z * g z) x =
        ∑ k₁ ∈ MultiIndex.iicFinset k,
          ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁ *
            (((k - k₁).factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp (k - k₁))) •
            (partialDeriv k₁ f x * partialDeriv (k - k₁) g x) := by
      intro k hk
      have hk_le : (k.degree : WithTop ℕ∞) ≤ Nat.ceil (max θ 0) := by
        have hk1 : (k.degree : ℝ) < θ := mem_multiIndexLt_iff.1 hk
        exact_mod_cast hk1.le.trans (le_max_left θ 0) |>.trans (Nat.le_ceil _)
      rw [partialDeriv_mul k (hf.of_le hk_le) (hg.of_le hk_le) x, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
      have hk₁_le := MultiIndex.mem_iicFinset_iff.1 hk₁
      rw [smul_smul]
      congr 1
      have hch := MultiIndex.cast_choose_eq_div (𝕜 := ℝ) hk₁_le
      have hmon : MultiIndex.monomial (y - x).ofLp k =
          MultiIndex.monomial (y - x).ofLp k₁ * MultiIndex.monomial (y - x).ofLp (k - k₁) := by
        rw [← MultiIndex.monomial_add_right, add_comm, MultiIndex.sub_add_cancel hk₁_le]
      rw [hch, hmon]
      have hf1 : (k₁.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero _
      have hf2 : ((k - k₁).factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero _
      have hf0 : (k.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero _
      field_simp
    rw [Finset.sum_congr rfl hmul]
    let S := (multiIndexLt d θ).sigma fun k ↦ MultiIndex.iicFinset k
    let T := (multiIndexLt d θ).sigma fun k₁ ↦ multiIndexLt d (θ - k₁.degree)
    have hS : ∑ k ∈ multiIndexLt d θ, ∑ k₁ ∈ MultiIndex.iicFinset k,
        ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁ *
          (((k - k₁).factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp (k - k₁))) •
          (partialDeriv k₁ f x * partialDeriv (k - k₁) g x) =
        ∑ p ∈ S,
          ((p.2.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p.2 *
            (((p.1 - p.2).factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp (p.1 - p.2))) •
            (partialDeriv p.2 f x * partialDeriv (p.1 - p.2) g x) :=
      Finset.sum_sigma' (multiIndexLt d θ) (fun k ↦ MultiIndex.iicFinset k)
        (fun k k₁ ↦
          ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁ *
            (((k - k₁).factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp (k - k₁))) •
            (partialDeriv k₁ f x * partialDeriv (k - k₁) g x))
    have heq : ∑ p ∈ S,
        ((p.2.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp p.2 *
          (((p.1 - p.2).factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp (p.1 - p.2))) •
          (partialDeriv p.2 f x * partialDeriv (p.1 - p.2) g x) =
        ∑ q ∈ T,
          ((q.1.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp q.1 *
            ((q.2.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp q.2)) •
            (partialDeriv q.1 f x * partialDeriv q.2 g x) := by
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · rintro ⟨k, k₁⟩ hp
        simp only [S, T, Finset.mem_sigma, mem_multiIndexLt_iff, MultiIndex.mem_iicFinset_iff]
          at hp ⊢
        have hdeg : k.degree = k₁.degree + (k - k₁).degree := by
          rw [MultiIndex.degree_sub hp.2]
          have h1 : k₁.degree ≤ k.degree := by
            have := congrArg MultiIndex.degree (MultiIndex.sub_add_cancel hp.2)
            rw [MultiIndex.degree_add] at this
            omega
          omega
        refine ⟨?_, ?_⟩
        · have : ((k₁.degree : ℝ)) ≤ (k.degree : ℝ) := by
            exact_mod_cast (by omega : k₁.degree ≤ k.degree)
          linarith
        · push_cast [hdeg] at hp ⊢
          linarith
      · rintro ⟨k, k₁⟩ hp₁ ⟨k', k₁'⟩ hp₂ heq
        simp only [S, Finset.mem_sigma, MultiIndex.mem_iicFinset_iff] at hp₁ hp₂
        have hfst := congrArg Sigma.fst heq
        dsimp only at hfst
        subst hfst
        have hsnd : k - k₁ = k' - k₁ := by simpa using congrArg Sigma.snd heq
        have hk_eq : k = k' := by
          rw [← MultiIndex.sub_add_cancel hp₁.2, ← MultiIndex.sub_add_cancel hp₂.2, hsnd]
        subst hk_eq
        rfl
      · rintro ⟨k₁, k₂⟩ hq
        simp only [T, S, Finset.mem_sigma, mem_multiIndexLt_iff, MultiIndex.mem_iicFinset_iff]
          at hq ⊢
        refine ⟨⟨k₁ + k₂, k₁⟩, ⟨?_, ?_⟩, ?_⟩
        · rw [MultiIndex.degree_add, Nat.cast_add]
          linarith
        · exact le_self_add
        · exact congrArg (Sigma.mk k₁) (funext fun i ↦ Nat.add_sub_cancel_left _ _)
    have hT : ∑ q ∈ T,
        ((q.1.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp q.1 *
          ((q.2.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp q.2)) •
          (partialDeriv q.1 f x * partialDeriv q.2 g x) =
        ∑ k₁ ∈ multiIndexLt d θ, ∑ k₂ ∈ multiIndexLt d (θ - k₁.degree),
          ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁ *
            ((k₂.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₂)) •
            (partialDeriv k₁ f x * partialDeriv k₂ g x) :=
      (Finset.sum_sigma' (multiIndexLt d θ) (fun k₁ ↦ multiIndexLt d (θ - k₁.degree))
        (fun k₁ k₂ ↦
          ((k₁.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₁ *
            ((k₂.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k₂)) •
            (partialDeriv k₁ f x * partialDeriv k₂ g x))).symm
    rw [hS, heq, hT]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    simp only [taylorPoly, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Algebra.mul_smul_comm, smul_smul]
  simp only [taylorRemainder, taylorPoly, sub_mul, mul_sub] at hpoly ⊢
  rw [hpoly]
  simp only [Finset.sum_sub_distrib, smul_sub, Algebra.smul_mul_assoc, Finset.sum_mul]
  abel

end TaylorRemainder

section TaylorIntegralBounds

variable {d : ℕ}

private def wordHist {m : ℕ} (r : Fin m → Fin d) : MultiIndex d :=
  fun i ↦ (List.ofFn r).count i

private theorem degree_wordHist {m : ℕ} (r : Fin m → Fin d) : (wordHist r).degree = m := by
  have hperm : (List.ofFn r).Perm (multiIndexToWord (wordHist r)) := by
    rw [List.perm_iff_count]
    intro i
    simp [wordHist]
  have hlen := hperm.length_eq
  rw [List.length_ofFn, length_multiIndexToWord] at hlen
  exact hlen.symm

private theorem card_wordHist_fiber {m : ℕ} (k : MultiIndex d) (hk : k.degree = m) :
    ((Finset.univ : Finset (Fin m → Fin d)).filter (fun r ↦ wordHist r = k)).card *
      k.factorial = m.factorial := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := MultiIndex.degree_eq_zero_iff.1 hk
    have hsub : (Finset.univ : Finset (Fin 0 → Fin d)).filter (fun r ↦ wordHist r = 0) =
        Finset.univ := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rw [← MultiIndex.degree_eq_zero_iff]
      exact degree_wordHist r
    rw [hsub, Finset.card_univ, Fintype.card_fun]
    simp
  | succ m ih =>
    let S := (Finset.univ : Finset (Fin (m + 1) → Fin d)).filter (fun r ↦ wordHist r = k)
    let split : (Fin (m + 1) → Fin d) → Fin d × (Fin m → Fin d) := fun r ↦ (r 0, Fin.tail r)
    have hsplit_inj : Function.Injective split := by
      intro r₁ r₂ h
      funext j
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) j'
    have hword_succ (r : Fin (m + 1) → Fin d) :
        wordHist r = Pi.single (r 0) 1 + wordHist (Fin.tail r) := by
      ext i
      change (List.ofFn r).count i =
        (Pi.single (r 0) 1 : MultiIndex d) i + (List.ofFn (Fin.tail r)).count i
      rw [List.ofFn_succ, List.count_cons, show (fun j : Fin m ↦ r j.succ) = Fin.tail r from rfl,
        Pi.single_apply, add_comm]
      by_cases hi : i = r 0 <;> simp [hi, Ne.symm]
    have himg : S.image split =
        (Finset.univ.sigma (fun i : Fin d ↦
          if 0 < k i then
            (Finset.univ : Finset (Fin m → Fin d)).filter
              (fun r' ↦ wordHist r' = k - Pi.single i 1)
          else ∅)).image (fun p ↦ (p.1, p.2)) := by
      ext ⟨i, r'⟩
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sigma, Prod.ext_iff]
      constructor
      · rintro ⟨r, hr, rfl, rfl⟩
        refine ⟨⟨r 0, Fin.tail r⟩, ?_, rfl, rfl⟩
        have hpos : 0 < k (r 0) := by
          rw [← hr, hword_succ]
          simp
        simp only [hpos, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hr, hword_succ]
        ext j; simp [Pi.add_apply]
      · rintro ⟨⟨i', r''⟩, hp, rfl, rfl⟩
        by_cases hi : 0 < k i'
        · simp only [hi, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          refine ⟨Fin.cons i' r'', ?_, ?_, ?_⟩
          · rw [hword_succ, Fin.cons_zero, Fin.tail_cons, hp]
            ext j
            by_cases hj : j = i'
            · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, Pi.sub_apply]; omega
            · simp [hj]
          · simp [split]
          · simp [split]
        · simp [hi] at hp
    have hcard : S.card = ∑ i : Fin d,
        if 0 < k i then
          ((Finset.univ : Finset (Fin m → Fin d)).filter
            (fun r' ↦ wordHist r' = k - Pi.single i 1)).card
        else 0 := by
      rw [← Finset.card_image_of_injective S hsplit_inj, himg,
        Finset.card_image_of_injective _ (fun p₁ p₂ h ↦ by cases p₁; cases p₂; simp_all),
        Finset.card_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hcard, Finset.sum_mul]
    have hterm : ∀ i ∈ Finset.univ,
        (if 0 < k i then
          ((Finset.univ : Finset (Fin m → Fin d)).filter
            (fun r' ↦ wordHist r' = k - Pi.single i 1)).card else 0) * k.factorial =
          k i * m.factorial := by
      intro i _
      by_cases hi : 0 < k i
      · simp only [hi, ↓reduceIte]
        have hsingle : Pi.single i 1 ≤ k := fun j ↦ by
          by_cases hj : j = i
          · subst hj; simpa using Nat.succ_le_of_lt hi
          · simp [hj]
        have hk'_deg : (k - Pi.single i 1).degree = m := by
          rw [MultiIndex.degree_sub hsingle, hk, MultiIndex.degree_single]
          omega
        have hk_fac : k.factorial = k i * (k - Pi.single i 1).factorial := by
          have hk_eq : k = Pi.single i 1 + (k - Pi.single i 1) := by
            rw [add_comm]
            exact (MultiIndex.sub_add_cancel hsingle).symm
          conv_lhs => rw [hk_eq]
          rw [MultiIndex.factorial_single_one_add]
          congr 1
          simp only [Pi.sub_apply, Pi.single_eq_same]
          omega
        rw [hk_fac, ← mul_assoc, mul_comm _ (k i), mul_assoc,
          ih (k - Pi.single i 1) hk'_deg]
      · have hi0 : k i = 0 := Nat.eq_zero_of_not_pos hi
        simp [hi0]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← MultiIndex.degree_def, hk,
      Nat.factorial_succ]

/-- Multinomial expansion of `(m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m f x (fun _ ↦ h)` into
multi-index Taylor terms `∑_{|k| = m} (k!)⁻¹ h^k • ∂^k f(x)`. -/
theorem sum_multiIndexEq_factorial_inv_smul_partialDeriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : CoordinateSpace d → F} (hf : ContDiff ℝ m f)
    (h x : CoordinateSpace d) :
    ∑ k ∈ multiIndexEq d m,
      ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial h.ofLp k) • partialDeriv k f x =
      (m.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ m f x (fun _ ↦ h) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hrep : h = ∑ i : Fin d, h.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    conv_lhs => rw [← b.sum_repr h]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [b]
  have hiter : iteratedFDeriv ℝ m f x (fun _ ↦ h) =
      ∑ r : Fin m → Fin d,
        (∏ j : Fin m, h.ofLp (r j)) • partialDeriv (wordHist r) f x := by
    conv_lhs => rw [hrep]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ContinuousMultilinearMap.map_smul_univ,
      ← TauCeti.coordinateDeriv_ofFn_eq_iteratedFDeriv r hf]
    have hperm : (List.ofFn r).Perm (multiIndexToWord (wordHist r)) := by
      rw [List.perm_iff_count]
      intro i; simp [wordHist]
    rw [partialDeriv_def, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
      TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
    exact congrArg ((∏ j : Fin m, h.ofLp (r j)) • ·) <| congrFun
      ((hperm.map _).iteratedFDerivAlong_eq (by simpa using hf) (by simp)) x
  have hmon : ∀ r : Fin m → Fin d,
      ∏ j : Fin m, h.ofLp (r j) = MultiIndex.monomial h.ofLp (wordHist r) := by
    intro r
    rw [MultiIndex.monomial_def]
    have hcount : ∀ i : Fin d,
        (Finset.univ.filter (fun j : Fin m ↦ r j = i)).card = wordHist r i := by
      intro i
      rw [wordHist, List.count_ofFn]
    have hprod_fib :
        ∏ i : Fin d, (h.ofLp i) ^ (Finset.univ.filter (fun j : Fin m ↦ r j = i)).card =
        ∏ j : Fin m, h.ofLp (r j) := by
      rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin m)) r (fun j ↦ h.ofLp (r j))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_congr rfl (fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2])]
      simp
    rw [← hprod_fib]
    refine Finset.prod_congr rfl fun i _ ↦ by rw [hcount i]
  rw [hiter]
  simp_rw [hmon]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin m → Fin d)))
    (t := multiIndexEq d m) (g := wordHist)
    (f := fun r ↦ MultiIndex.monomial h.ofLp (wordHist r) • partialDeriv (wordHist r) f x)
    (fun r _ ↦ mem_multiIndexEq_iff.2 (degree_wordHist r))
  rw [← hfib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [mem_multiIndexEq_iff] at hk
  rw [Finset.sum_congr rfl (fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2]),
    Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
  have hc := card_wordHist_fiber k hk
  have hcR : (((Finset.univ.filter (fun r : Fin m → Fin d ↦ wordHist r = k)).card : ℝ) *
      (k.factorial : ℝ)) = (m.factorial : ℝ) := by exact_mod_cast hc
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  have hkf : (k.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero k
  congr 1
  field_simp
  rw [← hcR]
  ring

/-- Taylor polynomial of order `≤ m` matches `∑_{n ≤ m} (n!)⁻¹ • D^n f(x)(h, ..., h)`. -/
theorem taylorPoly_eq_sum_iteratedFDeriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {θ : ℝ} (hm₁ : (m : ℝ) < θ) (hm₂ : θ ≤ (m + 1 : ℝ))
    {f : CoordinateSpace d → F} (hf : ContDiff ℝ m f) (y x : CoordinateSpace d) :
    taylorPoly θ f y x =
      ∑ n ∈ Finset.range (m + 1),
        (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x (fun _ ↦ y - x) := by
  rw [taylorPoly, multiIndexLt_eq_biUnion hm₁ hm₂, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_le : n ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
    exact sum_multiIndexEq_factorial_inv_smul_partialDeriv
      (hf.of_le (by exact_mod_cast hn_le)) (y - x) x
  · intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hka hkb
    rw [mem_multiIndexEq_iff] at hka hkb
    exact hab (hka.symm.trans hkb)

/-- Bound on monomial norm $|h^k| \le \|h\|^{|k|}$ in Euclidean space. -/
theorem norm_monomial_le (h : CoordinateSpace d) (k : MultiIndex d) :
    ‖MultiIndex.monomial h.ofLp k‖ ≤ ‖h‖ ^ k.degree := by
  rw [MultiIndex.monomial_def, MultiIndex.degree_def, Real.norm_eq_abs, abs_prod]
  calc ∏ i ∈ Finset.univ, |h.ofLp i ^ k i|
      = ∏ i ∈ Finset.univ, |h.ofLp i| ^ k i :=
        Finset.prod_congr rfl fun i _ ↦ abs_pow _ _
    _ ≤ ∏ i ∈ Finset.univ, ‖h‖ ^ k i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
          fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le h i) _
    _ = ‖h‖ ^ ∑ i ∈ Finset.univ, k i := Finset.prod_pow_eq_pow_sum _ _ _

/-- Integral remainder bound for `taylorRemainder θ f y x` when `(m : ℝ) < θ ≤ (m + 1 : ℝ)`:
$\|\Omega^\theta(f)(y, x)\| \le \frac{d^{m+1}}{(m+1)!} M \|y - x\|^{m+1}$. -/
theorem norm_taylorRemainder_le_of_sup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {θ : ℝ} (hm₁ : (m : ℝ) < θ) (hm₂ : θ ≤ (m + 1 : ℝ))
    {f : CoordinateSpace d → F} (hf : ContDiff ℝ (m + 1) f)
    {M : ℝ}
    (hbound : ∀ k ∈ multiIndexEq d (m + 1), ∀ z : CoordinateSpace d, ‖partialDeriv k f z‖ ≤ M)
    (y x : CoordinateSpace d) :
    ‖taylorRemainder θ f y x‖ ≤
      ((d ^ (m + 1) : ℝ) / ((m + 1 : ℕ).factorial : ℝ)) * M * ‖y - x‖ ^ (m + 1) := by
  have hsub : y = x + (y - x) := by abel
  have htf := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := x) (y := y - x) (n := m)
    (fun t _ ↦ hf.contDiffAt)
  rw [← hsub, ← taylorPoly_eq_sum_iteratedFDeriv hm₁ hm₂
    (hf.of_le (by exact_mod_cast Nat.le_succ m)) y x] at htf
  have hrem : taylorRemainder θ f y x =
      (m.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
        (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) f (x + t • (y - x)) (fun _ ↦ y - x) := by
    rw [taylorRemainder]
    exact sub_eq_of_eq_add' htf
  rw [hrem, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  let g : ℝ → F := fun t ↦
    (1 - t) ^ m • iteratedFDeriv ℝ (m + 1) f (x + t • (y - x)) (fun _ ↦ y - x)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖g t‖ ≤ (1 - t) ^ m * ((d ^ (m + 1) : ℝ) * M * ‖y - x‖ ^ (m + 1)) := by
    intro t ht
    have ht0 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
    dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht0 m)]
    have hit : ‖iteratedFDeriv ℝ (m + 1) f (x + t • (y - x)) (fun _ ↦ y - x)‖ ≤
        (d ^ (m + 1) : ℝ) * M * ‖y - x‖ ^ (m + 1) := by
      calc ‖iteratedFDeriv ℝ (m + 1) f (x + t • (y - x)) (fun _ ↦ y - x)‖
          ≤ ‖iteratedFDeriv ℝ (m + 1) f (x + t • (y - x))‖ *
              ∏ _ : Fin (m + 1), ‖y - x‖ := ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ (m + 1) f (x + t • (y - x))‖ * ‖y - x‖ ^ (m + 1) := by simp
        _ ≤ (∑ r : Fin (m + 1) → Fin d,
              ‖partialDeriv (fun i ↦ (List.ofFn r).count i) f (x + t • (y - x))‖) *
              ‖y - x‖ ^ (m + 1) :=
            mul_le_mul_of_nonneg_right
              (norm_iteratedFDeriv_le_sum_partialDeriv hf _) (by positivity)
        _ ≤ (∑ _r : Fin (m + 1) → Fin d, M) * ‖y - x‖ ^ (m + 1) := by
            gcongr with r
            exact hbound _ (mem_multiIndexEq_iff.2 (degree_wordHist r)) _
        _ = (d ^ (m + 1) : ℝ) * M * ‖y - x‖ ^ (m + 1) := by
            simp [Finset.sum_const, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left hit (pow_nonneg ht0 m)
  have hg_cont : Continuous g := by
    have hcont : Continuous (iteratedFDeriv ℝ (m + 1) f) :=
      hf.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)
    exact ((continuous_const.sub continuous_id).pow m).smul
      ((hcont.comp (continuous_const.add (continuous_id.smul continuous_const))).eval_const _)
  have hint_norm : IntervalIntegrable (fun t ↦ ‖g t‖) volume 0 1 :=
    hg_cont.norm.intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable
      (fun t ↦ (1 - t) ^ m * ((d ^ (m + 1) : ℝ) * M * ‖y - x‖ ^ (m + 1))) volume 0 1 :=
    (((continuous_const.sub continuous_id).pow m).mul continuous_const).intervalIntegrable 0 1
  have hint0 : ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ((m + 1 : ℕ) : ℝ)⁻¹ := by
    have hc : ∫ t in (0 : ℝ)..1, (1 - t) ^ m = ∫ t in (0 : ℝ)..1, t ^ m :=
      (intervalIntegral.integral_comp_sub_left (fun s ↦ s ^ m) 1).trans (by simp)
    rw [hc, _root_.integral_pow]
    simp [one_pow, zero_pow (Nat.succ_ne_zero m)]
  have hnorm_int := (intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := 1)
    (f := g) zero_le_one).trans
    (intervalIntegral.integral_mono_on zero_le_one hint_norm hint_rhs hpt)
  rw [intervalIntegral.integral_mul_const, hint0] at hnorm_int
  calc (m.factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, g t‖
      ≤ (m.factorial : ℝ)⁻¹ *
          (((m + 1 : ℕ) : ℝ)⁻¹ * ((d ^ (m + 1) : ℝ) * M * ‖y - x‖ ^ (m + 1))) :=
        mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.2 (Nat.cast_nonneg _))
    _ = ((d ^ (m + 1) : ℝ) / ((m + 1 : ℕ).factorial : ℝ)) * M * ‖y - x‖ ^ (m + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp

/-- Bound on `‖taylorRemainder θ f y x‖` at order `m = ⌊θ⌋₊` when `m < θ ≤ m + 1`:
`‖taylorRemainder θ f y x‖ ≤ C * M * ‖y - x‖ ^ m`, using `sup_{|k|=m} ‖∂^k f‖ ≤ M`. -/
theorem norm_taylorRemainder_le_pred_of_sup
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m : ℕ} {θ : ℝ} (hm₁ : (m : ℝ) < θ) (hm₂ : θ ≤ (m + 1 : ℝ))
    {f : CoordinateSpace d → F} (hf : ContDiff ℝ m f)
    {M : ℝ}
    (hbound : ∀ k ∈ multiIndexEq d m, ∀ z : CoordinateSpace d, ‖partialDeriv k f z‖ ≤ M)
    (y x : CoordinateSpace d) :
    ‖taylorRemainder θ f y x‖ ≤
      ((d ^ m : ℝ) / (m.factorial : ℝ) +
        ((multiIndexEq d m).card : ℝ)) * M * ‖y - x‖ ^ m := by
  cases m with
  | zero =>
    rw [taylorRemainder_of_Ioc_zero_one (by simpa using hm₁) (by simpa using hm₂)]
    have h0 : (0 : MultiIndex d) ∈ multiIndexEq d 0 :=
      mem_multiIndexEq_iff.2 MultiIndex.degree_zero
    have hy : ‖f y‖ ≤ M := by simpa using hbound 0 h0 y
    have hx : ‖f x‖ ≤ M := by simpa using hbound 0 h0 x
    have hcard : (multiIndexEq d 0).card = 1 := by
      have heq : multiIndexEq d 0 = {0} := by
        ext k; simp [MultiIndex.degree_eq_zero_iff]
      simp [heq]
    calc ‖f y - f x‖ ≤ ‖f y‖ + ‖f x‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hy hx
      _ = ((d ^ 0 : ℝ) / ((0 : ℕ).factorial : ℝ) + ((multiIndexEq d 0).card : ℝ)) *
          M * ‖y - x‖ ^ 0 := by simp [hcard]; ring
  | succ n =>
    rw [taylorRemainder_eq_sub_sum_eq hm₁ hm₂]
    have hnm₁ : (n : ℝ) < θ - 1 := by push_cast at hm₁; linarith
    have hnm₂ : θ - 1 ≤ (n + 1 : ℝ) := by push_cast at hm₂; linarith
    have hrem := norm_taylorRemainder_le_of_sup hnm₁ hnm₂ hf hbound y x
    have hsum : ‖∑ k ∈ multiIndexEq d (n + 1),
        ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k f x‖ ≤
        ((multiIndexEq d (n + 1)).card : ℝ) * M * ‖y - x‖ ^ (n + 1) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ multiIndexEq d (n + 1),
            ‖((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k f x‖
          ≤ ∑ _k ∈ multiIndexEq d (n + 1), M * ‖y - x‖ ^ (n + 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_deg := mem_multiIndexEq_iff.1 hk
            rw [norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
            have hfac_le : (k.factorial : ℝ)⁻¹ ≤ 1 := by
              rw [inv_le_one_iff₀]
              exact Or.inr (by exact_mod_cast k.factorial_pos)
            have hmon : |MultiIndex.monomial (y - x).ofLp k| ≤ ‖y - x‖ ^ (n + 1) := by
              simpa [Real.norm_eq_abs, hk_deg] using norm_monomial_le (y - x) k
            calc (k.factorial : ℝ)⁻¹ * |MultiIndex.monomial (y - x).ofLp k| * ‖partialDeriv k f x‖
                ≤ 1 * ‖y - x‖ ^ (n + 1) * M :=
                  mul_le_mul (mul_le_mul hfac_le hmon (abs_nonneg _) zero_le_one)
                    (hbound k hk x) (norm_nonneg _) (by positivity)
              _ = M * ‖y - x‖ ^ (n + 1) := by ring
        _ = ((multiIndexEq d (n + 1)).card : ℝ) * M * ‖y - x‖ ^ (n + 1) := by
            simp [mul_assoc]
    calc ‖taylorRemainder (θ - 1) f y x - ∑ k ∈ multiIndexEq d (n + 1),
            ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k f x‖
        ≤ ‖taylorRemainder (θ - 1) f y x‖ + ‖∑ k ∈ multiIndexEq d (n + 1),
            ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • partialDeriv k f x‖ :=
          norm_sub_le _ _
      _ ≤ ((d ^ (n + 1) : ℝ) / ((n + 1 : ℕ).factorial : ℝ)) * M * ‖y - x‖ ^ (n + 1) +
            ((multiIndexEq d (n + 1)).card : ℝ) * M * ‖y - x‖ ^ (n + 1) :=
          add_le_add hrem hsum
      _ = ((d ^ (n + 1) : ℝ) / ((n + 1 : ℕ).factorial : ℝ) +
            ((multiIndexEq d (n + 1)).card : ℝ)) * M * ‖y - x‖ ^ (n + 1) := by ring

/-- Real-power interpolation: from `a ≤ A * r^m` and `a ≤ B * r^(m + 1)` (`m < θ < m + 1`),
conclude `a ≤ A^(m + 1 - θ) * B^(θ - m) * r^θ` for all `r ≥ 0`. -/
theorem rpow_interp_bound {m : ℕ} {θ a A B r : ℝ}
    (hm₁ : (m : ℝ) < θ) (hm₂ : θ < (m + 1 : ℝ))
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (h₁ : a ≤ A * r ^ m) (h₂ : a ≤ B * r ^ (m + 1)) :
    a ≤ A ^ ((m + 1 : ℝ) - θ) * B ^ (θ - (m : ℝ)) * r ^ θ := by
  have hc : 0 < (m + 1 : ℝ) - θ := sub_pos.2 hm₂
  have hη : 0 < θ - (m : ℝ) := sub_pos.2 hm₁
  have hsum : ((m + 1 : ℝ) - θ) + (θ - (m : ℝ)) = 1 := by ring
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hθ_pos : 0 < θ := lt_of_le_of_lt (Nat.cast_nonneg m) hm₁
    rw [zero_pow (Nat.succ_ne_zero m), mul_zero] at h₂
    have ha0 : a = 0 := le_antisymm h₂ ha
    rw [ha0, Real.zero_rpow hθ_pos.ne', mul_zero]
  · calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ = a ^ (((m + 1 : ℝ) - θ) + (θ - (m : ℝ))) := by rw [hsum]
      _ = a ^ ((m + 1 : ℝ) - θ) * a ^ (θ - (m : ℝ)) :=
          Real.rpow_add' ha (hsum.symm ▸ one_ne_zero)
      _ ≤ (A * r ^ m) ^ ((m + 1 : ℝ) - θ) * (B * r ^ (m + 1)) ^ (θ - (m : ℝ)) := by
          gcongr
      _ = (A ^ ((m + 1 : ℝ) - θ) * (r ^ m) ^ ((m + 1 : ℝ) - θ)) *
            (B ^ (θ - (m : ℝ)) * (r ^ (m + 1)) ^ (θ - (m : ℝ))) := by
          rw [Real.mul_rpow hA (pow_nonneg hr_pos.le m),
            Real.mul_rpow hB (pow_nonneg hr_pos.le (m + 1))]
      _ = (A ^ ((m + 1 : ℝ) - θ) * (r ^ (m : ℝ)) ^ ((m + 1 : ℝ) - θ)) *
            (B ^ (θ - (m : ℝ)) * (r ^ ((m + 1 : ℕ) : ℝ)) ^ (θ - (m : ℝ))) := by
          rw [Real.rpow_natCast, Real.rpow_natCast]
      _ = A ^ ((m + 1 : ℝ) - θ) * B ^ (θ - (m : ℝ)) *
            (r ^ ((m : ℝ) * ((m + 1 : ℝ) - θ)) * r ^ (((m + 1 : ℕ) : ℝ) * (θ - (m : ℝ)))) := by
          rw [← Real.rpow_mul hr_pos.le, ← Real.rpow_mul hr_pos.le]
          ring
      _ = A ^ ((m + 1 : ℝ) - θ) * B ^ (θ - (m : ℝ)) * r ^ θ := by
          rw [← Real.rpow_add hr_pos]
          congr 2
          push_cast
          ring

end TaylorIntegralBounds

end Papers.arxiv_2409_10817
