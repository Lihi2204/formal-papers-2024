module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyaranjan Pradhan, Madan Mohan Soren,
   "Weighted Approximation By Max-Product Generalized Exponential Sampling Series",
   arXiv:2409.14884, https://arxiv.org/abs/2409.14884. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MellinTransform.Differential

import Mathlib.Analysis.Calculus.Taylor

/-!
# Mellin-Taylor Formula with Lagrange Remainder

This module formalizes the Mellin--Taylor expansion and its Lagrange remainder formula in terms
of Euler's homogeneity operator `MeasureTheory.eulerHomogOp` (`ϑ f t = t • deriv f t`) on `(0, ∞)`
under standard Lean axioms.

1. **Exponential pullback and Euler derivatives**:
   For any real normed space `E`, if `f : ℝ → E` is `C^r` on `(0, ∞)`, then `y ↦ f (Real.exp y)` is
   globally `C^r` on `ℝ`, `MeasureTheory.eulerHomogOp^[t] f` is `C^{r - t}` on `(0, ∞)` for
   `t ≤ r`, and `iteratedDeriv t (fun y ↦ f (Real.exp y)) s =
   (MeasureTheory.eulerHomogOp^[t] f) (Real.exp s)`.
2. **Mellin--Taylor polynomial and remainder**:
   We define `mellinTaylorPoly f r x u` and `mellinTaylorRemainder f r u x` together with their
   `_def`, `_apply`, zero-order, recursive, and diagonal evaluation identities.
3. **Lagrange remainder theorem**:
   For `f : ℝ → ℝ` of class `C^r` on `(0, ∞)` and `x, u > 0`, there exists `ϑ ∈ Set.uIcc x u`
   (and `ϑ ∈ Set.Ioo (min x u) (max x u)` whenever `0 < r` and `u ≠ x`) with `0 < ϑ` such that
   `mellinTaylorRemainder f r u x` equals the Peano-normalized Lagrange remainder
   `((MeasureTheory.eulerHomogOp^[r] f) ϑ - (MeasureTheory.eulerHomogOp^[r] f) x) / (r ! : ℝ) *
   (Real.log u - Real.log x) ^ r`, together with the logarithmic interval bound
   `abs_log_sub_le_of_mem_uIcc`.

## Main declarations

- `Papers.arxiv_2409_14884.contDiffOn_eulerHomogOp`,
  `Papers.arxiv_2409_14884.contDiffOn_eulerHomogOp_iterate`: preservation of `C^r` regularity on
  `(0, ∞)` under `MeasureTheory.eulerHomogOp` and its iterates.
- `Papers.arxiv_2409_14884.contDiff_comp_exp_of_contDiffOn`,
  `Papers.arxiv_2409_14884.iteratedDeriv_comp_exp_eq_eulerHomogOp`: logarithmic/exponential
  pullback regularity and exact identity between iterated ordinary derivatives of `f ∘ Real.exp`
  and iterates of `MeasureTheory.eulerHomogOp`.
- `Papers.arxiv_2409_14884.mellinTaylorPoly`,
  `Papers.arxiv_2409_14884.mellinTaylorPoly_def`,
  `Papers.arxiv_2409_14884.mellinTaylorPoly_apply`,
  `Papers.arxiv_2409_14884.mellinTaylorPoly_zero`,
  `Papers.arxiv_2409_14884.mellinTaylorPoly_succ`,
  `Papers.arxiv_2409_14884.mellinTaylorPoly_self`: Mellin--Taylor polynomial and API.
- `Papers.arxiv_2409_14884.mellinTaylorRemainder`,
  `Papers.arxiv_2409_14884.mellinTaylorRemainder_def`,
  `Papers.arxiv_2409_14884.mellinTaylorRemainder_apply`,
  `Papers.arxiv_2409_14884.mellinTaylorRemainder_self`,
  `Papers.arxiv_2409_14884.eq_mellinTaylorPoly_add_remainder`: Mellin--Taylor remainder and API.
- `Papers.arxiv_2409_14884.exists_mem_uIoo_mellinTaylorRemainder_eq`,
  `Papers.arxiv_2409_14884.exists_between_mellinTaylorRemainder_eq`,
  `Papers.arxiv_2409_14884.pos_of_mem_uIcc`,
  `Papers.arxiv_2409_14884.abs_log_sub_le_of_mem_uIcc`: Mellin--Taylor Lagrange remainder
  theorems and logarithmic interval estimates.

## Source correspondence

Corresponds to the Mellin--Taylor formula with Lagrange remainder in Section 3 (preliminaries to
the quantitative Voronovskaja theorem) of `arXiv:2409.14884`
(`main.tex`), normalizing the paper's typographical variable clashes
(`f(u)` for `f(t)` in the expansion and `ϑ` for `η`/`ϑ` in the remainder) and stating the global
`C^r` regularity on `(0, ∞)`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2409_14884

/-! ### Exponential pullback and Euler differential iterates -/

/-- If `f : ℝ → E` is `C^{n + 1}` on `(0, ∞)`, then `MeasureTheory.eulerHomogOp f` is `C^n` on
`(0, ∞)`. -/
theorem contDiffOn_eulerHomogOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : ℝ → E} (hf : ContDiffOn ℝ (n + 1) f (Set.Ioi 0)) :
    ContDiffOn ℝ n (MeasureTheory.eulerHomogOp f) (Set.Ioi 0) := by
  rw [MeasureTheory.eulerHomogOp_def]
  exact contDiffOn_id.smul (hf.deriv_of_isOpen isOpen_Ioi le_rfl)

/-- If `f : ℝ → E` is `C^r` on `(0, ∞)` and `t ≤ r`, then `MeasureTheory.eulerHomogOp^[t] f` is
`C^{r - t}` on `(0, ∞)`. -/
theorem contDiffOn_eulerHomogOp_iterate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r t : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ r f (Set.Ioi 0)) (ht : t ≤ r) :
    ContDiffOn ℝ (r - t : ℕ) (MeasureTheory.eulerHomogOp^[t] f) (Set.Ioi 0) := by
  induction t generalizing r f with
  | zero => simpa using hf
  | succ t ih =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    rw [MeasureTheory.eulerHomogOp_iterate_succ', Nat.succ_sub_succ_eq_sub]
    refine ih (contDiffOn_eulerHomogOp ?_) (by omega)
    simpa [Nat.cast_succ] using hf

/-- If `f : ℝ → E` is `C^r` on `(0, ∞)`, then `y ↦ f (Real.exp y)` is `C^r` on `ℝ`. -/
theorem contDiff_comp_exp_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : WithTop ℕ∞} {f : ℝ → E} (hf : ContDiffOn ℝ r f (Set.Ioi 0)) :
    ContDiff ℝ r (fun y ↦ f (Real.exp y)) :=
  contDiffOn_univ.mp <|
    hf.comp Real.contDiff_exp.contDiffOn (fun y _ ↦ Real.exp_pos y)

/-- If `f : ℝ → E` is `C^r` on `(0, ∞)` and `t ≤ r`, then the `t`-th iterated derivative of
`y ↦ f (Real.exp y)` at `s` equals `(MeasureTheory.eulerHomogOp^[t] f) (Real.exp s)`. -/
theorem iteratedDeriv_comp_exp_eq_eulerHomogOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r t : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ r f (Set.Ioi 0)) (ht : t ≤ r) (s : ℝ) :
    iteratedDeriv t (fun y ↦ f (Real.exp y)) s =
      (MeasureTheory.eulerHomogOp^[t] f) (Real.exp s) := by
  induction t generalizing r f s with
  | zero => simp
  | succ t ih =>
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    have hf1 : ContDiffOn ℝ ((r' : WithTop ℕ∞) + 1) f (Set.Ioi 0) := by
      simpa [Nat.cast_succ] using hf
    have hf_diff : DifferentiableOn ℝ f (Set.Ioi 0) :=
      hf1.differentiableOn (by simp)
    have hderiv : deriv (fun y ↦ f (Real.exp y)) =
        fun y ↦ MeasureTheory.eulerHomogOp f (Real.exp y) := by
      ext y
      have hy : DifferentiableAt ℝ f (Real.exp y) :=
        (hf_diff _ (Real.exp_pos y)).differentiableAt (isOpen_Ioi.mem_nhds (Real.exp_pos y))
      change deriv (f ∘ Real.exp) y = MeasureTheory.eulerHomogOp f (Real.exp y)
      rw [(hy.hasDerivAt.scomp y (Real.hasDerivAt_exp y)).deriv,
        MeasureTheory.eulerHomogOp_apply]
    rw [iteratedDeriv_succ', hderiv, MeasureTheory.eulerHomogOp_iterate_succ']
    exact ih (contDiffOn_eulerHomogOp hf1) (by omega) s

/-! ### Mellin--Taylor polynomial and remainder definitions -/

/-- The order-`r` Mellin--Taylor polynomial of `f : ℝ → ℝ` centered at `x` and evaluated at `u`,
defined via iterates of `MeasureTheory.eulerHomogOp`. -/
noncomputable def mellinTaylorPoly (f : ℝ → ℝ) (r : ℕ) (x u : ℝ) : ℝ :=
  ∑ t ∈ Finset.range (r + 1),
    (MeasureTheory.eulerHomogOp^[t] f) x / (t ! : ℝ) * (Real.log u - Real.log x) ^ t

/-- Function-level unfolding equation for `mellinTaylorPoly`. -/
theorem mellinTaylorPoly_def (f : ℝ → ℝ) (r : ℕ) (x : ℝ) :
    mellinTaylorPoly f r x = fun u ↦
      ∑ t ∈ Finset.range (r + 1),
        (MeasureTheory.eulerHomogOp^[t] f) x / (t ! : ℝ) * (Real.log u - Real.log x) ^ t := by
  rfl

/-- Pointwise evaluation of `mellinTaylorPoly`. -/
@[simp, grind =]
theorem mellinTaylorPoly_apply (f : ℝ → ℝ) (r : ℕ) (x u : ℝ) :
    mellinTaylorPoly f r x u =
      ∑ t ∈ Finset.range (r + 1),
        (MeasureTheory.eulerHomogOp^[t] f) x / (t ! : ℝ) * (Real.log u - Real.log x) ^ t := by
  rfl

/-- The order-`0` Mellin--Taylor polynomial centered at `x` is the constant `f x`. -/
theorem mellinTaylorPoly_zero (f : ℝ → ℝ) (x u : ℝ) :
    mellinTaylorPoly f 0 x u = f x := by
  simp

/-- Recursive step for `mellinTaylorPoly` when incrementing the order from `r` to `r + 1`. -/
theorem mellinTaylorPoly_succ (f : ℝ → ℝ) (r : ℕ) (x u : ℝ) :
    mellinTaylorPoly f (r + 1) x u = mellinTaylorPoly f r x u +
      (MeasureTheory.eulerHomogOp^[r + 1] f) x / ((r + 1)! : ℝ) *
        (Real.log u - Real.log x) ^ (r + 1) := by
  simp only [mellinTaylorPoly_apply, Finset.sum_range_succ]

/-- Evaluating the Mellin--Taylor polynomial at its center `u = x` returns `f x`. -/
theorem mellinTaylorPoly_self (f : ℝ → ℝ) (r : ℕ) (x : ℝ) :
    mellinTaylorPoly f r x x = f x := by
  induction r with
  | zero => exact mellinTaylorPoly_zero f x x
  | succ r ih => rw [mellinTaylorPoly_succ, ih]; simp

/-- The order-`r` Mellin--Taylor remainder `f u - mellinTaylorPoly f r x u` at `u` with center
`x`. -/
noncomputable def mellinTaylorRemainder (f : ℝ → ℝ) (r : ℕ) (u x : ℝ) : ℝ :=
  f u - mellinTaylorPoly f r x u

/-- Function-level unfolding equation for `mellinTaylorRemainder`. -/
theorem mellinTaylorRemainder_def (f : ℝ → ℝ) (r : ℕ) :
    mellinTaylorRemainder f r = fun u x ↦ f u - mellinTaylorPoly f r x u := by
  rfl

/-- Pointwise evaluation of `mellinTaylorRemainder`. -/
@[simp, grind =]
theorem mellinTaylorRemainder_apply (f : ℝ → ℝ) (r : ℕ) (u x : ℝ) :
    mellinTaylorRemainder f r u x = f u - mellinTaylorPoly f r x u := by
  rfl

/-- Evaluating the Mellin--Taylor remainder at `u = x` yields `0`. -/
theorem mellinTaylorRemainder_self (f : ℝ → ℝ) (r : ℕ) (x : ℝ) :
    mellinTaylorRemainder f r x x = 0 := by
  rw [mellinTaylorRemainder_apply, mellinTaylorPoly_self, sub_self]

/-- Decomposition of `f u` into its order-`r` Mellin--Taylor polynomial at `x` and remainder. -/
theorem eq_mellinTaylorPoly_add_remainder (f : ℝ → ℝ) (r : ℕ) (u x : ℝ) :
    f u = mellinTaylorPoly f r x u + mellinTaylorRemainder f r u x := by
  rw [mellinTaylorRemainder_apply, add_sub_cancel]

/-! ### Mellin--Taylor Lagrange remainder theorem and logarithmic bounds -/

/-- Any point `ϑ ∈ Set.uIcc x u` with `0 < x` and `0 < u` is strictly positive. -/
theorem pos_of_mem_uIcc {ϑ x u : ℝ} (hϑ : ϑ ∈ Set.uIcc x u) (hx : 0 < x) (hu : 0 < u) :
    0 < ϑ :=
  (lt_min hx hu).trans_le hϑ.1

/-- If `ϑ ∈ Set.uIcc x u` with `0 < x` and `0 < u`, then `0 < ϑ` and
`|Real.log ϑ - Real.log x| ≤ |Real.log u - Real.log x|`. -/
theorem abs_log_sub_le_of_mem_uIcc {ϑ x u : ℝ} (hϑ : ϑ ∈ Set.uIcc x u)
    (hx : 0 < x) (hu : 0 < u) :
    0 < ϑ ∧ |Real.log ϑ - Real.log x| ≤ |Real.log u - Real.log x| := by
  have hϑpos : 0 < ϑ := pos_of_mem_uIcc hϑ hx hu
  refine ⟨hϑpos, ?_⟩
  rcases le_total x u with hxu | hux
  · rw [Set.uIcc_of_le hxu] at hϑ
    have h1 : Real.log x ≤ Real.log ϑ := Real.log_le_log hx hϑ.1
    have h2 : Real.log ϑ ≤ Real.log u := Real.log_le_log hϑpos hϑ.2
    rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    exact sub_le_sub_right h2 _
  · rw [Set.uIcc_of_ge hux] at hϑ
    have h1 : Real.log u ≤ Real.log ϑ := Real.log_le_log hu hϑ.1
    have h2 : Real.log ϑ ≤ Real.log x := Real.log_le_log hϑpos hϑ.2
    rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]
    linarith

/-- **Mellin--Taylor theorem with strict open-interval Lagrange remainder**: for `0 < r`,
`f : ℝ → ℝ` of class `C^r` on `(0, ∞)`, and distinct positive points `x, u > 0`, there exists
`ϑ ∈ Set.Ioo (min x u) (max x u)` with `0 < ϑ` such that
`mellinTaylorRemainder f r u x = ((MeasureTheory.eulerHomogOp^[r] f) ϑ -
  (MeasureTheory.eulerHomogOp^[r] f) x) / (r ! : ℝ) * (Real.log u - Real.log x) ^ r`. -/
theorem exists_mem_uIoo_mellinTaylorRemainder_eq {r : ℕ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Ioi 0)) {x u : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hux : u ≠ x) :
    ∃ ϑ ∈ Set.Ioo (min x u) (max x u), 0 < ϑ ∧
      mellinTaylorRemainder f r u x =
        ((MeasureTheory.eulerHomogOp^[r] f) ϑ - (MeasureTheory.eulerHomogOp^[r] f) x) /
          (r ! : ℝ) * (Real.log u - Real.log x) ^ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let F : ℝ → ℝ := fun y ↦ f (Real.exp y)
  have hF : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) F := contDiff_comp_exp_of_contDiffOn hf
  have hF_on : ContDiffOn ℝ (m + 1) F (Set.uIcc (Real.log x) (Real.log u)) := by
    simpa [Nat.cast_succ] using hF.contDiffOn
  have hlog_ne : Real.log x ≠ Real.log u := by
    intro h
    apply hux
    rw [← Real.exp_log hx, ← Real.exp_log hu, h]
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := m) hlog_ne hF_on
  refine ⟨Real.exp ξ, ?_, Real.exp_pos ξ, ?_⟩
  · have hmin : Real.exp (min (Real.log x) (Real.log u)) = min x u := by
      rw [Real.exp_monotone.map_min, Real.exp_log hx, Real.exp_log hu]
    have hmax : Real.exp (max (Real.log x) (Real.log u)) = max x u := by
      rw [Real.exp_monotone.map_max, Real.exp_log hx, Real.exp_log hu]
    exact ⟨hmin ▸ Real.exp_lt_exp.mpr hξ.1, hmax ▸ Real.exp_lt_exp.mpr hξ.2⟩
  · have hpoly :
        taylorWithinEval F m (Set.uIcc (Real.log x) (Real.log u)) (Real.log x) (Real.log u) =
          mellinTaylorPoly f m x u := by
      rw [taylor_within_apply, mellinTaylorPoly_apply]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htm : t ≤ m + 1 := by
        rw [Finset.mem_range] at ht
        omega
      have hF_at : ContDiffAt ℝ t F (Real.log x) :=
        (hF.of_le (by exact_mod_cast htm)).contDiffAt
      have h_id := iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hlog_ne)
        hF_at Set.left_mem_uIcc
      have h_euler := iteratedDeriv_comp_exp_eq_eulerHomogOp hf htm (Real.log x)
      rw [smul_eq_mul, h_id, h_euler, Real.exp_log hx]
      ring
    have hFu : F (Real.log u) = f u := by
      dsimp only [F]
      rw [Real.exp_log hu]
    have hF_succ : iteratedDeriv (m + 1) F ξ =
        (MeasureTheory.eulerHomogOp^[m + 1] f) (Real.exp ξ) :=
      iteratedDeriv_comp_exp_eq_eulerHomogOp hf le_rfl ξ
    rw [hFu, hpoly, hF_succ] at hrem
    rw [mellinTaylorRemainder_apply, mellinTaylorPoly_succ, sub_add_eq_sub_sub, hrem]
    simp only [Nat.succ_eq_add_one]
    ring

/-- **Mellin--Taylor theorem with Lagrange remainder**: for `r : ℕ`, `f : ℝ → ℝ` of class `C^r` on
`(0, ∞)`, and `0 < x`, `0 < u`, there exists `ϑ ∈ Set.uIcc x u` with `0 < ϑ` such that
`mellinTaylorRemainder f r u x = ((MeasureTheory.eulerHomogOp^[r] f) ϑ -
  (MeasureTheory.eulerHomogOp^[r] f) x) / (r ! : ℝ) * (Real.log u - Real.log x) ^ r`. -/
theorem exists_between_mellinTaylorRemainder_eq {r : ℕ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ r f (Set.Ioi 0)) {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    ∃ ϑ ∈ Set.uIcc x u, 0 < ϑ ∧
      mellinTaylorRemainder f r u x =
        ((MeasureTheory.eulerHomogOp^[r] f) ϑ - (MeasureTheory.eulerHomogOp^[r] f) x) /
          (r ! : ℝ) * (Real.log u - Real.log x) ^ r := by
  rcases r with _ | m
  · refine ⟨u, Set.right_mem_uIcc, hu, ?_⟩
    simp [mellinTaylorRemainder_apply]
  · rcases eq_or_ne u x with rfl | hux
    · refine ⟨u, Set.left_mem_uIcc, hu, ?_⟩
      rw [mellinTaylorRemainder_self, sub_self, zero_div, zero_mul]
    · obtain ⟨ϑ, hϑ, hϑpos, heq⟩ :=
        exists_mem_uIoo_mellinTaylorRemainder_eq (Nat.succ_pos m) hf hx hu hux
      exact ⟨ϑ, Set.Ioo_subset_Icc_self hϑ, hϑpos, heq⟩

end Papers.arxiv_2409_14884
