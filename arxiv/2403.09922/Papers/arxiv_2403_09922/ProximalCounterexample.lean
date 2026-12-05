module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
   B. S. Mordukhovich, P. R. Silva Filho, "A Refined Proximal Algorithm for Nonconvex
   Multiobjective Optimization in Hilbert Spaces", arXiv:2403.09922,
   https://arxiv.org/abs/2403.09922. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2403.09922/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2403_09922.ProximalSubproblem

/-!
# Counterexample to Unconditional Infinite-Dimensional Proximal Solvability on `ℓ²(ℕ, ℝ)`

Explicit `ℓ²(ℕ, ℝ)` counterexample refuting unconditional infinite-dimensional well-definedness of
the vectorial proximal subproblem in G. C. Bento, J. X. Cruz Neto, J. O. Lopes,
B. S. Mordukhovich, and P. R. Silva Filho, *A Refined Proximal Algorithm for Nonconvex
Multiobjective Optimization in Hilbert Spaces*, `arXiv:2403.09922v1`
(https://arxiv.org/abs/2403.09922; CC0 1.0 Public Domain Dedication,
https://creativecommons.org/publicdomain/zero/1.0/), Sections 3.1 and 4 (`main.tex` lines 377–390,
472–478).

For any `[NeZero m]`, `F := proximalCounterexampleObj m` is globally `10`-Lipschitz, satisfies
`0 < F x i` everywhere, and satisfies `ℝ^m_+`-completeness (`IsParetoCompleteOn Set.univ F 0`), yet
at `x0 = 0`, `lam = 2 * Real.sqrt m > 0`, and unit vector `eps = proximalCounterexampleEps m`, the
proximal image `F_0(Ω_0)` fails to be closed (`(fun _ ↦ 2)` lies in its closure without being
attained) and `weakParetoSet Ω_0 F_0 = ∅`.

## Main declarations (`namespace Papers.«arxiv-2403.09922»`)

- **Counterexample data and basic bounds**: `proximalCounterexampleScalar`,
  `proximalCounterexampleScalar_def`, `proximalCounterexampleObj`, `proximalCounterexampleObj_def`,
  `proximalCounterexampleObj_apply`, `proximalCounterexampleEps`, `proximalCounterexampleEps_def`,
  `proximalCounterexampleEps_apply`, `lipschitzWith_proximalCounterexampleScalar`,
  `lipschitzWith_proximalCounterexampleObj`, `half_le_proximalCounterexampleScalar`,
  `proximalCounterexampleScalar_le_three`, `proximalCounterexampleObj_pos`,
  `proximalCounterexampleScalar_zero`, `proximalCounterexampleEps_pos`,
  `norm_proximalCounterexampleEps`, `euclidean_norm_proximalCounterexampleEps`.
- **Completeness, non-closedness, and emptiness of weak Pareto set**:
  `isParetoCompleteOn_proximalCounterexampleObj`, `improveSet_proximalCounterexampleObj_zero`,
  `not_isClosed_image_proximalObj_proximalCounterexampleObj`,
  `weakParetoSet_proximalObj_proximalCounterexampleObj_eq_empty`,
  `not_exists_isWeaklyEfficient_proximalObj_proximalCounterexampleObj`,
  `proximalSubproblem_l2_counterexample`.

## Source correspondence

- `main.tex` lines 377–390, 472–478 (Proposition 2): `proximalCounterexampleScalar`,
  `proximalCounterexampleObj`, `proximalCounterexampleEps`,
  `isParetoCompleteOn_proximalCounterexampleObj`,
  `not_isClosed_image_proximalObj_proximalCounterexampleObj`,
  `weakParetoSet_proximalObj_proximalCounterexampleObj_eq_empty`,
  `proximalSubproblem_l2_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2403_09922

open Bornology Filter Function Metric Set Topology Multiobjective
open scoped ENNReal InnerProductSpace NNReal

/-! ### Counterexample to unconditional infinite-dimensional solvability on `ℓ²(ℕ, ℝ)` -/

section CounterexampleL2

private abbrev l2Nat : Type := lp (fun _ : ℕ ↦ ℝ) 2
private noncomputable abbrev eNat (k : ℕ) : l2Nat := lp.single 2 k (1 : ℝ)
private noncomputable def ceBump (z x : l2Nat) : ℝ := max 0 (1 / 4 - ‖x - z‖)
private noncomputable def ceAnchor : l2Nat := (10 : ℝ) • eNat 0
private noncomputable def ceWeight (n : ℕ) : ℝ := 8 - 2 / ((n : ℝ) + 1)

/-- Globally `10`-Lipschitz positive scalar objective on `ℓ²(ℕ, ℝ)` built from disjoint metric
bumps at `(10 : ℝ) • lp.single 2 0 1` and `lp.single 2 (n + 1) 1` (`n : ℕ`). -/
noncomputable def proximalCounterexampleScalar (x : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  3 - max (10 * max 0 (1 / 4 - ‖x - (10 : ℝ) • lp.single 2 0 (1 : ℝ)‖))
    (⨆ n : ℕ, (8 - 2 / ((n : ℝ) + 1)) * max 0 (1 / 4 - ‖x - lp.single 2 (n + 1) (1 : ℝ)‖))
theorem proximalCounterexampleScalar_def (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    proximalCounterexampleScalar x =
      3 - max (10 * max 0 (1 / 4 - ‖x - (10 : ℝ) • lp.single 2 0 (1 : ℝ)‖))
        (⨆ n : ℕ, (8 - 2 / ((n : ℝ) + 1)) *
          max 0 (1 / 4 - ‖x - lp.single 2 (n + 1) (1 : ℝ)‖)) := rfl
private lemma scalar_eq_ce (x : l2Nat) : proximalCounterexampleScalar x =
    3 - max (10 * ceBump ceAnchor x) (⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) x) := rfl

/-- Multiobjective `Fin m`-valued counterexample map `fun x _ ↦ proximalCounterexampleScalar x`. -/
noncomputable def proximalCounterexampleObj (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (_ : Fin m) : ℝ :=
  proximalCounterexampleScalar x
theorem proximalCounterexampleObj_def (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : Fin m) :
    proximalCounterexampleObj m x i = proximalCounterexampleScalar x := rfl
@[simp, grind =]
theorem proximalCounterexampleObj_apply (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : Fin m) :
    proximalCounterexampleObj m x i = proximalCounterexampleScalar x := rfl

/-- Unit-Euclidean-norm direction vector `fun _ : Fin m ↦ 1 / Real.sqrt m`. -/
noncomputable def proximalCounterexampleEps (m : ℕ) (_ : Fin m) : ℝ := 1 / Real.sqrt m
theorem proximalCounterexampleEps_def (m : ℕ) (i : Fin m) :
    proximalCounterexampleEps m i = 1 / Real.sqrt m := rfl
@[simp, grind =]
theorem proximalCounterexampleEps_apply (m : ℕ) (i : Fin m) :
    proximalCounterexampleEps m i = 1 / Real.sqrt m := rfl

private lemma bump_nonneg (z x : l2Nat) : 0 ≤ ceBump z x := le_max_left 0 _
private lemma bump_le_quarter (z x : l2Nat) : ceBump z x ≤ 1 / 4 :=
  max_le (by norm_num) (by linarith [norm_nonneg (x - z)])
private lemma bump_self (z : l2Nat) : ceBump z z = 1 / 4 := by
  dsimp [ceBump]; rw [sub_self, norm_zero, sub_zero]; norm_num
private lemma bump_eq_zero_of_quarter_le {z x : l2Nat} (h : 1 / 4 ≤ ‖x - z‖) : ceBump z x = 0 :=
  max_eq_left (by linarith)
private lemma bump_eq_of_lt_quarter {z x : l2Nat} (h : ‖x - z‖ < 1 / 4) :
    ceBump z x = 1 / 4 - ‖x - z‖ := max_eq_right (by linarith)

private lemma bump_sub_le_dist (z x y : l2Nat) : ceBump z x - ceBump z y ≤ dist x y := by
  have hnorm : ‖y - z‖ - ‖x - z‖ ≤ dist x y := by
    rw [dist_eq_norm]; have h := norm_sub_norm_le (y - z) (x - z)
    have heq : y - z - (x - z) = -(x - y) := by abel
    rwa [heq, norm_neg] at h
  have hy : 1 / 4 - ‖y - z‖ ≤ ceBump z y := le_max_right _ _
  have hmax : ceBump z x ≤ ceBump z y + dist x y :=
    max_le (add_nonneg (bump_nonneg z y) dist_nonneg) (by linarith)
  linarith
private lemma weight_bounds (n : ℕ) : 6 ≤ ceWeight n ∧ ceWeight n < 8 := by
  dsimp [ceWeight]; have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by linarith [(div_le_iff₀ hn0).mpr (by linarith : (2 : ℝ) ≤ 2 * (n + 1))],
    by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hn0]⟩
private lemma weight_strictMono (n : ℕ) : ceWeight n < ceWeight (n + 1) := by
  dsimp [ceWeight]; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiv : 2 / ((↑(n + 1) : ℝ) + 1) < 2 / ((n : ℝ) + 1) := by
    push_cast; exact div_lt_div_of_pos_left (by norm_num) hn1 (by linarith)
  linarith
private lemma bddAbove_weighted_bumps (x : l2Nat) :
    BddAbove (range fun n : ℕ ↦ ceWeight n * ceBump (eNat (n + 1)) x) :=
  ⟨2, by rintro _ ⟨n, rfl⟩; nlinarith [(weight_bounds n).1, (weight_bounds n).2.le,
    bump_le_quarter (eNat (n + 1)) x, bump_nonneg (eNat (n + 1)) x]⟩
private lemma iSup_weighted_bumps_nonneg (x : l2Nat) :
    0 ≤ ⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) x :=
  le_ciSup_of_le (bddAbove_weighted_bumps x) 0
    (mul_nonneg (by linarith [(weight_bounds 0).1]) (bump_nonneg _ _))
private lemma iSup_weighted_bumps_le_two (x : l2Nat) :
    (⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) x) ≤ 2 :=
  ciSup_le fun n ↦ by
    nlinarith [(weight_bounds n).2.le, bump_le_quarter (eNat (n + 1)) x,
      bump_nonneg (eNat (n + 1)) x]

/-- `proximalCounterexampleScalar` is globally `10`-Lipschitz on `ℓ²(ℕ, ℝ)`. -/
theorem lipschitzWith_proximalCounterexampleScalar :
    LipschitzWith 10 proximalCounterexampleScalar := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  set M : l2Nat → ℝ := fun z ↦
    max (10 * ceBump ceAnchor z) (⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) z)
  have hM_step (u v : l2Nat) : M u ≤ M v + 10 * dist u v := by
    refine max_le ?_ (ciSup_le fun n ↦ ?_)
    · linarith [bump_sub_le_dist ceAnchor u v, le_max_left (10 * ceBump ceAnchor v)
        (⨆ k : ℕ, ceWeight k * ceBump (eNat (k + 1)) v)]
    · have hv_sup : ceWeight n * ceBump (eNat (n + 1)) v ≤ M v :=
        (le_ciSup (bddAbove_weighted_bumps v) n).trans (le_max_right _ _)
      nlinarith [bump_sub_le_dist (eNat (n + 1)) u v, (weight_bounds n).1, (weight_bounds n).2,
        dist_nonneg (x := u) (y := v)]
  have hxy := hM_step x y; have hyx := hM_step y x; rw [dist_comm y x] at hyx
  rw [Real.dist_eq, scalar_eq_ce, scalar_eq_ce, abs_sub_le_iff]
  change 3 - M x - (3 - M y) ≤ (10 : ℝ≥0) * dist x y ∧
    3 - M y - (3 - M x) ≤ (10 : ℝ≥0) * dist x y
  push_cast; exact ⟨by linarith, by linarith⟩

/-- Every coordinate of `proximalCounterexampleObj m` is globally `10`-Lipschitz on `ℓ²(ℕ, ℝ)`. -/
theorem lipschitzWith_proximalCounterexampleObj (m : ℕ) (i : Fin m) :
    LipschitzWith 10 (fun x ↦ proximalCounterexampleObj m x i) :=
  lipschitzWith_proximalCounterexampleScalar

/-- Uniform positive lower bound `1 / 2 ≤ proximalCounterexampleScalar x`. -/
theorem half_le_proximalCounterexampleScalar (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    1 / 2 ≤ proximalCounterexampleScalar x := by
  rw [scalar_eq_ce]
  have hmax : max (10 * ceBump ceAnchor x)
      (⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) x) ≤ 5 / 2 :=
    max_le (by linarith [bump_le_quarter ceAnchor x])
      ((iSup_weighted_bumps_le_two x).trans (by norm_num))
  linarith

/-- Upper bound `proximalCounterexampleScalar x ≤ 3`. -/
theorem proximalCounterexampleScalar_le_three (x : lp (fun _ : ℕ ↦ ℝ) 2) :
    proximalCounterexampleScalar x ≤ 3 := by
  rw [scalar_eq_ce]
  have h0 : 0 ≤ 10 * ceBump ceAnchor x := mul_nonneg (by norm_num) (bump_nonneg _ _)
  have hmax : 0 ≤ max (10 * ceBump ceAnchor x)
      (⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) x) :=
    h0.trans (le_max_left _ _)
  linarith

/-- Strict coordinatewise positivity `0 < proximalCounterexampleObj m x i`. -/
theorem proximalCounterexampleObj_pos (m : ℕ) (x : lp (fun _ : ℕ ↦ ℝ) 2) (i : Fin m) :
    0 < proximalCounterexampleObj m x i := by
  rw [proximalCounterexampleObj_apply]; linarith [half_le_proximalCounterexampleScalar x]

private lemma norm_eNat (k : ℕ) : ‖eNat k‖ = 1 := by
  simp only [eNat, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
private lemma norm_anchor_eq_ten : ‖ceAnchor‖ = 10 := by
  dsimp [ceAnchor]; rw [norm_smul, norm_eNat]; norm_num
private lemma apply_le_norm (v : l2Nat) (k : ℕ) : v k ≤ ‖v‖ := by
  refine (le_abs_self _).trans ?_
  simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) v k

private lemma ten_le_norm_anchor_sub_single (n : ℕ) : 10 ≤ ‖ceAnchor - eNat (n + 1)‖ := by
  have h := apply_le_norm (ceAnchor - eNat (n + 1)) 0
  simpa only [ceAnchor, eNat, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lp.coeFn_single, Pi.single_eq_same,
    Pi.single_eq_of_ne (Nat.zero_ne_add_one n), mul_one, sub_zero] using h
private lemma one_le_norm_single_sub_single {i j : ℕ} (hij : i ≠ j) : 1 ≤ ‖eNat i - eNat j‖ := by
  have h := apply_le_norm (eNat i - eNat j) i
  simpa only [eNat, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_single, Pi.single_eq_same,
    Pi.single_eq_of_ne hij, sub_zero] using h
private lemma scalar_anchor_eq_half : proximalCounterexampleScalar ceAnchor = 1 / 2 := by
  rw [scalar_eq_ce, bump_self]
  have hsup0 : (⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) ceAnchor) = 0 :=
    le_antisymm (ciSup_le fun n ↦ by
      rw [bump_eq_zero_of_quarter_le (by linarith [ten_le_norm_anchor_sub_single n]), mul_zero])
      (iSup_weighted_bumps_nonneg _)
  rw [hsup0]; norm_num

/-- `proximalCounterexampleObj m` satisfies `IsParetoCompleteOn Set.univ · 0` on `ℓ²(ℕ, ℝ)`. -/
theorem isParetoCompleteOn_proximalCounterexampleObj (m : ℕ) :
    IsParetoCompleteOn Set.univ (proximalCounterexampleObj m) 0 :=
  isParetoCompleteOn_of_exists_le 0 (mem_univ ceAnchor) fun x _ _ ↦ by
    rw [proximalCounterexampleObj_apply, proximalCounterexampleObj_apply, scalar_anchor_eq_half]
    exact half_le_proximalCounterexampleScalar x

/-- At `x = 0`, all metric bumps vanish and `proximalCounterexampleScalar 0 = 3`. -/
theorem proximalCounterexampleScalar_zero : proximalCounterexampleScalar 0 = 3 := by
  rw [scalar_eq_ce]
  have hb0 : ceBump ceAnchor 0 = 0 := by
    apply bump_eq_zero_of_quarter_le; rw [zero_sub, norm_neg, norm_anchor_eq_ten]; norm_num
  have hsup0 : (⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) 0) = 0 :=
    le_antisymm (ciSup_le fun n ↦ by
      rw [bump_eq_zero_of_quarter_le (by rw [zero_sub, norm_neg, norm_eNat]; norm_num), mul_zero])
      (iSup_weighted_bumps_nonneg 0)
  rw [hb0, hsup0]; norm_num

/-- `improveSet Set.univ (proximalCounterexampleObj m) 0 = Set.univ`. -/
theorem improveSet_proximalCounterexampleObj_zero (m : ℕ) :
    improveSet Set.univ (proximalCounterexampleObj m) 0 = Set.univ := by
  ext x; simp only [mem_improveSet_iff, mem_univ, true_and, iff_true, Pi.le_def,
    proximalCounterexampleObj_apply]
  intro _; rw [proximalCounterexampleScalar_zero]; exact proximalCounterexampleScalar_le_three x

/-- Every coordinate of `proximalCounterexampleEps m` (`[NeZero m]`) is strictly positive. -/
theorem proximalCounterexampleEps_pos (m : ℕ) [NeZero m] (i : Fin m) :
    0 < proximalCounterexampleEps m i := by
  rw [proximalCounterexampleEps_apply]
  have : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m); positivity

/-- `Real.sqrt (∑ i : Fin m, (proximalCounterexampleEps m i) ^ 2) = 1` for `[NeZero m]`. -/
theorem norm_proximalCounterexampleEps (m : ℕ) [NeZero m] :
    Real.sqrt (∑ i : Fin m, (proximalCounterexampleEps m i) ^ 2) = 1 := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  simp only [proximalCounterexampleEps_apply, div_pow, one_pow, Real.sq_sqrt hm.le,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div_cancel hm.ne',
    Real.sqrt_one]

/-- In `EuclideanSpace ℝ (Fin m)` (`[NeZero m]`), `proximalCounterexampleEps m` has norm `1`. -/
theorem euclidean_norm_proximalCounterexampleEps (m : ℕ) [NeZero m] :
    ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (proximalCounterexampleEps m)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ i : Fin m, ‖proximalCounterexampleEps m i‖ ^ 2) = 1
  simpa only [Real.norm_eq_abs, sq_abs] using norm_proximalCounterexampleEps m

private lemma proximalObj_counterexample_eq (m : ℕ) [NeZero m] (x : l2Nat) (i : Fin m) :
    proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m)
      (proximalCounterexampleEps m) x i = proximalCounterexampleScalar x + ‖x‖ ^ 2 := by
  have hne : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos m))).ne'
  rw [proximalObj_apply, proximalCounterexampleObj_apply, proximalCounterexampleEps_apply, sub_zero]
  field_simp

private lemma scalar_eq_on_ball_single {x : l2Nat} {n : ℕ} (hx : ‖x - eNat (n + 1)‖ < 1 / 4) :
    proximalCounterexampleScalar x = 3 - ceWeight n * (1 / 4 - ‖x - eNat (n + 1)‖) := by
  rw [scalar_eq_ce]
  have hb_anc : ceBump ceAnchor x = 0 := by
    apply bump_eq_zero_of_quarter_le
    have htri := norm_sub_le (ceAnchor - x) (eNat (n + 1) - x)
    have heq : ceAnchor - x - (eNat (n + 1) - x) = ceAnchor - eNat (n + 1) := by abel
    rw [heq, norm_sub_rev ceAnchor x, norm_sub_rev (eNat (n + 1)) x] at htri
    linarith [ten_le_norm_anchor_sub_single n]
  have hnn : 0 ≤ ceWeight n * (1 / 4 - ‖x - eNat (n + 1)‖) :=
    mul_nonneg (by linarith [(weight_bounds n).1]) (by linarith)
  have hsup : (⨆ k : ℕ, ceWeight k * ceBump (eNat (k + 1)) x) =
      ceWeight n * (1 / 4 - ‖x - eNat (n + 1)‖) := by
    apply le_antisymm (ciSup_le fun k ↦ ?_)
    · rw [← bump_eq_of_lt_quarter hx]; exact le_ciSup (bddAbove_weighted_bumps x) n
    · by_cases hkn : k = n
      · subst hkn; rw [bump_eq_of_lt_quarter hx]
      · have hk1 : k + 1 ≠ n + 1 := by omega
        have htri := norm_sub_le (eNat (k + 1) - x) (eNat (n + 1) - x)
        have heq : eNat (k + 1) - x - (eNat (n + 1) - x) = eNat (k + 1) - eNat (n + 1) := by abel
        rw [heq, norm_sub_rev (eNat (k + 1)) x, norm_sub_rev (eNat (n + 1)) x] at htri
        rw [bump_eq_zero_of_quarter_le (by linarith [one_le_norm_single_sub_single hk1]), mul_zero]
        exact hnn
  rw [hb_anc, mul_zero, hsup, max_eq_right hnn]

private lemma scalar_single_succ (n : ℕ) :
    proximalCounterexampleScalar (eNat (n + 1)) = 1 + 1 / (2 * ((n : ℝ) + 1)) := by
  have hlt : ‖eNat (n + 1) - eNat (n + 1)‖ < 1 / 4 := by rw [sub_self, norm_zero]; norm_num
  rw [scalar_eq_on_ball_single hlt, sub_self, norm_zero]; dsimp [ceWeight]
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

private lemma three_le_scalar_add_norm_sq_outside {x : l2Nat}
    (hx : ∀ n : ℕ, 1 / 4 ≤ ‖x - eNat (n + 1)‖) :
    3 ≤ proximalCounterexampleScalar x + ‖x‖ ^ 2 := by
  by_cases hanc : ‖x - ceAnchor‖ < 1 / 4
  · have htri := norm_add_le x (ceAnchor - x)
    rw [add_sub_cancel, norm_anchor_eq_ten, norm_sub_rev] at htri
    have hx_norm : 39 / 4 < ‖x‖ := by linarith
    nlinarith [half_le_proximalCounterexampleScalar x]
  · rw [scalar_eq_ce, bump_eq_zero_of_quarter_le (le_of_not_gt hanc), mul_zero]
    have hsup0 : (⨆ n : ℕ, ceWeight n * ceBump (eNat (n + 1)) x) = 0 :=
      le_antisymm (ciSup_le fun n ↦ by rw [bump_eq_zero_of_quarter_le (hx n), mul_zero])
        (iSup_weighted_bumps_nonneg x)
    rw [hsup0, max_self, sub_zero]; nlinarith [sq_nonneg ‖x‖]

private lemma two_lt_scalar_add_norm_sq (x : l2Nat) :
    2 < proximalCounterexampleScalar x + ‖x‖ ^ 2 := by
  by_cases hex : ∃ n : ℕ, ‖x - eNat (n + 1)‖ < 1 / 4
  · obtain ⟨n, hn⟩ := hex; set t : ℝ := ‖x - eNat (n + 1)‖
    have htri := norm_add_le x (eNat (n + 1) - x)
    rw [add_sub_cancel, norm_eNat, norm_sub_rev] at htri
    have hx_sq : (1 - t) ^ 2 ≤ ‖x‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith [hn]) (by dsimp [t]; linarith) 2
    rw [scalar_eq_on_ball_single hn]
    nlinarith [norm_nonneg (x - eNat (n + 1)), (weight_bounds n).2]
  · push Not at hex; linarith [three_le_scalar_add_norm_sq_outside hex]

private lemma exists_strictly_smaller_scalar_add_norm_sq (x : l2Nat) :
    ∃ y : l2Nat, proximalCounterexampleScalar y + ‖y‖ ^ 2 <
      proximalCounterexampleScalar x + ‖x‖ ^ 2 := by
  by_cases hex : ∃ n : ℕ, ‖x - eNat (n + 1)‖ < 1 / 4
  · obtain ⟨n, hn⟩ := hex
    let s : ℝ := x (n + 2) - x (n + 1)
    let y : l2Nat := x + s • (eNat (n + 1) - eNat (n + 2))
    have h21 : n + 2 ≠ n + 1 := by omega
    have hin_x (k : ℕ) : ⟪x, eNat k⟫_ℝ = x k := by
      simp only [eNat, lp.inner_single_right, RCLike.inner_apply, conj_trivial, one_mul]
    have hin_ee (k : ℕ) : ⟪eNat k, eNat k⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eNat, one_pow]
    have hin_12 : ⟪eNat (n + 1), eNat (n + 2)⟫_ℝ = 0 := by
      simp only [eNat, lp.inner_single_right, lp.coeFn_single, Pi.single_eq_of_ne h21,
        RCLike.inner_apply, conj_trivial, one_mul]
    have hd_sq : ‖eNat (n + 1) - eNat (n + 2)‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, norm_eNat, norm_eNat, hin_12]; norm_num
    have hy_norm_sq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, inner_sub_right, hin_x, hin_x, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hd_sq]; dsimp [s]; ring
    have hin_y2 : ⟪y, eNat (n + 2)⟫_ℝ = x (n + 1) := by
      simp only [y, inner_add_left, inner_smul_left, inner_sub_left, conj_trivial,
        hin_x, hin_12, hin_ee]; dsimp [s]; ring
    have hy_shift_sq : ‖y - eNat (n + 2)‖ ^ 2 = ‖x - eNat (n + 1)‖ ^ 2 := by
      rw [norm_sub_sq_real y, norm_sub_sq_real x, hy_norm_sq, hin_y2, hin_x,
        norm_eNat, norm_eNat]
    have hy_shift : ‖y - eNat ((n + 1) + 1)‖ = ‖x - eNat (n + 1)‖ := by
      nlinarith [norm_nonneg (y - eNat (n + 2)), norm_nonneg (x - eNat (n + 1))]
    have hy_ball : ‖y - eNat ((n + 1) + 1)‖ < 1 / 4 := by rwa [hy_shift]
    refine ⟨y, ?_⟩
    rw [hy_norm_sq, scalar_eq_on_ball_single hy_ball, scalar_eq_on_ball_single hn, hy_shift]
    nlinarith [weight_strictMono n]
  · push Not at hex; refine ⟨eNat 1, ?_⟩
    have h0 := scalar_single_succ 0; simp only [Nat.zero_add, CharP.cast_eq_zero] at h0
    rw [h0, norm_eNat]; linarith [three_le_scalar_add_norm_sq_outside hex]

/-- **Non-closedness of the proximal image `F_0(Ω_0)` in `ℓ²(ℕ, ℝ)`**: for `[NeZero m]`, the image
of `improveSet Set.univ (proximalCounterexampleObj m) 0` under
`proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m) (proximalCounterexampleEps m)` is
not closed in `Fin m → ℝ`. -/
theorem not_isClosed_image_proximalObj_proximalCounterexampleObj (m : ℕ) [NeZero m] :
    ¬ IsClosed (proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m)
        (proximalCounterexampleEps m) ''
      improveSet Set.univ (proximalCounterexampleObj m) 0) := by
  intro hclosed
  let Φ : l2Nat → Fin m → ℝ :=
    proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m) (proximalCounterexampleEps m)
  have hseq_tendsto :
      Tendsto (fun n : ℕ ↦ Φ (eNat (n + 1))) atTop (𝓝 (fun _ : Fin m ↦ (2 : ℝ))) := by
    rw [tendsto_pi_nhds]; intro i
    have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) + (1 / 2) * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (2 + (1 / 2) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat)
    simp only [mul_zero, add_zero] at h2
    refine h2.congr fun n ↦ ?_
    dsimp only [Φ]; rw [proximalObj_counterexample_eq, scalar_single_succ, norm_eNat]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    field_simp; ring
  have hmem_closure : (fun _ : Fin m ↦ (2 : ℝ)) ∈
      closure (Φ '' improveSet Set.univ (proximalCounterexampleObj m) 0) := by
    refine mem_closure_of_tendsto hseq_tendsto ?_
    rw [improveSet_proximalCounterexampleObj_zero]
    exact Eventually.of_forall fun n ↦ mem_image_of_mem Φ (mem_univ _)
  rw [hclosed.closure_eq] at hmem_closure; obtain ⟨x, -, hx_eq⟩ := hmem_closure
  have hval : Φ x ⟨0, NeZero.pos m⟩ = 2 := congrFun hx_eq ⟨0, NeZero.pos m⟩
  dsimp only [Φ] at hval; rw [proximalObj_counterexample_eq] at hval
  linarith [two_lt_scalar_add_norm_sq x]

/-- **Emptiness of the weak Pareto set of the `ℓ²(ℕ, ℝ)` proximal subproblem** for `[NeZero m]`. -/
theorem weakParetoSet_proximalObj_proximalCounterexampleObj_eq_empty (m : ℕ) [NeZero m] :
    weakParetoSet (improveSet Set.univ (proximalCounterexampleObj m) 0)
      (proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m)
        (proximalCounterexampleEps m)) = ∅ := by
  ext x; simp only [mem_weakParetoSet_iff, mem_empty_iff_false, iff_false]; intro hW
  obtain ⟨y, hy_lt⟩ := exists_strictly_smaller_scalar_add_norm_sq x
  have hy_mem : y ∈ improveSet Set.univ (proximalCounterexampleObj m) 0 := by
    rw [improveSet_proximalCounterexampleObj_zero]; exact mem_univ y
  refine hW.not_stronglyDominates hy_mem fun i ↦ ?_
  rw [proximalObj_counterexample_eq, proximalObj_counterexample_eq]; exact hy_lt

/-- Explicit non-existence of any weak Pareto solution to the `ℓ²(ℕ, ℝ)` proximal subproblem. -/
theorem not_exists_isWeaklyEfficient_proximalObj_proximalCounterexampleObj (m : ℕ) [NeZero m] :
    ¬ ∃ xNext : lp (fun _ : ℕ ↦ ℝ) 2,
      IsWeaklyEfficient (improveSet Set.univ (proximalCounterexampleObj m) 0)
        (proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m)
          (proximalCounterexampleEps m)) xNext := by
  rintro ⟨xNext, hxNext⟩
  have hmem : xNext ∈ weakParetoSet (improveSet Set.univ (proximalCounterexampleObj m) 0)
      (proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m)
        (proximalCounterexampleEps m)) := mem_weakParetoSet_iff.mpr hxNext
  rw [weakParetoSet_proximalObj_proximalCounterexampleObj_eq_empty] at hmem; exact hmem

/-- **Packaged `ℓ²(ℕ, ℝ)` counterexample refuting unconditional infinite-dimensional proximal
subproblem solvability**: for any `[NeZero m]`, `Ω = Set.univ`, `F = proximalCounterexampleObj m`,
`x0 = 0`, `lam = 2 * Real.sqrt m > 0`, and `eps = proximalCounterexampleEps m` satisfy all
hypotheses of Proposition 2 together with `ℝ^m_+`-completeness at `0`, yet `F_0(Ω_0)` is not
closed and `weakParetoSet Ω_0 F_0 = ∅`. -/
theorem proximalSubproblem_l2_counterexample (m : ℕ) [NeZero m] :
    (∀ i : Fin m, LipschitzWith 10 (fun x ↦ proximalCounterexampleObj m x i)) ∧
      (∀ x (i : Fin m), 0 < proximalCounterexampleObj m x i) ∧
      IsParetoCompleteOn Set.univ (proximalCounterexampleObj m) 0 ∧
      (∀ i : Fin m, 0 < proximalCounterexampleEps m i) ∧
      ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (proximalCounterexampleEps m)‖ = 1 ∧
      ¬ IsClosed (proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m)
          (proximalCounterexampleEps m) ''
        improveSet Set.univ (proximalCounterexampleObj m) 0) ∧
      weakParetoSet (improveSet Set.univ (proximalCounterexampleObj m) 0)
        (proximalObj (proximalCounterexampleObj m) 0 (2 * Real.sqrt m)
          (proximalCounterexampleEps m)) = ∅ :=
  ⟨lipschitzWith_proximalCounterexampleObj m,
    proximalCounterexampleObj_pos m, isParetoCompleteOn_proximalCounterexampleObj m,
    proximalCounterexampleEps_pos m, euclidean_norm_proximalCounterexampleEps m,
    not_isClosed_image_proximalObj_proximalCounterexampleObj m,
    weakParetoSet_proximalObj_proximalCounterexampleObj_eq_empty m⟩

end CounterexampleL2

end Papers.arxiv_2403_09922
