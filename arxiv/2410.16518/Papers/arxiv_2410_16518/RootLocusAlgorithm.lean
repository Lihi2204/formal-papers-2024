module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Davide Tebaldi and Roberto Zanasi, "Residues in Partial Fraction Decomposition Applied to Pole
Sensitivity Analysis and Root Locus Construction", arXiv:2410.16518 (v1),
https://arxiv.org/abs/2410.16518 (DOI: 10.1109/LCSYS.2024.3511995). Original paper copyright
(c) 2024 Davide Tebaldi and Roberto Zanasi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_16518.PartialFractions

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stabilized Root Locus Construction Algorithm and Convergence Analysis

This module formalizes Section IV of Tebaldi and Zanasi (`arXiv:2410.16518v1`):

1. **Stabilized difference equation and unstabilized comparison**:
   - `PoleSensitivity.rootLocusStep`: one step of the stabilized root locus update
     `\tilde{p}_j(k_{i+1}) = \tilde{p}_j(k_i) - (N(s)\delta k + \Delta(s, k_i)) /
     \prod_{h \ne j} (s - \tilde{p}_h(k_i))` evaluated at `s = \tilde{p}_j(k_i)`.
   - `PoleSensitivity.rootLocusStepUnstabilized`: the unstabilized update omitting `\Delta(s, k_i)`.
   - `PoleSensitivity.rootLocusIter`: multi-step trajectory `i ↦ \tilde{p}(k_i)` along the uniform
     grid `k_i = k₀ + i * δk`.
2. **Equivalence with Weierstrass–Durand–Kerner and fixed-point characterization**:
   - `PoleSensitivity.rootLocusStep_sub_root_eq`: exact error factorization
     `\tilde{p}_j^{\mathrm{next}} - r_j = (\tilde{p}_j - r_j)(1 - \prod_{h \ne j}
     (\tilde{p}_j - r_h) / (\tilde{p}_j - \tilde{p}_h))` against the roots `r` of
     `\Delta(s, k + \delta k)`.
   - `PoleSensitivity.rootLocusStep_zero_fixedPoint_iff`: at `\delta k = 0`, a distinct tuple
     `\tilde{p}` is a fixed point of `rootLocusStep` iff it is a permutation of the true poles `r`,
     whereas `rootLocusStepUnstabilized` leaves every configuration stationary.
3. **Quadratic stabilizing error bound and global `O(\delta k)` tracking**:
   - `PoleSensitivity.rootLocusStep_quadratic_error` and
     `PoleSensitivity.rootLocusStep_contraction`: when `‖\tilde{p}_j - r_j‖ ≤ e` is small
     relative to the minimum root separation `d`, one step of `rootLocusStep` reduces the error
     to `(4n / d) * e^2` and contracts by at least `1/2`.
   - `PoleSensitivity.rootLocusIter_global_error`: starting from exact simple poles at `k₀` along
     a Lipschitz branch with `‖r(k_{i+1}) - r(k_i)‖ ≤ L * ‖δk‖`, every single step incurs
     `O(‖δk‖^2)` local truncation error and the trajectory remains within `L * ‖δk‖` (`O(‖δk‖)`)
     globally across all steps `i ≤ N`.
4. **Benchmark transfer functions**:
   - `PoleSensitivity.benchmarkPlant1` through `PoleSensitivity.benchmarkPlant10` and
     `PoleSensitivity.stabilizingCompPlant`, plus exact polynomial expansion of `G₁₀`.

## Main declarations

- `PoleSensitivity.rootLocusStep`, `PoleSensitivity.rootLocusStepUnstabilized`,
  `PoleSensitivity.rootLocusIter`.
- `PoleSensitivity.rootLocusStep_sub_root_eq`,
  `PoleSensitivity.rootLocusStep_zero_fixedPoint_iff`.
- `PoleSensitivity.rootLocusStep_quadratic_error`, `PoleSensitivity.rootLocusStep_contraction`,
  `PoleSensitivity.rootLocusIter_global_error`.
- `PoleSensitivity.benchmarkPlant1`, ..., `PoleSensitivity.benchmarkPlant10`,
  `PoleSensitivity.stabilizingCompPlant`.
-/

@[expose] public section

open scoped BigOperators
open Polynomial Complex

namespace Papers.arxiv_2410_16518.PoleSensitivity

/-! ### 1. Stabilized Difference Equations for Root Locus Construction -/

/-- One step of the stabilized root locus construction algorithm: updates pole estimate `p j` at
gain `k` with step `δk` via
`p j - (N(p j) * δk + Δ(p j, k)) / ∏_{h ≠ j} (p j - p h)`. -/
noncomputable def rootLocusStep (sys : FeedbackPlant) (k δk : ℂ) {n : ℕ} (p : Fin n → ℂ)
    (j : Fin n) : ℂ :=
  p j -
    (sys.openNum.eval (p j) * δk + (sys.charPoly k).eval (p j)) /
      ∏ h ∈ Finset.univ.erase j, (p j - p h)

@[simp]
theorem rootLocusStep_def (sys : FeedbackPlant) (k δk : ℂ) {n : ℕ} (p : Fin n → ℂ)
    (j : Fin n) :
    rootLocusStep sys k δk p j =
      p j -
        (sys.openNum.eval (p j) * δk + (sys.charPoly k).eval (p j)) /
          ∏ h ∈ Finset.univ.erase j, (p j - p h) :=
  rfl

/-- Unstabilized root locus step obtained by omitting the characteristic-polynomial stabilizing
term `Δ(s, k)`. -/
noncomputable def rootLocusStepUnstabilized (sys : FeedbackPlant) (δk : ℂ) {n : ℕ}
    (p : Fin n → ℂ) (j : Fin n) : ℂ :=
  p j - (sys.openNum.eval (p j) * δk) / ∏ h ∈ Finset.univ.erase j, (p j - p h)

@[simp]
theorem rootLocusStepUnstabilized_def (sys : FeedbackPlant) (δk : ℂ) {n : ℕ}
    (p : Fin n → ℂ) (j : Fin n) :
    rootLocusStepUnstabilized sys δk p j =
      p j - (sys.openNum.eval (p j) * δk) / ∏ h ∈ Finset.univ.erase j, (p j - p h) :=
  rfl

/-- Iterated pole vector sequence `i ↦ \tilde{p}(k₀ + i * δk)` generated by `rootLocusStep`
starting from `p₀`. -/
noncomputable def rootLocusIter (sys : FeedbackPlant) (k₀ δk : ℂ) {n : ℕ} (p₀ : Fin n → ℂ) :
    ℕ → Fin n → ℂ
  | 0 => p₀
  | i + 1 => rootLocusStep sys (k₀ + (i : ℂ) * δk) δk (rootLocusIter sys k₀ δk p₀ i)

@[simp]
theorem rootLocusIter_zero (sys : FeedbackPlant) (k₀ δk : ℂ) {n : ℕ} (p₀ : Fin n → ℂ) :
    rootLocusIter sys k₀ δk p₀ 0 = p₀ :=
  rfl

@[simp]
theorem rootLocusIter_succ (sys : FeedbackPlant) (k₀ δk : ℂ) {n : ℕ} (p₀ : Fin n → ℂ)
    (i : ℕ) :
    rootLocusIter sys k₀ δk p₀ (i + 1) =
      rootLocusStep sys (k₀ + (i : ℂ) * δk) δk (rootLocusIter sys k₀ δk p₀ i) :=
  rfl

/-- At zero gain step `δk = 0`, the unstabilized step leaves every pole estimate unchanged
regardless of whether `p` lies on the root locus. -/
@[simp]
theorem rootLocusStepUnstabilized_zero (sys : FeedbackPlant) {n : ℕ} (p : Fin n → ℂ) :
    rootLocusStepUnstabilized sys 0 p = p := by
  ext j
  simp [rootLocusStepUnstabilized_def]

/-- Exact numerator identity linking `N(s) * δk + Δ(s, k)` to `Δ(s, k + δk)`. -/
theorem rootLocusStep_numerator_eq (sys : FeedbackPlant) (k δk s : ℂ) :
    sys.openNum.eval s * δk + (sys.charPoly k).eval s = (sys.charPoly (k + δk)).eval s := by
  rw [sys.charPoly_add, eval_add, eval_mul, eval_C]
  ring

private theorem eval_prod_X_sub_rl {n : ℕ} (p : Fin n → ℂ) (z : ℂ) :
    (∏ h : Fin n, (X - C (p h))).eval z = ∏ h : Fin n, (z - p h) := by
  rw [← coe_evalRingHom, map_prod]
  simp

/-- Exact Weierstrass–Durand–Kerner error factorization: if `Δ(s, k + δk) = ∏ h, (s - r h)` is
monic and `p` has pairwise distinct coordinates, then
`rootLocusStep sys k δk p j - r j = (p j - r j) * (1 - ∏_{h ≠ j} (p j - r h) / (p j - p h))`. -/
theorem rootLocusStep_sub_root_eq (sys : FeedbackPlant) (k δk : ℂ) {n : ℕ}
    {p r : Fin n → ℂ} (hp : Function.Injective p)
    (hFact : sys.charPoly (k + δk) = ∏ h : Fin n, (X - C (r h))) (j : Fin n) :
    rootLocusStep sys k δk p j - r j =
      (p j - r j) * (1 - ∏ h ∈ Finset.univ.erase j, ((p j - r h) / (p j - p h))) := by
  rw [rootLocusStep_def, rootLocusStep_numerator_eq, hFact, eval_prod_X_sub_rl]
  have hNumProd : (∏ h : Fin n, (p j - r h)) =
      (p j - r j) * ∏ h ∈ Finset.univ.erase j, (p j - r h) :=
    (Finset.mul_prod_erase Finset.univ (fun h ↦ p j - r h) (Finset.mem_univ j)).symm
  have hDenNe : (∏ h ∈ Finset.univ.erase j, (p j - p h)) ≠ 0 := prod_erase_ne_zero hp j
  rw [hNumProd, Finset.prod_div_distrib]
  field_simp [hDenNe]
  ring

/-- Fixed-point characterization of the stabilizing term: at `δk = 0`, if `Δ(s, k) = ∏ h, (s - r h)`
is monic and `p` has pairwise distinct coordinates, then `rootLocusStep sys k 0 p = p` if and only
if `p` is a permutation of the true closed-loop poles `r`. -/
theorem rootLocusStep_zero_fixedPoint_iff (sys : FeedbackPlant) (k : ℂ) {n : ℕ}
    {p r : Fin n → ℂ} (hp : Function.Injective p)
    (hFact : sys.charPoly k = ∏ h : Fin n, (X - C (r h))) :
    rootLocusStep sys k 0 p = p ↔ ∃ σ : Equiv.Perm (Fin n), ∀ j, p j = r (σ j) := by
  constructor
  · intro hFix
    have hRoot : ∀ j : Fin n, ∃ h : Fin n, p j = r h := by
      intro j
      have hj := congrFun hFix j
      rw [rootLocusStep_def, mul_zero, zero_add, sub_eq_self,
        div_eq_zero_iff] at hj
      have hEval0 : (sys.charPoly k).eval (p j) = 0 :=
        hj.resolve_right (prod_erase_ne_zero hp j)
      rw [hFact, eval_prod_X_sub_rl, Finset.prod_eq_zero_iff] at hEval0
      rcases hEval0 with ⟨h, _, hh⟩
      exact ⟨h, sub_eq_zero.mp hh⟩
    choose f hf using hRoot
    have hfInj : Function.Injective f := by
      intro i j hij
      apply hp
      rw [hf i, hf j, hij]
    have hfBij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfInj, rfl⟩
    exact ⟨Equiv.ofBijective f hfBij, fun j ↦ hf j⟩
  · rintro ⟨σ, hPerm⟩
    ext j
    rw [rootLocusStep_def, mul_zero, zero_add, hFact, eval_prod_X_sub_rl]
    have hProd0 : (∏ h : Fin n, (p j - r h)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (σ j)) ?_
      rw [hPerm j, sub_self]
    rw [hProd0, zero_div, sub_zero]

/-! ### 2. Quadratic Stabilizing Error Bound and Global Convergence -/

private theorem norm_one_sub_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℂ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hf : ∀ x ∈ s, ‖f x - 1‖ ≤ δ) (hSmall : 2 * (s.card : ℝ) * δ ≤ 1) :
    ‖1 - ∏ x ∈ s, f x‖ ≤ 2 * (s.card : ℝ) * δ := by
  classical
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons a t ha ih =>
    rw [Finset.card_cons, Nat.cast_add, Nat.cast_one] at hSmall ⊢
    have hSmallT : 2 * (t.card : ℝ) * δ ≤ 1 := by nlinarith
    have ihT := ih (fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)) hSmallT
    have hProdNorm : ‖∏ x ∈ t, f x‖ ≤ 2 := by
      have h1 : ‖∏ x ∈ t, f x‖ = ‖(1 : ℂ) - (1 - ∏ x ∈ t, f x)‖ := by ring_nf
      rw [h1]
      calc
        ‖(1 : ℂ) - (1 - ∏ x ∈ t, f x)‖ ≤ ‖(1 : ℂ)‖ + ‖1 - ∏ x ∈ t, f x‖ := norm_sub_le _ _
        _ = 1 + ‖1 - ∏ x ∈ t, f x‖ := by rw [norm_one]
        _ ≤ 1 + 1 := add_le_add_right (ihT.trans hSmallT) 1
        _ = 2 := by norm_num
    rw [Finset.prod_cons]
    have hDecomp : (1 : ℂ) - f a * ∏ x ∈ t, f x =
        (1 - f a) * (∏ x ∈ t, f x) + (1 - ∏ x ∈ t, f x) := by ring
    rw [hDecomp]
    have haNorm : ‖1 - f a‖ ≤ δ := by
      rw [norm_sub_rev]
      exact hf a (Finset.mem_cons_self a t)
    calc
      ‖(1 - f a) * (∏ x ∈ t, f x) + (1 - ∏ x ∈ t, f x)‖
          ≤ ‖(1 - f a) * (∏ x ∈ t, f x)‖ + ‖1 - ∏ x ∈ t, f x‖ := norm_add_le _ _
      _ = ‖1 - f a‖ * ‖∏ x ∈ t, f x‖ + ‖1 - ∏ x ∈ t, f x‖ := by rw [norm_mul]
      _ ≤ δ * 2 + 2 * (t.card : ℝ) * δ :=
        add_le_add (mul_le_mul haNorm hProdNorm (norm_nonneg _) hδ0) ihT
      _ = 2 * ((t.card : ℝ) + 1) * δ := by ring

private theorem injective_of_close_to_separated {n : ℕ} {p r : Fin n → ℂ} {d e : ℝ}
    (hd : 0 < d) (hSep : ∀ h l : Fin n, h ≠ l → d ≤ ‖r h - r l‖)
    (hClose : ∀ j : Fin n, ‖p j - r j‖ ≤ e) (hSmall : 4 * ((n : ℝ) + 1) * e ≤ d) :
    Function.Injective p := by
  intro h l hEq
  by_contra hne
  have h1 : d ≤ ‖r h - r l‖ := hSep h l hne
  have h2 : ‖r h - r l‖ ≤ ‖p h - r h‖ + ‖p l - r l‖ := by
    calc
      ‖r h - r l‖ = ‖(p l - r l) - (p h - r h)‖ := by rw [hEq]; ring_nf
      _ ≤ ‖p l - r l‖ + ‖p h - r h‖ := norm_sub_le _ _
      _ = ‖p h - r h‖ + ‖p l - r l‖ := add_comm _ _
  have h3 : ‖p h - r h‖ + ‖p l - r l‖ ≤ 2 * e := by linarith [hClose h, hClose l]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

/-- Quadratic stabilizing error bound for one step of Algorithm 1: if `Δ(s, k + δk)` is monic
with roots `r : Fin n → ℂ` separated by `d > 0`, and `‖p j - r j‖ ≤ e` with
`4 * (n + 1) * e ≤ d`, then `‖rootLocusStep sys k δk p j - r j‖ ≤ (4 * n / d) * e^2`. -/
theorem rootLocusStep_quadratic_error (sys : FeedbackPlant) (k δk : ℂ) {n : ℕ}
    (p r : Fin n → ℂ) {d e : ℝ} (hd : 0 < d) (he : 0 ≤ e)
    (hFact : sys.charPoly (k + δk) = ∏ h : Fin n, (X - C (r h)))
    (hSep : ∀ h l : Fin n, h ≠ l → d ≤ ‖r h - r l‖)
    (hClose : ∀ j : Fin n, ‖p j - r j‖ ≤ e)
    (hSmall : 4 * ((n : ℝ) + 1) * e ≤ d) (j : Fin n) :
    ‖rootLocusStep sys k δk p j - r j‖ ≤ (4 * (n : ℝ) / d) * e ^ 2 := by
  have hpInj : Function.Injective p := injective_of_close_to_separated hd hSep hClose hSmall
  rw [rootLocusStep_sub_root_eq sys k δk hpInj hFact j, norm_mul]
  let f : Fin n → ℂ := fun h ↦ (p j - r h) / (p j - p h)
  have hTerm : ∀ h ∈ Finset.univ.erase j, ‖f h - 1‖ ≤ 2 * e / d := by
    intro h hh
    have hne : h ≠ j := Finset.ne_of_mem_erase hh
    have hpDiffNe : p j - p h ≠ 0 := sub_ne_zero.mpr (hpInj.ne hne.symm)
    have hSub : f h - 1 = (p h - r h) / (p j - p h) := by
      dsimp [f]
      field_simp [hpDiffNe]
      ring
    have hDenLower : d / 2 ≤ ‖p j - p h‖ := by
      have hSepjh : d ≤ ‖r j - r h‖ := hSep j h hne.symm
      have hTri : ‖r j - r h‖ ≤ ‖p j - p h‖ + ‖p j - r j‖ + ‖p h - r h‖ := by
        have hSubEq : r j - r h = (p j - p h) - (p j - r j) + (p h - r h) := by ring
        have h1 : ‖(p j - p h) - (p j - r j) + (p h - r h)‖ ≤
            ‖(p j - p h) - (p j - r j)‖ + ‖p h - r h‖ := norm_add_le _ _
        have h2 : ‖(p j - p h) - (p j - r j)‖ ≤ ‖p j - p h‖ + ‖p j - r j‖ := norm_sub_le _ _
        rw [hSubEq]
        linarith
      have h4e : 4 * e ≤ d := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        nlinarith
      linarith [hClose j, hClose h]
    have hDivLe : ‖p h - r h‖ / ‖p j - p h‖ ≤ e / (d / 2) :=
      div_le_div₀ he (hClose h) (by positivity) hDenLower
    have hEq2 : e / (d / 2) = 2 * e / d := by ring
    rw [hSub, norm_div]
    exact hDivLe.trans_eq hEq2
  have hCardLe : ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) ≤ n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Nat.cast_le.mpr (Nat.sub_le n 1)
  have hδ0 : 0 ≤ 2 * e / d := by positivity
  have hTwoCard : 2 * ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) ≤ 2 * (n : ℝ) := by
    linarith
  have hProdSmall : 2 * ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) * (2 * e / d) ≤ 1 := by
    have h1 : 2 * ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) * (2 * e / d) ≤
        2 * (n : ℝ) * (2 * e / d) :=
      mul_le_mul_of_nonneg_right hTwoCard hδ0
    have hEq1 : 2 * (n : ℝ) * (2 * e / d) = 4 * (n : ℝ) * e / d := by ring
    have h2 : 4 * (n : ℝ) * e / d ≤ 1 := by
      rw [div_le_one hd]
      nlinarith
    linarith
  have hProdBound := norm_one_sub_prod_le (Finset.univ.erase j) f hδ0 hTerm hProdSmall
  have hProdLeN : ‖1 - ∏ h ∈ Finset.univ.erase j, f h‖ ≤ (4 * (n : ℝ) / d) * e := by
    have hMul : 2 * ((Finset.univ.erase j : Finset (Fin n)).card : ℝ) * (2 * e / d) ≤
        2 * (n : ℝ) * (2 * e / d) :=
      mul_le_mul_of_nonneg_right hTwoCard hδ0
    have hEq1 : 2 * (n : ℝ) * (2 * e / d) = (4 * (n : ℝ) / d) * e := by ring
    linarith
  calc
    ‖p j - r j‖ * ‖1 - ∏ h ∈ Finset.univ.erase j, f h‖
        ≤ e * ((4 * (n : ℝ) / d) * e) :=
      mul_le_mul (hClose j) hProdLeN (norm_nonneg _) he
    _ = (4 * (n : ℝ) / d) * e ^ 2 := by ring

/-- Contraction property of one stabilizing step when `8 * (n + 1) * e ≤ d`. -/
theorem rootLocusStep_contraction (sys : FeedbackPlant) (k δk : ℂ) {n : ℕ}
    (p r : Fin n → ℂ) {d e : ℝ} (hd : 0 < d) (he : 0 ≤ e)
    (hFact : sys.charPoly (k + δk) = ∏ h : Fin n, (X - C (r h)))
    (hSep : ∀ h l : Fin n, h ≠ l → d ≤ ‖r h - r l‖)
    (hClose : ∀ j : Fin n, ‖p j - r j‖ ≤ e)
    (hSmall : 8 * ((n : ℝ) + 1) * e ≤ d) (j : Fin n) :
    ‖rootLocusStep sys k δk p j - r j‖ ≤ (1 / 2 : ℝ) * e := by
  have hQuad := rootLocusStep_quadratic_error sys k δk p r hd he hFact hSep hClose
    (by nlinarith) j
  have hFactor : (4 * (n : ℝ) / d) * e ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hd (by norm_num)]
    nlinarith
  rw [sq, ← mul_assoc] at hQuad
  calc
    ‖rootLocusStep sys k δk p j - r j‖ ≤ ((4 * (n : ℝ) / d) * e) * e := hQuad
    _ ≤ (1 / 2 : ℝ) * e := mul_le_mul_of_nonneg_right hFactor he

/-- Global `O(‖δk‖)` tracking and `O(‖δk‖^2)` single-step truncation error for `rootLocusIter`:
starting from exact simple poles `p₀ = r 0` along a Lipschitz pole trajectory
`‖r (i + 1) j - r i j‖ ≤ L * ‖δk‖` with minimum root separation `d > 0` and step bound
`16 * (n + 1) * (L * ‖δk‖) ≤ d`, every step `i ≤ N` satisfies
`‖rootLocusIter sys k₀ δk p₀ i j - r i j‖ ≤ L * ‖δk‖` and every transition `i < N` satisfies
`‖rootLocusIter sys k₀ δk p₀ (i + 1) j - r (i + 1) j‖ ≤ (16 * n / d) * L^2 * ‖δk‖^2`. -/
theorem rootLocusIter_global_error (sys : FeedbackPlant) (k₀ δk : ℂ) {n N : ℕ}
    (r : ℕ → Fin n → ℂ) {d L : ℝ} (hd : 0 < d) (hL : 0 ≤ L)
    (hFact : ∀ i ≤ N, sys.charPoly (k₀ + (i : ℂ) * δk) = ∏ h : Fin n, (X - C (r i h)))
    (hSep : ∀ i ≤ N, ∀ h l : Fin n, h ≠ l → d ≤ ‖r i h - r i l‖)
    (hLip : ∀ i < N, ∀ j : Fin n, ‖r (i + 1) j - r i j‖ ≤ L * ‖δk‖)
    (hStep : 16 * ((n : ℝ) + 1) * (L * ‖δk‖) ≤ d) :
    (∀ i ≤ N, ∀ j : Fin n, ‖rootLocusIter sys k₀ δk (r 0) i j - r i j‖ ≤ L * ‖δk‖) ∧
      (∀ i < N, ∀ j : Fin n,
        ‖rootLocusIter sys k₀ δk (r 0) (i + 1) j - r (i + 1) j‖ ≤
          (16 * (n : ℝ) / d) * L ^ 2 * ‖δk‖ ^ 2) := by
  have he : 0 ≤ L * ‖δk‖ := mul_nonneg hL (norm_nonneg _)
  have hGlobal : ∀ i ≤ N, ∀ j : Fin n,
      ‖rootLocusIter sys k₀ δk (r 0) i j - r i j‖ ≤ L * ‖δk‖ := by
    intro i hi
    induction i with
    | zero =>
      intro j
      simp [he]
    | succ m ih =>
      have hmLe : m ≤ N := Nat.le_of_succ_le hi
      have hmLt : m < N := hi
      have ihM := ih hmLe
      have hPre : ∀ j : Fin n,
          ‖rootLocusIter sys k₀ δk (r 0) m j - r (m + 1) j‖ ≤ 2 * (L * ‖δk‖) := by
        intro j
        calc
          ‖rootLocusIter sys k₀ δk (r 0) m j - r (m + 1) j‖
              = ‖(rootLocusIter sys k₀ δk (r 0) m j - r m j) - (r (m + 1) j - r m j)‖ := by
                ring_nf
          _ ≤ ‖rootLocusIter sys k₀ δk (r 0) m j - r m j‖ + ‖r (m + 1) j - r m j‖ :=
            norm_sub_le _ _
          _ ≤ L * ‖δk‖ + L * ‖δk‖ := add_le_add (ihM j) (hLip m hmLt j)
          _ = 2 * (L * ‖δk‖) := by ring
      have hFactNext : sys.charPoly ((k₀ + (m : ℂ) * δk) + δk) =
          ∏ h : Fin n, (X - C (r (m + 1) h)) := by
        have h1 := hFact (m + 1) hi
        have hCast : k₀ + ((m + 1 : ℕ) : ℂ) * δk = (k₀ + (m : ℂ) * δk) + δk := by
          push_cast
          ring
        rwa [hCast] at h1
      intro j
      rw [rootLocusIter_succ]
      have hContr := rootLocusStep_contraction sys (k₀ + (m : ℂ) * δk) δk
        (rootLocusIter sys k₀ δk (r 0) m) (r (m + 1)) hd (by positivity)
        hFactNext (hSep (m + 1) hi) hPre (by linarith) j
      linarith
  refine ⟨hGlobal, fun m hmLt j ↦ ?_⟩
  have hmLe : m ≤ N := hmLt.le
  have hmSuccLe : m + 1 ≤ N := hmLt
  have hPre : ∀ h : Fin n,
      ‖rootLocusIter sys k₀ δk (r 0) m h - r (m + 1) h‖ ≤ 2 * (L * ‖δk‖) := by
    intro h
    calc
      ‖rootLocusIter sys k₀ δk (r 0) m h - r (m + 1) h‖
          = ‖(rootLocusIter sys k₀ δk (r 0) m h - r m h) - (r (m + 1) h - r m h)‖ := by
            ring_nf
      _ ≤ ‖rootLocusIter sys k₀ δk (r 0) m h - r m h‖ + ‖r (m + 1) h - r m h‖ :=
        norm_sub_le _ _
      _ ≤ L * ‖δk‖ + L * ‖δk‖ := add_le_add (hGlobal m hmLe h) (hLip m hmLt h)
      _ = 2 * (L * ‖δk‖) := by ring
  have hFactNext : sys.charPoly ((k₀ + (m : ℂ) * δk) + δk) =
      ∏ h : Fin n, (X - C (r (m + 1) h)) := by
    have h1 := hFact (m + 1) hmSuccLe
    have hCast : k₀ + ((m + 1 : ℕ) : ℂ) * δk = (k₀ + (m : ℂ) * δk) + δk := by
      push_cast
      ring
    rwa [hCast] at h1
  rw [rootLocusIter_succ]
  have hQuad := rootLocusStep_quadratic_error sys (k₀ + (m : ℂ) * δk) δk
    (rootLocusIter sys k₀ δk (r 0) m) (r (m + 1)) hd (by positivity)
    hFactNext (hSep (m + 1) hmSuccLe) hPre (by linarith) j
  calc
    ‖rootLocusStep sys (k₀ + (m : ℂ) * δk) δk (rootLocusIter sys k₀ δk (r 0) m) j -
        r (m + 1) j‖
        ≤ (4 * (n : ℝ) / d) * (2 * (L * ‖δk‖)) ^ 2 := hQuad
    _ = (16 * (n : ℝ) / d) * L ^ 2 * ‖δk‖ ^ 2 := by ring

/-! ### 3. Section IV Benchmark Transfer Functions `G₁(s), ..., G₁₀(s)` -/

/-- Benchmark plant `G₁(s) = (s + 3) / (s(s + 2))`. -/
noncomputable def benchmarkPlant1 : FeedbackPlant := ⟨X + 3, X * (X + 2)⟩

/-- Benchmark plant `G₂(s) = 4s / ((s + 4)((s + 1)^2 + 2^2))`. -/
noncomputable def benchmarkPlant2 : FeedbackPlant := ⟨4 * X, (X + 4) * ((X + 1) ^ 2 + 4)⟩

/-- Benchmark plant `G₃(s) = 10(s - 1) / (s(s + 1)(s^2 + 8s + 25))`. -/
noncomputable def benchmarkPlant3 : FeedbackPlant :=
  ⟨10 * (X - 1), X * (X + 1) * (X ^ 2 + 8 * X + 25)⟩

/-- Benchmark plant `G₄(s) = 10(s + 1/5) / ((s - 1)(s - 2)(s + 10))`. -/
noncomputable def benchmarkPlant4 : FeedbackPlant :=
  ⟨10 * (X + C (1 / 5 : ℂ)), (X - 1) * (X - 2) * (X + 10)⟩

/-- Benchmark plant `G₅(s) = (4/5) / (s((s + 2)^2 + 1))`. -/
noncomputable def benchmarkPlant5 : FeedbackPlant :=
  ⟨C (4 / 5 : ℂ), X * ((X + 2) ^ 2 + 1)⟩

/-- Benchmark plant `G₆(s) = 12 / (s(s + 1)(s + 2)(s + 3))`. -/
noncomputable def benchmarkPlant6 : FeedbackPlant :=
  ⟨12, X * (X + 1) * (X + 2) * (X + 3)⟩

/-- Benchmark plant `G₇(s) = 12 / (s((s + 2)^2 + 1)(s + 4))`. -/
noncomputable def benchmarkPlant7 : FeedbackPlant :=
  ⟨12, X * ((X + 2) ^ 2 + 1) * (X + 4)⟩

/-- Benchmark plant `G₈(s) = 10(s + 2)^2 / (s^2 (s + 4)^2)`. -/
noncomputable def benchmarkPlant8 : FeedbackPlant :=
  ⟨10 * (X + 2) ^ 2, X ^ 2 * (X + 4) ^ 2⟩

/-- Benchmark plant `G₉(s) = 30(s^2 + 4s + 25) / (s^2 (s + 2)(s + 6))`. -/
noncomputable def benchmarkPlant9 : FeedbackPlant :=
  ⟨30 * (X ^ 2 + 4 * X + 25), X ^ 2 * (X + 2) * (X + 6)⟩

/-- Benchmark plant `G₁₀(s) = 10(s + 2)^2 / (s^2 (s + 2)^2 + 3s(s + 1)(s + 3))`. -/
noncomputable def benchmarkPlant10 : FeedbackPlant :=
  ⟨10 * (X + 2) ^ 2, X ^ 2 * (X + 2) ^ 2 + 3 * X * (X + 1) * (X + 3)⟩

/-- Expanded form of `benchmarkPlant10` used in the stabilizing-term ablation comparison:
`10(s + 2)^2 / (s^4 + 7s^3 + 16s^2 + 9s)`. -/
noncomputable def stabilizingCompPlant : FeedbackPlant :=
  ⟨10 * (X + 2) ^ 2, X ^ 4 + 7 * X ^ 3 + 16 * X ^ 2 + 9 * X⟩

/-- `benchmarkPlant10` and `stabilizingCompPlant` define the exact same rational feedback plant. -/
theorem benchmarkPlant10_eq_stabilizingCompPlant :
    benchmarkPlant10 = stabilizingCompPlant := by
  ext1
  · rfl
  · simp only [benchmarkPlant10, stabilizingCompPlant]
    ring

end Papers.arxiv_2410_16518.PoleSensitivity
