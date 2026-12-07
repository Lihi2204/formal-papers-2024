module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. R. Olimov, U. A. Rozikov, "Dynamical
   systems of an infinite-dimensional non-linear operator", arXiv:2402.15479 (v1),
   https://arxiv.org/abs/2402.15479v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.FixedPoint.MonotoneMap.OrthantOrder
public import Papers.arxiv_2402_15479.DiagDynamics
public import Papers.arxiv_2402_15479.FixedPoints
public import Papers.arxiv_2402_15479.NullclinePartition
public import Papers.arxiv_2402_15479.OffDiagDynamics

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Genuine-Carrier Errata Counterexamples for `arXiv:2402.15479`

Formal counterexamples on canonical carriers (`R2Pos`, `MNeg`, `Ioi 0`, `opWSym`, `diagMapF`,
`Dynamics.planarJacobianMatrix`, `Dynamics.SouthEastLE`, `basinSEBelow`, `repelSEAbove`) refuting
false statements and edge-case omissions in U. R. Olimov and U. A. Rozikov, *Dynamical systems
of an infinite-dimensional non-linear operator* (`arXiv:2402.15479`):

1. `erratum_jacobian_entry_counterexample`: the $(2, 1)$ entry of $J(u, v)$ at a fixed point
   $(u, v)$ (Section 3.4.2, line 825) is $-2v / (1 + \theta + u + v)$ rather than
   $-2u / (1 + \theta + u + v)$.
2. `erratum_diag_LHat1_counterexample` and `erratum_diag_LHat2_counterexample`: Lemma 5(2)
   (line 511) and Theorem 3(2) (lines 618–624) swap the stability types and basins of attraction
   for $L = \hat{L}_1(\theta)$ and $L = \hat{L}_2(\theta)$ when $\theta > 17$.
3. `erratum_theorem5_A12_boundary_counterexample`: Theorem 5 (line 1513) fails on the boundary
   line $L = 4(\theta - 1)$, $\theta > 5$ inside $A_{1,2}$, where the lower symmetric fixed point
   $p_1^* = (x_1, x_1)$ has $0 < x_1 < 1$ and attracts an open neighborhood intersecting $M_-$.
4. `erratum_theorem5_A14_counterexamples`: Theorem 5 (lines 1515–1516) swaps $R^>(p_4)$ and
   $R^<(p_2)$ and overlooks southeast invariance of $\{v \in M_- : p_4 \preceq_{se} v\}$ and
   $\{v \in M_- : v \preceq_{se} p_2\}$ in $A_{1,4}$.
5. `erratum_proposition2_part1_theta_le_5` and `erratum_proposition2_part1_boundary_six_twenty`:
   Proposition 2(1) (line 866) fails for $\theta \le 5, L \le (\theta + 3)^2 / 4$ (at
   $(2, 5) \in A_{1,0}$, no fixed point lies in $M_-$) and on the boundary $L = 4(\theta - 1)$
   for $\theta > 5$ (at $(6, 20) \in A_{1,2}$, $\mu_1 = 1$ and $p_2$ is repelling in $M_-$).
6. `erratum_theorem5_part5_missing_mNeg` and `erratum_theorem5_part5_missing_no_between`:
   Theorem 5(5) (lines 1518–1519) omits $p \in M_-$ (refuted by $p_1 \notin M_-$ at
   $(20, 136) \in A_{3,2}$) and the no-fixed-point-between hypothesis (refuted by $p_4 \in M_-$
   on all of $A_{2,4} \cup A_{3,4}$, with explicit witness $(25, 180) \in A_{3,4}$).
7. `erratum_cardano_zero_div_zero`: the Cardano closed form Eq. (3.1) (lines 296–301)
   evaluates to $0/0$ at $(18, 114) \in A_{1,2}$ where $6 + 6\theta - L = 0$ and $N = 0$.
8. `erratum_triple_point_omitted_from_regions`: the triple intersection point
   $(9 + 8\sqrt{2}, (9 + 8\sqrt{2} + 3)^2 / 4)$ is omitted from $A_{1,0} \cup \dots \cup A_{3,4}$.
-/

public section

namespace Papers.arxiv_2402_15479

open Filter Topology Set Function PaperLib

/-! ### 1. Jacobian $(2, 1)$ Entry Counterexample (Section 3.4.2, Line 825) -/

section JacobianCounterexample

/-- Counterexample to the displayed $(2, 1)$ Jacobian entry `-2 * u / (1 + θ + u + v)` at a
fixed point `(u, v)` (`main.tex`, Section 3.4.2, line 825): at `(θ, L) = (6, 25) ∈ regionA12`,
`p₂ = offDiagFixedPtP2 6 25 ∈ MNeg ⊂ R2Pos` is a fixed point of `opWSym 6 25` with
`p₂.1 < p₂.2`, and the true $(2, 1)$ entry `-2 * p₂.2 / (1 + 6 + p₂.1 + p₂.2)` differs from
`-2 * p₂.1 / (1 + 6 + p₂.1 + p₂.2)`. -/
theorem erratum_jacobian_entry_counterexample :
    (6, 25) ∈ regionA12 ∧
    offDiagFixedPtP2 6 25 ∈ MNeg ∧
    offDiagFixedPtP2 6 25 ∈ R2Pos ∧
    IsFixedPt (opWSym 6 25) (offDiagFixedPtP2 6 25) ∧
    Dynamics.planarJacobianMatrix (opWSym 6 25) (offDiagFixedPtP2 6 25) 1 0 ≠
      -2 * (offDiagFixedPtP2 6 25).1 /
        (1 + 6 + (offDiagFixedPtP2 6 25).1 + (offDiagFixedPtP2 6 25).2) := by
  have hA12 : (6, 25) ∈ regionA12 := by
    rw [mem_regionA12_iff]; right; left; norm_num
  obtain ⟨hmneg, hfix, _, _, _⟩ :=
    offDiagFixedPtP2_props (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 25)
      (Or.inr ⟨by norm_num, by norm_num⟩)
  obtain ⟨hr2, hlt⟩ := (mem_mNeg_iff _).mp hmneg
  obtain ⟨hu_pos, hv_pos⟩ := (mem_r2Pos_iff _).mp hr2
  have hJ := planarJacobianMatrix_opWSym_eq (by norm_num : (0 : ℝ) < 6) hr2 hfix
  refine ⟨hA12, hmneg, hr2, hfix, fun heq ↦ ?_⟩
  have h10 : Dynamics.planarJacobianMatrix (opWSym 6 25) (offDiagFixedPtP2 6 25) 1 0 =
      -2 * (offDiagFixedPtP2 6 25).2 /
        (1 + 6 + (offDiagFixedPtP2 6 25).1 + (offDiagFixedPtP2 6 25).2) := by
    calc Dynamics.planarJacobianMatrix (opWSym 6 25) (offDiagFixedPtP2 6 25) 1 0
        = jacobianOpWSym 6 25 (offDiagFixedPtP2 6 25).1 (offDiagFixedPtP2 6 25).2 1 0 := by
          exact congr_fun (congr_fun hJ 1) 0
      _ = -2 * (offDiagFixedPtP2 6 25).2 /
            (1 + 6 + (offDiagFixedPtP2 6 25).1 + (offDiagFixedPtP2 6 25).2) :=
          jacobianOpWSym_one_zero 6 25 _ _
  rw [h10, div_eq_div_iff (by linarith) (by linarith)] at heq
  nlinarith

end JacobianCounterexample

/-! ### 2. Swapped $\hat{L}_1(\theta)$ and $\hat{L}_2(\theta)$ Counterexamples (Lines 511, 618) -/

section DiagSwapCounterexamples

private lemma deriv_diagMapF_ne_one_of_two_fixedPts {θ L x₁ x₂ : ℝ} (hθ : 17 < θ)
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hne : x₁ ≠ x₂) (hL : L ≠ 6 * (θ + 1))
    (hfix₁ : IsFixedPt (diagMapF θ L) x₁) (hfix₂ : IsFixedPt (diagMapF θ L) x₂)
    (hd₂ : deriv (diagMapF θ L) x₂ = 1) :
    deriv (diagMapF θ L) x₁ ≠ 1 := by
  intro hd₁
  have hquad : ∀ x : ℝ, 0 < x → 2 * (θ - 1) * x / ((1 + x) * (1 + θ + 2 * x)) = 1 →
      2 * x ^ 2 - (θ - 5) * x + (1 + θ) = 0 := fun x hx hd ↦ by
    have hden : (1 + x) * (1 + θ + 2 * x) ≠ 0 :=
      mul_ne_zero (by linarith) (by linarith)
    rw [div_eq_one_iff_eq hden] at hd
    linear_combination -hd
  have hpoly : ∀ x : ℝ, 0 < x → IsFixedPt (diagMapF θ L) x →
      x * (1 + θ + 2 * x) ^ 2 - L * (1 + x) ^ 2 = 0 := fun x hx hf ↦ by
    have hf' : L * ((1 + x) / (1 + θ + 2 * x)) ^ 2 = x := by
      simpa only [IsFixedPt, diagMapF_apply] using hf
    rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 (by linarith))] at hf'
    linarith
  have hd₁' := deriv_diagMapF_eq_of_isFixedPt hfix₁ (by linarith) (by linarith)
  have hd₂' := deriv_diagMapF_eq_of_isFixedPt hfix₂ (by linarith) (by linarith)
  have hq₁ := hquad x₁ hx₁ (hd₁'.symm.trans hd₁)
  have hq₂ := hquad x₂ hx₂ (hd₂'.symm.trans hd₂)
  have hne21 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hsum_fac : (x₂ - x₁) * (2 * (x₁ + x₂) - (θ - 5)) = 0 := by
    linear_combination hq₂ - hq₁
  have hsum : 2 * (x₁ + x₂) - (θ - 5) = 0 :=
    (mul_eq_zero.mp hsum_fac).resolve_left hne21
  have hprod_fac : (x₂ - x₁) * ((1 + θ) - 2 * x₁ * x₂) = 0 := by
    linear_combination x₂ * hq₁ - x₁ * hq₂
  have hprod : 1 + θ - 2 * x₁ * x₂ = 0 :=
    (mul_eq_zero.mp hprod_fac).resolve_left hne21
  have hp₁ := hpoly x₁ hx₁ hfix₁
  have hp₂ := hpoly x₂ hx₂ hfix₂
  have hid : (x₂ - x₁) * (-L) + x₁ * (x₂ * (1 + θ + 2 * x₂) ^ 2 - L * (1 + x₂) ^ 2) -
      x₂ * (x₁ * (1 + θ + 2 * x₁) ^ 2 - L * (1 + x₁) ^ 2) =
      (x₂ - x₁) * (x₁ * x₂ * (4 * (1 + θ + x₁ + x₂) - L)) := by ring
  rw [hp₁, hp₂] at hid
  simp only [mul_zero, add_zero, sub_zero] at hid
  have hcancel : -L = x₁ * x₂ * (4 * (1 + θ + x₁ + x₂) - L) :=
    mul_left_cancel₀ hne21 hid
  have hrel : (θ - 1) * (6 * (θ + 1) - L) = 0 := by
    linear_combination -2 * hcancel + (4 * (1 + θ + x₁ + x₂) - L) * hprod - 2 * (1 + θ) * hsum
  have hLeq := (mul_eq_zero.mp hrel).resolve_left (by linarith)
  exact hL (by linarith)

private lemma LHat1_eighteen_ne : LHat1 18 ≠ 6 * (18 + 1) := by
  rw [LHat1_apply]
  have hs0 : 0 ≤ Real.sqrt (18 ^ 2 - 18 * 18 + 17) := Real.sqrt_nonneg _
  have hs5 : Real.sqrt (18 ^ 2 - 18 * 18 + 17) < 5 := by
    have hsq : Real.sqrt (18 ^ 2 - 18 * 18 + 17) ^ 2 = 18 ^ 2 - 18 * 18 + 17 :=
      Real.sq_sqrt (by norm_num)
    nlinarith
  norm_num at hs0 hs5 ⊢
  linarith

private lemma LHat2_eighteen_ne : LHat2 18 ≠ 6 * (18 + 1) := by
  rw [LHat2_apply]
  have hs0 : 0 ≤ Real.sqrt (18 ^ 2 - 18 * 18 + 17) := Real.sqrt_nonneg _
  ring_nf at hs0 ⊢
  linarith

private lemma pair_eq_of_lt {a b c d : ℝ} (hset : ({a, b} : Set ℝ) = {c, d})
    (hab : a < b) (hcd : c < d) : a = c ∧ b = d := by
  have ha : a ∈ ({c, d} : Set ℝ) := by rw [← hset]; simp
  have hb : b ∈ ({c, d} : Set ℝ) := by rw [← hset]; simp
  simp only [mem_insert_iff, mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | linarith

/-- Counterexample to Lemma 5(2) (line 511) and Theorem 3(2) (lines 618–621) at
`θ = 18 > 17` and `L = LHat1 18`: `diagMapF 18 (LHat1 18)` has two positive fixed points
`x₁ < x₂` with `deriv (diagMapF 18 (LHat1 18)) x₁ ≠ 1` (attracting) and
`deriv (diagMapF 18 (LHat1 18)) x₂ = 1` (saddle), and `x₀ = (x₁ + x₂) / 2 ∈ (x₁, x₂)`
converges to `x₁` rather than `x₂`. -/
theorem erratum_diag_LHat1_counterexample :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF 18 (LHat1 18)) x} = {x₁, x₂} ∧
      deriv (diagMapF 18 (LHat1 18)) x₁ ≠ 1 ∧
      deriv (diagMapF 18 (LHat1 18)) x₂ = 1 ∧
      (let x₀ := (x₁ + x₂) / 2
       x₀ ∈ Ioo x₁ x₂ ∧
       Tendsto (fun n ↦ (diagMapF 18 (LHat1 18))^[n] x₀) atTop (nhds x₁) ∧
       ¬ Tendsto (fun n ↦ (diagMapF 18 (LHat1 18))^[n] x₀) atTop (nhds x₂)) := by
  have h17 : (17 : ℝ) < 18 := by norm_num
  obtain ⟨x₁, x₂, hx₁, hlt12, hset, _, hd₂⟩ := fixedPt_type_diagMapF_case2a h17 rfl
  obtain ⟨x₁', x₂', hx₁', hlt12', hset', hconv₁, _⟩ := tendsto_iterate_diagMapF_case2a h17 rfl
  obtain ⟨rfl, rfl⟩ := pair_eq_of_lt (hset.symm.trans hset') hlt12 hlt12'
  have hfix₁ : IsFixedPt (diagMapF 18 (LHat1 18)) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF 18 (LHat1 18)) x} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF 18 (LHat1 18)) x₂ :=
    (show x₂ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF 18 (LHat1 18)) x} by rw [hset]; simp).2
  have hd₁ : deriv (diagMapF 18 (LHat1 18)) x₁ ≠ 1 :=
    deriv_diagMapF_ne_one_of_two_fixedPts h17 hx₁ (hx₁.trans hlt12) hlt12.ne
      LHat1_eighteen_ne hfix₁ hfix₂ hd₂
  let x₀ := (x₁ + x₂) / 2
  have hx₀ : x₀ ∈ Ioo x₁ x₂ := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have ht₁ : Tendsto (fun n ↦ (diagMapF 18 (LHat1 18))^[n] x₀) atTop (nhds x₁) :=
    hconv₁ x₀ ⟨hx₁.trans hx₀.1, hx₀.2⟩
  refine ⟨x₁, x₂, hx₁, hlt12, hset, hd₁, hd₂, hx₀, ht₁, fun ht₂ ↦ hlt12.ne ?_⟩
  exact tendsto_nhds_unique ht₁ ht₂

/-- Counterexample to Lemma 5(2) (line 511) and Theorem 3(2) (lines 622–624) at
`θ = 18 > 17` and `L = LHat2 18`: `diagMapF 18 (LHat2 18)` has two positive fixed points
`x₁ < x₂` with `deriv (diagMapF 18 (LHat2 18)) x₁ = 1` (saddle) and
`deriv (diagMapF 18 (LHat2 18)) x₂ ≠ 1` (attracting), and `x₀ = (x₁ + x₂) / 2 ∈ (x₁, x₂)`
converges to `x₂` rather than `x₁`. -/
theorem erratum_diag_LHat2_counterexample :
    ∃ x₁ x₂ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧
      {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF 18 (LHat2 18)) x} = {x₁, x₂} ∧
      deriv (diagMapF 18 (LHat2 18)) x₁ = 1 ∧
      deriv (diagMapF 18 (LHat2 18)) x₂ ≠ 1 ∧
      (let x₀ := (x₁ + x₂) / 2
       x₀ ∈ Ioo x₁ x₂ ∧
       Tendsto (fun n ↦ (diagMapF 18 (LHat2 18))^[n] x₀) atTop (nhds x₂) ∧
       ¬ Tendsto (fun n ↦ (diagMapF 18 (LHat2 18))^[n] x₀) atTop (nhds x₁)) := by
  have h17 : (17 : ℝ) < 18 := by norm_num
  obtain ⟨x₁, x₂, hx₂, hlt12, hset, hd₁, _⟩ := fixedPt_type_diagMapF_case2b h17 rfl
  obtain ⟨x₁', x₂', hx₁', hlt12', hset', _, hconv₂⟩ := tendsto_iterate_diagMapF_case2b h17 rfl
  obtain ⟨rfl, rfl⟩ := pair_eq_of_lt (hset.symm.trans hset') hlt12 hlt12'
  have hfix₁ : IsFixedPt (diagMapF 18 (LHat2 18)) x₁ :=
    (show x₁ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF 18 (LHat2 18)) x} by rw [hset]; simp).2
  have hfix₂ : IsFixedPt (diagMapF 18 (LHat2 18)) x₂ :=
    (show x₂ ∈ {x ∈ Ioi (0 : ℝ) | IsFixedPt (diagMapF 18 (LHat2 18)) x} by rw [hset]; simp).2
  have hd₂ : deriv (diagMapF 18 (LHat2 18)) x₂ ≠ 1 :=
    deriv_diagMapF_ne_one_of_two_fixedPts h17 hx₂ hx₁' hlt12.ne'
      LHat2_eighteen_ne hfix₂ hfix₁ hd₁
  let x₀ := (x₁ + x₂) / 2
  have hx₀ : x₀ ∈ Ioo x₁ x₂ := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have ht₂ : Tendsto (fun n ↦ (diagMapF 18 (LHat2 18))^[n] x₀) atTop (nhds x₂) :=
    hconv₂ x₀ hx₀.1
  refine ⟨x₁, x₂, hx₁', hlt12, hset, hd₁, hd₂, hx₀, ht₂, fun ht₁ ↦ hlt12.ne ?_⟩
  exact tendsto_nhds_unique ht₁ ht₂

end DiagSwapCounterexamples

/-! ### 3. Theorem 5 Boundary Counterexample on $A_{1,2}$ (Line 1513) -/

section Theorem5A12Counterexample

private lemma fixedPtX1_six_twenty_props :
    (6, 20) ∈ regionA12 ∧
    0 < fixedPtX1 6 20 ∧
    fixedPtX1 6 20 < 1 ∧
    IsFixedPt (opWSym 6 20) (symFixedPt1 6 20) ∧
    symFixedPt1 6 20 ≠ asymFixedPt2 6 20 := by
  have hA12 : (6, 20) ∈ regionA12 := by
    rw [mem_regionA12_iff]; right; right; right; right; norm_num
  obtain ⟨hset, _, hnodup⟩ :=
    (fixedPoints_opWSym (by norm_num : (0 : ℝ) < 6) (by norm_num : (0 : ℝ) < 20)
      (by norm_num)).2.1 hA12
  have hmem : symFixedPt1 6 20 ∈ {z ∈ R2Pos | IsFixedPt (opWSym 6 20) z} := by
    rw [hset]; simp
  have hx1_pos : 0 < fixedPtX1 6 20 := by
    have hp := (mem_r2Pos_iff _).mp hmem.1
    rw [symFixedPt1_def] at hp; exact hp.1
  have hfix_diag : IsFixedPt (diagMapF 6 20) (fixedPtX1 6 20) := by
    rw [← isFixedPt_opWSym_diag_iff, ← symFixedPt1_def]; exact hmem.2
  have hx1_lt_one : fixedPtX1 6 20 < 1 := by
    by_contra hge
    push Not at hge
    have hf : (20 : ℝ) * ((1 + fixedPtX1 6 20) / (1 + 6 + 2 * fixedPtX1 6 20)) ^ 2 =
        fixedPtX1 6 20 := by
      simpa only [IsFixedPt, diagMapF_apply] using hfix_diag
    rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 (by linarith))] at hf
    set x := fixedPtX1 6 20
    have hid : (x - 1) * (4 * x ^ 2 + 12 * x + 21) + 1 =
        x * (1 + 6 + 2 * x) ^ 2 - 20 * (1 + x) ^ 2 := by ring
    nlinarith
  have hne : symFixedPt1 6 20 ≠ asymFixedPt2 6 20 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnodup
    exact hnodup.1.2
  exact ⟨hA12, hx1_pos, hx1_lt_one, hmem.2, hne⟩

private noncomputable def rawJacSixTwenty (u v : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((2 * 20 * (1 + u) * (6 + v) / (1 + 6 + u + v) ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
   (-2 * 20 * (1 + u) ^ 2 / (1 + 6 + u + v) ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
  ((-2 * 20 * (1 + v) ^ 2 / (1 + 6 + u + v) ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
   (2 * 20 * (1 + v) * (6 + u) / (1 + 6 + u + v) ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma hasFDerivAt_opWSym_six_twenty {u v : ℝ} (hD : 1 + 6 + u + v ≠ 0) :
    HasFDerivAt (opWSym 6 20) (rawJacSixTwenty u v) (u, v) := by
  have h1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))
  have h2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))
  have hinv := (hasDerivAt_inv (𝕜 := ℝ) hD).comp_hasFDerivAt (u, v) ((h1.const_add (1 + 6)).add h2)
  let D := 1 + 6 + u + v
  have hq1 := (h1.const_add (1 : ℝ)).mul hinv
  have hq2 := (h2.const_add (1 : ℝ)).mul hinv
  have heq : opWSym 6 20 = fun w : ℝ × ℝ ↦
      (20 * ((1 + w.1) / (1 + 6 + w.1 + w.2)) ^ 2,
       20 * ((1 + w.2) / (1 + 6 + w.1 + w.2)) ^ 2) := by
    ext w <;> simp [opWSym_fst, opWSym_snd]
  rw [heq]
  refine HasFDerivAt.prodMk ?_ ?_
  · convert ((hq1.mul hq1).const_mul (20 : ℝ)).congr_fderiv ?_ using 2
    · simp [div_eq_mul_inv, sq]
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
      dsimp [D, rawJacSixTwenty]; simp; field_simp [hD]; ring
  · convert ((hq2.mul hq2).const_mul (20 : ℝ)).congr_fderiv ?_ using 2
    · simp [div_eq_mul_inv, sq]
    · refine ContinuousLinearMap.ext fun ⟨dx, dy⟩ ↦ ?_
      dsimp [D, rawJacSixTwenty]; simp; field_simp [hD]; ring

private lemma eig_six_twenty_bounds {x₁ : ℝ} (hx₁_pos : 0 < x₁) (hx₁_lt : x₁ < 1) :
    let r₁ := 10 * x₁ / ((7 + 2 * x₁) * (1 + x₁))
    let r₂ := 2 * x₁ / (1 + x₁)
    0 < r₁ ∧ r₁ < 1 ∧ 0 < r₂ ∧ r₂ < 1 := by
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · rw [div_lt_one (by positivity)]
    nlinarith [sq_nonneg (x₁ - 1 / 4)]
  · rw [div_lt_one (by linarith)]
    linarith

private lemma isPlanarAttractingFixedPt_symFixedPt1_six_twenty :
    Dynamics.IsPlanarAttractingFixedPt (opWSym 6 20) (symFixedPt1 6 20) := by
  obtain ⟨_, hx₁_pos, hx₁_lt, hfix, _⟩ := fixedPtX1_six_twenty_props
  set x₁ := fixedPtX1 6 20
  rw [symFixedPt1_def] at hfix ⊢
  have hpos : (x₁, x₁) ∈ R2Pos := (mem_r2Pos_iff _).mpr ⟨hx₁_pos, hx₁_pos⟩
  have hJ := planarJacobianMatrix_opWSym_eq (by norm_num) hpos hfix
  let a := 2 * x₁ * (6 + x₁) / ((7 + 2 * x₁) * (1 + x₁))
  let b := -2 * x₁ / (7 + 2 * x₁)
  let r₁ := 10 * x₁ / ((7 + 2 * x₁) * (1 + x₁))
  let r₂ := 2 * x₁ / (1 + x₁)
  obtain ⟨hr1_pos, hr1_lt, hr2_pos, hr2_lt⟩ := eig_six_twenty_bounds hx₁_pos hx₁_lt
  have hD : 7 + 2 * x₁ ≠ 0 := by linarith
  have hx1 : 1 + x₁ ≠ 0 := by linarith
  have hab1 : a + b = r₁ := by dsimp [a, b, r₁]; field_simp [hD, hx1]; ring
  have hab2 : a - b = r₂ := by dsimp [a, b, r₂]; field_simp [hD, hx1]; ring
  have htr : a + a = r₁ + r₂ := by linarith
  have hdet : a * a - b * b = r₁ * r₂ := by
    calc a * a - b * b = (a + b) * (a - b) := by ring
      _ = r₁ * r₂ := by rw [hab1, hab2]
  have hB : Dynamics.planarCharPolyB (opWSym 6 20) (x₁, x₁) = -(r₁ + r₂) := by
    rw [Dynamics.planarCharPolyB_apply, Matrix.trace_fin_two, hJ,
      jacobianOpWSym_zero_zero, jacobianOpWSym_one_one]
    have ha_eq : 2 * x₁ * (6 + x₁) / ((1 + 6 + x₁ + x₁) * (1 + x₁)) = a := by
      dsimp [a]; ring_nf
    rw [ha_eq, htr]
  have hC : Dynamics.planarCharPolyC (opWSym 6 20) (x₁, x₁) = r₁ * r₂ := by
    rw [Dynamics.planarCharPolyC_apply, Matrix.det_fin_two, hJ,
      jacobianOpWSym_zero_zero, jacobianOpWSym_zero_one,
      jacobianOpWSym_one_zero, jacobianOpWSym_one_one]
    have ha_eq : 2 * x₁ * (6 + x₁) / ((1 + 6 + x₁ + x₁) * (1 + x₁)) = a := by
      dsimp [a]; ring_nf
    have hb_eq : -2 * x₁ / (1 + 6 + x₁ + x₁) = b := by dsimp [b]; ring_nf
    rw [ha_eq, hb_eq, hdet]
  rw [Dynamics.isPlanarAttractingFixedPt_iff_jury hfix
    (differentiableAt_opWSym (by linarith)),
    Dynamics.monicQuadraticEval_one, Dynamics.monicQuadraticEval_neg_one, hB, hC]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma exists_mNeg_tendsto_symFixedPt1_six_twenty :
    ∃ v₀ ∈ MNeg,
      Tendsto (fun n ↦ (opWSym 6 20)^[n] v₀) atTop (nhds (symFixedPt1 6 20)) := by
  obtain ⟨_, hx₁_pos, hx₁_lt, hfix, _⟩ := fixedPtX1_six_twenty_props
  set x₁ := fixedPtX1 6 20
  let p : ℝ × ℝ := (x₁, x₁)
  rw [symFixedPt1_def] at hfix ⊢
  let a := 2 * x₁ * (6 + x₁) / ((7 + 2 * x₁) * (1 + x₁))
  let b := -2 * x₁ / (7 + 2 * x₁)
  let r₁ := 10 * x₁ / ((7 + 2 * x₁) * (1 + x₁))
  let r₂ := 2 * x₁ / (1 + x₁)
  obtain ⟨hr1_pos, hr1_lt, hr2_pos, hr2_lt⟩ := eig_six_twenty_bounds hx₁_pos hx₁_lt
  have hD : 7 + 2 * x₁ ≠ 0 := by linarith
  have hx1 : 1 + x₁ ≠ 0 := by linarith
  have hab1 : a + b = r₁ := by dsimp [a, b, r₁]; field_simp [hD, hx1]; ring
  have hab2 : a - b = r₂ := by dsimp [a, b, r₂]; field_simp [hD, hx1]; ring
  have hfix_sq : 20 * (1 + x₁) ^ 2 = x₁ * (7 + 2 * x₁) ^ 2 := by
    have hf := congr_arg Prod.fst hfix
    simp only [opWSym_fst] at hf
    have hden7 : 1 + 6 + x₁ + x₁ = 7 + 2 * x₁ := by ring
    rw [hden7, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 2 hD)] at hf
    linarith
  have hJp : ∀ h : ℝ × ℝ, rawJacSixTwenty x₁ x₁ h = (a * h.1 + b * h.2, b * h.1 + a * h.2) := by
    intro h
    have h7 : 1 + 6 + x₁ + x₁ = 7 + 2 * x₁ := by ring
    have ha' : 2 * 20 * (1 + x₁) * (6 + x₁) / (1 + 6 + x₁ + x₁) ^ 3 = a := by
      rw [h7]; dsimp [a]; rw [div_eq_div_iff (pow_ne_zero 3 hD) (mul_ne_zero hD hx1)]
      linear_combination (2 * (6 + x₁) * (7 + 2 * x₁)) * hfix_sq
    have hb' : -(2 * 20 * (1 + x₁) ^ 2) / (1 + 6 + x₁ + x₁) ^ 3 = b := by
      rw [h7]; dsimp [b]; rw [div_eq_div_iff (pow_ne_zero 3 hD) hD]
      linear_combination (-2 * (7 + 2 * x₁)) * hfix_sq
    ext <;> simp [rawJacSixTwenty, ha', hb']
  let q := max r₁ r₂
  have ⟨hq_nn, hq_lt⟩ : 0 ≤ q ∧ q < 1 :=
    ⟨le_max_of_le_left hr1_pos.le, max_lt hr1_lt hr2_lt⟩
  let q' := (q + 1) / 2
  have ⟨hq'_nn, hq'_lt⟩ : 0 ≤ q' ∧ q' < 1 := ⟨by dsimp [q']; linarith, by dsimp [q']; linarith⟩
  let ε := (q' - q) / 8
  have hε_pos : 0 < ε := by dsimp [ε, q']; linarith
  let jacEnt : ℝ × ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun w ↦
    ((2 * 20 * (1 + w.1) * (6 + w.2) / (1 + 6 + w.1 + w.2) ^ 3,
      -2 * 20 * (1 + w.1) ^ 2 / (1 + 6 + w.1 + w.2) ^ 3),
     (-2 * 20 * (1 + w.2) ^ 2 / (1 + 6 + w.1 + w.2) ^ 3,
      2 * 20 * (1 + w.2) * (6 + w.1) / (1 + 6 + w.1 + w.2) ^ 3))
  have hdiv : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      ContinuousAt (fun w : ℝ × ℝ ↦ f w / (1 + 6 + w.1 + w.2) ^ 3) p := fun _ hf ↦
    hf.continuousAt.div
      (by fun_prop : Continuous fun w : ℝ × ℝ ↦ (1 + 6 + w.1 + w.2) ^ 3).continuousAt
      (pow_ne_zero 3 (by dsimp [p]; linarith))
  have hcont : ContinuousAt jacEnt p :=
    ((hdiv _ (by fun_prop)).prodMk (hdiv _ (by fun_prop))).prodMk
      ((hdiv _ (by fun_prop)).prodMk (hdiv _ (by fun_prop)))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp
    ((hcont.eventually (Metric.ball_mem_nhds _ hε_pos)).and
      (isOpen_Ioi.prod isOpen_Ioi |>.mem_nhds ⟨hx₁_pos, hx₁_pos⟩))
  let δ := min (r₀ / 2) x₁
  have hδ_pos : 0 < δ := lt_min (by positivity) hx₁_pos
  let wN : ℝ × ℝ → ℝ := fun h ↦ max |h.1 + h.2| |h.1 - h.2|
  have hwN_nn : ∀ h : ℝ × ℝ, 0 ≤ wN h := fun _ ↦ le_max_of_le_left (abs_nonneg _)
  have hcoord_le : ∀ h : ℝ × ℝ, |h.1| ≤ wN h ∧ |h.2| ≤ wN h := fun h ↦ by
    have hm1 : |h.1 + h.2| ≤ wN h := le_max_left _ _
    have hm2 : |h.1 - h.2| ≤ wN h := le_max_right _ _
    have h1 : |2 * h.1| ≤ 2 * wN h := by
      have := (abs_add_le (h.1 + h.2) (h.1 - h.2)).trans (add_le_add hm1 hm2)
      rw [show h.1 + h.2 + (h.1 - h.2) = 2 * h.1 by ring] at this
      linarith
    have h2 : |2 * h.2| ≤ 2 * wN h := by
      have := (abs_sub (h.1 + h.2) (h.1 - h.2)).trans (add_le_add hm1 hm2)
      rw [show h.1 + h.2 - (h.1 - h.2) = 2 * h.2 by ring] at this
      linarith
    rw [abs_mul, abs_of_pos two_pos] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hstep : ∀ z : ℝ × ℝ, wN (z - p) < δ → wN (opWSym 6 20 z - p) ≤ q' * wN (z - p) := by
    intro z hz
    let seg : ℝ → ℝ × ℝ := fun s ↦ p + s • (z - p)
    have hseg_ball : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ Metric.ball p r₀ := fun s hs ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : seg s - p = s • (z - p) := add_sub_cancel_left p _
      rw [hsub, Prod.norm_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      have hs1 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      have hc := hcoord_le (z - p)
      have hδr : δ ≤ r₀ / 2 := min_le_left _ _
      rw [max_lt_iff]
      exact ⟨by nlinarith [abs_nonneg s, abs_nonneg (z - p).1],
        by nlinarith [abs_nonneg s, abs_nonneg (z - p).2]⟩
    have hD_seg : ∀ s ∈ Icc (0 : ℝ) 1, 1 + 6 + (seg s).1 + (seg s).2 ≠ 0 := fun s hs ↦ by
      have hm := (hr₀_ball (hseg_ball s hs)).2
      have h1 : 0 < (seg s).1 := hm.1
      have h2 : 0 < (seg s).2 := hm.2
      linarith
    have hjac_bound : ∀ s ∈ Icc (0 : ℝ) 1,
        wN (rawJacSixTwenty (seg s).1 (seg s).2 (z - p)) ≤ q' * wN (z - p) := fun s hs ↦ by
      have hb := (hr₀_ball (hseg_ball s hs)).1
      generalize hw_eq : seg s = w at hb
      rw [Prod.dist_eq, max_lt_iff] at hb
      obtain ⟨hb1, hb2⟩ := hb
      rw [Prod.dist_eq, max_lt_iff] at hb1
      rw [Prod.dist_eq, max_lt_iff] at hb2
      rw [Real.dist_eq] at hb1 hb2
      let dV := rawJacSixTwenty w.1 w.2 (z - p) - rawJacSixTwenty x₁ x₁ (z - p)
      have hraw : ∀ u : ℝ × ℝ, rawJacSixTwenty u.1 u.2 (z - p) =
          ((jacEnt u).1.1 * (z - p).1 + (jacEnt u).1.2 * (z - p).2,
           (jacEnt u).2.1 * (z - p).1 + (jacEnt u).2.2 * (z - p).2) := fun u ↦ by
        ext <;> simp [rawJacSixTwenty, jacEnt]
      have hdV_coords : |dV.1| ≤ 2 * ε * wN (z - p) ∧ |dV.2| ≤ 2 * ε * wN (z - p) := by
        have hc := hcoord_le (z - p)
        have hlin : ∀ α β, |α| < ε → |β| < ε →
            |α * (z - p).1 + β * (z - p).2| ≤ 2 * ε * wN (z - p) := fun α β hα hβ ↦ by
          have := (abs_add_le (α * (z - p).1) (β * (z - p).2)).trans (by rw [abs_mul, abs_mul])
          nlinarith [abs_nonneg (z - p).1, abs_nonneg (z - p).2]
        have hdV1 : dV.1 = ((jacEnt w).1.1 - (jacEnt p).1.1) * (z - p).1 +
            ((jacEnt w).1.2 - (jacEnt p).1.2) * (z - p).2 := by
          dsimp [dV, p]; rw [hraw w, hraw (x₁, x₁)]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        have hdV2 : dV.2 = ((jacEnt w).2.1 - (jacEnt p).2.1) * (z - p).1 +
            ((jacEnt w).2.2 - (jacEnt p).2.2) * (z - p).2 := by
          dsimp [dV, p]; rw [hraw w, hraw (x₁, x₁)]; simp only [Prod.fst_sub, Prod.snd_sub]; ring
        rw [hdV1, hdV2]
        exact ⟨hlin _ _ hb1.1 hb1.2, hlin _ _ hb2.1 hb2.2⟩
      have hJp_sum : (rawJacSixTwenty x₁ x₁ (z - p)).1 + (rawJacSixTwenty x₁ x₁ (z - p)).2 =
          r₁ * ((z - p).1 + (z - p).2) := by
        rw [hJp]; linear_combination ((z - p).1 + (z - p).2) * hab1
      have hJp_diff : (rawJacSixTwenty x₁ x₁ (z - p)).1 - (rawJacSixTwenty x₁ x₁ (z - p)).2 =
          r₂ * ((z - p).1 - (z - p).2) := by
        rw [hJp]; linear_combination ((z - p).1 - (z - p).2) * hab2
      have hqp_nonneg : 0 ≤ (q' - q) * wN (z - p) :=
        mul_nonneg (by dsimp [q']; linarith) (hwN_nn _)
      have h1 : |(rawJacSixTwenty w.1 w.2 (z - p)).1 + (rawJacSixTwenty w.1 w.2 (z - p)).2| ≤
          q' * wN (z - p) := by
        have heq : (rawJacSixTwenty w.1 w.2 (z - p)).1 + (rawJacSixTwenty w.1 w.2 (z - p)).2 =
            r₁ * ((z - p).1 + (z - p).2) + (dV.1 + dV.2) := by
          rw [← hJp_sum]; dsimp [dV]; ring
        have hmul1 : |r₁ * ((z - p).1 + (z - p).2)| = r₁ * |(z - p).1 + (z - p).2| := by
          rw [abs_mul, abs_of_pos hr1_pos]
        have htri := (abs_add_le (r₁ * ((z - p).1 + (z - p).2)) (dV.1 + dV.2)).trans
          (add_le_add hmul1.le (abs_add_le dV.1 dV.2))
        have hq1 : r₁ * |(z - p).1 + (z - p).2| ≤ q * wN (z - p) :=
          mul_le_mul (le_max_left r₁ r₂) (le_max_left _ _) (abs_nonneg _) hq_nn
        rw [heq]
        dsimp [ε] at hdV_coords
        linarith [hdV_coords.1, hdV_coords.2]
      have h2 : |(rawJacSixTwenty w.1 w.2 (z - p)).1 - (rawJacSixTwenty w.1 w.2 (z - p)).2| ≤
          q' * wN (z - p) := by
        have heq : (rawJacSixTwenty w.1 w.2 (z - p)).1 - (rawJacSixTwenty w.1 w.2 (z - p)).2 =
            r₂ * ((z - p).1 - (z - p).2) + (dV.1 - dV.2) := by
          rw [← hJp_diff]; dsimp [dV]; ring
        have hmul2 : |r₂ * ((z - p).1 - (z - p).2)| = r₂ * |(z - p).1 - (z - p).2| := by
          rw [abs_mul, abs_of_pos hr2_pos]
        have htri := (abs_add_le (r₂ * ((z - p).1 - (z - p).2)) (dV.1 - dV.2)).trans
          (add_le_add hmul2.le (abs_sub dV.1 dV.2))
        have hq2 : r₂ * |(z - p).1 - (z - p).2| ≤ q * wN (z - p) :=
          mul_le_mul (le_max_right r₁ r₂) (le_max_right _ _) (abs_nonneg _) hq_nn
        rw [heq]
        dsimp [ε] at hdV_coords
        linarith [hdV_coords.1, hdV_coords.2]
      exact max_le h1 h2
    have hmvt : ∀ (c₁ c₂ : ℝ), |c₁| ≤ 1 → |c₂| ≤ 1 →
        |c₁ * (opWSym 6 20 z - p).1 + c₂ * (opWSym 6 20 z - p).2| ≤ q' * wN (z - p) := by
      intro c₁ c₂ hc1 hc2
      let L₀ : (ℝ × ℝ) →L[ℝ] ℝ :=
        c₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + c₂ • ContinuousLinearMap.snd ℝ ℝ ℝ
      have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t ↦ L₀ (opWSym 6 20 (seg t)))
          (L₀ (rawJacSixTwenty (seg s).1 (seg s).2 (z - p))) s := fun s hs ↦
        L₀.hasFDerivAt.comp_hasDerivAt s
          ((hasFDerivAt_opWSym_six_twenty (hD_seg s hs)).comp_hasDerivAt s
            (by simpa [seg] using ((hasDerivAt_id s).smul_const (z - p)).const_add p))
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t ↦ L₀ (opWSym 6 20 (seg t))) zero_lt_one
        (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hd s (Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      have hev : L₀ (opWSym 6 20 (seg 1)) - L₀ (opWSym 6 20 (seg 0)) =
          c₁ * (opWSym 6 20 z - p).1 + c₂ * (opWSym 6 20 z - p).2 := by
        rw [show seg 0 = p by dsimp [seg]; simp, show seg 1 = z by dsimp [seg]; simp, hfix]
        simp only [L₀, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, Prod.fst_sub, Prod.snd_sub]
        ring
      rw [sub_zero, div_one, hev, (hd c (Ioo_subset_Icc_self hc)).deriv] at hslope
      rw [← hslope]
      let v := rawJacSixTwenty (seg c).1 (seg c).2 (z - p)
      have hv_eq : L₀ v = ((c₁ + c₂) / 2) * (v.1 + v.2) + ((c₁ - c₂) / 2) * (v.1 - v.2) := by
        simp only [L₀, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul]
        ring
      rw [hv_eq]
      have htri : |((c₁ + c₂) / 2) * (v.1 + v.2) + ((c₁ - c₂) / 2) * (v.1 - v.2)| ≤
          |(c₁ + c₂) / 2| * |v.1 + v.2| + |(c₁ - c₂) / 2| * |v.1 - v.2| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
      have hcoeff : |(c₁ + c₂) / 2| + |(c₁ - c₂) / 2| ≤ 1 := by
        rcases abs_cases c₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          rcases abs_cases c₂ with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
          rcases abs_cases ((c₁ + c₂) / 2) with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
          rcases abs_cases ((c₁ - c₂) / 2) with ⟨h4, _⟩ | ⟨h4, _⟩ <;> linarith
      have hvb : wN v ≤ q' * wN (z - p) := hjac_bound c (Ioo_subset_Icc_self hc)
      have hv1 : |v.1 + v.2| ≤ q' * wN (z - p) := (le_max_left _ _).trans hvb
      have hv2 : |v.1 - v.2| ≤ q' * wN (z - p) := (le_max_right _ _).trans hvb
      nlinarith [abs_nonneg ((c₁ + c₂) / 2), abs_nonneg ((c₁ - c₂) / 2),
        abs_nonneg (v.1 + v.2), abs_nonneg (v.1 - v.2), hwN_nn (z - p)]
    exact max_le
      (by simpa using hmvt 1 1 (by norm_num) (by norm_num))
      (by simpa [sub_eq_add_neg] using hmvt 1 (-1) (by norm_num) (by norm_num))
  let v₀ : ℝ × ℝ := (x₁, x₁ + δ / 2)
  have hv₀_y : 0 < v₀.2 := by dsimp [v₀]; linarith
  have hv₀_lt : v₀.1 < v₀.2 := by dsimp [v₀]; linarith
  have hv₀_mneg : v₀ ∈ MNeg :=
    (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr ⟨hx₁_pos, hv₀_y⟩, hv₀_lt⟩
  have hv₀_wN : wN (v₀ - p) < δ := by
    have : wN (v₀ - p) = δ / 2 := by
      dsimp [wN, v₀, p]
      rw [show x₁ - x₁ + (x₁ + δ / 2 - x₁) = δ / 2 by ring,
        show x₁ - x₁ - (x₁ + δ / 2 - x₁) = -(δ / 2) by ring,
        abs_neg, abs_of_pos (by positivity), max_self]
    linarith
  have hiter : ∀ n : ℕ, wN ((opWSym 6 20)^[n] v₀ - p) ≤ q' ^ n * wN (v₀ - p) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hn_lt : wN ((opWSym 6 20)^[n] v₀ - p) < δ := ih.trans_lt
        ((mul_le_of_le_one_left (hwN_nn _) (pow_le_one₀ hq'_nn hq'_lt.le)).trans_lt hv₀_wN)
      exact (hstep _ hn_lt).trans ((mul_le_mul_of_nonneg_left ih hq'_nn).trans_eq (by ring))
  refine ⟨v₀, hv₀_mneg, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq'_nn hq'_lt).mul_const (wN (v₀ - p)))
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
  have hc := hcoord_le ((opWSym 6 20)^[n] v₀ - p)
  exact ⟨hc.1.trans (hiter n), hc.2.trans (hiter n)⟩

/-- Counterexample to Theorem 5 (line 1513) on the boundary line
`L = 4 * (θ - 1)`, `θ > 5` inside `regionA12`: at `(θ, L) = (6, 20) ∈ regionA12`,
`symFixedPt1 6 20 = (x₁, x₁)` has `0 < x₁ < 1` (`diagMapF 6 20 1 = 20 / 9 ^ 2 < 1`), is an
attracting planar equilibrium (`Dynamics.IsPlanarAttractingFixedPt`), and attracts a point
`v₀ ∈ MNeg` (`v₀ ∉ {asymFixedPt2 6 20}`), refuting `lim_{n → ∞} W^n(v₀) = p₂` for all
`v₀ ∈ MNeg`. -/
theorem erratum_theorem5_A12_boundary_counterexample :
    (6, 20) ∈ regionA12 ∧
    0 < fixedPtX1 6 20 ∧
    fixedPtX1 6 20 < 1 ∧
    Dynamics.IsPlanarAttractingFixedPt (opWSym 6 20) (symFixedPt1 6 20) ∧
    symFixedPt1 6 20 ≠ asymFixedPt2 6 20 ∧
    ∃ v₀ ∈ MNeg,
      Tendsto (fun n ↦ (opWSym 6 20)^[n] v₀) atTop (nhds (symFixedPt1 6 20)) ∧
      ¬ Tendsto (fun n ↦ (opWSym 6 20)^[n] v₀) atTop (nhds (asymFixedPt2 6 20)) := by
  obtain ⟨hA12, hx1_pos, hx1_lt, _, hne⟩ := fixedPtX1_six_twenty_props
  obtain ⟨v₀, hv₀, ht⟩ := exists_mNeg_tendsto_symFixedPt1_six_twenty
  exact ⟨hA12, hx1_pos, hx1_lt, isPlanarAttractingFixedPt_symFixedPt1_six_twenty, hne,
    v₀, hv₀, ht, fun ht2 ↦ hne (tendsto_nhds_unique ht ht2)⟩

end Theorem5A12Counterexample

/-! ### 4. Theorem 5 Southeast Basin/Repulsion Counterexamples on $A_{1,4}$ (Lines 1515–1516) -/

section Theorem5A14Counterexamples

/-- For `0 < θ` and `0 < L`, the symmetric operator `opWSym θ L` is competitive (monotone with
respect to `Dynamics.SouthEastLE`) on `R2Pos` (`main.tex`, Lemma 8). -/
theorem isCompetitiveOn_opWSym {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    Dynamics.IsCompetitiveOn (opWSym θ L) R2Pos := by
  rw [Dynamics.isCompetitiveOn_iff]
  intro z₁ hz₁ z₂ hz₂ hse
  obtain ⟨hx₁, hy₁⟩ := (mem_r2Pos_iff _).mp hz₁
  obtain ⟨hx₂, hy₂⟩ := (mem_r2Pos_iff _).mp hz₂
  obtain ⟨hx_le, hy_ge⟩ := Dynamics.southEastLE_iff.mp hse
  have hfst : ∀ a₁ b₁ a₂ b₂ : ℝ, 0 < a₁ → 0 < b₁ → 0 < a₂ → 0 < b₂ →
      a₁ ≤ a₂ → b₂ ≤ b₁ → (opWSym θ L (a₁, b₁)).1 ≤ (opWSym θ L (a₂, b₂)).1 := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ ha₂ hb₂ ha hb
    simp only [opWSym_fst]
    refine mul_le_mul_of_nonneg_left (sq_le_sq.mpr ?_) hL.le
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity),
      div_le_div_iff₀ (by linarith) (by linarith)]
    have hid : (1 + a₁) * (1 + θ + a₂ + b₂) - (1 + a₂) * (1 + θ + a₁ + b₁) =
        (1 + a₁) * (b₂ - b₁) + (θ + b₁) * (a₁ - a₂) := by ring
    nlinarith
  rw [Dynamics.southEastLE_iff]
  refine ⟨hfst z₁.1 z₁.2 z₂.1 z₂.2 hx₁ hy₁ hx₂ hy₂ hx_le hy_ge, ?_⟩
  have hsw1 : (opWSym θ L (z₁.2, z₁.1)).1 = (opWSym θ L (z₁.1, z₁.2)).2 :=
    congr_arg Prod.fst (opWSym_swap θ L z₁.1 z₁.2)
  have hsw2 : (opWSym θ L (z₂.2, z₂.1)).1 = (opWSym θ L (z₂.1, z₂.2)).2 :=
    congr_arg Prod.fst (opWSym_swap θ L z₂.1 z₂.2)
  change (opWSym θ L (z₂.1, z₂.2)).2 ≤ (opWSym θ L (z₁.1, z₁.2)).2
  rw [← hsw1, ← hsw2]
  exact hfst z₂.2 z₂.1 z₁.2 z₁.1 hy₂ hx₂ hy₁ hx₁ hy_ge hx_le

private lemma southEastLE_iterate_opWSym {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ∈ R2Pos) (hz₂ : z₂ ∈ R2Pos)
    (hse : Dynamics.SouthEastLE z₁ z₂) (n : ℕ) :
    Dynamics.SouthEastLE ((opWSym θ L)^[n] z₁) ((opWSym θ L)^[n] z₂) := by
  have hcomp := isCompetitiveOn_opWSym hθ hL
  have hmaps := mapsTo_opWSym_R2Pos hθ hL
  induction n with
  | zero => exact hse
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (Dynamics.isCompetitiveOn_iff.mp hcomp) (hmaps.iterate n hz₁) (hmaps.iterate n hz₂) ih

/-- Existence of the two ordered asymmetric fixed points `p₂, p₄ ∈ MNeg` with `p₂ ≺_{se} p₄`
(`p₂.1 < p₄.1` and `p₄.2 < p₂.2`) for every `(θ, L) ∈ regionA14`. -/
theorem exists_asymFixedPts_regionA14 {θ L : ℝ} (hp : (θ, L) ∈ regionA14) :
    ∃ p₂ p₄ : ℝ × ℝ,
      p₂ ∈ MNeg ∧ IsFixedPt (opWSym θ L) p₂ ∧
      p₄ ∈ MNeg ∧ IsFixedPt (opWSym θ L) p₄ ∧
      p₂.1 < p₄.1 ∧ p₄.2 < p₂.2 := by
  have h17_9 := seventeen_lt_nine_add_eight_sqrt_two
  rw [mem_regionA14_iff] at hp
  have hθ5 : 5 < θ := by rcases hp with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> linarith
  have h4L : 4 * (θ - 1) < L := by rcases hp with ⟨h, _, _, _⟩ | ⟨h, _, _⟩ <;> exact h
  have hLsq : L < (θ + 3) ^ 2 / 4 := by
    rcases hp with ⟨_, h, _, _⟩ | ⟨_, h, h9⟩
    · exact h
    · exact h.trans (LHat1_lt_sq_add_three_div_four h9)
  have hθ0 : 0 < θ := by linarith
  have hL : 0 < L := by linarith
  have hsL := Real.sqrt_pos.mpr hL
  have hsD := Real.sqrt_pos.mpr (by linarith : 0 < L - 4 * (θ - 1))
  have hsL2 := Real.sq_sqrt hL.le
  have hsD2 := Real.sq_sqrt (by linarith : 0 ≤ L - 4 * (θ - 1))
  let ξ₁ := (Real.sqrt L + Real.sqrt (L - 4 * (θ - 1))) / 2
  let ξ₂ := (Real.sqrt L - Real.sqrt (L - 4 * (θ - 1))) / 2
  have hξ2_gt2 : 2 < ξ₂ := by
    have : 4 < Real.sqrt L := by nlinarith
    have : 2 * Real.sqrt L < θ + 3 := by nlinarith
    have : Real.sqrt (L - 4 * (θ - 1)) < Real.sqrt L - 4 := by nlinarith
    dsimp [ξ₂]; linarith
  have hξ_lt : ξ₂ < ξ₁ := by dsimp [ξ₁, ξ₂]; linarith
  have hξ_eq : ∀ ξ : ℝ, ξ = ξ₁ ∨ ξ = ξ₂ → ξ ^ 2 - Real.sqrt L * ξ + (θ - 1) = 0 := by
    rintro ξ (rfl | rfl) <;> dsimp [ξ₁, ξ₂] <;>
      linear_combination (1 / 4 : ℝ) * hsD2 - (1 / 4 : ℝ) * hsL2
  have hbranch : ∀ ξ : ℝ, 2 < ξ → ξ ^ 2 - Real.sqrt L * ξ + (θ - 1) = 0 →
      ∃ u v : ℝ, 0 < v ∧ v < 1 ∧ 1 < u ∧ u * v = 1 ∧ u + v = ξ ∧
        (v ^ 2, u ^ 2) ∈ MNeg ∧ IsFixedPt (opWSym θ L) (v ^ 2, u ^ 2) := by
    intro ξ hξ2 hq
    have hrad_pos : 0 < ξ ^ 2 - 4 := by nlinarith
    have hr_pos := Real.sqrt_pos.mpr hrad_pos
    have hr2 := Real.sq_sqrt hrad_pos.le
    let u := (ξ + Real.sqrt (ξ ^ 2 - 4)) / 2
    let v := (ξ - Real.sqrt (ξ ^ 2 - 4)) / 2
    have huv : u * v = 1 := by dsimp [u, v]; linear_combination -(1 / 4 : ℝ) * hr2
    have hu_gt1 : 1 < u := by dsimp [u]; linarith
    have hv_pos : 0 < v := by nlinarith
    have hv_lt1 : v < 1 := by nlinarith
    have huv_sum : u + v = ξ := by dsimp [u, v]; ring
    have hfix := ((isFixedPt_opWSym_mem_r2Pos_iff hθ0 hL (v ^ 2, u ^ 2)).mpr
      (Or.inr ⟨v, u, hv_pos, by linarith, by linarith, by linarith, rfl,
        by rwa [add_comm v u, huv_sum]⟩)).2
    exact ⟨u, v, hv_pos, hv_lt1, hu_gt1, huv, huv_sum,
      (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr ⟨sq_pos_of_pos hv_pos, by positivity⟩,
        by nlinarith⟩, hfix⟩
  obtain ⟨u₁, v₁, hv₁_pos, hv₁_lt1, hu₁_gt1, huv₁, huv₁_sum, hp₂_mneg, hp₂_fix⟩ :=
    hbranch ξ₁ (hξ2_gt2.trans hξ_lt) (hξ_eq ξ₁ (Or.inl rfl))
  obtain ⟨u₂, v₂, hv₂_pos, hv₂_lt1, hu₂_gt1, huv₂, huv₂_sum, hp₄_mneg, hp₄_fix⟩ :=
    hbranch ξ₂ hξ2_gt2 (hξ_eq ξ₂ (Or.inr rfl))
  have hu₂_lt_u₁ : u₂ < u₁ := by
    have hid : (u₁ - u₂) * (u₁ * u₂ - 1) = u₁ * u₂ * ((u₁ + v₁) - (u₂ + v₂)) := by
      linear_combination -u₂ * huv₁ + u₁ * huv₂
    have hprod : 0 < (u₁ - u₂) * (u₁ * u₂ - 1) := by
      rw [hid]; exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith [pos_of_mul_pos_left hprod (by nlinarith)]
  have hv₁_lt_v₂ : v₁ < v₂ := by
    have hid : (v₂ - v₁) * u₁ = v₂ * (u₁ - u₂) + (u₂ * v₂ - u₁ * v₁) := by ring
    rw [huv₂, huv₁, sub_self, add_zero] at hid
    have hprod : 0 < (v₂ - v₁) * u₁ := hid ▸ mul_pos hv₂_pos (by linarith)
    linarith [pos_of_mul_pos_left hprod (by linarith)]
  exact ⟨(v₁ ^ 2, u₁ ^ 2), (v₂ ^ 2, u₂ ^ 2), hp₂_mneg, hp₂_fix, hp₄_mneg, hp₄_fix,
    by nlinarith, by nlinarith⟩

/-- Counterexamples to Theorem 5 (lines 1515–1516) in `regionA14`:
for any `(θ, L) ∈ regionA14` and the two ordered asymmetric fixed points `p₂, p₄ ∈ MNeg`
(`p₂.1 < p₄.1` and `p₄.2 < p₂.2`, so `p₂ ≺_{se} p₄`):
1. Every `v₀ ∈ MNeg` with `Dynamics.SouthEastLE p₄ v₀` (including all `v₀ ∈ repelSEAbove ... p₄`
   and all `v₀ ∈ basinSEAbove ... p₂` with `p₄ ⪯_{se} v₀`) satisfies
   `Dynamics.SouthEastLE p₄ ((opWSym θ L)^[n] v₀)` for all `n` and hence cannot converge to `p₂`;
   and `v₀ = ((p₄.1 + p₄.2) / 2, p₄.2) ∈ MNeg` is an explicit non-fixed witness.
2. Every `v₀ ∈ MNeg` with `Dynamics.SouthEastLE v₀ p₂` (including all `v₀ ∈ repelSEBelow ... p₂`)
   satisfies `Dynamics.SouthEastLE ((opWSym θ L)^[n] v₀) p₂` for all `n` and hence cannot converge
   to `p₄`; and `v₀ = (p₂.1, p₂.2 + 1) ∈ MNeg` is an explicit non-fixed witness. -/
theorem erratum_theorem5_A14_counterexamples {θ L : ℝ} (hp : (θ, L) ∈ regionA14)
    {p₂ p₄ : ℝ × ℝ} (hp₂ : p₂ ∈ MNeg) (hfix₂ : IsFixedPt (opWSym θ L) p₂)
    (hp₄ : p₄ ∈ MNeg) (hfix₄ : IsFixedPt (opWSym θ L) p₄)
    (h1 : p₂.1 < p₄.1) (h2 : p₄.2 < p₂.2) :
    (∀ v₀ ∈ MNeg, Dynamics.SouthEastLE p₄ v₀ →
      (∀ n : ℕ, Dynamics.SouthEastLE p₄ ((opWSym θ L)^[n] v₀)) ∧
      ¬ Tendsto (fun n ↦ (opWSym θ L)^[n] v₀) atTop (nhds p₂)) ∧
    (∃ v₀ ∈ MNeg, Dynamics.SouthEastLE p₄ v₀ ∧ opWSym θ L v₀ ≠ v₀ ∧
      ¬ Tendsto (fun n ↦ (opWSym θ L)^[n] v₀) atTop (nhds p₂)) ∧
    (∀ v₀ ∈ MNeg, Dynamics.SouthEastLE v₀ p₂ →
      (∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] v₀) p₂) ∧
      ¬ Tendsto (fun n ↦ (opWSym θ L)^[n] v₀) atTop (nhds p₄)) ∧
    (∃ v₀ ∈ MNeg, Dynamics.SouthEastLE v₀ p₂ ∧ opWSym θ L v₀ ≠ v₀ ∧
      ¬ Tendsto (fun n ↦ (opWSym θ L)^[n] v₀) atTop (nhds p₄)) := by
  have h17_9 := seventeen_lt_nine_add_eight_sqrt_two
  have hp' := hp
  rw [mem_regionA14_iff] at hp'
  have hθ5 : 5 < θ := by rcases hp' with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> linarith
  have hθ0 : 0 < θ := by linarith
  have hL0 : 0 < L := by
    have h4L : 4 * (θ - 1) < L := by rcases hp' with ⟨h, _, _, _⟩ | ⟨h, _, _⟩ <;> exact h
    linarith
  have hupper : ∀ v₀ ∈ MNeg, Dynamics.SouthEastLE p₄ v₀ →
      (∀ n : ℕ, Dynamics.SouthEastLE p₄ ((opWSym θ L)^[n] v₀)) ∧
      ¬ Tendsto (fun n ↦ (opWSym θ L)^[n] v₀) atTop (nhds p₂) := by
    intro v₀ hv₀ hse
    have hinv : ∀ n : ℕ, Dynamics.SouthEastLE p₄ ((opWSym θ L)^[n] v₀) := fun n ↦ by
      have h := southEastLE_iterate_opWSym hθ0 hL0 hp₄.1 hv₀.1 hse n
      rwa [hfix₄.iterate n] at h
    refine ⟨hinv, fun ht ↦ ?_⟩
    have ht1 : Tendsto (fun n ↦ ((opWSym θ L)^[n] v₀).1) atTop (nhds p₂.1) :=
      continuous_fst.continuousAt.tendsto.comp ht
    have hle := ge_of_tendsto' ht1 fun n ↦ (Dynamics.southEastLE_iff.mp (hinv n)).1
    linarith
  have hlower : ∀ v₀ ∈ MNeg, Dynamics.SouthEastLE v₀ p₂ →
      (∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] v₀) p₂) ∧
      ¬ Tendsto (fun n ↦ (opWSym θ L)^[n] v₀) atTop (nhds p₄) := by
    intro v₀ hv₀ hse
    have hinv : ∀ n : ℕ, Dynamics.SouthEastLE ((opWSym θ L)^[n] v₀) p₂ := fun n ↦ by
      have h := southEastLE_iterate_opWSym hθ0 hL0 hv₀.1 hp₂.1 hse n
      rwa [hfix₂.iterate n] at h
    refine ⟨hinv, fun ht ↦ ?_⟩
    have ht2 : Tendsto (fun n ↦ ((opWSym θ L)^[n] v₀).2) atTop (nhds p₄.2) :=
      continuous_snd.continuousAt.tendsto.comp ht
    have hge := ge_of_tendsto' ht2 fun n ↦ (Dynamics.southEastLE_iff.mp (hinv n)).2
    linarith
  obtain ⟨hp₄_pos, hp₄_lt⟩ := (mem_mNeg_iff _).mp hp₄
  obtain ⟨hp₄_x, hp₄_y⟩ := (mem_r2Pos_iff _).mp hp₄_pos
  let w₁ : ℝ × ℝ := ((p₄.1 + p₄.2) / 2, p₄.2)
  have hw₁_mneg : w₁ ∈ MNeg :=
    (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr ⟨by dsimp [w₁]; linarith, hp₄_y⟩,
      by dsimp [w₁]; linarith⟩
  have hw₁_se : Dynamics.SouthEastLE p₄ w₁ :=
    Dynamics.southEastLE_iff.mpr ⟨by dsimp [w₁]; linarith, le_rfl⟩
  have hw₁_ne : opWSym θ L w₁ ≠ w₁ := by
    intro heq
    have hsnd : (opWSym θ L w₁).2 = (opWSym θ L p₄).2 := by
      rw [congr_arg Prod.snd heq, hfix₄]
    simp only [opWSym_snd] at hsnd
    have hden1 : 0 < 1 + θ + w₁.1 + p₄.2 := by dsimp [w₁]; linarith
    have hden2 : 0 < 1 + θ + p₄.1 + p₄.2 := by linarith
    have hlt_quot : (1 + p₄.2) / (1 + θ + w₁.1 + p₄.2) <
        (1 + p₄.2) / (1 + θ + p₄.1 + p₄.2) := by
      rw [div_lt_div_iff₀ hden1 hden2]
      dsimp [w₁]; nlinarith
    have hlt_sq : L * ((1 + p₄.2) / (1 + θ + w₁.1 + p₄.2)) ^ 2 <
        L * ((1 + p₄.2) / (1 + θ + p₄.1 + p₄.2)) ^ 2 :=
      mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; exact hlt_quot)) hL0
    linarith
  obtain ⟨hp₂_pos, hp₂_lt⟩ := (mem_mNeg_iff _).mp hp₂
  obtain ⟨hp₂_x, hp₂_y⟩ := (mem_r2Pos_iff _).mp hp₂_pos
  let w₂ : ℝ × ℝ := (p₂.1, p₂.2 + 1)
  have hw₂_mneg : w₂ ∈ MNeg :=
    (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr ⟨hp₂_x, by dsimp [w₂]; linarith⟩,
      by dsimp [w₂]; linarith⟩
  have hw₂_se : Dynamics.SouthEastLE w₂ p₂ :=
    Dynamics.southEastLE_iff.mpr ⟨le_rfl, by dsimp [w₂]; linarith⟩
  have hw₂_ne : opWSym θ L w₂ ≠ w₂ := by
    intro heq
    have hfst : (opWSym θ L w₂).1 = (opWSym θ L p₂).1 := by
      rw [congr_arg Prod.fst heq, hfix₂]
    simp only [opWSym_fst] at hfst
    have hden1 : 0 < 1 + θ + p₂.1 + w₂.2 := by dsimp [w₂]; linarith
    have hden2 : 0 < 1 + θ + p₂.1 + p₂.2 := by linarith
    have hlt_quot : (1 + p₂.1) / (1 + θ + p₂.1 + w₂.2) <
        (1 + p₂.1) / (1 + θ + p₂.1 + p₂.2) := by
      rw [div_lt_div_iff₀ hden1 hden2]
      dsimp [w₂]; nlinarith
    have hlt_sq : L * ((1 + p₂.1) / (1 + θ + p₂.1 + w₂.2)) ^ 2 <
        L * ((1 + p₂.1) / (1 + θ + p₂.1 + p₂.2)) ^ 2 :=
      mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by
        rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; exact hlt_quot)) hL0
    linarith
  exact ⟨hupper, ⟨w₁, hw₁_mneg, hw₁_se, hw₁_ne, (hupper w₁ hw₁_mneg hw₁_se).2⟩,
    hlower, ⟨w₂, hw₂_mneg, hw₂_se, hw₂_ne, (hlower w₂ hw₂_mneg hw₂_se).2⟩⟩

private lemma ellSeq_one_mem_basinSEBelow {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    {p : ℝ × ℝ} (hp_nn : p ∈ R2Nonneg) (hp_fix : IsFixedPt (opWSym θ L) p) :
    ellSeq θ L 1 ∈ basinSEBelow (opWSym θ L) p := by
  have hb0 := ellSeq_bounds hθ hL 0
  have hb1 := ellSeq_bounds hθ hL 1
  have hm1 := ellSeq_fst_strictMono hθ hL zero_lt_one
  have hm2 := ellSeq_fst_strictMono hθ hL (by decide : 1 < 2)
  have ha2 := ellSeq_snd_strictAnti hθ hL (by decide : 1 < 2)
  have htell := (tendsto_ellSeq hθ hL).1
  have hprop1 := proposition1_a hθ hL hp_nn hp_fix
  have hell_lo : (ellSeq θ L 2).1 ≤ (ellHat θ L).1 := by
    refine ge_of_tendsto ((continuous_fst.tendsto _).comp htell) ?_
    exact eventually_atTop.mpr ⟨2, fun n hn ↦ (ellSeq_fst_strictMono hθ hL).monotone hn⟩
  have hell_hi : (ellHat θ L).2 ≤ (ellSeq θ L 2).2 := by
    refine le_of_tendsto ((continuous_snd.tendsto _).comp htell) ?_
    exact eventually_atTop.mpr ⟨2, fun n hn ↦ (ellSeq_snd_strictAnti hθ hL).antitone hn⟩
  rw [mem_basinSEBelow_iff, ← ellSeq_succ]
  refine ⟨(mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr
      ⟨hb0.1.trans_lt hm1, hb0.1.trans_lt (hm1.trans hb1.2.1)⟩, hb1.2.1⟩,
    Dynamics.southEastLE_iff.mpr ⟨hm2.le, ha2.le⟩,
    fun heq ↦ hm2.ne (congr_arg Prod.fst heq),
    Dynamics.southEastLE_iff.mpr ⟨hell_lo.trans hprop1.1, hprop1.2.2.2.trans hell_hi⟩⟩

private lemma tendsto_iterate_ellSeq_one {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) :
    Tendsto (fun n : ℕ ↦ (opWSym θ L)^[n] (ellSeq θ L 1)) atTop (nhds (ellHat θ L)) := by
  have heq : (fun n : ℕ ↦ (opWSym θ L)^[n] (ellSeq θ L 1)) = fun n ↦ ellSeq θ L (n + 1) := by
    funext n
    change (opWSym θ L)^[n] ((opWSym θ L)^[1] (0, L)) = (opWSym θ L)^[n + 1] (0, L)
    rw [← Function.iterate_add_apply]
  rw [heq]
  exact (tendsto_ellSeq hθ hL).1.comp (tendsto_add_atTop_nat 1)

/-- Explicit genuine-carrier counterexamples to Theorem 5(3)–(4) (`main.tex`, lines 1514–1517) at
`(θ, L) = (10, 40) ∈ regionA14`:
1. `z₀ = (1 / 2, 9 / 5)` belongs to both `repelSEAbove (opWSym 10 40) (asymFixedPt4 10 40)` and
   `repelSEAbove (opWSym 10 40) (asymFixedPt2 10 40)`, yet converges to the diagonal equilibrium
   `symFixedPt1 10 40 ∈ MZero` and neither to `asymFixedPt2 10 40` nor to `asymFixedPt4 10 40`.
2. `ellSeq 10 40 1` belongs to `basinSEBelow (opWSym 10 40) (asymFixedPt4 10 40)`, yet does not
   converge to `asymFixedPt4 10 40`. -/
theorem erratum_theorem5_A14_repel_and_basin_counterexample :
    (10, 40) ∈ regionA14 ∧
    ((1 / 2 : ℝ), (9 / 5 : ℝ)) ∈ repelSEAbove (opWSym 10 40) (asymFixedPt4 10 40) ∧
    ((1 / 2 : ℝ), (9 / 5 : ℝ)) ∈ repelSEAbove (opWSym 10 40) (asymFixedPt2 10 40) ∧
    Tendsto (fun n ↦ (opWSym 10 40)^[n] ((1 / 2 : ℝ), (9 / 5 : ℝ)))
      atTop (nhds (symFixedPt1 10 40)) ∧
    ¬ Tendsto (fun n ↦ (opWSym 10 40)^[n] ((1 / 2 : ℝ), (9 / 5 : ℝ)))
      atTop (nhds (asymFixedPt2 10 40)) ∧
    ¬ Tendsto (fun n ↦ (opWSym 10 40)^[n] ((1 / 2 : ℝ), (9 / 5 : ℝ)))
      atTop (nhds (asymFixedPt4 10 40)) ∧
    (∃ w₀ ∈ basinSEBelow (opWSym 10 40) (asymFixedPt4 10 40),
      ¬ Tendsto (fun n ↦ (opWSym 10 40)^[n] w₀) atTop (nhds (asymFixedPt4 10 40))) := by
  have hθ : (0 : ℝ) < 10 := by norm_num
  have hL : (0 : ℝ) < 40 := by norm_num
  have hA14 : (10, 40) ∈ regionA14 := by
    rw [mem_regionA14_iff]; dsimp only; left
    refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
    nlinarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hs10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs10_nn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hs10_gt : (79 / 25 : ℝ) < Real.sqrt 10 := by nlinarith only [hs10_sq, hs10_nn]
  have hs10_lt : Real.sqrt 10 < 19 / 6 := by nlinarith only [hs10_sq, hs10_nn]
  have hs40 : Real.sqrt 40 = 2 * Real.sqrt 10 := by
    rw [show (40 : ℝ) = 2 ^ 2 * 10 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hs4 : Real.sqrt ((40 : ℝ) - 4 * (10 - 1)) = 2 := by
    rw [show (40 : ℝ) - 4 * (10 - 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs160 : Real.sqrt ((40 : ℝ) ^ 2 - 4 * (10 - 1) * 40) = 4 * Real.sqrt 10 := by
    rw [show (40 : ℝ) ^ 2 - 4 * (10 - 1) * 40 = 4 ^ 2 * 10 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  let rad := 2 * (40 : ℝ) - 4 * 10 - 12 - 2 * Real.sqrt (40 ^ 2 - 4 * (10 - 1) * 40)
  have hrad_gt : (8 / 5 : ℝ) ^ 2 < rad := by dsimp only [rad]; rw [hs160]; linarith
  have hsrad_gt : (8 / 5 : ℝ) < Real.sqrt rad := by
    nlinarith only [hrad_gt, Real.sq_sqrt (show 0 ≤ rad by positivity), Real.sqrt_nonneg rad]
  have ht3_gt2 : 2 < asymFixedPtT3 10 40 := by
    rw [asymFixedPtT3_def, hs40, hs4]
    change 2 < (1 / 16 : ℝ) * (2 * Real.sqrt 10 - 2 + Real.sqrt rad) ^ 2
    have hbase : (148 / 25 : ℝ) < 2 * Real.sqrt 10 - 2 + Real.sqrt rad := by linarith
    nlinarith only [hbase]
  obtain ⟨ht4_pos, ht4_lt1, ht3_gt1, ht31, ht24, h34, _, hf4⟩ :=
    asym_pair34_props (by norm_num : (5 : ℝ) < 10) (by norm_num : 4 * (10 - 1) < (40 : ℝ))
      (by norm_num)
  obtain ⟨ht2_pos, ht2_lt1, ht1_gt1, _, _, _, hf2⟩ :=
    asym_pair12_props (θ := 10) hL (by norm_num) (Or.inl (by norm_num))
  have ht4_lt_half : asymFixedPtT4 10 40 < 1 / 2 := by nlinarith only [ht4_pos, ht3_gt2, h34]
  let z₀ : ℝ × ℝ := (1 / 2, 9 / 5)
  have hz₀_mneg : z₀ ∈ MNeg :=
    (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr ⟨by norm_num, by norm_num⟩,
      by dsimp only [z₀]; norm_num⟩
  have hz₀_step : Dynamics.SouthEastLE z₀ (opWSym 10 40 z₀) ∧ z₀ ≠ opWSym 10 40 z₀ := by
    refine ⟨Dynamics.southEastLE_iff.mpr ⟨?_, ?_⟩, fun heq ↦ ?_⟩
    · rw [opWSym_fst]; dsimp only [z₀]; norm_num
    · rw [opWSym_snd]; dsimp only [z₀]; norm_num
    · have h := congr_arg Prod.fst heq; rw [opWSym_fst] at h; dsimp only [z₀] at h; norm_num at h
  have hp4_le_z₀ : Dynamics.SouthEastLE (asymFixedPt4 10 40) z₀ := by
    rw [Dynamics.southEastLE_iff, asymFixedPt4_def]; dsimp [z₀]
    exact ⟨ht4_lt_half.le, by linarith⟩
  have hp2_le_z₀ : Dynamics.SouthEastLE (asymFixedPt2 10 40) z₀ := by
    rw [Dynamics.southEastLE_iff, asymFixedPt2_def]; dsimp [z₀]
    exact ⟨by linarith, by linarith⟩
  have hz₀_r4 : z₀ ∈ repelSEAbove (opWSym 10 40) (asymFixedPt4 10 40) :=
    (mem_repelSEAbove_iff _ _ _).mpr ⟨hz₀_mneg, hp4_le_z₀, hz₀_step.1, hz₀_step.2⟩
  have hz₀_r2 : z₀ ∈ repelSEAbove (opWSym 10 40) (asymFixedPt2 10 40) :=
    (mem_repelSEAbove_iff _ _ _).mpr ⟨hz₀_mneg, hp2_le_z₀, hz₀_step.1, hz₀_step.2⟩
  have hz₁_mneg : opWSym 10 40 z₀ ∈ MNeg := mapsTo_opWSym_mNeg hθ hL hz₀_mneg
  have hcomp := isCompetitiveOn_opWSym hθ hL
  have hsw0 := ellSeq_sandwich hθ hL hz₀_mneg.1 0
  rw [zero_add, Function.iterate_one, ellSeq_zero] at hsw0
  have hub : ∀ n : ℕ, Dynamics.SouthEastLE ((opWSym 10 40)^[n] (opWSym 10 40 z₀)) (40, 0) :=
    fun n ↦ by
      cases n with
      | zero =>
        rw [Function.iterate_zero_apply, Dynamics.southEastLE_iff]
        exact ⟨hsw0.2.1.le, ((mem_r2Pos_iff _).mp hz₁_mneg.1).2.le⟩
      | succ n =>
        have hs := ellSeq_sandwich hθ hL hz₁_mneg.1 n
        have hb := ellSeq_bounds hθ hL n
        rw [Dynamics.southEastLE_iff]
        exact ⟨hs.2.1.le.trans hb.2.2, hb.1.trans hs.2.2.1.le⟩
  have hstep1 : Dynamics.SouthEastLE (opWSym 10 40 z₀) (opWSym 10 40 (opWSym 10 40 z₀)) :=
    (Dynamics.isCompetitiveOn_iff.mp hcomp) hz₀_mneg.1 hz₁_mneg.1 hz₀_step.1
  obtain ⟨q, hq_pos, hq_fix, hq_tend1, hiter_le_q, _⟩ :=
    tendsto_of_southEast_increasing hθ hL hz₁_mneg.1
      ((mem_r2Nonneg_iff _).mpr ⟨hL.le, le_rfl⟩) hstep1 hub
  have hq_tend : Tendsto (fun n ↦ (opWSym 10 40)^[n] z₀) atTop (nhds q) := by
    have h1 : Tendsto (fun n ↦ (opWSym 10 40)^[n + 1] z₀) atTop (nhds q) := by
      simpa only [Function.iterate_succ_apply] using hq_tend1
    exact (tendsto_add_atTop_iff_nat (f := fun n ↦ (opWSym 10 40)^[n] z₀) 1).mp h1
  have hq2_le : q.2 ≤ 9 / 5 := by
    have h0 := (Dynamics.southEastLE_iff.mp
      (southEastLE_trans hz₀_step.1 (by simpa using hiter_le_q 0))).2
    simpa [z₀] using h0
  have hq_diag : q.1 ≤ q.2 := by
    have h1 := continuous_fst.continuousAt.tendsto.comp hq_tend
    have h2 := continuous_snd.continuousAt.tendsto.comp hq_tend
    exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦
      ((mapsTo_opWSym_mNeg hθ hL).iterate n hz₀_mneg).2.le
  obtain ⟨hset, _⟩ := (fixedPoints_opWSym hθ hL (by norm_num)).2.2.2.1 hA14
  have hmem : q ∈ ({symFixedPt1 10 40, asymFixedPt1 10 40, asymFixedPt2 10 40,
      asymFixedPt3 10 40, asymFixedPt4 10 40} : Set (ℝ × ℝ)) := hset ▸ ⟨hq_pos, hq_fix⟩
  have hq_eq : q = symFixedPt1 10 40 := by
    simp only [mem_insert_iff, mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · rfl
    · exfalso; rw [asymFixedPt1_def] at hq_diag; dsimp only at hq_diag; linarith
    · exfalso; rw [asymFixedPt2_def] at hq2_le; dsimp only at hq2_le; linarith
    · exfalso; rw [asymFixedPt3_def] at hq_diag; dsimp only at hq_diag; linarith
    · exfalso; rw [asymFixedPt4_def] at hq2_le; dsimp only at hq2_le; linarith
  rw [hq_eq] at hq_tend
  have hne_sym_p2 : symFixedPt1 10 40 ≠ asymFixedPt2 10 40 := fun h ↦ by
    have e1 := congr_arg Prod.fst h; have e2 := congr_arg Prod.snd h
    rw [symFixedPt1_def, asymFixedPt2_def] at e1 e2; dsimp only at e1 e2; linarith
  have hne_sym_p4 : symFixedPt1 10 40 ≠ asymFixedPt4 10 40 := fun h ↦ by
    have e1 := congr_arg Prod.fst h; have e2 := congr_arg Prod.snd h
    rw [symFixedPt1_def, asymFixedPt4_def] at e1 e2; dsimp only at e1 e2; linarith
  have hp4_nn : asymFixedPt4 10 40 ∈ R2Nonneg :=
    (mem_r2Nonneg_iff _).mpr ⟨ht4_pos.le, by rw [asymFixedPt4_def]; dsimp only; linarith⟩
  have hp2_nn : asymFixedPt2 10 40 ∈ R2Nonneg :=
    (mem_r2Nonneg_iff _).mpr ⟨ht2_pos.le, by rw [asymFixedPt2_def]; dsimp only; linarith⟩
  refine ⟨hA14, hz₀_r4, hz₀_r2, hq_tend,
    fun ht ↦ hne_sym_p2 (tendsto_nhds_unique hq_tend ht),
    fun ht ↦ hne_sym_p4 (tendsto_nhds_unique hq_tend ht),
    ⟨ellSeq 10 40 1, ellSeq_one_mem_basinSEBelow hθ hL hp4_nn hf4, fun ht ↦ ?_⟩⟩
  have heq := tendsto_nhds_unique (tendsto_iterate_ellSeq_one hθ hL) ht
  have hfst : (ellHat 10 40).1 ≤ asymFixedPtT2 10 40 :=
    (ellHat_fst_le_of_isFixedPt hθ hL hp2_nn hf2).1
  rw [heq, asymFixedPt4_def] at hfst
  dsimp only at hfst; linarith

end Theorem5A14Counterexamples

/-! ### 5. Proposition 2(1) Counterexamples ($\theta \le 5$ and Boundary $L = 4(\theta - 1)$) -/

section Proposition2Part1Counterexamples

/-- Counterexample to literal Proposition 2(1) (`main.tex`, line 866) for `θ ≤ 5` and
`L ≤ (θ + 3)^2 / 4`: at `(θ, L) = (2, 5) ∈ regionA10`, `4 * (θ - 1) ≤ L`, yet `opWSym 2 5` has
no fixed point in `MNeg` and every `v₀ ∈ MNeg` converges to `symFixedPt1 2 5 ∈ MZero`. -/
theorem erratum_proposition2_part1_theta_le_5 :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 5 ∧ 4 * ((2 : ℝ) - 1) ≤ 5 ∧
    (2, 5) ∈ regionA10 ∧
    (∀ p ∈ MNeg, ¬ IsFixedPt (opWSym 2 5) p) ∧
    (¬ ∃ p ∈ MNeg, IsFixedPt (opWSym 2 5) p ∧
      ∃ U₂ : Set (ℝ × ℝ), IsOpen U₂ ∧ p ∈ U₂ ∧ U₂ ⊆ MNeg ∧
        ∀ z₀ ∈ U₂, Tendsto (fun n ↦ (opWSym 2 5)^[n] z₀) atTop (nhds p)) ∧
    (symFixedPt1 2 5 ∈ MZero ∧ IsFixedPt (opWSym 2 5) (symFixedPt1 2 5) ∧
      ∀ v₀ ∈ MNeg, Tendsto (fun n ↦ (opWSym 2 5)^[n] v₀) atTop (nhds (symFixedPt1 2 5))) := by
  have hθ : (0 : ℝ) < 2 := by norm_num
  have hL : (0 : ℝ) < 5 := by norm_num
  have hA10 : (2, 5) ∈ regionA10 := by rw [mem_regionA10_iff]; left; norm_num
  obtain ⟨hset, hsym_pos⟩ := (fixedPoints_opWSym hθ hL (by norm_num)).1 hA10
  have hsym_mem : symFixedPt1 2 5 ∈ {z ∈ R2Pos | IsFixedPt (opWSym 2 5) z} := by
    rw [hset]; exact mem_singleton _
  have hsym_fix : IsFixedPt (opWSym 2 5) (symFixedPt1 2 5) := hsym_mem.2
  have hsym_mzero : symFixedPt1 2 5 ∈ MZero := (mem_mZero_iff _).mpr ⟨hsym_pos, rfl⟩
  have hno_mneg : ∀ p ∈ MNeg, ¬ IsFixedPt (opWSym 2 5) p := by
    intro p hp hfp
    have hp_eq : p = symFixedPt1 2 5 := by
      have hm : p ∈ ({symFixedPt1 2 5} : Set (ℝ × ℝ)) := by rw [← hset]; exact ⟨hp.1, hfp⟩
      exact mem_singleton_iff.mp hm
    have hlt : p.1 < p.2 := ((mem_mNeg_iff _).mp hp).2
    rw [hp_eq, symFixedPt1_def] at hlt
    exact lt_irrefl _ hlt
  have huniq : ∀ p ∈ R2Pos, ∀ q ∈ R2Pos,
      IsFixedPt (opWSym 2 5) p → IsFixedPt (opWSym 2 5) q → p = q := by
    intro p hp q hq hfp hfq
    have hp_eq : p = symFixedPt1 2 5 := by
      have hm : p ∈ ({symFixedPt1 2 5} : Set (ℝ × ℝ)) := by rw [← hset]; exact ⟨hp, hfp⟩
      exact mem_singleton_iff.mp hm
    have hq_eq : q = symFixedPt1 2 5 := by
      have hm : q ∈ ({symFixedPt1 2 5} : Set (ℝ × ℝ)) := by rw [← hset]; exact ⟨hq, hfq⟩
      exact mem_singleton_iff.mp hm
    exact hp_eq.trans hq_eq.symm
  have hprop1 := proposition1_b_r2Pos hθ hL huniq
  have hell_fix := tendsto_ellSeq hθ hL
  have hell_eq : ellHat 2 5 = symFixedPt1 2 5 := by
    have hm : ellHat 2 5 ∈ ({symFixedPt1 2 5} : Set (ℝ × ℝ)) := by
      rw [← hset]; exact ⟨hell_fix.2.1, hell_fix.2.2.2.1⟩
    exact mem_singleton_iff.mp hm
  refine ⟨hθ, hL, by norm_num, hA10, hno_mneg, ?_, hsym_mzero, hsym_fix, ?_⟩
  · rintro ⟨p, hp, hfp, _⟩
    exact hno_mneg p hp hfp
  · intro v₀ hv₀
    simpa only [hell_eq] using (hprop1.2 v₀ hv₀.1).1

/-- Counterexample to literal Proposition 2(1) (`main.tex`, line 866) on the boundary
`L = 4 * (θ - 1)` for `θ > 5`: at `(θ, L) = (6, 20) ∈ regionA12`, `eigMu1 6 20 = 1`, and every
open neighborhood `U₂ ⊆ MNeg` of `p₂ = offDiagFixedPtP2 6 20` intersects `repelSEAbove`, so
`p₂` is not locally attracting. -/
theorem erratum_proposition2_part1_boundary_six_twenty :
    (6, 20) ∈ regionA12 ∧
    (5 : ℝ) < 6 ∧ (20 : ℝ) = 4 * ((6 : ℝ) - 1) ∧
    offDiagFixedPtP2 6 20 ∈ MNeg ∧
    IsFixedPt (opWSym 6 20) (offDiagFixedPtP2 6 20) ∧
    eigMu1 6 20 = 1 ∧
    ¬ ∃ U₂ : Set (ℝ × ℝ), IsOpen U₂ ∧ offDiagFixedPtP2 6 20 ∈ U₂ ∧ U₂ ⊆ MNeg ∧
      ∀ z₀ ∈ U₂, Tendsto (fun n ↦ (opWSym 6 20)^[n] z₀) atTop (nhds (offDiagFixedPtP2 6 20)) := by
  have hθ : (0 : ℝ) < 6 := by norm_num
  have hL : (0 : ℝ) < 20 := by norm_num
  have hA12 : (6, 20) ∈ regionA12 := fixedPtX1_six_twenty_props.1
  obtain ⟨hp₂_mneg, hp₂_fix, _, _, _⟩ :=
    offDiagFixedPtP2_props hθ hL (Or.inr ⟨by norm_num, by norm_num⟩)
  have ht : eigParamT 6 20 = 3 := by
    change (1 / 2 : ℝ) * (20 - 2 - 2 * 6 + Real.sqrt (20 * (20 + 4 - 4 * 6))) = 3
    norm_num
  have hmu1 : eigMu1 6 20 = 1 := by
    change (6 + 1) / (6 + 1 + eigParamT 6 20) +
      Real.sqrt ((6 - 1) ^ 2 + 4 - 4 * (6 - 1) ^ 2 / (2 + eigParamT 6 20)) /
        (6 + 1 + eigParamT 6 20) = 1
    rw [ht, show ((6 : ℝ) - 1) ^ 2 + 4 - 4 * ((6 : ℝ) - 1) ^ 2 / (2 + 3) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hA12, by norm_num, by norm_num, hp₂_mneg, hp₂_fix, hmu1, ?_⟩
  rintro ⟨U₂, hU₂_open, hp₂_U₂, hU₂_sub, hconv⟩
  let s5 := Real.sqrt 5
  let u₁ := (s5 + 1) / 2
  let u₂ := (s5 - 1) / 2
  have hs5_sq : s5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_gt2 : 2 < s5 := by nlinarith only [hs5_sq, hs5_pos]
  have hs5_lt3 : s5 < 3 := by nlinarith only [hs5_sq, hs5_pos]
  have hu₁_gt1 : 1 < u₁ := by dsimp only [u₁]; linarith
  have hu₂_pos : 0 < u₂ := by dsimp only [u₂]; linarith
  have hu₂_lt1 : u₂ < 1 := by dsimp only [u₂]; linarith
  have hu12 : u₁ * u₂ = 1 := by dsimp only [u₁, u₂]; linear_combination (1 / 4 : ℝ) * hs5_sq
  have hs20 : Real.sqrt 20 = 2 * s5 := by
    rw [show (20 : ℝ) = 2 ^ 2 * 5 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hp₂_eq : offDiagFixedPtP2 6 20 = (u₂ ^ 2, u₁ ^ 2) := by
    have h4 : Real.sqrt (2 * (20 : ℝ) - 4 * 6 - 12 +
        2 * Real.sqrt (20 ^ 2 - 4 * (6 - 1) * 20)) = 2 := by
      rw [show (20 : ℝ) ^ 2 - 4 * (6 - 1) * 20 = 0 by norm_num, Real.sqrt_zero,
        show 2 * (20 : ℝ) - 4 * 6 - 12 + 2 * 0 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h0 : Real.sqrt ((20 : ℝ) - 4 * (6 - 1)) = 0 := by
      rw [show (20 : ℝ) - 4 * (6 - 1) = 0 by norm_num, Real.sqrt_zero]
    change ((1 / 16 : ℝ) * (Real.sqrt 20 + Real.sqrt (20 - 4 * (6 - 1)) -
        Real.sqrt (2 * 20 - 4 * 6 - 12 + 2 * Real.sqrt (20 ^ 2 - 4 * (6 - 1) * 20))) ^ 2,
      (1 / 16 : ℝ) * (Real.sqrt 20 + Real.sqrt (20 - 4 * (6 - 1)) +
        Real.sqrt (2 * 20 - 4 * 6 - 12 + 2 * Real.sqrt (20 ^ 2 - 4 * (6 - 1) * 20))) ^ 2) =
      (u₂ ^ 2, u₁ ^ 2)
    rw [hs20, h0, h4]
    ext <;> dsimp only [u₁, u₂] <;> ring
  let y : ℝ → ℝ := fun a ↦ Real.sqrt 20 * (a + 1 / a) - 7 - a ^ 2
  let g : ℝ → ℝ × ℝ := fun a ↦ (a ^ 2, y a)
  have hgu₂ : g u₂ = offDiagFixedPtP2 6 20 := by
    have hyu₂ : y u₂ = u₁ ^ 2 := by
      dsimp only [y]
      rw [hs20, show 1 / u₂ = u₁ by rw [div_eq_iff hu₂_pos.ne', hu12]]
      dsimp only [u₁, u₂]
      linear_combination (3 / 2 : ℝ) * hs5_sq
    rw [hp₂_eq]
    exact Prod.ext rfl hyu₂
  have hg_cont : ContinuousAt g u₂ :=
    (continuousAt_id.pow 2).prodMk
      (((continuousAt_const.mul (continuousAt_id.add
        (continuousAt_const.div continuousAt_id hu₂_pos.ne'))).sub continuousAt_const).sub
        (continuousAt_id.pow 2))
  let V : Set (ℝ × ℝ) := U₂ ∩ {z : ℝ × ℝ | 1 < z.2}
  have hV_open : IsOpen V := hU₂_open.inter (isOpen_lt continuous_const continuous_snd)
  have hp₂_V : offDiagFixedPtP2 6 20 ∈ V :=
    ⟨hp₂_U₂, by
      change 1 < (offDiagFixedPtP2 6 20).2
      rw [hp₂_eq]; dsimp only; nlinarith only [hu₁_gt1]⟩
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hV_open _ hp₂_V
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp hg_cont ε hε_pos
  let a := min ((u₂ + 1) / 2) (u₂ + δ / 2)
  have ha_gt : u₂ < a := lt_min (by linarith) (by linarith)
  have ha_lt1 : a < 1 := (min_le_left _ _).trans_lt (by linarith)
  have ha_pos : 0 < a := hu₂_pos.trans ha_gt
  have ha_dist : dist a u₂ < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ha_gt)]
    have ha_le : a ≤ u₂ + δ / 2 := min_le_right _ _
    linarith only [ha_le, hδ_pos]
  let z₀ := g a
  have hz₀_V : z₀ ∈ V := hε_ball (by rw [← hgu₂]; exact hδ_ball ha_dist)
  have hz₀_U₂ : z₀ ∈ U₂ := hz₀_V.1
  have hz₀_mneg : z₀ ∈ MNeg := hU₂_sub hz₀_U₂
  have hy_gt1 : 1 < y a := hz₀_V.2
  have hsum_lt : a + 1 / a < s5 := by
    have hprod : a * (a + 1 / a - s5) = (a - u₂) * (a - u₁) := by
      have hu_sum : u₁ + u₂ = s5 := by dsimp only [u₁, u₂]; ring
      have h1 : a * (a + 1 / a - s5) = a ^ 2 - s5 * a + 1 := by
        field_simp [ha_pos.ne']; ring
      rw [h1]
      linear_combination a * hu_sum - hu12
    have hneg : a * (a + 1 / a - s5) < 0 := by
      rw [hprod]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    nlinarith only [ha_pos, hneg]
  have hy_lt_inv : y a < 1 / a ^ 2 := by
    have hid : 1 / a ^ 2 - y a = (a + 1 / a - s5) ^ 2 := by
      dsimp only [y]
      rw [hs20]
      field_simp [ha_pos.ne']
      linear_combination -a ^ 2 * hs5_sq
    have hsq_pos : 0 < (a + 1 / a - s5) ^ 2 := sq_pos_of_ne_zero (by linarith)
    linarith
  have hinv_lt : 1 / a ^ 2 < u₁ ^ 2 := by
    rw [show u₁ ^ 2 = 1 / u₂ ^ 2 by
      field_simp [hu₂_pos.ne']; linear_combination (u₁ * u₂ + 1) * hu12]
    exact div_lt_div_of_pos_left zero_lt_one (sq_pos_of_pos hu₂_pos)
      (by nlinarith only [hu₂_pos, ha_gt])
  have hp₂_se_z₀ : Dynamics.SouthEastLE (offDiagFixedPtP2 6 20) z₀ := by
    rw [Dynamics.southEastLE_iff, hp₂_eq]
    exact ⟨by dsimp only [z₀, g]; nlinarith only [hu₂_pos, ha_gt],
      by dsimp only [z₀, g]; linarith only [hy_lt_inv, hinv_lt]⟩
  have hden_eq : 1 + 6 + a ^ 2 + y a = 2 * s5 * (1 + a ^ 2) / a := by
    dsimp only [y]; rw [hs20]; field_simp [ha_pos.ne']; ring
  have hW_fst : (opWSym 6 20 z₀).1 = z₀.1 := by
    rw [opWSym_fst]
    dsimp only [z₀, g]
    have hquot : (1 + a ^ 2) / (1 + 6 + a ^ 2 + y a) = a / (2 * s5) := by
      rw [hden_eq]
      field_simp [ha_pos.ne', hs5_pos.ne', (show (1 + a ^ 2) ≠ 0 by positivity)]
    rw [hquot, div_pow, mul_pow, hs5_sq]
    ring
  let b := Real.sqrt (y a)
  have hb_gt1 : 1 < b := by
    nlinarith only [hy_gt1, Real.sqrt_nonneg (y a),
      Real.sq_sqrt (by linarith only [hy_gt1] : 0 ≤ y a)]
  have hb_sq : b ^ 2 = y a := Real.sq_sqrt (by linarith)
  have hb_lt_inva : b < 1 / a := by
    have hb_sq_lt : b ^ 2 < (1 / a) ^ 2 := by rw [hb_sq, div_pow, one_pow]; exact hy_lt_inv
    have hb_nn : 0 ≤ b := Real.sqrt_nonneg (y a)
    have hinv_pos : 0 < 1 / a := div_pos zero_lt_one ha_pos
    nlinarith only [hb_sq_lt, hb_nn, hinv_pos]
  have hab_lt1 : a * b < 1 := by
    have := mul_lt_mul_of_pos_left hb_lt_inva ha_pos
    rwa [mul_one_div_cancel ha_pos.ne'] at this
  have hsum_b_lt : b + 1 / b < a + 1 / a := by
    have hmul : (a * b) * (a + 1 / a - (b + 1 / b)) = (1 - a * b) * (b - a) := by
      field_simp [ha_pos.ne', (zero_lt_one.trans hb_gt1).ne']
      ring
    have hpos_rhs : 0 < (1 - a * b) * (b - a) := mul_pos (by linarith) (by linarith)
    have hprod_pos : 0 < (a * b) * (a + 1 / a - (b + 1 / b)) := by linarith only [hmul, hpos_rhs]
    have hab_pos : 0 < a * b := mul_pos ha_pos (zero_lt_one.trans hb_gt1)
    linarith [pos_of_mul_pos_right hprod_pos hab_pos.le]
  have hW_snd : (opWSym 6 20 z₀).2 < z₀.2 := by
    have hden_pos : 0 < 1 + 6 + a ^ 2 + y a := by positivity
    have hlt_lin : 2 * s5 * (1 + y a) / b < 1 + 6 + a ^ 2 + y a := by
      have h1 : 2 * s5 * (b + 1 / b) < 2 * s5 * (a + 1 / a) :=
        mul_lt_mul_of_pos_left hsum_b_lt (by positivity)
      have h2 : 2 * s5 * (a + 1 / a) = 1 + 6 + a ^ 2 + y a := by
        rw [hden_eq]; field_simp [ha_pos.ne']; ring
      have h3 : (b + 1 / b) * b = 1 + y a := by
        rw [← hb_sq]; field_simp [(zero_lt_one.trans hb_gt1).ne']; ring
      rw [← h3]
      calc 2 * s5 * ((b + 1 / b) * b) / b = 2 * s5 * (b + 1 / b) := by
            field_simp [(zero_lt_one.trans hb_gt1).ne']
        _ < 1 + 6 + a ^ 2 + y a := h2 ▸ h1
    have hquot_lt : 2 * s5 * ((1 + y a) / (1 + 6 + a ^ 2 + y a)) < b := by
      rw [mul_div_assoc', div_lt_iff₀ hden_pos]
      rw [div_lt_iff₀ (zero_lt_one.trans hb_gt1)] at hlt_lin
      linarith
    have hsq_lt : (2 * s5 * ((1 + y a) / (1 + 6 + a ^ 2 + y a))) ^ 2 < b ^ 2 := by
      have hq_nn : 0 ≤ 2 * s5 * ((1 + y a) / (1 + 6 + a ^ 2 + y a)) := by positivity
      nlinarith only [hquot_lt, hq_nn, hb_gt1]
    have hlhs : 20 * ((1 + y a) / (1 + 6 + a ^ 2 + y a)) ^ 2 =
        (2 * s5 * ((1 + y a) / (1 + 6 + a ^ 2 + y a))) ^ 2 := by
      rw [mul_pow, mul_pow, hs5_sq]
      ring
    rw [opWSym_snd]
    dsimp only [z₀, g]
    rw [hlhs]
    linarith only [hsq_lt, hb_sq]
  have hz₀_repel : z₀ ∈ repelSEAbove (opWSym 6 20) (offDiagFixedPtP2 6 20) := by
    rw [mem_repelSEAbove_iff]
    refine ⟨hz₀_mneg, hp₂_se_z₀, Dynamics.southEastLE_iff.mpr ⟨hW_fst.ge, hW_snd.le⟩,
      fun heq ↦ hW_snd.ne (congr_arg Prod.snd heq).symm⟩
  have hinv := (lemma9_invariant hθ hL hp₂_fix).2.2.2
  have hiter_ge : ∀ n : ℕ, z₀.1 ≤ ((opWSym 6 20)^[n] z₀).1 := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hn := (mem_repelSEAbove_iff _ _ _).mp (hinv.iterate n hz₀_repel)
      exact ih.trans (Dynamics.southEastLE_iff.mp hn.2.2.1).1
  have ht1 : Tendsto (fun n : ℕ ↦ ((opWSym 6 20)^[n] z₀).1) atTop
      (nhds (offDiagFixedPtP2 6 20).1) :=
    continuous_fst.continuousAt.tendsto.comp (hconv z₀ hz₀_U₂)
  have hle := ge_of_tendsto' ht1 hiter_ge
  have hp₂_lt : (offDiagFixedPtP2 6 20).1 < z₀.1 := by
    rw [hp₂_eq]; dsimp only [z₀, g]; nlinarith only [hu₂_pos, ha_gt]
  linarith

end Proposition2Part1Counterexamples

/-! ### 6. Theorem 5(5) Counterexamples (Missing $p \in M_-$ and No-Betweenness Hypotheses) -/

section Theorem5Part5Counterexamples

/-- Counterexample to literal Theorem 5(5) (`main.tex`, lines 1518–1519) omitting `p ∈ MNeg`:
at `(θ, L) = (20, 136) ∈ regionA32`, `p₁ = asymFixedPt1 20 136` is a fixed point outside
`MNeg`, `ellSeq 20 136 1` lies in `basinSEBelow (opWSym 20 136) p₁`, yet its trajectory
converges to `ellHat 20 136 ≠ p₁`. -/
theorem erratum_theorem5_part5_missing_mNeg :
    (20, 136) ∈ regionA32 ∧
    IsFixedPt (opWSym 20 136) (asymFixedPt1 20 136) ∧
    asymFixedPt1 20 136 ∉ MNeg ∧
    ellSeq 20 136 1 ∈ basinSEBelow (opWSym 20 136) (asymFixedPt1 20 136) ∧
    ¬ Tendsto (fun n ↦ (opWSym 20 136)^[n] (ellSeq 20 136 1))
        atTop (nhds (asymFixedPt1 20 136)) := by
  have hθ : (0 : ℝ) < 20 := by norm_num
  have hL : (0 : ℝ) < 136 := by norm_num
  have hA32 : (20, 136) ∈ regionA32 := by
    have h57_sq : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)
    have h57_nn : 0 ≤ Real.sqrt 57 := Real.sqrt_nonneg _
    have h57_gt : 7 < Real.sqrt 57 := by nlinarith
    have h57_lt : Real.sqrt 57 < 8 := by nlinarith
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    rw [mem_regionA32_iff]
    left
    refine ⟨?_, ?_, by norm_num, by nlinarith⟩
    · rw [LHat1_apply, show (20 : ℝ) ^ 2 - 18 * 20 + 17 = 57 by norm_num]; linarith
    · rw [LHat2_apply, show (20 : ℝ) ^ 2 - 18 * 20 + 17 = 57 by norm_num]; linarith
  obtain ⟨ht2_pos, ht2_lt1, ht1_gt1, _, _, hfix1, _⟩ :=
    asym_pair12_props hL (by norm_num : 4 * ((20 : ℝ) - 1) ≤ 136) (Or.inl (by norm_num))
  have hp1_not : asymFixedPt1 20 136 ∉ MNeg := by
    intro hm
    have hlt := ((mem_mNeg_iff _).mp hm).2
    rw [asymFixedPt1_def] at hlt; dsimp only at hlt
    linarith
  have hp1_nn : asymFixedPt1 20 136 ∈ R2Nonneg :=
    (mem_r2Nonneg_iff _).mpr ⟨by rw [asymFixedPt1_def]; dsimp only; linarith,
      by rw [asymFixedPt1_def]; dsimp only; exact ht2_pos.le⟩
  have hbas : ellSeq 20 136 1 ∈ basinSEBelow (opWSym 20 136) (asymFixedPt1 20 136) :=
    ellSeq_one_mem_basinSEBelow hθ hL hp1_nn hfix1
  refine ⟨hA32, hfix1, hp1_not, hbas, fun ht ↦ ?_⟩
  have heq := tendsto_nhds_unique (tendsto_iterate_ellSeq_one hθ hL) ht
  have hle := (tendsto_ellSeq hθ hL).2.2.2.2
  rw [heq, asymFixedPt1_def] at hle; dsimp only at hle
  linarith

/-- Counterexample to literal Theorem 5(5) (`main.tex`, lines 1518–1519) omitting the
no-fixed-point-between hypothesis: on all of `regionA24 ∪ regionA34` (inhabited by `(25, 180)`),
`p₄ = asymFixedPt4 θ L ∈ MNeg` is a fixed point with `ellSeq θ L 1 ∈ basinSEBelow (opWSym θ L) p₄`,
yet its trajectory converges to `ellHat θ L` satisfying `(ellHat θ L).1 ≤ p₂.1 < p₄.1`. -/
theorem erratum_theorem5_part5_missing_no_between :
    ((25, 180) ∈ regionA34) ∧
    ∀ θ L : ℝ, (θ, L) ∈ regionA24 ∪ regionA34 →
      0 < θ ∧ 0 < L ∧
      asymFixedPt4 θ L ∈ MNeg ∧
      IsFixedPt (opWSym θ L) (asymFixedPt4 θ L) ∧
      ellSeq θ L 1 ∈ basinSEBelow (opWSym θ L) (asymFixedPt4 θ L) ∧
      ¬ Tendsto (fun n ↦ (opWSym θ L)^[n] (ellSeq θ L 1))
          atTop (nhds (asymFixedPt4 θ L)) := by
  refine ⟨?_, ?_⟩
  · have h192_sq : Real.sqrt 192 ^ 2 = 192 := Real.sq_sqrt (by norm_num)
    have h192_nn : 0 ≤ Real.sqrt 192 := Real.sqrt_nonneg _
    have h192_gt : 13 < Real.sqrt 192 := by nlinarith only [h192_sq, h192_nn]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    rw [mem_regionA34_iff]; dsimp only
    refine ⟨?_, by norm_num, by nlinarith only [hs2_sq, hs2_nn]⟩
    rw [LHat1_apply, show (25 : ℝ) ^ 2 - 18 * 25 + 17 = 192 by norm_num]
    linarith
  · intro θ L hmem
    have h17_9 := seventeen_lt_nine_add_eight_sqrt_two
    have ⟨h9, h4L, hLsq⟩ : 9 + 8 * Real.sqrt 2 < θ ∧ 4 * (θ - 1) < L ∧ L < (θ + 3) ^ 2 / 4 := by
      rcases hmem with h24 | h34
      · rw [mem_regionA24_iff] at h24; dsimp only at h24
        rcases h24 with ⟨rfl, h9⟩
        exact ⟨h9, four_mul_sub_one_lt_LHat1 (h17_9.trans h9),
          LHat1_lt_sq_add_three_div_four h9⟩
      · rw [mem_regionA34_iff] at h34; dsimp only at h34
        exact ⟨h34.2.2, (four_mul_sub_one_lt_LHat1 (h17_9.trans h34.2.2)).trans h34.1, h34.2.1⟩
    have hθ5 : 5 < θ := by linarith
    have hθ0 : 0 < θ := by linarith
    have hL0 : 0 < L := by linarith
    obtain ⟨ht4_pos, ht4_lt1, ht3_gt1, _, ht2_lt_t4, _, _, hfix4⟩ :=
      asym_pair34_props hθ5 h4L hLsq
    obtain ⟨ht2_pos, _, ht1_gt1, _, _, _, hfix2⟩ :=
      asym_pair12_props hL0 h4L.le (Or.inl hθ5)
    have hp4_mneg : asymFixedPt4 θ L ∈ MNeg :=
      (mem_mNeg_iff _).mpr ⟨(mem_r2Pos_iff _).mpr
        ⟨ht4_pos, by rw [asymFixedPt4_def]; dsimp only; linarith⟩,
        by rw [asymFixedPt4_def]; dsimp only; linarith⟩
    have hp4_nn : asymFixedPt4 θ L ∈ R2Nonneg :=
      (mem_r2Nonneg_iff _).mpr ⟨ht4_pos.le, by rw [asymFixedPt4_def]; dsimp only; linarith⟩
    have hbas : ellSeq θ L 1 ∈ basinSEBelow (opWSym θ L) (asymFixedPt4 θ L) :=
      ellSeq_one_mem_basinSEBelow hθ0 hL0 hp4_nn hfix4
    refine ⟨hθ0, hL0, hp4_mneg, hfix4, hbas, fun ht ↦ ?_⟩
    have heq := tendsto_nhds_unique (tendsto_iterate_ellSeq_one hθ0 hL0) ht
    have hp2_nn : asymFixedPt2 θ L ∈ R2Nonneg :=
      (mem_r2Nonneg_iff _).mpr ⟨ht2_pos.le, by rw [asymFixedPt2_def]; dsimp only; linarith⟩
    have hfst : (ellHat θ L).1 ≤ asymFixedPtT2 θ L :=
      (ellHat_fst_le_of_isFixedPt hθ0 hL0 hp2_nn hfix2).1
    rw [heq, asymFixedPt4_def] at hfst
    dsimp only at hfst
    linarith

end Theorem5Part5Counterexamples

/-! ### 7. Cardano $0/0$ Cancellation Counterexample (Eq. (3.1), Lines 296–299) -/

section CardanoZeroDivZero

/-- Counterexample to the literal Cardano formula Eq. (3.1) (`main.tex`, lines 296–299) at
`(θ, L) = (18, 114) ∈ regionA12`: `cardanoDisc 18 114 = 1026 > 0`, `6 + 6 * 18 - 114 = 0`, and
`(45 - 9 * 18 + 114) * √114 = -3√114 < 0` yields `cardanoN 18 114 = 0`, producing the spurious
point `(19/6, 19/6)` rather than a fixed point of `opWSym 18 114`. -/
theorem erratum_cardano_zero_div_zero :
    (18, 114) ∈ regionA12 ∧
    0 < cardanoDisc 18 114 ∧
    cardanoN 18 114 = 0 ∧
    fixedPtX1 18 114 = 19 / 6 ∧
    ¬ IsFixedPt (opWSym 18 114) (symFixedPt1 18 114) := by
  have hA12 : (18, 114) ∈ regionA12 := by
    have h17_lt : Real.sqrt 17 < 5 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num), Real.sqrt_nonneg 17]
    have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
    rw [mem_regionA12_iff]
    right; right; left
    refine ⟨by norm_num, ?_, by norm_num, by nlinarith⟩
    rw [LHat1_apply, show (18 : ℝ) ^ 2 - 18 * 18 + 17 = 17 by norm_num]
    linarith
  have hD : cardanoDisc 18 114 = 1026 := by rw [cardanoDisc_apply]; norm_num
  have hD_pos : 0 < cardanoDisc 18 114 := by rw [hD]; norm_num
  have hN : cardanoN 18 114 = 0 := by
    rw [cardanoN_apply, hD]
    have hinner : (45 - 9 * (18 : ℝ) + 114) * Real.sqrt 114 + Real.sqrt 1026 = 0 := by
      rw [show (1026 : ℝ) = 3 ^ 2 * 114 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
      ring
    dsimp only
    rw [hinner]
    split_ifs with h1 h2
    · rw [Real.zero_rpow (by norm_num), Complex.ofReal_zero]
    · exact False.elim (h2 le_rfl)
    · exact False.elim (h1 (by norm_num))
  have hx1 : fixedPtX1 18 114 = 19 / 6 := by
    have hu1 : cardanoU1 18 114 = ((Real.sqrt 114 / 6 : ℝ) : ℂ) := by
      rw [cardanoU1_apply, hN]
      norm_num
    rw [fixedPtX1_apply, hu1, ← Complex.ofReal_pow, Complex.ofReal_re, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hA12, hD_pos, hN, hx1, fun hfix ↦ ?_⟩
  have hfst := congr_arg Prod.fst hfix
  rw [symFixedPt1_def, hx1, opWSym_fst] at hfst
  norm_num at hfst

end CardanoZeroDivZero

/-! ### 8. Triple-Point Omission from Parameter Regions (Lines 302–309) -/

section TriplePointOmission

/-- Single-point omission (`main.tex`, lines 302–309): the triple intersection point
`(9 + 8√2, (9 + 8√2 + 3)^2 / 4)` lies in the positive parameter quadrant with `L₀ = LHat1 θ₀`
and `4 * (θ₀ - 1) < L₀`, yet belongs to none of the seven regions `A_{1,0}` through `A_{3,4}`. -/
theorem erratum_triple_point_omitted_from_regions :
    let θ₀ := 9 + 8 * Real.sqrt 2
    let L₀ := (9 + 8 * Real.sqrt 2 + 3) ^ 2 / 4
    0 < θ₀ ∧ 0 < L₀ ∧ L₀ = LHat1 θ₀ ∧ 4 * (θ₀ - 1) < L₀ ∧
    (θ₀, L₀) ∉ regionA10 ∪ regionA12 ∪ regionA22 ∪ regionA14 ∪
      regionA32 ∪ regionA24 ∪ regionA34 := by
  intro θ₀ L₀
  have h17 : 17 < θ₀ := seventeen_lt_nine_add_eight_sqrt_two
  have hθ0 : 0 < θ₀ := by linarith
  have hL0 : 0 < L₀ := by dsimp [L₀]; positivity
  have hL_eq : L₀ = LHat1 θ₀ := LHat1_at_nine_add_eight_sqrt_two.symm
  have h4L : 4 * (θ₀ - 1) < L₀ := by
    dsimp [L₀]
    nlinarith [sq_pos_of_ne_zero (show θ₀ - 5 ≠ 0 by linarith)]
  have h12 : LHat1 θ₀ < LHat2 θ₀ := LHat1_lt_LHat2 h17
  have hθ_eq : θ₀ = 9 + 8 * Real.sqrt 2 := rfl
  have hL_sq : L₀ = (θ₀ + 3) ^ 2 / 4 := rfl
  refine ⟨hθ0, hL0, hL_eq, h4L, ?_⟩
  simp only [mem_union]
  rintro ((((((h | h) | h) | h) | h) | h) | h)
  · rw [mem_regionA10_iff] at h; dsimp only at h
    rcases h with ⟨_, _, _⟩ | ⟨_, _⟩ <;> linarith
  · rw [mem_regionA12_iff] at h; dsimp only at h
    rcases h with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  · rw [mem_regionA22_iff] at h; dsimp only at h
    rcases h with ⟨_, _⟩ | ⟨_, _, _⟩ <;> linarith
  · rw [mem_regionA14_iff] at h; dsimp only at h
    rcases h with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> linarith
  · rw [mem_regionA32_iff] at h; dsimp only at h
    rcases h with ⟨_, _, _, _⟩ | ⟨_, _, _⟩ <;> linarith
  · rw [mem_regionA24_iff] at h; dsimp only at h
    rcases h with ⟨_, _⟩; linarith
  · rw [mem_regionA34_iff] at h; dsimp only at h
    rcases h with ⟨_, _, _⟩; linarith

end TriplePointOmission

end Papers.arxiv_2402_15479
