module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: La Van Thinh, Hoang The Tuan, "A
   Generalized Fractional Halanay Inequality and Its Applications", arXiv:2410.09370,
   https://arxiv.org/abs/2410.09370, DOI: https://doi.org/10.1137/24m1680945. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2410_09370.GeneralSystems
public import Papers.arxiv_2410_09370.PositiveSystems

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Numerical Benchmark Systems, Hurwitz Comparison, and Sign-Discrepancy Witnesses

Formalizes the three numerical fractional delay systems, unboundedness and non-Hurwitz comparison
remarks, explicit Mittag-Leffler decay bounds, and sign-discrepancy counterexamples from Section 4
of La Van Thinh and Hoang The Tuan, *A Generalized Fractional Halanay Inequality and Its
Applications* (`arXiv:2410.09370v1`), proved unconditionally in Lean with standard axioms:

1. **Unbounded $3 \times 3$ positive fractional delay system**: verifies
   continuity, the Metzler property of $A(t)$, entrywise nonnegativity of $B(t)$, unboundedness of
   $|a_{11}(t)|$ and $b_{12}(t)$ on $[0, \infty)$, exact maximum column sums
   $\mu_1(A(t)) = -0.2 - 0.002 t$ and $\mu_1(B(t)) = 0.1 + 0.0015 t$, proportional column-sum
   dominance, global convergence $\Phi(t, \varphi) \to 0$, the subsolution rate $\lambda = 0.075$,
   and the explicit $\ell^1$ trajectory bound for both general continuous $\varphi$ and the
   benchmark initial history `ex1Phi`.
2. **Bounded $2 \times 2$ positive fractional delay system and non-Hurwitz comparison**:
verifies exact column sums, bounded damping with strict margin
   $\mu_1(A(t)) + \mu_1(B(t)) < -0.1$, subsolution rate $\lambda = 0.02$, global convergence and
   explicit $\ell^1$ decay, entrywise domination $A(t) \preceq \hat{A}$ and $B(t) \preceq \hat{B}$,
   and failure of Hurwitz stability for $\hat{A} + \hat{B}$ ($\det(\hat{A} + \hat{B}) = -0.74 < 0$).
3. **Non-positive scalar LMI fractional delay system**: verifies negative delay feedback
   ($\neg\,(B(1)).\mathrm{IsEntrywiseNonneg}$), strict negative definiteness of the $2 \times 2$
   LMI block matrix with $\gamma = 0.3$ and $\sigma = 0.2$, subsolution rate $\lambda = 0.05$,
   global convergence to $0$, and the scalar Mittag-Leffler decay estimate.
4. **Sign-discrepancy witnesses (`-ex1A` and `-ex2A`)**: proves that under the literal printed
   $-A(t) x(t)$ sign in equations `(21)` and `(23)`, $-A(0)$ fails
   to be Metzler, has strictly positive maximum column sum, and admits a nonnegative constant
   initial history whose trajectory strictly exceeds
   $\big(\sup_{s \in [-\tau, 0]} \|\varphi(s)\|_1\big) E_\alpha(-\lambda t^\alpha)$ at a positive
   time $t > 0$ for every $\lambda > 0$.

## Main declarations

- `Papers.arxiv_2410_09370.ex1A`, `Papers.arxiv_2410_09370.ex1B`,
  `Papers.arxiv_2410_09370.ex1Q`, `Papers.arxiv_2410_09370.ex1Phi`,
  `Papers.arxiv_2410_09370.maxColSum_ex1A`, `Papers.arxiv_2410_09370.maxColSum_ex1B`,
  `Papers.arxiv_2410_09370.example1_tendsto_zero`,
  `Papers.arxiv_2410_09370.example1_charFun_nonpos`, `Papers.arxiv_2410_09370.example1_bound`,
  `Papers.arxiv_2410_09370.sSup_l1Norm_ex1Phi_lt`,
  `Papers.arxiv_2410_09370.sSup_l1Norm_ex1Phi_ne`,
  `Papers.arxiv_2410_09370.example1_ex1Phi_bound`.
- `Papers.arxiv_2410_09370.ex2A`, `Papers.arxiv_2410_09370.ex2B`,
  `Papers.arxiv_2410_09370.ex2Q`, `Papers.arxiv_2410_09370.ex2Phi`,
  `Papers.arxiv_2410_09370.ex2AHat`, `Papers.arxiv_2410_09370.ex2BHat`,
  `Papers.arxiv_2410_09370.maxColSum_ex2A`, `Papers.arxiv_2410_09370.maxColSum_ex2B`,
  `Papers.arxiv_2410_09370.div_one_add_sq_lt_inv_sqrt`,
  `Papers.arxiv_2410_09370.example2_charFun_nonpos`,
  `Papers.arxiv_2410_09370.example2_tendsto_zero`, `Papers.arxiv_2410_09370.example2_bound`,
  `Papers.arxiv_2410_09370.not_isHurwitzStable_ex2AHat_add_ex2BHat`.
- `Papers.arxiv_2410_09370.ex3a`, `Papers.arxiv_2410_09370.ex3b`,
  `Papers.arxiv_2410_09370.ex3A`, `Papers.arxiv_2410_09370.ex3B`,
  `Papers.arxiv_2410_09370.ex3Q`, `Papers.arxiv_2410_09370.ex3Phi`,
  `Papers.arxiv_2410_09370.not_isEntrywiseNonneg_ex3B`,
  `Papers.arxiv_2410_09370.isNegDef_ex3_lmi`,
  `Papers.arxiv_2410_09370.example3_charFun_nonpos`,
  `Papers.arxiv_2410_09370.example3_tendsto_zero`, `Papers.arxiv_2410_09370.example3_bound`.
- `Papers.arxiv_2410_09370.not_example1_neg_A`, `Papers.arxiv_2410_09370.not_example2_neg_A`.

## Source correspondence

- `Phuong-trinh-phan-thu-bao-toan-thu-tu-nghiem.tex`, Section 4:
  - Example 4.1 (`\label{Example1}`, lines 553–611) and Remark 4.2 (lines 612–625): `ex1A`, `ex1B`,
    `ex1Q`, `ex1Phi`, `not_bddBelow_ex1A_00`, `not_bddAbove_abs_ex1A_00`, `not_bddAbove_ex1B_01`,
    `maxColSum_ex1A`, `maxColSum_ex1B`, `example1_tendsto_zero`, `example1_charFun_nonpos`,
    `example1_bound`, `sSup_l1Norm_ex1Phi_lt`, `example1_ex1Phi_bound`.
  - Example 4.3 (`\label{Example2}`, lines 627–688) and Remark 4.4 (lines 689–704): `ex2A`, `ex2B`,
    `ex2Q`, `ex2Phi`, `ex2AHat`, `ex2BHat`, `maxColSum_ex2A`, `maxColSum_ex2B`,
    `bddAbove_neg_maxColSum_ex2A`, `maxColSum_ex2A_add_ex2B_lt`, `example2_charFun_nonpos`,
    `example2_tendsto_zero`, `example2_bound`, `matrixEntrywiseLe_ex2A_ex2AHat`,
    `matrixEntrywiseLe_ex2B_ex2BHat`, `not_isHurwitzStable_ex2AHat_add_ex2BHat`.
  - Example 4.5 (lines 707–745): `ex3a`, `ex3b`, `ex3A`, `ex3B`, `ex3Q`, `ex3Phi`,
    `not_isEntrywiseNonneg_ex3B`, `isNegDef_ex3_lmi`, `example3_charFun_nonpos`,
    `example3_tendsto_zero`, `example3_bound`, `example3_ex3Phi_bound`.

## Formalization Notes

- **Sign typo `-A(t)` vs `+A(t)` in equations `(21)` and `(23)`
  (`arXiv:2410.09370v1`, lines 556 and 630)**: Section 3.1 formulates positive delay systems as
  ${}^C D_{0^+}^\alpha x(t) = A(t) x(t) + B(t) x(t - q(t))$ (`\label{Eq-main}`, line 371) with
  $A(t)$ Metzler and negative maximum column sum $\max_j \sum_i a_{ij}(t) < 0$. In Examples 4.1 and
  4.3, the matrices $A(t)$ already have negative diagonal entries and negative column sums, and the
  authors directly apply `\label{Theorem-main}` to $+A(t)$ (lines 575–585 and 647–657), whereas the
  displayed state equations `(21)` and `(23)` carry an extra minus sign $-A(t) x(t)$ (carried over
  from the scalar convention $-a(t) x(t)$ in Example 4.5). Under the literal $-A(t)$ coefficient,
  $-A(0)$ is neither Metzler nor negative-column-sum, and the claimed Mittag-Leffler decay bounds
  fail (`not_example1_neg_A`, `not_example2_neg_A`). Both the intended $+A(t)$ statements and the
  $-A(t)$ counterexamples are formalized here.
- **Initial-history norm bound in Example 4.1 (`arXiv:2410.09370v1`, line 599)**: for
  $\varphi(s) = (0.2 - 0.4\cos s,\, 0.1 + 0.1 s,\, \log(s + 3) - 0.5)^{\mathrm{T}}$ on $[-2, 0]$,
  line 599 writes $\sup_{s \in [-2, 0]} \|\varphi(s)\| = 1.2$ (summing conservative coordinatewise
  bounds); the exact $\ell^1$ supremum on $[-2, 0]$ satisfies
  $\sup_{s \in [-2, 0]} \|\varphi(s)\|_1 \le 1.05 < 1.2$ (`sSup_l1Norm_ex1Phi_lt`), so the
  displayed trajectory bound $\|\Phi(t, \varphi)\|_1 \le 1.2\, E_{0.45}(-0.075 t^{0.45})$ at line
  602 holds strictly (`example1_ex1Phi_bound`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2410_09370

/-! ### Shared Analytical Helpers -/

private lemma continuousOn_matrix_of_entries {d : ℕ} {s : Set ℝ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (h : ∀ i j : Fin d, ContinuousOn (fun t ↦ M t i j) s) :
    ContinuousOn M s :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ h i j

private lemma continuousOn_div_const_add_Ici (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t : ℝ ↦ a / (c + t)) (Ici 0) :=
  continuousOn_const.div (continuousOn_const.add continuousOn_id)
    fun _ ht ↦ by linarith [mem_Ici.mp ht]

private lemma continuousOn_div_sqrt_one_add_Ici (a : ℝ) :
    ContinuousOn (fun t : ℝ ↦ a / Real.sqrt (1 + t)) (Ici 0) :=
  continuousOn_const.div
    (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.add continuousOn_id))
    fun _ ht ↦ (Real.sqrt_pos.mpr (by linarith [mem_Ici.mp ht])).ne'

private lemma inv_sqrt_one_add_le_one {t : ℝ} (ht : 0 ≤ t) :
    1 / Real.sqrt (1 + t) ≤ 1 := by
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + t) := by
    simpa using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + t)
  exact div_le_one_of_le₀ h1 (by positivity)

private lemma halanayCharFun_le_of_delay_mem (α τ a b q lam : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam) (hb : 0 ≤ b) (hq : q ∈ Icc 0 τ) :
    halanayCharFun α a b q lam ≤
      lam - a + b / Real.mittagLefflerOne α (-lam * τ ^ α) := by
  rw [halanayCharFun_def]
  have hanti := Real.antitoneOn_mittagLeffler_neg hα0 hα1 hα1
    (mem_Ici.mpr (mul_nonneg hlam (Real.rpow_nonneg hq.1 α)))
    (mem_Ici.mpr (mul_nonneg hlam (Real.rpow_nonneg (hq.1.trans hq.2) α)))
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.1 hq.2 hα0.le) hlam)
  simp only [neg_mul, ← Real.mittagLefflerOne_def] at hanti ⊢
  exact add_le_add le_rfl (div_le_div_of_nonneg_left hb (mittagLefflerOne_pos_all hα0 hα1 _) hanti)

private lemma mittagLefflerOne_neg_le_one_of_nonneg {α ξ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hξ : 0 ≤ ξ) :
    Real.mittagLefflerOne α (-ξ) ≤ 1 := by
  have h := Real.antitoneOn_mittagLeffler_neg hα0 hα1 hα1 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hξ) hξ
  simpa [← Real.mittagLefflerOne_def] using h

private lemma exists_gt_mittagLeffler_of_pos_drift {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} (i₀ : Fin d)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hdrift : 0 < A 0 i₀ i₀ + B 0 i₀ i₀) :
    ∃ (φ : ℝ → Fin d → ℝ) (t : ℝ),
      ContinuousOn φ (Icc (-τ) 0) ∧ 0 < t ∧
      ∀ lam > 0,
        sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) *
          Real.mittagLefflerOne α (-lam * t ^ α) <
            l1Norm (delaySystemSol α τ A B q φ t) := by
  let v : Fin d → ℝ := Pi.single i₀ 1
  let φ : ℝ → Fin d → ℝ := fun _ ↦ v
  have hφ : ContinuousOn φ (Icc (-τ) 0) := continuousOn_const
  let x := delaySystemSol α τ A B q φ
  have hx_cont : ContinuousOn x (Ici (-τ)) :=
    continuousOn_delaySystemSol hα0 hα1 hτ.le hA hB hq hq_mem hφ
  have hx0 : ContinuousOn x (Ici 0) := hx_cont.mono (Ici_subset_Ici.mpr (by linarith))
  have hx_del : ContinuousOn (fun s ↦ x (s - q s)) (Ici 0) :=
    hx_cont.comp (continuousOn_id.sub hq) fun s hs ↦
      mem_Ici.mpr (by linarith [(hq_mem s hs).2, mem_Ici.mp hs])
  let g : ℝ → ℝ := fun s ↦ ((A s) *ᵥ (x s) + (B s) *ᵥ (x (s - q s))) i₀
  have hg_cont : ContinuousOn g (Ici 0) := by
    have hmul : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) ↦ (p.1 *ᵥ p.2) i₀) := by
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    exact (hmul.comp_continuousOn (hA.prodMk hx0)).add
      (hmul.comp_continuousOn (hB.prodMk hx_del))
  have hg0 : g 0 = A 0 i₀ i₀ + B 0 i₀ i₀ := by
    have h0_mem : (0 : ℝ) ∈ Icc (-τ) 0 := ⟨by linarith, le_rfl⟩
    have hq0_mem : 0 - q 0 ∈ Icc (-τ) 0 :=
      ⟨by linarith [(hq_mem 0 le_rfl).2], by linarith [(hq_mem 0 le_rfl).1]⟩
    change ((A 0) *ᵥ (delaySystemSol α τ A B q φ 0) +
      (B 0) *ᵥ (delaySystemSol α τ A B q φ (0 - q 0))) i₀ = _
    rw [delaySystemSol_of_mem_Icc α τ A B q φ h0_mem,
      delaySystemSol_of_mem_Icc α τ A B q φ hq0_mem]
    simp [φ, v]
  let c : ℝ := (A 0 i₀ i₀ + B 0 i₀ i₀) / 2
  have hc_pos : 0 < c := half_pos hdrift
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hg_cont 0 (mem_Ici.mpr le_rfl))
    c hc_pos
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ_pos
  have hg_ge : ∀ u ∈ Ioo 0 t, c ≤ g u := fun u hu ↦ by
    have hdist : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; dsimp only [t] at hu; linarith [hu.2]
    have hlt := abs_lt.mp (Real.dist_eq (g u) (g 0) ▸ hδ hu.1.le hdist)
    rw [hg0] at hlt; dsimp only [c] at hlt ⊢; linarith
  have hvol := congrFun (delaySystemSol_eq_volterra hα0 hα1 hτ.le hA hB hq hq_mem hφ ht_pos.le) i₀
  rw [Pi.add_apply, vecRlIntegral_apply] at hvol
  have hrl_pos : 0 < rlIntegral α g t := by
    have hconst_pos : 0 < rlIntegral α (fun _ ↦ c) t := by
      rw [rlIntegral_const hα0 ht_pos.le c]
      exact mul_pos (div_pos (Real.rpow_pos_of_pos ht_pos α)
        (Real.Gamma_pos_of_pos (by linarith))) hc_pos
    exact hconst_pos.trans_le (rlIntegral_mono_of_continuousOn hα0 continuousOn_const
      (hg_cont.mono Icc_subset_Ici_self) hg_ge)
  have hxt_gt : 1 < l1Norm (x t) := by
    have hv0 : φ 0 i₀ = 1 := by simp [φ, v]
    have hcoord : 1 < x t i₀ := by
      change 1 < delaySystemSol α τ A B q φ t i₀
      rw [hvol, hv0]; exact lt_add_of_pos_right 1 hrl_pos
    exact hcoord.trans_le ((le_abs_self _).trans (abs_apply_le_l1Norm (x t) i₀))
  have hl1_φ : ∀ s : ℝ, l1Norm (φ s) = 1 := fun _ ↦ by
    rw [l1Norm_def, Finset.sum_eq_single i₀]
    · simp [φ, v]
    · intro j _ hji; simp [φ, v, Pi.single_eq_of_ne hji]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  have hsup : sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) = 1 := by
    simp_rw [hl1_φ]
    rw [Set.Nonempty.image_const (nonempty_Icc.mpr (by linarith)) (1 : ℝ), csSup_singleton]
  refine ⟨φ, t, hφ, ht_pos, fun lam hlam ↦ ?_⟩
  rw [hsup, one_mul, show -lam * t ^ α = -(lam * t ^ α) by ring]
  exact (mittagLefflerOne_neg_le_one_of_nonneg hα0 hα1
    (mul_nonneg hlam.le (Real.rpow_nonneg ht_pos.le α))).trans_lt hxt_gt

/-! ### 1. Unbounded `3 × 3` Positive Fractional Delay System -/

/-- State matrix $A(t) \in \mathbb{R}^{3 \times 3}$ of the unbounded three-dimensional positive
fractional delay benchmark. -/
noncomputable def ex1A (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-0.7 - 1 / Real.sqrt (1 + t) - 0.005 * t,
      1 - 1 / Real.sqrt (1 + t), 0.3 + 0.2 * Real.sin t],
    ![0.1 + 0.003 * t, -3 - 0.8 / (1 + t) - 0.003 * t, 0.15 + 0.001 * t],
    ![0.4 + 1 / Real.sqrt (1 + t), 1 + 0.8 / (1 + t) + 0.001 * t, -1 - 0.004 * t]]

lemma ex1A_def (t : ℝ) :
    ex1A t = Matrix.of ![![-0.7 - 1 / Real.sqrt (1 + t) - 0.005 * t,
        1 - 1 / Real.sqrt (1 + t), 0.3 + 0.2 * Real.sin t],
      ![0.1 + 0.003 * t, -3 - 0.8 / (1 + t) - 0.003 * t, 0.15 + 0.001 * t],
      ![0.4 + 1 / Real.sqrt (1 + t), 1 + 0.8 / (1 + t) + 0.001 * t, -1 - 0.004 * t]] := rfl

@[simp, grind =] theorem ex1A_apply_00 (t : ℝ) :
    ex1A t 0 0 = -0.7 - 1 / Real.sqrt (1 + t) - 0.005 * t := rfl
@[simp, grind =] theorem ex1A_apply_01 (t : ℝ) : ex1A t 0 1 = 1 - 1 / Real.sqrt (1 + t) := rfl
@[simp, grind =] theorem ex1A_apply_02 (t : ℝ) : ex1A t 0 2 = 0.3 + 0.2 * Real.sin t := rfl
@[simp, grind =] theorem ex1A_apply_10 (t : ℝ) : ex1A t 1 0 = 0.1 + 0.003 * t := rfl
@[simp, grind =] theorem ex1A_apply_11 (t : ℝ) :
    ex1A t 1 1 = -3 - 0.8 / (1 + t) - 0.003 * t := rfl
@[simp, grind =] theorem ex1A_apply_12 (t : ℝ) : ex1A t 1 2 = 0.15 + 0.001 * t := rfl
@[simp, grind =] theorem ex1A_apply_20 (t : ℝ) : ex1A t 2 0 = 0.4 + 1 / Real.sqrt (1 + t) := rfl
@[simp, grind =] theorem ex1A_apply_21 (t : ℝ) :
    ex1A t 2 1 = 1 + 0.8 / (1 + t) + 0.001 * t := rfl
@[simp, grind =] theorem ex1A_apply_22 (t : ℝ) : ex1A t 2 2 = -1 - 0.004 * t := rfl

/-- Delayed feedback matrix $B(t) \in \mathbb{R}^{3 \times 3}$ of the unbounded three-dimensional
positive fractional delay benchmark. -/
noncomputable def ex1B (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0.002 * t ^ 2 * (Real.sin t) ^ 2 / (1 + t ^ 2), 0.0015 * t, 0],
    ![0.0005 * t, 0.05 + 0.1 / (2 + t), 0.001 * t],
    ![0.1, 0.05 - 0.1 / (2 + t), 0.12 / (3 + t)]]

lemma ex1B_def (t : ℝ) :
    ex1B t = Matrix.of ![![0.002 * t ^ 2 * (Real.sin t) ^ 2 / (1 + t ^ 2), 0.0015 * t, 0],
      ![0.0005 * t, 0.05 + 0.1 / (2 + t), 0.001 * t],
      ![0.1, 0.05 - 0.1 / (2 + t), 0.12 / (3 + t)]] := rfl

@[simp, grind =] theorem ex1B_apply_00 (t : ℝ) :
    ex1B t 0 0 = 0.002 * t ^ 2 * (Real.sin t) ^ 2 / (1 + t ^ 2) := rfl
@[simp, grind =] theorem ex1B_apply_01 (t : ℝ) : ex1B t 0 1 = 0.0015 * t := rfl
@[simp, grind =] theorem ex1B_apply_02 (t : ℝ) : ex1B t 0 2 = 0 := rfl
@[simp, grind =] theorem ex1B_apply_10 (t : ℝ) : ex1B t 1 0 = 0.0005 * t := rfl
@[simp, grind =] theorem ex1B_apply_11 (t : ℝ) : ex1B t 1 1 = 0.05 + 0.1 / (2 + t) := rfl
@[simp, grind =] theorem ex1B_apply_12 (t : ℝ) : ex1B t 1 2 = 0.001 * t := rfl
@[simp, grind =] theorem ex1B_apply_20 (t : ℝ) : ex1B t 2 0 = 0.1 := rfl
@[simp, grind =] theorem ex1B_apply_21 (t : ℝ) : ex1B t 2 1 = 0.05 - 0.1 / (2 + t) := rfl
@[simp, grind =] theorem ex1B_apply_22 (t : ℝ) : ex1B t 2 2 = 0.12 / (3 + t) := rfl

/-- Time-varying delay $q(t) = 2 - \cos^4 t$ for the three-dimensional positive system. -/
noncomputable def ex1Q (t : ℝ) : ℝ := 2 - (Real.cos t) ^ 4

lemma ex1Q_def (t : ℝ) : ex1Q t = 2 - (Real.cos t) ^ 4 := rfl

/-- Benchmark initial history $\varphi(s) = (0.2 - 0.4 \cos s,\, 0.1 + 0.1 s,\, \log(s + 3) - 0.5)$
on $[-2, 0]$. -/
noncomputable def ex1Phi (s : ℝ) : Fin 3 → ℝ :=
  ![0.2 - 0.4 * Real.cos s, 0.1 + 0.1 * s, Real.log (s + 3) - 0.5]

lemma ex1Phi_def (s : ℝ) :
    ex1Phi s = ![0.2 - 0.4 * Real.cos s, 0.1 + 0.1 * s, Real.log (s + 3) - 0.5] := rfl

@[simp, grind =] theorem ex1Phi_apply_0 (s : ℝ) : ex1Phi s 0 = 0.2 - 0.4 * Real.cos s := rfl
@[simp, grind =] theorem ex1Phi_apply_1 (s : ℝ) : ex1Phi s 1 = 0.1 + 0.1 * s := rfl
@[simp, grind =] theorem ex1Phi_apply_2 (s : ℝ) : ex1Phi s 2 = Real.log (s + 3) - 0.5 := rfl

/-- Continuity of `ex1A` on $[0, \infty)$. -/
theorem continuousOn_ex1A : ContinuousOn ex1A (Ici 0) := by
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ex1A_apply_00, ex1A_apply_01, ex1A_apply_02, ex1A_apply_10, ex1A_apply_11, ex1A_apply_12,
    ex1A_apply_20, ex1A_apply_21, ex1A_apply_22]
  · exact (continuousOn_const.sub (continuousOn_div_sqrt_one_add_Ici 1)).sub
      (continuousOn_const.mul continuousOn_id)
  · exact continuousOn_const.sub (continuousOn_div_sqrt_one_add_Ici 1)
  · fun_prop
  · fun_prop
  · exact (continuousOn_const.sub (continuousOn_div_const_add_Ici 0.8 zero_lt_one)).sub
      (continuousOn_const.mul continuousOn_id)
  · fun_prop
  · exact continuousOn_const.add (continuousOn_div_sqrt_one_add_Ici 1)
  · exact (continuousOn_const.add (continuousOn_div_const_add_Ici 0.8 zero_lt_one)).add
      (continuousOn_const.mul continuousOn_id)
  · fun_prop

/-- Continuity of `ex1B` on $[0, \infty)$. -/
theorem continuousOn_ex1B : ContinuousOn ex1B (Ici 0) := by
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ex1B_apply_00, ex1B_apply_01, ex1B_apply_02, ex1B_apply_10, ex1B_apply_11, ex1B_apply_12,
    ex1B_apply_20, ex1B_apply_21, ex1B_apply_22]
  · exact ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
      ((Real.continuous_sin.pow 2).continuousOn)).div
      (continuousOn_const.add (continuousOn_id.pow 2)) fun _ _ ↦ by positivity
  · fun_prop
  · fun_prop
  · fun_prop
  · exact continuousOn_const.add (continuousOn_div_const_add_Ici 0.1 zero_lt_two)
  · fun_prop
  · fun_prop
  · exact continuousOn_const.sub (continuousOn_div_const_add_Ici 0.1 zero_lt_two)
  · exact continuousOn_div_const_add_Ici 0.12 (by norm_num)

/-- Continuity of `ex1Q` on $[0, \infty)$. -/
theorem continuousOn_ex1Q : ContinuousOn ex1Q (Ici 0) := by
  rw [show ex1Q = fun t ↦ 2 - (Real.cos t) ^ 4 from funext ex1Q_def]; fun_prop

/-- Delay bounds $q(t) = 2 - \cos^4 t \in [0, 2]$ for all $t \in \mathbb{R}$. -/
theorem ex1Q_mem_Icc (t : ℝ) : ex1Q t ∈ Icc 0 2 := by
  rw [ex1Q_def]
  have hcos4_nn : 0 ≤ (Real.cos t) ^ 4 := by positivity
  have hcos4_le : (Real.cos t) ^ 4 ≤ 1 := by
    calc (Real.cos t) ^ 4 = ((Real.cos t) ^ 2) ^ 2 := by ring
      _ ≤ 1 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (Real.cos_sq_le_one t) 2
      _ = 1 := one_pow 2
  exact ⟨by linarith, by linarith⟩

/-- Metzler property of `ex1A t` for all $t \ge 0$. -/
theorem isMetzler_ex1A {t : ℝ} (ht : 0 ≤ t) : (ex1A t).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.mk_one, ex1A_apply_01]
    linarith [inv_sqrt_one_add_le_one ht]
  · simp only [Fin.zero_eta, Fin.reduceFinMk, ex1A_apply_02]
    linarith [Real.neg_one_le_sin t]
  · simp only [Fin.mk_one, Fin.zero_eta, ex1A_apply_10]; positivity
  · exact absurd rfl hij
  · simp only [Fin.mk_one, Fin.reduceFinMk, ex1A_apply_12]; positivity
  · simp only [Fin.reduceFinMk, Fin.zero_eta, ex1A_apply_20]; positivity
  · simp only [Fin.reduceFinMk, Fin.mk_one, ex1A_apply_21]; positivity
  · exact absurd rfl hij

/-- Entrywise nonnegativity of `ex1B t` for all $t \ge 0$. -/
theorem isEntrywiseNonneg_ex1B {t : ℝ} (ht : 0 ≤ t) : (ex1B t).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ex1B_apply_00, ex1B_apply_01, ex1B_apply_02, ex1B_apply_10, ex1B_apply_11, ex1B_apply_12,
    ex1B_apply_20, ex1B_apply_21, ex1B_apply_22] <;> try positivity
  have hdiv : 0.1 / (2 + t) ≤ 0.05 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

/-- Unboundedness below of `ex1A t 0 0` on $[0, \infty)$. -/
theorem not_bddBelow_ex1A_00 : ¬ BddBelow ((fun t ↦ ex1A t 0 0) '' Ici 0) := by
  rintro ⟨M, hM⟩
  let t : ℝ := 200 * (max (-M) 0 + 1)
  have hle : M ≤ ex1A t 0 0 := hM ⟨t, mem_Ici.mpr (by positivity), rfl⟩
  rw [ex1A_apply_00] at hle
  have hsqrt : 0 ≤ 1 / Real.sqrt (1 + t) := by positivity
  have ht_val : 0.005 * t = max (-M) 0 + 1 := by dsimp only [t]; ring
  linarith [le_max_left (-M) 0]

/-- Unboundedness above of `|ex1A t 0 0|` on $[0, \infty)$. -/
theorem not_bddAbove_abs_ex1A_00 : ¬ BddAbove ((fun t ↦ |ex1A t 0 0|) '' Ici 0) := by
  rintro ⟨M, hM⟩
  let t : ℝ := 200 * (max M 0 + 1)
  have hle : |ex1A t 0 0| ≤ M := hM ⟨t, mem_Ici.mpr (by positivity), rfl⟩
  have hneg : ex1A t 0 0 ≤ -(max M 0 + 1) := by
    rw [ex1A_apply_00]
    have hsqrt : 0 ≤ 1 / Real.sqrt (1 + t) := by positivity
    have ht_val : 0.005 * t = max M 0 + 1 := by dsimp only [t]; ring
    linarith
  linarith [neg_le_abs (ex1A t 0 0), le_max_left M 0]

/-- Unboundedness above of `ex1B t 0 1` on $[0, \infty)$. -/
theorem not_bddAbove_ex1B_01 : ¬ BddAbove ((fun t ↦ ex1B t 0 1) '' Ici 0) := by
  rintro ⟨M, hM⟩
  let t : ℝ := 1000 * (max M 0 + 1)
  have hle : ex1B t 0 1 ≤ M := hM ⟨t, mem_Ici.mpr (by positivity), rfl⟩
  rw [ex1B_apply_01] at hle
  have ht_val : 0.0015 * t = 1.5 * (max M 0 + 1) := by dsimp only [t]; ring
  linarith [le_max_left M 0, le_max_right M 0]

/-- Exact maximum column sum $\max_{1 \le j \le 3} \sum_{i=1}^3 a_{ij}(t) = -0.2 - 0.002 t$ for
all $t \ge 0$. -/
theorem maxColSum_ex1A {t : ℝ} (ht : 0 ≤ t) : maxColSum (ex1A t) = -0.2 - 0.002 * t := by
  rw [maxColSum_eq_iff]
  refine ⟨fun j ↦ ?_, 0, ?_⟩
  · fin_cases j <;> rw [Fin.sum_univ_three]
    · simp only [Fin.zero_eta, ex1A_apply_00, ex1A_apply_10, ex1A_apply_20]; linarith
    · simp only [Fin.mk_one, ex1A_apply_01, ex1A_apply_11, ex1A_apply_21]
      have hsqrt : 0 ≤ 1 / Real.sqrt (1 + t) := by positivity
      linarith
    · simp only [Fin.reduceFinMk, ex1A_apply_02, ex1A_apply_12, ex1A_apply_22]
      linarith [Real.sin_le_one t]
  · rw [Fin.sum_univ_three, ex1A_apply_00, ex1A_apply_10, ex1A_apply_20]; ring

/-- Exact maximum column sum $\max_{1 \le j \le 3} \sum_{i=1}^3 b_{ij}(t) = 0.1 + 0.0015 t$ for
all $t \ge 0$. -/
theorem maxColSum_ex1B {t : ℝ} (ht : 0 ≤ t) : maxColSum (ex1B t) = 0.1 + 0.0015 * t := by
  rw [maxColSum_eq_iff]
  refine ⟨fun j ↦ ?_, 1, ?_⟩
  · fin_cases j <;> rw [Fin.sum_univ_three]
    · simp only [Fin.zero_eta, ex1B_apply_00, ex1B_apply_10, ex1B_apply_20]
      have hsin : 0.002 * t ^ 2 * (Real.sin t) ^ 2 / (1 + t ^ 2) ≤
          0.002 * t ^ 2 / (1 + t ^ 2) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith [Real.sin_sq_le_one t, sq_nonneg t]
      have hrat : 0.002 * t ^ 2 / (1 + t ^ 2) ≤ 0.001 * t := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : 0 ≤ 0.001 * t * (t - 1) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
        linarith [show 0.001 * t * (1 + t ^ 2) - 0.002 * t ^ 2 = 0.001 * t * (t - 1) ^ 2 by ring]
      linarith
    · simp only [Fin.mk_one, ex1B_apply_01, ex1B_apply_11, ex1B_apply_21]; linarith
    · simp only [Fin.reduceFinMk, ex1B_apply_02, ex1B_apply_12, ex1B_apply_22]
      have hdiv : 0.12 / (3 + t) ≤ 0.04 := by rw [div_le_iff₀ (by linarith)]; linarith
      linarith
  · rw [Fin.sum_univ_three, ex1B_apply_01, ex1B_apply_11, ex1B_apply_21]; ring

/-- Uniform negative upper bound $\mu_1(A(t)) \le -0.2$ on $[0, \infty)$ for `ex1A`. -/
theorem maxColSum_ex1A_le {t : ℝ} (ht : 0 ≤ t) : maxColSum (ex1A t) ≤ -0.2 := by
  rw [maxColSum_ex1A ht]; linarith

/-- Proportional column-sum ratio bound $-0.75 \le \mu_1(B(t)) / \mu_1(A(t))$ on $[0, \infty)$ for
`ex1A` and `ex1B`. -/
theorem le_div_maxColSum_ex1B_ex1A {t : ℝ} (ht : 0 ≤ t) :
    -0.75 ≤ maxColSum (ex1B t) / maxColSum (ex1A t) := by
  rw [maxColSum_ex1A ht, maxColSum_ex1B ht, le_div_iff_of_neg (by linarith)]; linarith

/-- Global convergence $\lim_{t \to \infty} \Phi(t, \varphi) = 0$ for every continuous initial
history $\varphi \in C([-2, 0]; \mathbb{R}^3)$ of the unbounded $3 \times 3$ positive system. -/
theorem example1_tendsto_zero (φ : ℝ → Fin 3 → ℝ) (hφ : ContinuousOn φ (Icc (-2) 0)) :
    Tendsto (delaySystemSol 0.45 2 ex1A ex1B ex1Q φ) atTop (𝓝 0) :=
  (positive_delay_system_mittagLeffler_stability (by norm_num) (by norm_num) zero_lt_two
    continuousOn_ex1A continuousOn_ex1B continuousOn_ex1Q (fun t _ ↦ ex1Q_mem_Icc t)
    (fun _ ht ↦ isMetzler_ex1A ht) (fun _ ht ↦ isEntrywiseNonneg_ex1B ht)
    (a₀ := 0.2) (p := 0.75) (by norm_num) ⟨by norm_num, by norm_num⟩
    (fun _ ht ↦ maxColSum_ex1A_le ht) (fun _ ht ↦ le_div_maxColSum_ex1B_ex1A ht) hφ).1

/-- Pointwise subsolution inequality $h(0.075) \le 0$ on $[0, \infty)$ for the unbounded
$3 \times 3$ positive fractional delay system. -/
theorem example1_charFun_nonpos {t : ℝ} (ht : 0 ≤ t) :
    halanayCharFun 0.45 (-maxColSum (ex1A t)) (maxColSum (ex1B t)) (ex1Q t) 0.075 ≤ 0 := by
  rw [maxColSum_ex1A ht, maxColSum_ex1B ht, show -(-0.2 - 0.002 * t) = 0.2 + 0.002 * t by ring]
  have h1 := halanayCharFun_le_of_delay_mem 0.45 2 (0.2 + 0.002 * t) (0.1 + 0.0015 * t) (ex1Q t)
    0.075 (by norm_num) (by norm_num) (by norm_num) (by positivity) (ex1Q_mem_Icc t)
  have hdiv : (0.1 + 0.0015 * t) / Real.mittagLefflerOne 0.45 (-0.075 * (2 : ℝ) ^ (0.45 : ℝ)) <
      (0.1 + 0.0015 * t) / 0.8 :=
    div_lt_div_of_pos_left (by positivity) (by norm_num) mittagLefflerOne_ex1_gt
  have halg : 0.075 - (0.2 + 0.002 * t) + (0.1 + 0.0015 * t) / 0.8 = -0.000125 * t := by ring
  linarith

/-- Explicit $\ell^1$ Mittag-Leffler decay bound with rate $\lambda = 0.075$ for every continuous
initial history $\varphi \in C([-2, 0]; \mathbb{R}^3)$ of the unbounded $3 \times 3$ system. -/
theorem example1_bound (φ : ℝ → Fin 3 → ℝ) (hφ : ContinuousOn φ (Icc (-2) 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    l1Norm (delaySystemSol 0.45 2 ex1A ex1B ex1Q φ t) ≤
      sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-2) 0) *
        Real.mittagLefflerOne 0.45 (-0.075 * t ^ (0.45 : ℝ)) :=
  (positive_delay_system_bound_of_charFun_nonpos (by norm_num) (by norm_num) zero_lt_two
    continuousOn_ex1A continuousOn_ex1B continuousOn_ex1Q (fun s _ ↦ ex1Q_mem_Icc s)
    (fun _ hs ↦ isMetzler_ex1A hs) (fun _ hs ↦ isEntrywiseNonneg_ex1B hs) (by norm_num)
    (fun _ hs ↦ example1_charFun_nonpos hs) hφ).1 t ht

/-- Continuity of the benchmark initial history `ex1Phi` on $[-2, 0]$. -/
theorem continuousOn_ex1Phi : ContinuousOn ex1Phi (Icc (-2) 0) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    ex1Phi_apply_0, ex1Phi_apply_1, ex1Phi_apply_2]
  · fun_prop
  · fun_prop
  · exact (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) fun s hs ↦ by
      simp only [mem_compl_iff, mem_singleton_iff, Pi.add_apply, id_eq]
      linarith [hs.1]).sub continuousOn_const

/-- Pointwise bound $\|\mathrm{ex1Phi}(s)\|_1 \le 1.05$ across $s \in [-2, 0]$. -/
theorem l1Norm_ex1Phi_le {s : ℝ} (hs : s ∈ Icc (-2) 0) : l1Norm (ex1Phi s) ≤ 1.05 := by
  rw [l1Norm_def, Fin.sum_univ_three, ex1Phi_apply_0, ex1Phi_apply_1, ex1Phi_apply_2]
  have hpi := Real.pi_gt_d2
  have hlog0 : 0 ≤ Real.log (s + 3) := Real.log_nonneg (by linarith [hs.1])
  rcases le_or_gt s (-1) with hs1 | hs1
  · have hcos_lb : -1 / 2 ≤ Real.cos s := by
      have hle : Real.cos (2 * Real.pi / 3) ≤ Real.cos (-s) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith [hs.1])
      have hval : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
        ring
      rwa [hval, Real.cos_neg] at hle
    have h1 : |0.2 - 0.4 * Real.cos s| ≤ 0.4 :=
      abs_le.mpr ⟨by linarith [Real.cos_le_one s], by linarith⟩
    have h2 : |0.1 + 0.1 * s| ≤ 0.1 := abs_le.mpr ⟨by linarith [hs.1], by linarith⟩
    have hexp : s + 3 ≤ Real.exp 0.9 := by
      have he03 : (1.3 : ℝ) ≤ Real.exp 0.3 := by
        simpa [show (0.3 : ℝ) + 1 = 1.3 by norm_num] using Real.add_one_le_exp (0.3 : ℝ)
      calc s + 3 ≤ 2 := by linarith
        _ ≤ (1.3 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 0.3) ^ 3 := pow_le_pow_left₀ (by norm_num) he03 3
        _ = Real.exp 0.9 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog_ub : Real.log (s + 3) ≤ 0.9 :=
      (Real.log_le_log (by linarith [hs.1]) hexp).trans_eq (Real.log_exp 0.9)
    have h3 : |Real.log (s + 3) - 0.5| ≤ 0.5 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have hcos_nn : 0 ≤ Real.cos s := by
      rw [← Real.cos_neg]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.2], by linarith⟩
    have h1 : |0.2 - 0.4 * Real.cos s| ≤ 0.2 :=
      abs_le.mpr ⟨by linarith [Real.cos_le_one s], by linarith⟩
    have h2 : |0.1 + 0.1 * s| ≤ 0.1 := abs_le.mpr ⟨by linarith, by linarith [hs.2]⟩
    have hexp : s + 3 ≤ Real.exp 1.25 := by
      have he025 : (1.25 : ℝ) ≤ Real.exp 0.25 := by
        simpa [show (0.25 : ℝ) + 1 = 1.25 by norm_num] using Real.add_one_le_exp (0.25 : ℝ)
      calc s + 3 ≤ 3 := by linarith [hs.2]
        _ ≤ (1.25 : ℝ) ^ 5 := by norm_num
        _ ≤ (Real.exp 0.25) ^ 5 := pow_le_pow_left₀ (by norm_num) he025 5
        _ = Real.exp 1.25 := by rw [← Real.exp_nat_mul]; norm_num
    have hlog_ub : Real.log (s + 3) ≤ 1.25 :=
      (Real.log_le_log (by linarith) hexp).trans_eq (Real.log_exp 1.25)
    have h3 : |Real.log (s + 3) - 0.5| ≤ 0.75 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Strict upper bound $\sup_{s \in [-2, 0]} \|\mathrm{ex1Phi}(s)\|_1 < 1.2$. -/
theorem sSup_l1Norm_ex1Phi_lt :
    sSup ((fun s ↦ l1Norm (ex1Phi s)) '' Icc (-2) 0) < 1.2 := by
  have hle : sSup ((fun s ↦ l1Norm (ex1Phi s)) '' Icc (-2) 0) ≤ 1.05 := by
    refine csSup_le ⟨_, ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact l1Norm_ex1Phi_le hs
  linarith

/-- Non-equality $\sup_{s \in [-2, 0]} \|\mathrm{ex1Phi}(s)\|_1 \ne 1.2$ clarifying the
conservative triangle-inequality upper bound in Example 4.1. -/
theorem sSup_l1Norm_ex1Phi_ne :
    sSup ((fun s ↦ l1Norm (ex1Phi s)) '' Icc (-2) 0) ≠ 1.2 :=
  sSup_l1Norm_ex1Phi_lt.ne

/-- Explicit Mittag-Leffler trajectory estimate
$\|\Phi(t, \mathrm{ex1Phi})\|_1 \le 1.2\, E_{0.45}(-0.075 t^{0.45})$ for all $t \ge 0$. -/
theorem example1_ex1Phi_bound {t : ℝ} (ht : 0 ≤ t) :
    l1Norm (delaySystemSol 0.45 2 ex1A ex1B ex1Q ex1Phi t) ≤
      1.2 * Real.mittagLefflerOne 0.45 (-0.075 * t ^ (0.45 : ℝ)) :=
  (example1_bound ex1Phi continuousOn_ex1Phi ht).trans <| mul_le_mul_of_nonneg_right
    sSup_l1Norm_ex1Phi_lt.le (mittagLefflerOne_pos_all (by norm_num) (by norm_num) _).le

/-! ### 2. Bounded `2 × 2` Positive System With Non-Hurwitz Dominant Matrix -/

/-- State matrix $A(t) \in \mathbb{R}^{2 \times 2}$ of the bounded two-dimensional positive
fractional delay benchmark. -/
noncomputable def ex2A (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-3 - 1 / Real.sqrt (1 + t), 5 - 1 / Real.sqrt (1 + t)],
    ![0.2 + 1 / (1 + t), -6.6 - 0.2 / Real.sqrt (1 + t)]]

lemma ex2A_def (t : ℝ) :
    ex2A t = Matrix.of ![![-3 - 1 / Real.sqrt (1 + t), 5 - 1 / Real.sqrt (1 + t)],
      ![0.2 + 1 / (1 + t), -6.6 - 0.2 / Real.sqrt (1 + t)]] := rfl

@[simp, grind =] theorem ex2A_apply_00 (t : ℝ) : ex2A t 0 0 = -3 - 1 / Real.sqrt (1 + t) := rfl
@[simp, grind =] theorem ex2A_apply_01 (t : ℝ) : ex2A t 0 1 = 5 - 1 / Real.sqrt (1 + t) := rfl
@[simp, grind =] theorem ex2A_apply_10 (t : ℝ) : ex2A t 1 0 = 0.2 + 1 / (1 + t) := rfl
@[simp, grind =] theorem ex2A_apply_11 (t : ℝ) : ex2A t 1 1 = -6.6 - 0.2 / Real.sqrt (1 + t) := rfl

/-- Delayed feedback matrix $B(t) \in \mathbb{R}^{2 \times 2}$ of the bounded two-dimensional
positive fractional delay benchmark. -/
noncomputable def ex2B (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![t * (Real.sin t) ^ 2 / (1 + t ^ 2), 1.15 + 0.1 / (2 + t)],
    ![1.5, 0.1 + 0.2 / (2 + t)]]

lemma ex2B_def (t : ℝ) :
    ex2B t = Matrix.of ![![t * (Real.sin t) ^ 2 / (1 + t ^ 2), 1.15 + 0.1 / (2 + t)],
      ![1.5, 0.1 + 0.2 / (2 + t)]] := rfl

@[simp, grind =] theorem ex2B_apply_00 (t : ℝ) :
    ex2B t 0 0 = t * (Real.sin t) ^ 2 / (1 + t ^ 2) := rfl
@[simp, grind =] theorem ex2B_apply_01 (t : ℝ) : ex2B t 0 1 = 1.15 + 0.1 / (2 + t) := rfl
@[simp, grind =] theorem ex2B_apply_10 (t : ℝ) : ex2B t 1 0 = 1.5 := rfl
@[simp, grind =] theorem ex2B_apply_11 (t : ℝ) : ex2B t 1 1 = 0.1 + 0.2 / (2 + t) := rfl

/-- Time-varying delay $q(t) = (1 + e^{-t}) / 2$ for the two-dimensional positive system. -/
noncomputable def ex2Q (t : ℝ) : ℝ := (1 + Real.exp (-t)) / 2

lemma ex2Q_def (t : ℝ) : ex2Q t = (1 + Real.exp (-t)) / 2 := rfl

/-- Benchmark initial history $\varphi(s) = (0.3 + 0.4 \sin s,\, 0.1 + 0.5 s)^{\mathrm{T}}$ on
$[-1, 0]$. -/
noncomputable def ex2Phi (s : ℝ) : Fin 2 → ℝ := ![0.3 + 0.4 * Real.sin s, 0.1 + 0.5 * s]

lemma ex2Phi_def (s : ℝ) : ex2Phi s = ![0.3 + 0.4 * Real.sin s, 0.1 + 0.5 * s] := rfl

@[simp, grind =] theorem ex2Phi_apply_0 (s : ℝ) : ex2Phi s 0 = 0.3 + 0.4 * Real.sin s := rfl
@[simp, grind =] theorem ex2Phi_apply_1 (s : ℝ) : ex2Phi s 1 = 0.1 + 0.5 * s := rfl

/-- Constant entrywise upper-bound state matrix $\hat{A} = \begin{pmatrix} -3 & 5 \\ 1.2 & -6.6
\end{pmatrix}$. -/
noncomputable def ex2AHat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-3, 5], ![1.2, -6.6]]

lemma ex2AHat_def : ex2AHat = Matrix.of ![![-3, 5], ![1.2, -6.6]] := rfl

@[simp, grind =] theorem ex2AHat_apply_00 : ex2AHat 0 0 = -3 := rfl
@[simp, grind =] theorem ex2AHat_apply_01 : ex2AHat 0 1 = 5 := rfl
@[simp, grind =] theorem ex2AHat_apply_10 : ex2AHat 1 0 = 1.2 := rfl
@[simp, grind =] theorem ex2AHat_apply_11 : ex2AHat 1 1 = -6.6 := rfl

/-- Constant entrywise upper-bound delayed matrix $\hat{B} = \begin{pmatrix} 0.5 & 1.2 \\ 1.5 & 0.2
\end{pmatrix}$. -/
noncomputable def ex2BHat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0.5, 1.2], ![1.5, 0.2]]

lemma ex2BHat_def : ex2BHat = Matrix.of ![![0.5, 1.2], ![1.5, 0.2]] := rfl

@[simp, grind =] theorem ex2BHat_apply_00 : ex2BHat 0 0 = 0.5 := rfl
@[simp, grind =] theorem ex2BHat_apply_01 : ex2BHat 0 1 = 1.2 := rfl
@[simp, grind =] theorem ex2BHat_apply_10 : ex2BHat 1 0 = 1.5 := rfl
@[simp, grind =] theorem ex2BHat_apply_11 : ex2BHat 1 1 = 0.2 := rfl

/-- Continuity of `ex2A` on $[0, \infty)$. -/
theorem continuousOn_ex2A : ContinuousOn ex2A (Ici 0) := by
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    ex2A_apply_00, ex2A_apply_01, ex2A_apply_10, ex2A_apply_11]
  · exact continuousOn_const.sub (continuousOn_div_sqrt_one_add_Ici 1)
  · exact continuousOn_const.sub (continuousOn_div_sqrt_one_add_Ici 1)
  · exact continuousOn_const.add (continuousOn_div_const_add_Ici 1 zero_lt_one)
  · exact continuousOn_const.sub (continuousOn_div_sqrt_one_add_Ici 0.2)

/-- Continuity of `ex2B` on $[0, \infty)$. -/
theorem continuousOn_ex2B : ContinuousOn ex2B (Ici 0) := by
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    ex2B_apply_00, ex2B_apply_01, ex2B_apply_10, ex2B_apply_11]
  · exact (continuousOn_id.mul (Real.continuous_sin.pow 2).continuousOn).div
      (continuousOn_const.add (continuousOn_id.pow 2)) fun _ _ ↦ by positivity
  · exact continuousOn_const.add (continuousOn_div_const_add_Ici 0.1 zero_lt_two)
  · fun_prop
  · exact continuousOn_const.add (continuousOn_div_const_add_Ici 0.2 zero_lt_two)

/-- Continuity of `ex2Q` on $[0, \infty)$. -/
theorem continuousOn_ex2Q : ContinuousOn ex2Q (Ici 0) := by
  rw [show ex2Q = fun t ↦ (1 + Real.exp (-t)) / 2 from funext ex2Q_def]; fun_prop

/-- Delay bounds $q(t) = (1 + e^{-t}) / 2 \in [0, 1]$ for all $t \ge 0$. -/
theorem ex2Q_mem_Icc {t : ℝ} (ht : 0 ≤ t) : ex2Q t ∈ Icc 0 1 := by
  rw [ex2Q_def]
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Metzler property of `ex2A t` for all $t \ge 0$. -/
theorem isMetzler_ex2A {t : ℝ} (ht : 0 ≤ t) : (ex2A t).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.mk_one, ex2A_apply_01]
    linarith [inv_sqrt_one_add_le_one ht]
  · simp only [Fin.mk_one, Fin.zero_eta, ex2A_apply_10]; positivity
  · exact absurd rfl hij

/-- Entrywise nonnegativity of `ex2B t` for all $t \ge 0$. -/
theorem isEntrywiseNonneg_ex2B {t : ℝ} (ht : 0 ≤ t) : (ex2B t).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    ex2B_apply_00, ex2B_apply_01, ex2B_apply_10, ex2B_apply_11] <;> positivity

/-- Exact maximum column sum
$\max_{j \in \{1, 2\}} \sum_{i=1}^2 a_{ij}(t) = -1.6 - 1.2 / \sqrt{1+t}$ for all $t \ge 0$. -/
theorem maxColSum_ex2A {t : ℝ} (ht : 0 ≤ t) :
    maxColSum (ex2A t) = -1.6 - 1.2 / Real.sqrt (1 + t) := by
  rw [maxColSum_eq_iff]
  refine ⟨fun j ↦ ?_, 1, ?_⟩
  · fin_cases j <;> rw [Fin.sum_univ_two]
    · simp only [Fin.zero_eta, ex2A_apply_00, ex2A_apply_10]
      have hinv1 : 1 / (1 + t) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have hsqrt := inv_sqrt_one_add_le_one ht
      have hrel : -1.6 - 1.2 / Real.sqrt (1 + t) -
          (-3 - 1 / Real.sqrt (1 + t) + (0.2 + 1 / (1 + t))) =
          1.2 - 0.2 * (1 / Real.sqrt (1 + t)) - 1 / (1 + t) := by ring
      linarith
    · simp only [Fin.mk_one, ex2A_apply_01, ex2A_apply_11]; exact le_of_eq (by ring)
  · rw [Fin.sum_univ_two, ex2A_apply_01, ex2A_apply_11]; ring

/-- Exact maximum column sum
$\max_{j \in \{1, 2\}} \sum_{i=1}^2 b_{ij}(t) = 1.5 + t \sin^2 t / (1 + t^2)$ for all $t \ge 0$. -/
theorem maxColSum_ex2B {t : ℝ} (ht : 0 ≤ t) :
    maxColSum (ex2B t) = 1.5 + t * (Real.sin t) ^ 2 / (1 + t ^ 2) := by
  rw [maxColSum_eq_iff]
  refine ⟨fun j ↦ ?_, 0, ?_⟩
  · fin_cases j <;> rw [Fin.sum_univ_two]
    · simp only [Fin.zero_eta, ex2B_apply_00, ex2B_apply_10]; linarith
    · simp only [Fin.mk_one, ex2B_apply_01, ex2B_apply_11]
      have h01 : 0.1 / (2 + t) ≤ 0.05 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h02 : 0.2 / (2 + t) ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hnn : 0 ≤ t * (Real.sin t) ^ 2 / (1 + t ^ 2) := by positivity
      linarith
  · rw [Fin.sum_univ_two, ex2B_apply_00, ex2B_apply_10]; ring

/-- Algebraic comparison $t / (1 + t^2) < 1 / \sqrt{1 + t}$ for all $t \ge 0$. -/
theorem div_one_add_sq_lt_inv_sqrt {t : ℝ} (ht : 0 ≤ t) :
    t / (1 + t ^ 2) < 1 / Real.sqrt (1 + t) := by
  have hsqrt_pos : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.mpr (by linarith)
  rw [div_lt_div_iff₀ (by positivity) hsqrt_pos, one_mul]
  by_contra hge; push Not at hge
  have hsq : (1 + t ^ 2) ^ 2 ≤ (t * Real.sqrt (1 + t)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hge 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at hsq
  have hdiff : (1 + t ^ 2) ^ 2 - t ^ 2 * (1 + t) =
      1 + t ^ 2 * ((t - 1 / 2) ^ 2 + 3 / 4) := by ring
  have hnn : 0 ≤ t ^ 2 * ((t - 1 / 2) ^ 2 + 3 / 4) := mul_nonneg (sq_nonneg t) (by positivity)
  linarith

/-- Boundedness above of $-\mu_1(\mathrm{ex2A}(t))$ on $[0, \infty)$. -/
theorem bddAbove_neg_maxColSum_ex2A :
    BddAbove ((fun t ↦ -maxColSum (ex2A t)) '' Ici 0) := by
  refine ⟨2.8, ?_⟩
  rintro _ ⟨t, ht, rfl⟩; dsimp only
  rw [maxColSum_ex2A ht]
  have hsqrt := inv_sqrt_one_add_le_one ht
  have h12 : 1.2 / Real.sqrt (1 + t) ≤ 1.2 := by
    rw [show (1.2 : ℝ) / Real.sqrt (1 + t) = 1.2 * (1 / Real.sqrt (1 + t)) by ring]; linarith
  linarith

/-- Strict column-sum damping gap $\mu_1(\mathrm{ex2A}(t)) + \mu_1(\mathrm{ex2B}(t)) < -0.1$ on
$[0, \infty)$. -/
theorem maxColSum_ex2A_add_ex2B_lt {t : ℝ} (ht : 0 ≤ t) :
    maxColSum (ex2A t) + maxColSum (ex2B t) < -0.1 := by
  rw [maxColSum_ex2A ht, maxColSum_ex2B ht]
  have hsin : t * (Real.sin t) ^ 2 / (1 + t ^ 2) ≤ t / (1 + t ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Real.sin_sq_le_one t]
  have hsqrt_pos : 0 < 1 / Real.sqrt (1 + t) := by positivity
  have h12 : 1 / Real.sqrt (1 + t) ≤ 1.2 / Real.sqrt (1 + t) := by
    rw [show (1.2 : ℝ) / Real.sqrt (1 + t) = 1.2 * (1 / Real.sqrt (1 + t)) by ring]; linarith
  linarith [div_one_add_sq_lt_inv_sqrt ht]

/-- Pointwise subsolution inequality $h(0.02) \le 0$ on $[0, \infty)$ for the bounded $2 \times 2$
positive fractional delay system. -/
theorem example2_charFun_nonpos {t : ℝ} (ht : 0 ≤ t) :
    halanayCharFun 0.75 (-maxColSum (ex2A t)) (maxColSum (ex2B t)) (ex2Q t) 0.02 ≤ 0 := by
  rw [maxColSum_ex2A ht, maxColSum_ex2B ht,
    show -(-1.6 - 1.2 / Real.sqrt (1 + t)) = 1.6 + 1.2 / Real.sqrt (1 + t) by ring]
  have h1 := halanayCharFun_le_of_delay_mem 0.75 1 (1.6 + 1.2 / Real.sqrt (1 + t))
    (1.5 + t * (Real.sin t) ^ 2 / (1 + t ^ 2)) (ex2Q t) 0.02
    (by norm_num) (by norm_num) (by norm_num) (by positivity) (ex2Q_mem_Icc ht)
  rw [Real.one_rpow, mul_one] at h1
  have hsin : t * (Real.sin t) ^ 2 / (1 + t ^ 2) ≤ t / (1 + t ^ 2) := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [Real.sin_sq_le_one t]
  have hE_pos : 0 < Real.mittagLefflerOne 0.75 (-0.02) :=
    mittagLefflerOne_pos_all (by norm_num) (by norm_num) _
  have hdiv1 : (1.5 + t * (Real.sin t) ^ 2 / (1 + t ^ 2)) / Real.mittagLefflerOne 0.75 (-0.02) ≤
      (1.5 + t / (1 + t ^ 2)) / Real.mittagLefflerOne 0.75 (-0.02) :=
    div_le_div_of_nonneg_right (by linarith) hE_pos.le
  have hdiv2 : (1.5 + t / (1 + t ^ 2)) / Real.mittagLefflerOne 0.75 (-0.02) <
      (1.5 + t / (1 + t ^ 2)) / 0.97 :=
    div_lt_div_of_pos_left (by positivity) (by norm_num) mittagLefflerOne_ex2_gt
  have hsqrt_pos : 0 < 1 / Real.sqrt (1 + t) := by positivity
  have h1164 : 1 / Real.sqrt (1 + t) ≤ 1.164 / Real.sqrt (1 + t) := by
    rw [show (1.164 : ℝ) / Real.sqrt (1 + t) = 1.164 * (1 / Real.sqrt (1 + t)) by ring]; linarith
  have halg : 0.02 - (1.6 + 1.2 / Real.sqrt (1 + t)) + (1.5 + t / (1 + t ^ 2)) / 0.97 =
      -0.0326 / 0.97 + (t / (1 + t ^ 2) - 1.164 / Real.sqrt (1 + t)) / 0.97 := by ring
  have hneg : t / (1 + t ^ 2) - 1.164 / Real.sqrt (1 + t) < 0 := by
    linarith [div_one_add_sq_lt_inv_sqrt ht]
  have hneg_div : (t / (1 + t ^ 2) - 1.164 / Real.sqrt (1 + t)) / 0.97 < 0 :=
    div_neg_of_neg_of_pos hneg (by norm_num)
  linarith

/-- Global convergence $\lim_{t \to \infty} \Phi(t, \varphi) = 0$ for every continuous initial
history $\varphi \in C([-1, 0]; \mathbb{R}^2)$ of the bounded $2 \times 2$ positive system. -/
theorem example2_tendsto_zero (φ : ℝ → Fin 2 → ℝ) (hφ : ContinuousOn φ (Icc (-1) 0)) :
    Tendsto (delaySystemSol 0.75 1 ex2A ex2B ex2Q φ) atTop (𝓝 0) :=
  (positive_delay_system_stability_bounded (by norm_num) (by norm_num) zero_lt_one
    continuousOn_ex2A continuousOn_ex2B continuousOn_ex2Q (fun _ ht ↦ ex2Q_mem_Icc ht)
    (fun _ ht ↦ isMetzler_ex2A ht) (fun _ ht ↦ isEntrywiseNonneg_ex2B ht) (σ := 0.1)
    (by norm_num) bddAbove_neg_maxColSum_ex2A
    (fun _ ht ↦ (maxColSum_ex2A_add_ex2B_lt ht).le) hφ).1

/-- Explicit $\ell^1$ Mittag-Leffler decay bound with rate $\lambda = 0.02$ for every continuous
initial history $\varphi \in C([-1, 0]; \mathbb{R}^2)$ of the bounded $2 \times 2$ system. -/
theorem example2_bound (φ : ℝ → Fin 2 → ℝ) (hφ : ContinuousOn φ (Icc (-1) 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    l1Norm (delaySystemSol 0.75 1 ex2A ex2B ex2Q φ t) ≤
      sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-1) 0) *
        Real.mittagLefflerOne 0.75 (-0.02 * t ^ (0.75 : ℝ)) :=
  (positive_delay_system_bound_of_charFun_nonpos (by norm_num) (by norm_num) zero_lt_one
    continuousOn_ex2A continuousOn_ex2B continuousOn_ex2Q (fun _ hs ↦ ex2Q_mem_Icc hs)
    (fun _ hs ↦ isMetzler_ex2A hs) (fun _ hs ↦ isEntrywiseNonneg_ex2B hs) (by norm_num)
    (fun _ hs ↦ example2_charFun_nonpos hs) hφ).1 t ht

/-- Continuity of the benchmark initial history `ex2Phi` on $[-1, 0]$. -/
theorem continuousOn_ex2Phi : ContinuousOn ex2Phi (Icc (-1) 0) := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, ex2Phi_apply_0, ex2Phi_apply_1] <;> fun_prop

/-- Supremum bound $\sup_{s \in [-1, 0]} \|\mathrm{ex2Phi}(s)\|_1 \le 0.7$. -/
theorem sSup_l1Norm_ex2Phi_le :
    sSup ((fun s ↦ l1Norm (ex2Phi s)) '' Icc (-1) 0) ≤ 0.7 := by
  refine csSup_le ⟨_, ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
  rintro _ ⟨s, hs, rfl⟩; dsimp only
  rw [l1Norm_def, Fin.sum_univ_two, ex2Phi_apply_0, ex2Phi_apply_1]
  have hpi := Real.pi_gt_d2
  have hsin_le : Real.sin s ≤ 0 := by
    have hnn : 0 ≤ Real.sin (-s) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith [hs.1])
    rw [Real.sin_neg] at hnn; linarith
  have h1 : |0.3 + 0.4 * Real.sin s| ≤ 0.3 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_sin s], by linarith⟩
  have h2 : |0.1 + 0.5 * s| ≤ 0.4 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  linarith

/-- Explicit Mittag-Leffler trajectory estimate for the benchmark initial history `ex2Phi`. -/
theorem example2_ex2Phi_bound {t : ℝ} (ht : 0 ≤ t) :
    l1Norm (delaySystemSol 0.75 1 ex2A ex2B ex2Q ex2Phi t) ≤
      0.7 * Real.mittagLefflerOne 0.75 (-0.02 * t ^ (0.75 : ℝ)) :=
  (example2_bound ex2Phi continuousOn_ex2Phi ht).trans <| mul_le_mul_of_nonneg_right
    sSup_l1Norm_ex2Phi_le (mittagLefflerOne_pos_all (by norm_num) (by norm_num) _).le

/-- Entrywise domination $\mathrm{ex2A}(t) \preceq \hat{A}$ for all $t \ge 0$. -/
theorem matrixEntrywiseLe_ex2A_ex2AHat {t : ℝ} (ht : 0 ≤ t) :
    MatrixEntrywiseLe (ex2A t) ex2AHat := by
  rw [matrixEntrywiseLe_iff]; intro i j
  have h1 : 0 ≤ 1 / Real.sqrt (1 + t) := by positivity
  have h2 : 0 ≤ 0.2 / Real.sqrt (1 + t) := by positivity
  have h3 : 1 / (1 + t) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    ex2A_apply_00, ex2A_apply_01, ex2A_apply_10, ex2A_apply_11,
    ex2AHat_apply_00, ex2AHat_apply_01, ex2AHat_apply_10, ex2AHat_apply_11] <;> linarith

/-- Entrywise domination $\mathrm{ex2B}(t) \preceq \hat{B}$ for all $t \ge 0$. -/
theorem matrixEntrywiseLe_ex2B_ex2BHat {t : ℝ} (ht : 0 ≤ t) :
    MatrixEntrywiseLe (ex2B t) ex2BHat := by
  rw [matrixEntrywiseLe_iff]; intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    ex2B_apply_00, ex2B_apply_01, ex2B_apply_10, ex2B_apply_11,
    ex2BHat_apply_00, ex2BHat_apply_01, ex2BHat_apply_10, ex2BHat_apply_11]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.sin_sq_le_one t, sq_nonneg (t - 1)]
  · have : 0.1 / (2 + t) ≤ 0.05 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  · norm_num
  · have : 0.2 / (2 + t) ≤ 0.1 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith

/-- Failure of Hurwitz stability for the constant entrywise-dominant sum $\hat{A} + \hat{B}$
($\det(\hat{A} + \hat{B}) = -0.74 < 0$). -/
theorem not_isHurwitzStable_ex2AHat_add_ex2BHat : ¬ (ex2AHat + ex2BHat).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_fin_two_iff, Matrix.trace_fin_two, Matrix.det_fin_two]
  norm_num [Matrix.add_apply]

/-! ### 3. Non-Positive Scalar LMI Fractional Delay System -/

/-- Instantaneous damping coefficient $a(t) = 0.2 + 0.002 t$ of the scalar LMI delay system. -/
noncomputable def ex3a (t : ℝ) : ℝ := 0.2 + 0.002 * t

lemma ex3a_def (t : ℝ) : ex3a t = 0.2 + 0.002 * t := rfl

/-- Negative delayed feedback coefficient $b(t) = -0.02 \sqrt{t}$ of the scalar LMI delay system. -/
noncomputable def ex3b (t : ℝ) : ℝ := -0.02 * Real.sqrt t

lemma ex3b_def (t : ℝ) : ex3b t = -0.02 * Real.sqrt t := rfl

/-- $1 \times 1$ state matrix $A(t) = (-a(t))$ of the scalar LMI fractional delay system. -/
noncomputable def ex3A (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -ex3a t

lemma ex3A_def (t : ℝ) : ex3A t = Matrix.of fun _ _ ↦ -ex3a t := rfl

@[simp, grind =] theorem ex3A_apply (t : ℝ) (i j : Fin 1) : ex3A t i j = -ex3a t := rfl

/-- $1 \times 1$ delayed matrix $B(t) = (b(t))$ of the scalar LMI fractional delay system. -/
noncomputable def ex3B (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ ex3b t

lemma ex3B_def (t : ℝ) : ex3B t = Matrix.of fun _ _ ↦ ex3b t := rfl

@[simp, grind =] theorem ex3B_apply (t : ℝ) (i j : Fin 1) : ex3B t i j = ex3b t := rfl

/-- Time-varying delay $q(t) = 1 + 1 / (2 + \sin t)$ of the scalar LMI fractional delay system. -/
noncomputable def ex3Q (t : ℝ) : ℝ := 1 + 1 / (2 + Real.sin t)

lemma ex3Q_def (t : ℝ) : ex3Q t = 1 + 1 / (2 + Real.sin t) := rfl

/-- Benchmark initial history $\varphi(s) = 0.3 - 0.5 \cos(2 s)$ on $[-2, 0]$ for the scalar LMI
system. -/
noncomputable def ex3Phi (s : ℝ) : Fin 1 → ℝ := fun _ ↦ 0.3 - 0.5 * Real.cos (2 * s)

lemma ex3Phi_def (s : ℝ) : ex3Phi s = fun _ ↦ 0.3 - 0.5 * Real.cos (2 * s) := rfl

@[simp, grind =] theorem ex3Phi_apply (s : ℝ) (i : Fin 1) :
    ex3Phi s i = 0.3 - 0.5 * Real.cos (2 * s) := rfl

/-- Continuity of `ex3A` on $[0, \infty)$. -/
theorem continuousOn_ex3A : ContinuousOn ex3A (Ici 0) := by
  refine continuousOn_matrix_of_entries fun _ _ ↦ ?_
  simp only [ex3A_apply, ex3a_def]; fun_prop

/-- Continuity of `ex3B` on $[0, \infty)$. -/
theorem continuousOn_ex3B : ContinuousOn ex3B (Ici 0) := by
  refine continuousOn_matrix_of_entries fun _ _ ↦ ?_
  simp only [ex3B_apply, ex3b_def]; fun_prop

/-- Continuity of `ex3Q` on $[0, \infty)$. -/
theorem continuousOn_ex3Q : ContinuousOn ex3Q (Ici 0) := by
  rw [show ex3Q = fun t ↦ 1 + 1 / (2 + Real.sin t) from funext ex3Q_def]
  exact continuousOn_const.add <| continuousOn_const.div
    (continuousOn_const.add Real.continuous_sin.continuousOn)
    fun t _ ↦ by linarith [Real.neg_one_le_sin t]

/-- Delay bounds $q(t) = 1 + 1 / (2 + \sin t) \in [0, 2]$ for all $t \in \mathbb{R}$. -/
theorem ex3Q_mem_Icc (t : ℝ) : ex3Q t ∈ Icc 0 2 := by
  rw [ex3Q_def]
  have hden : 1 ≤ 2 + Real.sin t := by linarith [Real.neg_one_le_sin t]
  have hpos : 0 < 1 / (2 + Real.sin t) := div_pos zero_lt_one (by linarith)
  have hle : 1 / (2 + Real.sin t) ≤ 1 := div_le_one_of_le₀ hden (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Witness that `ex3B` is not entrywise nonnegative ($\mathrm{ex3B}(1)_{00} = -0.02 < 0$), placing
the scalar LMI benchmark outside positive-system comparison theory. -/
theorem not_isEntrywiseNonneg_ex3B : ¬ (ex3B 1).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  push Not
  exact ⟨0, 0, by simp [ex3b_def]; norm_num⟩

/-- Strict negative definiteness of the $2 \times 2$ LMI block matrix
`lmiBlockMatrix (ex3A t) (ex3B t) 0.3 0.2` for all $t \ge 0$. -/
theorem isNegDef_ex3_lmi {t : ℝ} (ht : 0 ≤ t) :
    IsNegDef (lmiBlockMatrix (ex3A t) (ex3B t) 0.3 0.2) := by
  rw [ex3A_def, ex3B_def, isNegDef_lmiBlockMatrix_fin_one_scalar, ex3a_def, ex3b_def]
  refine ⟨by linarith, by norm_num, ?_⟩
  have hsq : (-0.02 * Real.sqrt t) ^ 2 = 0.0004 * t := by
    rw [mul_pow, Real.sq_sqrt ht]; ring
  rw [hsq]; linarith

/-- Pointwise subsolution inequality $h(0.05) \le 0$ for the scalar LMI fractional delay system
with $\gamma = 0.3$ and $\sigma = 0.2$. -/
theorem example3_charFun_nonpos (t : ℝ) :
    halanayCharFun 0.65 0.3 0.2 (ex3Q t) 0.05 ≤ 0 := by
  have h1 := halanayCharFun_le_of_delay_mem 0.65 2 0.3 0.2 (ex3Q t) 0.05 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (ex3Q_mem_Icc t)
  have hdiv : (0.2 : ℝ) / Real.mittagLefflerOne 0.65 (-0.05 * (2 : ℝ) ^ (0.65 : ℝ)) <
      0.2 / 0.8 :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) mittagLefflerOne_ex3_gt
  linarith

/-- Global convergence $\lim_{t \to \infty} \Phi(t, \varphi) = 0$ for every continuous initial
history $\varphi \in C([-2, 0]; \mathbb{R}^1)$ of the scalar LMI fractional delay system. -/
theorem example3_tendsto_zero (φ : ℝ → Fin 1 → ℝ) (hφ : ContinuousOn φ (Icc (-2) 0)) :
    Tendsto (delaySystemSol 0.65 2 ex3A ex3B ex3Q φ) atTop (𝓝 0) :=
  (general_delay_system_bound_of_charFun_nonpos (γ := fun _ ↦ 0.3) (σ := fun _ ↦ 0.2)
    (by norm_num) (by norm_num) zero_lt_two continuousOn_ex3A continuousOn_ex3B continuousOn_ex3Q
    (fun s _ ↦ ex3Q_mem_Icc s) (fun _ _ ↦ by norm_num)
    (fun _ hs ↦ (isNegDef_ex3_lmi hs).isNegSemidef) (by norm_num)
    (fun s _ ↦ example3_charFun_nonpos s) hφ).2.2.2

/-- Explicit scalar Mittag-Leffler decay bound
$|\Phi_0(t, \varphi)| \le \sqrt{\sup_{s \in [-2, 0]} |\varphi_0(s)^2|}\,
\sqrt{E_{0.65}(-0.05 t^{0.65})}$ for every continuous $\varphi$ on $[-2, 0]$ and $t \ge 0$. -/
theorem example3_bound (φ : ℝ → Fin 1 → ℝ) (hφ : ContinuousOn φ (Icc (-2) 0)) {t : ℝ}
    (ht : 0 ≤ t) :
    |delaySystemSol 0.65 2 ex3A ex3B ex3Q φ t 0| ≤
      Real.sqrt (sSup ((fun s ↦ |φ s 0 ^ 2|) '' Icc (-2) 0)) *
        Real.sqrt (Real.mittagLefflerOne 0.65 (-0.05 * t ^ (0.65 : ℝ))) := by
  have heucl := (general_delay_system_bound_of_charFun_nonpos
    (γ := fun _ ↦ 0.3) (σ := fun _ ↦ 0.2)
    (by norm_num) (by norm_num) zero_lt_two continuousOn_ex3A continuousOn_ex3B continuousOn_ex3Q
    (fun s _ ↦ ex3Q_mem_Icc s) (fun _ _ ↦ by norm_num)
    (fun _ hs ↦ (isNegDef_ex3_lmi hs).isNegSemidef) (by norm_num)
    (fun s _ ↦ example3_charFun_nonpos s) hφ).2.1 t ht
  have hlhs : euclidNorm (delaySystemSol 0.65 2 ex3A ex3B ex3Q φ t) =
      |delaySystemSol 0.65 2 ex3A ex3B ex3Q φ t 0| := by
    rw [euclidNorm_eq_sqrt_euclidNormSq, euclidNormSq_eq_sum_sq, Fin.sum_univ_one,
      Real.sqrt_sq_eq_abs]
  have hdot : (fun s ↦ |dotProduct (φ s) (φ s)|) = fun s ↦ |φ s 0 ^ 2| := by
    ext s; simp [dotProduct, sq]
  rwa [hlhs, hdot] at heucl

/-- Continuity of the benchmark initial history `ex3Phi` on $[-2, 0]$. -/
theorem continuousOn_ex3Phi : ContinuousOn ex3Phi (Icc (-2) 0) := by
  refine continuousOn_pi.mpr fun _ ↦ ?_
  simp only [ex3Phi_apply]; fun_prop

/-- Exact squared-norm supremum $\sup_{s \in [-2, 0]} |\mathrm{ex3Phi}_0(s)^2| = 0.64$. -/
theorem sSup_sq_ex3Phi_eq :
    sSup ((fun s ↦ |ex3Phi s 0 ^ 2|) '' Icc (-2) 0) = 0.64 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩⟩ ?_
    rintro _ ⟨s, _, rfl⟩; dsimp only
    rw [ex3Phi_apply, abs_of_nonneg (sq_nonneg _)]
    have habs : |0.3 - 0.5 * Real.cos (2 * s)| ≤ 0.8 :=
      abs_le.mpr ⟨by linarith [Real.cos_le_one (2 * s)],
        by linarith [Real.neg_one_le_cos (2 * s)]⟩
    nlinarith [abs_lt.mp (lt_of_le_of_lt habs (by norm_num : (0.8 : ℝ) < 1)),
      sq_abs (0.3 - 0.5 * Real.cos (2 * s)), pow_le_pow_left₀ (abs_nonneg _) habs 2]
  · have hs_mem : -Real.pi / 2 ∈ Icc (-2 : ℝ) 0 :=
      ⟨by linarith [Real.pi_lt_d2], by linarith [Real.pi_pos]⟩
    have hbdd : BddAbove ((fun s ↦ |ex3Phi s 0 ^ 2|) '' Icc (-2) 0) :=
      (isCompact_Icc.image_of_continuousOn
        ((((continuous_apply 0).comp_continuousOn continuousOn_ex3Phi).pow 2).abs)).bddAbove
    have hval : |ex3Phi (-Real.pi / 2) 0 ^ 2| = 0.64 := by
      rw [ex3Phi_apply, show 2 * (-Real.pi / 2) = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
      norm_num
    exact hval ▸ le_csSup hbdd ⟨-Real.pi / 2, hs_mem, rfl⟩

/-- Explicit scalar Mittag-Leffler trajectory estimate
$|\Phi_0(t, \mathrm{ex3Phi})| \le 0.8 \sqrt{E_{0.65}(-0.05 t^{0.65})}$ for all $t \ge 0$. -/
theorem example3_ex3Phi_bound {t : ℝ} (ht : 0 ≤ t) :
    |delaySystemSol 0.65 2 ex3A ex3B ex3Q ex3Phi t 0| ≤
      0.8 * Real.sqrt (Real.mittagLefflerOne 0.65 (-0.05 * t ^ (0.65 : ℝ))) := by
  have hb := example3_bound ex3Phi continuousOn_ex3Phi ht
  rw [sSup_sq_ex3Phi_eq, show (0.64 : ℝ) = (0.8 : ℝ) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)] at hb
  exact hb

/-! ### 4. Sign-Discrepancy Counterexamples (`-ex1A` and `-ex2A`) -/

/-- Under the literal printed coefficient $-\mathrm{ex1A}(t)$ in the $3 \times 3$ benchmark:
1. $-\mathrm{ex1A}(0)$ is not Metzler ($-\mathrm{ex1A}(0)_{1,0} = -0.1 < 0$),
2. $\mu_1(-\mathrm{ex1A}(0)) > 0$, and
3. there exist a continuous initial history $\varphi \in C([-2, 0]; \mathbb{R}^3)$ and $t > 0$ such
   that $\big(\sup_{s \in [-2, 0]} \|\varphi(s)\|_1\big) E_{0.45}(-\lambda t^{0.45}) <
   \|\Phi(t, \varphi)\|_1$ for every $\lambda > 0$. -/
theorem not_example1_neg_A :
    ¬ (-ex1A 0).IsMetzler ∧
      0 < maxColSum (-ex1A 0) ∧
      ∃ (φ : ℝ → Fin 3 → ℝ) (t : ℝ),
        ContinuousOn φ (Icc (-2) 0) ∧ 0 < t ∧
        ∀ lam > 0,
          sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-2) 0) *
            Real.mittagLefflerOne 0.45 (-lam * t ^ (0.45 : ℝ)) <
              l1Norm (delaySystemSol 0.45 2 (-ex1A) ex1B ex1Q φ t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isMetzler_iff]
    push Not
    exact ⟨1, 0, by decide, by norm_num⟩
  · refine lt_of_lt_of_le ?_ (colSum_le_maxColSum (-ex1A 0) 0)
    rw [Fin.sum_univ_three]
    simp only [Matrix.neg_apply, ex1A_apply_00, ex1A_apply_10, ex1A_apply_20]
    norm_num
  · exact exists_gt_mittagLeffler_of_pos_drift (1 : Fin 3) (by norm_num) (by norm_num) zero_lt_two
      continuousOn_ex1A.neg continuousOn_ex1B continuousOn_ex1Q (fun s _ ↦ ex1Q_mem_Icc s)
      (by simp only [Pi.neg_apply, Matrix.neg_apply, ex1A_apply_11, ex1B_apply_11]; norm_num)

/-- Under the literal printed coefficient $-\mathrm{ex2A}(t)$ in the $2 \times 2$ benchmark:
1. $-\mathrm{ex2A}(0)$ is not Metzler ($-\mathrm{ex2A}(0)_{0,1} = -4 < 0$),
2. $\mu_1(-\mathrm{ex2A}(0)) > 0$, and
3. there exist a continuous initial history $\varphi \in C([-1, 0]; \mathbb{R}^2)$ and $t > 0$ such
   that $\big(\sup_{s \in [-1, 0]} \|\varphi(s)\|_1\big) E_{0.75}(-\lambda t^{0.75}) <
   \|\Phi(t, \varphi)\|_1$ for every $\lambda > 0$. -/
theorem not_example2_neg_A :
    ¬ (-ex2A 0).IsMetzler ∧
      0 < maxColSum (-ex2A 0) ∧
      ∃ (φ : ℝ → Fin 2 → ℝ) (t : ℝ),
        ContinuousOn φ (Icc (-1) 0) ∧ 0 < t ∧
        ∀ lam > 0,
          sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-1) 0) *
            Real.mittagLefflerOne 0.75 (-lam * t ^ (0.75 : ℝ)) <
              l1Norm (delaySystemSol 0.75 1 (-ex2A) ex2B ex2Q φ t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isMetzler_iff]
    push Not
    exact ⟨0, 1, by decide, by norm_num⟩
  · refine lt_of_lt_of_le ?_ (colSum_le_maxColSum (-ex2A 0) 1)
    rw [Fin.sum_univ_two]
    simp only [Matrix.neg_apply, ex2A_apply_01, ex2A_apply_11]
    norm_num
  · exact exists_gt_mittagLeffler_of_pos_drift (1 : Fin 2) (by norm_num) (by norm_num) zero_lt_one
      continuousOn_ex2A.neg continuousOn_ex2B continuousOn_ex2Q (fun _ hs ↦ ex2Q_mem_Icc hs)
      (by simp only [Pi.neg_apply, Matrix.neg_apply, ex2A_apply_11, ex2B_apply_11]; norm_num)

end Papers.arxiv_2410_09370
