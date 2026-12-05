module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn Linehan, Radu Balan, "Approximation
   of the Proximal Operator of the $\ell_\infty$ Norm Using a Neural Network", arXiv:2408.11211
   (v1), https://arxiv.org/abs/2408.11211v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11211.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Monoid

/-!
# Calculus, Strict Convexity, and Proximal Optimality of the 1D Objective $\psi(t)$

Formalizes the analytical properties of the reduced one-dimensional objective
$\psi(t) = \frac{1}{2} \sum_{k=1}^m (\sigma_t(x_k) - x_k)^2 + \alpha t$ and its equivalence to
the $\ell_\infty$-norm proximal optimization problem
$\min_{y \in \mathbb{R}^m} \frac{1}{2}\|y - x\|_2^2 + \alpha \|y\|_\infty$.

## Main declarations

- `Papers.arxiv_2408_11211.continuous_psi`, `Papers.arxiv_2408_11211.continuousOn_psi`:
  global continuity of $\psi$ and continuity on $[0, \infty)$ (Lemma A.1).
- `Papers.arxiv_2408_11211.hasDerivAt_psi`, `Papers.arxiv_2408_11211.contDiffOn_psi`:
  explicit derivative $\psi'(t) = |I_t| t - \sum_{k \in I_t} |x_k| + \alpha$ and $\mathcal{C}^1$
  regularity on $(0, \infty)$ (Theorem 3.1).
- `Papers.arxiv_2408_11211.strictMonoOn_deriv_psi`,
  `Papers.arxiv_2408_11211.strictConvexOn_psi`:
  strict monotonicity of $\psi'$ on $(0, \|x\|_\infty)$ and strict convexity of $\psi$ on
  $[0, \|x\|_\infty]$ (Theorem 3.1).
- `Papers.arxiv_2408_11211.optTau_nonneg`, `Papers.arxiv_2408_11211.isMinOn_psi_optTau`,
  `Papers.arxiv_2408_11211.optTau_le_linftyNorm`, `Papers.arxiv_2408_11211.optTau_eq_zero_iff`,
  `Papers.arxiv_2408_11211.unique_isMinOn_psi_of_pos`,
  `Papers.arxiv_2408_11211.hasDerivAt_psi_optTau_eq_zero`:
  existence, attainment, upper bound $\tau \le \|x\|_\infty$, zero-threshold characterization
  $\tau = 0 \iff \|x\|_1 \le \alpha$, uniqueness of the minimizer for $\alpha > 0$, and first-order
  optimality equation for $\alpha < \|x\|_1$ (Theorem 3.1).
- `Papers.arxiv_2408_11211.norm_vecSigmaClamp_sub_sq_le`,
  `Papers.arxiv_2408_11211.proxObj_vecSigmaClamp_eq_psi`,
  `Papers.arxiv_2408_11211.proxLinfty_isProxLinfty`,
  `Papers.arxiv_2408_11211.proxLinfty_unique`,
  `Papers.arxiv_2408_11211.linftyNorm_proxLinfty`:
  fixed-radius $\ell_\infty$ projection via $\sigma_t$, reduction of the proximal objective to
  $\psi(t)$, global optimality and uniqueness of `proxLinfty α x`, and the identity
  $\|\mathrm{prox}_{\alpha \|\cdot\|_\infty}(x)\|_\infty = \tau$ (Equations (1)–(3)).

## Source correspondence

Formalizes Section 3 and Appendix A of `main.tex`
(`arXiv:2408.11211v1`):
- `\label{lemma:psi_cont}` (Lemma A.1): `continuous_psi`, `continuousOn_psi`.
- `\label{thm:psi}` (Theorem 3.1): `hasDerivAt_psi`, `contDiffOn_psi`, `strictMonoOn_deriv_psi`,
  `strictConvexOn_psi`, `optTau_nonneg`, `isMinOn_psi_optTau`, `optTau_le_linftyNorm`,
  `optTau_eq_zero_iff`, `unique_isMinOn_psi_of_pos`, `hasDerivAt_psi_optTau_eq_zero`.
- `\label{eqn:proxop}`, `\label{eqn:tau}` (Equations (1)–(3)):
  `norm_vecSigmaClamp_sub_sq_le`, `proxObj_vecSigmaClamp_eq_psi`, `proxLinfty_isProxLinfty`,
  `proxLinfty_unique`, `linftyNorm_proxLinfty`.

## Formalization Notes

None in Section 3 or Appendix A (`proxObj_vecSigmaClamp_eq_psi` holds for all
$\alpha \in \mathbb{R}$, slightly generalizing the standing $\alpha \ge 0$ assumption of Section 3).
-/

public section

namespace Papers.arxiv_2408_11211

section PsiContinuityAndCalculus

variable {m : ℕ}

/-- Value of `psi α x` at `t = 0`: `ψ(0) = (1 / 2) ∑ k, |x_k|²`. -/
theorem psi_zero (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    psi α x 0 = (1 / 2 : ℝ) * ∑ k, |x k| ^ 2 := by
  rw [psi_eq_activeSet_sum α x le_rfl, mul_zero, add_zero]
  have huniv : activeSet x 0 = Finset.univ := by
    ext k
    simp [abs_nonneg]
  rw [huniv]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  ring

/-- For `t ≥ linftyNorm x`, every coordinate satisfies `|x_k| ≤ t` and `ψ(t) = α * t`. -/
theorem psi_eq_mul_of_linftyNorm_le (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) {t : ℝ}
    (ht : linftyNorm x ≤ t) :
    psi α x t = α * t := by
  have ht0 : 0 ≤ t := (linftyNorm_nonneg x).trans ht
  rw [psi_def]
  have hsum : (∑ k : Fin m, (sigmaClamp t (x k) - x k) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sigmaClamp_sub_sq_eq ht0]
    split_ifs with htk
    · have heq : |x k| = t := le_antisymm ((abs_apply_le_linftyNorm x k).trans ht) htk
      rw [heq, sub_self, sq, mul_zero]
    · rfl
  rw [hsum, mul_zero, zero_add]

/-- Continuity of `psi α x` on all of `ℝ` (strengthening Lemma A.1). -/
theorem continuous_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    Continuous (psi α x) := by
  have hcomp : ∀ u : ℝ, Continuous fun t : ℝ ↦ sigmaClamp t u := by
    intro u
    have hfun : (fun t : ℝ ↦ sigmaClamp t u) = fun t : ℝ ↦ max (-t) (min t u) := by
      ext t
      exact sigmaClamp_def t u
    rw [hfun]
    exact continuous_neg.max (continuous_id.min continuous_const)
  have hpsi : psi α x = fun t : ℝ ↦
      (1 / 2 : ℝ) * ∑ k : Fin m, (sigmaClamp t (x k) - x k) ^ 2 + α * t := by
    ext t
    exact psi_def α x t
  rw [hpsi]
  have h1 : ∀ k : Fin m, Continuous fun t : ℝ ↦ (sigmaClamp t (x k) - x k) ^ 2 := fun k ↦
    ((hcomp (x k)).sub continuous_const).pow 2
  fun_prop

/-- Continuity of `psi α x` on `[0, ∞)` (Lemma A.1). -/
theorem continuousOn_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (psi α x) (Set.Ici 0) :=
  (continuous_psi α x).continuousOn

private lemma hasDerivAt_half_sigmaClamp_sub_sq (u : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (sigmaClamp s u - u) ^ 2)
      (if t ≤ |u| then t - |u| else 0) t := by
  rcases lt_trichotomy |u| t with hlt | heq | hgt
  · split_ifs with h
    · exact absurd h (not_le.mpr hlt)
    · obtain ⟨h1, h2⟩ := abs_lt.mp hlt
      have hnhds : Set.Ioo (max (-u) u) (t + 1) ∈ nhds t :=
        Ioo_mem_nhds (max_lt (by linarith) h2) (by linarith)
      refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ ?_)
      have hsu : |u| < s := abs_lt.mpr
        ⟨by linarith [(le_max_left (-u) u).trans_lt hs.1],
         (le_max_right (-u) u).trans_lt hs.1⟩
      rw [sigmaClamp_of_abs_lt hsu, sub_self]
      ring
  · split_ifs with h
    · rw [heq, sub_self, hasDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
      have hball : Metric.ball (0 : ℝ) (min t (2 * c)) ∈ nhds (0 : ℝ) :=
        Metric.ball_mem_nhds 0 (lt_min ht (mul_pos two_pos hc))
      refine Filter.mem_of_superset hball fun h hh ↦ ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
      have hht : |h| < t := lt_of_lt_of_le hh (min_le_left _ _)
      have hhc : |h| < 2 * c := lt_of_lt_of_le hh (min_le_right _ _)
      have hth0 : 0 ≤ t + h := by linarith [(abs_lt.mp hht).1]
      have ht0 : (1 / 2 : ℝ) * (sigmaClamp t u - u) ^ 2 = 0 := by
        rw [sigmaClamp_sub_sq_eq ht.le]
        split_ifs
        rw [heq, sub_self]; ring
      have hval : (1 / 2 : ℝ) * (sigmaClamp (t + h) u - u) ^ 2 ≤ (1 / 2 : ℝ) * h ^ 2 := by
        rw [sigmaClamp_sub_sq_eq hth0]
        split_ifs with hle
        · rw [heq]
          have hsq : (t - (t + h)) ^ 2 = h ^ 2 := by ring
          linarith
        · have hsq : 0 ≤ h ^ 2 := sq_nonneg h
          linarith
      have hnonneg : 0 ≤ (1 / 2 : ℝ) * (sigmaClamp (t + h) u - u) ^ 2 := by positivity
      rw [Set.mem_ofPred_eq]
      simp only [sub_zero, Real.norm_eq_abs, smul_eq_mul, mul_zero, ht0]
      rw [abs_of_nonneg hnonneg]
      calc
        (1 / 2 : ℝ) * (sigmaClamp (t + h) u - u) ^ 2 ≤ (1 / 2 : ℝ) * h ^ 2 := hval
        _ = (1 / 2 : ℝ) * |h| * |h| := by rw [← sq_abs]; ring
        _ ≤ c * |h| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg h)
    · exact absurd (le_of_eq heq.symm) h
  · split_ifs with h
    · rcases lt_abs.mp hgt with hpos | hneg
      · have habs : |u| = u := abs_of_pos (ht.trans hpos)
        rw [habs]
        have hnhds : Set.Ioo (t / 2) u ∈ nhds t := Ioo_mem_nhds (by linarith) hpos
        have hderiv : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - u) ^ 2) (t - u) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ s - u) 1 t := (hasDerivAt_id t).sub_const u
          have h2 := (h1.pow 2).const_mul (1 / 2 : ℝ)
          convert h2 using 1
          ring
        refine hderiv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ ?_)
        rw [sigmaClamp_of_ge (by linarith [hs.1]) hs.2.le]
      · have habs : |u| = -u := abs_of_neg (by linarith)
        rw [habs]
        have hnhds : Set.Ioo (t / 2) (-u) ∈ nhds t := Ioo_mem_nhds (by linarith) (by linarith)
        have hderiv : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (-s - u) ^ 2) (t - -u) t := by
          have h1 : HasDerivAt (fun s : ℝ ↦ -s - u) (-1) t := (hasDerivAt_id t).neg.sub_const u
          have h2 := (h1.pow 2).const_mul (1 / 2 : ℝ)
          convert h2 using 1
          ring
        refine hderiv.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ ?_)
        rw [sigmaClamp_of_le_neg (by linarith [hs.1]) (by linarith [hs.2])]
    · exact absurd hgt.le h

/-- Explicit derivative of `psi α x` at any `t > 0`:
`ψ'(t) = |I_t| * t - ∑_{k ∈ I_t} |x_k| + α` (Theorem 3.1). -/
theorem hasDerivAt_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (psi α x) ((activeSet x t).card * t - ∑ k ∈ activeSet x t, |x k| + α) t := by
  have hfun : psi α x = fun s : ℝ ↦
      (∑ k : Fin m, (1 / 2 : ℝ) * (sigmaClamp s (x k) - x k) ^ 2) + α * s := by
    ext s
    rw [psi_def, Finset.mul_sum]
  rw [hfun]
  have hsum : HasDerivAt (fun s : ℝ ↦ ∑ k : Fin m, (1 / 2 : ℝ) * (sigmaClamp s (x k) - x k) ^ 2)
      (∑ k : Fin m, if t ≤ |x k| then t - |x k| else 0) t :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_half_sigmaClamp_sub_sq (x k) ht
  have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
    simpa using (hasDerivAt_id t).const_mul α
  convert hsum.add hlin using 1
  rw [activeSet_def, ← Finset.sum_filter, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]

/-- Formula for `deriv (psi α x) t` on `(0, ∞)` as a sum of clipped linear terms. -/
theorem deriv_psi_of_pos (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) {t : ℝ} (ht : 0 < t) :
    deriv (psi α x) t = (∑ k : Fin m, min (t - |x k|) 0) + α := by
  rw [(hasDerivAt_psi α x ht).deriv]
  congr 1
  rw [activeSet_def, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with htk
  · exact (min_eq_left (sub_nonpos.mpr htk)).symm
  · exact (min_eq_right (sub_nonneg.mpr (not_le.mp htk).le)).symm

/-- Continuous differentiability (`C^1`) of `psi α x` on `(0, ∞)`
(Theorem 3.1). -/
theorem contDiffOn_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    ContDiffOn ℝ 1 (psi α x) (Set.Ioi 0) := by
  have hdiff : DifferentiableOn ℝ (psi α x) (Set.Ioi 0) := fun t ht ↦
    (hasDerivAt_psi α x ht).differentiableAt.differentiableWithinAt
  have hcont : ContinuousOn (deriv (psi α x)) (Set.Ioi 0) := by
    refine ContinuousOn.congr ?_ fun t ht ↦ deriv_psi_of_pos α x ht
    fun_prop
  exact (contDiffOn_succ_iff_deriv_of_isOpen (𝕜 := ℝ) (n := 0) isOpen_Ioi).mpr
    ⟨hdiff, fun h ↦ absurd h (by simp), contDiffOn_zero.mpr hcont⟩

/-- Strict monotonicity of `deriv (psi α x)` on `(0, linftyNorm x)`
(Theorem 3.1). -/
theorem strictMonoOn_deriv_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    StrictMonoOn (deriv (psi α x)) (Set.Ioo 0 (linftyNorm x)) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [deriv_psi_of_pos α x ht₁.1, deriv_psi_of_pos α x ht₂.1]
  have hex : ∃ k₀ : Fin m, t₂ < |x k₀| := by
    by_contra hall
    push Not at hall
    have hle : linftyNorm x ≤ t₂ := (linftyNorm_le_iff ht₂.1.le).mpr hall
    linarith [ht₂.2]
  obtain ⟨k₀, hk₀⟩ := hex
  refine add_lt_add_left (Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩) α
  · exact min_le_min_right 0 (sub_le_sub_right hlt.le _)
  · rw [min_eq_left (by linarith), min_eq_left (by linarith)]
    linarith

/-- Strict convexity of `psi α x` on `[0, linftyNorm x]` (Theorem 3.1). -/
theorem strictConvexOn_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    StrictConvexOn ℝ (Set.Icc 0 (linftyNorm x)) (psi α x) := by
  have hmono : StrictMonoOn (deriv (psi α x)) (interior (Set.Icc 0 (linftyNorm x))) := by
    rw [interior_Icc]
    exact strictMonoOn_deriv_psi α x
  exact hmono.strictConvexOn_of_deriv (convex_Icc 0 (linftyNorm x))
    (continuous_psi α x).continuousOn

end PsiContinuityAndCalculus

section OptTauProperties

variable {m : ℕ}

private lemma exists_isMinOn_psi_Icc {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) (linftyNorm x), IsMinOn (psi α x) (Set.Ici 0) t₀ := by
  have hne : (Set.Icc (0 : ℝ) (linftyNorm x)).Nonempty := ⟨0, ⟨le_rfl, linftyNorm_nonneg x⟩⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (continuous_psi α x).continuousOn
  refine ⟨t₀, ht₀, fun t ht ↦ ?_⟩
  rcases le_total t (linftyNorm x) with hle | hge
  · exact hmin ⟨ht, hle⟩
  · have h1 : psi α x t₀ ≤ psi α x (linftyNorm x) := hmin ⟨linftyNorm_nonneg x, le_rfl⟩
    have h2 : psi α x (linftyNorm x) ≤ psi α x t := by
      rw [psi_eq_mul_of_linftyNorm_le α x le_rfl, psi_eq_mul_of_linftyNorm_le α x hge]
      exact mul_le_mul_of_nonneg_left hge hα
    exact h1.trans h2

private lemma isClosed_minSet_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    IsClosed {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t} := by
  have heq : {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t} =
      Set.Ici (0 : ℝ) ∩ ⋂ y ∈ Set.Ici (0 : ℝ), {t : ℝ | psi α x t ≤ psi α x y} := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter, IsMinOn,
      IsMinFilter, Filter.eventually_principal]
  rw [heq]
  exact isClosed_Ici.inter (isClosed_biInter fun y _ ↦
    isClosed_le (continuous_psi α x) continuous_const)

private lemma minSet_psi_nonempty {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t}.Nonempty := by
  obtain ⟨t₀, ht₀, hmin⟩ := exists_isMinOn_psi_Icc hα x
  exact ⟨t₀, ht₀.1, hmin⟩

private lemma minSet_psi_bddBelow (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    BddBelow {t : ℝ | 0 ≤ t ∧ IsMinOn (psi α x) (Set.Ici 0) t} :=
  ⟨0, fun _ ht ↦ ht.1⟩

/-- Non-negativity of `optTau α x` for `0 ≤ α` (Theorem 3.1). -/
theorem optTau_nonneg {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ optTau α x := by
  rw [optTau_def]
  exact le_csInf (minSet_psi_nonempty hα x) fun _ ht ↦ ht.1

/-- `optTau α x` attains the global minimum of `psi α x` on `[0, ∞)`
(Theorem 3.1). -/
theorem isMinOn_psi_optTau {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (psi α x) (Set.Ici 0) (optTau α x) := by
  rw [optTau_def]
  exact ((isClosed_minSet_psi α x).csInf_mem (minSet_psi_nonempty hα x)
    (minSet_psi_bddBelow α x)).2

/-- Upper bound `optTau α x ≤ linftyNorm x` for `0 ≤ α` (Theorem 3.1). -/
theorem optTau_le_linftyNorm {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    optTau α x ≤ linftyNorm x := by
  obtain ⟨t₀, ht₀, hmin⟩ := exists_isMinOn_psi_Icc hα x
  rw [optTau_def]
  exact (csInf_le (minSet_psi_bddBelow α x) ⟨ht₀.1, hmin⟩).trans ht₀.2

private lemma psi_zero_le_of_l1Norm_le {α : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : l1Norm x ≤ α) {t : ℝ} (ht : 0 ≤ t) :
    psi α x 0 ≤ psi α x t := by
  rw [psi_zero, psi_def]
  have hsum : (1 / 2 : ℝ) * ∑ k : Fin m, |x k| ^ 2 ≤
      (1 / 2 : ℝ) * (∑ k : Fin m, (sigmaClamp t (x k) - x k) ^ 2) + t * l1Norm x := by
    rw [l1Norm_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [sigmaClamp_sub_sq_eq ht]
    split_ifs with htk
    · have h1 : (|x k| - t) ^ 2 + 2 * t * |x k| - |x k| ^ 2 = t ^ 2 := by ring
      have h2 : 0 ≤ t ^ 2 := sq_nonneg t
      linarith
    · have hlt : |x k| < t := not_le.mp htk
      have h1 : |x k| ^ 2 ≤ 2 * t * |x k| := by nlinarith [abs_nonneg (x k)]
      linarith
  have hαt : t * l1Norm x ≤ α * t := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hx ht
  linarith

private lemma not_isMinOn_psi_zero_of_lt {α : ℝ} {x : EuclideanSpace ℝ (Fin m)}
    (hx : α < l1Norm x) :
    ¬ IsMinOn (psi α x) (Set.Ici 0) 0 := by
  intro hmin
  let q : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin m, (|x k| - t) ^ 2 + α * t
  have hq0 : q 0 = psi α x 0 := by
    simp only [q, sub_zero, mul_zero, add_zero, psi_zero]
  have hqderiv : HasDerivAt q (-l1Norm x + α) 0 := by
    have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k : Fin m, (|x k| - t) ^ 2)
        (∑ k : Fin m, -(2 * |x k|)) 0 := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have h1 : HasDerivAt (fun t : ℝ ↦ -t + |x k|) (-1) 0 :=
        (hasDerivAt_id (0 : ℝ)).neg.add_const _
      convert h1.fun_pow 2 using 1
      · ext t; ring
      · ring
    have hlin : HasDerivAt (fun t : ℝ ↦ α * t) α 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul α
    convert (hsum.const_mul (1 / 2 : ℝ)).add hlin using 1
    rw [l1Norm_def, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  have hneg : -l1Norm x + α < 0 := by linarith
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), q t < q 0 := by
    have hslope := hqderiv.tendsto_slope_zero_right
    have hneg_ev := (tendsto_order.mp hslope).2 0 hneg
    filter_upwards [hneg_ev, self_mem_nhdsWithin] with t ht_sl ht_pos
    rw [Set.mem_Ioi] at ht_pos
    rw [zero_add, smul_eq_mul] at ht_sl
    have hinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
    nlinarith
  obtain ⟨t, hqt, ht_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hpsi_le_q : psi α x t ≤ q t := by
    rw [psi_eq_activeSet_sum α x ht_pos.le]
    have hsum_le : ∑ k ∈ activeSet x t, (|x k| - t) ^ 2 ≤ ∑ k : Fin m, (|x k| - t) ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg (|x k| - t)
    dsimp only [q]
    linarith
  have h0_le : psi α x 0 ≤ psi α x t := hmin ht_pos.le
  linarith

/-- Characterization `optTau α x = 0 ↔ l1Norm x ≤ α` for `0 ≤ α`
(Theorem 3.1). -/
theorem optTau_eq_zero_iff {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    optTau α x = 0 ↔ l1Norm x ≤ α := by
  constructor
  · intro htau
    by_contra hgt
    push Not at hgt
    have hmin := isMinOn_psi_optTau hα x
    rw [htau] at hmin
    exact not_isMinOn_psi_zero_of_lt hgt hmin
  · intro hx
    apply le_antisymm _ (optTau_nonneg hα x)
    rw [optTau_def]
    exact csInf_le (minSet_psi_bddBelow α x) ⟨le_rfl, fun _ ht ↦ psi_zero_le_of_l1Norm_le hx ht⟩

/-- Uniqueness of the global minimizer of `psi α x` on `[0, ∞)` when `0 < α`
(Theorem 3.1). -/
theorem unique_isMinOn_psi_of_pos {α : ℝ} (hα : 0 < α) (x : EuclideanSpace ℝ (Fin m)) {t : ℝ}
    (ht : 0 ≤ t) (hmin : IsMinOn (psi α x) (Set.Ici 0) t) :
    t = optTau α x := by
  have ht_le : t ≤ linftyNorm x := by
    by_contra hgt
    push Not at hgt
    have h1 : psi α x t ≤ psi α x (linftyNorm x) := hmin (linftyNorm_nonneg x)
    rw [psi_eq_mul_of_linftyNorm_le α x hgt.le, psi_eq_mul_of_linftyNorm_le α x le_rfl] at h1
    nlinarith
  have htau0 : 0 ≤ optTau α x := optTau_nonneg hα.le x
  have htau_le : optTau α x ≤ linftyNorm x := optTau_le_linftyNorm hα.le x
  have hmin_tau := isMinOn_psi_optTau hα.le x
  by_contra hne
  have hmid_mem : (1 / 2 : ℝ) * t + (1 / 2 : ℝ) * optTau α x ∈ Set.Icc (0 : ℝ) (linftyNorm x) :=
    ⟨by linarith, by linarith⟩
  have hsc := (strictConvexOn_psi α x).2 ⟨ht, ht_le⟩ ⟨htau0, htau_le⟩ hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hsc
  have heq : psi α x t = psi α x (optTau α x) :=
    le_antisymm (hmin htau0) (hmin_tau ht)
  have hmid_ge : psi α x (optTau α x) ≤ psi α x ((1 / 2 : ℝ) * t + (1 / 2 : ℝ) * optTau α x) :=
    hmin_tau hmid_mem.1
  linarith

/-- When `α < l1Norm x` and `0 ≤ α`, `0 < optTau α x ≤ linftyNorm x` and `ψ'(optTau α x) = 0`
(Theorem 3.1). -/
theorem hasDerivAt_psi_optTau_eq_zero {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin m)}
    (hx : α < l1Norm x) :
    0 < optTau α x ∧ optTau α x ≤ linftyNorm x ∧
      (activeSet x (optTau α x)).card * optTau α x -
        ∑ k ∈ activeSet x (optTau α x), |x k| + α = 0 := by
  have hpos : 0 < optTau α x := by
    refine lt_of_le_of_ne (optTau_nonneg hα x) fun h0 ↦ ?_
    exact not_le.mpr hx ((optTau_eq_zero_iff hα x).mp h0.symm)
  have hle : optTau α x ≤ linftyNorm x := optTau_le_linftyNorm hα x
  have hloc : IsLocalMin (psi α x) (optTau α x) :=
    (isMinOn_psi_optTau hα x).isLocalMin (Ici_mem_nhds hpos)
  exact ⟨hpos, hle, hloc.hasDerivAt_eq_zero (hasDerivAt_psi α x hpos)⟩

end OptTauProperties

section ProximalEquations

variable {m : ℕ}

private lemma sigmaClamp_sub_sq_le_of_abs_le {t u v : ℝ} (ht : 0 ≤ t) (hv : |v| ≤ t) :
    (sigmaClamp t u - u) ^ 2 ≤ (v - u) ^ 2 := by
  obtain ⟨hv1, hv2⟩ := abs_le.mp hv
  rcases le_total t u with hge | hle
  · rw [sigmaClamp_of_ge ht hge]
    nlinarith
  · rcases lt_or_ge (-t) u with hgt | hneg
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · rw [sigmaClamp_of_ge ht le_rfl]
        nlinarith
      · rw [sigmaClamp_of_abs_lt (abs_lt.mpr ⟨hgt, hlt⟩), sub_self, zero_pow two_ne_zero]
        exact sq_nonneg _
    · rw [sigmaClamp_of_le_neg ht hneg]
      nlinarith

/-- For fixed `t ≥ 0`, `vecSigmaClamp t x` minimizes `‖y - x‖₂²` over `{y | linftyNorm y ≤ t}`
(Equations (1)–(2)). -/
theorem norm_vecSigmaClamp_sub_sq_le {t : ℝ} (ht : 0 ≤ t) (x y : EuclideanSpace ℝ (Fin m))
    (hy : linftyNorm y ≤ t) :
    ‖vecSigmaClamp t x - x‖ ^ 2 ≤ ‖y - x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [PiLp.sub_apply, vecSigmaClamp_apply, Real.norm_eq_abs, sq_abs]
  exact sigmaClamp_sub_sq_le_of_abs_le ht ((linftyNorm_le_iff ht).mp hy k)

/-- On `0 ≤ t ≤ linftyNorm x`, evaluating `proxObj α x` at `vecSigmaClamp t x` equals `psi α x t`
(Equation (3)). -/
theorem proxObj_vecSigmaClamp_eq_psi (α : ℝ) (x : EuclideanSpace ℝ (Fin m)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ linftyNorm x) :
    proxObj α x (vecSigmaClamp t x) = psi α x t := by
  rw [proxObj_def, psi_def, PiLp.norm_sq_eq_of_L2, linftyNorm_vecSigmaClamp_eq_of_le ht0 ht1]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.sub_apply, vecSigmaClamp_apply, Real.norm_eq_abs, sq_abs]

/-- `proxLinfty α x` is a global minimizer of `proxObj α x` on `EuclideanSpace ℝ (Fin m)`
(Equations (1)–(3)). -/
theorem proxLinfty_isProxLinfty {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    IsProxLinfty α x (proxLinfty α x) := by
  rw [isProxLinfty_iff]
  intro z
  have hprox : proxObj α x (proxLinfty α x) = psi α x (optTau α x) := by
    rw [proxLinfty_def]
    exact proxObj_vecSigmaClamp_eq_psi α x (optTau_nonneg hα x) (optTau_le_linftyNorm hα x)
  rw [hprox]
  set t := linftyNorm z
  have ht : 0 ≤ t := linftyNorm_nonneg z
  rcases le_total t (linftyNorm x) with hle | hge
  · have hmin : psi α x (optTau α x) ≤ psi α x t := isMinOn_psi_optTau hα x ht
    rw [← proxObj_vecSigmaClamp_eq_psi α x ht hle] at hmin
    rw [proxObj_def] at hmin ⊢
    have hnorm := norm_vecSigmaClamp_sub_sq_le ht x z (le_rfl : linftyNorm z ≤ t)
    have hlinf : linftyNorm (vecSigmaClamp t x) ≤ linftyNorm z :=
      linftyNorm_vecSigmaClamp_le ht x
    linarith [mul_le_mul_of_nonneg_left hlinf hα]
  · have hmin : psi α x (optTau α x) ≤ psi α x (linftyNorm x) :=
      isMinOn_psi_optTau hα x (linftyNorm_nonneg x)
    rw [psi_eq_mul_of_linftyNorm_le α x le_rfl] at hmin
    rw [proxObj_def]
    have hsq : 0 ≤ (1 / 2 : ℝ) * ‖z - x‖ ^ 2 := by positivity
    have hαt : α * linftyNorm x ≤ α * linftyNorm z := mul_le_mul_of_nonneg_left hge hα
    linarith

private lemma proxObj_midpoint_lt {α : ℝ} (hα : 0 ≤ α) (x y z : EuclideanSpace ℝ (Fin m))
    (hyz : y ≠ z) :
    proxObj α x ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) <
      (1 / 2 : ℝ) * proxObj α x y + (1 / 2 : ℝ) * proxObj α x z := by
  rw [proxObj_def, proxObj_def, proxObj_def]
  have hsub : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z - x =
      (1 / 2 : ℝ) • (y - x) + (1 / 2 : ℝ) • (z - x) := by
    ext k
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hdiff : (1 / 2 : ℝ) • (y - x) - (1 / 2 : ℝ) • (z - x) = (1 / 2 : ℝ) • (y - z) := by
    ext k
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hpar1 := norm_add_sq_real ((1 / 2 : ℝ) • (y - x)) ((1 / 2 : ℝ) • (z - x))
  have hpar2 := norm_sub_sq_real ((1 / 2 : ℝ) • (y - x)) ((1 / 2 : ℝ) • (z - x))
  have hpos : 0 < ‖(1 / 2 : ℝ) • (y - z)‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), sq_pos_iff]
    exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyz))
  have hsmul1 : ‖(1 / 2 : ℝ) • (y - x)‖ ^ 2 = (1 / 4 : ℝ) * ‖y - x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hsmul2 : ‖(1 / 2 : ℝ) • (z - x)‖ ^ 2 = (1 / 4 : ℝ) * ‖z - x‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    ring
  have hquad : (1 / 2 : ℝ) * ‖(1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z - x‖ ^ 2 <
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖y - x‖ ^ 2) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * ‖z - x‖ ^ 2) := by
    rw [hsub]
    rw [hdiff] at hpar2
    linarith
  have hlinf : linftyNorm ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) ≤
      (1 / 2 : ℝ) * linftyNorm y + (1 / 2 : ℝ) * linftyNorm z := by
    rw [linftyNorm_def]
    calc
      ‖((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z).ofLp‖ ≤
          ‖((1 / 2 : ℝ) • y).ofLp‖ + ‖((1 / 2 : ℝ) • z).ofLp‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * linftyNorm y + (1 / 2 : ℝ) * linftyNorm z := by
          rw [← linftyNorm_def, ← linftyNorm_def,
            linftyNorm_smul_of_nonneg (by norm_num) y,
            linftyNorm_smul_of_nonneg (by norm_num) z]
  linarith [mul_le_mul_of_nonneg_left hlinf hα]

/-- Uniqueness of the proximal operator `proxLinfty α x` for `0 ≤ α`
(Equation (1)). -/
theorem proxLinfty_unique {α : ℝ} (hα : 0 ≤ α) (x y : EuclideanSpace ℝ (Fin m))
    (hy : IsProxLinfty α x y) :
    y = proxLinfty α x := by
  by_contra hne
  have hp := proxLinfty_isProxLinfty hα x
  have heq : proxObj α x y = proxObj α x (proxLinfty α x) :=
    le_antisymm ((isProxLinfty_iff α x y).mp hy _) ((isProxLinfty_iff α x _).mp hp y)
  have hmid := proxObj_midpoint_lt hα x y (proxLinfty α x) hne
  have hle := (isProxLinfty_iff α x (proxLinfty α x)).mp hp
    ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • proxLinfty α x)
  linarith

/-- The $\ell_\infty$ norm of `proxLinfty α x` equals `optTau α x` for `0 ≤ α`
(Section 3). -/
theorem linftyNorm_proxLinfty {α : ℝ} (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin m)) :
    linftyNorm (proxLinfty α x) = optTau α x := by
  rw [proxLinfty_def]
  exact linftyNorm_vecSigmaClamp_eq_of_le (optTau_nonneg hα x) (optTau_le_linftyNorm hα x)

/-- When `l1Norm x ≤ α` and `0 ≤ α`, `proxLinfty α x = 0`. -/
theorem proxLinfty_eq_zero_of_l1Norm_le {α : ℝ} (hα : 0 ≤ α) {x : EuclideanSpace ℝ (Fin m)}
    (hx : l1Norm x ≤ α) :
    proxLinfty α x = 0 := by
  rw [proxLinfty_def, (optTau_eq_zero_iff hα x).mpr hx, vecSigmaClamp_zero]

end ProximalEquations

end Papers.arxiv_2408_11211
