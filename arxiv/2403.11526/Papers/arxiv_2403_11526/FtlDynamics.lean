module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_11526.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Microscopic Follow-the-Leader Dynamics and Contraction

This module establishes the global well-posedness and qualitative theory of the $(N + 1)$-vehicle
Follow-the-Leader (FtL) ordinary differential equation system on $[0, +\infty)$, together with the
associated discrete density and inverse discrete density evolutions, the discrete minimum/maximum
principle, and the $\ell^1$ contraction and stability estimates.

## Main declarations

* `Papers.arxiv_2403_11526.IsFtLSolution.last_eq`,
  `Papers.arxiv_2403_11526.IsFtLSolution.castSucc_eq_add_integral`,
  `Papers.arxiv_2403_11526.IsFtLSolution.coord_mono_and_lipschitz`: integral trajectory formulas,
  monotonicity, and speed bounds along FtL solutions.
* `Papers.arxiv_2403_11526.supportSetKT`,
  `Papers.arxiv_2403_11526.IsFtLSolution.mem_supportSetKT`: propagated support set
  $K_T = K + [0, T v_{\max}]$ and containment of all vehicle positions on $[0, T]$.
* `Papers.arxiv_2403_11526.IsFtLSolution.hasDerivWithinAt_discreteDensity_last`,
  `Papers.arxiv_2403_11526.IsFtLSolution.hasDerivWithinAt_discreteDensity_castSucc`,
  `Papers.arxiv_2403_11526.IsFtLSolution.hasDerivWithinAt_invDiscreteDensity_last`,
  `Papers.arxiv_2403_11526.IsFtLSolution.hasDerivWithinAt_invDiscreteDensity_castSucc`:
  coupled ODE systems for $\rho_j^N(t)$ and $y_j^N(t)$.
* `Papers.arxiv_2403_11526.exists_isFtLSolution`,
  `Papers.arxiv_2403_11526.isFtLSolution_unique_on_Ici`: global existence and uniqueness of
  admissible FtL trajectories on $[0, +\infty)$ under `IsVelocityV1`.
* `Papers.arxiv_2403_11526.gap_ge_min_init`,
  `Papers.arxiv_2403_11526.gap_le_span_add_mul_vmax`,
  `Papers.arxiv_2403_11526.discreteDensity_le_max_init`,
  `Papers.arxiv_2403_11526.invDiscreteDensity_ge_min_init`: discrete minimum and maximum
  principles for inter-vehicle gaps, discrete densities, and inverse discrete densities.
* `Papers.arxiv_2403_11526.sum_abs_invDiscreteDensity_sub_le`,
  `Papers.arxiv_2403_11526.sum_abs_discreteDensity_sub_le`: $\ell^1$ contraction for inverse
  discrete densities and resulting stability bound for discrete densities.

## Source correspondence (`arXiv:2403.11526v1`)

* FtL ODE system, discrete density system,
  and inverse discrete density system.
* Discrete minimum/maximum principle.
* Inverse discrete density contraction and discrete density stability, and support propagation.

## Formalization Notes

None for the results in this module (discrete Oleinik and total variation bounds are treated in
`Papers.arxiv_2403_11526.OleinikTV`).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-! ### Trajectory integral laws, monotonicity, and propagated support -/

/-- Along an FtL solution, the leading vehicle moves at constant speed $v_{\max} = v(0)$:
$x_N(t) = \bar{x}_N + t v_{\max}$ for every $t \ge 0$. -/
theorem IsFtLSolution.last_eq {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    x t (Fin.last N) = xBar (Fin.last N) + t * vmax v := by
  let f : ℝ → ℝ := fun s ↦ x s (Fin.last N) - (xBar (Fin.last N) + s * vmax v)
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    refine ((hx.continuousOn_coord (Fin.last N)).mono (Icc_subset_Ici_self)).sub ?_
    exact (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
  have hf_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt f 0 (Ici s) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun u ↦ x u (Fin.last N)) (v 0) (Ici s) s :=
      (hx.hasDerivWithinAt_last hs.1).mono (Ici_subset_Ici.mpr hs.1)
    have h2 : HasDerivWithinAt (fun u ↦ xBar (Fin.last N) + u * vmax v) (vmax v) (Ici s) s := by
      simpa using ((hasDerivAt_id s).mul_const (vmax v)).const_add (xBar (Fin.last N))
        |>.hasDerivWithinAt
    have hsub : HasDerivWithinAt f (v 0 - vmax v) (Ici s) s := by
      convert h1.sub h2 using 1
    rwa [vmax_apply, sub_self] at hsub
  have hconst := constant_of_has_deriv_right_zero hf_cont hf_deriv t ⟨ht, le_rfl⟩
  dsimp [f] at hconst
  linarith [hx.init (Fin.last N)]

/-- Along an FtL solution, every discrete density lies in $(0, 1]$ for all $t \ge 0$. -/
theorem IsFtLSolution.discreteDensity_mem_Ioc {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin N) : discreteDensity N x t j ∈ Ioc 0 1 := by
  have hN : (0 : ℝ) < (1 : ℝ) / N := by
    have := hx.pos
    positivity
  have hgap : (1 : ℝ) / N ≤ x t j.succ - x t j.castSucc := hx.gap_ge ht j
  have hgap_pos : 0 < x t j.succ - x t j.castSucc := hN.trans_le hgap
  rw [discreteDensity_apply]
  exact ⟨div_pos hN hgap_pos, (div_le_one hgap_pos).mpr hgap⟩

/-- Along an FtL solution, every inverse discrete density satisfies $1 \le y_j^N(t)$ for all
$t \ge 0$. -/
theorem IsFtLSolution.one_le_invDiscreteDensity {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t)
    (j : Fin N) : 1 ≤ invDiscreteDensity N x t j := by
  have hN : (0 : ℝ) < (1 : ℝ) / N := by
    have := hx.pos
    positivity
  rw [invDiscreteDensity_apply, one_le_div hN]
  exact hx.gap_ge ht j

private lemma continuousOn_discreteDensity {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) (j : Fin N) :
    ContinuousOn (fun s ↦ discreteDensity N x s j) (Ici 0) := by
  have hN : (0 : ℝ) < (1 : ℝ) / N := by
    have := hx.pos
    positivity
  have hsub : ContinuousOn (fun s ↦ x s j.succ - x s j.castSucc) (Ici 0) :=
    (hx.continuousOn_coord j.succ).sub (hx.continuousOn_coord j.castSucc)
  simp_rw [discreteDensity_apply]
  refine continuousOn_const.div hsub fun s hs ↦ ?_
  exact (hN.trans_le (hx.gap_ge hs j)).ne'

/-- Integral trajectory representation $x_j(t) = \bar{x}_j + \int_0^t v(\rho_j^N(s))\,ds$ for
each following vehicle $j \in \{0, \dots, N - 1\}$ and $t \ge 0$ under `IsVelocityV1`. -/
theorem IsFtLSolution.castSucc_eq_add_integral {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    x t j.castSucc = xBar j.castSucc + ∫ s in (0 : ℝ)..t, v (discreteDensity N x s j) := by
  have hg_cont : ContinuousOn (fun s ↦ v (discreteDensity N x s j)) (Ici 0) :=
    hv.continuousOn.comp (continuousOn_discreteDensity hx j) fun s hs ↦
      Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hs j)
  have hint : IntervalIntegrable (fun s ↦ v (discreteDensity N x s j)) volume 0 t :=
    (hg_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hderiv : ∀ s ∈ Ioo 0 t,
      HasDerivWithinAt (fun u ↦ x u j.castSucc) (v (discreteDensity N x s j)) (Ioi s) s := by
    intro s hs
    simpa [discreteDensity_apply] using
      (hx.hasDerivWithinAt_castSucc hs.1.le j).mono (Ioi_subset_Ici hs.1.le)
  have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht
    ((hx.continuousOn_coord j.castSucc).mono Icc_subset_Ici_self) hderiv hint
  linarith [hx.init j.castSucc]

private lemma exists_hasDerivWithinAt_coord_bounds {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (i : Fin (N + 1)) :
    ∃ d : ℝ → ℝ, (∀ u ≥ 0, HasDerivWithinAt (fun s ↦ x s i) (d u) (Ici 0) u) ∧
      (∀ u ≥ 0, 0 ≤ d u ∧ d u ≤ vmax v) := by
  refine Fin.lastCases ?_ ?_ i
  · refine ⟨fun _ ↦ v 0, fun u hu ↦ hx.hasDerivWithinAt_last hu, fun _ _ ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · rw [← vmax_apply (v := v)]; exact hv.vmax_pos.le
    · rw [vmax_apply]
  · intro j
    refine ⟨fun u ↦ v (discreteDensity N x u j), fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · simpa [discreteDensity_apply] using hx.hasDerivWithinAt_castSucc hu j
    · exact hv.bounds (Ioc_subset_Icc_self (hx.discreteDensity_mem_Ioc hu j))

/-- Under `IsVelocityV1`, each vehicle trajectory $t \mapsto x_i(t)$ is non-decreasing and
$v_{\max}$-Lipschitz on $[0, +\infty)$: for $0 \le s \le t$,
$x_i(s) \le x_i(t)$ and $x_i(t) - x_i(s) \le (t - s) v_{\max}$. -/
theorem IsFtLSolution.coord_mono_and_lipschitz {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (i : Fin (N + 1)) :
    x s i ≤ x t i ∧ x t i - x s i ≤ (t - s) * vmax v := by
  obtain ⟨d, hd_deriv, hd_bounds⟩ := exists_hasDerivWithinAt_coord_bounds hv hx i
  have hsub_Ici : Icc s t ⊆ Ici 0 := fun u hu ↦ hs.trans hu.1
  have hcont : ContinuousOn (fun u ↦ x u i) (Icc s t) :=
    (hx.continuousOn_coord i).mono hsub_Ici
  refine ⟨?_, ?_⟩
  · have hmono := image_le_of_deriv_right_le_deriv_boundary
      (f := fun u ↦ -x u i) (f' := fun u ↦ -d u) (B := fun _ ↦ -x s i) (B' := fun _ ↦ 0)
      hcont.neg
      (fun u hu ↦ ((hd_deriv u (hs.trans hu.1)).mono (Ici_subset_Ici.mpr (hs.trans hu.1))).neg)
      le_rfl continuousOn_const (fun u _ ↦ hasDerivWithinAt_const u (Ici u) (-x s i))
      (fun u hu ↦ by linarith [(hd_bounds u (hs.trans hu.1)).1]) ⟨hst, le_rfl⟩
    linarith
  · have hlip := image_le_of_deriv_right_le_deriv_boundary
      (f := fun u ↦ x u i - x s i) (f' := d)
      (B := fun u ↦ (u - s) * vmax v) (B' := fun _ ↦ vmax v)
      (hcont.sub continuousOn_const)
      (fun u hu ↦ by
        simpa using ((hd_deriv u (hs.trans hu.1)).mono
          (Ici_subset_Ici.mpr (hs.trans hu.1))).sub_const (x s i))
      (by simp) ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
      (fun u _ ↦ by
        simpa using (((hasDerivAt_id u).sub_const s).mul_const (vmax v)).hasDerivWithinAt)
      (fun u hu ↦ (hd_bounds u (hs.trans hu.1)).2) ⟨hst, le_rfl⟩
    exact hlip

/-- Propagated spatial support set $K_T := K + [0, T v_{\max}]$ at time horizon $T$. -/
def supportSetKT (v : ℝ → ℝ) (K : Set ℝ) (T : ℝ) : Set ℝ :=
  {y : ℝ | ∃ a ∈ K, ∃ z ∈ Icc (0 : ℝ) (T * vmax v), y = a + z}

lemma supportSetKT_def (v : ℝ → ℝ) (K : Set ℝ) (T : ℝ) :
    supportSetKT v K T =
      {y : ℝ | ∃ a ∈ K, ∃ z ∈ Icc (0 : ℝ) (T * vmax v), y = a + z} := by rfl

@[simp, grind =]
lemma mem_supportSetKT_iff {v : ℝ → ℝ} {K : Set ℝ} {T y : ℝ} :
    y ∈ supportSetKT v K T ↔
      ∃ a ∈ K, ∃ z ∈ Icc (0 : ℝ) (T * vmax v), y = a + z := Iff.rfl

/-- Boundedness of `supportSetKT v K T` whenever $K \subseteq \mathbb{R}$ is bounded. -/
theorem isBounded_supportSetKT {v : ℝ → ℝ} {K : Set ℝ} (hK : Bornology.IsBounded K) (T : ℝ) :
    Bornology.IsBounded (supportSetKT v K T) := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := |R| + |T * vmax v|)).subset ?_
  rintro y ⟨a, ha, z, hz, rfl⟩
  have haR : |a| ≤ R := by simpa [Metric.mem_closedBall, Real.dist_eq] using hR ha
  have hzR : |z| ≤ |T * vmax v| := by
    rw [abs_le]
    exact ⟨by linarith [abs_nonneg (T * vmax v), hz.1], hz.2.trans (le_abs_self _)⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  exact (abs_add_le a z).trans (add_le_add (haR.trans (le_abs_self R)) hzR)

/-- Under `IsVelocityV1` and `HasUniformBoundedInitialSupport x K`, every vehicle position
$x_i^N(t)$ for $t \in [0, T]$ belongs to `supportSetKT v K T`. -/
theorem IsFtLSolution.mem_supportSetKT {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ} {N : ℕ}
    (hx : IsFtLSolution v N (x N 0) (x N))
    (hsupp : HasUniformBoundedInitialSupport x K)
    {T t : ℝ} (ht : t ∈ Icc 0 T) (i : Fin (N + 1)) :
    x N t i ∈ supportSetKT v K T := by
  rw [mem_supportSetKT_iff]
  have ha : x N 0 i ∈ K := (hasUniformBoundedInitialSupport_iff x K).mp hsupp |>.2 N hx.pos i
  obtain ⟨hmono, hlip⟩ := hx.coord_mono_and_lipschitz hv le_rfl ht.1 i
  refine ⟨x N 0 i, ha, x N t i - x N 0 i, ⟨sub_nonneg.mpr hmono, ?_⟩, by ring⟩
  calc
    x N t i - x N 0 i ≤ (t - 0) * vmax v := hlip
    _ = t * vmax v := by ring
    _ ≤ T * vmax v := mul_le_mul_of_nonneg_right ht.2 hv.vmax_pos.le

/-! ### Discrete density and inverse discrete density ODE systems -/

/-- Inverse discrete density ODE for the leading gap $j = N - 1$:
$\dot{y}_{N-1}^N(t) = N (v_{\max} - V(y_{N-1}^N(t)))$ on $[0, +\infty)$. -/
theorem IsFtLSolution.hasDerivWithinAt_invDiscreteDensity_last {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ invDiscreteDensity N x s ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩)
      ((N : ℝ) *
        (vmax v -
          invDensityVel v (invDiscreteDensity N x t ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩)))
      (Ici 0) t := by
  let jLast : Fin N := ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩
  have hsucc : jLast.succ = Fin.last N := by
    ext
    dsimp [jLast, Fin.last]
    have := hx.pos
    omega
  have h1 : HasDerivWithinAt (fun s ↦ x s jLast.succ) (v 0) (Ici 0) t := by
    rw [hsucc]
    exact hx.hasDerivWithinAt_last ht
  have h2 : HasDerivWithinAt (fun s ↦ x s jLast.castSucc)
      (invDensityVel v (invDiscreteDensity N x t jLast)) (Ici 0) t := by
    rw [invDensityVel_apply, invDiscreteDensity_apply, one_div_div]
    exact hx.hasDerivWithinAt_castSucc ht jLast
  have hsub : HasDerivWithinAt
      (fun s ↦ (x s jLast.succ - x s jLast.castSucc) / ((1 : ℝ) / N))
      ((v 0 - invDensityVel v (invDiscreteDensity N x t jLast)) / ((1 : ℝ) / N)) (Ici 0) t := by
    convert (h1.sub h2).div_const ((1 : ℝ) / N) using 1
  have hval : (v 0 - invDensityVel v (invDiscreteDensity N x t jLast)) / ((1 : ℝ) / N) =
      (N : ℝ) * (vmax v - invDensityVel v (invDiscreteDensity N x t jLast)) := by
    rw [vmax_apply, div_div_eq_mul_div, div_one, mul_comm]
  convert hsub.congr_deriv hval using 1
  ext s
  rw [invDiscreteDensity_apply]

/-- Inverse discrete density ODE for interior gaps $j \in \{0, \dots, N - 2\}$:
$\dot{y}_j^N(t) = N (V(y_{j+1}^N(t)) - V(y_j^N(t)))$ on $[0, +\infty)$. -/
theorem IsFtLSolution.hasDerivWithinAt_invDiscreteDensity_castSucc {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) (j : Fin (N - 1)) :
    HasDerivWithinAt
      (fun s ↦ invDiscreteDensity N x s ⟨j.val, by omega⟩)
      ((N : ℝ) *
        (invDensityVel v (invDiscreteDensity N x t ⟨j.val + 1, by omega⟩) -
          invDensityVel v (invDiscreteDensity N x t ⟨j.val, by omega⟩)))
      (Ici 0) t := by
  let j₀ : Fin N := ⟨j.val, by omega⟩
  let j₁ : Fin N := ⟨j.val + 1, by omega⟩
  have hsucc : j₀.succ = j₁.castSucc := by
    ext
    rfl
  have h1 : HasDerivWithinAt (fun s ↦ x s j₀.succ)
      (invDensityVel v (invDiscreteDensity N x t j₁)) (Ici 0) t := by
    rw [hsucc, invDensityVel_apply, invDiscreteDensity_apply, one_div_div]
    exact hx.hasDerivWithinAt_castSucc ht j₁
  have h2 : HasDerivWithinAt (fun s ↦ x s j₀.castSucc)
      (invDensityVel v (invDiscreteDensity N x t j₀)) (Ici 0) t := by
    rw [invDensityVel_apply, invDiscreteDensity_apply, one_div_div]
    exact hx.hasDerivWithinAt_castSucc ht j₀
  have hsub : HasDerivWithinAt
      (fun s ↦ (x s j₀.succ - x s j₀.castSucc) / ((1 : ℝ) / N))
      ((invDensityVel v (invDiscreteDensity N x t j₁) -
        invDensityVel v (invDiscreteDensity N x t j₀)) / ((1 : ℝ) / N)) (Ici 0) t := by
    convert (h1.sub h2).div_const ((1 : ℝ) / N) using 1
  have hval : (invDensityVel v (invDiscreteDensity N x t j₁) -
        invDensityVel v (invDiscreteDensity N x t j₀)) / ((1 : ℝ) / N) =
      (N : ℝ) * (invDensityVel v (invDiscreteDensity N x t j₁) -
        invDensityVel v (invDiscreteDensity N x t j₀)) := by
    rw [div_div_eq_mul_div, div_one, mul_comm]
  convert hsub.congr_deriv hval using 1
  ext s
  rw [invDiscreteDensity_apply]

/-- Discrete density ODE for the leading gap $j = N - 1$:
$\dot{\rho}_{N-1}^N(t) = -N (\rho_{N-1}^N(t))^2 (v_{\max} - v(\rho_{N-1}^N(t)))$ on
$[0, +\infty)$. -/
theorem IsFtLSolution.hasDerivWithinAt_discreteDensity_last {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt
      (fun s ↦ discreteDensity N x s ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩)
      (-(N : ℝ) *
        (discreteDensity N x t ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩) ^ 2 *
        (vmax v - v (discreteDensity N x t ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩)))
      (Ici 0) t := by
  let jLast : Fin N := ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩
  have hy_pos : 0 < invDiscreteDensity N x t jLast :=
    zero_lt_one.trans_le (hx.one_le_invDiscreteDensity ht jLast)
  have hinv : HasDerivWithinAt (fun s ↦ (invDiscreteDensity N x s jLast)⁻¹)
      (-((N : ℝ) * (vmax v - invDensityVel v (invDiscreteDensity N x t jLast))) /
        (invDiscreteDensity N x t jLast) ^ 2) (Ici 0) t := by
    convert (hx.hasDerivWithinAt_invDiscreteDensity_last ht).inv hy_pos.ne' using 1
  have hfun : (fun s ↦ (invDiscreteDensity N x s jLast)⁻¹) =
      fun s ↦ discreteDensity N x s jLast := by
    ext s
    rw [discreteDensity_eq_one_div_invDiscreteDensity, one_div]
  have hval : -((N : ℝ) * (vmax v - invDensityVel v (invDiscreteDensity N x t jLast))) /
        (invDiscreteDensity N x t jLast) ^ 2 =
      -(N : ℝ) * (discreteDensity N x t jLast) ^ 2 *
        (vmax v - v (discreteDensity N x t jLast)) := by
    rw [invDensityVel_apply, ← discreteDensity_eq_one_div_invDiscreteDensity,
      discreteDensity_eq_one_div_invDiscreteDensity N x t jLast]
    ring
  rw [hfun, hval] at hinv
  exact hinv

/-- Discrete density ODE for interior gaps $j \in \{0, \dots, N - 2\}$:
$\dot{\rho}_j^N(t) = N (\rho_j^N(t))^2 (v(\rho_j^N(t)) - v(\rho_{j+1}^N(t)))$ on $[0, +\infty)$. -/
theorem IsFtLSolution.hasDerivWithinAt_discreteDensity_castSucc {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) (j : Fin (N - 1)) :
    HasDerivWithinAt
      (fun s ↦ discreteDensity N x s ⟨j.val, by omega⟩)
      ((N : ℝ) *
        (discreteDensity N x t ⟨j.val, by omega⟩) ^ 2 *
        (v (discreteDensity N x t ⟨j.val, by omega⟩) -
          v (discreteDensity N x t ⟨j.val + 1, by omega⟩)))
      (Ici 0) t := by
  let j₀ : Fin N := ⟨j.val, by omega⟩
  let j₁ : Fin N := ⟨j.val + 1, by omega⟩
  have hy_pos : 0 < invDiscreteDensity N x t j₀ :=
    zero_lt_one.trans_le (hx.one_le_invDiscreteDensity ht j₀)
  have hinv : HasDerivWithinAt (fun s ↦ (invDiscreteDensity N x s j₀)⁻¹)
      (-((N : ℝ) * (invDensityVel v (invDiscreteDensity N x t j₁) -
          invDensityVel v (invDiscreteDensity N x t j₀))) /
        (invDiscreteDensity N x t j₀) ^ 2) (Ici 0) t := by
    convert (hx.hasDerivWithinAt_invDiscreteDensity_castSucc ht j).inv hy_pos.ne' using 1
  have hfun : (fun s ↦ (invDiscreteDensity N x s j₀)⁻¹) =
      fun s ↦ discreteDensity N x s j₀ := by
    ext s
    rw [discreteDensity_eq_one_div_invDiscreteDensity, one_div]
  have hval : -((N : ℝ) * (invDensityVel v (invDiscreteDensity N x t j₁) -
          invDensityVel v (invDiscreteDensity N x t j₀))) /
        (invDiscreteDensity N x t j₀) ^ 2 =
      (N : ℝ) * (discreteDensity N x t j₀) ^ 2 *
        (v (discreteDensity N x t j₀) - v (discreteDensity N x t j₁)) := by
    rw [invDensityVel_apply, invDensityVel_apply,
      ← discreteDensity_eq_one_div_invDiscreteDensity,
      ← discreteDensity_eq_one_div_invDiscreteDensity,
      discreteDensity_eq_one_div_invDiscreteDensity N x t j₀]
    ring
  rw [hfun, hval] at hinv
  exact hinv

/-! ### Global existence, uniqueness, and Grönwall continuous dependence -/

private lemma sum_ge_succ_sub_castSucc {N : ℕ} (g : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (∑ k : Fin N with i.val ≤ k.val, (g k.succ - g k.castSucc)) = g (Fin.last N) - g i := by
  have hgen : ∀ m : ℕ, ∀ hm : m ≤ N,
      (∑ k : Fin N with N - m ≤ k.val, (g k.succ - g k.castSucc)) =
        g (Fin.last N) - g ⟨N - m, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      have hemp : Finset.univ.filter (fun k : Fin N ↦ N - 0 ≤ k.val) = ∅ := by
        ext k
        simp [k.isLt]
      rw [hemp, Finset.sum_empty]
      have hlast : (⟨N - 0, by omega⟩ : Fin (N + 1)) = Fin.last N := by
        ext
        simp [Fin.last]
      rw [hlast, sub_self]
    | succ m ih =>
      intro hm
      let k₀ : Fin N := ⟨N - (m + 1), by omega⟩
      have hset : Finset.univ.filter (fun k : Fin N ↦ N - (m + 1) ≤ k.val) =
          insert k₀ (Finset.univ.filter (fun k : Fin N ↦ N - m ≤ k.val)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hk
          rcases eq_or_lt_of_le hk with heq | hlt
          · exact Or.inl (Fin.ext heq.symm)
          · exact Or.inr (by omega)
        · rintro (rfl | hk)
          · exact le_rfl
          · omega
      have hnotmem : k₀ ∉ Finset.univ.filter (fun k : Fin N ↦ N - m ≤ k.val) := by
        simp [k₀]
        omega
      rw [hset, Finset.sum_insert hnotmem, ih (by omega)]
      have hsucc : k₀.succ = ⟨N - m, by omega⟩ := by
        ext
        dsimp [k₀]
        omega
      have hcast : k₀.castSucc = ⟨N - (m + 1), by omega⟩ := rfl
      rw [hsucc, hcast]
      ring
  have hi : N - (N - i.val) = i.val := by omega
  have hfin : (⟨N - (N - i.val), by omega⟩ : Fin (N + 1)) = i := Fin.ext hi
  simpa [hi, hfin] using hgen (N - i.val) (by omega)

private def invVelField (v : ℝ → ℝ) (N : ℕ) (y : Fin N → ℝ) (j : Fin N) : ℝ :=
  if h : j.val + 1 < N then
    (N : ℝ) * (invDensityVel v (max 1 (y ⟨j.val + 1, h⟩)) - invDensityVel v (max 1 (y j)))
  else
    (N : ℝ) * (vmax v - invDensityVel v (max 1 (y j)))

private lemma lipschitzWith_invVelField {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L) (N : ℕ) :
    LipschitzWith (2 * (N : ℝ≥0) * L) (invVelField v N) := by
  have hmax : LipschitzWith 1 (fun r : ℝ ↦ max (1 : ℝ) r) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simpa [NNReal.coe_one, one_mul, Real.dist_eq, max_comm] using abs_max_sub_max_le_abs a b 1
  have hV : LipschitzWith L (fun r : ℝ ↦ invDensityVel v (max 1 r)) := by
    have hcomp : LipschitzOnWith (L * 1) (fun r : ℝ ↦ invDensityVel v (max 1 r)) univ :=
      hv.lipschitzOnWith_invDensityVel.comp hmax.lipschitzOnWith fun r _ ↦ le_max_left 1 r
    simpa [lipschitzOnWith_univ] using hcomp
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro j
  have hd : ∀ k : Fin N,
      dist (invDensityVel v (max 1 (y₁ k))) (invDensityVel v (max 1 (y₂ k))) ≤
        (L : ℝ) * dist y₁ y₂ := fun k ↦
    (hV.dist_le_mul (y₁ k) (y₂ k)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist y₁ y₂ k) L.coe_nonneg)
  dsimp [invVelField]
  split_ifs with h
  · rw [Real.dist_eq]
    have h1 := hd ⟨j.val + 1, h⟩
    have h2 := hd j
    rw [Real.dist_eq] at h1 h2
    have htri : |(N : ℝ) * (invDensityVel v (max 1 (y₁ ⟨j.val + 1, h⟩)) -
          invDensityVel v (max 1 (y₁ j))) -
        (N : ℝ) * (invDensityVel v (max 1 (y₂ ⟨j.val + 1, h⟩)) -
          invDensityVel v (max 1 (y₂ j)))| ≤
        (N : ℝ) * (|invDensityVel v (max 1 (y₁ ⟨j.val + 1, h⟩)) -
            invDensityVel v (max 1 (y₂ ⟨j.val + 1, h⟩))| +
          |invDensityVel v (max 1 (y₁ j)) - invDensityVel v (max 1 (y₂ j))|) := by
      have : (N : ℝ) * (invDensityVel v (max 1 (y₁ ⟨j.val + 1, h⟩)) -
            invDensityVel v (max 1 (y₁ j))) -
          (N : ℝ) * (invDensityVel v (max 1 (y₂ ⟨j.val + 1, h⟩)) -
            invDensityVel v (max 1 (y₂ j))) =
          (N : ℝ) * ((invDensityVel v (max 1 (y₁ ⟨j.val + 1, h⟩)) -
              invDensityVel v (max 1 (y₂ ⟨j.val + 1, h⟩))) -
            (invDensityVel v (max 1 (y₁ j)) - invDensityVel v (max 1 (y₂ j)))) := by ring
      rw [this, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg N)
    calc
      _ ≤ (N : ℝ) * ((L : ℝ) * dist y₁ y₂ + (L : ℝ) * dist y₁ y₂) :=
        htri.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg N))
      _ = ↑(2 * (N : ℝ≥0) * L) * dist y₁ y₂ := by
        push_cast
        ring
  · rw [Real.dist_eq]
    have h2 := hd j
    rw [Real.dist_eq] at h2
    have htri : |(N : ℝ) * (vmax v - invDensityVel v (max 1 (y₁ j))) -
        (N : ℝ) * (vmax v - invDensityVel v (max 1 (y₂ j)))| =
        (N : ℝ) * |invDensityVel v (max 1 (y₁ j)) - invDensityVel v (max 1 (y₂ j))| := by
      have : (N : ℝ) * (vmax v - invDensityVel v (max 1 (y₁ j))) -
          (N : ℝ) * (vmax v - invDensityVel v (max 1 (y₂ j))) =
          -(N : ℝ) * (invDensityVel v (max 1 (y₁ j)) - invDensityVel v (max 1 (y₂ j))) := by ring
      rw [this, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg N)]
    calc
      _ ≤ (N : ℝ) * ((L : ℝ) * dist y₁ y₂) :=
        htri.le.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg N))
      _ ≤ ↑(2 * (N : ℝ≥0) * L) * dist y₁ y₂ := by
        push_cast
        have hdist : 0 ≤ dist y₁ y₂ := dist_nonneg
        have hNL : 0 ≤ (N : ℝ) * (L : ℝ) := by positivity
        nlinarith

/-- Global existence on $[0, +\infty)$ of an admissible $(N + 1)$-vehicle Follow-the-Leader
solution for any initial vehicle configuration satisfying `IsInitialVehicleConfig` under
`IsVelocityV1`. -/
theorem exists_isFtLSolution {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} (hN : 0 < N) {xBar : Fin (N + 1) → ℝ} (hxBar : IsInitialVehicleConfig N xBar) :
    ∃ x : ℝ → Fin (N + 1) → ℝ, IsFtLSolution v N xBar x := by
  let yBar : Fin N → ℝ := fun j ↦ (xBar j.succ - xBar j.castSucc) / ((1 : ℝ) / N)
  have hN_pos : (0 : ℝ) < (1 : ℝ) / N := by positivity
  have hyBar_ge : ∀ j : Fin N, 1 ≤ yBar j := fun j ↦
    (one_le_div hN_pos).mpr ((isInitialVehicleConfig_iff N xBar).mp hxBar j)
  let hLip := lipschitzWith_invVelField hv N
  let y : ℝ → Fin N → ℝ := ODE.globalSolution (invVelField v N) hLip yBar
  have hy_zero : y 0 = yBar := ODE.globalSolution_zero (invVelField v N) hLip yBar
  have hy_deriv : ∀ t : ℝ, ∀ j : Fin N, HasDerivAt (fun s ↦ y s j) (invVelField v N (y t) j) t :=
    fun t j ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
        t (ODE.hasDerivAt_globalSolution (invVelField v N) hLip yBar t)
  have hy_ge_one : ∀ t ≥ 0, ∀ j : Fin N, 1 ≤ y t j := by
    intro t ht j
    suffices hle : ∀ δ > 0, 1 - y t j ≤ δ by
      have hle' : 1 ≤ y t j :=
        le_of_forall_pos_le_add fun δ hδ ↦ by linarith [hle δ hδ]
      exact hle'
    intro δ hδ
    let ε : ℝ := δ / (1 + t)
    have hε : 0 < ε := div_pos hδ (by linarith)
    have hbound := image_le_of_deriv_right_lt_deriv_boundary
      (f := fun s ↦ 1 - y s j) (f' := fun s ↦ -invVelField v N (y s) j)
      (B := fun s ↦ ε * (1 + s)) (B' := fun _ ↦ ε)
      (continuousOn_const.sub fun s _ ↦ (hy_deriv s j).continuousAt.continuousWithinAt)
      (fun s _ ↦
        ((hasDerivAt_const s (1 : ℝ)).sub (hy_deriv s j)).hasDerivWithinAt.congr_deriv
          (zero_sub _))
      (by
        have hy0 : 1 ≤ y 0 j := by simpa [hy_zero] using hyBar_ge j
        linarith)
      (fun s ↦ by simpa using ((hasDerivAt_id s).const_add (1 : ℝ)).const_mul ε)
      (fun s hs heq ↦ by
        have hpos_rhs : 0 < ε * (1 + s) := mul_pos hε (by linarith [hs.1])
        have hlt1 : y s j < 1 := by linarith
        have hmax_eq : max 1 (y s j) = 1 := max_eq_left hlt1.le
        have hF_nonneg : 0 ≤ invVelField v N (y s) j := by
          dsimp [invVelField]
          split_ifs with h
          · rw [hmax_eq, hv.invDensityVel_one, sub_zero]
            exact mul_nonneg (Nat.cast_nonneg N)
              (hv.invDensityVel_bounds (le_max_left 1 _)).1
          · exact mul_nonneg (Nat.cast_nonneg N)
              (sub_nonneg.mpr (hv.invDensityVel_bounds (le_max_left 1 _)).2)
        linarith)
      ⟨ht, le_rfl⟩
    calc
      1 - y t j ≤ ε * (1 + t) := hbound
      _ = δ := div_mul_cancel₀ δ (by linarith)
  let x : ℝ → Fin (N + 1) → ℝ := fun t i ↦
    xBar (Fin.last N) + t * v 0 - ∑ k : Fin N with i.val ≤ k.val, ((1 : ℝ) / N) * y t k
  have hx_gap : ∀ t : ℝ, ∀ j : Fin N, x t j.succ - x t j.castSucc = ((1 : ℝ) / N) * y t j := by
    intro t j
    have hset : Finset.univ.filter (fun k : Fin N ↦ j.val ≤ k.val) =
        insert j (Finset.univ.filter (fun k : Fin N ↦ j.val + 1 ≤ k.val)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hk
        rcases eq_or_lt_of_le hk with heq | hlt
        · exact Or.inl (Fin.ext heq.symm)
        · exact Or.inr hlt
      · rintro (rfl | hk)
        · exact le_rfl
        · omega
    have hnotmem : j ∉ Finset.univ.filter (fun k : Fin N ↦ j.val + 1 ≤ k.val) := by
      simp
    dsimp [x]
    rw [hset, Finset.sum_insert hnotmem]
    ring
  refine ⟨x, ?_⟩
  rw [isFtLSolution_iff]
  refine ⟨hN, hxBar, ?_, ?_, ?_, ?_⟩
  · intro i
    have hsum : (∑ k : Fin N with i.val ≤ k.val, ((1 : ℝ) / N) * y 0 k) =
        xBar (Fin.last N) - xBar i := by
      rw [hy_zero, ← sum_ge_succ_sub_castSucc xBar i]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [yBar]
      exact mul_div_cancel₀ _ hN_pos.ne'
    dsimp [x]
    rw [zero_mul, add_zero, hsum]
    ring
  · intro t ht j
    rw [hx_gap t j]
    exact le_mul_of_one_le_right hN_pos.le (hy_ge_one t ht j)
  · intro t _
    have hemp : Finset.univ.filter (fun k : Fin N ↦ (Fin.last N).val ≤ k.val) = ∅ := by
      ext k
      simp [Fin.last, k.isLt]
    have hfun : (fun s ↦ x s (Fin.last N)) = fun s ↦ xBar (Fin.last N) + s * v 0 := by
      ext s
      dsimp only [x]
      rw [hemp, Finset.sum_empty, sub_zero]
    rw [hfun]
    simpa using (((hasDerivAt_id t).mul_const (v 0)).const_add (xBar (Fin.last N))).hasDerivWithinAt
  · intro t ht j
    let w : Fin (N + 1) → ℝ := fun i ↦
      if hi : i.val < N then invDensityVel v (max 1 (y t ⟨i.val, hi⟩)) else v 0
    have hw_diff : ∀ k : Fin N, ((1 : ℝ) / N) * invVelField v N (y t) k =
        w k.succ - w k.castSucc := by
      intro k
      have hcast : w k.castSucc = invDensityVel v (max 1 (y t k)) := by
        simp [w, k.isLt]
      dsimp [invVelField]
      split_ifs with h
      · have hsucc : w k.succ = invDensityVel v (max 1 (y t ⟨k.val + 1, h⟩)) := by
          simp [w, h]
        rw [hcast, hsucc, ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
      · have hsucc : w k.succ = v 0 := by
          simp [w, h]
        rw [hcast, hsucc, vmax_apply, ← mul_assoc,
          one_div_mul_cancel (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
    have hsum_deriv : HasDerivAt
        (fun s ↦ ∑ k : Fin N with j.castSucc.val ≤ k.val, ((1 : ℝ) / N) * y s k)
        (∑ k : Fin N with j.castSucc.val ≤ k.val, ((1 : ℝ) / N) * invVelField v N (y t) k) t :=
      HasDerivAt.fun_sum fun k _ ↦ (hy_deriv t k).const_mul ((1 : ℝ) / N)
    have hhead : HasDerivAt (fun s ↦ xBar (Fin.last N) + s * v 0) (v 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (v 0)).const_add (xBar (Fin.last N))
    have hxd : HasDerivAt (fun s ↦ x s j.castSucc)
        (v 0 - ∑ k : Fin N with j.castSucc.val ≤ k.val,
          ((1 : ℝ) / N) * invVelField v N (y t) k) t :=
      hhead.sub hsum_deriv
    have htele : (∑ k : Fin N with j.castSucc.val ≤ k.val,
          ((1 : ℝ) / N) * invVelField v N (y t) k) =
        v 0 - v (((1 : ℝ) / N) / (x t j.succ - x t j.castSucc)) := by
      calc
        _ = ∑ k : Fin N with j.castSucc.val ≤ k.val, (w k.succ - w k.castSucc) :=
          Finset.sum_congr rfl fun k _ ↦ hw_diff k
        _ = w (Fin.last N) - w j.castSucc := sum_ge_succ_sub_castSucc w j.castSucc
        _ = v 0 - invDensityVel v (max 1 (y t j)) := by
          simp [w, j.isLt]
        _ = v 0 - v (((1 : ℝ) / N) / (x t j.succ - x t j.castSucc)) := by
          rw [max_eq_right (hy_ge_one t ht j), invDensityVel_apply, hx_gap t j,
            div_mul_eq_div_div, div_self hN_pos.ne']
    rw [htele, sub_sub_cancel] at hxd
    exact hxd.hasDerivWithinAt

private lemma hasDerivWithinAt_invVelField_Ici_zero {v : ℝ → ℝ} {N : ℕ}
    {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    HasDerivWithinAt (fun s ↦ invDiscreteDensity N x s j)
      (invVelField v N (invDiscreteDensity N x t) j) (Ici 0) t := by
  dsimp [invVelField]
  split_ifs with h
  · let j' : Fin (N - 1) := ⟨j.val, by omega⟩
    have hj0 : (⟨j'.val, by omega⟩ : Fin N) = j := Fin.ext rfl
    have hj1 : (⟨j'.val + 1, by omega⟩ : Fin N) = ⟨j.val + 1, h⟩ := Fin.ext rfl
    have hd := hx.hasDerivWithinAt_invDiscreteDensity_castSucc ht j'
    rw [hj0, hj1] at hd
    rwa [max_eq_right (hx.one_le_invDiscreteDensity ht ⟨j.val + 1, h⟩),
      max_eq_right (hx.one_le_invDiscreteDensity ht j)]
  · have hjLast : (⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩ : Fin N) = j := by
      have hj_lt := j.isLt
      ext
      change N - 1 = j.val
      omega
    have hd := hx.hasDerivWithinAt_invDiscreteDensity_last ht
    rw [hjLast] at hd
    rwa [max_eq_right (hx.one_le_invDiscreteDensity ht j)]

private lemma hasDerivWithinAt_invVelField {v : ℝ → ℝ} {N : ℕ} {xBar : Fin (N + 1) → ℝ}
    {x : ℝ → Fin (N + 1) → ℝ} (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (invDiscreteDensity N x)
      (invVelField v N (invDiscreteDensity N x t)) (Ici t) t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_pi']
  intro j
  have hd := ((hasDerivWithinAt_invVelField_Ici_zero hx ht j).mono
    (Ici_subset_Ici.mpr ht)).hasFDerivWithinAt
  convert hd using 2
  ext
  simp

private lemma dist_invDiscreteDensity_le_gronwallBound {v v₂ : ℝ → ℝ} {L : ℝ≥0}
    (hv : IsVelocityV1 v L) {N : ℕ} {xBar xBar₂ : Fin (N + 1) → ℝ}
    {x x₂ : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (hx₂ : IsFtLSolution v₂ N xBar₂ x₂)
    {εv : ℝ} (hεv : ∀ ρ ∈ Icc (0 : ℝ) 1, |v₂ ρ - v ρ| ≤ εv)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (invDiscreteDensity N x t) (invDiscreteDensity N x₂ t) ≤
      gronwallBound (dist (invDiscreteDensity N x 0) (invDiscreteDensity N x₂ 0))
        (2 * (N : ℝ≥0) * L) (2 * (N : ℝ) * εv) t := by
  have hεv_nonneg : 0 ≤ εv := (abs_nonneg _).trans (hεv 0 ⟨le_rfl, zero_le_one⟩)
  have hy_cont : ∀ {w : ℝ → ℝ} {xb : Fin (N + 1) → ℝ} {z : ℝ → Fin (N + 1) → ℝ},
      IsFtLSolution w N xb z → ContinuousOn (invDiscreteDensity N z) (Icc 0 t) := by
    intro w xb z hz
    refine continuousOn_pi.mpr fun j ↦ ?_
    simp_rw [invDiscreteDensity_apply]
    exact (((hz.continuousOn_coord j.succ).sub (hz.continuousOn_coord j.castSucc)).div_const
      ((1 : ℝ) / N)).mono Icc_subset_Ici_self
  have hg_bound : ∀ s ∈ Ico 0 t,
      dist (invVelField v₂ N (invDiscreteDensity N x₂ s))
        (invVelField v N (invDiscreteDensity N x₂ s)) ≤ 2 * (N : ℝ) * εv := by
    intro s hs
    rw [dist_pi_le_iff (by positivity)]
    intro j
    have hV_diff : ∀ k : Fin N,
        |invDensityVel v₂ (max 1 (invDiscreteDensity N x₂ s k)) -
          invDensityVel v (max 1 (invDiscreteDensity N x₂ s k))| ≤ εv := by
      intro k
      rw [max_eq_right (hx₂.one_le_invDiscreteDensity hs.1 k), invDensityVel_apply,
        invDensityVel_apply, ← discreteDensity_eq_one_div_invDiscreteDensity]
      exact hεv _ (Ioc_subset_Icc_self (hx₂.discreteDensity_mem_Ioc hs.1 k))
    dsimp [invVelField]
    split_ifs with h
    · rw [Real.dist_eq]
      have h1 := hV_diff ⟨j.val + 1, h⟩
      have h2 := hV_diff j
      have hrew : (N : ℝ) * (invDensityVel v₂ (max 1 (invDiscreteDensity N x₂ s ⟨j.val + 1, h⟩)) -
            invDensityVel v₂ (max 1 (invDiscreteDensity N x₂ s j))) -
          (N : ℝ) * (invDensityVel v (max 1 (invDiscreteDensity N x₂ s ⟨j.val + 1, h⟩)) -
            invDensityVel v (max 1 (invDiscreteDensity N x₂ s j))) =
          (N : ℝ) * ((invDensityVel v₂ (max 1 (invDiscreteDensity N x₂ s ⟨j.val + 1, h⟩)) -
              invDensityVel v (max 1 (invDiscreteDensity N x₂ s ⟨j.val + 1, h⟩))) -
            (invDensityVel v₂ (max 1 (invDiscreteDensity N x₂ s j)) -
              invDensityVel v (max 1 (invDiscreteDensity N x₂ s j)))) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      calc
        _ ≤ (N : ℝ) * (εv + εv) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h1 h2)) (Nat.cast_nonneg N)
        _ = 2 * (N : ℝ) * εv := by ring
    · rw [Real.dist_eq]
      have h0 : |vmax v₂ - vmax v| ≤ εv := by
        rw [vmax_apply, vmax_apply]
        exact hεv 0 ⟨le_rfl, zero_le_one⟩
      have h2 := hV_diff j
      have hrew : (N : ℝ) * (vmax v₂ - invDensityVel v₂ (max 1 (invDiscreteDensity N x₂ s j))) -
          (N : ℝ) * (vmax v - invDensityVel v (max 1 (invDiscreteDensity N x₂ s j))) =
          (N : ℝ) * ((vmax v₂ - vmax v) -
            (invDensityVel v₂ (max 1 (invDiscreteDensity N x₂ s j)) -
              invDensityVel v (max 1 (invDiscreteDensity N x₂ s j)))) := by ring
      rw [hrew, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      calc
        _ ≤ (N : ℝ) * (εv + εv) :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add h0 h2)) (Nat.cast_nonneg N)
        _ = 2 * (N : ℝ) * εv := by ring
  have hgron := dist_le_of_approx_trajectories_ODE
    (v := fun _ ↦ invVelField v N)
    (fun _ ↦ lipschitzWith_invVelField hv N)
    (hy_cont hx) (fun s hs ↦ hasDerivWithinAt_invVelField hx hs.1)
    (εf := 0) (fun s _ ↦ by rw [dist_self])
    (hy_cont hx₂) (fun s hs ↦ hasDerivWithinAt_invVelField hx₂ hs.1)
    hg_bound le_rfl t ⟨ht, le_rfl⟩
  simpa [zero_add, sub_zero] using hgron

/-- Uniqueness on $[0, +\infty)$ of the $(N + 1)$-vehicle Follow-the-Leader trajectory under
`IsVelocityV1`. -/
theorem isFtLSolution_unique_on_Ici {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x₁ x₂ : ℝ → Fin (N + 1) → ℝ}
    (hx₁ : IsFtLSolution v N xBar x₁) (hx₂ : IsFtLSolution v N xBar x₂)
    {t : ℝ} (ht : 0 ≤ t) :
    x₁ t = x₂ t := by
  have hy0 : invDiscreteDensity N x₁ 0 = invDiscreteDensity N x₂ 0 := by
    ext j
    simp [invDiscreteDensity_apply, hx₁.init, hx₂.init]
  have hdist := dist_invDiscreteDensity_le_gronwallBound hv hx₁ hx₂
    (εv := 0) (fun _ _ ↦ by simp) ht
  rw [hy0, dist_self, mul_zero, gronwallBound_ε0_δ0] at hdist
  have hyeq : invDiscreteDensity N x₁ t = invDiscreteDensity N x₂ t :=
    dist_le_zero.mp hdist
  ext i
  have hN_ne : ((1 : ℝ) / N) ≠ 0 := by
    have := hx₁.pos
    positivity
  have hgap_eq : ∀ k : Fin N, x₁ t k.succ - x₁ t k.castSucc = x₂ t k.succ - x₂ t k.castSucc := by
    intro k
    have hk := congr_fun hyeq k
    rw [invDiscreteDensity_apply, invDiscreteDensity_apply, div_left_inj₀ hN_ne] at hk
    exact hk
  have h1 := sum_ge_succ_sub_castSucc (x₁ t) i
  have h2 := sum_ge_succ_sub_castSucc (x₂ t) i
  have hsum_eq : (∑ k : Fin N with i.val ≤ k.val, (x₁ t k.succ - x₁ t k.castSucc)) =
      ∑ k : Fin N with i.val ≤ k.val, (x₂ t k.succ - x₂ t k.castSucc) :=
    Finset.sum_congr rfl fun k _ ↦ hgap_eq k
  have hlast : x₁ t (Fin.last N) = x₂ t (Fin.last N) := by
    rw [hx₁.last_eq ht, hx₂.last_eq ht]
  linarith

/-! ### Discrete minimum and maximum principles (Remark 2.4) -/

/-- Discrete minimum principle for the inverse discrete density: under `IsVelocityV1`, any lower
bound $m \le y_k^N(0)$ holding across all initial gaps persists for all $t \ge 0$ and all
$j \in \{0, \dots, N - 1\}$. -/
theorem invDiscreteDensity_ge_min_init {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t)
    {m : ℝ} (hm : ∀ k : Fin N, m ≤ invDiscreteDensity N x 0 k) (j : Fin N) :
    m ≤ invDiscreteDensity N x t j := by
  have hN : 0 < N := hx.pos
  have hback : ∀ d : ℕ, ∀ hd : d < N, ∀ s ≥ 0,
      m ≤ invDiscreteDensity N x s ⟨N - 1 - d, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro _ s hs
      let jLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      have hj_eq : (⟨N - 1 - 0, by omega⟩ : Fin N) = jLast := Fin.ext (by simp [jLast])
      rw [hj_eq]
      have hcont : ContinuousOn (fun u ↦ invDiscreteDensity N x 0 jLast -
          invDiscreteDensity N x u jLast) (Icc 0 s) := by
        simp_rw [invDiscreteDensity_apply]
        refine continuousOn_const.sub ?_
        exact (((hx.continuousOn_coord jLast.succ).sub
          (hx.continuousOn_coord jLast.castSucc)).div_const ((1 : ℝ) / N)).mono Icc_subset_Ici_self
      have hmono := image_le_of_deriv_right_le_deriv_boundary
        (f := fun u ↦ invDiscreteDensity N x 0 jLast - invDiscreteDensity N x u jLast)
        (f' := fun u ↦ -((N : ℝ) *
          (vmax v - invDensityVel v (invDiscreteDensity N x u jLast))))
        (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
        hcont
        (fun u hu ↦ ((hasDerivWithinAt_const u (Ici u) _).sub
          ((hx.hasDerivWithinAt_invDiscreteDensity_last hu.1).mono
            (Ici_subset_Ici.mpr hu.1))).congr_deriv (by ring))
        (by simp) continuousOn_const (fun u _ ↦ hasDerivWithinAt_const u (Ici u) 0)
        (fun u hu ↦ by
          have hb := (hv.invDensityVel_bounds (hx.one_le_invDiscreteDensity hu.1 jLast)).2
          have hnonneg : 0 ≤ (N : ℝ) *
              (vmax v - invDensityVel v (invDiscreteDensity N x u jLast)) :=
            mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hb)
          linarith)
        ⟨hs, le_rfl⟩
      linarith [hm jLast]
    | succ d ih =>
      intro hd s hs
      let j' : Fin (N - 1) := ⟨N - 1 - (d + 1), by omega⟩
      let j₀ : Fin N := ⟨j'.val, by omega⟩
      let j₁ : Fin N := ⟨j'.val + 1, by omega⟩
      have hj₁_eq : j₁ = ⟨N - 1 - d, by omega⟩ := by
        ext
        dsimp [j₁, j']
        omega
      suffices hle : ∀ ε > 0, m - invDiscreteDensity N x s j₀ ≤ ε by
        have hm_le : m ≤ invDiscreteDensity N x s j₀ :=
          le_of_forall_pos_le_add fun ε hε ↦ by linarith [hle ε hε]
        exact hm_le
      intro ε hε
      have hcont : ContinuousOn (fun u ↦ m - invDiscreteDensity N x u j₀) (Icc 0 s) := by
        simp_rw [invDiscreteDensity_apply]
        refine continuousOn_const.sub ?_
        exact (((hx.continuousOn_coord j₀.succ).sub
          (hx.continuousOn_coord j₀.castSucc)).div_const ((1 : ℝ) / N)).mono Icc_subset_Ici_self
      exact image_le_of_deriv_right_lt_deriv_boundary
        (f := fun u ↦ m - invDiscreteDensity N x u j₀)
        (f' := fun u ↦ -((N : ℝ) *
          (invDensityVel v (invDiscreteDensity N x u j₁) -
            invDensityVel v (invDiscreteDensity N x u j₀))))
        (B := fun _ ↦ ε) (B' := fun _ ↦ 0)
        hcont
        (fun u hu ↦ ((hasDerivWithinAt_const u (Ici u) m).sub
          ((hx.hasDerivWithinAt_invDiscreteDensity_castSucc hu.1 j').mono
            (Ici_subset_Ici.mpr hu.1))).congr_deriv (by ring))
        (by linarith [hm j₀])
        (fun u ↦ hasDerivAt_const u ε)
        (fun u hu heq ↦ by
          have hy₁_ge : m ≤ invDiscreteDensity N x u j₁ := by
            rw [hj₁_eq]
            exact ih (by omega) u hu.1
          have hlt : invDiscreteDensity N x u j₀ < invDiscreteDensity N x u j₁ := by linarith
          have hy₀_mem : invDiscreteDensity N x u j₀ ∈ Ici (1 : ℝ) :=
            hx.one_le_invDiscreteDensity hu.1 j₀
          have hy₁_mem : invDiscreteDensity N x u j₁ ∈ Ici (1 : ℝ) :=
            hy₀_mem.trans hlt.le
          have hVlt := hv.strictMonoOn_invDensityVel hy₀_mem hy₁_mem hlt
          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          nlinarith)
        ⟨hs, le_rfl⟩
  have hj : (⟨N - 1 - (N - 1 - j.val), by omega⟩ : Fin N) = j := by
    ext
    have hle : j.val ≤ N - 1 := Nat.le_pred_of_lt j.isLt
    exact Nat.sub_sub_self hle
  simpa [hj] using hback (N - 1 - j.val) (by omega) t ht

/-- `Finset.inf'` formulation of the discrete minimum principle for `invDiscreteDensity`. -/
theorem inf'_invDiscreteDensity_ge_init {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hx.pos⟩, Finset.mem_univ _⟩
    1 ≤ Finset.univ.inf' hne (invDiscreteDensity N x 0) ∧
      Finset.univ.inf' hne (invDiscreteDensity N x 0) ≤
        Finset.univ.inf' hne (invDiscreteDensity N x t) := by
  intro hne
  refine ⟨?_, ?_⟩
  · rw [Finset.le_inf'_iff]
    intro k _
    exact hx.one_le_invDiscreteDensity le_rfl k
  · rw [Finset.le_inf'_iff]
    intro j _
    exact invDiscreteDensity_ge_min_init hv hx ht
      (fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)) j

/-- Discrete minimum principle for inter-vehicle gaps: under `IsVelocityV1`, any lower bound
$m \le \bar{x}_{k+1} - \bar{x}_k$ holding for all $k$ persists as
$m \le x_{j+1}(t) - x_j(t)$ for all $t \ge 0$ and all $j$. -/
theorem gap_ge_min_init {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t)
    {m : ℝ} (hm : ∀ k : Fin N, m ≤ xBar k.succ - xBar k.castSucc) (j : Fin N) :
    m ≤ x t j.succ - x t j.castSucc := by
  have hN : (0 : ℝ) < (1 : ℝ) / N := by
    have := hx.pos
    positivity
  have hy := invDiscreteDensity_ge_min_init hv hx ht (m := m / ((1 : ℝ) / N))
    (fun k ↦ by
      rw [invDiscreteDensity_apply, hx.init, hx.init]
      exact div_le_div_of_nonneg_right (hm k) hN.le) j
  rw [invDiscreteDensity_apply, div_le_div_iff_of_pos_right hN] at hy
  exact hy

/-- `Finset.inf'` formulation of the discrete minimum principle for inter-vehicle gaps. -/
theorem inf'_gap_ge_init {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hx.pos⟩, Finset.mem_univ _⟩
    (1 : ℝ) / N ≤ Finset.univ.inf' hne (fun k : Fin N ↦ xBar k.succ - xBar k.castSucc) ∧
      Finset.univ.inf' hne (fun k : Fin N ↦ xBar k.succ - xBar k.castSucc) ≤
        Finset.univ.inf' hne (fun j : Fin N ↦ x t j.succ - x t j.castSucc) := by
  intro hne
  refine ⟨?_, ?_⟩
  · rw [Finset.le_inf'_iff]
    intro k _
    exact (isInitialVehicleConfig_iff N xBar).mp hx.initialConfig k
  · rw [Finset.le_inf'_iff]
    intro j _
    exact gap_ge_min_init hv hx ht
      (fun k ↦ Finset.inf'_le (f := fun k : Fin N ↦ xBar k.succ - xBar k.castSucc)
        (Finset.mem_univ k)) j

/-- Total platoon span bound $x_N(t) - x_0(t) \le \bar{x}_N - \bar{x}_0 + t v_{\max}$ for $t \ge 0$
under `IsVelocityV1`. -/
theorem IsFtLSolution.span_le_init_add_mul_vmax {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    x t (Fin.last N) - x t 0 ≤ xBar (Fin.last N) - xBar 0 + t * vmax v := by
  have h0 : xBar 0 ≤ x t 0 := by
    rw [← hx.init 0]
    exact (hx.coord_mono_and_lipschitz hv le_rfl ht 0).1
  linarith [hx.last_eq ht]

/-- Upper bound $x_{j+1}(t) - x_j(t) \le \bar{x}_N - \bar{x}_0 + t v_{\max}$ on every inter-vehicle
gap for $t \ge 0$ under `IsVelocityV1`. -/
theorem gap_le_span_add_mul_vmax {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) (j : Fin N) :
    x t j.succ - x t j.castSucc ≤ xBar (Fin.last N) - xBar 0 + t * vmax v := by
  have hmono := (hx.strictMono ht).monotone
  have h0 : x t 0 ≤ x t j.castSucc := hmono (Fin.zero_le j.castSucc)
  have hN : x t j.succ ≤ x t (Fin.last N) := hmono (Fin.le_last j.succ)
  linarith [hx.span_le_init_add_mul_vmax hv ht]

/-- Discrete maximum principle for the discrete density: under `IsVelocityV1`, any upper bound
$\rho_k^N(0) \le M$ holding across all initial gaps persists for all $t \ge 0$ and all
$j \in \{0, \dots, N - 1\}$. -/
theorem discreteDensity_le_max_init {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t)
    {M : ℝ} (hM : ∀ k : Fin N, discreteDensity N x 0 k ≤ M) (j : Fin N) :
    discreteDensity N x t j ≤ M := by
  have hM_pos : 0 < M := (hx.discreteDensity_mem_Ioc le_rfl j).1.trans_le (hM j)
  have hy := invDiscreteDensity_ge_min_init hv hx ht (m := 1 / M)
    (fun k ↦ by
      rw [invDiscreteDensity_eq_one_div_discreteDensity]
      exact one_div_le_one_div_of_le (hx.discreteDensity_mem_Ioc le_rfl k).1 (hM k)) j
  rw [invDiscreteDensity_eq_one_div_discreteDensity] at hy
  exact (one_div_le_one_div hM_pos (hx.discreteDensity_mem_Ioc ht j).1).mp hy

/-- `Finset.sup'` formulation of the discrete maximum principle for `discreteDensity`. -/
theorem sup'_discreteDensity_le_init {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) {t : ℝ} (ht : 0 ≤ t) :
    let hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hx.pos⟩, Finset.mem_univ _⟩
    Finset.univ.sup' hne (discreteDensity N x t) ≤
        Finset.univ.sup' hne (discreteDensity N x 0) ∧
      Finset.univ.sup' hne (discreteDensity N x 0) ≤ 1 := by
  intro hne
  refine ⟨?_, ?_⟩
  · rw [Finset.sup'_le_iff]
    intro j _
    exact discreteDensity_le_max_init hv hx ht
      (fun k ↦ Finset.le_sup' _ (Finset.mem_univ k)) j
  · rw [Finset.sup'_le_iff]
    intro k _
    exact (hx.discreteDensity_mem_Ioc le_rfl k).2

/-! ### Proposition 2.5: inverse-density contraction and discrete density stability -/

private lemma sum_abs_le_of_sum_sign_mul_deriv_nonpos {ι : Type*} [Fintype ι]
    {f f' : ι → ℝ → ℝ} {K : ℝ≥0} {t : ℝ} (ht : 0 ≤ t)
    (hlip : ∀ i, LipschitzOnWith K (f i) (Icc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, ∀ i, HasDerivAt (f i) (f' i s) s)
    (hsum : ∀ s ∈ Ioo 0 t, ∑ i : ι, Real.sign (f i s) * f' i s ≤ 0) :
    ∑ i : ι, |f i t| ≤ ∑ i : ι, |f i 0| := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · exact le_rfl
  have hlip_abs : LipschitzWith 1 (fun r : ℝ ↦ |r|) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simpa [NNReal.coe_one, one_mul, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub a b
  have hac_abs : ∀ i : ι, AbsolutelyContinuousOnInterval (fun s ↦ |f i s|) 0 t := by
    intro i
    have hac_i : AbsolutelyContinuousOnInterval (f i) 0 t := by
      have hlip_u : LipschitzOnWith K (f i) (uIcc 0 t) := by
        rw [uIcc_of_le ht_pos.le]
        exact hlip i
      exact hlip_u.absolutelyContinuousOnInterval
    exact hlip_abs.comp_absolutelyContinuousOnInterval hac_i
  have hftc : (∑ i : ι, |f i t|) - ∑ i : ι, |f i 0| =
      ∫ s in (0 : ℝ)..t, ∑ i : ι, deriv (fun u ↦ |f i u|) s := by
    rw [← Finset.sum_sub_distrib,
      intervalIntegral.integral_finsetSum fun i _ ↦ (hac_abs i).intervalIntegrable_deriv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact ((hac_abs i).integral_deriv_eq_sub).symm
  have hae_diff : ∀ᵐ s ∂volume, ∀ i : ι, s ∈ uIcc 0 t →
      DifferentiableAt ℝ (fun u ↦ |f i u|) s :=
    ae_all_iff.mpr fun i ↦ (hac_abs i).ae_differentiableAt
  have hnot_t : ∀ᵐ s ∂volume, s ≠ t := by
    rw [ae_iff]
    simp
  have hae_nonpos : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      ∑ i : ι, deriv (fun u ↦ |f i u|) s ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_diff, hnot_t] with s hdiff hne hs_ioc
    have hs_ioo : s ∈ Ioo 0 t := ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hne⟩
    have hs_u : s ∈ uIcc 0 t := by
      rw [uIcc_of_le ht_pos.le]
      exact Ioo_subset_Icc_self hs_ioo
    have hterm : ∀ i : ι, deriv (fun u ↦ |f i u|) s = Real.sign (f i s) * f' i s := by
      intro i
      have hcont : ContinuousAt (f i) s := (hderiv s hs_ioo i).continuousAt
      rcases lt_trichotomy (f i s) 0 with hneg | hzero | hpos
      · have hev : (fun u ↦ |f i u|) =ᶠ[𝓝 s] fun u ↦ -f i u := by
          filter_upwards [hcont.eventually (gt_mem_nhds hneg)] with u hu
          exact abs_of_neg hu
        have hnegd : deriv (fun u ↦ -f i u) s = -f' i s := (hderiv s hs_ioo i).neg.deriv
        rw [hev.deriv_eq, hnegd, Real.sign_of_neg hneg]
        ring
      · have hmin : IsLocalMin (fun u ↦ |f i u|) s := by
          refine Filter.Eventually.of_forall fun u ↦ ?_
          simp [hzero]
        rw [hmin.deriv_eq_zero, hzero, Real.sign_zero, zero_mul]
      · have hev : (fun u ↦ |f i u|) =ᶠ[𝓝 s] f i := by
          filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with u hu
          exact abs_of_pos hu
        rw [hev.deriv_eq, (hderiv s hs_ioo i).deriv, Real.sign_of_pos hpos, one_mul]
    simp_rw [hterm]
    exact hsum s hs_ioo
  have hint_sum : IntervalIntegrable (fun s ↦ ∑ i : ι, deriv (fun u ↦ |f i u|) s) volume 0 t := by
    convert IntervalIntegrable.sum Finset.univ
      fun i _ ↦ (hac_abs i).intervalIntegrable_deriv using 1
    ext s
    simp [Finset.sum_apply]
  have hint_le : ∫ s in (0 : ℝ)..t, ∑ i : ι, deriv (fun u ↦ |f i u|) s ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht_pos.le]
    exact integral_nonpos_of_ae hae_nonpos
  linarith

private lemma real_sign_mul_le_abs (a b : ℝ) : Real.sign a * b ≤ |b| := by
  rcases lt_trichotomy a 0 with hneg | rfl | hpos
  · rw [Real.sign_of_neg hneg]
    linarith [neg_abs_le b]
  · rw [Real.sign_zero, zero_mul]
    exact abs_nonneg b
  · rw [Real.sign_of_pos hpos, one_mul]
    exact le_abs_self b

private lemma real_sign_sub_mul_sub_eq_abs_of_monotoneOn {g : ℝ → ℝ} {s : Set ℝ}
    (hg : MonotoneOn g s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    Real.sign (a - b) * (g a - g b) = |g a - g b| := by
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [Real.sign_of_neg (sub_neg.mpr hlt), abs_of_nonpos (sub_nonpos.mpr (hg ha hb hlt.le))]
    ring
  · simp
  · rw [Real.sign_of_pos (sub_pos.mpr hgt), one_mul,
      abs_of_nonneg (sub_nonneg.mpr (hg hb ha hgt.le))]

private lemma sum_fin_sub_pred_sub_last {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    (∑ j : Fin (N - 1), (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) -
      u ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = -u ⟨0, hN⟩ := by
  have hgen : ∀ m : ℕ, ∀ hm : m < N,
      (∑ j : Fin m, (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) - u ⟨m, hm⟩ =
        -u ⟨0, hN⟩ := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (by omega)
      have hsum_eq : (∑ i : Fin m,
            (u ⟨(i.castSucc).val + 1, by omega⟩ - u ⟨(i.castSucc).val, by omega⟩)) =
          ∑ j : Fin m, (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩) :=
        Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hsum_eq]
      dsimp [Fin.last]
      linarith
  exact hgen (N - 1) (Nat.sub_lt hN zero_lt_one)

private lemma sum_fin_split_last {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) :
    (∑ j : Fin N, g j) =
      (∑ j : Fin (N - 1), g ⟨j.val, by omega⟩) + g ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
  cases N with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    rfl

private lemma lipschitzOnWith_invDiscreteDensity {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar : Fin (N + 1) → ℝ} {x : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (j : Fin N) :
    LipschitzOnWith ⟨(N : ℝ) * vmax v, mul_nonneg (Nat.cast_nonneg N) hv.vmax_pos.le⟩
      (fun s ↦ invDiscreteDensity N x s j) (Ici 0) := by
  refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Ici 0)
    (f' := fun s ↦ invVelField v N (invDiscreteDensity N x s) j)
    (fun s hs ↦ hasDerivWithinAt_invVelField_Ici_zero hx hs j) (fun s _ ↦ ?_)
  refine NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.norm_eq_abs]
  change |invVelField v N (invDiscreteDensity N x s) j| ≤ (N : ℝ) * vmax v
  dsimp [invVelField]
  split_ifs with h
  · have hb1 := hv.invDensityVel_bounds (le_max_left 1 (invDiscreteDensity N x s ⟨j.val + 1, h⟩))
    have hb0 := hv.invDensityVel_bounds (le_max_left 1 (invDiscreteDensity N x s j))
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    exact mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) (Nat.cast_nonneg N)
  · have hb0 := hv.invDensityVel_bounds (le_max_left 1 (invDiscreteDensity N x s j))
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N), abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N)

/-- $\ell^1$ contraction of the inverse discrete density along two FtL solutions under
`IsVelocityV1`:
$\sum_{j=0}^{N-1} |y_j^N(t) - \tilde{y}_j^N(t)| \le \sum_{j=0}^{N-1} |y_j^N(0) - \tilde{y}_j^N(0)|$
for all $t \ge 0$. -/
theorem sum_abs_invDiscreteDensity_sub_le {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar xTildeBar : Fin (N + 1) → ℝ} {x xTilde : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (hxTilde : IsFtLSolution v N xTildeBar xTilde)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ j : Fin N, |invDiscreteDensity N x t j - invDiscreteDensity N xTilde t j| ≤
      ∑ j : Fin N, |invDiscreteDensity N x 0 j - invDiscreteDensity N xTilde 0 j| := by
  let K₀ : ℝ≥0 := ⟨(N : ℝ) * vmax v, mul_nonneg (Nat.cast_nonneg N) hv.vmax_pos.le⟩
  let f : Fin N → ℝ → ℝ := fun j s ↦ invDiscreteDensity N x s j - invDiscreteDensity N xTilde s j
  let f' : Fin N → ℝ → ℝ := fun j s ↦
    invVelField v N (invDiscreteDensity N x s) j -
      invVelField v N (invDiscreteDensity N xTilde s) j
  refine sum_abs_le_of_sum_sign_mul_deriv_nonpos (f := f) (f' := f') (K := K₀ + K₀) ht ?_ ?_ ?_
  · intro j
    exact ((lipschitzOnWith_invDiscreteDensity hv hx j).mono Icc_subset_Ici_self).sub
      ((lipschitzOnWith_invDiscreteDensity hv hxTilde j).mono Icc_subset_Ici_self)
  · intro s hs j
    exact ((hasDerivWithinAt_invVelField_Ici_zero hx hs.1.le j).hasDerivAt
      (Ici_mem_nhds hs.1)).sub
      ((hasDerivWithinAt_invVelField_Ici_zero hxTilde hs.1.le j).hasDerivAt (Ici_mem_nhds hs.1))
  · intro s hs
    let u : Fin N → ℝ := fun k ↦
      |invDensityVel v (invDiscreteDensity N x s k) -
        invDensityVel v (invDiscreteDensity N xTilde s k)|
    have hu_eq : ∀ k : Fin N,
        Real.sign (f k s) *
          (invDensityVel v (invDiscreteDensity N x s k) -
            invDensityVel v (invDiscreteDensity N xTilde s k)) = u k := fun k ↦
      real_sign_sub_mul_sub_eq_abs_of_monotoneOn hv.monotoneOn_invDensityVel
        (hx.one_le_invDiscreteDensity hs.1.le k) (hxTilde.one_le_invDiscreteDensity hs.1.le k)
    rw [sum_fin_split_last hx.pos]
    have hmid : ∀ j : Fin (N - 1),
        Real.sign (f ⟨j.val, by omega⟩ s) * f' ⟨j.val, by omega⟩ s ≤
          (N : ℝ) * (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩) := by
      intro j
      let j₀ : Fin N := ⟨j.val, by omega⟩
      let j₁ : Fin N := ⟨j.val + 1, by omega⟩
      have hjlt : j₀.val + 1 < N := by dsimp [j₀]; omega
      have hf' : f' j₀ s = (N : ℝ) *
          ((invDensityVel v (invDiscreteDensity N x s j₁) -
              invDensityVel v (invDiscreteDensity N xTilde s j₁)) -
            (invDensityVel v (invDiscreteDensity N x s j₀) -
              invDensityVel v (invDiscreteDensity N xTilde s j₀))) := by
        dsimp [f', invVelField]
        split_ifs
        have h1 : (⟨j₀.val + 1, ‹_›⟩ : Fin N) = j₁ := rfl
        rw [h1, max_eq_right (hx.one_le_invDiscreteDensity hs.1.le j₁),
          max_eq_right (hx.one_le_invDiscreteDensity hs.1.le j₀),
          max_eq_right (hxTilde.one_le_invDiscreteDensity hs.1.le j₁),
          max_eq_right (hxTilde.one_le_invDiscreteDensity hs.1.le j₀)]
        ring
      rw [show (⟨j.val, by omega⟩ : Fin N) = j₀ from rfl, hf']
      have h1 : Real.sign (f j₀ s) *
          (invDensityVel v (invDiscreteDensity N x s j₁) -
            invDensityVel v (invDiscreteDensity N xTilde s j₁)) ≤ u j₁ :=
        real_sign_mul_le_abs _ _
      have h2 := hu_eq j₀
      have hlin : Real.sign (f j₀ s) *
          ((invDensityVel v (invDiscreteDensity N x s j₁) -
              invDensityVel v (invDiscreteDensity N xTilde s j₁)) -
            (invDensityVel v (invDiscreteDensity N x s j₀) -
              invDensityVel v (invDiscreteDensity N xTilde s j₀))) ≤ u j₁ - u j₀ := by
        linarith
      calc
        Real.sign (f j₀ s) * ((N : ℝ) *
            ((invDensityVel v (invDiscreteDensity N x s j₁) -
                invDensityVel v (invDiscreteDensity N xTilde s j₁)) -
              (invDensityVel v (invDiscreteDensity N x s j₀) -
                invDensityVel v (invDiscreteDensity N xTilde s j₀)))) =
            (N : ℝ) * (Real.sign (f j₀ s) *
              ((invDensityVel v (invDiscreteDensity N x s j₁) -
                  invDensityVel v (invDiscreteDensity N xTilde s j₁)) -
                (invDensityVel v (invDiscreteDensity N x s j₀) -
                  invDensityVel v (invDiscreteDensity N xTilde s j₀)))) := by ring
        _ ≤ (N : ℝ) * (u j₁ - u j₀) := mul_le_mul_of_nonneg_left hlin (Nat.cast_nonneg N)
    let jLast : Fin N := ⟨N - 1, Nat.sub_lt hx.pos zero_lt_one⟩
    have hlast : Real.sign (f jLast s) * f' jLast s = -(N : ℝ) * u jLast := by
      have hnot : ¬ (jLast.val + 1 < N) := by dsimp [jLast]; omega
      have hf' : f' jLast s = -(N : ℝ) *
          (invDensityVel v (invDiscreteDensity N x s jLast) -
            invDensityVel v (invDiscreteDensity N xTilde s jLast)) := by
        dsimp [f', invVelField]
        split_ifs
        rw [max_eq_right (hx.one_le_invDiscreteDensity hs.1.le jLast),
          max_eq_right (hxTilde.one_le_invDiscreteDensity hs.1.le jLast)]
        ring
      rw [hf']
      calc
        Real.sign (f jLast s) * (-(N : ℝ) *
            (invDensityVel v (invDiscreteDensity N x s jLast) -
              invDensityVel v (invDiscreteDensity N xTilde s jLast))) =
            -(N : ℝ) * (Real.sign (f jLast s) *
              (invDensityVel v (invDiscreteDensity N x s jLast) -
                invDensityVel v (invDiscreteDensity N xTilde s jLast))) := by ring
        _ = -(N : ℝ) * u jLast := by rw [hu_eq jLast]
    calc
      (∑ j : Fin (N - 1), Real.sign (f ⟨j.val, by omega⟩ s) * f' ⟨j.val, by omega⟩ s) +
          Real.sign (f jLast s) * f' jLast s ≤
          (∑ j : Fin (N - 1), (N : ℝ) * (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) +
            (-(N : ℝ) * u jLast) :=
        add_le_add (Finset.sum_le_sum fun j _ ↦ hmid j) hlast.le
      _ = (N : ℝ) * ((∑ j : Fin (N - 1), (u ⟨j.val + 1, by omega⟩ - u ⟨j.val, by omega⟩)) -
            u jLast) := by
        rw [← Finset.mul_sum]
        ring
      _ = -(N : ℝ) * u ⟨0, hx.pos⟩ := by
        rw [sum_fin_sub_pred_sub_last hx.pos u]
        ring
      _ ≤ 0 := by
        have : 0 ≤ (N : ℝ) * u ⟨0, hx.pos⟩ :=
          mul_nonneg (Nat.cast_nonneg N) (abs_nonneg _)
        linarith

/-- Discrete density $\ell^1$ stability bound with respect to initial inverse discrete densities
under `IsVelocityV1`:
$\sum_{j=0}^{N-1} |\rho_j^N(t) - \tilde{\rho}_j^N(t)| \le
\sum_{j=0}^{N-1} |y_j^N(0) - \tilde{y}_j^N(0)|$ for all $t \ge 0$. -/
theorem sum_abs_discreteDensity_sub_le {v : ℝ → ℝ} {L : ℝ≥0} (hv : IsVelocityV1 v L)
    {N : ℕ} {xBar xTildeBar : Fin (N + 1) → ℝ} {x xTilde : ℝ → Fin (N + 1) → ℝ}
    (hx : IsFtLSolution v N xBar x) (hxTilde : IsFtLSolution v N xTildeBar xTilde)
    {t : ℝ} (ht : 0 ≤ t) :
    ∑ j : Fin N, |discreteDensity N x t j - discreteDensity N xTilde t j| ≤
      ∑ j : Fin N, |invDiscreteDensity N x 0 j - invDiscreteDensity N xTilde 0 j| := by
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
    (sum_abs_invDiscreteDensity_sub_le hv hx hxTilde ht)
  have hρ := hx.discreteDensity_mem_Ioc ht j
  have hρTilde := hxTilde.discreteDensity_mem_Ioc ht j
  have hy_pos : 0 < invDiscreteDensity N x t j :=
    zero_lt_one.trans_le (hx.one_le_invDiscreteDensity ht j)
  have hyTilde_pos : 0 < invDiscreteDensity N xTilde t j :=
    zero_lt_one.trans_le (hxTilde.one_le_invDiscreteDensity ht j)
  have hident : discreteDensity N x t j - discreteDensity N xTilde t j =
      discreteDensity N x t j * discreteDensity N xTilde t j *
        (invDiscreteDensity N xTilde t j - invDiscreteDensity N x t j) := by
    rw [discreteDensity_eq_one_div_invDiscreteDensity N x t j,
      discreteDensity_eq_one_div_invDiscreteDensity N xTilde t j]
    field_simp [hy_pos.ne', hyTilde_pos.ne']
  rw [hident, abs_mul, abs_mul, abs_of_pos hρ.1, abs_of_pos hρTilde.1, abs_sub_comm]
  have hprod_le : discreteDensity N x t j * discreteDensity N xTilde t j ≤ 1 := by
    nlinarith [hρ.1, hρ.2, hρTilde.1, hρTilde.2]
  exact mul_le_of_le_one_left (abs_nonneg _) hprod_le

end Papers.arxiv_2403_11526

