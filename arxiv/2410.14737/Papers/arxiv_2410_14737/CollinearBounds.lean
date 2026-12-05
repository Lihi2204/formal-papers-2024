module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics I. The Three-Body Problem", arXiv:2410.14737 (v1),
   https://arxiv.org/abs/2410.14737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14737.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Bounds and Root Estimates for Collinear Three-Body Configurations

Formalization of the collinear scalar bounds in Alon Drory's *Pair Space in Classical Mechanics I.
The Three-Body Problem* (`arXiv:2410.14737v1`), Sections 6 and 8 and Appendix C, under standard
Lean axioms:

- Derivatives, strict monotonicity on $(0, \infty)$, boundary limits at $0^+$ and $+\infty$,
  existence and uniqueness of the positive roots $\sigma_k$ of `boundR` and $\tau_k$ of `boundQ`,
  degree-$(2n+2)$ polynomial equivalences for $n \in \mathbb{N}$, and the explicit $n = 1$
  quartics.
- Decomposition `eulerFunc n m x = m 0 * boundQ n m 0 x + m 2 * x * boundR n m 2 x`, derivative
  formula, and strict monotonicity of `eulerFunc` on $(0, \infty)$.
- Appendix C Properties 1–5 (`tauRoot_eq_inv_sigmaRoot`, `sigmaRoot_lt_tauRoot`, mass-order
  monotonicity, unit threshold, and power-ratio bounds) together with an explicit
  counterexample to the misprinted inequality in Appendix C Property 5.
- Two-sided bounds on any positive root $\alpha$ of `eulerFunc`, including the four-regime
  classification, extremal-ratio bounds, and Newtonian ($n = 1$) specialization.

## Source correspondence

From `main.tex` (`arXiv:2410.14737v1`):
- Section 6 (Eqs. `derivE`, `Eone`, `ExL`, `bound`, `Rx`, `Qx`, `RQzero`, `RQinfty`, `hRQ`,
  `hsigma3`, `htau1`, Properties 1–5, and the 4-case bounds): `hasDerivAt_eulerFunc`,
  `strictMonoOn_eulerFunc`, `eulerFunc_one`, `eulerFunc_xL`, `hasDerivAt_boundR`,
  `hasDerivAt_boundQ`, `strictMonoOn_boundR`, `strictMonoOn_boundQ`, `tendsto_boundR_atZero`,
  `tendsto_boundR_atTop`, `tendsto_boundQ_atZero`, `tendsto_boundQ_atTop`, `sigmaRoot`, `tauRoot`,
  `eulerFunc_eq_boundQ_add_boundR`, `eulerFunc_sigmaRoot_neg`, `eulerFunc_tauRoot_pos`,
  `sigmaRoot_lt_of_eulerFunc_eq_zero`, `lt_tauRoot_of_eulerFunc_eq_zero`,
  `eulerAlpha_mem_Ioo_case1`, `eulerAlpha_mem_Icc_case2`, `eulerAlpha_mem_Icc_case3`,
  `eulerAlpha_mem_Ioo_case4`, `min_rpow_le_of_eulerFunc_eq_zero`,
  `le_max_rpow_of_eulerFunc_eq_zero`.
- Section 8 (Newtonian $n = 1$ summary and quartics): `eulerAlpha_mem_Ioo_newtonian_case1`,
  `eulerAlpha_mem_Icc_newtonian_case2`, `eulerAlpha_mem_Icc_newtonian_case3`,
  `eulerAlpha_mem_Ioo_newtonian_case4`, `mul_boundR_one`, `mul_boundQ_one`,
  `sigmaRoot_one_quartic`, `tauRoot_one_quartic`.
- Appendix C (Properties 1–5): `boundR_eq_neg_div_boundQ_inv`, `tauRoot_eq_inv_sigmaRoot`,
  `sigmaRoot_lt_tauRoot`, `sigmaRoot_lt_sigmaRoot_iff`, `tauRoot_lt_tauRoot_iff`,
  `one_le_sigmaRoot_iff`, `tauRoot_le_one_iff`, `one_lt_sigmaRoot_iff`, `tauRoot_lt_one_iff`,
  `sigmaRoot_lt_rpow`, `rpow_lt_tauRoot`.

## Formalization notes

- Appendix C, Property 5 (`main.tex` L832) misprints $\tau_k < (m_j / m_k)^{1/(n+1)}$ instead of
  $\tau_k > (m_j / m_k)^{1/(n+1)}$ (which is stated correctly in Section 6 L501). Disproved in
  `erratum_appendixC_property5_counterexample` for $n = 1$, $m = (1, 1, 1)$, $j = 0$, $k = 1$.
-/

public section

namespace Papers.arxiv_2410_14737

open Filter Topology

/-! ### Three-body mass arithmetic helpers -/

private lemma totalMass_fin3 (m : Fin 3 → ℝ) :
    Dynamics.totalMass m = m 0 + m 1 + m 2 := by
  rw [Dynamics.totalMass_def, Fin.sum_univ_three]

private lemma totalMass_sub_zero (m : Fin 3 → ℝ) :
    Dynamics.totalMass m - m 0 = m 1 + m 2 := by
  rw [totalMass_fin3]; ring

private lemma totalMass_sub_two (m : Fin 3 → ℝ) :
    Dynamics.totalMass m - m 2 = m 0 + m 1 := by
  rw [totalMass_fin3]; ring

private lemma totalMass_sub_pos {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    0 < Dynamics.totalMass m - m k := by
  rw [totalMass_fin3]
  fin_cases k <;> dsimp <;> linarith [hm 0, hm 1, hm 2]

private lemma totalMass_sub_div_pos {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    0 < (Dynamics.totalMass m - m k) / m k :=
  div_pos (totalMass_sub_pos hm k) (hm k)

private lemma totalMass_sub_sub_pos {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {j k : Fin 3} (hjk : j ≠ k) :
    0 < Dynamics.totalMass m - m j - m k := by
  rw [totalMass_fin3]
  fin_cases j <;> fin_cases k <;> dsimp <;>
    first | exact absurd rfl hjk | linarith [hm 0, hm 1, hm 2]

/-! ### Calculus and limit helpers for `1 / x ^ (n + 1)` -/

private lemma hasDerivAt_one_div_rpow (n : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ 1 / t ^ (n + 1)) (-(n + 1) / x ^ (n + 2)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ t ^ (-(n + 1)))
      (-(n + 1) * x ^ (-(n + 1) - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have heq : (fun t : ℝ ↦ 1 / t ^ (n + 1)) =ᶠ[𝓝 x] fun t : ℝ ↦ t ^ (-(n + 1)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [one_div, Real.rpow_neg ht.le]
  convert hd.congr_of_eventuallyEq heq using 1
  rw [show -(n + 1) - 1 = -(n + 2) by ring, Real.rpow_neg hx.le, ← one_div]
  ring

private lemma hasDerivAt_one_div_one_add_rpow (n : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ 1 / (1 + t) ^ (n + 1))
      (-(n + 1) / (1 + x) ^ (n + 2)) x := by
  have h1x : 0 < 1 + x := by linarith
  have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (-(n + 1)))
      ((-(n + 1) * (1 + x) ^ (-(n + 1) - 1)) * 1) x :=
    (Real.hasDerivAt_rpow_const (Or.inl h1x.ne')).comp x ((hasDerivAt_id x).const_add 1)
  have heq : (fun t : ℝ ↦ 1 / (1 + t) ^ (n + 1)) =ᶠ[𝓝 x]
      fun t : ℝ ↦ (1 + t) ^ (-(n + 1)) := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    rw [one_div, Real.rpow_neg (by linarith)]
  convert hd.congr_of_eventuallyEq heq using 1
  rw [show -(n + 1) - 1 = -(n + 2) by ring, Real.rpow_neg h1x.le, ← one_div]
  ring

private lemma continuousAt_one_div_one_add_rpow_zero (n : ℝ) :
    ContinuousAt (fun x : ℝ ↦ 1 / (1 + x) ^ (n + 1)) 0 := by
  refine ContinuousAt.div continuousAt_const ?_ (by simp)
  exact (Real.continuousAt_rpow_const (1 + 0) (n + 1) (Or.inl (by norm_num))).comp
    (continuousAt_const.add continuousAt_id)

private lemma tendsto_one_div_rpow_nhdsGT_zero {n : ℝ} (hn : 0 < n) :
    Tendsto (fun x : ℝ ↦ 1 / x ^ (n + 1)) (𝓝[>] 0) atTop := by
  have h0 : ContinuousAt (fun x : ℝ ↦ x ^ (n + 1)) 0 :=
    Real.continuousAt_rpow_const 0 (n + 1) (Or.inr (by linarith))
  have ht : Tendsto (fun x : ℝ ↦ x ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by linarith : n + 1 ≠ 0)] using
      h0.tendsto.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ^ (n + 1) ∈ Set.Ioi 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Real.rpow_pos_of_pos hx _
  have hinv := tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht hpos)
  simpa [Function.comp_def, one_div] using hinv

private lemma tendsto_one_div_rpow_atTop {n : ℝ} (hn : 0 < n) :
    Tendsto (fun x : ℝ ↦ 1 / x ^ (n + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ ↦ x ^ (n + 1)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  simpa [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h

private lemma tendsto_one_div_one_add_rpow_atTop {n : ℝ} (hn : 0 < n) :
    Tendsto (fun x : ℝ ↦ 1 / (1 + x) ^ (n + 1)) atTop (𝓝 0) :=
  (tendsto_one_div_rpow_atTop hn).comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)

private lemma tendsto_sub_atTop {α : Type*} {F : Filter α} {f g : α → ℝ} {L : ℝ}
    (hf : Tendsto f F (𝓝 L)) (hg : Tendsto g F atTop) :
    Tendsto (fun x ↦ f x - g x) F atBot := by
  refine tendsto_atBot.2 fun b ↦ ?_
  have hf' : ∀ᶠ x in F, f x ≤ L + 1 := hf.eventually (eventually_le_nhds (by linarith))
  have hg' : ∀ᶠ x in F, L + 1 - b ≤ g x := hg.eventually (eventually_ge_atTop (L + 1 - b))
  filter_upwards [hf', hg'] with x hfx hgx
  linarith

private lemma exists_pos_root_of_limits {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0))
    (hf_zero : Tendsto f (𝓝[>] 0) atBot)
    {L : ℝ} (hL : 0 < L) (hf_top : Tendsto f atTop (𝓝 L)) :
    ∃ x ∈ Set.Ioi 0, f x = 0 := by
  have ha_ev : ∀ᶠ x in 𝓝[>] (0 : ℝ), f x < 0 ∧ x ∈ Set.Ioi 0 :=
    (hf_zero.eventually (eventually_lt_atBot 0)).and self_mem_nhdsWithin
  obtain ⟨a, hfa, ha_pos⟩ := ha_ev.exists
  have hb_ev : ∀ᶠ x in atTop, 0 < f x ∧ a ≤ x :=
    (hf_top.eventually (eventually_gt_nhds hL)).and (eventually_ge_atTop a)
  obtain ⟨b, hfb, hab⟩ := hb_ev.exists
  have hsub : Set.Icc a b ⊆ Set.Ioi 0 := fun x hx ↦ lt_of_lt_of_le ha_pos hx.1
  obtain ⟨x, hx_mem, hfx⟩ :=
    intermediate_value_Icc hab (hf_cont.mono hsub) ⟨hfa.le, hfb.le⟩
  exact ⟨x, hsub hx_mem, hfx⟩

/-! ### Derivatives, monotonicity, limits, and unique roots of `boundR` and `boundQ` -/

/-- Derivative of `boundR n m k` at $x > 0$:
$\frac{dR_k}{dx}(x) = (n+1)\left(\frac{1}{x^{n+2}} - \frac{1}{(1+x)^{n+2}}\right)$. -/
theorem hasDerivAt_boundR (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (boundR n m k)
      ((n + 1) * (1 / x ^ (n + 2) - 1 / (1 + x) ^ (n + 2))) x := by
  have hfn : boundR n m k = fun t : ℝ ↦
      (Dynamics.totalMass m - m k) / m k + 1 / (1 + t) ^ (n + 1) - 1 / t ^ (n + 1) := by
    ext t; exact boundR_def n m k t
  rw [hfn]
  have hd := ((hasDerivAt_const x ((Dynamics.totalMass m - m k) / m k)).add
    (hasDerivAt_one_div_one_add_rpow n hx)).sub (hasDerivAt_one_div_rpow n hx)
  convert hd using 1
  ring

/-- Derivative of `boundQ n m k` at $x > 0$:
$\frac{dQ_k}{dx}(x) = (n+1)\left(\frac{1}{(1+x)^{n+2}} + \frac{M - m_k}{m_k x^{n+2}}\right)$. -/
theorem hasDerivAt_boundQ (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (boundQ n m k)
      ((n + 1) * (1 / (1 + x) ^ (n + 2) +
        ((Dynamics.totalMass m - m k) / m k) / x ^ (n + 2))) x := by
  have hfn : boundQ n m k = fun t : ℝ ↦
      1 - 1 / (1 + t) ^ (n + 1) - ((Dynamics.totalMass m - m k) / m k) * (1 / t ^ (n + 1)) := by
    ext t; exact boundQ_def n m k t
  rw [hfn]
  have hd := ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_one_div_one_add_rpow n hx)).sub
    ((hasDerivAt_one_div_rpow n hx).const_mul ((Dynamics.totalMass m - m k) / m k))
  convert hd using 1
  ring

/-- Strict positivity of the derivative of `boundR` on $(0, \infty)$ for $n > 0$. -/
lemma boundR_deriv_pos {n : ℝ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    0 < (n + 1) * (1 / x ^ (n + 2) - 1 / (1 + x) ^ (n + 2)) := by
  have hlt : x ^ (n + 2) < (1 + x) ^ (n + 2) :=
    Real.rpow_lt_rpow hx.le (by linarith) (by linarith)
  have hdiv : 1 / (1 + x) ^ (n + 2) < 1 / x ^ (n + 2) :=
    one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hx _) hlt
  exact mul_pos (by linarith) (sub_pos.mpr hdiv)

/-- Strict positivity of the derivative of `boundQ` on $(0, \infty)$ for $n > 0$ and
positive masses. -/
lemma boundQ_deriv_pos {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3)
    {x : ℝ} (hx : 0 < x) :
    0 < (n + 1) * (1 / (1 + x) ^ (n + 2) +
      ((Dynamics.totalMass m - m k) / m k) / x ^ (n + 2)) :=
  mul_pos (by linarith) (add_pos (one_div_pos.mpr (Real.rpow_pos_of_pos (by linarith) _))
    (div_pos (totalMass_sub_div_pos hm k) (Real.rpow_pos_of_pos hx _)))

/-- Strict monotonicity of `boundR n m k` on $(0, \infty)$ for $n > 0$. -/
theorem strictMonoOn_boundR {n : ℝ} (hn : 0 < n) (m : Fin 3 → ℝ) (k : Fin 3) :
    StrictMonoOn (boundR n m k) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun _ hx ↦ (hasDerivAt_boundR n m k hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_boundR n m k hx).deriv]
    exact boundR_deriv_pos hn hx

/-- Strict monotonicity of `boundQ n m k` on $(0, \infty)$ for $n > 0$ and positive masses. -/
theorem strictMonoOn_boundQ {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    StrictMonoOn (boundQ n m k) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun _ hx ↦ (hasDerivAt_boundQ n m k hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_boundQ n m k hx).deriv]
    exact boundQ_deriv_pos hn hm k hx

/-- Limit $R_k(x) \to -\infty$ as $x \to 0^+$. -/
theorem tendsto_boundR_atZero {n : ℝ} (hn : 0 < n) (m : Fin 3 → ℝ) (k : Fin 3) :
    Tendsto (boundR n m k) (𝓝[>] 0) atBot := by
  have hfn : boundR n m k = fun x : ℝ ↦
      ((Dynamics.totalMass m - m k) / m k + 1 / (1 + x) ^ (n + 1)) - 1 / x ^ (n + 1) := by
    ext x; exact boundR_def n m k x
  rw [hfn]
  have h1 : Tendsto (fun x : ℝ ↦ (Dynamics.totalMass m - m k) / m k + 1 / (1 + x) ^ (n + 1))
      (𝓝[>] 0) (𝓝 ((Dynamics.totalMass m - m k) / m k + 1)) := by
    simpa using tendsto_const_nhds.add
      ((continuousAt_one_div_one_add_rpow_zero n).tendsto.mono_left nhdsWithin_le_nhds)
  exact tendsto_sub_atTop h1 (tendsto_one_div_rpow_nhdsGT_zero hn)

/-- Limit $R_k(x) \to \frac{M - m_k}{m_k}$ as $x \to +\infty$. -/
theorem tendsto_boundR_atTop {n : ℝ} (hn : 0 < n) (m : Fin 3 → ℝ) (k : Fin 3) :
    Tendsto (boundR n m k) atTop (𝓝 ((Dynamics.totalMass m - m k) / m k)) := by
  have hfn : boundR n m k = fun x : ℝ ↦
      (Dynamics.totalMass m - m k) / m k + 1 / (1 + x) ^ (n + 1) - 1 / x ^ (n + 1) := by
    ext x; exact boundR_def n m k x
  rw [hfn]
  simpa using (tendsto_const_nhds.add (tendsto_one_div_one_add_rpow_atTop hn)).sub
    (tendsto_one_div_rpow_atTop hn)

/-- Limit $Q_k(x) \to -\infty$ as $x \to 0^+$ for positive masses. -/
theorem tendsto_boundQ_atZero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    Tendsto (boundQ n m k) (𝓝[>] 0) atBot := by
  have hfn : boundQ n m k = fun x : ℝ ↦
      (1 - 1 / (1 + x) ^ (n + 1)) -
        ((Dynamics.totalMass m - m k) / m k) * (1 / x ^ (n + 1)) := by
    ext x; exact boundQ_def n m k x
  rw [hfn]
  have h1c : Tendsto (fun x : ℝ ↦ 1 / (1 + x) ^ (n + 1)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuousAt_one_div_one_add_rpow_zero n).tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun x : ℝ ↦ 1 - 1 / (1 + x) ^ (n + 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1c
  have h2 : Tendsto (fun x : ℝ ↦ ((Dynamics.totalMass m - m k) / m k) * (1 / x ^ (n + 1)))
      (𝓝[>] 0) atTop :=
    (tendsto_one_div_rpow_nhdsGT_zero hn).const_mul_atTop (totalMass_sub_div_pos hm k)
  exact tendsto_sub_atTop h1 h2

/-- Limit $Q_k(x) \to 1$ as $x \to +\infty$. -/
theorem tendsto_boundQ_atTop {n : ℝ} (hn : 0 < n) (m : Fin 3 → ℝ) (k : Fin 3) :
    Tendsto (boundQ n m k) atTop (𝓝 1) := by
  have hfn : boundQ n m k = fun x : ℝ ↦
      1 - 1 / (1 + x) ^ (n + 1) - ((Dynamics.totalMass m - m k) / m k) * (1 / x ^ (n + 1)) := by
    ext x; exact boundQ_def n m k x
  rw [hfn]
  simpa using (tendsto_const_nhds.sub (tendsto_one_div_one_add_rpow_atTop hn)).sub
    (tendsto_const_nhds.mul (tendsto_one_div_rpow_atTop hn))

private lemma exists_boundR_root {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    ∃ x ∈ Set.Ioi 0, boundR n m k x = 0 :=
  exists_pos_root_of_limits
    (fun _ hx ↦ (hasDerivAt_boundR n m k hx).continuousAt.continuousWithinAt)
    (tendsto_boundR_atZero hn m k) (totalMass_sub_div_pos hm k) (tendsto_boundR_atTop hn m k)

private lemma exists_boundQ_root {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    ∃ x ∈ Set.Ioi 0, boundQ n m k x = 0 :=
  exists_pos_root_of_limits
    (fun _ hx ↦ (hasDerivAt_boundQ n m k hx).continuousAt.continuousWithinAt)
    (tendsto_boundQ_atZero hn hm k) zero_lt_one (tendsto_boundQ_atTop hn m k)

/-- Unique positive root $\sigma_k > 0$ of $R_k(x) = 0$ for $n > 0$ and positive masses. -/
noncomputable def sigmaRoot (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  if h : 0 < n ∧ ∀ i : Fin 3, 0 < m i then
    (exists_boundR_root h.1 h.2 k).choose
  else 0

/-- Unique positive root $\tau_k > 0$ of $Q_k(x) = 0$ for $n > 0$ and positive masses. -/
noncomputable def tauRoot (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  if h : 0 < n ∧ ∀ i : Fin 3, 0 < m i then
    (exists_boundQ_root h.1 h.2 k).choose
  else 0

/-- Positivity $\sigma_k > 0$. -/
theorem sigmaRoot_pos {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    0 < sigmaRoot n m k := by
  rw [sigmaRoot]
  split_ifs with h
  · exact (exists_boundR_root h.1 h.2 k).choose_spec.1
  · exact absurd ⟨hn, hm⟩ h

/-- Defining root property $R_k(\sigma_k) = 0$. -/
theorem boundR_sigmaRoot {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    boundR n m k (sigmaRoot n m k) = 0 := by
  rw [sigmaRoot]
  split_ifs with h
  · exact (exists_boundR_root h.1 h.2 k).choose_spec.2
  · exact absurd ⟨hn, hm⟩ h

/-- Uniqueness of the positive root $\sigma_k$ of $R_k$. -/
theorem sigmaRoot_unique {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3)
    {x : ℝ} (hx : 0 < x) (hRx : boundR n m k x = 0) :
    x = sigmaRoot n m k :=
  (strictMonoOn_boundR hn m k).injOn hx (sigmaRoot_pos hn hm k)
    (hRx.trans (boundR_sigmaRoot hn hm k).symm)

/-- Positivity $\tau_k > 0$. -/
theorem tauRoot_pos {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    0 < tauRoot n m k := by
  rw [tauRoot]
  split_ifs with h
  · exact (exists_boundQ_root h.1 h.2 k).choose_spec.1
  · exact absurd ⟨hn, hm⟩ h

/-- Defining root property $Q_k(\tau_k) = 0$. -/
theorem boundQ_tauRoot {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    boundQ n m k (tauRoot n m k) = 0 := by
  rw [tauRoot]
  split_ifs with h
  · exact (exists_boundQ_root h.1 h.2 k).choose_spec.2
  · exact absurd ⟨hn, hm⟩ h

/-- Uniqueness of the positive root $\tau_k$ of $Q_k$. -/
theorem tauRoot_unique {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3)
    {x : ℝ} (hx : 0 < x) (hQx : boundQ n m k x = 0) :
    x = tauRoot n m k :=
  (strictMonoOn_boundQ hn hm k).injOn hx (tauRoot_pos hn hm k)
    (hQx.trans (boundQ_tauRoot hn hm k).symm)

private lemma zero_lt_boundR_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    0 < boundR n m k x ↔ sigmaRoot n m k < x := by
  rw [← boundR_sigmaRoot hn hm k,
    (strictMonoOn_boundR hn m k).lt_iff_lt (sigmaRoot_pos hn hm k) hx]

private lemma boundR_nonpos_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    boundR n m k x ≤ 0 ↔ x ≤ sigmaRoot n m k := by
  rw [← boundR_sigmaRoot hn hm k,
    (strictMonoOn_boundR hn m k).le_iff_le hx (sigmaRoot_pos hn hm k)]

private lemma boundR_lt_zero_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    boundR n m k x < 0 ↔ x < sigmaRoot n m k := by
  rw [← boundR_sigmaRoot hn hm k,
    (strictMonoOn_boundR hn m k).lt_iff_lt hx (sigmaRoot_pos hn hm k)]

private lemma boundQ_lt_zero_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    boundQ n m k x < 0 ↔ x < tauRoot n m k := by
  rw [← boundQ_tauRoot hn hm k,
    (strictMonoOn_boundQ hn hm k).lt_iff_lt hx (tauRoot_pos hn hm k)]

/-! ### Polynomial equivalences for $n \in \mathbb{N}$ and Newtonian ($n = 1$) quartics -/

/-- Degree-$(2n+2)$ clearing-denominators identity for `boundR` when $n \in \mathbb{N}$ and
$x > 0$. -/
theorem mul_boundR_nat (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    (x * (1 + x)) ^ (n + 1) * boundR n m k x =
      ((Dynamics.totalMass m - m k) / m k) * (x * (1 + x)) ^ (n + 1) +
        x ^ (n + 1) - (1 + x) ^ (n + 1) := by
  have hxne : x ≠ 0 := hx.ne'
  have h1xne : 1 + x ≠ 0 := by linarith
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [boundR_def, hcast, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  field_simp

/-- Degree-$(2n+2)$ polynomial equation equivalent to `(x * (1 + x))^(n+1) * boundR n m k x = 0`
for $n \in \mathbb{N}$ and $x > 0$. -/
theorem mul_boundR_nat_eq_zero_iff (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    (x * (1 + x)) ^ (n + 1) * boundR n m k x = 0 ↔
      ((Dynamics.totalMass m - m k) / m k) * (x * (1 + x)) ^ (n + 1) +
        x ^ (n + 1) - (1 + x) ^ (n + 1) = 0 := by
  rw [mul_boundR_nat n m k hx]

/-- Degree-$(2n+2)$ polynomial equation equivalent to `boundR n m k x = 0` for $n \in \mathbb{N}$
and $x > 0$. -/
theorem boundR_nat_eq_zero_iff (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    boundR n m k x = 0 ↔
      ((Dynamics.totalMass m - m k) / m k) * (x * (1 + x)) ^ (n + 1) +
        x ^ (n + 1) - (1 + x) ^ (n + 1) = 0 := by
  have hpow : (x * (1 + x)) ^ (n + 1) ≠ 0 := pow_ne_zero _ (mul_pos hx (by linarith)).ne'
  rw [← mul_boundR_nat_eq_zero_iff n m k hx, mul_eq_zero, or_iff_right hpow]

/-- Degree-$(2n+2)$ clearing-denominators identity for `boundQ` when $n \in \mathbb{N}$ and
$x > 0$. -/
theorem mul_boundQ_nat (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    (x * (1 + x)) ^ (n + 1) * boundQ n m k x =
      (x * (1 + x)) ^ (n + 1) - x ^ (n + 1) -
        ((Dynamics.totalMass m - m k) / m k) * (1 + x) ^ (n + 1) := by
  have hxne : x ≠ 0 := hx.ne'
  have h1xne : 1 + x ≠ 0 := by linarith
  have hcast : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
  rw [boundQ_def, hcast, Real.rpow_natCast, Real.rpow_natCast, mul_pow]
  field_simp

/-- Degree-$(2n+2)$ polynomial equation equivalent to `(x * (1 + x))^(n+1) * boundQ n m k x = 0`
for $n \in \mathbb{N}$ and $x > 0$. -/
theorem mul_boundQ_nat_eq_zero_iff (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    (x * (1 + x)) ^ (n + 1) * boundQ n m k x = 0 ↔
      (x * (1 + x)) ^ (n + 1) - x ^ (n + 1) -
        ((Dynamics.totalMass m - m k) / m k) * (1 + x) ^ (n + 1) = 0 := by
  rw [mul_boundQ_nat n m k hx]

/-- Degree-$(2n+2)$ polynomial equation equivalent to `boundQ n m k x = 0` for $n \in \mathbb{N}$
and $x > 0$. -/
theorem boundQ_nat_eq_zero_iff (n : ℕ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    boundQ n m k x = 0 ↔
      (x * (1 + x)) ^ (n + 1) - x ^ (n + 1) -
        ((Dynamics.totalMass m - m k) / m k) * (1 + x) ^ (n + 1) = 0 := by
  have hpow : (x * (1 + x)) ^ (n + 1) ≠ 0 := pow_ne_zero _ (mul_pos hx (by linarith)).ne'
  rw [← mul_boundQ_nat_eq_zero_iff n m k hx, mul_eq_zero, or_iff_right hpow]

/-- Newtonian ($n = 1$) quartic identity for `boundR` (Section 8). -/
theorem mul_boundR_one (m : Fin 3 → ℝ) (k : Fin 3) {σ : ℝ} (hσ : 0 < σ) :
    σ ^ 2 * (1 + σ) ^ 2 * boundR 1 m k σ =
      ((Dynamics.totalMass m - m k) / m k) * σ ^ 2 * (1 + σ) ^ 2 - 1 - 2 * σ := by
  have h := mul_boundR_nat 1 m k hσ
  norm_num at h
  rw [← mul_pow, h]
  ring

/-- Newtonian ($n = 1$) quartic identity for `boundQ` (Section 8). -/
theorem mul_boundQ_one (m : Fin 3 → ℝ) (k : Fin 3) {τ : ℝ} (hτ : 0 < τ) :
    τ ^ 2 * (1 + τ) ^ 2 * boundQ 1 m k τ =
      τ ^ 4 + 2 * τ ^ 3 - ((Dynamics.totalMass m - m k) / m k) * (1 + τ) ^ 2 := by
  have h := mul_boundQ_nat 1 m k hτ
  norm_num at h
  rw [← mul_pow, h]
  ring

/-- Quartic equation satisfied by $\sigma_k$ in the Newtonian ($n = 1$) problem. -/
theorem sigmaRoot_one_quartic {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    ((Dynamics.totalMass m - m k) / m k) * (sigmaRoot 1 m k) ^ 2 *
      (1 + sigmaRoot 1 m k) ^ 2 - 1 - 2 * sigmaRoot 1 m k = 0 := by
  rw [← mul_boundR_one m k (sigmaRoot_pos one_pos hm k),
    boundR_sigmaRoot one_pos hm k, mul_zero]

/-- Quartic equation satisfied by $\tau_k$ in the Newtonian ($n = 1$) problem. -/
theorem tauRoot_one_quartic {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    (tauRoot 1 m k) ^ 4 + 2 * (tauRoot 1 m k) ^ 3 -
      ((Dynamics.totalMass m - m k) / m k) * (1 + tauRoot 1 m k) ^ 2 = 0 := by
  rw [← mul_boundQ_one m k (tauRoot_pos one_pos hm k),
    boundQ_tauRoot one_pos hm k, mul_zero]

/-! ### Decomposition and monotonicity of `eulerFunc` -/

/-- Decomposition Eq. `hRQ`: $E(x) = m_1 Q_1(x) + m_3 x R_3(x)$ (with 0-indexed masses). -/
theorem eulerFunc_eq_boundQ_add_boundR (n : ℝ) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (x : ℝ) :
    eulerFunc n m x = m 0 * boundQ n m 0 x + m 2 * x * boundR n m 2 x := by
  have hm0 : m 0 ≠ 0 := (hm 0).ne'
  have hm2 : m 2 ≠ 0 := (hm 2).ne'
  rw [eulerFunc_def, boundQ_def, boundR_def]
  field_simp
  ring

/-- Derivative of `eulerFunc n m` at $x > 0$ (Eq. `derivE`). -/
theorem hasDerivAt_eulerFunc (n : ℝ) (m : Fin 3 → ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (eulerFunc n m)
      ((Dynamics.totalMass m - m 2) +
        (n + 1) * (Dynamics.totalMass m - m 0) / x ^ (n + 2) +
        (n + 1) * m 0 / (1 + x) ^ (n + 2) +
        (n + 1) * m 2 / (1 + x) ^ (n + 2) +
        n * m 2 * (1 / x ^ (n + 1) - 1 / (1 + x) ^ (n + 1))) x := by
  have hfn : eulerFunc n m = fun t : ℝ ↦
      Dynamics.totalMass m * (t - 1 / t ^ (n + 1)) +
        (m 0 - m 2 * t) * (1 + 1 / t ^ (n + 1) - 1 / (1 + t) ^ (n + 1)) := by
    ext t; exact eulerFunc_def n m t
  rw [hfn]
  have hd_pow := hasDerivAt_one_div_rpow n hx
  have hd_add := hasDerivAt_one_div_one_add_rpow n hx
  have hd1 : HasDerivAt (fun t : ℝ ↦ Dynamics.totalMass m * (t - 1 / t ^ (n + 1)))
      (Dynamics.totalMass m * (1 - -(n + 1) / x ^ (n + 2))) x :=
    ((hasDerivAt_id x).sub hd_pow).const_mul (Dynamics.totalMass m)
  have hd2 : HasDerivAt (fun t : ℝ ↦ m 0 - m 2 * t) (0 - m 2 * 1) x :=
    (hasDerivAt_const x (m 0)).sub ((hasDerivAt_id x).const_mul (m 2))
  have hd3 : HasDerivAt (fun t : ℝ ↦ 1 + 1 / t ^ (n + 1) - 1 / (1 + t) ^ (n + 1))
      (0 + -(n + 1) / x ^ (n + 2) - -(n + 1) / (1 + x) ^ (n + 2)) x :=
    ((hasDerivAt_const x (1 : ℝ)).add hd_pow).sub hd_add
  have hd := hd1.add (hd2.mul hd3)
  have hx_mul : x / x ^ (n + 2) = 1 / x ^ (n + 1) := by
    have hrpow : x ^ (n + 2) = x * x ^ (n + 1) := by
      rw [show n + 2 = 1 + (n + 1) by ring, Real.rpow_add hx, Real.rpow_one]
    rw [hrpow, div_mul_eq_div_div, div_self hx.ne']
  have h1x_mul : x / (1 + x) ^ (n + 2) =
      1 / (1 + x) ^ (n + 1) - 1 / (1 + x) ^ (n + 2) := by
    have h1x : 0 < 1 + x := by linarith
    have hrpow : (1 + x) ^ (n + 2) = (1 + x) * (1 + x) ^ (n + 1) := by
      rw [show n + 2 = 1 + (n + 1) by ring, Real.rpow_add h1x, Real.rpow_one]
    have h1 : (1 + x) / (1 + x) ^ (n + 2) = 1 / (1 + x) ^ (n + 1) := by
      rw [hrpow, div_mul_eq_div_div, div_self h1x.ne']
    rw [← h1, ← sub_div, add_sub_cancel_left]
  convert hd using 1
  have hre : ((0 - m 2 * 1) * (1 + 1 / x ^ (n + 1) - 1 / (1 + x) ^ (n + 1)) +
      (m 0 - m 2 * x) * (0 + -(n + 1) / x ^ (n + 2) - -(n + 1) / (1 + x) ^ (n + 2))) =
      -m 2 * (1 + 1 / x ^ (n + 1) - 1 / (1 + x) ^ (n + 1)) -
        m 0 * (n + 1) / x ^ (n + 2) + m 0 * (n + 1) / (1 + x) ^ (n + 2) +
        m 2 * (n + 1) * (x / x ^ (n + 2)) - m 2 * (n + 1) * (x / (1 + x) ^ (n + 2)) := by
    ring
  rw [hre, hx_mul, h1x_mul]
  ring

/-- Strict positivity of the derivative of `eulerFunc` on $(0, \infty)$ for $n > 0$ and
positive masses. -/
lemma eulerFunc_deriv_pos {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {x : ℝ} (hx : 0 < x) :
    0 < (Dynamics.totalMass m - m 2) +
      (n + 1) * (Dynamics.totalMass m - m 0) / x ^ (n + 2) +
      (n + 1) * m 0 / (1 + x) ^ (n + 2) +
      (n + 1) * m 2 / (1 + x) ^ (n + 2) +
      n * m 2 * (1 / x ^ (n + 1) - 1 / (1 + x) ^ (n + 1)) := by
  have hn1 : 0 < n + 1 := by linarith
  have h1 : 0 < Dynamics.totalMass m - m 2 := totalMass_sub_pos hm 2
  have h2 : 0 < (n + 1) * (Dynamics.totalMass m - m 0) / x ^ (n + 2) :=
    div_pos (mul_pos hn1 (totalMass_sub_pos hm 0)) (Real.rpow_pos_of_pos hx _)
  have h3 : 0 < (n + 1) * m 0 / (1 + x) ^ (n + 2) :=
    div_pos (mul_pos hn1 (hm 0)) (Real.rpow_pos_of_pos (by linarith) _)
  have h4 : 0 < (n + 1) * m 2 / (1 + x) ^ (n + 2) :=
    div_pos (mul_pos hn1 (hm 2)) (Real.rpow_pos_of_pos (by linarith) _)
  have hlt : x ^ (n + 1) < (1 + x) ^ (n + 1) :=
    Real.rpow_lt_rpow hx.le (by linarith) hn1
  have h5 : 0 < n * m 2 * (1 / x ^ (n + 1) - 1 / (1 + x) ^ (n + 1)) :=
    mul_pos (mul_pos hn (hm 2))
      (sub_pos.mpr (one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos hx _) hlt))
  linarith

/-- Strict monotonicity of `eulerFunc n m` on $(0, \infty)$ for $n > 0$ and positive masses. -/
theorem strictMonoOn_eulerFunc {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    StrictMonoOn (eulerFunc n m) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact fun _ hx ↦ (hasDerivAt_eulerFunc n m hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_eulerFunc n m hx).deriv]
    exact eulerFunc_deriv_pos hn hm hx

/-! ### Appendix C: Properties 1–5 and counterexample -/

/-- Reciprocity identity $R_k(x) = -\frac{1}{x^{n+1}} Q_k(1/x)$ for $x > 0$ (Appendix C). -/
theorem boundR_eq_neg_div_boundQ_inv (n : ℝ) (m : Fin 3 → ℝ) (k : Fin 3) {x : ℝ} (hx : 0 < x) :
    boundR n m k x = -(1 / x ^ (n + 1)) * boundQ n m k (1 / x) := by
  have hxpow : (1 / x) ^ (n + 1) = 1 / x ^ (n + 1) := by
    rw [one_div, Real.inv_rpow hx.le, ← one_div]
  have h1xpow : (1 + 1 / x) ^ (n + 1) = (1 + x) ^ (n + 1) / x ^ (n + 1) := by
    have heq : 1 + 1 / x = (1 + x) / x := by
      field_simp [hx.ne']
      ring
    rw [heq, Real.div_rpow (by linarith) hx.le]
  have hxp_ne : x ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have h1xp_ne : (1 + x) ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  rw [boundR_def, boundQ_def, hxpow, h1xpow]
  field_simp
  ring

/-- **Property 1** (Appendix C): $\tau_k = 1 / \sigma_k$. -/
theorem tauRoot_eq_inv_sigmaRoot {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    tauRoot n m k = (sigmaRoot n m k)⁻¹ := by
  have hσ := sigmaRoot_pos hn hm k
  have hrel := boundR_eq_neg_div_boundQ_inv n m k hσ
  rw [boundR_sigmaRoot hn hm k] at hrel
  have hcoeff : -(1 / (sigmaRoot n m k) ^ (n + 1)) ≠ 0 :=
    neg_ne_zero.mpr (one_div_ne_zero (Real.rpow_pos_of_pos hσ _).ne')
  have hQ : boundQ n m k ((sigmaRoot n m k)⁻¹) = 0 := by
    have := (mul_eq_zero.mp hrel.symm).resolve_left hcoeff
    rwa [one_div] at this
  exact (tauRoot_unique hn hm k (inv_pos.mpr hσ) hQ).symm

/-- Dual form of Property 1: $\sigma_k = 1 / \tau_k$. -/
theorem sigmaRoot_eq_inv_tauRoot {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    sigmaRoot n m k = (tauRoot n m k)⁻¹ := by
  rw [tauRoot_eq_inv_sigmaRoot hn hm k, inv_inv]

/-- **Property 2** (Appendix C): for $j \neq k$, $\sigma_k < \tau_j$. -/
theorem sigmaRoot_lt_tauRoot {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {j k : Fin 3} (hjk : j ≠ k) :
    sigmaRoot n m k < tauRoot n m j := by
  have hτ := tauRoot_pos hn hm j
  have hR_eq : boundR n m k (tauRoot n m j) =
      (Dynamics.totalMass m / m k) *
        (1 / (1 + tauRoot n m j) ^ (n + 1) +
          ((Dynamics.totalMass m - m j - m k) / m j) * (1 / (tauRoot n m j) ^ (n + 1))) +
        boundQ n m j (tauRoot n m j) * (Dynamics.totalMass m / m k - 1) := by
    have hmk : m k ≠ 0 := (hm k).ne'
    have hmj : m j ≠ 0 := (hm j).ne'
    rw [boundR_def, boundQ_def]
    field_simp
    ring
  rw [boundQ_tauRoot hn hm j, zero_mul, add_zero] at hR_eq
  have hM : 0 < Dynamics.totalMass m :=
    Dynamics.totalMass_pos (by decide) hm
  have hmi : 0 < Dynamics.totalMass m - m j - m k := totalMass_sub_sub_pos hm hjk
  have hR_pos : 0 < boundR n m k (tauRoot n m j) := by
    rw [hR_eq]
    refine mul_pos (div_pos hM (hm k)) (add_pos ?_ ?_)
    · exact one_div_pos.mpr (Real.rpow_pos_of_pos (by linarith) _)
    · exact mul_pos (div_pos hmi (hm j)) (one_div_pos.mpr (Real.rpow_pos_of_pos hτ _))
  exact (zero_lt_boundR_iff hn hm k hτ).mp hR_pos

/-- **Property 3** (Appendix C, for $\sigma$): $\sigma_i < \sigma_j \iff m_i < m_j$. -/
theorem sigmaRoot_lt_sigmaRoot_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (i j : Fin 3) :
    sigmaRoot n m i < sigmaRoot n m j ↔ m i < m j := by
  have hσj := sigmaRoot_pos hn hm j
  have hdiff : boundR n m i (sigmaRoot n m j) =
      (m j - m i) * Dynamics.totalMass m / (m i * m j) := by
    calc boundR n m i (sigmaRoot n m j)
        = boundR n m i (sigmaRoot n m j) - boundR n m j (sigmaRoot n m j) := by
            rw [boundR_sigmaRoot hn hm j, sub_zero]
      _ = (Dynamics.totalMass m - m i) / m i - (Dynamics.totalMass m - m j) / m j := by
            rw [boundR_def, boundR_def]; ring
      _ = (m j - m i) * Dynamics.totalMass m / (m i * m j) := by
            have hmi : m i ≠ 0 := (hm i).ne'
            have hmj : m j ≠ 0 := (hm j).ne'
            field_simp
            ring
  rw [← zero_lt_boundR_iff hn hm i hσj, hdiff]
  have hM : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (by decide) hm
  have hden : 0 < m i * m j := mul_pos (hm i) (hm j)
  rw [div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_right hM, sub_pos]

/-- **Property 3** (Appendix C, for $\tau$): $\tau_j < \tau_i \iff m_i < m_j$. -/
theorem tauRoot_lt_tauRoot_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (i j : Fin 3) :
    tauRoot n m j < tauRoot n m i ↔ m i < m j := by
  rw [tauRoot_eq_inv_sigmaRoot hn hm j, tauRoot_eq_inv_sigmaRoot hn hm i,
    inv_lt_inv₀ (sigmaRoot_pos hn hm j) (sigmaRoot_pos hn hm i),
    sigmaRoot_lt_sigmaRoot_iff hn hm i j]

private lemma one_lt_two_rpow {n : ℝ} (hn : 0 < n) : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
  simpa using Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by linarith : 0 < n + 1)

private lemma boundR_one {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) (k : Fin 3) :
    boundR n m k 1 =
      (Dynamics.totalMass m - m k) / m k - ((2 : ℝ) ^ (n + 1) - 1) / (2 : ℝ) ^ (n + 1) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by linarith [one_lt_two_rpow hn]
  have hmk : m k ≠ 0 := (hm k).ne'
  rw [boundR_def, Real.one_rpow, show (1 + 1 : ℝ) = 2 by norm_num]
  field_simp
  ring

/-- **Property 4** (Appendix C, non-strict $\sigma$):
$\sigma_k \ge 1 \iff m_k \ge \frac{2^{n+1}}{2^{n+1}-1}(M - m_k)$. -/
theorem one_le_sigmaRoot_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    1 ≤ sigmaRoot n m k ↔
      (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (Dynamics.totalMass m - m k) ≤ m k := by
  have h2 := one_lt_two_rpow hn
  have h2sub : 0 < (2 : ℝ) ^ (n + 1) - 1 := sub_pos.mpr h2
  have h2pos : 0 < (2 : ℝ) ^ (n + 1) := by linarith
  have hiff : 1 ≤ sigmaRoot n m k ↔ boundR n m k 1 ≤ boundR n m k (sigmaRoot n m k) :=
    ((strictMonoOn_boundR hn m k).le_iff_le one_pos (sigmaRoot_pos hn hm k)).symm
  rw [hiff, boundR_sigmaRoot hn hm k, boundR_one hn hm k, sub_nonpos,
    div_le_div_iff₀ (hm k) h2pos]
  constructor <;> intro h
  · rw [div_mul_eq_mul_div, div_le_iff₀ h2sub]; nlinarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ h2sub] at h; nlinarith

/-- **Property 4** (Appendix C, non-strict $\tau$):
$\tau_k \le 1 \iff m_k \ge \frac{2^{n+1}}{2^{n+1}-1}(M - m_k)$. -/
theorem tauRoot_le_one_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    tauRoot n m k ≤ 1 ↔
      (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (Dynamics.totalMass m - m k) ≤ m k := by
  rw [tauRoot_eq_inv_sigmaRoot hn hm k, inv_le_one_iff₀,
    or_iff_right (not_le.mpr (sigmaRoot_pos hn hm k)), one_le_sigmaRoot_iff hn hm k]

/-- **Property 4** (Appendix C, strict $\sigma$):
$\sigma_k > 1 \iff m_k > \frac{2^{n+1}}{2^{n+1}-1}(M - m_k)$. -/
theorem one_lt_sigmaRoot_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    1 < sigmaRoot n m k ↔
      (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (Dynamics.totalMass m - m k) < m k := by
  have h2 := one_lt_two_rpow hn
  have h2sub : 0 < (2 : ℝ) ^ (n + 1) - 1 := sub_pos.mpr h2
  have h2pos : 0 < (2 : ℝ) ^ (n + 1) := by linarith
  have hiff : 1 < sigmaRoot n m k ↔ boundR n m k 1 < boundR n m k (sigmaRoot n m k) :=
    ((strictMonoOn_boundR hn m k).lt_iff_lt one_pos (sigmaRoot_pos hn hm k)).symm
  rw [hiff, boundR_sigmaRoot hn hm k, boundR_one hn hm k, sub_neg, div_lt_div_iff₀ (hm k) h2pos]
  constructor <;> intro h
  · rw [div_mul_eq_mul_div, div_lt_iff₀ h2sub]; nlinarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ h2sub] at h; nlinarith

/-- **Property 4** (Appendix C, strict $\tau$):
$\tau_k < 1 \iff m_k > \frac{2^{n+1}}{2^{n+1}-1}(M - m_k)$. -/
theorem tauRoot_lt_one_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    tauRoot n m k < 1 ↔
      (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (Dynamics.totalMass m - m k) < m k := by
  rw [tauRoot_eq_inv_sigmaRoot hn hm k, inv_lt_one_iff₀,
    or_iff_right (not_le.mpr (sigmaRoot_pos hn hm k)), one_lt_sigmaRoot_iff hn hm k]

private lemma sigmaRoot_le_one_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    sigmaRoot n m k ≤ 1 ↔
      m k ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (Dynamics.totalMass m - m k) := by
  rw [← not_lt, one_lt_sigmaRoot_iff hn hm k, not_lt]

private lemma one_le_tauRoot_iff {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (k : Fin 3) :
    1 ≤ tauRoot n m k ↔
      m k ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (Dynamics.totalMass m - m k) := by
  rw [← not_lt, tauRoot_lt_one_iff hn hm k, not_lt]

/-- **Property 5** (Section 6, for $\sigma$): for $j \neq k$,
$\sigma_k < (m_k / m_j)^{1/(n+1)}$. -/
theorem sigmaRoot_lt_rpow {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {j k : Fin 3} (hjk : j ≠ k) :
    sigmaRoot n m k < (m k / m j) ^ (1 / (n + 1)) := by
  set x := (m k / m j) ^ (1 / (n + 1))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (div_pos (hm k) (hm j)) _
  have hxp : x ^ (n + 1) = m k / m j := by
    dsimp [x]
    rw [one_div, Real.rpow_inv_rpow (div_pos (hm k) (hm j)).le (by linarith)]
  have hR : boundR n m k x =
      (Dynamics.totalMass m - m k - m j) / m k + 1 / (1 + x) ^ (n + 1) := by
    rw [boundR_def, hxp, one_div_div]
    ring
  have hmi : 0 < Dynamics.totalMass m - m k - m j := totalMass_sub_sub_pos hm hjk.symm
  have hR_pos : 0 < boundR n m k x := by
    rw [hR]
    exact add_pos (div_pos hmi (hm k))
      (one_div_pos.mpr (Real.rpow_pos_of_pos (by linarith) _))
  exact (zero_lt_boundR_iff hn hm k hx_pos).mp hR_pos

/-- **Property 5** (Section 6, for $\tau$): for $j \neq k$,
$(m_j / m_k)^{1/(n+1)} < \tau_k$. -/
theorem rpow_lt_tauRoot {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {j k : Fin 3} (hjk : j ≠ k) :
    (m j / m k) ^ (1 / (n + 1)) < tauRoot n m k := by
  have hsig := sigmaRoot_lt_rpow hn hm hjk
  have hinv := inv_lt_inv₀ (Real.rpow_pos_of_pos (div_pos (hm k) (hm j)) _)
    (sigmaRoot_pos hn hm k) |>.mpr hsig
  rw [← tauRoot_eq_inv_sigmaRoot hn hm k, ← Real.inv_rpow (div_pos (hm k) (hm j)).le,
    inv_div] at hinv
  exact hinv

/-- Counterexample refuting the misprinted inequality in Appendix C Property 5
(`main.tex` L832), which states $\tau_k < (m_j / m_k)^{1/(n+1)}$ instead of $>$. For $n = 1$,
$m = (1, 1, 1)$, $j = 0$, $k = 1$, we have $(1 / 1)^{1/2} = 1 < \tau_1$. -/
theorem erratum_appendixC_property5_counterexample :
    ¬ (tauRoot 1 ![1, 1, 1] 1 < (1 / 1 : ℝ) ^ (1 / (1 + 1 : ℝ))) := by
  have hm : ∀ i : Fin 3, 0 < (![1, 1, 1] : Fin 3 → ℝ) i := by
    intro i; fin_cases i <;> norm_num
  have hlt := rpow_lt_tauRoot one_pos hm (j := 0) (k := 1) (by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hlt
  exact not_lt_of_gt hlt

/-! ### Bounds on positive roots of `eulerFunc` -/

/-- Sign at $\sigma_3$: $E(\sigma_3) < 0$ (Eq. `hsigma3`). -/
theorem eulerFunc_sigmaRoot_neg {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerFunc n m (sigmaRoot n m 2) < 0 := by
  rw [eulerFunc_eq_boundQ_add_boundR n hm, boundR_sigmaRoot hn hm 2, mul_zero, add_zero]
  have hlt : sigmaRoot n m 2 < tauRoot n m 0 := sigmaRoot_lt_tauRoot hn hm (by decide)
  have hQ : boundQ n m 0 (sigmaRoot n m 2) < 0 :=
    (boundQ_lt_zero_iff hn hm 0 (sigmaRoot_pos hn hm 2)).mpr hlt
  exact mul_neg_of_pos_of_neg (hm 0) hQ

/-- Sign at $\tau_1$: $0 < E(\tau_1)$ (Eq. `htau1`). -/
theorem eulerFunc_tauRoot_pos {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    0 < eulerFunc n m (tauRoot n m 0) := by
  rw [eulerFunc_eq_boundQ_add_boundR n hm, boundQ_tauRoot hn hm 0, mul_zero, zero_add]
  have hlt : sigmaRoot n m 2 < tauRoot n m 0 := sigmaRoot_lt_tauRoot hn hm (by decide)
  have hR : 0 < boundR n m 2 (tauRoot n m 0) :=
    (zero_lt_boundR_iff hn hm 2 (tauRoot_pos hn hm 0)).mpr hlt
  exact mul_pos (mul_pos (hm 2) (tauRoot_pos hn hm 0)) hR

/-- Lower bound $\sigma_3 < \alpha$ for any positive root $\alpha$ of $E$. -/
theorem sigmaRoot_lt_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0 < m i) {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) :
    sigmaRoot n m 2 < α := by
  have hlt : eulerFunc n m (sigmaRoot n m 2) < eulerFunc n m α := by
    rw [hE]; exact eulerFunc_sigmaRoot_neg hn hm
  exact ((strictMonoOn_eulerFunc hn hm).lt_iff_lt (sigmaRoot_pos hn hm 2) hα).mp hlt

/-- Upper bound $\alpha < \tau_1$ for any positive root $\alpha$ of $E$. -/
theorem lt_tauRoot_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0 < m i) {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) :
    α < tauRoot n m 0 := by
  have hlt : eulerFunc n m α < eulerFunc n m (tauRoot n m 0) := by
    rw [hE]; exact eulerFunc_tauRoot_pos hn hm
  exact ((strictMonoOn_eulerFunc hn hm).lt_iff_lt hα (tauRoot_pos hn hm 0)).mp hlt

/-- Evaluation of $E$ at $x = 1$ (Eq. `Eone`). -/
theorem eulerFunc_one (n : ℝ) (m : Fin 3 → ℝ) :
    eulerFunc n m 1 = (m 0 - m 2) * (2 - 1 / (2 : ℝ) ^ (n + 1)) := by
  rw [eulerFunc_def, Real.one_rpow, show (1 + 1 : ℝ) = 2 by norm_num]
  ring

/-- Evaluation of $E$ at $x_L = (m_3 / m_1)^{1/(n+1)}$ (Eq. `ExL`). -/
theorem eulerFunc_xL {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) :
    eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) =
      ((((m 2 / m 0) ^ (1 / (n + 1))) ^ (n + 2) - 1) /
        ((m 2 / m 0) ^ (1 / (n + 1))) ^ (n + 1)) *
        (m 1 + m 2 / (1 + (m 2 / m 0) ^ (1 / (n + 1))) ^ (n + 1)) := by
  set xL := (m 2 / m 0) ^ (1 / (n + 1))
  have hxL_pos : 0 < xL := Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hxLp : xL ^ (n + 1) = m 2 / m 0 := by
    dsimp [xL]
    rw [one_div, Real.rpow_inv_rpow (div_pos (hm 2) (hm 0)).le (by linarith)]
  have hxLp2 : xL ^ (n + 2) = xL * (m 2 / m 0) := by
    rw [show n + 2 = 1 + (n + 1) by ring, Real.rpow_add hxL_pos, Real.rpow_one, hxLp]
  have hm0 : m 0 ≠ 0 := (hm 0).ne'
  have hm2 : m 2 ≠ 0 := (hm 2).ne'
  have h1x : (1 + xL) ^ (n + 1) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  rw [eulerFunc_def, totalMass_fin3, hxLp2, hxLp]
  field_simp
  ring

private lemma eulerFunc_one_factor_pos {n : ℝ} (hn : 0 < n) :
    0 < 2 - 1 / (2 : ℝ) ^ (n + 1) := by
  have h : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := one_lt_two_rpow hn
  have h1 : 1 / (2 : ℝ) ^ (n + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    exact h
  linarith

private lemma rpow_le_one_of_le {n : ℝ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≤ b) :
    (a / b) ^ (1 / (n + 1)) ≤ 1 :=
  Real.rpow_le_one (div_pos ha hb).le ((div_le_one hb).mpr hab) (by positivity)

private lemma rpow_lt_one_of_lt {n : ℝ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a < b) :
    (a / b) ^ (1 / (n + 1)) < 1 :=
  Real.rpow_lt_one (div_pos ha hb).le ((div_lt_one hb).mpr hab) (by positivity)

private lemma one_le_rpow_of_le {n : ℝ} (hn : 0 < n) {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    1 ≤ (a / b) ^ (1 / (n + 1)) :=
  Real.one_le_rpow ((one_le_div hb).mpr hab) (by positivity)

private lemma one_lt_rpow_of_lt {n : ℝ} (hn : 0 < n) {a b : ℝ} (hb : 0 < b) (hab : b < a) :
    1 < (a / b) ^ (1 / (n + 1)) :=
  Real.one_lt_rpow ((one_lt_div hb).mpr hab) (by positivity)

private lemma eulerFunc_xL_nonpos {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (hle : m 2 ≤ m 0) :
    eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) ≤ 0 := by
  set xL := (m 2 / m 0) ^ (1 / (n + 1))
  have hxL_pos : 0 < xL := Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hxL_le : xL ≤ 1 := rpow_le_one_of_le hn (hm 2) (hm 0) hle
  have hpow_le : xL ^ (n + 2) ≤ 1 :=
    Real.rpow_le_one hxL_pos.le hxL_le (by linarith)
  have hfac : 0 < m 1 + m 2 / (1 + xL) ^ (n + 1) :=
    add_pos (hm 1) (div_pos (hm 2) (Real.rpow_pos_of_pos (by linarith) _))
  rw [eulerFunc_xL hn hm]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hpow_le) (Real.rpow_pos_of_pos hxL_pos _).le)
    hfac.le

private lemma eulerFunc_xL_neg {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (hlt : m 2 < m 0) :
    eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) < 0 := by
  set xL := (m 2 / m 0) ^ (1 / (n + 1))
  have hxL_pos : 0 < xL := Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hxL_lt : xL < 1 := rpow_lt_one_of_lt hn (hm 2) (hm 0) hlt
  have hpow_lt : xL ^ (n + 2) < 1 :=
    Real.rpow_lt_one hxL_pos.le hxL_lt (by linarith)
  have hfac : 0 < m 1 + m 2 / (1 + xL) ^ (n + 1) :=
    add_pos (hm 1) (div_pos (hm 2) (Real.rpow_pos_of_pos (by linarith) _))
  rw [eulerFunc_xL hn hm]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (sub_neg.mpr hpow_lt) (Real.rpow_pos_of_pos hxL_pos _)) hfac

private lemma eulerFunc_xL_nonneg {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (hle : m 0 ≤ m 2) :
    0 ≤ eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) := by
  set xL := (m 2 / m 0) ^ (1 / (n + 1))
  have hxL_pos : 0 < xL := Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hxL_ge : 1 ≤ xL := one_le_rpow_of_le hn (hm 0) hle
  have hpow_ge : 1 ≤ xL ^ (n + 2) := Real.one_le_rpow hxL_ge (by linarith)
  have hfac : 0 < m 1 + m 2 / (1 + xL) ^ (n + 1) :=
    add_pos (hm 1) (div_pos (hm 2) (Real.rpow_pos_of_pos (by linarith) _))
  rw [eulerFunc_xL hn hm]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hpow_ge) (Real.rpow_pos_of_pos hxL_pos _).le)
    hfac.le

private lemma eulerFunc_xL_pos {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    (hlt : m 0 < m 2) :
    0 < eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) := by
  set xL := (m 2 / m 0) ^ (1 / (n + 1))
  have hxL_pos : 0 < xL := Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hxL_gt : 1 < xL := one_lt_rpow_of_lt hn (hm 0) hlt
  have hpow_gt : 1 < xL ^ (n + 2) := Real.one_lt_rpow hxL_gt (by linarith)
  have hfac : 0 < m 1 + m 2 / (1 + xL) ^ (n + 1) :=
    add_pos (hm 1) (div_pos (hm 2) (Real.rpow_pos_of_pos (by linarith) _))
  rw [eulerFunc_xL hn hm]
  exact mul_pos (div_pos (sub_pos.mpr hpow_gt) (Real.rpow_pos_of_pos hxL_pos _)) hfac

/-- Preliminary lower bound $(m_3 / m_1)^{1/(n+1)} \le \alpha$ when $m_1 \ge m_3$
(Eq. `bound`). -/
theorem rpow_le_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) (hle : m 2 ≤ m 0) :
    (m 2 / m 0) ^ (1 / (n + 1)) ≤ α := by
  have hxL_pos : 0 < (m 2 / m 0) ^ (1 / (n + 1)) :=
    Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hExL : eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) ≤ eulerFunc n m α := by
    rw [hE]; exact eulerFunc_xL_nonpos hn hm hle
  exact ((strictMonoOn_eulerFunc hn hm).le_iff_le hxL_pos hα).mp hExL

/-- Strict lower bound $(m_3 / m_1)^{1/(n+1)} < \alpha$ when $m_1 > m_3$. -/
theorem rpow_lt_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) (hlt : m 2 < m 0) :
    (m 2 / m 0) ^ (1 / (n + 1)) < α := by
  have hxL_pos : 0 < (m 2 / m 0) ^ (1 / (n + 1)) :=
    Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hExL : eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) < eulerFunc n m α := by
    rw [hE]; exact eulerFunc_xL_neg hn hm hlt
  exact ((strictMonoOn_eulerFunc hn hm).lt_iff_lt hxL_pos hα).mp hExL

/-- Preliminary upper bound $\alpha \le 1$ when $m_1 \ge m_3$ (Eq. `bound`). -/
theorem le_one_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) (hle : m 2 ≤ m 0) :
    α ≤ 1 := by
  have hE1 : eulerFunc n m α ≤ eulerFunc n m 1 := by
    rw [hE, eulerFunc_one]
    exact mul_nonneg (sub_nonneg.mpr hle) (eulerFunc_one_factor_pos hn).le
  exact ((strictMonoOn_eulerFunc hn hm).le_iff_le hα one_pos).mp hE1

/-- Preliminary lower bound $1 \le \alpha$ when $m_3 \ge m_1$. -/
theorem one_le_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) (hle : m 0 ≤ m 2) :
    1 ≤ α := by
  have hE1 : eulerFunc n m 1 ≤ eulerFunc n m α := by
    rw [hE, eulerFunc_one]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (eulerFunc_one_factor_pos hn).le
  exact ((strictMonoOn_eulerFunc hn hm).le_iff_le one_pos hα).mp hE1

/-- Preliminary upper bound $\alpha \le (m_3 / m_1)^{1/(n+1)}$ when $m_3 \ge m_1$. -/
theorem le_rpow_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) (hle : m 0 ≤ m 2) :
    α ≤ (m 2 / m 0) ^ (1 / (n + 1)) := by
  have hxL_pos : 0 < (m 2 / m 0) ^ (1 / (n + 1)) :=
    Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hExL : eulerFunc n m α ≤ eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) := by
    rw [hE]; exact eulerFunc_xL_nonneg hn hm hle
  exact ((strictMonoOn_eulerFunc hn hm).le_iff_le hα hxL_pos).mp hExL

/-- Strict upper bound $\alpha < (m_3 / m_1)^{1/(n+1)}$ when $m_3 > m_1$. -/
theorem lt_rpow_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) (hlt : m 0 < m 2) :
    α < (m 2 / m 0) ^ (1 / (n + 1)) := by
  have hxL_pos : 0 < (m 2 / m 0) ^ (1 / (n + 1)) :=
    Real.rpow_pos_of_pos (div_pos (hm 2) (hm 0)) _
  have hExL : eulerFunc n m α < eulerFunc n m ((m 2 / m 0) ^ (1 / (n + 1))) := by
    rw [hE]; exact eulerFunc_xL_pos hn hm hlt
  exact ((strictMonoOn_eulerFunc hn hm).lt_iff_lt hα hxL_pos).mp hExL

private lemma one_lt_two_rpow_ratio {n : ℝ} (hn : 0 < n) :
    1 < (2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) - 1) := by
  have h2 := one_lt_two_rpow hn
  rw [one_lt_div (sub_pos.mpr h2)]
  linarith

/-- **Four-case bound, Case 1** (open interval): if $m_1 > \frac{2^{n+1}}{2^{n+1}-1}(m_3 + m_2)$,
then any positive root $\alpha$ of $E$ lies in $\bigl((m_3/m_1)^{1/(n+1)}, \tau_1\bigr)$
(and $\tau_1 < 1$). -/
theorem eulerAlpha_mem_Ioo_case1 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0)
    (h1 : (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 2 + m 1) < m 0) :
    α ∈ Set.Ioo ((m 2 / m 0) ^ (1 / (n + 1))) (tauRoot n m 0) := by
  have hratio : 1 < (2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) - 1) := one_lt_two_rpow_ratio hn
  have hm_lt : m 2 < m 0 := by
    have hmul : 1 * (m 2 + m 1) <
        ((2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) - 1)) * (m 2 + m 1) :=
      mul_lt_mul_of_pos_right hratio (add_pos (hm 2) (hm 1))
    linarith [hm 1]
  exact ⟨rpow_lt_of_eulerFunc_eq_zero hn hm hα hE hm_lt,
    lt_tauRoot_of_eulerFunc_eq_zero hn hm hα hE⟩

/-- **Four-case bound, Case 1** (closed interval, Section 6 Case 1). -/
theorem eulerAlpha_mem_Icc_case1 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0)
    (h1 : (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 2 + m 1) < m 0) :
    α ∈ Set.Icc ((m 2 / m 0) ^ (1 / (n + 1))) (tauRoot n m 0) :=
  Set.Ioo_subset_Icc_self (eulerAlpha_mem_Ioo_case1 hn hm hα hE h1)

/-- **Four-case bound, Case 2** (Section 6 Case 2): if
$m_3 \le m_1 \le \frac{2^{n+1}}{2^{n+1}-1}(m_3 + m_2)$, then
$\alpha \in \bigl[(m_3/m_1)^{1/(n+1)}, 1\bigr]$. -/
theorem eulerAlpha_mem_Icc_case2 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0)
    (h1 : m 0 ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 2 + m 1)) (h2 : m 2 ≤ m 0) :
    α ∈ Set.Icc ((m 2 / m 0) ^ (1 / (n + 1))) 1 := by
  have h1' : m 0 ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (Dynamics.totalMass m - m 0) := by
    rw [totalMass_sub_zero]; linarith
  have hτ : 1 ≤ tauRoot n m 0 := (one_le_tauRoot_iff hn hm 0).mpr h1'
  have hmin : α ≤ min 1 (tauRoot n m 0) :=
    le_min (le_one_of_eulerFunc_eq_zero hn hm hα hE h2)
      (lt_tauRoot_of_eulerFunc_eq_zero hn hm hα hE).le
  rw [min_eq_left hτ] at hmin
  exact ⟨rpow_le_of_eulerFunc_eq_zero hn hm hα hE h2, hmin⟩

/-- **Four-case bound, Case 3** (Section 6 Case 3): if
$m_1 \le m_3 \le \frac{2^{n+1}}{2^{n+1}-1}(m_1 + m_2)$, then
$\alpha \in \bigl[1, (m_3/m_1)^{1/(n+1)}\bigr]$. -/
theorem eulerAlpha_mem_Icc_case3 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0)
    (h1 : m 2 ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 0 + m 1)) (h2 : m 0 ≤ m 2) :
    α ∈ Set.Icc 1 ((m 2 / m 0) ^ (1 / (n + 1))) := by
  have h1' : m 2 ≤ (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (Dynamics.totalMass m - m 2) := by
    rw [totalMass_sub_two]; exact h1
  have hσ : sigmaRoot n m 2 ≤ 1 := (sigmaRoot_le_one_iff hn hm 2).mpr h1'
  have hmax : max 1 (sigmaRoot n m 2) ≤ α :=
    max_le (one_le_of_eulerFunc_eq_zero hn hm hα hE h2)
      (sigmaRoot_lt_of_eulerFunc_eq_zero hn hm hα hE).le
  rw [max_eq_left hσ] at hmax
  exact ⟨hmax, le_rpow_of_eulerFunc_eq_zero hn hm hα hE h2⟩

/-- **Four-case bound, Case 4** (open interval): if $m_3 > \frac{2^{n+1}}{2^{n+1}-1}(m_1 + m_2)$,
then any positive root $\alpha$ of $E$ lies in $\bigl(\sigma_3, (m_3/m_1)^{1/(n+1)}\bigr)$. -/
theorem eulerAlpha_mem_Ioo_case4 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0)
    (h1 : (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 0 + m 1) < m 2) :
    α ∈ Set.Ioo (sigmaRoot n m 2) ((m 2 / m 0) ^ (1 / (n + 1))) := by
  have hratio : 1 < (2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) - 1) := one_lt_two_rpow_ratio hn
  have hm_lt : m 0 < m 2 := by
    have hmul : 1 * (m 0 + m 1) <
        ((2 : ℝ) ^ (n + 1) / ((2 : ℝ) ^ (n + 1) - 1)) * (m 0 + m 1) :=
      mul_lt_mul_of_pos_right hratio (add_pos (hm 0) (hm 1))
    linarith [hm 1]
  exact ⟨sigmaRoot_lt_of_eulerFunc_eq_zero hn hm hα hE,
    lt_rpow_of_eulerFunc_eq_zero hn hm hα hE hm_lt⟩

/-- **Four-case bound, Case 4** (closed interval, Section 6 Case 4). -/
theorem eulerAlpha_mem_Icc_case4 {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i)
    {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0)
    (h1 : (2 ^ (n + 1) / (2 ^ (n + 1) - 1)) * (m 0 + m 1) < m 2) :
    α ∈ Set.Icc (sigmaRoot n m 2) ((m 2 / m 0) ^ (1 / (n + 1))) :=
  Set.Ioo_subset_Icc_self (eulerAlpha_mem_Ioo_case4 hn hm hα hE h1)

/-- Global lower bound $\min\bigl((m_3/m_1)^{1/(n+1)}, (m_1/m_3)^{1/(n+1)}\bigr) \le \alpha$
(Section 6 L538). -/
theorem min_rpow_le_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0 < m i) {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) :
    min ((m 2 / m 0) ^ (1 / (n + 1))) ((m 0 / m 2) ^ (1 / (n + 1))) ≤ α := by
  rcases le_total (m 2) (m 0) with h | h
  · exact le_trans (min_le_left _ _) (rpow_le_of_eulerFunc_eq_zero hn hm hα hE h)
  · exact le_trans (min_le_right _ _)
      (le_trans (rpow_le_one_of_le hn (hm 0) (hm 2) h)
        (one_le_of_eulerFunc_eq_zero hn hm hα hE h))

/-- Global upper bound $\alpha \le \max\bigl((m_3/m_1)^{1/(n+1)}, (m_1/m_3)^{1/(n+1)}\bigr)$
(Section 6 L538). -/
theorem le_max_rpow_of_eulerFunc_eq_zero {n : ℝ} (hn : 0 < n) {m : Fin 3 → ℝ}
    (hm : ∀ i, 0 < m i) {α : ℝ} (hα : 0 < α) (hE : eulerFunc n m α = 0) :
    α ≤ max ((m 2 / m 0) ^ (1 / (n + 1))) ((m 0 / m 2) ^ (1 / (n + 1))) := by
  rcases le_total (m 2) (m 0) with h | h
  · exact le_trans (le_one_of_eulerFunc_eq_zero hn hm hα hE h)
      (le_trans (one_le_rpow_of_le hn (hm 2) h) (le_max_right _ _))
  · exact le_trans (le_rpow_of_eulerFunc_eq_zero hn hm hα hE h) (le_max_left _ _)

/-! ### Newtonian ($n = 1$) summary bounds (Section 8) -/

private lemma two_rpow_ratio_one :
    ((2 : ℝ) ^ ((1 : ℝ) + 1) / ((2 : ℝ) ^ ((1 : ℝ) + 1) - 1)) = 4 / 3 := by
  norm_num

private lemma rpow_one_half_eq_sqrt (x : ℝ) :
    x ^ (1 / ((1 : ℝ) + 1)) = Real.sqrt x := by
  rw [show (1 : ℝ) / (1 + 1) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

/-- Newtonian ($n = 1$) summary, Case 1 (open interval): if $m_1 > \frac{4}{3}(m_3 + m_2)$, then
$\alpha \in \bigl(\sqrt{m_3 / m_1}, \tau_1\bigr)$. -/
theorem eulerAlpha_mem_Ioo_newtonian_case1 {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {α : ℝ}
    (hα : 0 < α) (hE : eulerFunc 1 m α = 0) (h1 : (4 / 3 : ℝ) * (m 2 + m 1) < m 0) :
    α ∈ Set.Ioo (Real.sqrt (m 2 / m 0)) (tauRoot 1 m 0) := by
  rw [← two_rpow_ratio_one] at h1
  have h := eulerAlpha_mem_Ioo_case1 one_pos hm hα hE h1
  rwa [rpow_one_half_eq_sqrt] at h

/-- Newtonian ($n = 1$) summary, Case 1 (closed interval). -/
theorem eulerAlpha_mem_Icc_newtonian_case1 {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {α : ℝ}
    (hα : 0 < α) (hE : eulerFunc 1 m α = 0) (h1 : (4 / 3 : ℝ) * (m 2 + m 1) < m 0) :
    α ∈ Set.Icc (Real.sqrt (m 2 / m 0)) (tauRoot 1 m 0) :=
  Set.Ioo_subset_Icc_self (eulerAlpha_mem_Ioo_newtonian_case1 hm hα hE h1)

/-- Newtonian ($n = 1$) summary, Case 2: if $m_3 \le m_1 \le \frac{4}{3}(m_3 + m_2)$, then
$\alpha \in \bigl[\sqrt{m_3 / m_1}, 1\bigr]$. -/
theorem eulerAlpha_mem_Icc_newtonian_case2 {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {α : ℝ}
    (hα : 0 < α) (hE : eulerFunc 1 m α = 0)
    (h1 : m 0 ≤ (4 / 3 : ℝ) * (m 2 + m 1)) (h2 : m 2 ≤ m 0) :
    α ∈ Set.Icc (Real.sqrt (m 2 / m 0)) 1 := by
  rw [← two_rpow_ratio_one] at h1
  have h := eulerAlpha_mem_Icc_case2 one_pos hm hα hE h1 h2
  rwa [rpow_one_half_eq_sqrt] at h

/-- Newtonian ($n = 1$) summary, Case 3: if $m_1 \le m_3 \le \frac{4}{3}(m_1 + m_2)$, then
$\alpha \in \bigl[1, \sqrt{m_3 / m_1}\bigr]$. -/
theorem eulerAlpha_mem_Icc_newtonian_case3 {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {α : ℝ}
    (hα : 0 < α) (hE : eulerFunc 1 m α = 0)
    (h1 : m 2 ≤ (4 / 3 : ℝ) * (m 0 + m 1)) (h2 : m 0 ≤ m 2) :
    α ∈ Set.Icc 1 (Real.sqrt (m 2 / m 0)) := by
  rw [← two_rpow_ratio_one] at h1
  have h := eulerAlpha_mem_Icc_case3 one_pos hm hα hE h1 h2
  rwa [rpow_one_half_eq_sqrt] at h

/-- Newtonian ($n = 1$) summary, Case 4 (open interval): if $m_3 > \frac{4}{3}(m_1 + m_2)$, then
$\alpha \in \bigl(\sigma_3, \sqrt{m_3 / m_1}\bigr)$. -/
theorem eulerAlpha_mem_Ioo_newtonian_case4 {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {α : ℝ}
    (hα : 0 < α) (hE : eulerFunc 1 m α = 0) (h1 : (4 / 3 : ℝ) * (m 0 + m 1) < m 2) :
    α ∈ Set.Ioo (sigmaRoot 1 m 2) (Real.sqrt (m 2 / m 0)) := by
  rw [← two_rpow_ratio_one] at h1
  have h := eulerAlpha_mem_Ioo_case4 one_pos hm hα hE h1
  rwa [rpow_one_half_eq_sqrt] at h

/-- Newtonian ($n = 1$) summary, Case 4 (closed interval). -/
theorem eulerAlpha_mem_Icc_newtonian_case4 {m : Fin 3 → ℝ} (hm : ∀ i, 0 < m i) {α : ℝ}
    (hα : 0 < α) (hE : eulerFunc 1 m α = 0) (h1 : (4 / 3 : ℝ) * (m 0 + m 1) < m 2) :
    α ∈ Set.Icc (sigmaRoot 1 m 2) (Real.sqrt (m 2 / m 0)) :=
  Set.Ioo_subset_Icc_self (eulerAlpha_mem_Ioo_newtonian_case4 hm hα hE h1)

end Papers.arxiv_2410_14737

end
