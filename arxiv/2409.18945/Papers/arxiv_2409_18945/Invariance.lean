module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Wu Fung, Levon Nurbekyan, "Mean-Field
   Control Barrier Functions: A Framework for Real-Time Swarm Control", arXiv:2409.18945 (v1),
   https://arxiv.org/abs/2409.18945. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18945.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Forward Invariance, Safe Policy Characterization, and Convexity

Formalization of the core theoretical results in Sections II and III-B of Samy Wu Fung and
Levon Nurbekyan, *Mean-Field Control Barrier Functions: A Framework for Real-Time Swarm Control*
(`arXiv:2409.18945v1`):

- **Nagumo-type barrier comparison theorem** (Theorem 1, `main_v1.tex:323-340`): if
  $\alpha : \mathbb{R} \to \mathbb{R}$ is strictly increasing with $\alpha(0) = 0$,
  $\omega(0) \ge 0$, and $\omega'(s) \ge -\alpha(\omega(s))$ for all $s \ge 0$, then
  $\omega(s) \ge 0$ for all $s \ge 0$.
- **Single-agent forward invariance** (`eq:h>=0`, `eq:cbf_condition`, `main_v1.tex:178-187`).
- **Divergence integration by parts on Euclidean space** (`main_v1.tex:357-375`): compactly
  supported $C^1$ vector fields satisfy $\int_{\mathbb{R}^d} \mathrm{div}(u)\,dx = 0$ and
  $\int_{\mathbb{R}^d} \varphi \mathrm{div}(u)\,dx = -\int_{\mathbb{R}^d}
  \langle \nabla \varphi, u \rangle\,dx$.
- **Safe policy equivalence** (`\label{thm:main_inclusion}`, `main_v1.tex:343-356`):
  $\frac{d}{ds}\mathcal{H}(s, \rho(s)) \ge -\alpha(\mathcal{H}(s, \rho(s)))$ for all $s \ge 0$
  if and only if $q(s, \cdot) \in \mathcal{K}_{\mathrm{CBF}}(s, \rho(s))$ for all $s \ge 0$.
- **Control-affine characterization and convexity** (`eq:K_CBF_lin`, Remark 1,
  `main_v1.tex:420-435`).

## Main declarations

- `Papers.arxiv_2409_18945.omega_nonneg_of_hasDerivAt_ge_neg_comp`
- `Papers.arxiv_2409_18945.mfCbf_barrier_nonneg`
- `Papers.arxiv_2409_18945.singleAgentCbf_traj_nonneg`
- `Papers.arxiv_2409_18945.integral_spatialDiv_eq_zero_of_hasCompactSupport`
- `Papers.arxiv_2409_18945.integral_mul_spatialDiv_eq_neg_integral_inner_spatialGrad`
- `Papers.arxiv_2409_18945.mfCbf_condition_iff_mem_safePolicySet`
- `Papers.arxiv_2409_18945.mfCbf_density_condition_iff_mem_safePolicySet`
- `Papers.arxiv_2409_18945.mfCbf_safe_of_policy_mem_safePolicySet`
- `Papers.arxiv_2409_18945.mem_mfCbfSafePolicySet_controlAffine_iff`
- `Papers.arxiv_2409_18945.convex_mfCbfSafePolicySet_controlAffine`
- `Papers.arxiv_2409_18945.convex_admissibleMfCbfPolicySet_controlAffine`

## Source correspondence

- `main_v1.tex:178-187` (`eq:h>=0`, `eq:cbf_condition`): `singleAgentCbf_traj_nonneg`.
- `main_v1.tex:323-340` (Theorem 1): `omega_nonneg_of_hasDerivAt_ge_neg_comp`,
  `mfCbf_barrier_nonneg`.
- `main_v1.tex:343-356`: `mfCbf_condition_iff_mem_safePolicySet`,
  `mfCbf_density_condition_iff_mem_safePolicySet`, `mfCbf_safe_of_policy_mem_safePolicySet`.
- `main_v1.tex:357-375` (Remark & integration by parts):
  `integral_spatialDiv_eq_zero_of_hasCompactSupport`,
  `integral_mul_spatialDiv_eq_neg_integral_inner_spatialGrad`.
- `main_v1.tex:420-435` (`eq:K_CBF_lin` & Remark 1): `mem_mfCbfSafePolicySet_controlAffine_iff`,
  `convex_mfCbfSafePolicySet_controlAffine`, `convex_admissibleMfCbfPolicySet_controlAffine`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2409_18945

/-! ### Nagumo Comparison Theorem (Theorem 1) and Single-Agent Invariance -/

section ComparisonTheorem

/-- **MF-CBF Barrier Comparison Theorem (generalized derivative form)**:
if `α : ℝ → ℝ` is strictly increasing with `α 0 = 0`, `0 ≤ ω 0`, and `ω` is differentiable on
`[0, ∞)` with `ω'(s) ≥ -α(ω(s))` for all `s ≥ 0`, then `ω(s) ≥ 0` for all `s ≥ 0`. -/
theorem omega_nonneg_of_hasDerivAt_ge_neg_comp {ω ω' α : ℝ → ℝ}
    (hα : IsBarrierComparisonFn α) (hω0 : 0 ≤ ω 0)
    (hderiv : ∀ s ∈ Ici (0 : ℝ), HasDerivAt ω (ω' s) s)
    (hineq : ∀ s ∈ Ici (0 : ℝ), -α (ω s) ≤ ω' s) :
    ∀ s ∈ Ici (0 : ℝ), 0 ≤ ω s := by
  by_contra hnot
  push Not at hnot
  obtain ⟨s₁, hs₁, hωs₁⟩ := hnot
  have hs₁_pos : 0 < s₁ := by
    refine lt_of_le_of_ne hs₁ ?_
    rintro rfl
    linarith
  have hω_cont : ContinuousOn ω (Ici 0) :=
    fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt
  let A : Set ℝ := {t ∈ Icc 0 s₁ | ∀ r ∈ Ioc t s₁, ω r < 0}
  have hs₁A : s₁ ∈ A := ⟨⟨hs₁, le_rfl⟩, fun r hr ↦ False.elim (not_lt.mpr hr.2 hr.1)⟩
  have hAne : A.Nonempty := ⟨s₁, hs₁A⟩
  have hAbdd : BddBelow A := ⟨0, fun t ht ↦ ht.1.1⟩
  let a : ℝ := sInf A
  have ha_nonneg : 0 ≤ a := le_csInf hAne fun t ht ↦ ht.1.1
  have ha_le : a ≤ s₁ := csInf_le hAbdd hs₁A
  have hr_neg : ∀ r ∈ Ioc a s₁, ω r < 0 := by
    intro r hr
    obtain ⟨t, htA, htr⟩ := exists_lt_of_csInf_lt hAne hr.1
    exact htA.2 r ⟨htr, hr.2⟩
  have ha_lt : a < s₁ := by
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hderiv s₁ hs₁).continuousAt
      (-ω s₁) (neg_pos.mpr hωs₁)
    let t₀ : ℝ := max 0 (s₁ - δ / 2)
    have ht₀A : t₀ ∈ A := by
      refine ⟨⟨le_max_left _ _, max_le hs₁ (by linarith)⟩, fun r hr ↦ ?_⟩
      have hdist : dist r s₁ < δ := by
        rw [Real.dist_eq, abs_lt]
        have : s₁ - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
        constructor <;> linarith [hr.2]
      have hsub := hδ hdist
      rw [Real.dist_eq, abs_lt] at hsub
      linarith
    exact lt_of_le_of_lt (csInf_le hAbdd ht₀A) (max_lt hs₁_pos (by linarith))
  have hωa_le : ω a ≤ 0 := by
    let g : ℕ → ℝ := fun n ↦ a + (s₁ - a) / ((n : ℝ) + 1)
    have hg_mem : ∀ n : ℕ, g n ∈ Ioc a s₁ := by
      intro n
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      refine ⟨?_, ?_⟩
      · dsimp [g]
        have : 0 < (s₁ - a) / ((n : ℝ) + 1) := div_pos (by linarith) hpos
        linarith
      · dsimp [g]
        have hle1 : (s₁ - a) / ((n : ℝ) + 1) ≤ s₁ - a :=
          div_le_self (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) n])
        linarith
    have hg_tendsto : Tendsto g atTop (𝓝 a) := by
      have hlim : Tendsto (fun n : ℕ ↦ a + (s₁ - a) / ((n : ℝ) + 1)) atTop (𝓝 (a + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [g] using hlim
    have hg_within : Tendsto g atTop (𝓝[Ici 0] a) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within g hg_tendsto
        (Eventually.of_forall fun n ↦ ha_nonneg.trans (hg_mem n).1.le)
    exact le_of_tendsto' ((hω_cont a ha_nonneg).tendsto.comp hg_within)
      fun n ↦ (hr_neg (g n) (hg_mem n)).le
  have hωa_ge : 0 ≤ ω a := by
    by_contra hωa_neg
    push Not at hωa_neg
    have ha_pos : 0 < a := by
      refine lt_of_le_of_ne ha_nonneg ?_
      intro ha0
      rw [← ha0] at hωa_neg
      linarith
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hderiv a ha_nonneg).continuousAt
      (-ω a) (neg_pos.mpr hωa_neg)
    let t₁ : ℝ := max 0 (a - δ / 2)
    have ht₁A : t₁ ∈ A := by
      refine ⟨⟨le_max_left _ _, (max_lt ha_pos (by linarith)).le.trans ha_le⟩, fun r hr ↦ ?_⟩
      by_cases hra : r ≤ a
      · have hdist : dist r a < δ := by
          rw [Real.dist_eq, abs_lt]
          have : a - δ / 2 < r := lt_of_le_of_lt (le_max_right _ _) hr.1
          constructor <;> linarith
        have hsub := hδ hdist
        rw [Real.dist_eq, abs_lt] at hsub
        linarith
      · push Not at hra
        exact hr_neg r ⟨hra, hr.2⟩
    have : a ≤ t₁ := csInf_le hAbdd ht₁A
    have : t₁ < a := max_lt ha_pos (by linarith)
    linarith
  have hωa : ω a = 0 := le_antisymm hωa_le hωa_ge
  have hmono : MonotoneOn ω (Icc a s₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a s₁)
      (hω_cont.mono fun x hx ↦ ha_nonneg.trans hx.1)
      (fun x hx ↦ (hderiv x (ha_nonneg.trans (interior_subset hx).1)).hasDerivWithinAt)
      (fun x hx ↦ ?_)
    rw [interior_Icc] at hx
    have hx_neg : ω x < 0 := hr_neg x ⟨hx.1, hx.2.le⟩
    have hpos : 0 < -α (ω x) := hα.neg_pos_of_neg hx_neg
    exact hpos.le.trans (hineq x (ha_nonneg.trans hx.1.le))
  have : ω a ≤ ω s₁ := hmono ⟨le_rfl, ha_le⟩ ⟨ha_le, le_rfl⟩ ha_le
  linarith

/-- **Theorem 1 (`main_v1.tex:323-325`)**: Let `α ∈ C(ℝ)` be strictly increasing with `α(0) = 0`,
and let `ω(s) = H(s, ρ(s))` be differentiable on `[0, ∞)` with `ω(0) ≥ 0` and
`ω'(s) ≥ -α(ω(s))` for all `s ≥ 0`. Then `H(s, ρ(s)) ≥ 0` for all `s ≥ 0`. -/
theorem mfCbf_barrier_nonneg {M : Type*} {α : ℝ → ℝ}
    (hα : IsContinuousBarrierComparisonFn α)
    {H : ℝ → M → ℝ} {ρ : ℝ → M}
    (hω_diff : ∀ s ∈ Ici (0 : ℝ), DifferentiableAt ℝ (fun t ↦ H t (ρ t)) s)
    (hω0 : 0 ≤ H 0 (ρ 0))
    (hineq : ∀ s ∈ Ici (0 : ℝ), -α (H s (ρ s)) ≤ deriv (fun t ↦ H t (ρ t)) s) :
    ∀ s ∈ Ici (0 : ℝ), 0 ≤ H s (ρ s) :=
  omega_nonneg_of_hasDerivAt_ge_neg_comp hα.toIsBarrierComparisonFn hω0
    (fun s hs ↦ (hω_diff s hs).hasDerivAt) hineq

/-- **Single-agent CBF forward invariance (`eq:h>=0`, `eq:cbf_condition`, `main_v1.tex:178-187`)**:
along a trajectory `z` solving `∂_s z(s) = f(s, z(s), u(s))` on `[t, ∞)`, if `h(z(t)) ≥ 0` and
`u(s) ∈ singleAgentCbfSet h f α U s (z(s))` for all `s ≥ t`, then `h(z(s)) ≥ 0` for all
`s ≥ t`. -/
theorem singleAgentCbf_traj_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {f : ℝ → E → F → E} {α : ℝ → ℝ} {U : Set F}
    {z : ℝ → E} {u : ℝ → F} {t : ℝ}
    (hα : IsBarrierComparisonFn α)
    (hh_diff : ∀ s ∈ Ici t, DifferentiableAt ℝ h (z s))
    (hz : IsTrajSolution f z u (Ici t))
    (h0 : 0 ≤ h (z t))
    (hcbf : ∀ s ∈ Ici t, u s ∈ singleAgentCbfSet h f α U s (z s)) :
    ∀ s ∈ Ici t, 0 ≤ h (z s) := by
  let ω : ℝ → ℝ := fun τ ↦ h (z (t + τ))
  let ω' : ℝ → ℝ := fun τ ↦ fderiv ℝ h (z (t + τ)) (f (t + τ) (z (t + τ)) (u (t + τ)))
  have hω_nonneg : ∀ τ ∈ Ici (0 : ℝ), 0 ≤ ω τ := by
    refine omega_nonneg_of_hasDerivAt_ge_neg_comp (ω' := ω') hα (by simpa [ω] using h0) ?_ ?_
    · intro τ hτ
      have hmem : t + τ ∈ Ici t := by dsimp [Ici]; linarith [show (0 : ℝ) ≤ τ from hτ]
      have hshift : HasDerivAt (fun r : ℝ ↦ t + r) 1 τ := (hasDerivAt_id τ).const_add t
      have hz_shift : HasDerivAt (fun r : ℝ ↦ z (t + r)) (f (t + τ) (z (t + τ)) (u (t + τ))) τ := by
        simpa [Function.comp_def] using (hz (t + τ) hmem).scomp τ hshift
      exact (hh_diff (t + τ) hmem).hasFDerivAt.comp_hasDerivAt τ hz_shift
    · intro τ hτ
      have hmem : t + τ ∈ Ici t := by dsimp [Ici]; linarith [show (0 : ℝ) ≤ τ from hτ]
      exact (hcbf (t + τ) hmem).2
  intro s hs
  have hsub : s - t ∈ Ici (0 : ℝ) := sub_nonneg.mpr hs
  have := hω_nonneg (s - t) hsub
  simpa [ω, add_sub_cancel] using this

end ComparisonTheorem

/-! ### Sharpness Counterexamples for Theorem 1 -/

section ComparisonSharpness

/-- Sharpness of `ω(0) ≥ 0`: `ω(s) = -exp(-s)` satisfies `ω'(s) = -ω(s)` with `α = id`, yet
`ω(s) < 0` for all `s ≥ 0` when `ω(0) = -1 < 0`. -/
theorem not_omega_nonneg_of_neg_init :
    ∃ ω : ℝ → ℝ,
      IsContinuousBarrierComparisonFn (id : ℝ → ℝ) ∧
      (∀ s : ℝ, HasDerivAt ω (-id (ω s)) s) ∧
      ω 0 < 0 ∧
      ∀ s : ℝ, ω s < 0 := by
  refine ⟨-(fun s ↦ Real.exp (-s)), isContinuousBarrierComparisonFn_id, fun s ↦ ?_,
    by simp, fun s ↦ neg_lt_zero.mpr (Real.exp_pos _)⟩
  have h1 : HasDerivAt (-id) (-1) s := (hasDerivAt_id s).neg
  have h2 := (Real.hasDerivAt_exp (-s)).comp s h1
  have h3 := h2.neg
  simpa [Function.comp_def] using h3

/-- Sharpness of `α(0) = 0`: `ω(s) = -s` satisfies `ω'(s) = -1 = -α(ω(s))` with `α(r) = 1`
(strictly increasing fails / `α(0) ≠ 0`) and `ω(0) = 0`, yet `ω(1) = -1 < 0`. -/
theorem not_omega_nonneg_of_alpha_zero_ne :
    ∃ ω : ℝ → ℝ,
      (∀ s : ℝ, HasDerivAt ω (-(fun _ : ℝ ↦ (1 : ℝ)) (ω s)) s) ∧
      0 ≤ ω 0 ∧
      ω 1 < 0 := by
  refine ⟨-id, fun s ↦ ?_, by simp, by norm_num⟩
  simpa using (hasDerivAt_id s).neg

end ComparisonSharpness

/-! ### Divergence Theorem and Integration by Parts on `EuclideanSpace ℝ (Fin d)` -/

section DivergenceIBP

private lemma continuous_finset_sum_of_continuous {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Divergence vanishing for compactly supported $C^1$ vector fields (`main_v1.tex:358`)**:
if `u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` has compact support and continuous
Fréchet derivative, then `∫ x, PaperLib.Analysis.PDE.spatialDiv u x = 0`. -/
theorem integral_spatialDiv_eq_zero_of_hasCompactSupport {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_diff : Differentiable ℝ u) (hu_fderiv : Continuous (fderiv ℝ u))
    (hu_supp : HasCompactSupport u) :
    ∫ x, PaperLib.Analysis.PDE.spatialDiv u x = 0 := by
  cases d with
  | zero =>
    simp [PaperLib.Analysis.PDE.spatialDiv_apply]
  | succ n =>
    obtain ⟨R, hR⟩ := hu_supp.isCompact.isBounded.subset_closedBall
      (0 : EuclideanSpace ℝ (Fin (n + 1)))
    let R' : ℝ := max R 0 + 1
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)
    let a : Fin (n + 1) → ℝ := fun _ ↦ -R'
    let b : Fin (n + 1) → ℝ := fun _ ↦ R'
    have hle : a ≤ b := fun _ ↦ by dsimp [a, b, R']; linarith [le_max_right R 0]
    have he_ord : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)), eL x ≤ eL y ↔ x ≤ y :=
      fun _ _ ↦ Iff.rfl
    have he_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin (n + 1))
    have hR_lt : R < R' := by dsimp [R']; linarith [le_max_left R 0]
    have hout : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), x ∉ eL ⁻¹' Icc a b →
        PaperLib.Analysis.PDE.spatialDiv u x = 0 := by
      intro x hx
      have hx_not_ball : x ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
        intro hx_ball
        apply hx
        simp only [mem_preimage, mem_Icc, Pi.le_def]
        have hnorm : ‖x‖ ≤ R := by simpa [dist_zero_right] using hx_ball
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · have habs : |x.ofLp i| ≤ ‖x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          have := (abs_le.mp (habs.trans hnorm)).1
          change -R' ≤ x.ofLp i
          linarith
        · have habs : |x.ofLp i| ≤ ‖x‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
          have := (abs_le.mp (habs.trans hnorm)).2
          change x.ofLp i ≤ R'
          linarith
      have hx_not_supp : x ∉ tsupport u := fun hmem ↦ hx_not_ball (hR hmem)
      have hfd : fderiv ℝ u x = 0 := fderiv_of_notMem_tsupport ℝ hx_not_supp
      rw [PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv (hu_diff x), hfd]
      simp
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
    have hIcc_eq : (eL ⁻¹' Icc a b : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        Icc (eL.symm a) (eL.symm b) := by
      ext x
      simp only [mem_preimage, mem_Icc, ← he_ord, eL.apply_symm_apply]
    rw [hIcc_eq]
    have hle_symm : eL.symm a ≤ eL.symm b := (he_ord _ _).mp (by simpa using hle)
    let fComp : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun i x ↦ u x i
    let fComp' : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
      fun i x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap ∘L fderiv ℝ u x
    have hDF : ∀ x, PaperLib.Analysis.PDE.spatialDiv u x =
        ∑ i : Fin (n + 1), fComp' i x (eL.symm (Pi.single i 1)) := by
      intro x
      rw [PaperLib.Analysis.PDE.spatialDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PaperLib.Analysis.PDE.partialDeriv_apply]
      have hsingle : (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (n + 1))) =
          eL.symm (Pi.single i 1) := by
        apply eL.injective
        ext j
        simp [eL, PiLp.single_apply]
      have hfd_proj := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
        (hu_diff x).hasFDerivAt).fderiv
      change (fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u) x)
        (EuclideanSpace.single i 1) = _
      rw [hfd_proj, hsingle]
      rfl
    have hcont_div : Continuous (PaperLib.Analysis.PDE.spatialDiv u) := by
      have heq : PaperLib.Analysis.PDE.spatialDiv u =
          fun x ↦ ∑ i : Fin (n + 1), fComp' i x (eL.symm (Pi.single i 1)) := funext hDF
      rw [heq]
      refine continuous_finset_sum_of_continuous Finset.univ fun i _ ↦ ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hu_fderiv.clm_apply continuous_const)
    have hcomp_Icc : IsCompact (Icc (eL.symm a) (eL.symm b)) := by
      have himg : eL.symm '' Icc a b = Icc (eL.symm a) (eL.symm b) := by
        ext x
        simp only [mem_image, mem_Icc, ← he_ord]
        constructor
        · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
          simpa using ⟨hay, hyb⟩
        · rintro ⟨hax, hxb⟩
          exact ⟨eL x, ⟨by simpa using hax, by simpa using hxb⟩, eL.symm_apply_apply x⟩
      rw [← himg]
      exact isCompact_Icc.image eL.symm.continuous
    rw [MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable_of_equiv
      eL he_ord he_vol fComp fComp' ∅ countable_empty (eL.symm a) (eL.symm b) hle_symm
      (fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hu_diff.continuous).continuousOn)
      (fun x _ i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt).comp x (hu_diff x).hasFDerivAt)
      (PaperLib.Analysis.PDE.spatialDiv u) hDF
      (hcont_div.continuousOn.integrableOn_compact hcomp_Icc)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hface_zero : ∀ c : ℝ, (c = b i ∨ c = a i) →
        ∀ x : Fin n → ℝ, fComp i (eL.symm (Fin.insertNth i c x)) = 0 := by
      intro c hc x
      have hx_not_ball : eL.symm (Fin.insertNth i c x) ∉
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
        intro hx_ball
        have habs : |(eL.symm (Fin.insertNth i c x)).ofLp i| ≤
            ‖eL.symm (Fin.insertNth i c x)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (eL.symm (Fin.insertNth i c x)) i
        have hnorm : ‖eL.symm (Fin.insertNth i c x)‖ ≤ R := by
          simpa [dist_zero_right] using hx_ball
        have hval : (eL.symm (Fin.insertNth i c x)).ofLp i = c := by
          change eL (eL.symm (Fin.insertNth i c x)) i = c
          simp
        rcases hc with rfl | rfl
        · have := (abs_le.mp (habs.trans hnorm)).2
          dsimp [b] at this
          linarith
        · have := (abs_le.mp (habs.trans hnorm)).1
          dsimp [a] at this
          linarith
      have hu0 : u (eL.symm (Fin.insertNth i c x)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx_not_ball (hR hmem)
      simp [fComp, hu0]
    simp [hface_zero (b i) (Or.inl rfl), hface_zero (a i) (Or.inr rfl)]

/-- **Integration by parts for spatial divergence and gradient (`main_v1.tex:372-373`)**:
for compactly supported `φ • u` with `φ` and `u` of class $C^1$ on `EuclideanSpace ℝ (Fin d)`,
`∫ x, φ x * PaperLib.Analysis.PDE.spatialDiv u x =`
`-∫ x, ⟪PaperLib.Analysis.PDE.spatialGrad φ x, u x⟫_ℝ`. -/
theorem integral_mul_spatialDiv_eq_neg_integral_inner_spatialGrad {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ_diff : Differentiable ℝ φ) (hφ_fderiv : Continuous (fderiv ℝ φ))
    (hu_diff : Differentiable ℝ u) (hu_fderiv : Continuous (fderiv ℝ u))
    (hsupp : HasCompactSupport (fun x ↦ φ x • u x)) :
    ∫ x, φ x * PaperLib.Analysis.PDE.spatialDiv u x =
      -∫ x, ⟪PaperLib.Analysis.PDE.spatialGrad φ x, u x⟫_ℝ := by
  have hprod_diff : Differentiable ℝ (fun x ↦ φ x • u x) := hφ_diff.smul hu_diff
  have hprod_fderiv : Continuous (fderiv ℝ (fun x ↦ φ x • u x)) := by
    have heq : fderiv ℝ (fun x ↦ φ x • u x) =
        fun x ↦ φ x • fderiv ℝ u x + (fderiv ℝ φ x).smulRight (u x) := by
      ext x v
      change (fderiv ℝ (φ • u) x v).ofLp _ = _
      rw [fderiv_smul (hφ_diff x) (hu_diff x)]
    rw [heq]
    refine (hφ_diff.continuous.smul hu_fderiv).add ?_
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).isBoundedBilinearMap.continuous.comp₂
      hφ_fderiv hu_diff.continuous
  have hzero := integral_spatialDiv_eq_zero_of_hasCompactSupport hprod_diff hprod_fderiv hsupp
  have hpointwise : (fun x ↦ PaperLib.Analysis.PDE.spatialDiv (fun y ↦ φ y • u y) x) =
      fun x ↦
        ⟪PaperLib.Analysis.PDE.spatialGrad φ x, u x⟫_ℝ +
          φ x * PaperLib.Analysis.PDE.spatialDiv u x := by
    ext x
    exact PaperLib.Analysis.PDE.spatialDiv_smul (hφ_diff x) (hu_diff x)
  rw [hpointwise] at hzero
  have hcont_grad : Continuous (PaperLib.Analysis.PDE.spatialGrad φ) := by
    have heq : PaperLib.Analysis.PDE.spatialGrad φ =
        fun x ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
          fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      ext x
      rw [PaperLib.Analysis.PDE.spatialGrad_def]
      simp [PaperLib.Analysis.PDE.partialDeriv_apply]
    rw [heq]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ hφ_fderiv.clm_apply continuous_const)
  have hint1 : Integrable (fun x ↦ ⟪PaperLib.Analysis.PDE.spatialGrad φ x, u x⟫_ℝ) := by
    refine Continuous.integrable_of_hasCompactSupport (hcont_grad.inner hu_diff.continuous) ?_
    refine hsupp.mono' ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    rw [notMem_tsupport_iff_eventuallyEq] at hx_not
    apply hx
    by_cases hu0 : u x = 0
    · simp [hu0]
    · have hu_ev : ∀ᶠ y in 𝓝 x, u y ≠ 0 :=
        hu_diff.continuous.continuousAt.eventually_ne hu0
      have hφ_ev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [hx_not, hu_ev] with y hy huy
        exact (smul_eq_zero.mp hy).resolve_right huy
      have hfd0 : fderiv ℝ φ x = 0 := by
        rw [hφ_ev.fderiv_eq]
        simp
      have hgrad0 : PaperLib.Analysis.PDE.spatialGrad φ x = 0 := by
        ext i
        rw [PaperLib.Analysis.PDE.spatialGrad_def]
        simp [PaperLib.Analysis.PDE.partialDeriv_apply, hfd0]
      simp [hgrad0]
  have hint2 : Integrable (fun x ↦ φ x * PaperLib.Analysis.PDE.spatialDiv u x) := by
    have hcont_div : Continuous (PaperLib.Analysis.PDE.spatialDiv u) := by
      have heq : PaperLib.Analysis.PDE.spatialDiv u = fun x ↦
          ∑ i : Fin d, (EuclideanSpace.proj (𝕜 := ℝ) i ∘L
            fderiv ℝ u x) (EuclideanSpace.single i 1) := by
        ext x
        rw [PaperLib.Analysis.PDE.spatialDiv_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PaperLib.Analysis.PDE.partialDeriv_apply]
        have hfd_proj := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x
          (hu_diff x).hasFDerivAt).fderiv
        change (fderiv ℝ ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ u) x)
          (EuclideanSpace.single i 1) = _
        rw [hfd_proj]
      rw [heq]
      refine continuous_finset_sum_of_continuous Finset.univ fun i _ ↦ ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (hu_fderiv.clm_apply continuous_const)
    refine Continuous.integrable_of_hasCompactSupport (hφ_diff.continuous.mul hcont_div) ?_
    refine hsupp.mono' ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx_not
    rw [notMem_tsupport_iff_eventuallyEq] at hx_not
    apply hx
    by_cases hφ0 : φ x = 0
    · simp [hφ0]
    · have hφ_ev : ∀ᶠ y in 𝓝 x, φ y ≠ 0 :=
        hφ_diff.continuous.continuousAt.eventually_ne hφ0
      have hu_ev : u =ᶠ[𝓝 x] 0 := by
        filter_upwards [hx_not, hφ_ev] with y hy hφy
        exact (smul_eq_zero.mp hy).resolve_left hφy
      have hfd0 : fderiv ℝ u x = 0 := by
        rw [hu_ev.fderiv_eq]
        simp
      have hdiv0 : PaperLib.Analysis.PDE.spatialDiv u x = 0 := by
        rw [PaperLib.Analysis.PDE.spatialDiv_eq_trace_fderiv (hu_diff x), hfd0]
        simp
      rw [hdiv0, mul_zero]
  rw [integral_add hint1 hint2] at hzero
  linarith

end DivergenceIBP

/-! ### Safe Control Policy Characterization (`thm:main_inclusion`) and Convexity -/

section SafePolicyTheorem

private lemma integral_mul_deriv_density_eq_inner_spatialGrad {d : ℕ} {F : Type*}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hpde : TauCeti.PDE.IsClassicalContinuityEquation (fun s x ↦ f s x (q s x)) (Ici 0) univ ρ)
    (hρ_diff_t : ∀ s ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun t ↦ ρ t x) s)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_fderiv : Continuous (fderiv ℝ φ))
    {s : ℝ} (hs : s ∈ Ici (0 : ℝ))
    (hflux_diff : Differentiable ℝ (fun x ↦ ρ s x • f s x (q s x)))
    (hflux_fderiv : Continuous (fderiv ℝ (fun x ↦ ρ s x • f s x (q s x))))
    (hsupp : HasCompactSupport (fun x ↦ φ x • (ρ s x • f s x (q s x)))) :
    ∫ x, φ x * deriv (fun t ↦ ρ t x) s =
      ∫ x, ⟪PaperLib.Analysis.PDE.spatialGrad φ x, f s x (q s x)⟫_ℝ * ρ s x := by
  have hderiv_pde : ∀ x : EuclideanSpace ℝ (Fin d),
      deriv (fun t ↦ ρ t x) s =
        -PaperLib.Analysis.PDE.spatialDiv (fun y ↦ ρ s y • f s y (q s y)) x := by
    intro x
    have hwithin : HasDerivWithinAt (fun t ↦ ρ t x)
        (-PaperLib.Analysis.PDE.spatialDiv (fun y ↦ ρ s y • f s y (q s y)) x) (Ici 0) s :=
      (hpde s hs x (mem_univ x)).1
    rw [← (hρ_diff_t s hs x).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici (0 : ℝ) s hs)]
    exact hwithin.derivWithin (uniqueDiffOn_Ici (0 : ℝ) s hs)
  have hsub : (∫ x, φ x * deriv (fun t ↦ ρ t x) s) =
      -(∫ x, φ x * PaperLib.Analysis.PDE.spatialDiv (fun y ↦ ρ s y • f s y (q s y)) x) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hderiv_pde x]
    ring
  rw [hsub, integral_mul_spatialDiv_eq_neg_integral_inner_spatialGrad
    hφ_diff hφ_fderiv hflux_diff hflux_fderiv hsupp, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [inner_smul_right, mul_comm]

/-- **Continuity equation weak density pairing (`eq:cont_eq`, `main_v1.tex:266-271`)**:
if `ρ` solves the classical continuity equation `∂_s ρ + div(ρ f(·, q)) = 0` on `[0, ∞) × ℝ^d`
and differentiates under the integral against a compactly supported $C^1$ pairing `φ`, then
`HasDensityContinuityPairing ρ f q (Ici 0) φ` holds via integration by parts. -/
theorem hasDensityContinuityPairing_of_isClassicalContinuityEquation {d : ℕ} {F : Type*}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hpde : TauCeti.PDE.IsClassicalContinuityEquation (fun s x ↦ f s x (q s x)) (Ici 0) univ ρ)
    (hρ_diff_t : ∀ s ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun t ↦ ρ t x) s)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ_diff : Differentiable ℝ φ) (hφ_fderiv : Continuous (fderiv ℝ φ))
    (hflux_diff : ∀ s ∈ Ici (0 : ℝ), Differentiable ℝ (fun x ↦ ρ s x • f s x (q s x)))
    (hflux_fderiv : ∀ s ∈ Ici (0 : ℝ),
      Continuous (fderiv ℝ (fun x ↦ ρ s x • f s x (q s x))))
    (hsupp : ∀ s ∈ Ici (0 : ℝ), HasCompactSupport (fun x ↦ φ x • (ρ s x • f s x (q s x))))
    (hdiff_int : ∀ s ∈ Ici (0 : ℝ),
      HasDerivAt (fun t ↦ ∫ x, φ x * ρ t x) (∫ x, φ x * deriv (fun t ↦ ρ t x) s) s) :
    HasDensityContinuityPairing ρ f q (Ici 0) φ := by
  intro s hs
  have h1 := hdiff_int s hs
  rw [integral_mul_deriv_density_eq_inner_spatialGrad hpde hρ_diff_t
    hφ_diff hφ_fderiv hs (hflux_diff s hs) (hflux_fderiv s hs) (hsupp s hs)] at h1
  exact h1

/-- **Theorem 2 (`\label{thm:main_inclusion}`, `main_v1.tex:343-356`, measure-valued form)**:
assuming `ρ(s)` evolves on a general measurable state space `E` so that the chain-rule identity
`d/ds H(s, ρ(s)) = ∂_s H(s, ρ(s)) + ∫ D_x δ_ρ H(s, ρ(s))(x)(f(s, x, q(s, x))) dρ(s)(x)` holds for
all `s ≥ 0`, the MF-CBF differential inequality
`d/ds H(s, ρ(s)) ≥ -α(H(s, ρ(s)))` for all `s ≥ 0`
is equivalent to
`q(s, ·) ∈ 𝒦_CBF(s, ρ(s))` for all `s ≥ 0`. -/
theorem mfCbf_condition_iff_mem_safePolicySet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {partialTimeH : ℝ → Measure E → ℝ}
    {gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ)}
    {H : ℝ → Measure E → ℝ}
    {f : ℝ → E → F → E} {α : ℝ → ℝ}
    {ρ : ℝ → Measure E} {q : ℝ → E → F}
    (hchain : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ H t (ρ t))
      (partialTimeH s (ρ s) + ∫ x, gradVarH s (ρ s) x (f s x (q s x)) ∂(ρ s)) s) :
    (∀ s ∈ Ici (0 : ℝ), -α (H s (ρ s)) ≤ deriv (fun t ↦ H t (ρ t)) s) ↔
      ∀ s ∈ Ici (0 : ℝ), q s ∈ mfCbfSafePolicySet partialTimeH gradVarH H f α s (ρ s) := by
  constructor
  · intro hcond s hs
    have hderiv := (hchain s hs).deriv
    have hle := hcond s hs
    rw [hderiv] at hle
    rw [mem_mfCbfSafePolicySet_iff]
    linarith
  · intro hmem s hs
    have hderiv := (hchain s hs).deriv
    have hle := mem_mfCbfSafePolicySet_iff.mp (hmem s hs)
    rw [hderiv]
    linarith

/-- **Theorem 2 (`\label{thm:main_inclusion}`, `main_v1.tex:343-385`, Euclidean density form)**:
assuming `ρ` solves the classical continuity equation `∂_s ρ + div(ρ f(·, q)) = 0` (`eq:cont_eq`)
with $C^1$ compactly supported flux pairing and pre-integration-by-parts Fréchet chain rule
`d/ds H(s, ρ(s)) = ∂_s H(s, ρ(s)) + ∫ δ_ρ H(s, ρ(s))(x) ∂_s ρ(s, x) dx`, substituting the PDE
and integrating by parts yields equivalence between the MF-CBF differential inequality and
`q(s, ·) ∈ 𝒦_CBF(s, ρ(s))` for all `s ≥ 0`. -/
theorem mfCbf_density_condition_iff_mem_safePolicySet {d : ℕ} {F : Type*}
    {partialTimeH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {deltaH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {H : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hpde : TauCeti.PDE.IsClassicalContinuityEquation (fun s x ↦ f s x (q s x)) (Ici 0) univ ρ)
    (hρ_diff_t : ∀ s ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun t ↦ ρ t x) s)
    (hchain_raw : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ H t (ρ t))
      (partialTimeH s (ρ s) + ∫ x, deltaH s (ρ s) x * deriv (fun t ↦ ρ t x) s) s)
    (hdelta_diff : ∀ s ∈ Ici (0 : ℝ), Differentiable ℝ (deltaH s (ρ s)))
    (hdelta_fderiv : ∀ s ∈ Ici (0 : ℝ), Continuous (fderiv ℝ (deltaH s (ρ s))))
    (hflux_diff : ∀ s ∈ Ici (0 : ℝ), Differentiable ℝ (fun x ↦ ρ s x • f s x (q s x)))
    (hflux_fderiv : ∀ s ∈ Ici (0 : ℝ),
      Continuous (fderiv ℝ (fun x ↦ ρ s x • f s x (q s x))))
    (hsupp : ∀ s ∈ Ici (0 : ℝ),
      HasCompactSupport (fun x ↦ deltaH s (ρ s) x • (ρ s x • f s x (q s x)))) :
    (∀ s ∈ Ici (0 : ℝ), -α (H s (ρ s)) ≤ deriv (fun t ↦ H t (ρ t)) s) ↔
      ∀ s ∈ Ici (0 : ℝ),
        q s ∈ mfCbfDensitySafePolicySet partialTimeH
          (fun t r ↦ PaperLib.Analysis.PDE.spatialGrad (deltaH t r)) H f α s (ρ s) := by
  have hchain_ibp : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ H t (ρ t))
      (partialTimeH s (ρ s) +
        ∫ x, ⟪PaperLib.Analysis.PDE.spatialGrad (deltaH s (ρ s)) x,
          f s x (q s x)⟫_ℝ * ρ s x) s := by
    intro s hs
    have hraw := hchain_raw s hs
    rw [integral_mul_deriv_density_eq_inner_spatialGrad hpde hρ_diff_t
      (hdelta_diff s hs) (hdelta_fderiv s hs) hs
      (hflux_diff s hs) (hflux_fderiv s hs) (hsupp s hs)] at hraw
    exact hraw
  constructor
  · intro hcond s hs
    have hderiv := (hchain_ibp s hs).deriv
    have hle := hcond s hs
    rw [hderiv] at hle
    rw [mem_mfCbfDensitySafePolicySet_iff]
    linarith
  · intro hmem s hs
    have hderiv := (hchain_ibp s hs).deriv
    have hle := mem_mfCbfDensitySafePolicySet_iff.mp (hmem s hs)
    rw [hderiv]
    linarith

/-- **Combined MF-CBF Safety Guarantee (measure-valued form)**: if `α` is a barrier comparison
function, `H(0, ρ(0)) ≥ 0`, the chain rule holds along `(ρ, q)`, and `q(s, ·) ∈ 𝒦_CBF(s, ρ(s))`
for all `s ≥ 0`, then `H(s, ρ(s)) ≥ 0` for all `s ≥ 0`. -/
theorem mfCbf_safe_of_policy_mem_safePolicySet {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {partialTimeH : ℝ → Measure E → ℝ}
    {gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ)}
    {H : ℝ → Measure E → ℝ}
    {f : ℝ → E → F → E} {α : ℝ → ℝ}
    {ρ : ℝ → Measure E} {q : ℝ → E → F}
    (hα : IsBarrierComparisonFn α)
    (h0 : 0 ≤ H 0 (ρ 0))
    (hchain : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ H t (ρ t))
      (partialTimeH s (ρ s) + ∫ x, gradVarH s (ρ s) x (f s x (q s x)) ∂(ρ s)) s)
    (hmem : ∀ s ∈ Ici (0 : ℝ),
      q s ∈ mfCbfSafePolicySet partialTimeH gradVarH H f α s (ρ s)) :
    ∀ s ∈ Ici (0 : ℝ), 0 ≤ H s (ρ s) := by
  refine omega_nonneg_of_hasDerivAt_ge_neg_comp hα h0 hchain fun s hs ↦ ?_
  have hle := mem_mfCbfSafePolicySet_iff.mp (hmem s hs)
  linarith

/-- **Combined MF-CBF Safety Guarantee (Euclidean density form, Theorems 1 & 2)**:
if `α` is a barrier comparison function, `H(0, ρ(0)) ≥ 0`, `ρ` solves the classical continuity
equation `∂_s ρ + div(ρ f(·, q)) = 0` with compactly supported flux pairing, and
`q(s, ·) ∈ 𝒦_CBF(s, ρ(s))` for all `s ≥ 0`, then `H(s, ρ(s)) ≥ 0` for all `s ≥ 0`. -/
theorem mfCbf_density_safe_of_policy_mem_safePolicySet {d : ℕ} {F : Type*}
    {partialTimeH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {deltaH : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {H : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin d) → F → EuclideanSpace ℝ (Fin d)}
    {α : ℝ → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {q : ℝ → EuclideanSpace ℝ (Fin d) → F}
    (hα : IsBarrierComparisonFn α)
    (h0 : 0 ≤ H 0 (ρ 0))
    (hpde : TauCeti.PDE.IsClassicalContinuityEquation (fun s x ↦ f s x (q s x)) (Ici 0) univ ρ)
    (hρ_diff_t : ∀ s ∈ Ici (0 : ℝ), ∀ x : EuclideanSpace ℝ (Fin d),
      DifferentiableAt ℝ (fun t ↦ ρ t x) s)
    (hchain_raw : ∀ s ∈ Ici (0 : ℝ), HasDerivAt (fun t ↦ H t (ρ t))
      (partialTimeH s (ρ s) + ∫ x, deltaH s (ρ s) x * deriv (fun t ↦ ρ t x) s) s)
    (hdelta_diff : ∀ s ∈ Ici (0 : ℝ), Differentiable ℝ (deltaH s (ρ s)))
    (hdelta_fderiv : ∀ s ∈ Ici (0 : ℝ), Continuous (fderiv ℝ (deltaH s (ρ s))))
    (hflux_diff : ∀ s ∈ Ici (0 : ℝ), Differentiable ℝ (fun x ↦ ρ s x • f s x (q s x)))
    (hflux_fderiv : ∀ s ∈ Ici (0 : ℝ),
      Continuous (fderiv ℝ (fun x ↦ ρ s x • f s x (q s x))))
    (hsupp : ∀ s ∈ Ici (0 : ℝ),
      HasCompactSupport (fun x ↦ deltaH s (ρ s) x • (ρ s x • f s x (q s x))))
    (hmem : ∀ s ∈ Ici (0 : ℝ),
      q s ∈ mfCbfDensitySafePolicySet partialTimeH
        (fun t r ↦ PaperLib.Analysis.PDE.spatialGrad (deltaH t r)) H f α s (ρ s)) :
    ∀ s ∈ Ici (0 : ℝ), 0 ≤ H s (ρ s) := by
  have hcond := (mfCbf_density_condition_iff_mem_safePolicySet hpde hρ_diff_t hchain_raw
    hdelta_diff hdelta_fderiv hflux_diff hflux_fderiv hsupp).mpr hmem
  refine omega_nonneg_of_hasDerivAt_ge_neg_comp hα h0 hchain_raw fun s hs ↦ ?_
  have hle := hcond s hs
  rw [(hchain_raw s hs).deriv] at hle
  exact hle

/-- **Control-affine MF-CBF safe policy characterization (`eq:K_CBF_lin`, `main_v1.tex:420`)**:
for control-affine dynamics `f(s, x, u) = A(s, x) + B(s, x) u` with integrable drift and control
pairings, `q ∈ 𝒦_CBF(s, ρ)` iff
`∫ D_x δ_ρ H(s, ρ)(x)(A(s, x)) dρ(x) + ∫ D_x δ_ρ H(s, ρ)(x)(B(s, x)(q(x))) dρ(x)
≥ -∂_s H(s, ρ) - α(H(s, ρ))`. -/
theorem mem_mfCbfSafePolicySet_controlAffine_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F] [MeasurableSpace E]
    {partialTimeH : ℝ → Measure E → ℝ}
    {gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ)}
    {H : ℝ → Measure E → ℝ}
    {A : ℝ → E → E} {B : ℝ → E → (F →ₗ[ℝ] E)} {α : ℝ → ℝ}
    {s : ℝ} {ρ : Measure E} {q : E → F}
    (hintA : Integrable (fun x ↦ gradVarH s ρ x (A s x)) ρ)
    (hintB : Integrable (fun x ↦ gradVarH s ρ x (B s x (q x))) ρ) :
    q ∈ mfCbfSafePolicySet partialTimeH gradVarH H (controlAffineDynamics A B) α s ρ ↔
      -partialTimeH s ρ - α (H s ρ) ≤
        (∫ x, gradVarH s ρ x (A s x) ∂ρ) + ∫ x, gradVarH s ρ x (B s x (q x)) ∂ρ := by
  rw [mem_mfCbfSafePolicySet_iff]
  have hlin : (fun x ↦ gradVarH s ρ x (controlAffineDynamics A B s x (q x))) =
      fun x ↦ gradVarH s ρ x (A s x) + gradVarH s ρ x (B s x (q x)) := by
    ext x
    simp [controlAffineDynamics_apply, map_add]
  rw [hlin, integral_add hintA hintB]

/-- **Convexity of control-affine MF-CBF safe policy set (Remark 1, `main_v1.tex:430`)**:
for control-affine dynamics `f(s, x, u) = A(s, x) + B(s, x) u`, the safe policy set
`𝒦_CBF(s, ρ)` is convex (on integrable policies). -/
theorem convex_mfCbfSafePolicySet_controlAffine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F] [MeasurableSpace E]
    (partialTimeH : ℝ → Measure E → ℝ)
    (gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ))
    (H : ℝ → Measure E → ℝ)
    (A : ℝ → E → E) (B : ℝ → E → (F →ₗ[ℝ] E)) (α : ℝ → ℝ)
    (s : ℝ) (ρ : Measure E)
    (hintA : Integrable (fun x ↦ gradVarH s ρ x (A s x)) ρ)
    (hintB : ∀ q ∈ mfCbfSafePolicySet partialTimeH gradVarH H (controlAffineDynamics A B) α s ρ,
      Integrable (fun x ↦ gradVarH s ρ x (B s x (q x))) ρ) :
    Convex ℝ (mfCbfSafePolicySet partialTimeH gradVarH H (controlAffineDynamics A B) α s ρ) := by
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab
  have hcomb : (fun x ↦ gradVarH s ρ x (B s x ((a • q₁ + b • q₂) x))) =
      fun x ↦ a * gradVarH s ρ x (B s x (q₁ x)) + b * gradVarH s ρ x (B s x (q₂ x)) := by
    ext x
    simp [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_eq_mul]
  have hint_comb : Integrable (fun x ↦ gradVarH s ρ x (B s x ((a • q₁ + b • q₂) x))) ρ := by
    rw [hcomb]
    exact ((hintB q₁ hq₁).const_mul a).add ((hintB q₂ hq₂).const_mul b)
  rw [mem_mfCbfSafePolicySet_controlAffine_iff hintA hint_comb]
  have h1 := (mem_mfCbfSafePolicySet_controlAffine_iff hintA (hintB q₁ hq₁)).mp hq₁
  have h2 := (mem_mfCbfSafePolicySet_controlAffine_iff hintA (hintB q₂ hq₂)).mp hq₂
  rw [hcomb, integral_add ((hintB q₁ hq₁).const_mul a) ((hintB q₂ hq₂).const_mul b),
    integral_const_mul, integral_const_mul]
  have hm1 : a * (-partialTimeH s ρ - α (H s ρ)) ≤
      a * (∫ x, gradVarH s ρ x (A s x) ∂ρ) + a * ∫ x, gradVarH s ρ x (B s x (q₁ x)) ∂ρ := by
    nlinarith
  have hm2 : b * (-partialTimeH s ρ - α (H s ρ)) ≤
      b * (∫ x, gradVarH s ρ x (A s x) ∂ρ) + b * ∫ x, gradVarH s ρ x (B s x (q₂ x)) ∂ρ := by
    nlinarith
  have hrhs : -partialTimeH s ρ - α (H s ρ) =
      (a + b) * (-partialTimeH s ρ - α (H s ρ)) := by rw [hab, one_mul]
  have hA : (a + b) * (∫ x, gradVarH s ρ x (A s x) ∂ρ) =
      ∫ x, gradVarH s ρ x (A s x) ∂ρ := by rw [hab, one_mul]
  linarith

/-- **Convexity of admissible control-affine MF-CBF policies (Remark 1, `main_v1.tex:430`)**:
when `U` is convex and the dynamics are control-affine, the admissible safe policy set
`{q ∈ 𝒦_CBF(s, ρ) | ∀ x, q x ∈ U}` is convex. -/
theorem convex_admissibleMfCbfPolicySet_controlAffine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup F] [Module ℝ F] [MeasurableSpace E]
    (partialTimeH : ℝ → Measure E → ℝ)
    (gradVarH : ℝ → Measure E → E → (E →L[ℝ] ℝ))
    (H : ℝ → Measure E → ℝ)
    (A : ℝ → E → E) (B : ℝ → E → (F →ₗ[ℝ] E)) (α : ℝ → ℝ)
    {U : Set F} (hU : Convex ℝ U)
    (s : ℝ) (ρ : Measure E)
    (hintA : Integrable (fun x ↦ gradVarH s ρ x (A s x)) ρ)
    (hintB : ∀ q ∈ mfCbfSafePolicySet partialTimeH gradVarH H (controlAffineDynamics A B) α s ρ,
      Integrable (fun x ↦ gradVarH s ρ x (B s x (q x))) ρ) :
    Convex ℝ (admissibleMfCbfPolicySet partialTimeH gradVarH H
      (controlAffineDynamics A B) α U s ρ) := by
  have heq : admissibleMfCbfPolicySet partialTimeH gradVarH H
      (controlAffineDynamics A B) α U s ρ =
      mfCbfSafePolicySet partialTimeH gradVarH H (controlAffineDynamics A B) α s ρ ∩
        {q : E → F | ∀ x, q x ∈ U} := rfl
  rw [heq]
  refine (convex_mfCbfSafePolicySet_controlAffine partialTimeH gradVarH H A B α s ρ
    hintA hintB).inter ?_
  intro q₁ hq₁ q₂ hq₂ a b ha hb hab x
  exact hU (hq₁ x) (hq₂ x) ha hb hab

end SafePolicyTheorem

end Papers.arxiv_2409_18945
