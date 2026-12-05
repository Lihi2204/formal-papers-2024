module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Fernandez, Francesco Manzo, Matteo
   Quattropani, Elisabetta Scoppola, "Quasi-stationary distributions of non-absorbing Markov
   chains", arXiv:2409.19246, https://arxiv.org/abs/2409.19246. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19246.SpectralSetup

/-!
# Existence and Spectral Characterization of the Yaglom Limit

Main theoretical results of Roberto Fernandez, Francesco Manzo, Matteo Quattropani, and
Elisabetta Scoppola, *Quasi-stationary distributions of non-absorbing Markov chains*
(`arXiv:2409.19246v1`, <https://arxiv.org/abs/2409.19246>):

* **Recursive evolution and maximal separation of conditional survival laws**:
  affine and one-step evolution equations (`condPhi_sub_pi_eq`, `condPhi_succ_eq`,
  `condPhi_eq_pred`) and maximal separation (`discreteSepDist_condPhi_eq_one`,
  `exists_condPhi_eq_zero`).
* **Diaconis–Fill pure-birth killed dual chain**: intertwining identity
  (`intertwiningKernel_mul_eq`), exact hitting-time law matching (`prob_tau_eq_dual_hitting_time`),
  and realization of an inclusive sharp strong stationary time (`exists_optimal_sst`).
* **Existence and explicit spectral formula for the Yaglom limit**: convergence of rescaled
  separation distance (`tendsto_sepDistAt_div_pow_ellAlpha`) and convergence of the conditioned
  survival distributions to $\varphi_\star^\alpha$ (`tendsto_condPhi_yaglomLimitVec`,
  `tendsto_phiAffine_yaglomLimitVec`).
* **Simple-eigenvalue formula and spectral/exponential consequences**: sharp simple-mode formula
  (`yaglomLimitVec_eq_of_unique_dominant_of_pos`, `yaglomLimitVec_eq_of_distinct_eigenvalues`),
  eigenpair and exponential-decay characterization (`yaglom_eigenpair_consequences`), and
  asymptotic identification (`yaglomLimitVec_eq_of_asymptotic`).

## Main declarations

* `Papers.arxiv_2409_19246.condPhi_sub_pi_eq`, `Papers.arxiv_2409_19246.condPhi_succ_eq`
* `Papers.arxiv_2409_19246.discreteSepDist_condPhi_eq_one`,
  `Papers.arxiv_2409_19246.exists_condPhi_eq_zero`
* `Papers.arxiv_2409_19246.intertwiningKernel_mul_eq`,
  `Papers.arxiv_2409_19246.prob_tau_eq_dual_hitting_time`,
  `Papers.arxiv_2409_19246.exists_optimal_sst`
* `Papers.arxiv_2409_19246.tendsto_sepDistAt_div_pow_ellAlpha`,
  `Papers.arxiv_2409_19246.tendsto_condPhi_yaglomLimitVec`
* `Papers.arxiv_2409_19246.yaglomLimitVec_eq_of_unique_dominant_of_pos`,
  `Papers.arxiv_2409_19246.yaglom_eigenpair_consequences`,
  `Papers.arxiv_2409_19246.yaglomLimitVec_eq_of_asymptotic`

## Source correspondence

`yaglom_arXiv_sep2024.tex` (`arXiv:2409.19246v1`):
* Section 2, Lemma 2.1 (`\label{lemma:recursion-phi}`, `\label{eq:recursion-phi}`, `\label{iter}`):
  `condPhi_sub_pi_eq`, `condPhi_succ_eq`, `condPhi_eq_pred`, `phiAffine_sub_pi_eq`,
  `phiAffine_succ_eq`.
* Section 2, Corollary 2.2 (`\label{coro:sepa}`): `discreteSepDist_condPhi_eq_one`,
  `exists_condPhi_eq_zero`.
* Section 2, Diaconis–Fill dual chain (eqs. 2.9–2.13): `intertwiningKernel_mul_eq`,
  `prob_tau_eq_dual_hitting_time`, `exists_optimal_sst`.
* Section 2, Theorem 2.3 (`\label{conj:M0}`, `\label{eq:def-limit}`,
  `\label{eq:varphistar_general}`): `tendsto_sepDistAt_div_pow_ellAlpha`,
  `tendsto_phiAffine_yaglomLimitVec`, `tendsto_condPhi_yaglomLimitVec`,
  `tendsto_condPhi_yaglomLimitVec_apply`.
* Section 2, Corollary 2.4 (`\label{coro:simplified}`, `\label{eq:varphistar_simplified}`):
  `yaglomLimitVec_eq_of_unique_dominant_of_pos`, `yaglomLimitVec_eq_of_distinct_eigenvalues`,
  `yaglomLimitVec_eq_of_unique_dominant` (see `README.md#formalization-notes` for the
  right-eigenvector pairing and sign-orientation refinements).
* Section 2, Corollary 2.5 (`\label{coro:consequences}`, `\label{eq:evector-v}`–
  `\label{eq:halting-alpha}`): `yaglom_eigenpair_consequences`.
-/

@[expose] public section

namespace Papers.arxiv_2409_19246

open ProbabilityTheory MeasureTheory Matrix Filter Finset
open scoped BigOperators Matrix ENNReal Topology

/-! ### 1. Recursive evolution and maximal separation (Lemma 2.1 and Corollary 2.2) -/

section RecursionAndSeparation

variable {S : Type*} [Fintype S] [Nonempty S] [DecidableEq S]

/-- Forward recursion from time $0$ for `phiAffine`: when $s_t^\alpha > 0$,
$\varphi_{\mathrm{aff}, t}^\alpha - \pi = \frac{s_0^\alpha}{s_t^\alpha}
(\varphi_{\mathrm{aff}, 0}^\alpha P^t - \pi)$. -/
theorem phiAffine_sub_pi_eq {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) {t : ℕ} (hs : 0 < sepDistAt P π α t) :
    phiAffine P π α t - π =
      (sepDistAt P π α 0 / sepDistAt P π α t) • (phiAffine P π α 0 ᵥ* P ^ t - π) := by
  have hs0 : 0 < sepDistAt P π α 0 :=
    hs.trans_le (sepDistAt_antitone hP hstat hα hπ hπ_pos (Nat.zero_le t))
  rw [phiAffine_eq_of_pos hs, phiAffine_eq_of_pos hs0, sepDistAt_zero, muTime_zero,
    Matrix.add_vecMul, Matrix.smul_vecMul]
  ext y
  have hstat_t : (π ᵥ* P ^ t) y = π y :=
    congrFun ((isStationaryMeasure_iff (P ^ t) π).mp (hstat.pow t)) y
  have hsub : ((α - π) ᵥ* P ^ t) y = (α ᵥ* P ^ t) y - (π ᵥ* P ^ t) y := by
    simp [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, muTime_apply, hsub, hstat_t]
  have hs0' : 0 < discreteSepDist α π := by rwa [← sepDistAt_zero P π α]
  field_simp [hs.ne', hs0'.ne']
  ring

/-- One-step recursion for `phiAffine`: when $s_{t+1}^\alpha > 0$,
$\varphi_{\mathrm{aff}, t+1}^\alpha = \frac{s_t^\alpha}{s_{t+1}^\alpha}
(\varphi_{\mathrm{aff}, t}^\alpha P) + \bigl(1 - \frac{s_t^\alpha}{s_{t+1}^\alpha}\bigr)\pi$. -/
theorem phiAffine_succ_eq {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) {t : ℕ} (hs : 0 < sepDistAt P π α (t + 1)) :
    phiAffine P π α (t + 1) =
      (sepDistAt P π α t / sepDistAt P π α (t + 1)) • (phiAffine P π α t ᵥ* P) +
        (1 - sepDistAt P π α t / sepDistAt P π α (t + 1)) • π := by
  have hst : 0 < sepDistAt P π α t :=
    hs.trans_le (sepDistAt_antitone hP hstat hα hπ hπ_pos (Nat.le_succ t))
  rw [phiAffine_eq_of_pos hs, phiAffine_eq_of_pos hst, Matrix.add_vecMul, Matrix.smul_vecMul]
  ext y
  have hstat_1 : (π ᵥ* P) y = π y := congrFun ((isStationaryMeasure_iff P π).mp hstat) y
  have hmul : ((muTime P α t - π) ᵥ* P) y = muTime P α (t + 1) y - (π ᵥ* P) y := by
    rw [muTime_succ]
    simp [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hmul, hstat_1]
  field_simp [hs.ne', hst.ne']
  ring

/-- **Lemma 2.1 (first form)**: for any inclusive sharp strong stationary time $\tau$, whenever
$s_t^\alpha > 0$, $\varphi_t^\alpha - \pi = \frac{s_0^\alpha}{s_t^\alpha}
(\varphi_0^\alpha P^t - \pi)$. -/
theorem condPhi_sub_pi_eq {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    {t : ℕ} (hs : 0 < sepDistAt P π α t) :
    condPhi Q X τ t - π =
      (sepDistAt P π α 0 / sepDistAt P π α t) • (condPhi Q X τ 0 ᵥ* P ^ t - π) := by
  simpa only [condPhi_def, sepDistAt_def, sepDistAt_zero, muTime_def, pow_zero, Matrix.vecMul_one]
    using condGivenSurv_sub_pi_eq Q hP hstat hα hπ hπ_pos hτ hX_law hs

/-- **Lemma 2.1 (discrete-time recurrence)**: for any inclusive sharp strong stationary time $\tau$,
whenever $s_{t+1}^\alpha > 0$,
$\varphi_{t+1}^\alpha = \frac{s_t^\alpha}{s_{t+1}^\alpha}(\varphi_t^\alpha P) +
\bigl(1 - \frac{s_t^\alpha}{s_{t+1}^\alpha}\bigr)\pi$. -/
theorem condPhi_succ_eq {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    {t : ℕ} (hs : 0 < sepDistAt P π α (t + 1)) :
    condPhi Q X τ (t + 1) =
      (sepDistAt P π α t / sepDistAt P π α (t + 1)) • (condPhi Q X τ t ᵥ* P) +
        (1 - sepDistAt P π α t / sepDistAt P π α (t + 1)) • π := by
  simpa only [condPhi_def, sepDistAt_def, muTime_def]
    using condGivenSurv_succ_eq Q hP hstat hα hπ hπ_pos hτ hX_law hs

/-- **Lemma 2.1 (`t - 1` indexing)**: for $t \ge 1$ and $s_t^\alpha > 0$,
$\varphi_t^\alpha = \frac{s_{t-1}^\alpha}{s_t^\alpha}(\varphi_{t-1}^\alpha P) +
\bigl(1 - \frac{s_{t-1}^\alpha}{s_t^\alpha}\bigr)\pi$. -/
theorem condPhi_eq_pred {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    {t : ℕ} (ht : 1 ≤ t) (hs : 0 < sepDistAt P π α t) :
    condPhi Q X τ t =
      (sepDistAt P π α (t - 1) / sepDistAt P π α t) • (condPhi Q X τ (t - 1) ᵥ* P) +
        (1 - sepDistAt P π α (t - 1) / sepDistAt P π α t) • π := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simpa using condPhi_succ_eq Q hP hstat hα hπ hπ_pos hτ hX_law hs

/-- **Corollary 2.2 (maximal separation)**: whenever $s_t^\alpha > 0$,
$\sup_{y \in S} \bigl(1 - \varphi_t^\alpha(y)/\pi(y)\bigr) = 1$. -/
theorem discreteSepDist_condPhi_eq_one {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    {t : ℕ} (hs : 0 < sepDistAt P π α t) :
    discreteSepDist (condPhi Q X τ t) π = 1 := by
  simpa only [condPhi_def] using discreteSepDist_condGivenSurv_eq_one Q hP hα hπ hπ_pos hτ hX_law hs

/-- **Corollary 2.2 (halting state)**: whenever $s_t^\alpha > 0$, there exists $y \in S$ with
$\varphi_t^\alpha(y) = 0$. -/
theorem exists_condPhi_eq_zero {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    {t : ℕ} (hs : 0 < sepDistAt P π α t) :
    ∃ y : S, condPhi Q X τ t y = 0 := by
  simpa only [condPhi_def] using exists_condGivenSurv_eq_zero Q hP hα hπ hπ_pos hτ hX_law hs

/-- **Diaconis–Fill intertwining relation**: $\widehat{P}_\alpha \Lambda_\alpha = \Lambda_\alpha P$.
-/
theorem intertwiningKernel_mul_eq {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    (u : Option ℕ) (x : S) :
    ∑' v : Option ℕ, (dualMarkovPMF P π α u v).toReal * intertwiningKernel P π α v x =
      (intertwiningKernel P π α u ᵥ* P) x :=
  intertwine_eq hP hstat hα hπ hπ_pos (fun _ ↦ rfl) u x

/-- **Diaconis–Fill law matching**: for every inclusive sharp strong stationary time $\tau$,
$\mathbb{P}_\alpha(\tau = t) = \widehat{\mathbb{P}}_{\hat{\alpha}}(\tau_\dagger = t)$ for all
$t \in \mathbb{N}$. -/
theorem prob_tau_eq_dual_hitting_time {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hstat : IsStationaryMeasure P π)
    (hα : IsProbDist α) (hπ : IsProbDist π) (hπ_pos : ∀ y, 0 < π y)
    (hτ : IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure)
    (t : ℕ) :
    Q.real {ω | τ ω = (t : WithTop ℕ)} =
      (dualPathMeasure P π α).real {ω | hittingNone ω = (t : WithTop ℕ)} :=
  prob_tau_eq_dual_hitting Q hP hstat hα hπ hπ_pos hτ hX_law (fun _ ↦ rfl) t

end RecursionAndSeparation

/-- **Existence of an optimal strong stationary time**: for any finite stochastic matrix $P$,
strictly positive stationary distribution $\pi$, and initial distribution $\alpha$, there exist a
probability space $(\Omega, Q)$, a process $X$ with marginals $\alpha P^t$, and an inclusive
sharp strong stationary time $\tau$ for $X$ with target $\pi$. -/
theorem exists_optimal_sst.{u} {S : Type u} [Fintype S] [Nonempty S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} {π α : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hα : IsProbDist α) (hπ : IsProbDist π)
    (hπ_pos : ∀ y, 0 < π y) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (Q : Measure Ω)
      (X : ℕ → Ω → S) (τ : Ω → WithTop ℕ),
      IsProbabilityMeasure Q ∧
      IsSharpStrongStationaryTime Q X hπ.toPMF.toMeasure τ ∧
      ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure :=
  exists_sharpStrongStationaryTime hP hstat hα hπ hπ_pos

/-! ### 2. Convergence to the Yaglom limit (Theorem 2.3 and Corollaries 2.4–2.5) -/

section YaglomConvergence

private lemma tendsto_sup'_univ {S : Type*} [Fintype S] [Nonempty S] {g : ℕ → S → ℝ} {g₀ : S → ℝ}
    (hg : ∀ y : S, Tendsto (fun t ↦ g t y) atTop (nhds (g₀ y))) :
    Tendsto (fun t ↦ Finset.univ.sup' Finset.univ_nonempty (fun y ↦ g t y)) atTop
      (nhds (Finset.univ.sup' Finset.univ_nonempty g₀)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  have hg' (y : S) : ∃ N, ∀ t ≥ N, dist (g t y) (g₀ y) < ε / 2 :=
    Metric.tendsto_atTop.mp (hg y) (ε / 2) hδ
  choose N hN using hg'
  refine ⟨Finset.univ.sup N, fun t ht ↦ ?_⟩
  have hpoint (y : S) : |g t y - g₀ y| < ε / 2 := by
    simpa only [Real.dist_eq] using hN y t ((Finset.le_sup (Finset.mem_univ y)).trans ht)
  have hupper : Finset.univ.sup' Finset.univ_nonempty (fun y ↦ g t y) ≤
      Finset.univ.sup' Finset.univ_nonempty g₀ + ε / 2 := by
    refine Finset.sup'_le _ _ fun y _ ↦ ?_
    have hy : g t y ≤ g₀ y + ε / 2 := by linarith [(abs_lt.mp (hpoint y)).2]
    exact hy.trans (add_le_add_left (Finset.le_sup' g₀ (Finset.mem_univ y)) _)
  have hlower : Finset.univ.sup' Finset.univ_nonempty g₀ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ g t y) + ε / 2 := by
    refine Finset.sup'_le _ _ fun y _ ↦ ?_
    have hy : g₀ y ≤ g t y + ε / 2 := by linarith [(abs_lt.mp (hpoint y)).1]
    exact hy.trans (add_le_add_left (Finset.le_sup' (fun z ↦ g t z) (Finset.mem_univ y)) _)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma tendsto_finset_sum_fun {ι α : Type*} (s : Finset ι)
    {f : ι → ℕ → α → ℝ} {l : ι → α → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (l i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Rescaled deviation convergence: for an irreducible reversible stochastic matrix $P$ with
strictly positive spectrum and $\alpha \ne \pi$,
$(\lambda^\alpha)^{-t} (\mu_t^\alpha - \pi) \to v^\alpha$ as $t \to \infty$. -/
theorem tendsto_muTime_sub_pi_div_pow_dominantLambda {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    Tendsto (fun t : ℕ ↦ (1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π))
      atTop (nhds (dominantVector hP hrev hπ α)) := by
  intro hπ
  classical
  have hlam_pos : 0 < dominantLambda hP hrev hπ α :=
    dominantLambda_pos hP hrev hπ_prob hπ hα hne hspec
  have hrew (t : ℕ) :
      (1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π) =
        ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
          (meanZeroEigenvalues hP hrev hπ j / dominantLambda hP hrev hπ α) ^ t •
            ((α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j) := by
    rw [muTime_def, vecMul_pow_sub_pi_eq hP hrev hπ_prob hπ hα.sum_eq_one t, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, div_pow, one_div, inv_mul_eq_div]
  have hdom_sum :
      dominantVector hP hrev hπ α =
        ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
          if j ∈ dominantIndices hP hrev hπ α then
            (α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j
          else 0 := by
    rw [dominantVector_def, ← Finset.sum_filter]
    congr 1; ext j; simp
  simp_rw [hrew]
  rw [hdom_sum]
  refine tendsto_finset_sum_fun Finset.univ fun j _ ↦ ?_
  by_cases hj : j ∈ dominantIndices hP hrev hπ α
  · rw [ite_eq_left hj]
    have hjeq := ((mem_dominantIndices_iff hP hrev hπ α j).mp hj).2
    have hdiv : meanZeroEigenvalues hP hrev hπ j / dominantLambda hP hrev hπ α = 1 := by
      rw [hjeq]; exact div_self hlam_pos.ne'
    simp [hdiv]
  · rw [ite_eq_right hj]
    by_cases hact : α ⬝ᵥ rightEigenvec hP hrev hπ j = 0
    · simp [hact]
    · have hj_act : j ∈ activeIndices hP hrev hπ α :=
        (mem_activeIndices_iff hP hrev hπ α j).mpr hact
      have hle := le_dominantLambda_of_mem hP hrev hπ hj_act
      have hne_lam : meanZeroEigenvalues hP hrev hπ j ≠ dominantLambda hP hrev hπ α :=
        fun heq ↦ hj ((mem_dominantIndices_iff hP hrev hπ α j).mpr ⟨hact, heq⟩)
      have hlt : meanZeroEigenvalues hP hrev hπ j < dominantLambda hP hrev hπ α :=
        lt_of_le_of_ne hle hne_lam
      have hμ_pos : 0 < meanZeroEigenvalues hP hrev hπ j :=
        meanZeroEigenvalues_pos_of_spectrum_pos hP hrev hπ hspec j
      have hratio_nn : 0 ≤ meanZeroEigenvalues hP hrev hπ j / dominantLambda hP hrev hπ α :=
        div_nonneg hμ_pos.le hlam_pos.le
      have hratio_lt : meanZeroEigenvalues hP hrev hπ j / dominantLambda hP hrev hπ α < 1 :=
        (div_lt_one hlam_pos).mpr hlt
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).smul_const
        ((α ⬝ᵥ rightEigenvec hP hrev hπ j) • leftEigenvec hP hrev hπ j)

/-- **Rescaled separation convergence**: for an irreducible reversible stochastic matrix $P$ with
strictly positive spectrum and $\alpha \ne \pi$,
$\lim_{t \to \infty} s_t^\alpha / (\lambda^\alpha)^t = \ell^\alpha$. -/
theorem tendsto_sepDistAt_div_pow_ellAlpha [Nonempty S] {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    Tendsto (fun t : ℕ ↦ sepDistAt P π α t / dominantLambda hP hrev hπ α ^ t)
      atTop (nhds (ellAlpha hP hrev hπ α)) := by
  intro hπ
  have hlam_pos : 0 < dominantLambda hP hrev hπ α :=
    dominantLambda_pos hP hrev hπ_prob hπ hα hne hspec
  have hvec := tendsto_muTime_sub_pi_div_pow_dominantLambda hP hIrr hrev hπ_prob hspec hα hne
  have hcoord (y : S) :
      Tendsto (fun t : ℕ ↦
        -(((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) y / π y))
        atTop (nhds (-(dominantVector hP hrev hπ α y / π y))) := by
    have hy := (continuous_apply y).continuousAt.tendsto.comp hvec
    exact (hy.div_const (π y)).neg
  have hsup := tendsto_sup'_univ hcoord
  have hEq (t : ℕ) :
      sepDistAt P π α t / dominantLambda hP hrev hπ α ^ t =
        Finset.univ.sup' Finset.univ_nonempty
          (fun y ↦ -(((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) y / π y)) := by
    have hpow_pos : 0 < dominantLambda hP hrev hπ α ^ t := pow_pos hlam_pos t
    rw [sepDistAt_apply]
    refine le_antisymm ?_ ?_
    · rw [div_le_iff₀ hpow_pos]
      refine Finset.sup'_le _ _ fun y _ ↦ ?_
      have hterm : 1 - (α ᵥ* P ^ t) y / π y =
          (-(((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) y / π y)) *
            dominantLambda hP hrev hπ α ^ t := by
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, muTime_apply]
        field_simp [(hπ y).ne', hpow_pos.ne']
        ring
      rw [hterm]
      exact mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun z ↦
          -(((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) z / π z))
          (Finset.mem_univ y)) hpow_pos.le
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      have hterm : -(((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) y / π y) =
          (1 - (α ᵥ* P ^ t) y / π y) / dominantLambda hP hrev hπ α ^ t := by
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, muTime_apply]
        field_simp [(hπ y).ne', hpow_pos.ne']
        ring
      rw [hterm]
      exact div_le_div_of_nonneg_right
        (Finset.le_sup' (fun z ↦ 1 - (α ᵥ* P ^ t) z / π z) (Finset.mem_univ y)) hpow_pos.le
  simpa only [hEq, ellAlpha_def] using hsup

/-- Convergence of the affine conditional distribution `phiAffine P π α t` to `yaglomLimitVec`. -/
theorem tendsto_phiAffine_yaglomLimitVec [Nonempty S] {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    Tendsto (phiAffine P π α) atTop (nhds (yaglomLimitVec hP hrev hπ α)) := by
  intro hπ
  have hstat := hrev.isStationaryMeasure hP
  have hunit := isUnit_of_spectrum_pos hspec
  have hlam_pos : 0 < dominantLambda hP hrev hπ α :=
    dominantLambda_pos hP hrev hπ_prob hπ hα hne hspec
  have hell_pos : 0 < ellAlpha hP hrev hπ α :=
    ellAlpha_pos hP hrev hπ_prob hπ hα hne
  have hvec := tendsto_muTime_sub_pi_div_pow_dominantLambda hP hIrr hrev hπ_prob hspec hα hne
  have hsep := tendsto_sepDistAt_div_pow_ellAlpha hP hIrr hrev hπ_prob hspec hα hne
  have hinv : Tendsto (fun t : ℕ ↦ 1 / (sepDistAt P π α t / dominantLambda hP hrev hπ α ^ t))
      atTop (nhds (1 / ellAlpha hP hrev hπ α)) :=
    tendsto_const_nhds.div hsep hell_pos.ne'
  have hsmul := hinv.smul hvec
  have hadd := hsmul.add (tendsto_const_nhds (x := π))
  rw [yaglomLimitVec_def]
  refine hadd.congr fun t ↦ ?_
  have hs_pos := sepDistAt_pos_of_isUnit hP hstat hα hπ_prob hπ hunit hne t
  have hpow_pos : 0 < dominantLambda hP hrev hπ α ^ t := pow_pos hlam_pos t
  rw [phiAffine_eq_of_pos hs_pos, smul_smul]
  congr 2
  field_simp [hs_pos.ne', hpow_pos.ne']

/-- **Theorem 2.3 (Existence and explicit formula for the Yaglom limit)**: if $P$ is reversible,
irreducible, and has strictly positive real spectrum, then for every initial distribution
$\alpha \ne \pi$ and every inclusive sharp strong stationary time $\tau$,
$\lim_{t \to \infty} \varphi_t^\alpha = \varphi_\star^\alpha$. -/
theorem tendsto_condPhi_yaglomLimitVec {Ω : Type*} [MeasurableSpace Ω] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π)
    (hτ : IsSharpStrongStationaryTime Q X hπ_prob.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    Tendsto (condPhi Q X τ) atTop (nhds (yaglomLimitVec hP hrev hπ α)) := by
  intro hπ
  have hstat := hrev.isStationaryMeasure hP
  have hunit := isUnit_of_spectrum_pos hspec
  have hEq (t : ℕ) : condPhi Q X τ t = phiAffine P π α t :=
    condPhi_eq_phiAffine Q hP hα hπ_prob hπ hτ hX_law
      (sepDistAt_pos_of_isUnit hP hstat hα hπ_prob hπ hunit hne t)
  simpa only [funext hEq] using tendsto_phiAffine_yaglomLimitVec hP hIrr hrev hπ_prob hspec hα hne

/-- Coordinatewise form of Theorem 2.3: for every state $y \in S$,
$\lim_{t \to \infty} \mathbb{P}_\alpha(X_t = y \mid \tau_\pi^\alpha > t) = \varphi_\star^\alpha(y)$.
-/
theorem tendsto_condPhi_yaglomLimitVec_apply {Ω : Type*} [MeasurableSpace Ω] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (Q : Measure Ω) [IsProbabilityMeasure Q]
    {X : ℕ → Ω → S} {τ : Ω → WithTop ℕ} {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π)
    (hτ : IsSharpStrongStationaryTime Q X hπ_prob.toPMF.toMeasure τ)
    (hX_law : ∀ t, Q.map (X t) = ((hP.pow t).vecMul_isProbDist hα).toPMF.toMeasure) (y : S) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    Tendsto (fun t ↦ condPhi Q X τ t y) atTop (nhds (yaglomLimitVec hP hrev hπ α y)) := by
  intro hπ
  exact (continuous_apply y).continuousAt.tendsto.comp
    (tendsto_condPhi_yaglomLimitVec Q hP hIrr hrev hπ_prob hspec hα hne hτ hX_law)

private lemma dominantVector_eq_spectralProj {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P π) (hπ : ∀ x, 0 < π x) :
    dominantVector hP hrev hπ α =
      spectralProj hP hrev hπ (dominantLambda hP hrev hπ α) α := by
  classical
  rw [dominantVector_def, spectralProj_def, dominantIndices_def, activeIndices_def,
    Finset.filter_filter]
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hj hnot
    have h0 : α ⬝ᵥ rightEigenvec hP hrev hπ j = 0 := by
      by_contra hne
      exact hnot hne hj
    rw [h0, zero_smul]

/-- **Corollary 2.4 (simple dominant eigenvalue, oriented left eigenvector)**: when $\lambda^\alpha$
is a simple mean-zero eigenvalue and $v$ is any nonzero left eigenvector for $\lambda^\alpha$
oriented so that $\sum_y \alpha(y) v(y)/\pi(y) > 0$, the set $\mathcal{X}_- = \{y \in S \mid v(y) <
0\}$ is nonempty and
$\varphi_\star^\alpha = \pi + \bigl(\max_{y \in \mathcal{X}_-} |v(y)\pi(y)^{-1}|\bigr)^{-1} v$. -/
theorem yaglomLimitVec_eq_of_unique_dominant_of_pos [Nonempty S] {P : Matrix S S ℝ} {π α v : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (huniq : ∃! j, meanZeroEigenvalues hP hrev
      (hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))
      j = dominantLambda hP hrev
        (hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))
        α)
    (hv : v ᵥ* P = dominantLambda hP hrev
      (hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))
      α • v)
    (hv0 : v ≠ 0)
    (hpos : 0 < ∑ y : S, α y * (v y / π y)) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    ∃ hneg : (Finset.univ.filter (fun y : S ↦ v y < 0)).Nonempty,
      yaglomLimitVec hP hrev hπ α =
        π + (1 / (Finset.univ.filter (fun y : S ↦ v y < 0)).sup' hneg
          (fun y ↦ |v y * (π y)⁻¹|)) • v := by
  classical
  intro hπ
  have hlam_lt : dominantLambda hP hrev hπ α < 1 :=
    dominantLambda_lt_one hP hIrr hrev hπ_prob hπ hspec α
  have hv_sum0 : v ⬝ᵥ (fun _ ↦ 1) = 0 := by
    have h1 : (v ᵥ* P) ⬝ᵥ (fun _ ↦ 1) = v ⬝ᵥ (fun _ ↦ 1) := by
      simp only [dotProduct, vecMul, mul_one]
      calc ∑ y : S, ∑ x : S, v x * P x y
          = ∑ x : S, ∑ y : S, v x * P x y := Finset.sum_comm
        _ = ∑ x : S, v x * ∑ y : S, P x y :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ x : S, v x := Finset.sum_congr rfl fun x _ ↦ by rw [hP.row_sum x, mul_one]
    rw [hv, smul_dotProduct, smul_eq_mul] at h1
    have hmul : (1 - dominantLambda hP hrev hπ α) * (v ⬝ᵥ (fun _ ↦ 1)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlam_lt.ne')
  have hdom_sp : dominantVector hP hrev hπ α =
      ((α ⬝ᵥ (fun x ↦ v x / π x)) / (∑ x, v x ^ 2 / π x)) • v := by
    rw [dominantVector_eq_spectralProj]
    exact spectralProj_eq_smul_of_unique hP hrev hπ_prob hπ huniq hv hv0 hv_sum0 α
  set c : ℝ := (α ⬝ᵥ (fun x ↦ v x / π x)) / (∑ x, v x ^ 2 / π x)
  have hden_pos : 0 < ∑ x : S, v x ^ 2 / π x := by
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, v x₀ ≠ 0 := by
      by_contra hno; push Not at hno; exact hv0 (funext hno)
    exact Finset.sum_pos' (fun x _ ↦ div_nonneg (sq_nonneg _) (hπ x).le)
      ⟨x₀, Finset.mem_univ x₀, div_pos (sq_pos_of_ne_zero hx₀) (hπ x₀)⟩
  have hc_pos : 0 < c := div_pos hpos hden_pos
  have hneg : (Finset.univ.filter (fun y : S ↦ v y < 0)).Nonempty := by
    by_contra hno
    rw [Finset.not_nonempty_iff_eq_empty] at hno
    have hnn : ∀ y : S, 0 ≤ v y := by
      intro y; by_contra hlt; push Not at hlt
      have hm : y ∈ Finset.univ.filter (fun z : S ↦ v z < 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩
      rw [hno] at hm; exact Finset.notMem_empty y hm
    have hsum_v : ∑ y : S, v y = 0 := by simpa [dotProduct] using hv_sum0
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hnn y).mp hsum_v
    exact hv0 (funext fun y ↦ hz y (Finset.mem_univ y))
  set M : ℝ := (Finset.univ.filter (fun y : S ↦ v y < 0)).sup' hneg (fun y ↦ |v y * (π y)⁻¹|)
  have hM_pos : 0 < M := by
    obtain ⟨y₀, hy₀⟩ := hneg
    have hlt0 : v y₀ < 0 := (Finset.mem_filter.mp hy₀).2
    have hpos0 : 0 < |v y₀ * (π y₀)⁻¹| :=
      abs_pos.mpr (mul_ne_zero hlt0.ne (inv_ne_zero (hπ y₀).ne'))
    exact hpos0.trans_le (Finset.le_sup' (fun y ↦ |v y * (π y)⁻¹|) hy₀)
  have hell_eq : ellAlpha hP hrev hπ α = c * M := by
    rw [ellAlpha_def]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y _ ↦ ?_
      rw [hdom_sp, Pi.smul_apply, smul_eq_mul]
      by_cases hvy : v y < 0
      · have hy_mem : y ∈ Finset.univ.filter (fun z : S ↦ v z < 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hvy⟩
        have habs : -(v y / π y) = |v y * (π y)⁻¹| := by
          rw [← div_eq_mul_inv, abs_of_neg (div_neg_of_neg_of_pos hvy (hπ y))]
        have hrew : -(c * v y / π y) = c * -(v y / π y) := by ring
        rw [hrew, habs]
        exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun z ↦ |v z * (π z)⁻¹|) hy_mem) hc_pos.le
      · push Not at hvy
        have hle0 : -(c * v y / π y) ≤ 0 :=
          neg_nonpos.mpr (div_nonneg (mul_nonneg hc_pos.le hvy) (hπ y).le)
        exact hle0.trans (mul_nonneg hc_pos.le hM_pos.le)
    · obtain ⟨y₀, hy₀, hMy₀⟩ :=
        Finset.exists_mem_eq_sup' hneg (fun y : S ↦ |v y * (π y)⁻¹|)
      have hvy₀ : v y₀ < 0 := (Finset.mem_filter.mp hy₀).2
      have habs : |v y₀ * (π y₀)⁻¹| = -(v y₀ / π y₀) := by
        rw [← div_eq_mul_inv, abs_of_neg (div_neg_of_neg_of_pos hvy₀ (hπ y₀))]
      have hM_val : M = -(v y₀ / π y₀) := hMy₀.trans habs
      rw [hM_val]
      have hrew : c * -(v y₀ / π y₀) = -(dominantVector hP hrev hπ α y₀ / π y₀) := by
        rw [hdom_sp, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrew]
      exact Finset.le_sup' (fun z ↦ -(dominantVector hP hrev hπ α z / π z)) (Finset.mem_univ y₀)
  refine ⟨hneg, ?_⟩
  rw [yaglomLimitVec_def, hdom_sp, hell_eq, smul_smul, add_comm]
  congr 2
  change 1 / (c * M) * c = 1 / M
  field_simp [hc_pos.ne', hM_pos.ne']

/-- **Corollary 2.4 (sign-aware general orientation)**: for any nonzero left eigenvector $v$ of a
simple dominant eigenvalue $\lambda^\alpha$, setting $f(y) = v(y)/\pi(y)$, one has $\alpha \cdot f
\ne 0$ and $\varphi_\star^\alpha$ equals $\pi + (\max_{y : v(y) < 0} |v(y)\pi(y)^{-1}|)^{-1} v$
when $\alpha \cdot f > 0$, or $\pi - (\max_{y : v(y) > 0} |v(y)\pi(y)^{-1}|)^{-1} v$ when
$\alpha \cdot f < 0$. -/
theorem yaglomLimitVec_eq_of_unique_dominant [Nonempty S] {P : Matrix S S ℝ} {π α v : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π)
    (huniq : ∃! j, meanZeroEigenvalues hP hrev
      (hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))
      j = dominantLambda hP hrev
        (hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))
        α)
    (hv : v ᵥ* P = dominantLambda hP hrev
      (hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))
      α • v)
    (hv0 : v ≠ 0) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    (∑ y : S, α y * (v y / π y) ≠ 0) ∧
      ((0 < ∑ y : S, α y * (v y / π y) →
        ∃ hneg : (Finset.univ.filter (fun y : S ↦ v y < 0)).Nonempty,
          yaglomLimitVec hP hrev hπ α =
            π + (1 / (Finset.univ.filter (fun y : S ↦ v y < 0)).sup' hneg
              (fun y ↦ |v y * (π y)⁻¹|)) • v) ∧
       (∑ y : S, α y * (v y / π y) < 0 →
        ∃ hpos : (Finset.univ.filter (fun y : S ↦ 0 < v y)).Nonempty,
          yaglomLimitVec hP hrev hπ α =
            π - (1 / (Finset.univ.filter (fun y : S ↦ 0 < v y)).sup' hpos
              (fun y ↦ |v y * (π y)⁻¹|)) • v)) := by
  intro hπ
  have hlam_lt : dominantLambda hP hrev hπ α < 1 :=
    dominantLambda_lt_one hP hIrr hrev hπ_prob hπ hspec α
  have hv_sum0 : v ⬝ᵥ (fun _ ↦ 1) = 0 := by
    have h1 : (v ᵥ* P) ⬝ᵥ (fun _ ↦ 1) = v ⬝ᵥ (fun _ ↦ 1) := by
      simp only [dotProduct, vecMul, mul_one]
      calc ∑ y : S, ∑ x : S, v x * P x y
          = ∑ x : S, ∑ y : S, v x * P x y := Finset.sum_comm
        _ = ∑ x : S, v x * ∑ y : S, P x y :=
            Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum ..).symm
        _ = ∑ x : S, v x := Finset.sum_congr rfl fun x _ ↦ by rw [hP.row_sum x, mul_one]
    rw [hv, smul_dotProduct, smul_eq_mul] at h1
    have hmul : (1 - dominantLambda hP hrev hπ α) * (v ⬝ᵥ (fun _ ↦ 1)) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hlam_lt.ne')
  have hdom_sp : dominantVector hP hrev hπ α =
      ((α ⬝ᵥ (fun x ↦ v x / π x)) / (∑ x, v x ^ 2 / π x)) • v := by
    rw [dominantVector_eq_spectralProj]
    exact spectralProj_eq_smul_of_unique hP hrev hπ_prob hπ huniq hv hv0 hv_sum0 α
  have hdot_ne : ∑ y : S, α y * (v y / π y) ≠ 0 := by
    intro h0
    have hzero : α ⬝ᵥ (fun x ↦ v x / π x) = 0 := h0
    rw [hzero, zero_div, zero_smul] at hdom_sp
    exact dominantVector_ne_zero hP hrev hπ_prob hπ hα hne hdom_sp
  refine ⟨hdot_ne, fun hp ↦ yaglomLimitVec_eq_of_unique_dominant_of_pos
    hP hIrr hrev hπ_prob hspec huniq hv hv0 hp, fun hn ↦ ?_⟩
  have hneg_v : (-v) ᵥ* P = dominantLambda hP hrev hπ α • (-v) := by
    rw [Matrix.neg_vecMul, hv, smul_neg]
  have hneg_v0 : -v ≠ 0 := neg_ne_zero.mpr hv0
  have hneg_pos : 0 < ∑ y : S, α y * ((-v) y / π y) := by
    have hrew : ∑ y : S, α y * ((-v) y / π y) = -(∑ y : S, α y * (v y / π y)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [neg_div, mul_neg]
    rw [hrew]
    exact neg_pos.mpr hn
  obtain ⟨hpos_filt, heq⟩ := yaglomLimitVec_eq_of_unique_dominant_of_pos
    hP hIrr hrev hπ_prob hspec huniq hneg_v hneg_v0 hneg_pos
  have hfilt_eq : Finset.univ.filter (fun y : S ↦ (-v) y < 0) =
      Finset.univ.filter (fun y : S ↦ 0 < v y) := by
    ext y; simp
  have hpos' : (Finset.univ.filter (fun y : S ↦ 0 < v y)).Nonempty := hfilt_eq ▸ hpos_filt
  refine ⟨hpos', ?_⟩
  rw [heq, sub_eq_add_neg, smul_neg]
  congr 2
  have hsup_eq : (Finset.univ.filter (fun y : S ↦ (-v) y < 0)).sup' hpos_filt
      (fun y ↦ |(-v) y * (π y)⁻¹|) =
      (Finset.univ.filter (fun y : S ↦ 0 < v y)).sup' hpos' (fun y ↦ |v y * (π y)⁻¹|) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun y hy ↦ ?_
      have hy' : y ∈ Finset.univ.filter (fun z : S ↦ 0 < v z) := hfilt_eq ▸ hy
      have habs : |(-v) y * (π y)⁻¹| = |v y * (π y)⁻¹| := by simp [neg_mul]
      rw [habs]
      exact Finset.le_sup' (fun z ↦ |v z * (π z)⁻¹|) hy'
    · refine Finset.sup'_le _ _ fun y hy ↦ ?_
      have hy' : y ∈ Finset.univ.filter (fun z : S ↦ (-v) z < 0) := hfilt_eq.symm ▸ hy
      have habs : |v y * (π y)⁻¹| = |(-v) y * (π y)⁻¹| := by simp [neg_mul]
      rw [habs]
      exact Finset.le_sup' (fun z ↦ |(-v) z * (π z)⁻¹|) hy'
  rw [hsup_eq]

/-- **Corollary 2.4 (distinct eigenvalues specialization)**: when all mean-zero eigenvalues of $P$
are pairwise distinct, any nonzero left eigenvector $v$ for $\lambda^\alpha$ oriented with
$\sum_y \alpha(y) v(y)/\pi(y) > 0$ satisfies $\varphi_\star^\alpha = \pi +
(\max_{y : v(y) < 0} |v(y)\pi(y)^{-1}|)^{-1} v$. -/
theorem yaglomLimitVec_eq_of_distinct_eigenvalues [Nonempty S] {P : Matrix S S ℝ} {π α v : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π)
    (hinj : Function.Injective (meanZeroEigenvalues hP hrev
      (hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))))
    (hv : v ᵥ* P = dominantLambda hP hrev
      (hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP))
      α • v)
    (hv0 : v ≠ 0)
    (hpos : 0 < ∑ y : S, α y * (v y / π y)) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    ∃ hneg : (Finset.univ.filter (fun y : S ↦ v y < 0)).Nonempty,
      yaglomLimitVec hP hrev hπ α =
        π + (1 / (Finset.univ.filter (fun y : S ↦ v y < 0)).sup' hneg
          (fun y ↦ |v y * (π y)⁻¹|)) • v := by
  intro hπ
  obtain ⟨j₀, hj₀⟩ := dominantIndices_nonempty hP hrev hπ_prob hπ hα hne
  have huniq : ∃! j, meanZeroEigenvalues hP hrev hπ j = dominantLambda hP hrev hπ α :=
    ⟨j₀, ((mem_dominantIndices_iff hP hrev hπ α j₀).mp hj₀).2,
      fun j hj ↦ hinj (hj.trans ((mem_dominantIndices_iff hP hrev hπ α j₀).mp hj₀).2.symm)⟩
  exact yaglomLimitVec_eq_of_unique_dominant_of_pos
    hP hIrr hrev hπ_prob hspec huniq hv hv0 hpos

/-- **Corollary 2.5 (Spectral and exponential decay properties of the Yaglom limit)**:
for every reversible irreducible stochastic matrix $P$ with strictly positive spectrum and every
$\alpha \ne \pi$, there exists $(v^\alpha, \lambda^\alpha) \in (S \to \mathbb{R}) \times (0, 1)$
with $v^\alpha P = \lambda^\alpha v^\alpha$ such that:
1. $\varphi_\star^\alpha = v^\alpha + \pi$,
2. $\varphi_\star^\alpha P^t = (\lambda^\alpha)^t \varphi_\star^\alpha +
   (1 - (\lambda^\alpha)^t)\pi$ for all $t \in \mathbb{N}$,
3. $\lim_{t \to \infty} (s_t^\alpha)^{1/t} = \lambda^\alpha$, and
4. there exists $y \in S$ with $\varphi_\star^\alpha(y) = 0$. -/
theorem yaglom_eigenpair_consequences [Nonempty S] {P : Matrix S S ℝ} {π α : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    ∃ (v : S → ℝ) (lam : ℝ),
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      v ᵥ* P = lam • v ∧
      yaglomLimitVec hP hrev hπ α = v + π ∧
      (∀ t : ℕ, yaglomLimitVec hP hrev hπ α ᵥ* P ^ t =
        lam ^ t • yaglomLimitVec hP hrev hπ α + (1 - lam ^ t) • π) ∧
      Tendsto (fun t : ℕ ↦ (sepDistAt P π α t) ^ ((1 : ℝ) / t)) atTop (nhds lam) ∧
      ∃ y : S, yaglomLimitVec hP hrev hπ α y = 0 := by
  intro hπ
  have hstat := hrev.isStationaryMeasure hP
  have hunit := isUnit_of_spectrum_pos hspec
  set lam : ℝ := dominantLambda hP hrev hπ α
  set v : S → ℝ := (1 / ellAlpha hP hrev hπ α) • dominantVector hP hrev hπ α
  have hlam_pos : 0 < lam := dominantLambda_pos hP hrev hπ_prob hπ hα hne hspec
  have hlam_lt : lam < 1 := dominantLambda_lt_one hP hIrr hrev hπ_prob hπ hspec α
  have hell_pos : 0 < ellAlpha hP hrev hπ α := ellAlpha_pos hP hrev hπ_prob hπ hα hne
  have hv_eig : v ᵥ* P = lam • v := by
    rw [Matrix.smul_vecMul, dominantVector_vecMul, smul_comm]
  have hphi_eq : yaglomLimitVec hP hrev hπ α = v + π := rfl
  have hpow : ∀ t : ℕ, yaglomLimitVec hP hrev hπ α ᵥ* P ^ t =
      lam ^ t • yaglomLimitVec hP hrev hπ α + (1 - lam ^ t) • π := by
    intro t
    have hv_pow : v ᵥ* P ^ t = lam ^ t • v := by
      induction t with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, hv_eig, smul_smul, mul_comm,
          ← pow_succ']
    rw [hphi_eq, Matrix.add_vecMul, hv_pow, hstat.pow t, smul_add, add_assoc]
    congr 1
    rw [← add_smul, add_sub_cancel, one_smul]
  have hdecay : Tendsto (fun t : ℕ ↦ (sepDistAt P π α t) ^ ((1 : ℝ) / t)) atTop (nhds lam) := by
    have hsep := tendsto_sepDistAt_div_pow_ellAlpha hP hIrr hrev hπ_prob hspec hα hne
    have hexp : Tendsto (fun t : ℕ ↦ (1 : ℝ) / t) atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hrpow : Tendsto
        (fun t : ℕ ↦ (sepDistAt P π α t / lam ^ t) ^ ((1 : ℝ) / t))
        atTop (nhds (ellAlpha hP hrev hπ α ^ (0 : ℝ))) :=
      Filter.Tendsto.rpow hsep hexp (Or.inl hell_pos.ne')
    rw [Real.rpow_zero] at hrpow
    have hmul : Tendsto
        (fun t : ℕ ↦ (sepDistAt P π α t / lam ^ t) ^ ((1 : ℝ) / t) * lam)
        atTop (nhds lam) := by
      simpa using hrpow.mul_const lam
    refine hmul.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with t ht
    have hst_nn : 0 ≤ sepDistAt P π α t := sepDistAt_nonneg hP hα hπ_prob hπ t
    have hpow_pos : 0 < lam ^ t := pow_pos hlam_pos t
    have hdiv_nn : 0 ≤ sepDistAt P π α t / lam ^ t := div_nonneg hst_nn hpow_pos.le
    have hsplit : sepDistAt P π α t = (sepDistAt P π α t / lam ^ t) * lam ^ t :=
      (div_mul_cancel₀ _ hpow_pos.ne').symm
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    conv_rhs => rw [hsplit]
    rw [Real.mul_rpow hdiv_nn hpow_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le,
      mul_one_div_cancel ht_ne, Real.rpow_one]
  exact ⟨v, lam, ⟨hlam_pos, hlam_lt⟩, hv_eig, hphi_eq, hpow, hdecay,
    exists_yaglomLimitVec_eq_zero hP hrev hπ_prob hπ hα hne⟩

/-- **Asymptotic identification of the spectral Yaglom limit**: if $\mu > 0$ and $w \ne 0$ satisfy
$\mu^{-t}(\mu_t^\alpha - \pi) \to w$ as $t \to \infty$, then $\lambda^\alpha = \mu$,
$v^\alpha = w$, $\ell^\alpha = \max_y (-w(y)/\pi(y))$, and
$\varphi_\star^\alpha = (\ell^\alpha)^{-1} w + \pi$. -/
theorem yaglomLimitVec_eq_of_asymptotic [Nonempty S] {P : Matrix S S ℝ} {π α w : S → ℝ} {μ : ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hrev : IsReversibleMeasure P π)
    (hπ_prob : IsProbDist π) (hspec : ∀ r ∈ spectrum ℝ P, 0 < r)
    (hα : IsProbDist α) (hne : α ≠ π) (hμ : 0 < μ) (hw : w ≠ 0)
    (htend : Tendsto (fun t : ℕ ↦ (1 / μ ^ t) • (muTime P α t - π)) atTop (nhds w)) :
    let hπ := hπ_prob.pos_of_isIrreducible_of_isStationaryMeasure hIrr (hrev.isStationaryMeasure hP)
    dominantLambda hP hrev hπ α = μ ∧
      dominantVector hP hrev hπ α = w ∧
      ellAlpha hP hrev hπ α =
        Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -(w y / π y)) ∧
      yaglomLimitVec hP hrev hπ α =
        (1 / Finset.univ.sup' Finset.univ_nonempty (fun y ↦ -(w y / π y))) • w + π := by
  intro hπ
  have hlam_pos : 0 < dominantLambda hP hrev hπ α :=
    dominantLambda_pos hP hrev hπ_prob hπ hα hne hspec
  have hv_ne : dominantVector hP hrev hπ α ≠ 0 :=
    dominantVector_ne_zero hP hrev hπ_prob hπ hα hne
  have hvec := tendsto_muTime_sub_pi_div_pow_dominantLambda hP hIrr hrev hπ_prob hspec hα hne
  have hlam_eq : dominantLambda hP hrev hπ α = μ := by
    rcases lt_trichotomy (dominantLambda hP hrev hπ α) μ with hlt | heq | hgt
    · obtain ⟨y₀, hy₀⟩ : ∃ y₀ : S, w y₀ ≠ 0 := by
        by_contra hno; push Not at hno; exact hw (funext hno)
      have h0 : Tendsto (fun t : ℕ ↦ ((1 / μ ^ t) • (muTime P α t - π)) y₀) atTop (nhds (w y₀)) :=
        (continuous_apply y₀).continuousAt.tendsto.comp htend
      have h1 : Tendsto (fun t : ℕ ↦
          ((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) y₀)
          atTop (nhds (dominantVector hP hrev hπ α y₀)) :=
        (continuous_apply y₀).continuousAt.tendsto.comp hvec
      have hr : Tendsto (fun t : ℕ ↦ (dominantLambda hP hrev hπ α / μ) ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hlam_pos.le hμ.le)
          ((div_lt_one hμ).mpr hlt)
      have hprod := hr.mul h1
      rw [zero_mul] at hprod
      have hcongr : (fun t : ℕ ↦ (dominantLambda hP hrev hπ α / μ) ^ t *
          ((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) y₀) =
          (fun t : ℕ ↦ ((1 / μ ^ t) • (muTime P α t - π)) y₀) := by
        ext t
        have h1_pos : 0 < dominantLambda hP hrev hπ α ^ t := pow_pos hlam_pos t
        have h2_pos : 0 < μ ^ t := pow_pos hμ t
        simp only [Pi.smul_apply, smul_eq_mul, div_pow]
        field_simp [h1_pos.ne', h2_pos.ne']
      rw [hcongr] at hprod
      exact absurd (tendsto_nhds_unique h0 hprod) hy₀
    · exact heq
    · obtain ⟨y₁, hy₁⟩ : ∃ y₁ : S, dominantVector hP hrev hπ α y₁ ≠ 0 := by
        by_contra hno; push Not at hno; exact hv_ne (funext hno)
      have h0 : Tendsto (fun t : ℕ ↦ ((1 / μ ^ t) • (muTime P α t - π)) y₁) atTop (nhds (w y₁)) :=
        (continuous_apply y₁).continuousAt.tendsto.comp htend
      have h1 : Tendsto (fun t : ℕ ↦
          ((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) y₁)
          atTop (nhds (dominantVector hP hrev hπ α y₁)) :=
        (continuous_apply y₁).continuousAt.tendsto.comp hvec
      have hr : Tendsto (fun t : ℕ ↦ (μ / dominantLambda hP hrev hπ α) ^ t) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hμ.le hlam_pos.le)
          ((div_lt_one hlam_pos).mpr hgt)
      have hprod := hr.mul h0
      rw [zero_mul] at hprod
      have hcongr : (fun t : ℕ ↦ (μ / dominantLambda hP hrev hπ α) ^ t *
          ((1 / μ ^ t) • (muTime P α t - π)) y₁) =
          (fun t : ℕ ↦ ((1 / dominantLambda hP hrev hπ α ^ t) • (muTime P α t - π)) y₁) := by
        ext t
        have h1_pos : 0 < dominantLambda hP hrev hπ α ^ t := pow_pos hlam_pos t
        have h2_pos : 0 < μ ^ t := pow_pos hμ t
        simp only [Pi.smul_apply, smul_eq_mul, div_pow]
        field_simp [h1_pos.ne', h2_pos.ne']
      rw [hcongr] at hprod
      exact absurd (tendsto_nhds_unique h1 hprod) hy₁
  have hv_eq : dominantVector hP hrev hπ α = w := by
    dsimp only at hvec
    rw [hlam_eq] at hvec
    exact tendsto_nhds_unique hvec htend
  refine ⟨hlam_eq, hv_eq, ?_, ?_⟩
  · rw [ellAlpha_def, hv_eq]
  · rw [yaglomLimitVec_def, ellAlpha_def, hv_eq]

end YaglomConvergence

end Papers.arxiv_2409_19246
