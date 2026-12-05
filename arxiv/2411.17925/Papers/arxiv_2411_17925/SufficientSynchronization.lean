module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhiram Gorle, "Stability and
   Synchronization of Kuramoto Oscillators", arXiv:2411.17925, https://arxiv.org/abs/2411.17925.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2411_17925.OrderParameter

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sufficient Conditions and Exponential Rate for Kuramoto Synchronization

This module formalizes sufficient synchronization conditions, positive invariance of the
phase-cohesive box, asymptotic frequency synchronization, and the exponential convergence rate
(together with an explicit counterexample to the unadjusted square-root rate) for the all-to-all
Kuramoto model:

1. **Cohesive phase box and trigonometric coupling identity**: the compact phase-difference box
   `cohesiveBox` ($\mathcal{D}(\epsilon) = \{\theta \mid \forall i, j,\ |\theta_i - \theta_j| \le
   \pi/2 - 2\epsilon\}$) and the half-angle trigonometric identity `sin_triple_sum_eq_mul_one_sub`.
2. **Positive invariance of the cohesive box**: `cohesiveBox_positively_invariant` and its
   frequency-spread corollary `cohesiveBox_positively_invariant_of_bounds`, showing that when
   $N \ge 2$, $0 < \epsilon < \pi/4$, and $N |\omega_i - \omega_j| < 2 K \cos(2\epsilon)$ for all
   $i, j$, any trajectory starting in $\mathcal{D}(\epsilon)$ remains in $\mathcal{D}(\epsilon)$
   for all $t \ge 0$.
3. **Asymptotic frequency synchronization**: `asymptoticFrequencySync_of_mem_cohesiveBox`
   ($\dot{\theta}_i(t) - \dot{\theta}_j(t) \to 0$) and `tendsto_kuramotoVectorField_mean_atTop`
   ($\dot{\theta}_i(t) \to \frac{1}{N} \sum_k \omega_k$) as $t \to \infty$.
4. **Frequency deviation energy and exponential synchronization**: `freqDeviation`, the energy
   dissipation identity `hasDerivAt_sum_sq_freqDeviation`, the repaired exponential convergence rate
   `exponentialFrequencySync_rate` (with rate $K \sin(2\epsilon)$), the pairwise frequency bound
   `exponentialFrequencySync_pairwise_rate`, and the weaker square-root rate
   `exponentialFrequencySync_sqrt_rate_of_ge_one` when $K \sin(2\epsilon) \ge 1$.
5. **Counterexample to the unadjusted square-root rate**:
   `erratum_exponential_rate_sqrt_counterexample` on `Fin 2` with $\omega = 0$,
   $\epsilon = \pi / 12$, and $K = 1 / 8$, showing that the norm of the frequency deviation decays
   at rate $1 / 8 = K \sin(2\epsilon)$ rather than $\sqrt{K \sin(2\epsilon)} = 1 / 4$.

## Main declarations

* `Papers.«arxiv-2411.17925».cohesiveBox`,
  `Papers.«arxiv-2411.17925».cohesiveBox_def`,
  `Papers.«arxiv-2411.17925».mem_cohesiveBox_iff`: phase-cohesive box $\mathcal{D}(\epsilon)$.
* `Papers.«arxiv-2411.17925».sin_triple_sum_eq_mul_one_sub`: trigonometric identity rewriting
  $\frac{1}{N}(\sin(\theta_i - \theta_j) + \sin(\theta_k - \theta_i) + \sin(\theta_j - \theta_k))$.
* `Papers.«arxiv-2411.17925».cohesiveBox_positively_invariant`,
  `Papers.«arxiv-2411.17925».cohesiveBox_positively_invariant_of_bounds`: positive invariance of
  $\mathcal{D}(\epsilon)$ for $t \ge 0$.
* `Papers.«arxiv-2411.17925».asymptoticFrequencySync_of_mem_cohesiveBox`,
  `Papers.«arxiv-2411.17925».tendsto_kuramotoVectorField_mean_atTop`: asymptotic frequency
  synchronization and convergence to the mean natural frequency.
* `Papers.«arxiv-2411.17925».freqDeviation`,
  `Papers.«arxiv-2411.17925».hasDerivAt_sum_sq_freqDeviation`,
  `Papers.«arxiv-2411.17925».exponentialFrequencySync_rate`,
  `Papers.«arxiv-2411.17925».exponentialFrequencySync_pairwise_rate`,
  `Papers.«arxiv-2411.17925».exponentialFrequencySync_sqrt_rate_of_ge_one`: energy dissipation and
  exponential synchronization bounds.
* `Papers.«arxiv-2411.17925».erratum_exponential_rate_sqrt_counterexample`,
  `Papers.«arxiv-2411.17925».erratum_exponential_rate_sqrt_not_bound`: explicit two-oscillator
  counterexample to the rate $\sqrt{K \sin(2\epsilon)}$ when $K \sin(2\epsilon) < 1$.

## Source correspondence

Formalizes Section 3.4 ("Sufficient condition for Synchronization", Result 1 and Result 2) and
Section 3.5 ("Exponential Synchronization:", Result 3) of `main.tex`
(`arXiv:2411.17925`).

## Formalization notes

* **Section 3.5, Result 3 (exponential synchronization rate)**: The source states that trajectories
  starting in $\mathcal{D}(\epsilon)$ synchronize exponentially at a rate no worse than
  $\sqrt{K \sin(2\epsilon)}$. In the derivation, the quadratic form identity
  $\sum_{i,j} (\delta_i - \delta_j)^2 = 2 N \|\delta\|_2^2$ (together with $S = \frac{1}{2}
  \|\delta\|_2^2$) yields $\frac{d}{dt}\|\delta\|_2^2 \le -2 K \sin(2\epsilon)\|\delta\|_2^2$,
  so $\|\delta(t)\|_2 \le e^{-K \sin(2\epsilon) t}\|\delta(0)\|_2$, giving exponential rate
  $K \sin(2\epsilon)$ (`exponentialFrequencySync_rate`). The bound with rate
  $\sqrt{K \sin(2\epsilon)}$ holds when $K \sin(2\epsilon) \ge 1$
  (`exponentialFrequencySync_sqrt_rate_of_ge_one`), but fails in general when
  $0 < K \sin(2\epsilon) < 1$, as demonstrated by `erratum_exponential_rate_sqrt_counterexample` on
  `Fin 2` with $\omega = 0$, $\epsilon = \pi / 12$, $K = 1 / 8$, and initial phases $(\pi/3, 0)$,
  where $K \sin(2\epsilon) = 1 / 16$ and $\|\delta(t)\|_2$ decays like $e^{-t/8}$ rather than
  $e^{-t/4}$.
-/

@[expose] public section

namespace Papers.arxiv_2411_17925

/-! ### Cohesive phase box and trigonometric coupling identity -/

/-- The phase-cohesive box $\mathcal{D}(\epsilon)$ consisting of phase configurations whose pairwise
differences satisfy $|\theta_i - \theta_j| \le \frac{\pi}{2} - 2\epsilon$ for all $i, j \in V$. -/
def cohesiveBox {V : Type*} (ε : ℝ) : Set (V → ℝ) :=
  {θ | ∀ i j : V, |θ i - θ j| ≤ Real.pi / 2 - 2 * ε}

theorem cohesiveBox_def {V : Type*} (ε : ℝ) :
    cohesiveBox (V := V) ε = {θ | ∀ i j : V, |θ i - θ j| ≤ Real.pi / 2 - 2 * ε} :=
  rfl

@[simp, grind =]
theorem mem_cohesiveBox_iff {V : Type*} (ε : ℝ) (θ : V → ℝ) :
    θ ∈ cohesiveBox ε ↔ ∀ i j : V, |θ i - θ j| ≤ Real.pi / 2 - 2 * ε :=
  Iff.rfl

private theorem sin_triple_sum_eq (a b c : ℝ) (hcos : Real.cos ((a - b) / 2) ≠ 0) :
    Real.sin (a - b) + Real.sin (c - a) + Real.sin (b - c) =
      Real.sin (a - b) *
        (1 - Real.cos (c - (a + b) / 2) / Real.cos ((a - b) / 2)) := by
  set u : ℝ := (a - b) / 2
  set v : ℝ := c - (a + b) / 2
  have hab : a - b = 2 * u := by
    dsimp [u]
    ring
  have hca : c - a = v - u := by
    dsimp [u, v]
    ring
  have hbc : b - c = -(v + u) := by
    dsimp [u, v]
    ring
  rw [hab, hca, hbc, Real.sin_two_mul, Real.sin_sub, Real.sin_neg, Real.sin_add]
  have hcos' : Real.cos u ≠ 0 := hcos
  field_simp [hcos']
  ring

/-- Trigonometric coupling identity for three oscillator phases $\theta_i, \theta_j, \theta_k$:
whenever $\cos((\theta_i - \theta_j)/2) \ne 0$ and $N \ne 0$,
$\frac{1}{N}(\sin(\theta_i - \theta_j) + \sin(\theta_k - \theta_i) + \sin(\theta_j - \theta_k)) =
\frac{1}{N}\sin(\theta_i - \theta_j)
\bigl(1 - \frac{\cos(\theta_k - (\theta_i + \theta_j)/2)}{\cos((\theta_i - \theta_j)/2)}\bigr)$. -/
theorem sin_triple_sum_eq_mul_one_sub {V : Type*} (θ : V → ℝ) (i j k : V) (N : ℕ)
    (hcos : Real.cos ((θ i - θ j) / 2) ≠ 0) (hN : N ≠ 0) :
    (1 / (N : ℝ)) *
        (Real.sin (θ i - θ j) + Real.sin (θ k - θ i) + Real.sin (θ j - θ k)) =
      (1 / (N : ℝ)) * Real.sin (θ i - θ j) *
        (1 - Real.cos (θ k - (θ i + θ j) / 2) / Real.cos ((θ i - θ j) / 2)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [sin_triple_sum_eq (θ i) (θ j) (θ k) hcos]
  field_simp [hN0]

/-! ### Positive invariance of the cohesive box -/

private theorem continuous_finset_sup' {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → ℝ → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun t ↦ s.sup' hs (fun a ↦ f a t)) := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | insert a s' ha ih =>
      by_cases hs' : s'.Nonempty
      · have hcons :
            (fun t ↦ (insert a s').sup' hs (fun b ↦ f b t)) =
              fun t ↦ f a t ⊔ s'.sup' hs' (fun b ↦ f b t) := by
          ext t
          exact Finset.sup'_insert hs' (fun b ↦ f b t)
        rw [hcons]
        exact (hf a (Finset.mem_insert_self a s')).sup'
          (ih hs' fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'
        subst hs'
        simpa using hf a (Finset.mem_insert_self a ∅)

private lemma pos_of_cohesiveBox_coupling {V : Type*} [Fintype V]
    {ω : V → ℝ} {K ε : ℝ} (hN : 2 ≤ Fintype.card V)
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / 4)
    (hK : ∀ i j : V, Fintype.card V * |ω i - ω j| < 2 * K * Real.cos (2 * ε)) :
    0 < 2 * ε ∧ 2 * ε < Real.pi / 2 ∧ 0 < Real.cos (2 * ε) ∧ 0 < K := by
  have hV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i_rep⟩ := hV_nonempty
  have h2ε_pos : 0 < 2 * ε := by linarith
  have h2ε_lt : 2 * ε < Real.pi / 2 := by linarith
  have hcos_pos : 0 < Real.cos (2 * ε) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2ε_lt⟩
  have hK_pos : 0 < K := by
    have hK0 := hK i_rep i_rep
    rw [sub_self, abs_zero, mul_zero] at hK0
    nlinarith
  exact ⟨h2ε_pos, h2ε_lt, hcos_pos, hK_pos⟩

/-- Positive invariance of the cohesive box $\mathcal{D}(\epsilon)$: for $N \ge 2$ oscillators with
$0 < \epsilon < \pi / 4$ and coupling strength $K$ satisfying
$N |\omega_i - \omega_j| < 2 K \cos(2\epsilon)$ for all $i, j \in V$, every solution of the
all-to-all Kuramoto ODE starting in $\mathcal{D}(\epsilon)$ at $t = 0$ stays in
$\mathcal{D}(\epsilon)$ for all $t \ge 0$. -/
theorem cohesiveBox_positively_invariant {V : Type*} [Fintype V]
    (ω : V → ℝ) (K ε : ℝ) (hN : 2 ≤ Fintype.card V)
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / 4) (θ : ℝ → V → ℝ)
    (hθ : ∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t)
    (hθ0 : θ 0 ∈ cohesiveBox ε)
    (hK : ∀ i j : V, Fintype.card V * |ω i - ω j| < 2 * K * Real.cos (2 * ε)) :
    ∀ t ≥ 0, θ t ∈ cohesiveBox ε := by
  classical
  obtain ⟨h2ε_pos, h2ε_lt, hcos_pos, hK_pos⟩ :=
    pos_of_cohesiveBox_coupling hN hε_pos hε_lt hK
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  set R : ℝ := Real.pi / 2 - 2 * ε
  have hR_pos : 0 < R := by
    dsimp [R]
    linarith
  intro t₁ ht₁
  rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
  · exact hθ0
  by_contra hnot
  rw [mem_cohesiveBox_iff] at hnot
  push Not at hnot
  obtain ⟨i₀, j₀, hij₀⟩ := hnot
  have hij₀' : R < |θ t₁ i₀ - θ t₁ j₀| := hij₀
  have hex_pos : ∃ a b : V, R < θ t₁ a - θ t₁ b := by
    rcases le_total (θ t₁ i₀) (θ t₁ j₀) with hle | hle
    · refine ⟨j₀, i₀, ?_⟩
      have habs : |θ t₁ i₀ - θ t₁ j₀| = θ t₁ j₀ - θ t₁ i₀ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      linarith
    · refine ⟨i₀, j₀, ?_⟩
      have habs : |θ t₁ i₀ - θ t₁ j₀| = θ t₁ i₀ - θ t₁ j₀ :=
        abs_of_nonneg (sub_nonneg.mpr hle)
      linarith
  obtain ⟨a₀, b₀, hab₀⟩ := hex_pos
  let univProd : Finset (V × V) := Finset.univ
  have huniv_ne : univProd.Nonempty := ⟨(a₀, b₀), Finset.mem_univ _⟩
  let m : ℝ → ℝ := fun s ↦ univProd.sup' huniv_ne (fun p : V × V ↦ θ s p.1 - θ s p.2)
  have hm_cont : Continuous m := by
    refine continuous_finset_sup' univProd huniv_ne (fun p s ↦ θ s p.1 - θ s p.2) ?_
    intro p _
    have h1 : Continuous (fun s ↦ θ s p.1) :=
      continuous_iff_continuousAt.2 fun s ↦ (hθ s p.1).continuousAt
    have h2 : Continuous (fun s ↦ θ s p.2) :=
      continuous_iff_continuousAt.2 fun s ↦ (hθ s p.2).continuousAt
    exact h1.sub h2
  have hm0 : m 0 ≤ R := by
    refine Finset.sup'_le huniv_ne _ fun p _ ↦ ?_
    exact (le_abs_self _).trans ((mem_cohesiveBox_iff ε (θ 0)).mp hθ0 p.1 p.2)
  have hm1 : R < m t₁ :=
    lt_of_lt_of_le hab₀ (Finset.le_sup' (fun p : V × V ↦ θ t₁ p.1 - θ t₁ p.2)
      (Finset.mem_univ (a₀, b₀)))
  set δ : ℝ := min ε ((m t₁ - R) / 2)
  have hδ_pos : 0 < δ := lt_min hε_pos (by linarith)
  have hδ_le_ε : δ ≤ ε := min_le_left _ _
  have hδ_lt_diff : δ < m t₁ - R := by
    have h1 : δ ≤ (m t₁ - R) / 2 := min_le_right _ _
    linarith
  let S : Set ℝ := {s ∈ Set.Icc 0 t₁ | R + δ ≤ m s}
  have ht₁_mem : t₁ ∈ S := ⟨⟨ht₁, le_rfl⟩, by linarith⟩
  have hS_ne : S.Nonempty := ⟨t₁, ht₁_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const hm_cont)
  set tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have htStar_nonneg : 0 ≤ tStar := htStar_mem.1.1
  have hm_tStar_ge : R + δ ≤ m tStar := htStar_mem.2
  have htStar_pos : 0 < tStar := by
    rcases eq_or_lt_of_le htStar_nonneg with h0 | hpos
    · rw [← h0] at hm_tStar_ge
      linarith
    · exact hpos
  have hm_lt_before : ∀ s ∈ Set.Ico 0 tStar, m s < R + δ := by
    intro s hs
    have hs_not_mem : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
    have hs_icc : s ∈ Set.Icc 0 t₁ := ⟨hs.1, le_trans hs.2.le htStar_mem.1.2⟩
    by_contra hge
    push Not at hge
    exact hs_not_mem ⟨hs_icc, hge⟩
  have hA_mem : Set.Ioo 0 tStar ∈ nhdsWithin tStar (Set.Iio tStar) := by
    have h1 : Set.Ioi 0 ∈ nhds tStar := Ioi_mem_nhds htStar_pos
    have h2 : Set.Iio tStar ∩ Set.Ioi 0 ∈ nhdsWithin tStar (Set.Iio tStar) :=
      inter_mem_nhdsWithin (Set.Iio tStar) h1
    exact Filter.mem_of_superset h2 fun x hx ↦ ⟨hx.2, hx.1⟩
  have hne_bot : (nhdsWithin tStar (Set.Iio tStar)).NeBot :=
    ⟨fun hbot ↦ Set.not_nonempty_empty
      (Filter.nonempty_of_mem (hbot.symm ▸ (Filter.mem_bot : (∅ : Set ℝ) ∈ (⊥ : Filter ℝ))))⟩
  have hm_tStar_le : m tStar ≤ R + δ := by
    have htend : Filter.Tendsto m (nhdsWithin tStar (Set.Iio tStar)) (nhds (m tStar)) :=
      hm_cont.continuousWithinAt
    refine le_of_tendsto htend (Filter.eventually_of_mem hA_mem fun s hs ↦ ?_)
    exact (hm_lt_before s ⟨hs.1.le, hs.2⟩).le
  have hm_tStar_eq : m tStar = R + δ := le_antisymm hm_tStar_le hm_tStar_ge
  obtain ⟨p, -, hp_eq⟩ :=
    Finset.exists_mem_eq_sup' huniv_ne (fun q : V × V ↦ θ tStar q.1 - θ tStar q.2)
  set i : V := p.1
  set j : V := p.2
  have hij_eq : θ tStar i - θ tStar j = R + δ := by
    change θ tStar p.1 - θ tStar p.2 = R + δ
    rw [← hp_eq]
    exact hm_tStar_eq
  have hij_ne : i ≠ j := by
    intro h
    rw [h, sub_self] at hij_eq
    linarith
  let f : ℝ → ℝ := fun s ↦ θ s i - θ s j
  set d : ℝ := kuramotoVectorField ω K (θ tStar) i - kuramotoVectorField ω K (θ tStar) j
  have hf_deriv : HasDerivAt f d tStar := (hθ tStar i).sub (hθ tStar j)
  have hd_nonneg : 0 ≤ d := by
    have htend :
        Filter.Tendsto (slope f tStar) (nhdsWithin tStar (Set.Iio tStar)) (nhds d) := by
      have h :=
        (hasDerivWithinAt_iff_tendsto_slope (s := Set.Iio tStar)).mp hf_deriv.hasDerivWithinAt
      have hdiff : Set.Iio tStar \ {tStar} = Set.Iio tStar :=
        Set.sdiff_singleton_eq_self (by simp)
      rwa [hdiff] at h
    refine ge_of_tendsto htend (Filter.eventually_of_mem hA_mem fun s hs ↦ ?_)
    rw [slope_def_field]
    have hfs_le : f s ≤ f tStar := by
      have h1 : f s ≤ m s :=
        Finset.le_sup' (fun q : V × V ↦ θ s q.1 - θ s q.2) (Finset.mem_univ (i, j))
      have h2 : m s < R + δ := hm_lt_before s ⟨hs.1.le, hs.2⟩
      have h3 : f tStar = R + δ := hij_eq
      linarith
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hfs_le) (sub_neg.mpr hs.2).le
  have hmax_pair : ∀ a b : V, θ tStar a - θ tStar b ≤ θ tStar i - θ tStar j := by
    intro a b
    have h1 : θ tStar a - θ tStar b ≤ m tStar :=
      Finset.le_sup' (fun q : V × V ↦ θ tStar q.1 - θ tStar q.2) (Finset.mem_univ (a, b))
    linarith
  let g : V → ℝ := fun k ↦
    Real.sin (θ tStar i - θ tStar k) + Real.sin (θ tStar k - θ tStar j)
  have hg_nonneg : ∀ k : V, 0 ≤ g k := by
    intro k
    have hik_nonneg : 0 ≤ θ tStar i - θ tStar k := by
      have := hmax_pair k j
      linarith
    have hkj_nonneg : 0 ≤ θ tStar k - θ tStar j := by
      have := hmax_pair i k
      linarith
    have hik_le_pi : θ tStar i - θ tStar k ≤ Real.pi := by
      have := hmax_pair i k
      dsimp [R] at hij_eq
      linarith
    have hkj_le_pi : θ tStar k - θ tStar j ≤ Real.pi := by
      have := hmax_pair k j
      dsimp [R] at hij_eq
      linarith
    exact add_nonneg
      (Real.sin_nonneg_of_nonneg_of_le_pi hik_nonneg hik_le_pi)
      (Real.sin_nonneg_of_nonneg_of_le_pi hkj_nonneg hkj_le_pi)
  have hsum_ge : 2 * Real.sin (θ tStar i - θ tStar j) ≤ ∑ k : V, g k := by
    let T : Finset V := (Finset.univ.erase j).erase i
    have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij_ne, Finset.mem_univ i⟩
    have hsplit : ∑ k : V, g k = g j + (g i + ∑ k ∈ T, g k) := by
      rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)]
      rw [← Finset.add_sum_erase (Finset.univ.erase j) g hi_mem]
    have hgj : g j = Real.sin (θ tStar i - θ tStar j) := by
      simp [g]
    have hgi : g i = Real.sin (θ tStar i - θ tStar j) := by
      simp [g]
    have hT_nonneg : 0 ≤ ∑ k ∈ T, g k := Finset.sum_nonneg fun k _ ↦ hg_nonneg k
    linarith
  have hsin_ge : Real.cos (2 * ε) ≤ Real.sin (θ tStar i - θ tStar j) := by
    rw [hij_eq, ← Real.sin_pi_div_two_sub (2 * ε)]
    have hR_mem : R ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      dsimp [R]
      constructor <;> linarith [Real.pi_pos]
    have hRd_mem : R + δ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      dsimp [R]
      constructor <;> linarith [Real.pi_pos]
    exact Real.strictMonoOn_sin.monotoneOn hR_mem hRd_mem (by linarith)
  have hd_eq :
      d = ω i - ω j - (K / Fintype.card V) * ∑ k : V, g k := by
    dsimp [d, g]
    have hsin_sum :
        (∑ k : V, Real.sin (θ tStar k - θ tStar i)) -
            (∑ k : V, Real.sin (θ tStar k - θ tStar j)) =
          -∑ k : V, (Real.sin (θ tStar i - θ tStar k) + Real.sin (θ tStar k - θ tStar j)) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hneg : θ tStar k - θ tStar i = -(θ tStar i - θ tStar k) := by ring
      rw [hneg, Real.sin_neg]
      ring
    calc
      ω i + (K / Fintype.card V) * ∑ k : V, Real.sin (θ tStar k - θ tStar i) -
          (ω j + (K / Fintype.card V) * ∑ k : V, Real.sin (θ tStar k - θ tStar j))
        = ω i - ω j + (K / Fintype.card V) *
            ((∑ k : V, Real.sin (θ tStar k - θ tStar i)) -
              (∑ k : V, Real.sin (θ tStar k - θ tStar j))) := by ring
      _ = ω i - ω j - (K / Fintype.card V) *
            ∑ k : V, (Real.sin (θ tStar i - θ tStar k) + Real.sin (θ tStar k - θ tStar j)) := by
          rw [hsin_sum]
          ring
  have hd_lt : d < 0 := by
    have hKN_pos : 0 < K / Fintype.card V := div_pos hK_pos hN_pos
    have h1 : 2 * Real.cos (2 * ε) ≤ ∑ k : V, g k := by linarith
    have h2 : (K / Fintype.card V) * (2 * Real.cos (2 * ε)) ≤
        (K / Fintype.card V) * ∑ k : V, g k :=
      mul_le_mul_of_nonneg_left h1 hKN_pos.le
    have h3 : ω i - ω j ≤ |ω i - ω j| := le_abs_self _
    have h4 : |ω i - ω j| < (K / Fintype.card V) * (2 * Real.cos (2 * ε)) := by
      have hKij := hK i j
      rw [div_mul_eq_mul_div, lt_div_iff₀' hN_pos]
      linarith
    linarith
  linarith

/-- Positive invariance of the cohesive box $\mathcal{D}(\epsilon)$ expressed in terms of uniform
lower and upper frequency bounds $\omega_{\min} \le \omega_i \le \omega_{\max}$ and the coupling
condition $N (\omega_{\max} - \omega_{\min}) < 2 K \cos(2\epsilon)$. -/
theorem cohesiveBox_positively_invariant_of_bounds {V : Type*} [Fintype V]
    (ω : V → ℝ) (ω_min ω_max K ε : ℝ) (hN : 2 ≤ Fintype.card V)
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / 4) (θ : ℝ → V → ℝ)
    (hθ : ∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t)
    (hθ0 : θ 0 ∈ cohesiveBox ε)
    (hω : ∀ i : V, ω_min ≤ ω i ∧ ω i ≤ ω_max)
    (hK : Fintype.card V * (ω_max - ω_min) < 2 * K * Real.cos (2 * ε)) :
    ∀ t ≥ 0, θ t ∈ cohesiveBox ε := by
  refine cohesiveBox_positively_invariant ω K ε hN hε_pos hε_lt θ hθ hθ0 fun i j ↦ ?_
  have habs : |ω i - ω j| ≤ ω_max - ω_min := by
    rw [abs_sub_le_iff]
    exact ⟨by linarith [(hω i).2, (hω j).1], by linarith [(hω j).2, (hω i).1]⟩
  have hmul : (Fintype.card V : ℝ) * |ω i - ω j| ≤ Fintype.card V * (ω_max - ω_min) :=
    mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg _)
  exact lt_of_le_of_lt hmul hK

/-! ### Frequency deviation energy and exponential synchronization -/

/-- Frequency deviation $\delta_i(\theta) = \dot{\theta}_i(\theta) - \frac{1}{N} \sum_k \omega_k$
measuring the discrepancy between each oscillator's instantaneous angular velocity and the
conserved mean natural frequency. -/
noncomputable def freqDeviation {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) (i : V) : ℝ :=
  kuramotoVectorField ω K θ i - (∑ k : V, ω k) / Fintype.card V

theorem freqDeviation_def {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) :
    freqDeviation ω K θ =
      fun i ↦ kuramotoVectorField ω K θ i - (∑ k : V, ω k) / Fintype.card V :=
  rfl

@[simp, grind =]
theorem freqDeviation_apply {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ)
    (θ : V → ℝ) (i : V) :
    freqDeviation ω K θ i =
      kuramotoVectorField ω K θ i - (∑ k : V, ω k) / Fintype.card V :=
  rfl

/-- The frequency deviations sum to zero across the oscillator population. -/
theorem sum_freqDeviation {V : Type*} [Fintype V] (ω : V → ℝ) (K : ℝ) (θ : V → ℝ) :
    ∑ i : V, freqDeviation ω K θ i = 0 := by
  by_cases hV : Fintype.card V = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
    simp
  · have hN0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hV
    simp only [freqDeviation_apply, Finset.sum_sub_distrib, sum_kuramotoVectorField,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hN0]
    ring

/-- Time derivative of the squared Euclidean norm of frequency deviations along any solution
$\theta$ of the all-to-all Kuramoto ODE:
$\frac{d}{dt} \sum_{i \in V} \delta_i(t)^2 =
-\frac{K}{N} \sum_{i, j \in V} \cos(\theta_i(t) - \theta_j(t)) (\delta_i(t) - \delta_j(t))^2$. -/
theorem hasDerivAt_sum_sq_freqDeviation {V : Type*} [Fintype V]
    (ω : V → ℝ) (K : ℝ) (θ : ℝ → V → ℝ)
    (hθ : ∀ s i, HasDerivAt (fun r ↦ θ r i) (kuramotoVectorField ω K (θ s) i) s)
    (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : V, freqDeviation ω K (θ s) i ^ 2)
      (-(K / Fintype.card V) * ∑ i : V, ∑ j : V,
        Real.cos (θ t i - θ t j) *
          (freqDeviation ω K (θ t) i - freqDeviation ω K (θ t) j) ^ 2) t := by
  set Ω : ℝ := (∑ k : V, ω k) / Fintype.card V
  let δ : ℝ → V → ℝ := fun s i ↦ freqDeviation ω K (θ s) i
  have hδ_deriv : ∀ i : V,
      HasDerivAt (fun s ↦ δ s i)
        ((K / Fintype.card V) * ∑ j : V,
          Real.cos (θ t j - θ t i) * (δ t j - δ t i)) t := by
    intro i
    have hfun :
        (fun s ↦ δ s i) =
          fun s ↦ (ω i - Ω) + (K / Fintype.card V) * ∑ j : V, Real.sin (θ s j - θ s i) := by
      ext s
      dsimp [δ, Ω]
      ring
    rw [hfun]
    have hsum :
        HasDerivAt (fun s ↦ ∑ j : V, Real.sin (θ s j - θ s i))
          (∑ j : V, Real.cos (θ t j - θ t i) * (δ t j - δ t i)) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hdiff : HasDerivAt (fun s ↦ θ s j - θ s i) (δ t j - δ t i) t := by
        have hsub :
            kuramotoVectorField ω K (θ t) j - kuramotoVectorField ω K (θ t) i =
              δ t j - δ t i := by
          dsimp [δ]
          ring
        rw [← hsub]
        exact (hθ t j).sub (hθ t i)
      exact hdiff.sin
    exact (hsum.const_mul (K / Fintype.card V)).const_add (ω i - Ω)
  have hsq_deriv :
      HasDerivAt (fun s ↦ ∑ i : V, δ s i ^ 2)
        (∑ i : V, 2 * δ t i *
          ((K / Fintype.card V) * ∑ j : V, Real.cos (θ t j - θ t i) * (δ t j - δ t i))) t := by
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hp := (hδ_deriv i).pow 2
    convert hp using 1
    ring
  have hderiv_eq :
      (∑ i : V, 2 * δ t i *
          ((K / Fintype.card V) * ∑ j : V, Real.cos (θ t j - θ t i) * (δ t j - δ t i))) =
        -(K / Fintype.card V) * ∑ i : V, ∑ j : V,
          Real.cos (θ t i - θ t j) * (δ t i - δ t j) ^ 2 := by
    let S₁ : ℝ := ∑ i : V, ∑ j : V, Real.cos (θ t i - θ t j) * (2 * δ t i * (δ t j - δ t i))
    let S₂ : ℝ := ∑ i : V, ∑ j : V, Real.cos (θ t i - θ t j) * (δ t i - δ t j) ^ 2
    have hL_inner : ∀ i : V,
        2 * δ t i * ((K / Fintype.card V) * ∑ j : V, Real.cos (θ t j - θ t i) * (δ t j - δ t i)) =
          (K / Fintype.card V) *
            ∑ j : V, Real.cos (θ t i - θ t j) * (2 * δ t i * (δ t j - δ t i)) := by
      intro i
      calc
        2 * δ t i * ((K / Fintype.card V) * ∑ j : V, Real.cos (θ t j - θ t i) * (δ t j - δ t i))
            = (K / Fintype.card V) *
                (2 * δ t i * ∑ j : V, Real.cos (θ t j - θ t i) * (δ t j - δ t i)) := by ring
        _ = (K / Fintype.card V) *
              ∑ j : V, 2 * δ t i * (Real.cos (θ t j - θ t i) * (δ t j - δ t i)) := by
            rw [Finset.mul_sum]
        _ = (K / Fintype.card V) *
              ∑ j : V, Real.cos (θ t i - θ t j) * (2 * δ t i * (δ t j - δ t i)) := by
            refine congrArg ((K / Fintype.card V) * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
            have hcos : Real.cos (θ t j - θ t i) = Real.cos (θ t i - θ t j) := by
              rw [← Real.cos_neg, neg_sub]
            rw [hcos]
            ring
    have hL :
        (∑ i : V, 2 * δ t i *
            ((K / Fintype.card V) * ∑ j : V, Real.cos (θ t j - θ t i) * (δ t j - δ t i))) =
          (K / Fintype.card V) * S₁ := by
      dsimp [S₁]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ hL_inner i
    have hS₁_swap :
        S₁ = ∑ i : V, ∑ j : V, Real.cos (θ t i - θ t j) * (2 * δ t j * (δ t i - δ t j)) := by
      dsimp [S₁]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hcos : Real.cos (θ t j - θ t i) = Real.cos (θ t i - θ t j) := by
        rw [← Real.cos_neg, neg_sub]
      rw [hcos]
    have h2S₁ : 2 * S₁ = -2 * S₂ := by
      calc
        2 * S₁ = S₁ + S₁ := by ring
        _ = (∑ i : V, ∑ j : V, Real.cos (θ t i - θ t j) * (2 * δ t i * (δ t j - δ t i))) +
              (∑ i : V, ∑ j : V, Real.cos (θ t i - θ t j) * (2 * δ t j * (δ t i - δ t j))) := by
            nth_rw 1 [hS₁_swap]
            rw [add_comm]
        _ = ∑ i : V, ∑ j : V,
              Real.cos (θ t i - θ t j) *
                (2 * δ t i * (δ t j - δ t i) + 2 * δ t j * (δ t i - δ t j)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = ∑ i : V, ∑ j : V,
              (-2) * (Real.cos (θ t i - θ t j) * (δ t i - δ t j) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
        _ = -2 * S₂ := by
            dsimp [S₂]
            simp_rw [← Finset.mul_sum]
    have hS₁ : S₁ = -S₂ := by linarith
    rw [hL, hS₁]
    ring
  rw [hderiv_eq] at hsq_deriv
  exact hsq_deriv

private theorem sum_sq_sub_eq_two_mul_card_mul_sum_sq {V : Type*} [Fintype V]
    (δ : V → ℝ) (hsum : ∑ i : V, δ i = 0) :
    ∑ i : V, ∑ j : V, (δ i - δ j) ^ 2 = 2 * Fintype.card V * ∑ i : V, δ i ^ 2 := by
  have hexp :
      (∑ i : V, ∑ j : V, (δ i - δ j) ^ 2) =
        (∑ i : V, ∑ _j : V, δ i ^ 2) - 2 * (∑ i : V, ∑ j : V, δ i * δ j) +
          (∑ _i : V, ∑ j : V, δ j ^ 2) := by
    have h1 :
        (∑ i : V, ∑ j : V, (δ i - δ j) ^ 2) =
          ∑ i : V, ∑ j : V, (δ i ^ 2 - 2 * (δ i * δ j) + δ j ^ 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hterm1 : (∑ i : V, ∑ _j : V, δ i ^ 2) = Fintype.card V * ∑ i : V, δ i ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hterm2 : (∑ i : V, ∑ j : V, δ i * δ j) = 0 := by
    simp only [← Finset.mul_sum, hsum, mul_zero, Finset.sum_const_zero]
  have hterm3 : (∑ _i : V, ∑ j : V, δ j ^ 2) = Fintype.card V * ∑ j : V, δ j ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexp, hterm1, hterm2, hterm3]
  ring

/-- Exponential convergence of the frequency deviation vector in $L^2$ norm under the cohesive
box conditions: for all $t \ge 0$,
$\|\delta(t)\|_2 \le e^{-K \sin(2\epsilon) t} \|\delta(0)\|_2$. -/
theorem exponentialFrequencySync_rate {V : Type*} [Fintype V]
    (ω : V → ℝ) (K ε : ℝ) (hN : 2 ≤ Fintype.card V)
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / 4) (θ : ℝ → V → ℝ)
    (hθ : ∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t)
    (hθ0 : θ 0 ∈ cohesiveBox ε)
    (hK : ∀ i j : V, Fintype.card V * |ω i - ω j| < 2 * K * Real.cos (2 * ε)) :
    ∀ t ≥ 0,
      ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ ≤
        Real.exp (-K * Real.sin (2 * ε) * t) *
          ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ := by
  obtain ⟨h2ε_pos, h2ε_lt, hcos_pos, hK_pos⟩ :=
    pos_of_cohesiveBox_coupling hN hε_pos hε_lt hK
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hN_ne : (Fintype.card V : ℝ) ≠ 0 := hN_pos.ne'
  have hsin_pos : 0 < Real.sin (2 * ε) :=
    Real.sin_pos_of_pos_of_lt_pi h2ε_pos (by linarith [Real.pi_pos])
  have hinv := cohesiveBox_positively_invariant ω K ε hN hε_pos hε_lt θ hθ hθ0 hK
  let E : ℝ → ℝ := fun s ↦ ∑ i : V, freqDeviation ω K (θ s) i ^ 2
  let E' : ℝ → ℝ := fun s ↦ -(K / Fintype.card V) * ∑ i : V, ∑ j : V,
    Real.cos (θ s i - θ s j) *
      (freqDeviation ω K (θ s) i - freqDeviation ω K (θ s) j) ^ 2
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (E' s) s :=
    hasDerivAt_sum_sq_freqDeviation ω K θ hθ
  have hE_ineq : ∀ s ≥ 0, E' s ≤ -2 * K * Real.sin (2 * ε) * E s := by
    intro s hs
    have hs_box : ∀ i j : V, |θ s i - θ s j| ≤ Real.pi / 2 - 2 * ε :=
      (mem_cohesiveBox_iff ε (θ s)).mp (hinv s hs)
    have hcos_ge : ∀ i j : V, Real.sin (2 * ε) ≤ Real.cos (θ s i - θ s j) := by
      intro i j
      rw [← Real.cos_pi_div_two_sub (2 * ε), ← Real.cos_abs (θ s i - θ s j)]
      have habs_mem : |θ s i - θ s j| ∈ Set.Icc 0 Real.pi :=
        ⟨abs_nonneg _, (hs_box i j).trans (by linarith [Real.pi_pos])⟩
      have hR_mem : Real.pi / 2 - 2 * ε ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith, by linarith [Real.pi_pos]⟩
      exact Real.strictAntiOn_cos.antitoneOn habs_mem hR_mem (hs_box i j)
    have hsum_le :
        Real.sin (2 * ε) * (2 * Fintype.card V * E s) ≤
          ∑ i : V, ∑ j : V,
            Real.cos (θ s i - θ s j) *
              (freqDeviation ω K (θ s) i - freqDeviation ω K (θ s) j) ^ 2 := by
      have hquad :
          (∑ i : V, ∑ j : V,
              (freqDeviation ω K (θ s) i - freqDeviation ω K (θ s) j) ^ 2) =
            2 * Fintype.card V * E s :=
        sum_sq_sub_eq_two_mul_card_mul_sum_sq (freqDeviation ω K (θ s))
          (sum_freqDeviation ω K (θ s))
      rw [← hquad, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hcos_ge i j) (sq_nonneg _)
    have hKN_nonneg : 0 ≤ K / Fintype.card V := div_nonneg hK_pos.le hN_pos.le
    have hmul :
        (K / Fintype.card V) * (Real.sin (2 * ε) * (2 * Fintype.card V * E s)) ≤
          (K / Fintype.card V) * ∑ i : V, ∑ j : V,
            Real.cos (θ s i - θ s j) *
              (freqDeviation ω K (θ s) i - freqDeviation ω K (θ s) j) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_le hKN_nonneg
    have hcancel :
        (K / Fintype.card V) * (Real.sin (2 * ε) * (2 * Fintype.card V * E s)) =
          2 * K * Real.sin (2 * ε) * E s := by
      field_simp [hN_ne]
    change -(K / Fintype.card V) * ∑ i : V, ∑ j : V,
        Real.cos (θ s i - θ s j) *
          (freqDeviation ω K (θ s) i - freqDeviation ω K (θ s) j) ^ 2 ≤
      -2 * K * Real.sin (2 * ε) * E s
    linarith
  set μ : ℝ := K * Real.sin (2 * ε)
  let g : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * s) * E s
  have hg_deriv : ∀ s : ℝ,
      HasDerivAt g (2 * μ * Real.exp (2 * μ * s) * E s + Real.exp (2 * μ * s) * E' s) s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (2 * μ * r)) (2 * μ * Real.exp (2 * μ * s)) s := by
      have hlin : HasDerivAt (fun r ↦ 2 * μ * r) (2 * μ) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * μ)
      convert hlin.exp using 1
      ring
    exact hexp.mul (hE_deriv s)
  have hg_antitone : AntitoneOn g (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun s ↦ (hg_deriv s).continuousAt).continuousOn
    · exact fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hg_deriv s).deriv]
      have hexp_pos : 0 < Real.exp (2 * μ * s) := Real.exp_pos _
      have hE_s : E' s + 2 * μ * E s ≤ 0 := by
        have := hE_ineq s hs.le
        dsimp [μ]
        linarith
      nlinarith
  intro t ht
  have hgt_le : g t ≤ g 0 := hg_antitone Set.self_mem_Ici ht ht
  have hEt_le : E t ≤ Real.exp (-2 * μ * t) * E 0 := by
    have hg0 : g 0 = E 0 := by
      simp [g]
    have hgt : g t = Real.exp (2 * μ * t) * E t := rfl
    have hexp_pos : 0 < Real.exp (-2 * μ * t) := Real.exp_pos _
    have hmul : Real.exp (-2 * μ * t) * (Real.exp (2 * μ * t) * E t) ≤
        Real.exp (-2 * μ * t) * E 0 :=
      mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
    have hcancel : Real.exp (-2 * μ * t) * Real.exp (2 * μ * t) = 1 := by
      rw [← Real.exp_add]
      simp
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  have hnorm_sq : ∀ s : ℝ, ‖WithLp.toLp 2 (freqDeviation ω K (θ s))‖ ^ 2 = E s := by
    intro s
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [← hnorm_sq t, ← hnorm_sq 0] at hEt_le
  have hexp_sq :
      Real.exp (-2 * μ * t) * ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ ^ 2 =
        (Real.exp (-K * Real.sin (2 * ε) * t) *
          ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖) ^ 2 := by
    have hexp2 : Real.exp (-2 * μ * t) = Real.exp (-K * Real.sin (2 * ε) * t) ^ 2 := by
      have harg : -2 * μ * t = (-K * Real.sin (2 * ε) * t) + (-K * Real.sin (2 * ε) * t) := by
        dsimp [μ]
        ring
      rw [harg, Real.exp_add, sq]
    rw [hexp2, mul_pow]
  rw [hexp_sq] at hEt_le
  exact (abs_le_of_sq_le_sq' hEt_le (by positivity)).2

/-- Pairwise exponential frequency synchronization bound: under the cohesive box conditions, for
all $i, j \in V$ and all $t \ge 0$,
$|\dot{\theta}_i(t) - \dot{\theta}_j(t)| \le
\sqrt{2}\, e^{-K \sin(2\epsilon) t} \|\delta(0)\|_2$. -/
theorem exponentialFrequencySync_pairwise_rate {V : Type*} [Fintype V]
    (ω : V → ℝ) (K ε : ℝ) (hN : 2 ≤ Fintype.card V)
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / 4) (θ : ℝ → V → ℝ)
    (hθ : ∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t)
    (hθ0 : θ 0 ∈ cohesiveBox ε)
    (hK : ∀ i j : V, Fintype.card V * |ω i - ω j| < 2 * K * Real.cos (2 * ε))
    (i j : V) :
    ∀ t ≥ 0,
      |kuramotoVectorField ω K (θ t) i - kuramotoVectorField ω K (θ t) j| ≤
        Real.sqrt 2 * Real.exp (-K * Real.sin (2 * ε) * t) *
          ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ := by
  classical
  intro t ht
  have hrate := exponentialFrequencySync_rate ω K ε hN hε_pos hε_lt θ hθ hθ0 hK t ht
  have hdiff_eq :
      kuramotoVectorField ω K (θ t) i - kuramotoVectorField ω K (θ t) j =
        freqDeviation ω K (θ t) i - freqDeviation ω K (θ t) j := by
    rw [freqDeviation_apply, freqDeviation_apply]
    ring
  rw [hdiff_eq]
  have hpair_sq :
      (freqDeviation ω K (θ t) i - freqDeviation ω K (θ t) j) ^ 2 ≤
        2 * ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have htwo :
          freqDeviation ω K (θ t) i ^ 2 + freqDeviation ω K (θ t) j ^ 2 ≤
            ∑ k : V, (WithLp.toLp 2 (freqDeviation ω K (θ t)) k) ^ 2 := by
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
        rw [← Finset.add_sum_erase Finset.univ
          (fun k ↦ (WithLp.toLp 2 (freqDeviation ω K (θ t)) k) ^ 2) (Finset.mem_univ j)]
        rw [← Finset.add_sum_erase (Finset.univ.erase j)
          (fun k ↦ (WithLp.toLp 2 (freqDeviation ω K (θ t)) k) ^ 2) hi_mem]
        have hrem :
            0 ≤ ∑ k ∈ (Finset.univ.erase j).erase i,
              (WithLp.toLp 2 (freqDeviation ω K (θ t)) k) ^ 2 :=
          Finset.sum_nonneg fun k _ ↦ sq_nonneg _
        change freqDeviation ω K (θ t) i ^ 2 + freqDeviation ω K (θ t) j ^ 2 ≤
          freqDeviation ω K (θ t) j ^ 2 + (freqDeviation ω K (θ t) i ^ 2 + _)
        linarith
      have halg :
          (freqDeviation ω K (θ t) i - freqDeviation ω K (θ t) j) ^ 2 ≤
            2 * (freqDeviation ω K (θ t) i ^ 2 + freqDeviation ω K (θ t) j ^ 2) := by
        nlinarith [sq_nonneg (freqDeviation ω K (θ t) i + freqDeviation ω K (θ t) j)]
      linarith
  have hbound_sq :
      (freqDeviation ω K (θ t) i - freqDeviation ω K (θ t) j) ^ 2 ≤
        (Real.sqrt 2 * Real.exp (-K * Real.sin (2 * ε) * t) *
          ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖) ^ 2 := by
    have hmul :
        2 * ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ ^ 2 ≤
          2 * (Real.exp (-K * Real.sin (2 * ε) * t) *
            ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖) ^ 2 := by
      gcongr
    have hrhs :
        2 * (Real.exp (-K * Real.sin (2 * ε) * t) *
            ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖) ^ 2 =
          (Real.sqrt 2 * Real.exp (-K * Real.sin (2 * ε) * t) *
            ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖) ^ 2 := by
      rw [mul_assoc (Real.sqrt 2), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    linarith
  exact abs_le.2 (abs_le_of_sq_le_sq' hbound_sq (by positivity))

/-- When $1 \le K \sin(2\epsilon)$, the weaker square-root exponential rate
$\|\delta(t)\|_2 \le e^{-\sqrt{K \sin(2\epsilon)} t} \|\delta(0)\|_2$ also holds for all
$t \ge 0$. -/
theorem exponentialFrequencySync_sqrt_rate_of_ge_one {V : Type*} [Fintype V]
    (ω : V → ℝ) (K ε : ℝ) (hN : 2 ≤ Fintype.card V)
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / 4) (θ : ℝ → V → ℝ)
    (hθ : ∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t)
    (hθ0 : θ 0 ∈ cohesiveBox ε)
    (hK : ∀ i j : V, Fintype.card V * |ω i - ω j| < 2 * K * Real.cos (2 * ε))
    (hge : 1 ≤ K * Real.sin (2 * ε)) :
    ∀ t ≥ 0,
      ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ ≤
        Real.exp (-Real.sqrt (K * Real.sin (2 * ε)) * t) *
          ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ := by
  intro t ht
  have hrate := exponentialFrequencySync_rate ω K ε hN hε_pos hε_lt θ hθ hθ0 hK t ht
  set lam : ℝ := K * Real.sin (2 * ε)
  have hsqrt_le : Real.sqrt lam ≤ lam := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  have hexp_le : Real.exp (-lam * t) ≤ Real.exp (-Real.sqrt lam * t) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hnorm_nn : 0 ≤ ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ := norm_nonneg _
  have h1 : -K * Real.sin (2 * ε) * t = -lam * t := by
    dsimp [lam]
    ring
  rw [h1] at hrate
  exact hrate.trans (mul_le_mul_of_nonneg_right hexp_le hnorm_nn)

/-! ### Asymptotic frequency synchronization -/

/-- Convergence of each oscillator's instantaneous frequency $\dot{\theta}_i(t)$ to the mean
natural frequency $\frac{1}{N} \sum_k \omega_k$ as $t \to \infty$ under the cohesive box
conditions. -/
theorem tendsto_kuramotoVectorField_mean_atTop {V : Type*} [Fintype V]
    (ω : V → ℝ) (K ε : ℝ) (hN : 2 ≤ Fintype.card V)
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / 4) (θ : ℝ → V → ℝ)
    (hθ : ∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t)
    (hθ0 : θ 0 ∈ cohesiveBox ε)
    (hK : ∀ i j : V, Fintype.card V * |ω i - ω j| < 2 * K * Real.cos (2 * ε))
    (i : V) :
    Filter.Tendsto (fun t ↦ kuramotoVectorField ω K (θ t) i)
      Filter.atTop (nhds ((∑ k : V, ω k) / Fintype.card V)) := by
  obtain ⟨h2ε_pos, h2ε_lt, hcos_pos, hK_pos⟩ :=
    pos_of_cohesiveBox_coupling hN hε_pos hε_lt hK
  have hsin_pos : 0 < Real.sin (2 * ε) :=
    Real.sin_pos_of_pos_of_lt_pi h2ε_pos (by linarith [Real.pi_pos])
  set μ : ℝ := K * Real.sin (2 * ε)
  have hμ_pos : 0 < μ := mul_pos hK_pos hsin_pos
  have hexp_tend :
      Filter.Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) Filter.atTop (nhds 0) := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ (-μ) * t) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ_pos) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  have hbound_tend :
      Filter.Tendsto
        (fun t : ℝ ↦
          Real.exp (-μ * t) * ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖)
        Filter.atTop (nhds 0) := by
    simpa using hexp_tend.mul_const ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖
  have hneg_bound_tend :
      Filter.Tendsto
        (fun t : ℝ ↦
          -(Real.exp (-μ * t) * ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖))
        Filter.atTop (nhds 0) := by
    simpa using hbound_tend.neg
  have hrate := exponentialFrequencySync_rate ω K ε hN hε_pos hε_lt θ hθ hθ0 hK
  have hδ_tend :
      Filter.Tendsto (fun t ↦ freqDeviation ω K (θ t) i) Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg_bound_tend hbound_tend ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hcoord : |freqDeviation ω K (θ t) i| ≤
          ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (freqDeviation ω K (θ t))) i
      have hrt : ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ ≤
          Real.exp (-μ * t) * ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ := by
        have harg : -μ * t = -K * Real.sin (2 * ε) * t := by
          dsimp [μ]
          ring
        rw [harg]
        exact hrate t ht
      exact (abs_le.mp (hcoord.trans hrt)).1
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hcoord : |freqDeviation ω K (θ t) i| ≤
          ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ :=
        PiLp.norm_apply_le (WithLp.toLp 2 (freqDeviation ω K (θ t))) i
      have hrt : ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ ≤
          Real.exp (-μ * t) * ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ := by
        have harg : -μ * t = -K * Real.sin (2 * ε) * t := by
          dsimp [μ]
          ring
        rw [harg]
        exact hrate t ht
      exact (abs_le.mp (hcoord.trans hrt)).2
  have hsum_tend := hδ_tend.add_const ((∑ k : V, ω k) / Fintype.card V)
  simp only [zero_add] at hsum_tend
  refine hsum_tend.congr fun t ↦ ?_
  rw [freqDeviation_apply]
  ring

/-- Asymptotic frequency synchronization: under the cohesive box conditions, all pairwise
frequency differences $\dot{\theta}_i(t) - \dot{\theta}_j(t)$ converge to $0$ as $t \to \infty$. -/
theorem asymptoticFrequencySync_of_mem_cohesiveBox {V : Type*} [Fintype V]
    (ω : V → ℝ) (K ε : ℝ) (hN : 2 ≤ Fintype.card V)
    (hε_pos : 0 < ε) (hε_lt : ε < Real.pi / 4) (θ : ℝ → V → ℝ)
    (hθ : ∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t)
    (hθ0 : θ 0 ∈ cohesiveBox ε)
    (hK : ∀ i j : V, Fintype.card V * |ω i - ω j| < 2 * K * Real.cos (2 * ε))
    (i j : V) :
    Filter.Tendsto
      (fun t ↦ kuramotoVectorField ω K (θ t) i - kuramotoVectorField ω K (θ t) j)
      Filter.atTop (nhds 0) := by
  have hi := tendsto_kuramotoVectorField_mean_atTop ω K ε hN hε_pos hε_lt θ hθ hθ0 hK i
  have hj := tendsto_kuramotoVectorField_mean_atTop ω K ε hN hε_pos hε_lt θ hθ hθ0 hK j
  simpa using hi.sub hj

/-! ### Counterexample to the unadjusted square-root exponential rate -/

private theorem sin_ge_half_mul_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 3) :
    (1 / 2 : ℝ) * x ≤ Real.sin x := by
  let ψ : ℝ → ℝ := fun y ↦ Real.sin y - (1 / 2 : ℝ) * y
  have hψ_deriv : ∀ y : ℝ, HasDerivAt ψ (Real.cos y - 1 / 2) y := by
    intro y
    have hlin : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z) (1 / 2) y := by
      simpa using (hasDerivAt_id y).const_mul (1 / 2 : ℝ)
    exact (Real.hasDerivAt_sin y).sub hlin
  have hmono : MonotoneOn ψ (Set.Icc 0 (Real.pi / 3)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 3)) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.2 fun y ↦ (hψ_deriv y).continuousAt).continuousOn
    · exact fun y _ ↦ (hψ_deriv y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hψ_deriv y).deriv]
      have hy_mem : y ∈ Set.Icc 0 Real.pi := ⟨hy.1.le, hy.2.le.trans (by linarith [Real.pi_pos])⟩
      have hpi3_mem : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hcos : Real.cos (Real.pi / 3) ≤ Real.cos y :=
        Real.strictAntiOn_cos.antitoneOn hy_mem hpi3_mem hy.2.le
      rw [Real.cos_pi_div_three] at hcos
      linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 3) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hx_mem : x ∈ Set.Icc 0 (Real.pi / 3) := ⟨hx0, hxpi⟩
  have hψ_le := hmono h0_mem hx_mem hx0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  dsimp [ψ] at hψ_le
  linarith

/-- Explicit counterexample to the exponential convergence rate $\sqrt{K \sin(2\epsilon)}$ claimed
in Section 3.5 (Result 3) when $K \sin(2\epsilon) < 1$: on `Fin 2` with $\omega = 0$,
$\epsilon = \pi / 12$, $K = 1 / 8$, and initial phase configuration $\theta(0) = (\pi / 3, 0)$,
all hypotheses of Result 3 hold, yet for every $C > 0$ there exists $t \ge 0$ such that
$\|\delta(t)\|_2 > C\, e^{-\sqrt{K \sin(2\epsilon)}\, t}$. -/
theorem erratum_exponential_rate_sqrt_counterexample :
    let ω : Fin 2 → ℝ := 0
    let ε : ℝ := Real.pi / 12
    let K : ℝ := 1 / 8
    let θ : ℝ → Fin 2 → ℝ :=
      fun t ↦ WithLp.ofLp
        (kuramotoFlow (V := Fin 2) ω K t (WithLp.toLp 2 ![Real.pi / 3, 0]))
    (2 ≤ Fintype.card (Fin 2) ∧ 0 < ε ∧ ε < Real.pi / 4 ∧
      (∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t) ∧
      θ 0 ∈ cohesiveBox ε ∧
      (∀ i j : Fin 2, Fintype.card (Fin 2) * |ω i - ω j| < 2 * K * Real.cos (2 * ε))) ∧
    ∀ C > 0, ∃ t ≥ 0,
      C * Real.exp (-Real.sqrt (K * Real.sin (2 * ε)) * t) <
        ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ := by
  dsimp only
  set ω : Fin 2 → ℝ := 0
  set ε : ℝ := Real.pi / 12
  set K : ℝ := 1 / 8
  set θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 3, 0]
  let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ kuramotoFlow (V := Fin 2) ω K t θ₀
  let θ : ℝ → Fin 2 → ℝ := fun t ↦ WithLp.ofLp (Φ t)
  have hN : 2 ≤ Fintype.card (Fin 2) := by simp
  have hε_pos : 0 < ε := by
    dsimp [ε]
    linarith [Real.pi_pos]
  have hε_lt : ε < Real.pi / 4 := by
    dsimp [ε]
    linarith [Real.pi_pos]
  have hθ_deriv : ∀ t i, HasDerivAt (fun s ↦ θ s i) (kuramotoVectorField ω K (θ t) i) t :=
    fun t i ↦ hasDerivAt_kuramotoFlow_coord (V := Fin 2) ω K θ₀ t i
  have hΦ0 : Φ 0 = θ₀ := congrFun (Flow.map_zero (kuramotoFlow (V := Fin 2) ω K)) θ₀
  have hθ0_0 : θ 0 0 = Real.pi / 3 := by
    change (Φ 0) 0 = Real.pi / 3
    rw [hΦ0]
    rfl
  have hθ0_1 : θ 0 1 = 0 := by
    change (Φ 0) 1 = 0
    rw [hΦ0]
    rfl
  have hR_eq : Real.pi / 2 - 2 * ε = Real.pi / 3 := by
    dsimp [ε]
    ring
  have hθ0_box : θ 0 ∈ cohesiveBox ε := by
    rw [mem_cohesiveBox_iff, hR_eq]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp
    · rw [hθ0_0, sub_self, abs_zero]
      linarith [Real.pi_pos]
    · rw [hθ0_0, hθ0_1, sub_zero, abs_of_pos (by linarith [Real.pi_pos])]
    · rw [hθ0_1, hθ0_0, zero_sub, abs_neg, abs_of_pos (by linarith [Real.pi_pos])]
    · rw [hθ0_1, sub_self, abs_zero]
      linarith [Real.pi_pos]
  have hK_cond : ∀ i j : Fin 2,
      Fintype.card (Fin 2) * |ω i - ω j| < 2 * K * Real.cos (2 * ε) := by
    intro i j
    have hzero : (Fintype.card (Fin 2) : ℝ) * |ω i - ω j| = 0 := by
      simp [ω]
    have hcos : Real.cos (2 * ε) = Real.sqrt 3 / 2 := by
      have harg : 2 * ε = Real.pi / 6 := by
        dsimp [ε]
        ring
      rw [harg, Real.cos_pi_div_six]
    rw [hzero, hcos]
    dsimp [K]
    positivity
  refine ⟨⟨hN, hε_pos, hε_lt, hθ_deriv, hθ0_box, hK_cond⟩, ?_⟩
  have hinv := cohesiveBox_positively_invariant ω K ε hN hε_pos hε_lt θ hθ_deriv hθ0_box hK_cond
  let φ : ℝ → ℝ := fun t ↦ θ t 0 - θ t 1
  have hφ0 : φ 0 = Real.pi / 3 := by
    dsimp [φ]
    rw [hθ0_0, hθ0_1, sub_zero]
  have hvf_eq : ∀ x : Fin 2 → ℝ,
      kuramotoVectorField ω K x 0 = -(1 / 16 : ℝ) * Real.sin (x 0 - x 1) ∧
      kuramotoVectorField ω K x 1 = (1 / 16 : ℝ) * Real.sin (x 0 - x 1) := by
    intro x
    have hneg : x 1 - x 0 = -(x 0 - x 1) := by ring
    constructor
    · simp only [kuramotoVectorField_apply, Fin.sum_univ_two, sub_self, Real.sin_zero,
        zero_add, hneg, Real.sin_neg]
      dsimp [ω, K]
      norm_num
    · simp only [kuramotoVectorField_apply, Fin.sum_univ_two, sub_self, Real.sin_zero,
        add_zero]
      dsimp [ω, K]
      norm_num
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-(1 / 8 : ℝ) * Real.sin (φ t)) t := by
    intro t
    have h0 := (hvf_eq (θ t)).1
    have h1 := (hvf_eq (θ t)).2
    have hsub : kuramotoVectorField ω K (θ t) 0 - kuramotoVectorField ω K (θ t) 1 =
        -(1 / 8 : ℝ) * Real.sin (φ t) := by
      change kuramotoVectorField ω K (θ t) 0 - kuramotoVectorField ω K (θ t) 1 =
        -(1 / 8 : ℝ) * Real.sin (θ t 0 - θ t 1)
      rw [h0, h1]
      ring
    rw [← hsub]
    exact (hθ_deriv t 0).sub (hθ_deriv t 1)
  have hφ_ne_zero : ∀ t : ℝ, φ t ≠ 0 := by
    intro t₁ ht₁
    have h01 : θ t₁ 0 = θ t₁ 1 := sub_eq_zero.mp ht₁
    set c : ℝ := θ t₁ 0
    let η : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ Φ (t₁ + s)
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 (fun _ : Fin 2 ↦ c)
    have hη0 : η 0 = γ 0 := by
      ext i
      fin_cases i
      · change (Φ (t₁ + 0)) 0 = c
        rw [add_zero]
      · change (Φ (t₁ + 0)) 1 = c
        rw [add_zero]
        exact h01.symm
    have hη_deriv : ∀ s : ℝ, HasDerivAt η (kuramotoField ω K (η s)) s := by
      intro s
      have hlin : HasDerivAt (fun r : ℝ ↦ t₁ + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add t₁
      have hcomp := (hasDerivAt_kuramotoFlow ω K θ₀ (t₁ + s)).scomp s hlin
      rw [one_smul] at hcomp
      exact hcomp
    have hγ_field : ∀ s : ℝ, kuramotoField ω K (γ s) = 0 := by
      intro s
      ext i
      simp only [kuramotoField_apply, PiLp.zero_apply]
      have hsin0 : (∑ j : Fin 2, Real.sin ((γ s) j - (γ s) i)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hji : (γ s) j = (γ s) i := rfl
        rw [hji, sub_self, Real.sin_zero]
      rw [hsin0, mul_zero, add_zero]
      rfl
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (kuramotoField ω K (γ s)) s := by
      intro s
      rw [hγ_field s]
      exact hasDerivAt_const s (WithLp.toLp 2 (fun _ : Fin 2 ↦ c))
    have huniq := eq_kuramotoFlow ω K hη_deriv (-t₁)
    have huniq' := eq_kuramotoFlow ω K hγ_deriv (-t₁)
    have heq_neg : η (-t₁) = γ (-t₁) := by
      rw [huniq, huniq', hη0]
    have h0_eq : θ₀ = γ (-t₁) := by
      have hη_neg : η (-t₁) = θ₀ := by
        dsimp [η]
        rw [add_neg_cancel, hΦ0]
      exact hη_neg.symm.trans heq_neg
    have hpi3 : Real.pi / 3 = c := by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h0_eq
      exact h0
    have hzero : (0 : ℝ) = c := by
      have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h0_eq
      exact h1
    linarith [Real.pi_pos]
  have hφ_pos : ∀ t ≥ 0, 0 < φ t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hlt : φ t < 0 := lt_of_le_of_ne hle (hφ_ne_zero t)
    have hcont : ContinuousOn φ (Set.Icc 0 t) :=
      (continuous_iff_continuousAt.2 fun s ↦ (hφ_deriv s).continuousAt).continuousOn
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (φ t) (φ 0) := ⟨hlt.le, by linarith [Real.pi_pos]⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc' ht hcont hzero_mem
    exact hφ_ne_zero s hs
  have hφ_le_pi3 : ∀ t ≥ 0, φ t ≤ Real.pi / 3 := by
    intro t ht
    have hbox := (mem_cohesiveBox_iff ε (θ t)).mp (hinv t ht) 0 1
    rw [hR_eq] at hbox
    exact (le_abs_self _).trans hbox
  have hφ_lower : ∀ t ≥ 0, (Real.pi / 3) * Real.exp (-t / 8) ≤ φ t := by
    let h : ℝ → ℝ := fun s ↦ Real.exp (s / 8) * φ s
    have hh_deriv : ∀ s : ℝ,
        HasDerivAt h (Real.exp (s / 8) * (-(1 / 8 : ℝ) * Real.sin (φ s) + (1 / 8) * φ s)) s := by
      intro s
      have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 8)) ((1 / 8 : ℝ) * Real.exp (s / 8)) s := by
        have hlin : HasDerivAt (fun r : ℝ ↦ r / 8) (1 / 8) s := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const (1 / 8 : ℝ)
        convert hlin.exp using 1
        ring
      convert hexp.mul (hφ_deriv s) using 1
      ring
    have hh_mono : MonotoneOn h (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_iff_continuousAt.2 fun s ↦ (hh_deriv s).continuousAt).continuousOn
      · exact fun s _ ↦ (hh_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [(hh_deriv s).deriv]
        have hsin_le : Real.sin (φ s) ≤ φ s := Real.sin_le (hφ_pos s hs.le).le
        have hexp_pos : 0 < Real.exp (s / 8) := Real.exp_pos _
        nlinarith
    intro t ht
    have hh_le : h 0 ≤ h t := hh_mono Set.self_mem_Ici ht ht
    have hh0 : h 0 = Real.pi / 3 := by
      simp [h, hφ0]
    have hht : h t = Real.exp (t / 8) * φ t := rfl
    have hexp_pos : 0 < Real.exp (-t / 8) := Real.exp_pos _
    have hmul : Real.exp (-t / 8) * (Real.pi / 3) ≤
        Real.exp (-t / 8) * (Real.exp (t / 8) * φ t) :=
      mul_le_mul_of_nonneg_left (by linarith) hexp_pos.le
    have hcancel : Real.exp (-t / 8) * Real.exp (t / 8) = 1 := by
      have hzero : -t / 8 + t / 8 = 0 := by ring
      rw [← Real.exp_add, hzero, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    linarith
  have hnorm_eq : ∀ t ≥ 0,
      ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ =
        (Real.sqrt 2 / 16) * Real.sin (φ t) := by
    intro t ht
    have hδ0 : freqDeviation ω K (θ t) 0 = -(1 / 16 : ℝ) * Real.sin (φ t) := by
      rw [freqDeviation_apply]
      have hsumω : (∑ k : Fin 2, ω k) / Fintype.card (Fin 2) = 0 := by simp [ω]
      rw [hsumω, sub_zero]
      exact (hvf_eq (θ t)).1
    have hδ1 : freqDeviation ω K (θ t) 1 = (1 / 16 : ℝ) * Real.sin (φ t) := by
      rw [freqDeviation_apply]
      have hsumω : (∑ k : Fin 2, ω k) / Fintype.card (Fin 2) = 0 := by simp [ω]
      rw [hsumω, sub_zero]
      exact (hvf_eq (θ t)).2
    have hsq :
        ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ ^ 2 =
          ((Real.sqrt 2 / 16) * Real.sin (φ t)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fin.sum_univ_two]
      rw [hδ0, hδ1]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
      calc
        (-(1 / 16 : ℝ) * Real.sin (φ t)) ^ 2 + ((1 / 16 : ℝ) * Real.sin (φ t)) ^ 2
            = (2 / 256 : ℝ) * Real.sin (φ t) ^ 2 := by ring
        _ = (Real.sqrt 2 ^ 2 / 256 : ℝ) * Real.sin (φ t) ^ 2 := by rw [h2]
        _ = ((Real.sqrt 2 / 16) * Real.sin (φ t)) ^ 2 := by ring
    have hsin_nn : 0 ≤ Real.sin (φ t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (hφ_pos t ht).le
        ((hφ_le_pi3 t ht).trans (by linarith [Real.pi_pos]))
    have hrhs_nn : 0 ≤ (Real.sqrt 2 / 16) * Real.sin (φ t) := by positivity
    exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq
  have hrate_val : Real.sqrt (K * Real.sin (2 * ε)) = 1 / 4 := by
    have hsin : Real.sin (2 * ε) = 1 / 2 := by
      have harg : 2 * ε = Real.pi / 6 := by
        dsimp [ε]
        ring
      rw [harg, Real.sin_pi_div_six]
    rw [hsin]
    dsimp [K]
    have h16 : (1 / 8 : ℝ) * (1 / 2) = (1 / 4) ^ 2 := by norm_num
    rw [h16, Real.sqrt_sq (by positivity)]
  set c₀ : ℝ := Real.sqrt 2 * Real.pi / 96
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    positivity
  have hnorm_lower : ∀ t ≥ 0, c₀ * Real.exp (-t / 8) ≤
      ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ := by
    intro t ht
    rw [hnorm_eq t ht]
    have hsin_lb : (1 / 2 : ℝ) * φ t ≤ Real.sin (φ t) :=
      sin_ge_half_mul_on_Icc (hφ_pos t ht).le (hφ_le_pi3 t ht)
    have hφ_lb := hφ_lower t ht
    have h1 : (Real.sqrt 2 / 16) * ((1 / 2 : ℝ) * ((Real.pi / 3) * Real.exp (-t / 8))) ≤
        (Real.sqrt 2 / 16) * Real.sin (φ t) := by
      have hcoeff : 0 ≤ (Real.sqrt 2 / 16 : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left (by linarith) hcoeff
    have h2 :
        (Real.sqrt 2 / 16) * ((1 / 2 : ℝ) * ((Real.pi / 3) * Real.exp (-t / 8))) =
          c₀ * Real.exp (-t / 8) := by
      dsimp [c₀]
      ring
    linarith
  intro C hC
  set t : ℝ := max 0 (8 * (Real.log (C / c₀) + 1))
  have ht_nonneg : 0 ≤ t := le_max_left _ _
  have ht_ge : 8 * (Real.log (C / c₀) + 1) ≤ t := le_max_right _ _
  refine ⟨t, ht_nonneg, ?_⟩
  rw [hrate_val]
  have hlog_lt : Real.log (C / c₀) < t / 8 := by linarith
  have hdiv_pos : 0 < C / c₀ := div_pos hC hc₀_pos
  have hexp_gt : C / c₀ < Real.exp (t / 8) := by
    rw [← Real.exp_log hdiv_pos]
    exact Real.exp_lt_exp.mpr hlog_lt
  have hC_lt : C < c₀ * Real.exp (t / 8) := by
    rwa [div_lt_iff₀' hc₀_pos] at hexp_gt
  have hexp_neg_pos : 0 < Real.exp (-(1 / 4 : ℝ) * t) := Real.exp_pos _
  have hmul_lt :
      C * Real.exp (-(1 / 4 : ℝ) * t) <
        (c₀ * Real.exp (t / 8)) * Real.exp (-(1 / 4 : ℝ) * t) :=
    mul_lt_mul_of_pos_right hC_lt hexp_neg_pos
  have hexp_comb :
      (c₀ * Real.exp (t / 8)) * Real.exp (-(1 / 4 : ℝ) * t) = c₀ * Real.exp (-t / 8) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hexp_comb] at hmul_lt
  exact lt_of_lt_of_le hmul_lt (hnorm_lower t ht_nonneg)

/-- Direct refutation of the unadjusted $\sqrt{K \sin(2\epsilon)}$ exponential bound with
prefactor $\|\delta(0)\|_2$: on `Fin 2` with $\omega = 0$, $\epsilon = \pi / 12$, $K = 1 / 8$, and
$\theta(0) = (\pi / 3, 0)$, we have $\|\delta(0)\|_2 > 0$ and there exists $t \ge 0$ such that
$\|\delta(t)\|_2 > e^{-\sqrt{K \sin(2\epsilon)}\, t} \|\delta(0)\|_2$. -/
theorem erratum_exponential_rate_sqrt_not_bound :
    let ω : Fin 2 → ℝ := 0
    let ε : ℝ := Real.pi / 12
    let K : ℝ := 1 / 8
    let θ : ℝ → Fin 2 → ℝ :=
      fun t ↦ WithLp.ofLp
        (kuramotoFlow (V := Fin 2) ω K t (WithLp.toLp 2 ![Real.pi / 3, 0]))
    0 < ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ ∧
      ∃ t ≥ 0,
        Real.exp (-Real.sqrt (K * Real.sin (2 * ε)) * t) *
            ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ <
          ‖WithLp.toLp 2 (freqDeviation ω K (θ t))‖ := by
  dsimp only
  set ω : Fin 2 → ℝ := 0
  set ε : ℝ := Real.pi / 12
  set K : ℝ := 1 / 8
  set θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 3, 0]
  let θ : ℝ → Fin 2 → ℝ :=
    fun t ↦ WithLp.ofLp (kuramotoFlow (V := Fin 2) ω K t θ₀)
  have h0 : kuramotoFlow (V := Fin 2) ω K 0 θ₀ = θ₀ :=
    congrFun (Flow.map_zero (kuramotoFlow (V := Fin 2) ω K)) θ₀
  have hθ0_0 : θ 0 0 = Real.pi / 3 := by
    change (kuramotoFlow (V := Fin 2) ω K 0 θ₀) 0 = Real.pi / 3
    rw [h0]
    rfl
  have hθ0_1 : θ 0 1 = 0 := by
    change (kuramotoFlow (V := Fin 2) ω K 0 θ₀) 1 = 0
    rw [h0]
    rfl
  have hδ0_ne : freqDeviation ω K (θ 0) 0 ≠ 0 := by
    rw [freqDeviation_apply, kuramotoVectorField_apply]
    have hsumω : (∑ k : Fin 2, ω k) / Fintype.card (Fin 2) = 0 := by simp [ω]
    rw [hsumω, sub_zero]
    simp only [Fin.sum_univ_two, sub_self, Real.sin_zero, zero_add]
    have hneg : θ 0 1 - θ 0 0 = -(Real.pi / 3) := by rw [hθ0_0, hθ0_1]; ring
    rw [hneg, Real.sin_neg, Real.sin_pi_div_three]
    dsimp [ω, K]
    have hpos : 0 < (1 / 8 / (Fintype.card (Fin 2) : ℝ)) * (Real.sqrt 3 / 2) := by
      simp only [Fintype.card_fin]
      positivity
    intro hzero
    linarith
  have hvec_ne : WithLp.toLp 2 (freqDeviation ω K (θ 0)) ≠ 0 := by
    intro hzero
    apply hδ0_ne
    exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hzero
  have hnorm_pos : 0 < ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ :=
    norm_pos_iff.mpr hvec_ne
  refine ⟨hnorm_pos, ?_⟩
  obtain ⟨t, ht, hlt⟩ :=
    erratum_exponential_rate_sqrt_counterexample.2
      ‖WithLp.toLp 2 (freqDeviation ω K (θ 0))‖ hnorm_pos
  refine ⟨t, ht, ?_⟩
  rwa [mul_comm] at hlt

end Papers.arxiv_2411_17925
