module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.LinearODESolutions

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Topology.Order.Basic

/-!
# Global Sign-Variation Monotonicity on Open Intervals

This module proves the forward implication of Proposition `\ref{th-monotone of NmM}` in Section 3
of Gao–Zhou (`arXiv:2401.08137`, `main.tex` L429–449, L620–781):

1. **Interval-wide sign-variation monotonicity (`prop3_3_forward_Ioo`, `prop3_3_forward`)**:
   Whenever $A(t)$ is continuous on $(a, b)$ and strongly $2$-positive on an open dense subset
   $\mathcal{G}$ with $(a, b) \subseteq \overline{\mathcal{G}}$, the extremal functionals
   $(\sigma_{\delta,m}(\varphi(t)), \sigma_{\delta,M}(\varphi(t)))$ are antitone along any
   nontrivial solution $\varphi$, the exceptional set $\{t \in (a, b) \mid \varphi(t) \notin
   \Lambda_\delta\}$ is finite, and every $t_0 \in (a, b)$ has a punctured neighborhood inside
   $\Lambda_\delta$ attaining $\sigma_{\delta,m}(\varphi(t_0))$ on the right and
   $\sigma_{\delta,M}(\varphi(t_0))$ on the left.
2. **Interval support helpers**:
   `eq_of_dense_isStronglyTwoPositiveWith_two`, `ne_zero_on_Ioo_of_linearODE`, and
   `locally_constant_sigmaWith_Ioo` for global monotonicity proofs.

## Main declarations

- `Papers.«arxiv-2401.08137».eq_of_dense_isStronglyTwoPositiveWith_two`: two-dimensional constant
  signature rigidity from open dense strong $2$-positivity.
- `Papers.«arxiv-2401.08137».ne_zero_on_Ioo_of_linearODE`: nonvanishing of nontrivial linear ODE
  solutions throughout $(a, b)$.
- `Papers.«arxiv-2401.08137».locally_constant_sigmaWith_Ioo`: constancy of `sigmaWith δ (φ t)` on
  any subinterval remaining inside `lambdaSetWith δ`.
- `Papers.«arxiv-2401.08137».prop3_3_forward_Ioo`,
  `Papers.«arxiv-2401.08137».prop3_3_forward`: Proposition 3.3 forward direction `(i) ⇒ (ii)`.

## Source correspondence

Corresponds to `main.tex` (Section 3, L429–449, L620–781):
`\label{th-monotone of NmM}` forward direction `(i) ⇒ (ii)`.

## Formalization notes

None in this forward-direction module (see `MonotonicityConverse.lean`,
`README.md#formalization-notes`, and
`Counterexamples.lean` for the converse and Lemma 3.6 errata).
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology
open scoped Matrix

section Prop33Forward

variable {n : ℕ} [NeZero n]

private lemma isTwoPositiveWith_of_dense {a b : ℝ} {δ : Fin n → ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {G : Set ℝ}
    (hA_cont : ContinuousOn A (Ioo a b)) (hG_dense : Ioo a b ⊆ closure G)
    (hA_G : ∀ t ∈ G, IsTwoPositiveWith δ (A t)) :
    ∀ t ∈ Ioo a b, IsTwoPositiveWith δ (A t) := by
  intro t ht
  have hcl := isClosed_setOf_isTwoPositiveWith δ
  have hcont : ContinuousAt A t := hA_cont.continuousAt (isOpen_Ioo.mem_nhds ht)
  by_contra hnot
  have hnhds : A ⁻¹' {M | IsTwoPositiveWith δ M}ᶜ ∈ 𝓝 t :=
    hcont.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hnot)
  obtain ⟨g, hg_pre, hgG⟩ := mem_closure_iff_nhds.mp (hG_dense ht) _ hnhds
  exact hg_pre (hA_G g hgG)

/-- For `n = 2`, if `(a, b)` is nonempty and contained in `closure G` where `A t` is strongly
`2`-positive for `δ` on `G`, then `δ` is necessarily constant. -/
theorem eq_of_dense_isStronglyTwoPositiveWith_two (hn : n = 2) {a b : ℝ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {G : Set ℝ}
    (hab : a < b) (hG_dense : Ioo a b ⊆ closure G)
    (hA_strong : ∀ t ∈ G, IsStronglyTwoPositiveWith δ (A t)) (i j : Fin n) :
    δ i = δ j := by
  have hne : (Ioo a b).Nonempty := ⟨(a + b) / 2, ⟨by linarith, by linarith⟩⟩
  obtain ⟨t₀, ht₀⟩ := hne
  have hcl : t₀ ∈ closure G := hG_dense ht₀
  have hG_ne : G.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, closure_empty] at hcl
    exact hcl
  obtain ⟨g, hg⟩ := hG_ne
  exact eq_of_isStronglyTwoPositiveWith_two hn hδ (hA_strong g hg) i j

omit [NeZero n] in
/-- A solution `φ` of a continuous linear ODE `φ'(t) = A(t) φ(t)` on `(a, b)` that is nonzero at
some `t₀ ∈ (a, b)` is nonzero at every `t ∈ (a, b)`. -/
theorem ne_zero_on_Ioo_of_linearODE {a b : ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : ContinuousOn A (Ioo a b)) {φ : ℝ → Fin n → ℝ}
    (hφ_cont : ContinuousOn φ (Ioo a b))
    (hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hφ₀ : φ t₀ ≠ 0) {t : ℝ} (ht : t ∈ Ioo a b) :
    φ t ≠ 0 := by
  let c := min t₀ t
  let d := max t₀ t
  have hcd : c ≤ d := min_le_max
  have hsub : Icc c d ⊆ Ioo a b := fun s hs ↦
    ⟨lt_of_lt_of_le (lt_min ht₀.1 ht.1) hs.1, lt_of_le_of_lt hs.2 (max_lt ht₀.2 ht.2)⟩
  exact ne_zero_of_linearODE_Icc hcd (hA_cont.mono hsub) (hφ_cont.mono hsub)
    (fun s hs ↦ hφ_deriv s (hsub (Ioo_subset_Icc_self hs)))
    ⟨min_le_left _ _, le_max_left _ _⟩ hφ₀ ⟨min_le_right _ _, le_max_right _ _⟩

private lemma sigmaMinMaxWith_antitoneOn_Ioo {a b : ℝ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    (hn2 : n = 2 → ∀ i j : Fin n, δ i = δ j)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA_cont : ContinuousOn A (Ioo a b))
    (hA2 : ∀ t ∈ Ioo a b, IsTwoPositiveWith δ (A t))
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t)
    (hφ_nz : ∀ t ∈ Ioo a b, φ t ≠ 0) :
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Ioo a b → t₂ ∈ Ioo a b → t₁ < t₂ →
      sigmaMinWith δ (φ t₂) ≤ sigmaMinWith δ (φ t₁) ∧
      sigmaMaxWith δ (φ t₂) ≤ sigmaMaxWith δ (φ t₁) := by
  intro t₁ t₂ ht₁ ht₂ hlt
  let c := (a + t₁) / 2
  let d := (t₂ + b) / 2
  have hcd : c < d := by dsimp [c, d]; linarith [ht₁.1, ht₂.2]
  have hsub : Icc c d ⊆ Ioo a b := fun s hs ↦
    ⟨by dsimp [c] at hs; linarith [ht₁.1, hs.1],
     by dsimp [d] at hs; linarith [ht₂.2, hs.2]⟩
  have hA_c : ContinuousOn A (Icc c d) := hA_cont.mono hsub
  have hφ_c : ContinuousOn φ (Icc c d) := hφ_cont.mono hsub
  have ht₁_Ioo : t₁ ∈ Ioo c d := ⟨by dsimp [c]; linarith [ht₁.1], by dsimp [d]; linarith [ht₂.2]⟩
  have ht₂_Ioo : t₂ ∈ Ioo c d := ⟨by dsimp [c]; linarith [ht₁.1], by dsimp [d]; linarith [ht₂.2]⟩
  let Ak : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun k t ↦ strictPrevPerturbWith δ (A t) (1 / (k + 1 : ℝ))
  have hAk_cont : ∀ k : ℕ, ContinuousOn (Ak k) (Icc c d) := fun k ↦ by
    change ContinuousOn (fun t (i j : Fin n) ↦ Ak k t i j) (Icc c d)
    rw [continuousOn_pi]; intro i
    rw [continuousOn_pi]; intro j
    simp only [Ak, strictPrevPerturbWith_apply]
    exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hA_c |>.add
      continuousOn_const
  have hAk_strict : ∀ k : ℕ, ∀ t ∈ Icc c d, IsStrictPrevTwoPositiveWith δ (Ak k t) :=
    fun k t ht ↦ isStrictPrevTwoPositiveWith_strictPrevPerturbWith' hn2 hδ (hA2 t (hsub ht))
      (by positivity)
  have hAk_strong : ∀ k : ℕ, ∀ t ∈ Ioo c d, IsStronglyTwoPositiveWith δ (Ak k t) :=
    fun k t ht ↦ (isStronglyTwoPositiveWith_def δ _).mpr
      (Or.inl (hAk_strict k t (Ioo_subset_Icc_self ht)))
  have hAk_2 : ∀ k : ℕ, ∀ t ∈ Ioo c d, IsTwoPositiveWith δ (Ak k t) :=
    fun k t ht ↦ (isStrictPrevTwoPositiveWith_iff.mp (hAk_strict k t (Ioo_subset_Icc_self ht))).1
  have hstep_sol : ∀ (k : ℕ) (s : ℝ), s ∈ Icc c d →
      ∀ ⦃u v : ℝ⦄, u ∈ Ioo c d → v ∈ Ioo c d → u < v →
        sigmaMaxWith δ (linearPropagatorSol (Ak k) c d hcd.le s v (φ s)) ≤
          sigmaMinWith δ (linearPropagatorSol (Ak k) c d hcd.le s u (φ s)) := by
    intro k s hs u v hu hv huv
    let ψ : ℝ → Fin n → ℝ := fun t ↦ linearPropagatorSol (Ak k) c d hcd.le s t (φ s)
    have hψ_cont : Continuous ψ :=
      (continuous_linearPropagatorSol_param hcd.le (hAk_cont k)).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hψ_deriv : ∀ t ∈ Ioo c d, HasDerivAt ψ ((Ak k t).mulVec (ψ t)) t := fun t ht ↦
      hasDerivAt_linearPropagatorSol hcd.le (hAk_cont k) s (Ioo_subset_Icc_self ht) (φ s)
    have hψ_nz : ∀ t ∈ Ioo c d, ψ t ≠ 0 := fun t ht ↦
      ne_zero_of_linearODE_Icc hcd.le (hAk_cont k) hψ_cont.continuousOn hψ_deriv hs
        (by
          dsimp [ψ]
          rw [linearPropagatorSol_self hcd.le (hAk_cont k)]
          exact hφ_nz s (hsub hs)) (Ioo_subset_Icc_self ht)
    have hloc : ∀ τ ∈ Ioo c d, ∃ r > 0,
        (∀ t ∈ Ioo (τ - r) τ ∩ Ioo c d, sigmaMaxWith δ (ψ t) = sigmaMaxWith δ (ψ τ)) ∧
        (∀ t ∈ Ioo τ (τ + r) ∩ Ioo c d, sigmaMaxWith δ (ψ t) = sigmaMinWith δ (ψ τ)) := by
      intro τ hτ
      obtain ⟨r, hr, _, hright, hleft⟩ :=
        exists_nhds_punctured_mem_lambdaSetWith_of_isStronglyTwoPositiveWith hδ
          ((hAk_cont k).mono Ioo_subset_Icc_self) (hAk_2 k) hψ_cont.continuousOn hψ_deriv hτ
          (hAk_strong k τ hτ) (hψ_nz τ hτ)
      refine ⟨r, hr, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · obtain ⟨hlam, hsig⟩ := hleft t ht.1
        rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hlam, hsig]
      · obtain ⟨hlam, hsig⟩ := hright t ht.1
        rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hlam, hsig]
    exact antitone_sigmaMinMax_of_local (fun _ _ ↦ sigmaMinWith_le_sigmaMaxWith δ _)
      hloc hu hv huv
  refine ⟨?_, ?_⟩
  · have h_le_k : ∀ k : ℕ,
        sigmaMinWith δ (linearPropagatorSol (Ak k) c d hcd.le t₁ t₂ (φ t₁)) ≤
          sigmaMinWith δ (φ t₁) := fun k ↦ by
      have h1 := hstep_sol k t₁ (Ioo_subset_Icc_self ht₁_Ioo) ht₁_Ioo ht₂_Ioo hlt
      have hself : linearPropagatorSol (Ak k) c d hcd.le t₁ t₁ (φ t₁) = φ t₁ :=
        linearPropagatorSol_self hcd.le (hAk_cont k) t₁ (φ t₁)
      rw [hself] at h1
      exact (sigmaMinWith_le_sigmaMaxWith δ _).trans h1
    have htend : Tendsto
        (fun k : ℕ ↦ linearPropagatorSol (Ak k) c d hcd.le t₁ t₂ (φ t₁))
        atTop (𝓝 (φ t₂)) := by
      have hlim := tendsto_linearPropagatorSol_perturb δ hcd.le hA_c t₁ (φ t₁) t₂
      have heq := eq_linearPropagatorSol_of_hasDerivAt hcd.le hA_c hφ_c
        (fun τ hτ ↦ hφ_deriv τ (hsub (Ioo_subset_Icc_self hτ)))
        (Ioo_subset_Icc_self ht₁_Ioo) (Ioo_subset_Icc_self ht₂_Ioo)
      simpa only [← heq] using hlim
    have hclosed : IsClosed {x : Fin n → ℝ | sigmaMinWith δ x ≤ sigmaMinWith δ (φ t₁)} := by
      have hcomp : {x : Fin n → ℝ | sigmaMinWith δ x ≤ sigmaMinWith δ (φ t₁)} =
          ({x : Fin n → ℝ | sigmaMinWith δ (φ t₁) < sigmaMinWith δ x})ᶜ := by
        ext x; simp
      rw [hcomp]
      exact (isOpen_upperOpenSetWith δ _).isClosed_compl
    exact hclosed.mem_of_tendsto htend (Eventually.of_forall h_le_k)
  · have h_le_k : ∀ k : ℕ,
        sigmaMaxWith δ (φ t₂) ≤
          sigmaMaxWith δ (linearPropagatorSol (Ak k) c d hcd.le t₂ t₁ (φ t₂)) := fun k ↦ by
      have h1 := hstep_sol k t₂ (Ioo_subset_Icc_self ht₂_Ioo) ht₁_Ioo ht₂_Ioo hlt
      have hself : linearPropagatorSol (Ak k) c d hcd.le t₂ t₂ (φ t₂) = φ t₂ :=
        linearPropagatorSol_self hcd.le (hAk_cont k) t₂ (φ t₂)
      rw [hself] at h1
      exact h1.trans (sigmaMinWith_le_sigmaMaxWith δ _)
    have htend : Tendsto
        (fun k : ℕ ↦ linearPropagatorSol (Ak k) c d hcd.le t₂ t₁ (φ t₂))
        atTop (𝓝 (φ t₁)) := by
      have hlim := tendsto_linearPropagatorSol_perturb δ hcd.le hA_c t₂ (φ t₂) t₁
      have heq := eq_linearPropagatorSol_of_hasDerivAt hcd.le hA_c hφ_c
        (fun τ hτ ↦ hφ_deriv τ (hsub (Ioo_subset_Icc_self hτ)))
        (Ioo_subset_Icc_self ht₂_Ioo) (Ioo_subset_Icc_self ht₁_Ioo)
      simpa only [← heq] using hlim
    have hclosed : IsClosed {x : Fin n → ℝ | sigmaMaxWith δ (φ t₂) ≤ sigmaMaxWith δ x} := by
      have hcomp : {x : Fin n → ℝ | sigmaMaxWith δ (φ t₂) ≤ sigmaMaxWith δ x} =
          ({x : Fin n → ℝ | sigmaMaxWith δ x < sigmaMaxWith δ (φ t₂)})ᶜ := by
        ext x; simp
      rw [hcomp]
      exact (isOpen_lowerOpenSetWith δ _).isClosed_compl
    exact hclosed.mem_of_tendsto htend (Eventually.of_forall h_le_k)

/-- If a continuous curve `φ` stays in `lambdaSetWith δ` throughout a subinterval `(u, v) ⊆ (a, b)`,
then `sigmaWith δ (φ t)` is constant on `(u, v)`. -/
theorem locally_constant_sigmaWith_Ioo {a b : ℝ} {δ : Fin n → ℝ}
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    {u v : ℝ} (huv : Ioo u v ⊆ Ioo a b) (hlam : ∀ t ∈ Ioo u v, φ t ∈ lambdaSetWith δ) :
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Ioo u v → t₂ ∈ Ioo u v → sigmaWith δ (φ t₁) = sigmaWith δ (φ t₂) := by
  refine constant_on_Ioo_of_locally_constant fun s hs ↦ ?_
  obtain ⟨U, hU_open, hsU, _, hU_const⟩ := locally_constant_sigmaWith_on_lambdaSetWith (hlam s hs)
  have hφ_cAt : ContinuousAt φ s := hφ_cont.continuousAt (isOpen_Ioo.mem_nhds (huv hs))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hφ_cAt.eventually (hU_open.mem_nhds hsU))
  refine ⟨r, hr, fun t ht ↦ hU_const (φ t) (hball (Metric.mem_ball.mpr ?_))⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1.1], by linarith [ht.1.2]⟩

private lemma bad_set_finite_Ioo {a b : ℝ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    (hn2 : n = 2 → ∀ i j : Fin n, δ i = δ j)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {G : Set ℝ}
    (hA_cont : ContinuousOn A (Ioo a b))
    (hA2 : ∀ t ∈ Ioo a b, IsTwoPositiveWith δ (A t))
    (hG_open : IsOpen G) (hG_dense : Ioo a b ⊆ closure G)
    (hA_strong : ∀ t ∈ G, IsStronglyTwoPositiveWith δ (A t))
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t)
    (hφ_nz : ∀ t ∈ Ioo a b, φ t ≠ 0) :
    {t ∈ Ioo a b | φ t ∉ lambdaSetWith δ}.Finite := by
  let B : Set ℝ := {t ∈ Ioo a b | φ t ∉ lambdaSetWith δ}
  have hstrict : ∀ ⦃s₁ s₂ : ℝ⦄, s₁ ∈ B → s₂ ∈ B → s₁ < s₂ →
      sigmaMaxWith δ (φ s₂) < sigmaMaxWith δ (φ s₁) := by
    intro s₁ s₂ hs₁ hs₂ hlt
    have hIoo_sub : Ioo s₁ s₂ ⊆ Ioo a b := fun t ht ↦
      ⟨lt_trans hs₁.1.1 ht.1, lt_trans ht.2 hs₂.1.2⟩
    have hne : (Ioo s₁ s₂).Nonempty := ⟨(s₁ + s₂) / 2, ⟨by linarith, by linarith⟩⟩
    obtain ⟨t_mid, ht_mid⟩ := hne
    have hcl : t_mid ∈ closure G := hG_dense (hIoo_sub ht_mid)
    obtain ⟨g, hg_Ioo, hgG⟩ :=
      mem_closure_iff_nhds.mp hcl (Ioo s₁ s₂) (isOpen_Ioo.mem_nhds ht_mid)
    have hIoo_mem : g ∈ G ∩ Ioo s₁ s₂ := ⟨hgG, hg_Ioo⟩
    obtain ⟨r₀, hr₀, hball_sub⟩ :=
      Metric.isOpen_iff.mp (hG_open.inter isOpen_Ioo) g hIoo_mem
    have hg_Ioo_ab : g ∈ Ioo a b := hIoo_sub hg_Ioo
    obtain ⟨r₁, hr₁, _, hright₁, _⟩ :=
      exists_nhds_punctured_mem_lambdaSetWith_of_isStronglyTwoPositiveWith hδ hA_cont hA2
        hφ_cont hφ_deriv hg_Ioo_ab (hA_strong g hgG) (hφ_nz g hg_Ioo_ab)
    let r := min r₀ r₁
    have hr : 0 < r := lt_min hr₀ hr₁
    let u := g + r / 2
    have hu_mem : u ∈ Ioo g (g + r₁) :=
      ⟨by dsimp [u]; linarith, by dsimp [u]; linarith [min_le_right r₀ r₁]⟩
    have hu_ball : u ∈ Metric.ball g r₀ := by
      rw [Metric.mem_ball, Real.dist_eq]; dsimp [u]
      rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
      linarith [min_le_left r₀ r₁]
    have hu_s₁₂ : u ∈ Ioo s₁ s₂ := (hball_sub hu_ball).2
    have hu_lam : φ u ∈ lambdaSetWith δ := (hright₁ u hu_mem).1
    have hanti1 := (sigmaMinMaxWith_antitoneOn_Ioo hδ hn2 hA_cont hA2 hφ_cont hφ_deriv hφ_nz
      hs₁.1 (hIoo_sub hu_s₁₂) hu_s₁₂.1).1
    have hanti2 := (sigmaMinMaxWith_antitoneOn_Ioo hδ hn2 hA_cont hA2 hφ_cont hφ_deriv hφ_nz
      (hIoo_sub hu_s₁₂) hs₂.1 hu_s₁₂.2).2
    have heq_u : sigmaMaxWith δ (φ u) = sigmaMinWith δ (φ u) := by
      rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hu_lam,
        sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hu_lam]
    have hlt_s₁ : sigmaMinWith δ (φ s₁) < sigmaMaxWith δ (φ s₁) := by
      have hle := sigmaMinWith_le_sigmaMaxWith δ (φ s₁)
      have hne_s₁ : sigmaMinWith δ (φ s₁) ≠ sigmaMaxWith δ (φ s₁) := fun heq ↦
        hs₁.2 ((mem_lambdaSetWith_iff_sigmaMinWith_eq_sigmaMaxWith' hn2 hδ
          (hφ_nz s₁ hs₁.1)).mpr heq)
      exact lt_of_le_of_ne hle hne_s₁
    omega
  have hinj : InjOn (fun t ↦ sigmaMaxWith δ (φ t)) B := by
    intro s₁ hs₁ s₂ hs₂ heq
    rcases lt_trichotomy s₁ s₂ with h | rfl | h
    · exact absurd heq (hstrict hs₁ hs₂ h).ne'
    · rfl
    · exact absurd heq.symm (hstrict hs₂ hs₁ h).ne'
  have himg : ((fun t ↦ sigmaMaxWith δ (φ t)) '' B).Finite := by
    refine (Set.finite_le_nat n).subset ?_
    rintro _ ⟨t, _, rfl⟩
    exact sigmaMaxWith_le_n δ (φ t)
  exact himg.of_finite_image hinj

/-- Global sign-variation monotonicity on `(a, b)` for sign vector `δ`: if `A` is continuous on
`(a, b)` and strongly `2`-positive for `δ` on an open set `G` with `(a, b) ⊆ closure G`, then
along every nontrivial solution `φ` on `(a, b)`:
1. `{t ∈ (a, b) | φ t ∉ lambdaSetWith δ}` is finite;
2. `sigmaMinWith δ (φ t)` and `sigmaMaxWith δ (φ t)` are antitone on `(a, b)`;
3. every `t₀ ∈ (a, b)` admits `r > 0` with `(t₀ - r, t₀ + r) ⊆ (a, b)` such that `φ t ∈
   lambdaSetWith δ` with value `sigmaMinWith δ (φ t₀)` on `(t₀, t₀ + r)` and value
   `sigmaMaxWith δ (φ t₀)` on `(t₀ - r, t₀)`, with strict drop when `φ t₀ ∉ lambdaSetWith δ`. -/
theorem prop3_3_forward_Ioo {a b : ℝ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {G : Set ℝ}
    (hA_cont : ContinuousOn A (Ioo a b))
    (hG_open : IsOpen G) (hG_dense : Ioo a b ⊆ closure G)
    (hA_strong : ∀ t ∈ G, IsStronglyTwoPositiveWith δ (A t))
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t)
    (hφ_nz : ∃ s ∈ Ioo a b, φ s ≠ 0) :
    {t ∈ Ioo a b | φ t ∉ lambdaSetWith δ}.Finite ∧
    (∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Ioo a b → t₂ ∈ Ioo a b → t₁ ≤ t₂ →
      sigmaMinWith δ (φ t₂) ≤ sigmaMinWith δ (φ t₁) ∧
      sigmaMaxWith δ (φ t₂) ≤ sigmaMaxWith δ (φ t₁)) ∧
    ∀ t₀ ∈ Ioo a b, ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b ∧
      (∀ t ∈ Ioo t₀ (t₀ + r),
        φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMinWith δ (φ t₀)) ∧
      (∀ t ∈ Ioo (t₀ - r) t₀,
        φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMaxWith δ (φ t₀)) ∧
      (φ t₀ ∉ lambdaSetWith δ → sigmaMinWith δ (φ t₀) < sigmaMaxWith δ (φ t₀)) := by
  obtain ⟨s₀, hs₀, hφs₀⟩ := hφ_nz
  have hab : a < b := hs₀.1.trans hs₀.2
  have hn2 : n = 2 → ∀ i j : Fin n, δ i = δ j := fun hn i j ↦
    eq_of_dense_isStronglyTwoPositiveWith_two hn hδ hab hG_dense hA_strong i j
  have hA2 : ∀ t ∈ Ioo a b, IsTwoPositiveWith δ (A t) :=
    isTwoPositiveWith_of_dense hA_cont hG_dense fun t ht ↦
      (isStronglyTwoPositiveWith_def δ (A t) ▸ hA_strong t ht).elim
        (fun h ↦ (isStrictPrevTwoPositiveWith_iff.mp h).1)
        (fun h ↦ (isStrictNextTwoPositiveWith_iff.mp h).1)
  have hφ_all_nz : ∀ t ∈ Ioo a b, φ t ≠ 0 := fun t ht ↦
    ne_zero_on_Ioo_of_linearODE hA_cont hφ_cont hφ_deriv hs₀ hφs₀ ht
  have hB_fin : {t ∈ Ioo a b | φ t ∉ lambdaSetWith δ}.Finite :=
    bad_set_finite_Ioo hδ hn2 hA_cont hA2 hG_open hG_dense hA_strong hφ_cont hφ_deriv hφ_all_nz
  have hanti : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Ioo a b → t₂ ∈ Ioo a b → t₁ ≤ t₂ →
      sigmaMinWith δ (φ t₂) ≤ sigmaMinWith δ (φ t₁) ∧
      sigmaMaxWith δ (φ t₂) ≤ sigmaMaxWith δ (φ t₁) := by
    intro t₁ t₂ ht₁ ht₂ hle
    rcases hle.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    · exact sigmaMinMaxWith_antitoneOn_Ioo hδ hn2 hA_cont hA2 hφ_cont hφ_deriv hφ_all_nz
        ht₁ ht₂ hlt
  refine ⟨hB_fin, hanti, fun t₀ ht₀ ↦ ?_⟩
  let B' : Set ℝ := {t ∈ Ioo a b | φ t ∉ lambdaSetWith δ} \ {t₀}
  have hB'_fin : B'.Finite := hB_fin.subset Set.sdiff_subset
  have hU_open : IsOpen (Ioo a b \ B') := isOpen_Ioo.sdiff hB'_fin.isClosed
  have ht₀_U : t₀ ∈ Ioo a b \ B' := ⟨ht₀, fun h ↦ h.2 rfl⟩
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hU_open t₀ ht₀_U
  have hIoo_ball : ∀ t ∈ Ioo (t₀ - r) (t₀ + r), t ∈ Metric.ball t₀ r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hIoo_sub : Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b := fun t ht ↦
    (hball_sub (hIoo_ball t ht)).1
  have hlam_r : ∀ t ∈ Ioo t₀ (t₀ + r), φ t ∈ lambdaSetWith δ := fun t ht ↦ by
    have hmem := hball_sub (hIoo_ball t ⟨by linarith [ht.1], ht.2⟩)
    by_contra hnot
    exact hmem.2 ⟨⟨hmem.1, hnot⟩, ht.1.ne'⟩
  have hlam_l : ∀ t ∈ Ioo (t₀ - r) t₀, φ t ∈ lambdaSetWith δ := fun t ht ↦ by
    have hmem := hball_sub (hIoo_ball t ⟨ht.1, by linarith [ht.2]⟩)
    by_contra hnot
    exact hmem.2 ⟨⟨hmem.1, hnot⟩, ht.2.ne⟩
  have hsub_r : Ioo t₀ (t₀ + r) ⊆ Ioo a b := fun t ht ↦
    hIoo_sub ⟨by linarith [ht.1], ht.2⟩
  have hsub_l : Ioo (t₀ - r) t₀ ⊆ Ioo a b := fun t ht ↦
    hIoo_sub ⟨ht.1, by linarith [ht.2]⟩
  have hconst_r : ∀ t ∈ Ioo t₀ (t₀ + r), sigmaWith δ (φ t) = sigmaMinWith δ (φ t₀) := by
    have heq_r : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo t₀ (t₀ + r) → t₂ ∈ Ioo t₀ (t₀ + r) →
        sigmaWith δ (φ t₁) = sigmaWith δ (φ t₂) :=
      fun t₁ t₂ ht₁ ht₂ ↦ locally_constant_sigmaWith_Ioo hφ_cont hsub_r hlam_r ht₁ ht₂
    have h_le : ∀ t ∈ Ioo t₀ (t₀ + r), sigmaWith δ (φ t) ≤ sigmaMinWith δ (φ t₀) := fun t ht ↦ by
      rw [← sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith (hlam_r t ht)]
      exact (hanti ht₀ (hsub_r ht) ht.1.le).1
    have h_ge : sigmaMinWith δ (φ t₀) ≤ sigmaWith δ (φ (t₀ + r / 2)) := by
      obtain ⟨r₀, hr₀, hbounds, _⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ (φ t₀)
      have hφ_cAt : ContinuousAt φ t₀ := hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)
      obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ :=
        Metric.mem_nhds_iff.mp (hφ_cAt.eventually (Metric.ball_mem_nhds (φ t₀) hr₀))
      let t_p := t₀ + min (r / 2) (δ₀ / 2)
      have ht_p_r : t_p ∈ Ioo t₀ (t₀ + r) :=
        ⟨by dsimp [t_p]; linarith [lt_min (half_pos hr) (half_pos hδ₀)],
         by dsimp [t_p]; linarith [min_le_left (r / 2) (δ₀ / 2)]⟩
      have ht_p_ball : t_p ∈ Metric.ball t₀ δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq]; dsimp [t_p]
        rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hr) (half_pos hδ₀))]
        linarith [min_le_right (r / 2) (δ₀ / 2)]
      rw [heq_r (t₀ + r / 2) t_p ⟨by linarith, by linarith⟩ ht_p_r]
      exact (hbounds (φ t_p) ⟨hδ₀_ball ht_p_ball, hlam_r t_p ht_p_r⟩).1
    intro t ht
    have hm : t₀ + r / 2 ∈ Ioo t₀ (t₀ + r) := ⟨by linarith, by linarith⟩
    exact le_antisymm (h_le t ht) ((heq_r (t₀ + r / 2) t hm ht).symm ▸ h_ge)
  have hconst_l : ∀ t ∈ Ioo (t₀ - r) t₀, sigmaWith δ (φ t) = sigmaMaxWith δ (φ t₀) := by
    have heq_l : ∀ t₁ t₂ : ℝ, t₁ ∈ Ioo (t₀ - r) t₀ → t₂ ∈ Ioo (t₀ - r) t₀ →
        sigmaWith δ (φ t₁) = sigmaWith δ (φ t₂) :=
      fun t₁ t₂ ht₁ ht₂ ↦ locally_constant_sigmaWith_Ioo hφ_cont hsub_l hlam_l ht₁ ht₂
    have h_ge : ∀ t ∈ Ioo (t₀ - r) t₀, sigmaMaxWith δ (φ t₀) ≤ sigmaWith δ (φ t) := fun t ht ↦ by
      rw [← sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith (hlam_l t ht)]
      exact (hanti (hsub_l ht) ht₀ ht.2.le).2
    have h_le : sigmaWith δ (φ (t₀ - r / 2)) ≤ sigmaMaxWith δ (φ t₀) := by
      obtain ⟨r₀, hr₀, hbounds, _⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ (φ t₀)
      have hφ_cAt : ContinuousAt φ t₀ := hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)
      obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ :=
        Metric.mem_nhds_iff.mp (hφ_cAt.eventually (Metric.ball_mem_nhds (φ t₀) hr₀))
      let t_m := t₀ - min (r / 2) (δ₀ / 2)
      have ht_m_l : t_m ∈ Ioo (t₀ - r) t₀ :=
        ⟨by dsimp [t_m]; linarith [min_le_left (r / 2) (δ₀ / 2)],
         by dsimp [t_m]; linarith [lt_min (half_pos hr) (half_pos hδ₀)]⟩
      have ht_m_ball : t_m ∈ Metric.ball t₀ δ₀ := by
        rw [Metric.mem_ball, Real.dist_eq]; dsimp [t_m]
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (lt_min (half_pos hr) (half_pos hδ₀))]
        linarith [min_le_right (r / 2) (δ₀ / 2)]
      rw [heq_l (t₀ - r / 2) t_m ⟨by linarith, by linarith⟩ ht_m_l]
      exact (hbounds (φ t_m) ⟨hδ₀_ball ht_m_ball, hlam_l t_m ht_m_l⟩).2
    intro t ht
    have hm : t₀ - r / 2 ∈ Ioo (t₀ - r) t₀ := ⟨by linarith, by linarith⟩
    exact le_antisymm ((heq_l (t₀ - r / 2) t hm ht).symm ▸ h_le) (h_ge t ht)
  refine ⟨r, hr, hIoo_sub, fun t ht ↦ ⟨hlam_r t ht, hconst_r t ht⟩,
    fun t ht ↦ ⟨hlam_l t ht, hconst_l t ht⟩, fun hnot ↦ ?_⟩
  have hle := sigmaMinWith_le_sigmaMaxWith δ (φ t₀)
  have hne : sigmaMinWith δ (φ t₀) ≠ sigmaMaxWith δ (φ t₀) := fun heq ↦
    hnot ((mem_lambdaSetWith_iff_sigmaMinWith_eq_sigmaMaxWith' hn2 hδ
      (hφ_all_nz t₀ ht₀)).mpr heq)
  exact lt_of_le_of_ne hle hne

/-- Forward monotonicity of the negative cyclic feedback Lyapunov functional on `(a, b)`: if `A`
is continuous on `(a, b)` and strongly `2`-positive (`IsStronglyTwoPositiveMatrix`) on an open
set `G` with `(a, b) ⊆ closure G`, then every nontrivial solution `φ` on `(a, b)` enters
`lambdaSet` outside finitely many times and drops strictly from `sigmaMax (φ t₀)` to
`sigmaMin (φ t₀)` across every `t₀` with `φ t₀ ∉ lambdaSet`. -/
theorem prop3_3_forward {a b : ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {G : Set ℝ}
    (hA_cont : ContinuousOn A (Ioo a b))
    (hG_open : IsOpen G) (hG_dense : Ioo a b ⊆ closure G)
    (hA_strong : ∀ t ∈ G, IsStronglyTwoPositiveMatrix (A t))
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Ioo a b))
    (hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t)
    (hφ_nz : ∃ s ∈ Ioo a b, φ s ≠ 0) :
    {t ∈ Ioo a b | φ t ∉ lambdaSet}.Finite ∧
    ∀ t₀ ∈ Ioo a b, ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b ∧
      (∀ t ∈ Ioo t₀ (t₀ + r), φ t ∈ lambdaSet ∧ sigma (φ t) = sigmaMin (φ t₀)) ∧
      (∀ t ∈ Ioo (t₀ - r) t₀, φ t ∈ lambdaSet ∧ sigma (φ t) = sigmaMax (φ t₀)) ∧
      (φ t₀ ∉ lambdaSet → sigmaMin (φ t₀) < sigmaMax (φ t₀)) := by
  have hA_strong' : ∀ t ∈ G, IsStronglyTwoPositiveWith feedbackSign (A t) :=
    fun t ht ↦ (isStronglyTwoPositiveWith_feedbackSign (A t)).mpr (hA_strong t ht)
  have hfb : ∀ i : Fin n, feedbackSign i = 1 ∨ feedbackSign i = -1 := fun i ↦ by
    by_cases hi : i.val = 0 <;> simp [feedbackSign_def, hi]
  obtain ⟨hfin, _, hdrop⟩ := prop3_3_forward_Ioo hfb hA_cont hG_open
    hG_dense hA_strong' hφ_cont hφ_deriv hφ_nz
  refine ⟨by simpa [lambdaSetWith_feedbackSign] using hfin, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨r, hr, hsub, hright, hleft, hlt⟩ := hdrop t₀ ht₀
  refine ⟨r, hr, hsub, fun t ht ↦ ?_, fun t ht ↦ ?_, fun hnot ↦ ?_⟩
  · simpa [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign, sigmaMinWith_feedbackSign] using
      hright t ht
  · simpa [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign, sigmaMaxWith_feedbackSign] using
      hleft t ht
  · simpa [lambdaSetWith_feedbackSign, sigmaMinWith_feedbackSign, sigmaMaxWith_feedbackSign] using
      hlt (by simpa [lambdaSetWith_feedbackSign] using hnot)

end Prop33Forward

end Papers.arxiv_2401_08137
