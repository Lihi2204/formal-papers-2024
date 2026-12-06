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

public import Papers.arxiv_2410_09370.Defs
public import Papers.arxiv_2410_09370.Halanay

/-!
# Positive Fractional Delay Systems: Orthant Invariance, Order Preservation, and Stability

Formalizes the qualitative comparison theory and Mittag-Leffler stability criteria for positive
time-varying linear Caputo fractional delay systems
${}^C D_{0^+}^\alpha x(t) = A(t) x(t) + B(t) x(t - q(t))$ ($t > 0$) with initial history
$x(s) = \varphi(s)$ on $[-\tau, 0]$, where $A(t)$ is Metzler and $B(t)$ is entrywise nonnegative
for every $t \ge 0$, from Section 3.1 of La Van Thinh and Hoang The Tuan, *A Generalized Fractional
Halanay Inequality and Its Applications* (`arXiv:2410.09370v1`), proved unconditionally in Lean
with standard axioms:

1. **Orthant invariance of positive fractional delay systems**: for any dimension
   $d \in \mathbb{N}$, fractional order $\alpha \in (0, 1]$, delay bound $\tau \ge 0$, and
   continuous $A, B, q$ with $A(t)$ Metzler, $B(t)$ entrywise nonnegative, and $q(t) \in [0, \tau]$,
   nonnegative initial histories $\varphi \succeq 0$ on $[-\tau, 0]$ produce globally nonnegative
   $\Phi(t, \varphi) \succeq 0$ on $[0, \infty)$ (established via $\varepsilon$-forced strictly
   positive trajectories, first-zero-crossing Caputo comparison, and $\varepsilon \downarrow 0$
   Picard perturbation convergence).
2. **Order preservation and modulus comparison**: monotonicity $\varphi \preceq \overline{\varphi}
   \implies \Phi(t, \varphi) \preceq \Phi(t, \overline{\varphi})$ on $[0, \infty)$, nonpositive
   orthant invariance, coordinatewise modulus bound $|\Phi_i(t, \varphi)| \le \Phi_i(t, |\varphi|)$,
   and $\ell^1$-norm domination $\|\Phi(t, \varphi)\|_1 \le \sum_{i=1}^d \Phi_i(t, |\varphi|)$.
3. **Coordinate-sum fractional differential inequality and subsolution decay**: for $d \ge 1$ and
   $\varphi \succeq 0$, $X(t) = \sum_{i=1}^d \Phi_i(t, \varphi)$ satisfies
   ${}^C D_{0^+}^\alpha X(t) \le \mu_1(A(t)) X(t) + \mu_1(B(t)) \sup_{s \in [t - q(t), t]} X(s)$
   where $\mu_1(M) = \max_j \sum_i M_{ij}$ is `maxColSum`; combined with modulus domination and the
   homogeneous fractional Halanay inequality, any subsolution rate $\lambda > 0$ yields the sharp
   unit-constant $\ell^1$ Mittag-Leffler estimate for arbitrary continuous $\varphi$.
4. **Mittag-Leffler stability under proportional and bounded column-sum dominance**: global
   convergence $\lim_{t \to \infty} \Phi(t, \varphi) = 0$ and sharp $\ell^1$ Mittag-Leffler bounds
   under proportional column-sum dominance (possibly unbounded $A, B$) as well as bounded damping.

## Main declarations

- `Papers.arxiv_2410_09370.delaySystemSol_nonneg`,
  `Papers.arxiv_2410_09370.delaySystemSol_nonneg_Ici`,
  `Papers.arxiv_2410_09370.isDelayFDESolution_nonneg`,
  `Papers.arxiv_2410_09370.isDelayFDESolution_nonneg_Ici`: orthant invariance of positive
  fractional delay systems.
- `Papers.arxiv_2410_09370.delaySystemSol_mono`,
  `Papers.arxiv_2410_09370.isDelayFDESolution_mono`,
  `Papers.arxiv_2410_09370.delaySystemSol_nonpos`,
  `Papers.arxiv_2410_09370.abs_delaySystemSol_le_delaySystemSol_abs`,
  `Papers.arxiv_2410_09370.l1Norm_delaySystemSol_le_sum_abs`: order preservation and coordinate
  modulus domination.
- `Papers.arxiv_2410_09370.maxColSum_nonneg`,
  `Papers.arxiv_2410_09370.continuousOn_sum_delaySystemSol`,
  `Papers.arxiv_2410_09370.caputoDifferentiableAt_sum_delaySystemSol`,
  `Papers.arxiv_2410_09370.caputoDeriv_sum_delaySystemSol_le`,
  `Papers.arxiv_2410_09370.positive_delay_system_bound_of_charFun_nonpos`: coordinate-sum
  fractional differential inequality and explicit subsolution-rate Mittag-Leffler bound.
- `Papers.arxiv_2410_09370.positive_delay_system_stability_explicit`,
  `Papers.arxiv_2410_09370.positive_delay_system_mittagLeffler_stability`: Mittag-Leffler
  stability under proportional column-sum dominance.
- `Papers.arxiv_2410_09370.bddAbove_and_sSup_add_maxColSum_le_iff`,
  `Papers.arxiv_2410_09370.positive_delay_system_stability_bounded_explicit`,
  `Papers.arxiv_2410_09370.positive_delay_system_stability_bounded`,
  `Papers.arxiv_2410_09370.positive_delay_system_stability_bounded_sSup`: Mittag-Leffler
  stability under the bounded-damping criterion.

## Source correspondence

- `Phuong-trinh-phan-thu-bao-toan-thu-tu-nghiem.tex`, Section 3.1:
  - Lemma 3.1 (`\label{Pos-system}`, lines 375–376): `delaySystemSol_nonneg`,
    `delaySystemSol_nonneg_Ici`, `isDelayFDESolution_nonneg`, `isDelayFDESolution_nonneg_Ici`.
  - Lemma 3.2 (`\label{Pro-order-pre}`, lines 377–393): `delaySystemSol_mono`,
    `isDelayFDESolution_mono`, `delaySystemSol_nonpos`,
    `abs_delaySystemSol_le_delaySystemSol_abs`, `l1Norm_delaySystemSol_le_sum_abs`.
  - Theorem 3.3 (`\label{Theorem-main}`, lines 394–472):
    `caputoDeriv_sum_delaySystemSol_le`, `positive_delay_system_bound_of_charFun_nonpos`,
    `positive_delay_system_stability_explicit`, `positive_delay_system_mittagLeffler_stability`.
  - Remark 3.4 (`\label{Remark-bounded}`, lines 475–483):
    `bddAbove_and_sSup_add_maxColSum_le_iff`, `positive_delay_system_stability_bounded_explicit`,
    `positive_delay_system_stability_bounded`, `positive_delay_system_stability_bounded_sSup`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology

namespace Papers.arxiv_2410_09370

/-! ### 1. Orthant Invariance of Positive Fractional Delay Systems -/

private lemma continuous_finset_inf' {X ι : Type*} [TopologicalSpace X] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → X → ℝ} (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun x ↦ s.inf' hs (fun j ↦ f j x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j => simpa using hf j (Finset.mem_singleton_self j)
  | cons j u hju hne ih =>
    rw [show (fun x ↦ (Finset.cons j u hju).inf' (Finset.cons_nonempty hju) (fun k ↦ f k x)) =
        fun x ↦ min (f j x) (u.inf' hne (fun k ↦ f k x)) from
      funext fun _ ↦ Finset.inf'_cons hne _]
    exact (hf j (Finset.mem_cons_self j u)).min
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

private lemma metzler_mulVec_nonneg_of_eq_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {v : Fin d → ℝ} {i₀ : Fin d} (hM : M.IsMetzler) (hv : ∀ j, 0 ≤ v j) (hv0 : v i₀ = 0) :
    0 ≤ (M *ᵥ v) i₀ := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hij : i₀ = j
  · subst hij; simp [hv0]
  · exact mul_nonneg (hM.offDiag hij) (hv j)

private lemma forcedDelaySystemSol_pos_of_eps_pos {d : ℕ} {α τ ε t : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hd_pos : 0 < d) (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ) (hε : 0 < ε)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ s ≥ 0, (A s).IsMetzler) (hB_nn : ∀ s ≥ 0, (B s).IsEntrywiseNonneg)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hφ_nn : ∀ s ∈ Icc (-τ) 0, ∀ j, 0 ≤ φ s j) :
    ∀ s ∈ Icc (-τ) t, ∀ j : Fin d,
      0 < forcedDelaySystemSol α τ A B q (fun _ _ ↦ ε) (fun u k ↦ φ u k + ε) s j := by
  let xε := forcedDelaySystemSol α τ A B q (fun _ _ ↦ ε) (fun u k ↦ φ u k + ε)
  have hφε_cont : ContinuousOn (fun u k ↦ φ u k + ε) (Icc (-τ) 0) := hφ.add continuousOn_const
  obtain ⟨hxε_cont, hxε_init, hxε_ode⟩ := isForcedDelayFDESolution_iff.mp
    (isForcedDelayFDESolution_forcedDelaySystemSol hα0 hα1 hτ hA hB hq hq_mem
      continuousOn_const hφε_cont)
  have hxε_hist_pos : ∀ s ∈ Icc (-τ) 0, ∀ j : Fin d, 0 < xε s j := fun s hs j ↦ by
    change 0 < forcedDelaySystemSol α τ A B q _ _ s j
    rw [hxε_init s hs]
    linarith [hφ_nn s hs j]
  have hxε_Icc_pos : ∀ s ∈ Icc 0 t, ∀ j : Fin d, 0 < xε s j := by
    by_contra hnot; push Not at hnot
    obtain ⟨s₀, hs₀_mem, j₀, hj₀_le⟩ := hnot
    let hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
    let m : ℝ → ℝ := fun s ↦ Finset.univ.inf' hne (fun j ↦ xε s j)
    have hxε_cont0 : ContinuousOn xε (Ici 0) := hxε_cont.mono (Ici_subset_Ici.mpr (by linarith))
    have hm_cont : ContinuousOn m (Ici 0) :=
      (continuous_finset_inf' hne fun j _ ↦ continuous_apply j).comp_continuousOn hxε_cont0
    have hm0_pos : 0 < m 0 := (Finset.lt_inf'_iff hne).mpr fun j _ ↦
      hxε_hist_pos 0 ⟨by linarith, le_rfl⟩ j
    have hms₀_nonpos : m s₀ ≤ 0 :=
      (Finset.inf'_le (fun j ↦ xε s₀ j) (Finset.mem_univ j₀)).trans hj₀_le
    let m_ext : ℝ → ℝ := fun s ↦ m (max 0 s)
    let K : Set ℝ := Icc 0 t ∩ m_ext ⁻¹' Iic 0
    have hK_closed : IsClosed K := isClosed_Icc.inter (isClosed_Iic.preimage
      (hm_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _))
    have hK_ne : K.Nonempty :=
      ⟨s₀, hs₀_mem, by simp [m_ext, max_eq_right hs₀_mem.1, hms₀_nonpos]⟩
    have hK_bdd : BddBelow K := ⟨0, fun s hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf K
    have ht₁_mem : t₁ ∈ K := hK_closed.csInf_mem hK_ne hK_bdd
    have hmt₁_le : m t₁ ≤ 0 := by
      have h := ht₁_mem.2; simp only [mem_preimage, mem_Iic, m_ext, max_eq_right ht₁_mem.1.1] at h
      exact h
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1.1 fun h0 ↦ by rw [← h0] at hmt₁_le; linarith
    have hm_pos_Ico : ∀ s ∈ Ico 0 t₁, 0 < m s := fun s hs ↦ by
      by_contra hle; push Not at hle
      have hs_K : s ∈ K :=
        ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, by simp [m_ext, max_eq_right hs.1, hle]⟩
      linarith [csInf_le hK_bdd hs_K, hs.2]
    have hmt₁_zero : m t₁ = 0 := by
      refine le_antisymm hmt₁_le ?_
      have hne_nhds : (𝓝[Ioo 0 t₁] t₁).NeBot := by
        rw [show Ioo (0 : ℝ) t₁ = Ioi 0 ∩ Iio t₁ from rfl,
          nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds ht₁_pos))]
        exact nhdsLT_neBot t₁
      exact ge_of_tendsto ((hm_cont t₁ ht₁_pos.le).mono fun s (hs : s ∈ Ioo 0 t₁) ↦ hs.1.le)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦
          (hm_pos_Ico s ⟨hs.1.le, hs.2⟩).le))
    obtain ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ xε t₁ j)
    have hxε_t₁_i₀ : xε t₁ i₀ = 0 := hi₀_eq.symm.trans hmt₁_zero
    have hxε_nn_all : ∀ s ∈ Icc (-τ) t₁, ∀ j : Fin d, 0 ≤ xε s j := fun s hs j ↦ by
      rcases le_or_gt s 0 with hs0 | hs0
      · exact (hxε_hist_pos s ⟨hs.1, hs0⟩ j).le
      · rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · exact (hm_pos_Ico s ⟨hs0.le, hlt⟩).le.trans
            (Finset.inf'_le (fun k ↦ xε s k) (Finset.mem_univ j))
        · exact hmt₁_zero.symm.le.trans (Finset.inf'_le (fun k ↦ xε t₁ k) (Finset.mem_univ j))
    have hderiv_nonpos : caputoDeriv α (fun u ↦ xε u i₀) t₁ ≤ 0 := by
      have hnn := caputoDeriv_nonneg_of_first_zero_at hα0 hα1
        (x := -(fun u ↦ xε u i₀))
        ((((continuous_apply i₀).comp_continuousOn hxε_cont0).mono Icc_subset_Ici_self).neg)
        ht₁_pos (by simp [hxε_t₁_i₀])
        (fun s hs ↦ neg_neg_of_pos <| (hm_pos_Ico s hs).trans_le
          (Finset.inf'_le (fun k ↦ xε s k) (Finset.mem_univ i₀)))
        ((vecCaputoDifferentiableAt_iff.mp (hxε_ode t₁ ht₁_pos).1 i₀).neg)
      rw [caputoDeriv_neg] at hnn
      linarith
    have hode_i₀ := congrFun (hxε_ode t₁ ht₁_pos).2 i₀
    simp only [vecCaputoDeriv_apply, Pi.add_apply] at hode_i₀
    have hA_nn : 0 ≤ ((A t₁) *ᵥ (xε t₁)) i₀ :=
      metzler_mulVec_nonneg_of_eq_zero (hA_metz t₁ ht₁_pos.le)
        (hxε_nn_all t₁ ⟨by linarith, le_rfl⟩) hxε_t₁_i₀
    have hlag_mem : t₁ - q t₁ ∈ Icc (-τ) t₁ :=
      ⟨by linarith [(hq_mem t₁ ht₁_pos.le).2], sub_le_self t₁ (hq_mem t₁ ht₁_pos.le).1⟩
    have hB_vec_nn : 0 ≤ ((B t₁) *ᵥ (xε (t₁ - q t₁))) i₀ :=
      (hB_nn t₁ ht₁_pos.le).mulVec_nonneg (hxε_nn_all (t₁ - q t₁) hlag_mem) i₀
    linarith
  intro s hs j
  rcases le_or_gt s 0 with hs0 | hs0
  · exact hxε_hist_pos s ⟨hs.1, hs0⟩ j
  · exact hxε_Icc_pos s ⟨hs0.le, hs.2⟩ j

/-- **Orthant invariance of positive fractional delay systems**: if $A(t)$ is Metzler and $B(t)$ is
entrywise nonnegative for every $t \ge 0$, then any continuous nonnegative initial history
$\varphi \succeq 0$ on $[-\tau, 0]$ yields a nonnegative solution
$\Phi(t, \varphi) \succeq 0$ for all $t \ge 0$. -/
theorem delaySystemSol_nonneg {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hφ_nn : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ s i) :
    ∀ t ≥ 0, ∀ i : Fin d, 0 ≤ delaySystemSol α τ A B q φ t i := by
  intro t ht i
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · exact Fin.elim0 i
  · have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
    have hlim : Tendsto
        (fun ε : ℝ ↦ forcedDelaySystemSol α τ A B q (fun _ _ ↦ ε) (fun s j ↦ φ s j + ε) t i)
        (𝓝[>] 0) (𝓝 (delaySystemSol α τ A B q φ t i)) :=
      (((continuous_apply i).tendsto _).comp
        (tendsto_forcedDelaySystemSol_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ t)).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (forcedDelaySystemSol_pos_of_eps_pos hd_pos hα0 hα1 hτ hε hA hB hq hq_mem
      hA_metz hB_nn hφ hφ_nn t ⟨by linarith, le_rfl⟩ i).le

/-- Nonnegativity of `delaySystemSol` across the full domain $[-\tau, \infty)$ for nonnegative
initial data $\varphi \succeq 0$. -/
theorem delaySystemSol_nonneg_Ici {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hφ_nn : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ s i) :
    ∀ t ≥ -τ, ∀ i : Fin d, 0 ≤ delaySystemSol α τ A B q φ t i := fun t ht i ↦ by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [delaySystemSol_of_mem_Icc α τ A B q φ ⟨ht, ht0⟩]
    exact hφ_nn t ⟨ht, ht0⟩ i
  · exact delaySystemSol_nonneg hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ hφ_nn t ht0.le i

/-- Nonnegativity on $[-\tau, \infty)$ for any trajectory satisfying `IsDelayFDESolution` with
nonnegative initial history $\varphi \succeq 0$. -/
theorem isDelayFDESolution_nonneg_Ici {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ x : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ_nn : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ s i)
    (hx : IsDelayFDESolution α τ A B q φ x) :
    ∀ t ≥ -τ, ∀ i : Fin d, 0 ≤ x t i := fun t ht i ↦ by
  obtain ⟨hx_cont, hx_init, _⟩ := isForcedDelayFDESolution_iff.mp (isDelayFDESolution_iff.mp hx)
  have hφ : ContinuousOn φ (Icc (-τ) 0) :=
    (hx_cont.mono Icc_subset_Ici_self).congr fun s hs ↦ (hx_init s hs).symm
  rw [eqOn_delaySystemSol_of_isDelayFDESolution hα0 hα1 hτ hA hB hq hq_mem hφ hx ht]
  exact delaySystemSol_nonneg_Ici hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ hφ_nn t ht i

/-- Nonnegativity on $[0, \infty)$ for any trajectory satisfying `IsDelayFDESolution` with
nonnegative initial history $\varphi \succeq 0$. -/
theorem isDelayFDESolution_nonneg {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ x : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ_nn : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ s i)
    (hx : IsDelayFDESolution α τ A B q φ x) :
    ∀ t ≥ 0, ∀ i : Fin d, 0 ≤ x t i := fun t ht i ↦
  isDelayFDESolution_nonneg_Ici hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ_nn hx
    t (by linarith) i

/-! ### 2. Order Preservation and Coordinate Modulus Bounds -/

private lemma continuousOn_vecAbs {d : ℕ} {s : Set ℝ} {φ : ℝ → Fin d → ℝ}
    (hφ : ContinuousOn φ s) : ContinuousOn (fun u i ↦ |φ u i|) s :=
  continuousOn_pi.mpr fun i ↦ ((continuous_apply i).comp_continuousOn hφ).abs

/-- **Order preservation of positive fractional delay systems**: if $A(t)$ is Metzler and $B(t)$ is
entrywise nonnegative for every $t \ge 0$, then $\varphi(s) \preceq \overline{\varphi}(s)$ on
$[-\tau, 0]$ implies $\Phi(t, \varphi) \preceq \Phi(t, \overline{\varphi})$ for all $t \ge 0$. -/
theorem delaySystemSol_mono {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ φBar : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hφBar : ContinuousOn φBar (Icc (-τ) 0))
    (hle : ∀ s ∈ Icc (-τ) 0, ∀ i, φ s i ≤ φBar s i) :
    ∀ t ≥ 0, ∀ i : Fin d,
      delaySystemSol α τ A B q φ t i ≤ delaySystemSol α τ A B q φBar t i := fun t ht i ↦ by
  have hnn := delaySystemSol_nonneg hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn (hφBar.sub hφ)
    (fun s hs j ↦ sub_nonneg.mpr (hle s hs j)) t ht i
  rw [delaySystemSol_sub hα0 hα1 hτ hA hB hq hq_mem hφBar hφ] at hnn
  exact sub_nonneg.mp hnn

/-- Order preservation on $[0, \infty)$ for arbitrary trajectories satisfying
`IsDelayFDESolution`. -/
theorem isDelayFDESolution_mono {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ φBar x xBar : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hle : ∀ s ∈ Icc (-τ) 0, ∀ i, φ s i ≤ φBar s i)
    (hx : IsDelayFDESolution α τ A B q φ x) (hxBar : IsDelayFDESolution α τ A B q φBar xBar) :
    ∀ t ≥ 0, ∀ i : Fin d, x t i ≤ xBar t i := fun t ht i ↦ by
  obtain ⟨hx_c, hx_i, _⟩ := isForcedDelayFDESolution_iff.mp (isDelayFDESolution_iff.mp hx)
  obtain ⟨hxB_c, hxB_i, _⟩ := isForcedDelayFDESolution_iff.mp (isDelayFDESolution_iff.mp hxBar)
  have hφ : ContinuousOn φ (Icc (-τ) 0) :=
    (hx_c.mono Icc_subset_Ici_self).congr fun s hs ↦ (hx_i s hs).symm
  have hφBar : ContinuousOn φBar (Icc (-τ) 0) :=
    (hxB_c.mono Icc_subset_Ici_self).congr fun s hs ↦ (hxB_i s hs).symm
  have htτ : -τ ≤ t := by linarith
  rw [eqOn_delaySystemSol_of_isDelayFDESolution hα0 hα1 hτ hA hB hq hq_mem hφ hx htτ,
    eqOn_delaySystemSol_of_isDelayFDESolution hα0 hα1 hτ hA hB hq hq_mem hφBar hxBar htτ]
  exact delaySystemSol_mono hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ hφBar hle t ht i

/-- Nonpositive orthant invariance: if $\varphi(s) \preceq 0$ on $[-\tau, 0]$, then
$\Phi(t, \varphi) \preceq 0$ for all $t \ge 0$. -/
theorem delaySystemSol_nonpos {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hφ_np : ∀ s ∈ Icc (-τ) 0, ∀ i, φ s i ≤ 0) :
    ∀ t ≥ 0, ∀ i : Fin d, delaySystemSol α τ A B q φ t i ≤ 0 := fun t ht i ↦ by
  have hnn := delaySystemSol_nonneg hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ.neg
    (fun s hs j ↦ neg_nonneg.mpr (hφ_np s hs j)) t ht i
  rw [delaySystemSol_neg hα0 hα1 hτ hA hB hq hq_mem hφ] at hnn
  exact neg_nonneg.mp hnn

/-- Coordinatewise modulus comparison $|\Phi_i(t, \varphi)| \le \Phi_i(t, |\varphi|)$ for all
$t \ge 0$ and arbitrary continuous initial data $\varphi$. -/
theorem abs_delaySystemSol_le_delaySystemSol_abs {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∀ t ≥ 0, ∀ i : Fin d,
      |delaySystemSol α τ A B q φ t i| ≤
        delaySystemSol α τ A B q (fun s j ↦ |φ s j|) t i := fun t ht i ↦ by
  let φAbs : ℝ → Fin d → ℝ := fun s j ↦ |φ s j|
  have hφAbs : ContinuousOn φAbs (Icc (-τ) 0) := continuousOn_vecAbs hφ
  refine abs_le.mpr ⟨?_,
    delaySystemSol_mono hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ hφAbs
      (fun s _ j ↦ le_abs_self (φ s j)) t ht i⟩
  have hlow := delaySystemSol_mono hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφAbs.neg hφ
    (fun s _ j ↦ neg_abs_le (φ s j)) t ht i
  rwa [delaySystemSol_neg hα0 hα1 hτ hA hB hq hq_mem hφAbs] at hlow

/-- $\ell^1$-norm domination $\|\Phi(t, \varphi)\|_1 \le \sum_{i=1}^d \Phi_i(t, |\varphi|)$ for
all $t \ge 0$ and arbitrary continuous initial data $\varphi$. -/
theorem l1Norm_delaySystemSol_le_sum_abs {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
      ∑ i : Fin d, delaySystemSol α τ A B q (fun s j ↦ |φ s j|) t i := fun t ht ↦ by
  rw [l1Norm_def]
  exact Finset.sum_le_sum fun i _ ↦
    abs_delaySystemSol_le_delaySystemSol_abs hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ t ht i

/-! ### 3. Coordinate-Sum Differential Inequality and Subsolution-Rate Stability -/

/-- Nonnegativity of `maxColSum` for an entrywise nonnegative $d \times d$ matrix ($d \ge 1$). -/
theorem maxColSum_nonneg {d : ℕ} [NeZero d] {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.IsEntrywiseNonneg) : 0 ≤ maxColSum B :=
  (Finset.sum_nonneg fun i _ ↦ hB.apply i 0).trans (colSum_le_maxColSum B 0)

private lemma sum_mulVec_le_maxColSum_mul_sum {d : ℕ} [NeZero d]
    (M : Matrix (Fin d) (Fin d) ℝ) {v : Fin d → ℝ} (hv : ∀ j, 0 ≤ v j) :
    (∑ i : Fin d, (M *ᵥ v) i) ≤ maxColSum M * ∑ j : Fin d, v j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (colSum_le_maxColSum M j) (hv j)

/-- Continuity on $[-\tau, \infty)$ of the coordinate sum
$X(t) = \sum_{i=1}^d \Phi_i(t, \varphi)$. -/
theorem continuousOn_sum_delaySystemSol {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ContinuousOn (fun t ↦ ∑ i : Fin d, delaySystemSol α τ A B q φ t i) (Ici (-τ)) :=
  (by fun_prop : Continuous fun v : Fin d → ℝ ↦ ∑ i : Fin d, v i).comp_continuousOn
    (continuousOn_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ)

/-- Caputo differentiability on $(0, \infty)$ of the coordinate sum
$X(t) = \sum_{i=1}^d \Phi_i(t, \varphi)$. -/
theorem caputoDifferentiableAt_sum_delaySystemSol {d : ℕ} {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    ∀ t > 0, CaputoDifferentiableAt α (fun u ↦ ∑ i : Fin d, delaySystemSol α τ A B q φ u i) t :=
  fun t ht ↦ by
    obtain ⟨hx_cont, _, hx_ode⟩ := isForcedDelayFDESolution_iff.mp
      (isDelayFDESolution_iff.mp (isDelayFDESolution_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ))
    exact (hasCaputoDerivAt_sum_vec hα1 (hx_cont.mono (Ici_subset_Ici.mpr (by linarith)))
      (hx_ode t ht).1.hasVecCaputoDerivAt).caputoDifferentiableAt

/-- **Coordinate-sum fractional differential inequality** for nonnegative initial history
$\varphi \succeq 0$ ($d \ge 1$): $X(t) = \sum_{i=1}^d \Phi_i(t, \varphi)$ satisfies
${}^C D_{0^+}^\alpha X(t) \le -(-\mu_1(A(t))) X(t) + \mu_1(B(t)) \sup_{s \in [t - q(t), t]} X(s)$
for all $t > 0$, where $\mu_1$ is `maxColSum`. -/
theorem caputoDeriv_sum_delaySystemSol_le {d : ℕ} [NeZero d] {α τ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) (hφ_nn : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φ s i) :
    ∀ t > 0,
      caputoDeriv α (fun u ↦ ∑ i : Fin d, delaySystemSol α τ A B q φ u i) t ≤
        -(-maxColSum (A t)) * (∑ i : Fin d, delaySystemSol α τ A B q φ t i) +
          maxColSum (B t) *
            sSup ((fun u ↦ ∑ i : Fin d, delaySystemSol α τ A B q φ u i) '' Icc (t - q t) t) := by
  intro t ht
  let x := delaySystemSol α τ A B q φ
  let X : ℝ → ℝ := fun u ↦ ∑ i : Fin d, x u i
  obtain ⟨hx_cont, _, hx_ode⟩ := isForcedDelayFDESolution_iff.mp
    (isDelayFDESolution_iff.mp (isDelayFDESolution_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ))
  have hsum_eq : caputoDeriv α X t =
      (∑ i : Fin d, ((A t) *ᵥ (x t)) i) + ∑ i : Fin d, ((B t) *ᵥ (x (t - q t))) i := by
    rw [caputoDeriv_sum_vec hα1 ht.le (hx_cont.mono (Ici_subset_Ici.mpr (by linarith)))
      (hx_ode t ht).1, (hx_ode t ht).2]
    simp [x, Finset.sum_add_distrib]
  have hx_nn := delaySystemSol_nonneg_Ici hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ hφ_nn
  have hA_le : (∑ i : Fin d, ((A t) *ᵥ (x t)) i) ≤ maxColSum (A t) * X t :=
    sum_mulVec_le_maxColSum_mul_sum (A t) (hx_nn t (by linarith))
  have hB_le : (∑ i : Fin d, ((B t) *ᵥ (x (t - q t))) i) ≤ maxColSum (B t) * X (t - q t) :=
    sum_mulVec_le_maxColSum_mul_sum (B t)
      (hx_nn (t - q t) (by linarith [(hq_mem t ht.le).2]))
  have hX_cont : ContinuousOn X (Ici (-τ)) :=
    continuousOn_sum_delaySystemSol hα0 hα1 hτ hA hB hq hq_mem hφ
  have hbdd : BddAbove (X '' Icc (t - q t) t) :=
    (isCompact_Icc.image_of_continuousOn
      (hX_cont.mono fun s hs ↦ mem_Ici.mpr (by linarith [hs.1, (hq_mem t ht.le).2]))).bddAbove
  have hX_lag_le : X (t - q t) ≤ sSup (X '' Icc (t - q t) t) :=
    le_csSup hbdd ⟨t - q t, ⟨le_rfl, sub_le_self t (hq_mem t ht.le).1⟩, rfl⟩
  have hB_sup : maxColSum (B t) * X (t - q t) ≤ maxColSum (B t) * sSup (X '' Icc (t - q t) t) :=
    mul_le_mul_of_nonneg_left hX_lag_le (maxColSum_nonneg (hB_nn t ht.le))
  change caputoDeriv α X t ≤
    -(-maxColSum (A t)) * X t + maxColSum (B t) * sSup (X '' Icc (t - q t) t)
  linarith

private lemma l1Norm_bound_and_tendsto_of_sum_abs {d : ℕ} {α τ lam : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 ≤ τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hlam : 0 < lam) (hφ : ContinuousOn φ (Icc (-τ) 0))
    (hsum : ∀ t ≥ 0, (∑ i : Fin d, delaySystemSol α τ A B q (fun u j ↦ |φ u j|) t i) ≤
      sSup ((fun s ↦ |l1Norm (φ s)|) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lam * t ^ α)) :
    (∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
      sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lam * t ^ α)) ∧
      Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) := by
  have habs_norm : (fun s ↦ |l1Norm (φ s)|) = fun s ↦ l1Norm (φ s) :=
    funext fun s ↦ abs_of_nonneg (l1Norm_nonneg (φ s))
  have hbnd : ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
      sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lam * t ^ α) :=
    fun t ht ↦ (l1Norm_delaySystemSol_le_sum_abs hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hφ t
      ht).trans (by simpa [habs_norm] using hsum t ht)
  refine ⟨hbnd, tendsto_zero_iff_l1Norm_tendsto_zero.mpr ?_⟩
  let M := sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0)
  have hmaj : Tendsto (fun t : ℝ ↦ M * Real.mittagLefflerOne α (-lam * t ^ α)) atTop (𝓝 0) := by
    simpa using (tendsto_mittagLefflerOne_neg_mul_rpow hα0 hα1 hlam).const_mul M
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ l1Norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono hbnd) hmaj

private lemma sum_delaySystemSol_abs_init {d : ℕ} (α τ : ℝ)
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (q : ℝ → ℝ) (φ : ℝ → Fin d → ℝ) :
    ∀ s ∈ Icc (-τ) 0,
      (∑ i : Fin d, delaySystemSol α τ A B q (fun u j ↦ |φ u j|) s i) = l1Norm (φ s) :=
  fun s hs ↦ by rw [delaySystemSol_of_mem_Icc α τ A B q _ hs, l1Norm_def]

/-- **Subsolution-rate Mittag-Leffler stability bound for positive fractional delay systems**:
for $d \ge 1$, $\alpha \in (0, 1]$, $\tau > 0$, and any $\lambda > 0$ satisfying
`halanayCharFun α (-maxColSum (A t)) (maxColSum (B t)) (q t) lam ≤ 0` for all $t \ge 0$, every
continuous initial history $\varphi$ satisfies the sharp $\ell^1$ bound
$\|\Phi(t, \varphi)\|_1 \le \big(\sup_{s \in [-\tau, 0]} \|\varphi(s)\|_1\big)
E_\alpha(-\lambda t^\alpha)$ on $[0, \infty)$ and $\lim_{t \to \infty} \Phi(t, \varphi) = 0$. -/
theorem positive_delay_system_bound_of_charFun_nonpos {d : ℕ} [NeZero d] {α τ lam : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hlam : 0 < lam)
    (hchar : ∀ t ≥ 0, halanayCharFun α (-maxColSum (A t)) (maxColSum (B t)) (q t) lam ≤ 0)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    (∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
      sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) *
        Real.mittagLefflerOne α (-lam * t ^ α)) ∧
      Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) := by
  let φAbs : ℝ → Fin d → ℝ := fun u j ↦ |φ u j|
  have hφAbs : ContinuousOn φAbs (Icc (-τ) 0) := continuousOn_vecAbs hφ
  have hφAbs_nn : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φAbs s i := fun s _ i ↦ abs_nonneg (φ s i)
  refine l1Norm_bound_and_tendsto_of_sum_abs hα0 hα1 hτ.le hA hB hq hq_mem hA_metz hB_nn
    hlam hφ (halanay_fractional_homog_of_charFun_nonpos hα0 hα1 hτ
      (continuousOn_sum_delaySystemSol hα0 hα1 hτ.le hA hB hq hq_mem hφAbs)
      (caputoDifferentiableAt_sum_delaySystemSol hα0 hα1 hτ.le hA hB hq hq_mem hφAbs)
      (fun t ht ↦ maxColSum_nonneg (hB_nn t ht)) hq_mem
      (caputoDeriv_sum_delaySystemSol_le hα0 hα1 hτ.le hA hB hq hq_mem hA_metz hB_nn hφAbs
        hφAbs_nn)
      (sum_delaySystemSol_abs_init α τ A B q φ) hlam hchar)

/-! ### 4. Mittag-Leffler Stability Under Proportional Column-Sum Dominance -/

private lemma isLUB_const_zero : IsLUB ((fun _ : ℝ ↦ (0 : ℝ)) '' Ici (0 : ℝ)) 0 := by
  rw [Set.Nonempty.image_const (nonempty_Ici (a := (0 : ℝ))) (0 : ℝ)]
  exact isLUB_singleton

/-- **Explicit-rate Mittag-Leffler stability of positive fractional delay systems** under
proportional column-sum dominance ($\max_j \sum_i a_{ij}(t) \le -a_0 < 0$ and
$(\max_j \sum_i b_{ij}(t)) / (\max_j \sum_i a_{ij}(t)) \ge -p$ with $p < 1$): the uniform Halanay
rate $\lambda^* = \mathrm{halanayUniformRate}\,\alpha\,(-\mu_1(A))\,\mu_1(B)\,q$ is strictly
positive, and for every continuous initial history $\varphi$, $\Phi(t, \varphi) \to 0$ as
$t \to \infty$ with exact unit-constant $\ell^1$ decay bound. -/
theorem positive_delay_system_stability_explicit {d : ℕ} [NeZero d] {α τ a₀ p : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (ha₀ : 0 < a₀) (hp1 : p < 1)
    (hcolA : ∀ t ≥ 0, maxColSum (A t) ≤ -a₀)
    (hcolBA : ∀ t ≥ 0, -p ≤ maxColSum (B t) / maxColSum (A t)) :
    0 < halanayUniformRate α (fun t ↦ -maxColSum (A t)) (fun t ↦ maxColSum (B t)) q ∧
      ∀ φ : ℝ → Fin d → ℝ, ContinuousOn φ (Icc (-τ) 0) →
        Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) ∧
          ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
            sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) *
              Real.mittagLefflerOne α
                (-halanayUniformRate α (fun t ↦ -maxColSum (A t))
                  (fun t ↦ maxColSum (B t)) q * t ^ α) := by
  have ha : ∀ t ≥ 0, a₀ ≤ -maxColSum (A t) := fun t ht ↦ by linarith [hcolA t ht]
  have hb : ∀ t ≥ 0, 0 ≤ maxColSum (B t) := fun t ht ↦ maxColSum_nonneg (hB_nn t ht)
  have hba : ∀ t ≥ 0, maxColSum (B t) / (-maxColSum (A t)) ≤ p := fun t ht ↦ by
    rw [div_neg]; linarith [hcolBA t ht]
  have hlam : 0 < halanayUniformRate α (fun t ↦ -maxColSum (A t)) (fun t ↦ maxColSum (B t)) q :=
    halanayUniformRate_pos_c2 hα0 hα1 ha₀ hp1 ha hb hq_mem hba
  refine ⟨hlam, fun φ hφ ↦ ?_⟩
  let φAbs : ℝ → Fin d → ℝ := fun u j ↦ |φ u j|
  have hφAbs : ContinuousOn φAbs (Icc (-τ) 0) := continuousOn_vecAbs hφ
  have hφAbs_nn : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φAbs s i := fun s _ i ↦ abs_nonneg (φ s i)
  have hc2 := (halanay_fractional_c2 (c := fun _ ↦ 0) (cStar := 0) hα0 hα1 hτ ha₀ hp1
    (continuousOn_sum_delaySystemSol hα0 hα1 hτ.le hA hB hq hq_mem hφAbs)
    (caputoDifferentiableAt_sum_delaySystemSol hα0 hα1 hτ.le hA hB hq hq_mem hφAbs)
    ha hb (fun _ _ ↦ le_rfl) hq_mem
    (fun t ht ↦ by
      simpa using caputoDeriv_sum_delaySystemSol_le hα0 hα1 hτ.le hA hB hq hq_mem hA_metz hB_nn
        hφAbs hφAbs_nn t ht)
    (sum_delaySystemSol_abs_init α τ A B q φ) isLUB_const_zero hba).2.2
  have hboth := l1Norm_bound_and_tendsto_of_sum_abs hα0 hα1 hτ.le hA hB hq hq_mem hA_metz hB_nn
    hlam hφ (fun t ht ↦ by simpa using hc2 t ht)
  exact ⟨hboth.2, hboth.1⟩

/-- **Mittag-Leffler stability of positive fractional delay systems** under proportional column-sum
dominance ($a_0 > 0$, $p \in (0, 1)$, $\max_j \sum_i a_{ij}(t) \le -a_0$, and
$(\max_j \sum_i b_{ij}(t)) / (\max_j \sum_i a_{ij}(t)) \ge -p$ on $[0, \infty)$): for any
continuous initial history $\varphi$, $\lim_{t \to \infty} \Phi(t, \varphi) = 0$ and there exists
$\lambda > 0$ such that
$\|\Phi(t, \varphi)\|_1 \le \big(\sup_{s \in [-\tau, 0]} \|\varphi(s)\|_1\big)
E_\alpha(-\lambda t^\alpha)$ for all $t \ge 0$. -/
theorem positive_delay_system_mittagLeffler_stability {d : ℕ} [NeZero d] {α τ a₀ p : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (ha₀ : 0 < a₀) (hp : p ∈ Ioo 0 1)
    (hcolA : ∀ t ≥ 0, maxColSum (A t) ≤ -a₀)
    (hcolBA : ∀ t ≥ 0, -p ≤ maxColSum (B t) / maxColSum (A t))
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) ∧
      ∃ lam > 0, ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
        sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lam * t ^ α) := by
  obtain ⟨hlam, hstab⟩ := positive_delay_system_stability_explicit hα0 hα1 hτ hA hB hq hq_mem
    hA_metz hB_nn ha₀ hp.2 hcolA hcolBA
  obtain ⟨htend, hbnd⟩ := hstab φ hφ
  exact ⟨htend, _, hlam, hbnd⟩

/-! ### 5. Bounded-Damping Criterion (`(R1)`–`(R2)`) -/

/-- Equivalence between the `BddAbove`-guarded supremum condition
$\sup_{t \ge 0} (\mu_1(A(t)) + \mu_1(B(t))) \le c$ and the pointwise upper bound
$\mu_1(A(t)) + \mu_1(B(t)) \le c$ on $[0, \infty)$. -/
theorem bddAbove_and_sSup_add_maxColSum_le_iff {d : ℕ} [NeZero d]
    (A B : ℝ → Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    (BddAbove ((fun t ↦ maxColSum (A t) + maxColSum (B t)) '' Ici 0) ∧
      sSup ((fun t ↦ maxColSum (A t) + maxColSum (B t)) '' Ici 0) ≤ c) ↔
      ∀ t ≥ 0, maxColSum (A t) + maxColSum (B t) ≤ c :=
  ⟨fun ⟨hbdd, hsup⟩ t ht ↦ (le_csSup hbdd ⟨t, ht, rfl⟩).trans hsup,
    fun h ↦ ⟨⟨c, by rintro _ ⟨t, ht, rfl⟩; exact h t ht⟩,
      csSup_le ⟨_, ⟨0, le_rfl, rfl⟩⟩ (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)⟩⟩

/-- **Explicit-rate Mittag-Leffler stability under bounded damping**: when $-\mu_1(A(t))$ is
bounded above on $[0, \infty)$ and $\mu_1(A(t)) + \mu_1(B(t)) \le -\sigma < 0$ for all $t \ge 0$,
the uniform Halanay rate $\lambda^* = \mathrm{halanayUniformRate}\,\alpha\,(-\mu_1(A))\,\mu_1(B)\,q$
is strictly positive and governs exact unit-constant $\ell^1$ Mittag-Leffler decay for every
continuous initial history $\varphi$. -/
theorem positive_delay_system_stability_bounded_explicit {d : ℕ} [NeZero d] {α τ σ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hσ : 0 < σ)
    (hR1 : BddAbove ((fun t ↦ -maxColSum (A t)) '' Ici 0))
    (hR2 : ∀ t ≥ 0, maxColSum (A t) + maxColSum (B t) ≤ -σ) :
    0 < halanayUniformRate α (fun t ↦ -maxColSum (A t)) (fun t ↦ maxColSum (B t)) q ∧
      ∀ φ : ℝ → Fin d → ℝ, ContinuousOn φ (Icc (-τ) 0) →
        Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) ∧
          ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
            sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) *
              Real.mittagLefflerOne α
                (-halanayUniformRate α (fun t ↦ -maxColSum (A t))
                  (fun t ↦ maxColSum (B t)) q * t ^ α) := by
  have hb : ∀ t ≥ 0, 0 ≤ maxColSum (B t) := fun t ht ↦ maxColSum_nonneg (hB_nn t ht)
  have hab : ∀ t ≥ 0, σ ≤ -maxColSum (A t) - maxColSum (B t) := fun t ht ↦ by linarith [hR2 t ht]
  have hlam : 0 < halanayUniformRate α (fun t ↦ -maxColSum (A t)) (fun t ↦ maxColSum (B t)) q :=
    halanayUniformRate_pos_c1 hα0 hα1 hτ.le hσ hR1 hb hq_mem hab
  refine ⟨hlam, fun φ hφ ↦ ?_⟩
  let φAbs : ℝ → Fin d → ℝ := fun u j ↦ |φ u j|
  have hφAbs : ContinuousOn φAbs (Icc (-τ) 0) := continuousOn_vecAbs hφ
  have hφAbs_nn : ∀ s ∈ Icc (-τ) 0, ∀ i, 0 ≤ φAbs s i := fun s _ i ↦ abs_nonneg (φ s i)
  have hc1 := (halanay_fractional_c1 (c := fun _ ↦ 0) (cStar := 0) hα0 hα1 hτ hσ
    (continuousOn_sum_delaySystemSol hα0 hα1 hτ.le hA hB hq hq_mem hφAbs)
    (caputoDifferentiableAt_sum_delaySystemSol hα0 hα1 hτ.le hA hB hq hq_mem hφAbs)
    hb (fun _ _ ↦ le_rfl) hq_mem
    (fun t ht ↦ by
      simpa using caputoDeriv_sum_delaySystemSol_le hα0 hα1 hτ.le hA hB hq hq_mem hA_metz hB_nn
        hφAbs hφAbs_nn t ht)
    (sum_delaySystemSol_abs_init α τ A B q φ) isLUB_const_zero hR1 hab).2.2
  have hboth := l1Norm_bound_and_tendsto_of_sum_abs hα0 hα1 hτ.le hA hB hq hq_mem hA_metz hB_nn
    hlam hφ (fun t ht ↦ by simpa using hc1 t ht)
  exact ⟨hboth.2, hboth.1⟩

/-- **Mittag-Leffler stability of positive fractional delay systems under bounded damping**: when
$-\mu_1(A(t))$ is bounded above on $[0, \infty)$ and $\mu_1(A(t)) + \mu_1(B(t)) \le -\sigma < 0$
for all $t \ge 0$, every continuous initial history $\varphi$ satisfies
$\lim_{t \to \infty} \Phi(t, \varphi) = 0$ and admits a positive Mittag-Leffler decay rate
$\lambda > 0$. -/
theorem positive_delay_system_stability_bounded {d : ℕ} [NeZero d] {α τ σ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hσ : 0 < σ)
    (hR1 : BddAbove ((fun t ↦ -maxColSum (A t)) '' Ici 0))
    (hR2 : ∀ t ≥ 0, maxColSum (A t) + maxColSum (B t) ≤ -σ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) ∧
      ∃ lam > 0, ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
        sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lam * t ^ α) := by
  obtain ⟨hlam, hstab⟩ := positive_delay_system_stability_bounded_explicit hα0 hα1 hτ hA hB hq
    hq_mem hA_metz hB_nn hσ hR1 hR2
  obtain ⟨htend, hbnd⟩ := hstab φ hφ
  exact ⟨htend, _, hlam, hbnd⟩

/-- Supremum-form bounded-damping Mittag-Leffler stability corollary with `sSup` guarded by
`BddAbove`. -/
theorem positive_delay_system_stability_bounded_sSup {d : ℕ} [NeZero d] {α τ σ : ℝ}
    {A B : ℝ → Matrix (Fin d) (Fin d) ℝ} {q : ℝ → ℝ} {φ : ℝ → Fin d → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hτ : 0 < τ)
    (hA : ContinuousOn A (Ici 0)) (hB : ContinuousOn B (Ici 0))
    (hq : ContinuousOn q (Ici 0)) (hq_mem : ∀ s ≥ 0, q s ∈ Icc 0 τ)
    (hA_metz : ∀ t ≥ 0, (A t).IsMetzler) (hB_nn : ∀ t ≥ 0, (B t).IsEntrywiseNonneg)
    (hσ : 0 < σ)
    (hR1 : BddAbove ((fun t ↦ -maxColSum (A t)) '' Ici 0))
    (hR2_bdd : BddAbove ((fun t ↦ maxColSum (A t) + maxColSum (B t)) '' Ici 0))
    (hR2_sup : sSup ((fun t ↦ maxColSum (A t) + maxColSum (B t)) '' Ici 0) ≤ -σ)
    (hφ : ContinuousOn φ (Icc (-τ) 0)) :
    Tendsto (delaySystemSol α τ A B q φ) atTop (𝓝 0) ∧
      ∃ lam > 0, ∀ t ≥ 0, l1Norm (delaySystemSol α τ A B q φ t) ≤
        sSup ((fun s ↦ l1Norm (φ s)) '' Icc (-τ) 0) * Real.mittagLefflerOne α (-lam * t ^ α) :=
  positive_delay_system_stability_bounded hα0 hα1 hτ hA hB hq hq_mem hA_metz hB_nn hσ hR1
    ((bddAbove_and_sSup_add_maxColSum_le_iff A B (-σ)).mp ⟨hR2_bdd, hR2_sup⟩) hφ

end Papers.arxiv_2410_09370
