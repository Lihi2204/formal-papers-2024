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

public import Papers.arxiv_2401_08137.LinearPropagatorSymmetries

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Monoid

/-!
# Local Monotonicity of Sign Variations Along Strongly 2-Positive Linear ODEs

This module proves the core local sign-variation drop and constancy mechanism for solutions of
linear cyclic ODEs $\dot{x} = A(t) x$ whose coefficient matrix $A(t)$ is strongly $2$-positive
(Proposition `\ref{th-monotone of NmM}`(i) $\Rightarrow$ (ii) locally at every strict time $t_0$).

## Main declarations

- `Papers.«arxiv-2401.08137».activeZeroDerivPos`: at any active zero coordinate
  $i \in I_{\delta, x}$, the linear drift satisfies $0 < \delta_i x_{i-1} (A x)_i$.
- `Papers.«arxiv-2401.08137».exists_ball_sigmaMinWith_activeZero_witness`: nearby non-vanishing
  perturbation attaining $\sigma_{\delta, m}(x)$ with positive drift-aligned signs on
  $I_{\delta, x}$.
- `Papers.«arxiv-2401.08137».antitone_sigmaMinMax_of_local`: global interval antitonicity of
  $(\sigma_{\delta,m}, \sigma_{\delta,M})$ from two-sided local constancy bounds.
- `Papers.«arxiv-2401.08137».exists_Ioo_right_mem_lambdaSetWith_of_isStrictPrevTwoPositiveWith` and
  `Papers.«arxiv-2401.08137».exists_nhds_punctured_mem_lambdaSetWith_of_isStronglyTwoPositiveWith`:
  for any strongly $2$-positive continuous matrix family at $t_0$, every nontrivial solution enters
  $\Lambda_\delta$ immediately on $(t_0, t_0 + \varepsilon)$ with value $\sigma_{\delta,m}(x(t_0))$
  and on $(t_0 - \varepsilon, t_0)$ with value $\sigma_{\delta,M}(x(t_0))$.

## Source correspondence

Formalizes the strict-locus core of Proposition `\ref{th-monotone of NmM}`
(`main.tex` L429–449, L568–728) via strong induction on the zero count `zeroCount`, bypassing the
erroneous printed `Lemma \ref{lem Ix cap Ix not nothing}` (`main.tex` L596–616) while preserving
the full mathematical theorem on all dimensions $n \ge 1$ and sign signatures $\delta \in \{±1\}^n$.

## Formalization notes

None (uses `zeroCount` directly instead of the erroneous `N_{h,q}` / Lemma 3.6 formulation; see
`Counterexamples.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology
open scoped Matrix Matrix.Norms.Operator

section ActiveZeroAndFlip

variable {n : ℕ} [NeZero n]

private noncomputable def evalMatEntry (n : ℕ) (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

private lemma evalMatEntry_apply (n : ℕ) (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    evalMatEntry n i j M = M i j := rfl

/-- At any active zero coordinate `i ∈ activeZeroSetWith δ x` and strictly subdiagonal
`2`-positive matrix `A`, the signed drift `δ i * x (cyclicPrev i) * (A.mulVec x i)` is
strictly positive. -/
theorem activeZeroDerivPos {δ : Fin n → ℝ} (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsStrictPrevTwoPositiveWith δ A)
    {x : Fin n → ℝ} {i : Fin n} (hi : i ∈ activeZeroSetWith δ x) :
    0 < δ i * x (ODE.cyclicPrev i) * (A.mulVec x i) := by
  have hi' := mem_activeZeroSetWith_iff.mp hi
  have hprev_nz : x (ODE.cyclicPrev i) ≠ 0 := hi'.1
  have hxi_z : x i = 0 := hi'.2.1
  have hact_nonneg : 0 ≤ δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) *
      x (ODE.cyclicPrev i) := hi'.2.2
  have hA2 : IsTwoPositiveWith δ A := (isStrictPrevTwoPositiveWith_iff.mp hA).1
  have hA_prev : 0 < δ i * A i (ODE.cyclicPrev i) := (isStrictPrevTwoPositiveWith_iff.mp hA).2 i
  have hA_zero := (isTwoPositiveWith_iff.mp hA2).1
  have hA_next := (isTwoPositiveWith_iff.mp hA2).2.2 i
  rcases Nat.lt_trichotomy n 2 with hn1 | hn2 | hn3
  · exfalso
    have hp_eq : ODE.cyclicPrev i = i := by
      ext; have := (ODE.cyclicPrev i).isLt; have := NeZero.pos n; omega
    exact hprev_nz (by rw [hp_eq, hxi_z])
  · have hnp : ODE.cyclicNext i = ODE.cyclicPrev i := by
      ext
      rw [ODE.cyclicNext_val, ODE.cyclicPrev_val]
      have hmod : ∀ a m : ℕ, m = 2 → a < m → (a + 1) % m = (a + m - 1) % m := by
        rintro a m rfl ha; omega
      exact hmod i.val n hn2 i.isLt
    have hsum_eq : A.mulVec x i = A i (ODE.cyclicPrev i) * x (ODE.cyclicPrev i) := by
      rw [Matrix.mulVec, dotProduct]
      have hterm : ∀ j : Fin n, j ≠ ODE.cyclicPrev i → A i j * x j = 0 := fun j hj ↦ by
        by_cases hji : j = i
        · subst hji; simp [hxi_z]
        · have hjn : j ≠ ODE.cyclicNext i := hnp.symm ▸ hj
          rw [hA_zero i j hji hj hjn, zero_mul]
      rw [Finset.sum_eq_single (ODE.cyclicPrev i) (fun j _ hj ↦ hterm j hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [hsum_eq]
    have hmul : δ i * x (ODE.cyclicPrev i) * (A i (ODE.cyclicPrev i) * x (ODE.cyclicPrev i)) =
        (δ i * A i (ODE.cyclicPrev i)) * x (ODE.cyclicPrev i) ^ 2 := by ring
    rw [hmul]
    exact mul_pos hA_prev (sq_pos_of_ne_zero hprev_nz)
  · have hne_np : ODE.cyclicNext i ≠ ODE.cyclicPrev i := cyclicNext_ne_cyclicPrev hn3 i
    have hsum_eq : A.mulVec x i =
        A i (ODE.cyclicPrev i) * x (ODE.cyclicPrev i) +
          A i (ODE.cyclicNext i) * x (ODE.cyclicNext i) := by
      rw [Matrix.mulVec, dotProduct]
      let S : Finset (Fin n) := {ODE.cyclicPrev i, ODE.cyclicNext i}
      have hzero_out : ∀ j ∈ Finset.univ, j ∉ S → A i j * x j = 0 := fun j _ hjS ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hjS
        by_cases hji : j = i
        · subst hji; simp [hxi_z]
        · rw [hA_zero i j hji hjS.1 hjS.2, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) hzero_out,
        Finset.sum_pair hne_np.symm]
    rw [hsum_eq]
    have hsq_n : δ (ODE.cyclicNext i) * δ (ODE.cyclicNext i) = 1 := by
      rcases hδ (ODE.cyclicNext i) with h | h <;> simp [h]
    have hterm1 : 0 < (δ i * A i (ODE.cyclicPrev i)) * x (ODE.cyclicPrev i) ^ 2 :=
      mul_pos hA_prev (sq_pos_of_ne_zero hprev_nz)
    have hterm2 : 0 ≤ (δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) *
        (δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) :=
      mul_nonneg hA_next hact_nonneg
    have hrew : δ i * x (ODE.cyclicPrev i) *
        (A i (ODE.cyclicPrev i) * x (ODE.cyclicPrev i) +
          A i (ODE.cyclicNext i) * x (ODE.cyclicNext i)) =
        (δ i * A i (ODE.cyclicPrev i)) * x (ODE.cyclicPrev i) ^ 2 +
        (δ (ODE.cyclicNext i) * A i (ODE.cyclicNext i)) *
          (δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by
      calc _ = (δ i * A i (ODE.cyclicPrev i)) * x (ODE.cyclicPrev i) ^ 2 +
            1 * (A i (ODE.cyclicNext i) * δ i * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by
              ring
        _ = (δ i * A i (ODE.cyclicPrev i)) * x (ODE.cyclicPrev i) ^ 2 +
            (δ (ODE.cyclicNext i) * δ (ODE.cyclicNext i)) *
              (A i (ODE.cyclicNext i) * δ i * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i)) := by
              rw [hsq_n]
        _ = _ := by ring
    rw [hrew]
    linarith

/-- Strict zero-count decrease when every nonzero coordinate of `x` stays strictly nonzero of
the same sign and every active zero coordinate of `x` becomes nonzero. -/
theorem zeroCount_lt_of_sign_agree_activeZero {δ : Fin n → ℝ} {x y : Fin n → ℝ}
    (hx : x ≠ 0) (hx_not : x ∉ lambdaSetWith δ)
    (hagree : ∀ j : Fin n, x j ≠ 0 → 0 < x j * y j)
    (hact : ∀ i ∈ activeZeroSetWith δ x, 0 < δ i * x (ODE.cyclicPrev i) * y i) :
    zeroCount y < zeroCount x := by
  classical
  rw [zeroCount_def, zeroCount_def]
  obtain ⟨i₀, hi₀⟩ := activeZeroSetWith_nonempty_of_ne_zero_notMem_lambdaSetWith hx hx_not
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hxj
    have hp := hagree j hxj
    rw [hj, mul_zero] at hp
    exact lt_irrefl _ hp
  · have hi₀_z : x i₀ = 0 := (mem_activeZeroSetWith_iff.mp hi₀).2.1
    have hi₀_mem : i₀ ∈ Finset.univ.filter fun j : Fin n ↦ y j = 0 := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_z⟩
    have hyi₀ : y i₀ = 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hp := hact i₀ hi₀
    rw [hyi₀, mul_zero] at hp
    exact lt_irrefl _ hp

/-- Coordinate persistence and strict active-zero exit for a solution `φ` of
`φ'(t) = A(t) φ(t)` near `t₀`. -/
theorem exists_Ioc_activeZeroSetWith_pos {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {c d : ℝ}
    (hA_cont : ContinuousOn A (Icc c d))
    (hA : ∀ t ∈ Icc c d, IsStrictPrevTwoPositiveWith δ (A t))
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Icc c d))
    (hφ_deriv : ∀ t ∈ Ioo c d, HasDerivAt φ ((A t).mulVec (φ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo c d) (hφ₀ : φ t₀ ≠ 0) :
    ∃ r > 0, Ioc t₀ (t₀ + r) ⊆ Ioo c d ∧
      ∀ t ∈ Ioc t₀ (t₀ + r),
        φ t ≠ 0 ∧
        (∀ j : Fin n, φ t₀ j ≠ 0 → 0 < φ t₀ j * φ t j) ∧
        (∀ i ∈ activeZeroSetWith δ (φ t₀), 0 < δ i * φ t₀ (ODE.cyclicPrev i) * φ t i) := by
  have hIoo_nhds : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo c d := isOpen_Ioo.mem_nhds ht₀
  have hφ_cAt : ContinuousAt φ t₀ :=
    (hφ_cont.continuousWithinAt (Ioo_subset_Icc_self ht₀)).continuousAt
      (Filter.mem_of_superset hIoo_nhds Ioo_subset_Icc_self)
  have hA_cAt : ContinuousAt A t₀ :=
    (hA_cont.continuousWithinAt (Ioo_subset_Icc_self ht₀)).continuousAt
      (Filter.mem_of_superset hIoo_nhds Ioo_subset_Icc_self)
  have hev_nz : ∀ᶠ t in 𝓝 t₀, ∀ j : Fin n, φ t₀ j ≠ 0 → 0 < φ t₀ j * φ t j := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : φ t₀ j = 0
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd hj h
    · have hcont_j : ContinuousAt (fun t : ℝ ↦ φ t₀ j * φ t j) t₀ :=
        continuousAt_const.mul ((continuous_apply j).continuousAt.comp hφ_cAt)
      have hpos : 0 < φ t₀ j * φ t₀ j := mul_self_pos.mpr hj
      exact (hcont_j.eventually (isOpen_Ioi.mem_nhds hpos)).mono fun t ht _ ↦ ht
  have hev_act : ∀ᶠ t in 𝓝 t₀, ∀ i ∈ activeZeroSetWith δ (φ t₀),
      0 < δ i * φ t₀ (ODE.cyclicPrev i) * ((A t).mulVec (φ t) i) := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : i ∈ activeZeroSetWith δ (φ t₀)
    · have hcont_mv : ContinuousAt (fun t : ℝ ↦ (A t).mulVec (φ t) i) t₀ := by
        simp only [Matrix.mulVec, dotProduct]
        refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
        have hAk : ContinuousAt (fun t : ℝ ↦ A t i k) t₀ :=
          (evalMatEntry n i k).continuous.continuousAt.comp hA_cAt
        have hφk : ContinuousAt (fun t : ℝ ↦ φ t k) t₀ :=
          (continuous_apply k).continuousAt.comp hφ_cAt
        exact hAk.mul hφk
      have hcont_g : ContinuousAt
          (fun t : ℝ ↦ δ i * φ t₀ (ODE.cyclicPrev i) * ((A t).mulVec (φ t) i)) t₀ :=
        continuousAt_const.mul hcont_mv
      have hpos := activeZeroDerivPos hδ (hA t₀ (Ioo_subset_Icc_self ht₀)) hi
      exact (hcont_g.eventually (isOpen_Ioi.mem_nhds hpos)).mono fun t ht _ ↦ ht
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hi
  have hcomb : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo c d ∧
      (∀ j : Fin n, φ t₀ j ≠ 0 → 0 < φ t₀ j * φ t j) ∧
      (∀ i ∈ activeZeroSetWith δ (φ t₀),
        0 < δ i * φ t₀ (ODE.cyclicPrev i) * ((A t).mulVec (φ t) i)) :=
    hIoo_nhds.and (hev_nz.and hev_act)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp hcomb
  let r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hsub_ball : Icc t₀ (t₀ + r) ⊆ Metric.ball t₀ r₀ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have ht2 : t ≤ t₀ + r := ht.2
    dsimp [r] at ht2
    linarith
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hφ₀
  change φ t₀ j₀ ≠ 0 at hj₀
  refine ⟨r, hr, fun t ht ↦ (hball (hsub_ball ⟨ht.1.le, ht.2⟩)).1, fun t ht ↦ ?_⟩
  have ht_ball : t ∈ Metric.ball t₀ r₀ := hsub_ball ⟨ht.1.le, ht.2⟩
  have hnz_t : ∀ j : Fin n, φ t₀ j ≠ 0 → 0 < φ t₀ j * φ t j := (hball ht_ball).2.1
  have hφ_ne : φ t ≠ 0 := by
    intro h0
    have hp := hnz_t j₀ hj₀
    rw [h0, Pi.zero_apply, mul_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨hφ_ne, hnz_t, fun i hi ↦ ?_⟩
  let g : ℝ → ℝ := fun τ ↦ δ i * φ t₀ (ODE.cyclicPrev i) * φ τ i
  let g' : ℝ → ℝ := fun τ ↦ δ i * φ t₀ (ODE.cyclicPrev i) * ((A τ).mulVec (φ τ) i)
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    continuousOn_const.mul ((continuous_apply i).comp_continuousOn
      (hφ_cont.mono fun s hs ↦ Ioo_subset_Icc_self (hball (hsub_ball ⟨hs.1, hs.2.trans ht.2⟩)).1))
  have hg_deriv : ∀ τ ∈ Ioo t₀ t, HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
    have hτ_Ioo : τ ∈ Ioo c d :=
      (hball (hsub_ball ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)).1
    exact ((hasDerivAt_pi.mp (hφ_deriv τ hτ_Ioo)) i).const_mul _
  obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope g g' ht.1 hg_cont hg_deriv
  have hs_ball : s ∈ Metric.ball t₀ r₀ := hsub_ball ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hg'_pos : 0 < g' s := (hball hs_ball).2.2 i hi
  have hg0 : g t₀ = 0 := by
    dsimp [g]
    rw [(mem_activeZeroSetWith_iff.mp hi).2.1, mul_zero]
  rw [hg0, sub_zero] at hs_eq
  have hdiv_pos : 0 < g t / (t - t₀) := hs_eq ▸ hg'_pos
  have hsub_pos : 0 < t - t₀ := sub_pos.mpr ht.1
  exact (div_pos_iff_of_pos_right hsub_pos).mp hdiv_pos

private lemma sigmaWith_flip_le (hn2 : 2 ≤ n) {δ : Fin n → ℝ}
    {x z : Fin n → ℝ} (hz_O : z ∈ nonZeroSet)
    (hz_pres : PreservesNonzeroSigns x z) (F : Finset (Fin n))
    (hF : ∀ k ∈ F, k ∈ activeZeroSetWith δ x ∧ δ k * x (ODE.cyclicPrev k) * z k < 0) :
    ∀ S : Finset (Fin n), S ⊆ F →
      let u : Fin n → ℝ := fun j ↦ if j ∈ S then -z j else z j
      u ∈ nonZeroSet ∧ PreservesNonzeroSigns x u ∧ sigmaWith δ u ≤ sigmaWith δ z := by
  classical
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _
    refine ⟨hz_O, hz_pres, ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte, le_rfl]
  | insert k S' hk_not ih =>
    intro hsub
    have hS'_sub : S' ⊆ F := fun j hj ↦ hsub (Finset.mem_insert_of_mem hj)
    obtain ⟨hu_O, hu_pres, hu_sig⟩ := ih hS'_sub
    have hkF : k ∈ F := hsub (Finset.mem_insert_self k S')
    obtain ⟨hk_act, hk_neg⟩ := hF k hkF
    let u : Fin n → ℝ := fun j ↦ if j ∈ S' then -z j else z j
    let u' : Fin n → ℝ := fun j ↦ if j ∈ insert k S' then -z j else z j
    change u' ∈ nonZeroSet ∧ PreservesNonzeroSigns x u' ∧ sigmaWith δ u' ≤ sigmaWith δ z
    have hu'_eq : ∀ j : Fin n, u' j = if j = k then -u j else u j := fun j ↦ by
      dsimp [u, u']
      by_cases hjk : j = k
      · subst hjk
        simp [hk_not]
      · simp [Finset.mem_insert, hjk]
    have hu'_O : u' ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
      rw [hu'_eq]
      split_ifs with hjk
      · subst hjk
        exact neg_ne_zero.mpr (mem_nonZeroSet_iff.mp hu_O j)
      · exact mem_nonZeroSet_iff.mp hu_O j
    have hu'_pres : PreservesNonzeroSigns x u' := preservesNonzeroSigns_iff.mpr fun j hj ↦ by
      have hjk : j ≠ k := fun h ↦ hj (h ▸ (mem_activeZeroSetWith_iff.mp hk_act).2.1)
      rw [hu'_eq, ite_eq_right_iff.mpr fun h ↦ absurd h hjk]
      exact hu_pres.apply hj
    refine ⟨hu'_O, hu'_pres, le_trans ?_ hu_sig⟩
    let ind (w : Fin n → ℝ) (j : Fin n) : ℕ :=
      if δ j * w j * w (ODE.cyclicPrev j) < 0 then 1 else 0
    have hsum_eq : ∀ w : Fin n → ℝ, w ∈ nonZeroSet →
        sigmaWith δ w = ∑ j : Fin n, ind w j := fun w hw ↦ by
      rw [sigmaWith_def]
      have hz0 : Finset.univ.filter (fun j : Fin n ↦ w j = 0) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ mem_nonZeroSet_iff.mp hw j
      rw [hz0, Finset.card_empty, add_zero, Finset.card_filter]
    rw [hsum_eq u' hu'_O, hsum_eq u hu_O]
    have hne_pk : ODE.cyclicPrev k ≠ k := cyclicPrev_ne_self hn2 k
    have hne_nk : ODE.cyclicNext k ≠ k := cyclicNext_ne_self hn2 k
    have huk : u k = z k := by dsimp [u]; simp [hk_not]
    have hk_prod_neg : δ k * u k * u (ODE.cyclicPrev k) < 0 := by
      have hpx := (mem_activeZeroSetWith_iff.mp hk_act).1
      have hpos_p : 0 < x (ODE.cyclicPrev k) * u (ODE.cyclicPrev k) := hu_pres.apply hpx
      have hmul : x (ODE.cyclicPrev k) ^ 2 * (δ k * u k * u (ODE.cyclicPrev k)) =
          (δ k * x (ODE.cyclicPrev k) * z k) * (x (ODE.cyclicPrev k) * u (ODE.cyclicPrev k)) := by
        rw [huk]; ring
      have hrhs : (δ k * x (ODE.cyclicPrev k) * z k) *
          (x (ODE.cyclicPrev k) * u (ODE.cyclicPrev k)) < 0 :=
        mul_neg_of_neg_of_pos hk_neg hpos_p
      rw [← hmul] at hrhs
      exact (mul_neg_iff.mp hrhs).elim (fun h ↦ h.2)
        (fun h ↦ absurd h.1 (sq_pos_of_ne_zero hpx).not_gt)
    have ht_u_k : ind u k = 1 := by simp [ind, hk_prod_neg]
    have ht_u'_k : ind u' k = 0 := by
      have hu'k : u' k = -u k := by rw [hu'_eq]; simp
      have hu'pk : u' (ODE.cyclicPrev k) = u (ODE.cyclicPrev k) := by
        rw [hu'_eq]; simp [hne_pk]
      have hpos' : ¬ δ k * u' k * u' (ODE.cyclicPrev k) < 0 := by
        rw [hu'k, hu'pk]; linarith
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hpos'
    have hpair_le : ind u' k + ind u' (ODE.cyclicNext k) ≤
        ind u k + ind u (ODE.cyclicNext k) := by
      rw [ht_u'_k, ht_u_k]
      have hle1 : ind u' (ODE.cyclicNext k) ≤ 1 := by
        dsimp [ind]; split_ifs <;> omega
      omega
    let P : Finset (Fin n) := {k, ODE.cyclicNext k}
    have hsum_P : ∀ w : Fin n → ℝ,
        ∑ j : Fin n, ind w j = (ind w k + ind w (ODE.cyclicNext k)) +
          ∑ j ∈ Finset.univ \ P, ind w j := fun w ↦ by
      rw [← Finset.sum_sdiff (Finset.subset_univ P),
        Finset.sum_pair hne_nk.symm]; ring
    have hrest : ∑ j ∈ Finset.univ \ P, ind u' j = ∑ j ∈ Finset.univ \ P, ind u j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_sdiff] at hj
      have hjk : j ≠ k := fun h ↦ hj.2 (by simp [P, h])
      have hjnk : j ≠ ODE.cyclicNext k := fun h ↦ hj.2 (by simp [P, h])
      have hjpk : ODE.cyclicPrev j ≠ k := fun h ↦ hjnk <| by
        have := congrArg ODE.cyclicNext h
        rwa [ODE.cyclicNext_cyclicPrev] at this
      have huj : u' j = u j := by rw [hu'_eq]; simp [hjk]
      have hupj : u' (ODE.cyclicPrev j) = u (ODE.cyclicPrev j) := by rw [hu'_eq]; simp [hjpk]
      simp only [ind, huj, hupj]
    rw [hsum_P u', hsum_P u, hrest]
    omega

/-- Nearby non-vanishing perturbation attaining `sigmaMinWith δ x` with strictly positive
drift-aligned signs on all active zero coordinates `i ∈ activeZeroSetWith δ x`. -/
theorem exists_ball_sigmaMinWith_activeZero_witness {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (x : Fin n → ℝ)
    {r : ℝ} (hr : 0 < r) :
    ∃ z' ∈ Metric.ball x r ∩ nonZeroSet,
      sigmaWith δ z' = sigmaMinWith δ x ∧
      ∀ i ∈ activeZeroSetWith δ x, 0 < δ i * x (ODE.cyclicPrev i) * z' i := by
  classical
  have hδne : ∀ i : Fin n, δ i ≠ 0 := fun i ↦ by rcases hδ i with h | h <;> norm_num [h]
  obtain ⟨r_p, hr_p, hpres_ball⟩ := exists_ball_preservesNonzeroSigns x
  let r₀ := min r r_p
  have hr₀ : 0 < r₀ := lt_min hr hr_p
  obtain ⟨_, _, _, hatt⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ x
  obtain ⟨y, ⟨hy_b, hy_lam⟩, hy_eq⟩ := (hatt (r₀ / 2) (half_pos hr₀)).1
  let d := r₀ / 2 - dist y x
  have hd : 0 < d := sub_pos.mpr (Metric.mem_ball.mp hy_b)
  let ε := d / 2
  have hε : 0 < ε := half_pos hd
  let z := perturbToO y ε
  have hz_O : z ∈ nonZeroSet := mem_nonZeroSet_perturbToO y hε.ne'
  have hz_dist : dist z x < r₀ := by
    have hzy : dist z y ≤ ε := by
      rw [dist_pi_le_iff hε.le]; intro j
      rw [Real.dist_eq]
      change |perturbToO y ε j - y j| ≤ ε
      rw [perturbToO_apply]
      split_ifs with h
      · rw [h, sub_zero, abs_of_pos hε]
      · rw [sub_self, abs_zero]; exact hε.le
    have htri := dist_triangle z y x
    have hy_lt : dist y x < r₀ / 2 := Metric.mem_ball.mp hy_b
    dsimp [ε, d] at hzy
    linarith
  have hz_ball : z ∈ Metric.ball x r :=
    Metric.ball_subset_ball (min_le_left _ _) (Metric.mem_ball.mpr hz_dist)
  have hz_pres : PreservesNonzeroSigns x z :=
    hpres_ball z (Metric.ball_subset_ball (min_le_right _ _) (Metric.mem_ball.mpr hz_dist))
  have hz_sig : sigmaWith δ z = sigmaMinWith δ x := by
    rw [sigmaWith_perturbToO_eq hy_lam hε.ne', hy_eq]
  by_cases hn1 : n < 2
  · refine ⟨z, ⟨hz_ball, hz_O⟩, hz_sig, fun i hi ↦ ?_⟩
    exfalso
    have hp_eq : ODE.cyclicPrev i = i := by
      ext; have := (ODE.cyclicPrev i).isLt; have := NeZero.pos n; omega
    exact (mem_activeZeroSetWith_iff.mp hi).1
      (by rw [hp_eq, (mem_activeZeroSetWith_iff.mp hi).2.1])
  · let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      i ∈ activeZeroSetWith δ x ∧ δ i * x (ODE.cyclicPrev i) * z i < 0
    have hF : ∀ k ∈ F, k ∈ activeZeroSetWith δ x ∧ δ k * x (ODE.cyclicPrev k) * z k < 0 :=
      fun k hk ↦ (Finset.mem_filter.mp hk).2
    obtain ⟨hz'_O, hz'_pres, hz'_le⟩ :=
      sigmaWith_flip_le (by omega) hz_O hz_pres F hF F Subset.rfl
    let z' : Fin n → ℝ := fun j ↦ if j ∈ F then -z j else z j
    have hz'_dist : dist z' x = dist z x := by
      refine le_antisymm ((dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_)
        ((dist_pi_le_iff dist_nonneg).mpr fun j ↦ ?_)
      · dsimp [z']; split_ifs with h
        · have hxj : x j = 0 := (mem_activeZeroSetWith_iff.mp (hF j h).1).2.1
          rw [Real.dist_eq, hxj, sub_zero, abs_neg, ← sub_zero (z j), ← hxj, ← Real.dist_eq]
          exact dist_le_pi_dist z x j
        · exact dist_le_pi_dist z x j
      · have h2 : |z j - x j| = |z' j - x j| := by
          dsimp [z']; split_ifs with h
          · have hxj : x j = 0 := (mem_activeZeroSetWith_iff.mp (hF j h).1).2.1
            rw [hxj, sub_zero, sub_zero, abs_neg]
          · rfl
        rw [Real.dist_eq, h2, ← Real.dist_eq]
        exact dist_le_pi_dist z' x j
    have hz'_ball : z' ∈ Metric.ball x r := by
      rw [Metric.mem_ball, hz'_dist]
      exact Metric.mem_ball.mp hz_ball
    have hz'_ge : sigmaMinWith δ x ≤ sigmaWith δ z' :=
      sigmaMinWith_le_sigmaWith_of_preservesNonzeroSigns hz'_O hz'_pres
    have hz'_sig : sigmaWith δ z' = sigmaMinWith δ x := le_antisymm (hz_sig ▸ hz'_le) hz'_ge
    refine ⟨z', ⟨hz'_ball, hz'_O⟩, hz'_sig, fun i hi ↦ ?_⟩
    have hne0 : δ i * x (ODE.cyclicPrev i) * z i ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hδne i) (mem_activeZeroSetWith_iff.mp hi).1)
        (mem_nonZeroSet_iff.mp hz_O i)
    dsimp [z']
    by_cases hiF : i ∈ F
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiF h]
      linarith [(hF i hiF).2]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiF]
      have hge : 0 ≤ δ i * x (ODE.cyclicPrev i) * z i := by
        by_contra hlt
        exact hiF (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi, not_le.mp hlt⟩)
      exact lt_of_le_of_ne hge hne0.symm

end ActiveZeroAndFlip

section GlobalIntervalTools

/-- Global interval antitonicity from two-sided local constancy bounds: if `f_min ≤ f_max` on
`(u, v)`, to the immediate left of any `s ∈ (u, v)` both equal `f_max s`, and to the immediate
right of `s` both equal `f_min s`, then `f_max t₂ ≤ f_min t₁` for all `t₁ < t₂` in `(u, v)`. -/
theorem antitone_sigmaMinMax_of_local {u v : ℝ} {f_min f_max : ℝ → ℕ}
    (hle : ∀ t ∈ Ioo u v, f_min t ≤ f_max t)
    (hloc : ∀ s ∈ Ioo u v, ∃ r > 0,
      (∀ t ∈ Ioo (s - r) s ∩ Ioo u v, f_max t = f_max s) ∧
      (∀ t ∈ Ioo s (s + r) ∩ Ioo u v, f_max t = f_min s)) :
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Ioo u v → t₂ ∈ Ioo u v → t₁ < t₂ → f_max t₂ ≤ f_min t₁ := by
  intro t₁ t₂ ht₁ ht₂ hlt
  let S : Set ℝ := {t ∈ Ioc t₁ t₂ | f_max t ≤ f_min t₁}
  have hS_bdd : BddAbove S := ⟨t₂, fun _ h ↦ h.1.2⟩
  obtain ⟨r₁, hr₁, _, hright₁⟩ := hloc t₁ ht₁
  have hS_ne : S.Nonempty := by
    let t_star := min t₂ (t₁ + r₁ / 2)
    have ht_star_gt : t₁ < t_star := lt_min hlt (by linarith)
    have ht_star_le : t_star ≤ t₂ := min_le_left _ _
    have ht_star_Ioo : t_star ∈ Ioo u v := ⟨ht₁.1.trans ht_star_gt, ht_star_le.trans_lt ht₂.2⟩
    have ht_star_r : t_star ∈ Ioo t₁ (t₁ + r₁) :=
      ⟨ht_star_gt, (min_le_right _ _).trans_lt (by linarith)⟩
    exact ⟨t_star, ⟨⟨ht_star_gt, ht_star_le⟩, (hright₁ t_star ⟨ht_star_r, ht_star_Ioo⟩).le⟩⟩
  let u_sup := sSup S
  have hu_gt : t₁ < u_sup := by
    obtain ⟨t_star, ht_star⟩ := hS_ne
    exact lt_of_lt_of_le ht_star.1.1 (le_csSup hS_bdd ht_star)
  have hu_le : u_sup ≤ t₂ := csSup_le hS_ne fun _ h ↦ h.1.2
  have hu_Ioo : u_sup ∈ Ioo u v := ⟨ht₁.1.trans hu_gt, hu_le.trans_lt ht₂.2⟩
  obtain ⟨ru, hru, hleft_u, hright_u⟩ := hloc u_sup hu_Ioo
  have hmax_u : f_max u_sup ≤ f_min t₁ := by
    by_cases hu_mem : u_sup ∈ S
    · exact hu_mem.2
    · obtain ⟨s, hs_S, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self u_sup hru)
      have hs_lt : s < u_sup :=
        lt_of_le_of_ne (le_csSup hS_bdd hs_S) fun heq ↦ hu_mem (heq ▸ hs_S)
      have hs_Ioo : s ∈ Ioo u v := ⟨ht₁.1.trans hs_S.1.1, hs_S.1.2.trans_lt ht₂.2⟩
      have heq_s := hleft_u s ⟨⟨hs_gt, hs_lt⟩, hs_Ioo⟩
      exact heq_s ▸ hs_S.2
  have hu_eq : u_sup = t₂ := by
    by_contra hne
    have hu_lt : u_sup < t₂ := lt_of_le_of_ne hu_le hne
    let t_next := min t₂ (u_sup + ru / 2)
    have hnext_gt : u_sup < t_next := lt_min hu_lt (by linarith)
    have hnext_le : t_next ≤ t₂ := min_le_left _ _
    have hnext_Ioo : t_next ∈ Ioo u v :=
      ⟨hu_Ioo.1.trans hnext_gt, hnext_le.trans_lt ht₂.2⟩
    have hnext_r : t_next ∈ Ioo u_sup (u_sup + ru) :=
      ⟨hnext_gt, (min_le_right _ _).trans_lt (by linarith)⟩
    have hnext_S : t_next ∈ S := by
      refine ⟨⟨hu_gt.trans hnext_gt, hnext_le⟩, ?_⟩
      rw [hright_u t_next ⟨hnext_r, hnext_Ioo⟩]
      exact (hle u_sup hu_Ioo).trans hmax_u
    exact absurd (le_csSup hS_bdd hnext_S) hnext_gt.not_ge
  exact hu_eq ▸ hmax_u

/-- A locally constant `ℕ`-valued function on an open interval `Ioo a b` is globally constant on
`Ioo a b`. -/
theorem constant_on_Ioo_of_locally_constant {a b : ℝ} {g : ℝ → ℕ}
    (hloc : ∀ s ∈ Ioo a b, ∃ r > 0, ∀ t ∈ Ioo (s - r) (s + r) ∩ Ioo a b, g t = g s) :
    ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Ioo a b → t₂ ∈ Ioo a b → g t₁ = g t₂ := by
  suffices hmono : ∀ ⦃u v : ℝ⦄, u ∈ Ioo a b → v ∈ Ioo a b → u < v → g u = g v by
    intro t₁ t₂ ht₁ ht₂
    rcases lt_trichotomy t₁ t₂ with h | rfl | h
    · exact hmono ht₁ ht₂ h
    · rfl
    · exact (hmono ht₂ ht₁ h).symm
  intro t₁ t₂ ht₁ ht₂ hlt
  let S : Set ℝ := {t ∈ Icc t₁ t₂ | g t = g t₁}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨left_mem_Icc.mpr hlt.le, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨t₂, fun _ h ↦ h.1.2⟩
  let u := sSup S
  have hu_ge : t₁ ≤ u := le_csSup hS_bdd ⟨left_mem_Icc.mpr hlt.le, rfl⟩
  have hu_le : u ≤ t₂ := csSup_le hS_ne fun _ h ↦ h.1.2
  have hu_Ioo : u ∈ Ioo a b := ⟨ht₁.1.trans_le hu_ge, hu_le.trans_lt ht₂.2⟩
  obtain ⟨ru, hru, hru_eq⟩ := hloc u hu_Ioo
  have hgu : g u = g t₁ := by
    by_cases hu_mem : u ∈ S
    · exact hu_mem.2
    · obtain ⟨s, hs_S, hs_gt⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self u hru)
      have hs_lt : s < u := lt_of_le_of_ne (le_csSup hS_bdd hs_S) fun heq ↦ hu_mem (heq ▸ hs_S)
      have hs_Ioo : s ∈ Ioo a b := ⟨ht₁.1.trans_le hs_S.1.1, hs_S.1.2.trans_lt ht₂.2⟩
      exact (hru_eq s ⟨⟨hs_gt, hs_lt.trans (lt_add_of_pos_right u hru)⟩, hs_Ioo⟩).symm.trans
        hs_S.2
  have hu_eq : u = t₂ := by
    by_contra hne
    have hu_lt : u < t₂ := lt_of_le_of_ne hu_le hne
    let t_next := min t₂ (u + ru / 2)
    have hnext_gt : u < t_next := lt_min hu_lt (by linarith)
    have hnext_le : t_next ≤ t₂ := min_le_left _ _
    have hnext_Ioo : t_next ∈ Ioo a b := ⟨hu_Ioo.1.trans hnext_gt, hnext_le.trans_lt ht₂.2⟩
    have hnext_mem : t_next ∈ Ioo (u - ru) (u + ru) :=
      ⟨by linarith, (min_le_right _ _).trans_lt (by linarith)⟩
    have hnext_S : t_next ∈ S := ⟨⟨hu_ge.trans hnext_gt.le, hnext_le⟩,
      (hru_eq t_next ⟨hnext_mem, hnext_Ioo⟩).trans hgu⟩
    exact absurd (le_csSup hS_bdd hnext_S) hnext_gt.not_ge
  exact (hu_eq ▸ hgu).symm

end GlobalIntervalTools

section LocalStronglyTwoPositive

variable {n : ℕ} [NeZero n]

private lemma locally_constant_sigmaWith_at {δ : Fin n → ℝ}
    {φ : ℝ → Fin n → ℝ} {c d s : ℝ} (hs : s ∈ Ioo c d)
    (hφ_cont : ContinuousOn φ (Icc c d)) (hφ_lam : φ s ∈ lambdaSetWith δ) :
    ∃ r > 0, Ioo (s - r) (s + r) ⊆ Ioo c d ∧
      ∀ t ∈ Ioo (s - r) (s + r),
        φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaWith δ (φ s) := by
  obtain ⟨U, hU_open, hsU, hU_sub, hU_const⟩ := locally_constant_sigmaWith_on_lambdaSetWith hφ_lam
  have hIoo : ∀ᶠ t in 𝓝 s, t ∈ Ioo c d := isOpen_Ioo.mem_nhds hs
  have hφ_cAt : ContinuousAt φ s :=
    (hφ_cont.continuousWithinAt (Ioo_subset_Icc_self hs)).continuousAt
      (Filter.mem_of_superset hIoo Ioo_subset_Icc_self)
  have hev : ∀ᶠ t in 𝓝 s, t ∈ Ioo c d ∧ φ t ∈ U :=
    hIoo.and (hφ_cAt.eventually (hU_open.mem_nhds hsU))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, fun t ht ↦ (hball (Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])).1,
    fun t ht ↦ ?_⟩
  have htb : t ∈ Metric.ball s r := Metric.mem_ball.mpr <| by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have htU := (hball htb).2
  exact ⟨hU_sub htU, hU_const (φ t) htU⟩

private lemma exists_backward_right_from_forward {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {c d : ℝ} (hcd : c < d)
    (hA_cont : ContinuousOn A (Icc c d))
    (hA : ∀ t ∈ Icc c d, IsStrictPrevTwoPositiveWith δ (A t))
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Icc c d))
    (hφ_deriv : ∀ t ∈ Ioo c d, HasDerivAt φ ((A t).mulVec (φ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo c d) (hφ₀ : φ t₀ ≠ 0)
    (hfwd : ∀ (δ' : Fin n → ℝ) (_ : ∀ i, δ' i = 1 ∨ δ' i = -1)
      (c' d' : ℝ) (_ : c' < d') (A' : ℝ → Matrix (Fin n) (Fin n) ℝ)
      (_ : ContinuousOn A' (Icc c' d'))
      (_ : ∀ t ∈ Icc c' d', IsStrictPrevTwoPositiveWith δ' (A' t))
      (φ' : ℝ → Fin n → ℝ) (_ : ContinuousOn φ' (Icc c' d'))
      (_ : ∀ t ∈ Ioo c' d', HasDerivAt φ' ((A' t).mulVec (φ' t)) t)
      (s₀ : ℝ) (_ : s₀ ∈ Ioo c' d') (_ : φ' s₀ ≠ 0)
      (_ : zeroCount (φ' s₀) ≤ zeroCount (φ t₀)),
      ∃ r > 0, Ioo s₀ (s₀ + r) ⊆ Ioo c' d' ∧
        ∀ t ∈ Ioo s₀ (s₀ + r), φ' t ∈ lambdaSetWith δ' ∧
          sigmaWith δ' (φ' t) = sigmaMinWith δ' (φ' s₀)) :
    ∃ r > 0, Ioo (t₀ - r) t₀ ⊆ Ioo c d ∧
      ∀ t ∈ Ioo (t₀ - r) t₀, φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMaxWith δ (φ t₀) := by
  have hδne : ∀ i : Fin n, δ i ≠ 0 := fun i ↦ by rcases hδ i with h | h <;> norm_num [h]
  let δ' : Fin n → ℝ := -δ
  let c' : ℝ := -d
  let d' : ℝ := -c
  let A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ -A (-τ)
  let φ' : ℝ → Fin n → ℝ := fun τ ↦ φ (-τ)
  have hδ' : ∀ i : Fin n, δ' i = 1 ∨ δ' i = -1 := fun i ↦ by
    rcases hδ i with h | h
    · exact Or.inr (by simp [δ', h])
    · exact Or.inl (by simp [δ', h])
  have hc'd' : c' < d' := by dsimp [c', d']; linarith
  have hmaps_cc : MapsTo Neg.neg (Icc c' d') (Icc c d) := fun τ hτ ↦
    ⟨by dsimp [c', d'] at hτ; linarith [hτ.2], by dsimp [c', d'] at hτ; linarith [hτ.1]⟩
  have hA'_cont : ContinuousOn A' (Icc c' d') :=
    (hA_cont.comp continuousOn_neg hmaps_cc).neg
  have hA' : ∀ τ ∈ Icc c' d', IsStrictPrevTwoPositiveWith δ' (A' τ) := fun τ hτ ↦
    (isStrictPrevTwoPositiveWith_neg δ (A (-τ))).mpr (hA (-τ) (hmaps_cc hτ))
  have hφ'_cont : ContinuousOn φ' (Icc c' d') :=
    hφ_cont.comp continuousOn_neg hmaps_cc
  have hφ'_deriv : ∀ τ ∈ Ioo c' d', HasDerivAt φ' ((A' τ).mulVec (φ' τ)) τ := fun τ hτ ↦ by
    have hτ_Ioo : -τ ∈ Ioo c d :=
      ⟨by dsimp [c', d'] at hτ; linarith [hτ.2], by dsimp [c', d'] at hτ; linarith [hτ.1]⟩
    have hc := (hφ_deriv (-τ) hτ_Ioo).scomp τ (hasDerivAt_neg τ)
    have hsmul : (-1 : ℝ) • ((A (-τ)).mulVec (φ (-τ))) = (A' τ).mulVec (φ' τ) := by
      ext i
      simp [A', φ', Matrix.mulVec, dotProduct]
    exact hc.congr_deriv (by simpa using hsmul)
  have ht₀' : -t₀ ∈ Ioo c' d' :=
    ⟨by dsimp [c', d']; linarith [ht₀.2], by dsimp [c', d']; linarith [ht₀.1]⟩
  have hφ₀' : φ' (-t₀) ≠ 0 := by simpa [φ'] using hφ₀
  have hzc : zeroCount (φ' (-t₀)) ≤ zeroCount (φ t₀) := by simp [φ']
  obtain ⟨r, hr, hsub, hres⟩ :=
    hfwd δ' hδ' c' d' hc'd' A' hA'_cont hA' φ' hφ'_cont hφ'_deriv (-t₀) ht₀' hφ₀' hzc
  refine ⟨r, hr, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hm : -t ∈ Ioo (-t₀) (-t₀ + r) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hm_Ioo := hsub hm
    exact ⟨by dsimp [c', d'] at hm_Ioo; linarith [hm_Ioo.2],
      by dsimp [c', d'] at hm_Ioo; linarith [hm_Ioo.1]⟩
  · have hm : -t ∈ Ioo (-t₀) (-t₀ + r) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨hlam', hsig'⟩ := hres (-t) hm
    have hlam : φ t ∈ lambdaSetWith δ := by
      have h1 : φ t = φ' (-t) := by simp [φ']
      rw [h1]
      exact (lambdaSetWith_neg δ) ▸ hlam'
    have hneg_sig := sigmaWith_neg_feedback_of_mem_lambdaSetWith hδne hlam
    have hneg_min := sigmaMinWith_neg_feedback hδne (φ t₀)
    have hsig_eq : n - sigmaWith δ (φ t) = n - sigmaMaxWith δ (φ t₀) := by
      have h1 : sigmaWith δ' (φ' (-t)) = sigmaWith (-δ) (φ t) := by simp [δ', φ']
      have h2 : sigmaMinWith δ' (φ' (-t₀)) = sigmaMinWith (-δ) (φ t₀) := by simp [δ', φ']
      rw [h1, h2, hneg_min] at hsig'
      have hsum : sigmaWith (-δ) (φ t) = n - sigmaWith δ (φ t) := by omega
      rwa [hsum] at hsig'
    have hb1 : sigmaWith δ (φ t) ≤ n := sigmaWith_le_n δ (φ t)
    have hb2 : sigmaMaxWith δ (φ t₀) ≤ n := sigmaMaxWith_le_n δ (φ t₀)
    exact ⟨hlam, by omega⟩

/-- **Core Local Constancy Theorem (`IsStrictPrevTwoPositiveWith`)**: for any continuous strictly
subdiagonal `2`-positive matrix family `A` on `[c, d]` and nontrivial solution `φ` with
`t₀ ∈ (c, d)`, there exists `r > 0` such that `φ t ∈ lambdaSetWith δ` and
`sigmaWith δ (φ t) = sigmaMinWith δ (φ t₀)` on `(t₀, t₀ + r)`. -/
theorem exists_Ioo_right_mem_lambdaSetWith_of_isStrictPrevTwoPositiveWith :
    ∀ (q : ℕ) (δ : Fin n → ℝ), (∀ i : Fin n, δ i = 1 ∨ δ i = -1) →
      ∀ (c d : ℝ), c < d → ∀ (A : ℝ → Matrix (Fin n) (Fin n) ℝ),
      ContinuousOn A (Icc c d) →
      (∀ t ∈ Icc c d, IsStrictPrevTwoPositiveWith δ (A t)) →
      ∀ (φ : ℝ → Fin n → ℝ), ContinuousOn φ (Icc c d) →
      (∀ t ∈ Ioo c d, HasDerivAt φ ((A t).mulVec (φ t)) t) →
      ∀ (t₀ : ℝ), t₀ ∈ Ioo c d → φ t₀ ≠ 0 → zeroCount (φ t₀) ≤ q →
      ∃ r > 0, Ioo t₀ (t₀ + r) ⊆ Ioo c d ∧
        ∀ t ∈ Ioo t₀ (t₀ + r),
          φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMinWith δ (φ t₀) := by
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro δ hδ c d hcd A hA_cont hA φ hφ_cont hφ_deriv t₀ ht₀ hφ₀ hzq
    by_cases hlam₀ : φ t₀ ∈ lambdaSetWith δ
    · obtain ⟨r, hr, hsub, hloc⟩ := locally_constant_sigmaWith_at ht₀ hφ_cont hlam₀
      refine ⟨r, hr, fun t ht ↦ hsub ⟨by linarith [ht.1], ht.2⟩, fun t ht ↦ ?_⟩
      obtain ⟨hlam_t, hsig_t⟩ := hloc t ⟨by linarith [ht.1], ht.2⟩
      exact ⟨hlam_t, hsig_t.trans (sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith hlam₀).symm⟩
    · have hhn2 : n = 2 → ∀ i j : Fin n, δ i = δ j := fun hn i j ↦
        eq_of_isStronglyTwoPositiveWith_two hn hδ
          ((isStronglyTwoPositiveWith_def δ (A t₀)).mpr
            (Or.inl (hA t₀ (Ioo_subset_Icc_self ht₀)))) i j
      obtain ⟨r₁, hr₁, hsub₁, hpos₁⟩ :=
        exists_Ioc_activeZeroSetWith_pos hδ hA_cont hA hφ_cont hφ_deriv ht₀ hφ₀
      have hzc_lt : ∀ t ∈ Ioo t₀ (t₀ + r₁), zeroCount (φ t) ≤ q - 1 := fun t ht ↦ by
        have hht := hpos₁ t ⟨ht.1, ht.2.le⟩
        have hlt := zeroCount_lt_of_sign_agree_activeZero hφ₀ hlam₀ hht.2.1 hht.2.2
        omega
      have hq_pos : 0 < q := by
        have hht := hpos₁ (t₀ + r₁ / 2) ⟨by linarith, by linarith⟩
        have hlt2 := zeroCount_lt_of_sign_agree_activeZero hφ₀ hlam₀ hht.2.1 hht.2.2
        have hle_q := hzc_lt (t₀ + r₁ / 2) ⟨by linarith, by linarith⟩
        omega
      have hloc_ball : ∀ s ∈ Ioo t₀ (t₀ + r₁), ∃ r > 0,
          (∀ t ∈ Ioo (s - r) s ∩ Ioo t₀ (t₀ + r₁),
            sigmaMaxWith δ (φ t) = sigmaMaxWith δ (φ s)) ∧
          (∀ t ∈ Ioo s (s + r) ∩ Ioo t₀ (t₀ + r₁),
            sigmaMaxWith δ (φ t) = sigmaMinWith δ (φ s)) := by
        intro s hs
        have hzs_lt : zeroCount (φ s) < q := (hzc_lt s hs).trans_lt (Nat.sub_lt hq_pos one_pos)
        have hs_Ioo : s ∈ Ioo c d := hsub₁ ⟨hs.1, hs.2.le⟩
        have hs_nz : φ s ≠ 0 := (hpos₁ s ⟨hs.1, hs.2.le⟩).1
        obtain ⟨rf, hrf, _, hrf_res⟩ := ih (zeroCount (φ s)) hzs_lt δ hδ c d hcd A hA_cont hA
          φ hφ_cont hφ_deriv s hs_Ioo hs_nz le_rfl
        have hfwd_wrap : ∀ (δ' : Fin n → ℝ) (hδ' : ∀ i, δ' i = 1 ∨ δ' i = -1)
            (c' d' : ℝ) (hc'd' : c' < d') (A' : ℝ → Matrix (Fin n) (Fin n) ℝ)
            (hA'_c : ContinuousOn A' (Icc c' d'))
            (hA' : ∀ t ∈ Icc c' d', IsStrictPrevTwoPositiveWith δ' (A' t))
            (φ' : ℝ → Fin n → ℝ) (hφ'_c : ContinuousOn φ' (Icc c' d'))
            (hφ'_d : ∀ t ∈ Ioo c' d', HasDerivAt φ' ((A' t).mulVec (φ' t)) t)
            (s₀ : ℝ) (hs₀ : s₀ ∈ Ioo c' d') (hφ'₀ : φ' s₀ ≠ 0)
            (hzs₀ : zeroCount (φ' s₀) ≤ zeroCount (φ s)),
            ∃ r > 0, Ioo s₀ (s₀ + r) ⊆ Ioo c' d' ∧
              ∀ t ∈ Ioo s₀ (s₀ + r), φ' t ∈ lambdaSetWith δ' ∧
                sigmaWith δ' (φ' t) = sigmaMinWith δ' (φ' s₀) :=
          fun δ' hδ' c' d' hc'd' A' hA'_c hA' φ' hφ'_c hφ'_d s₀ hs₀ hφ'₀ hzs₀ ↦
            ih (zeroCount (φ' s₀)) (hzs₀.trans_lt hzs_lt) δ' hδ' c' d' hc'd' A' hA'_c hA'
              φ' hφ'_c hφ'_d s₀ hs₀ hφ'₀ le_rfl
        obtain ⟨rb, hrb, _, hrb_res⟩ := exists_backward_right_from_forward hδ hcd hA_cont hA
          hφ_cont hφ_deriv hs_Ioo hs_nz hfwd_wrap
        refine ⟨min rf rb, lt_min hrf hrb, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · have ht_rb : t ∈ Ioo (s - rb) s :=
            ⟨by linarith [ht.1.1, min_le_right rf rb], ht.1.2⟩
          obtain ⟨hlam_t, hsig_t⟩ := hrb_res t ht_rb
          rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hlam_t, hsig_t]
        · have ht_rf : t ∈ Ioo s (s + rf) :=
            ⟨ht.1.1, by linarith [ht.1.2, min_le_left rf rb]⟩
          obtain ⟨hlam_t, hsig_t⟩ := hrf_res t ht_rf
          rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hlam_t, hsig_t]
      have hanti : ∀ ⦃t₁ t₂ : ℝ⦄, t₁ ∈ Ioo t₀ (t₀ + r₁) → t₂ ∈ Ioo t₀ (t₀ + r₁) →
          t₁ < t₂ → sigmaMaxWith δ (φ t₂) ≤ sigmaMinWith δ (φ t₁) :=
        antitone_sigmaMinMax_of_local (fun _ _ ↦ sigmaMinWith_le_sigmaMaxWith δ _) hloc_ball
      have hbad : ∃ r₂ ∈ Ioc 0 r₁, ∀ t ∈ Ioo t₀ (t₀ + r₂), φ t ∈ lambdaSetWith δ := by
        -- Inline cleanly with hδ!
        by_contra hno
        push Not at hno
        have hseq : ∀ k : ℕ, ∃ t ∈ Ioo t₀ (t₀ + r₁),
            φ t ∉ lambdaSetWith δ ∧ k ≤ sigmaMaxWith δ (φ t) := by
          intro k
          induction k with
          | zero =>
            obtain ⟨t, ht, hbad⟩ := hno r₁ ⟨hr₁, le_rfl⟩
            exact ⟨t, ht, hbad, Nat.zero_le _⟩
          | succ k ihk =>
            obtain ⟨t_prev, ht_prev, hbad_prev, hk_prev⟩ := ihk
            let r := t_prev - t₀
            have hr_pos : 0 < r := sub_pos.mpr ht_prev.1
            have hr_le : r ≤ r₁ := by dsimp [r]; linarith [ht_prev.2]
            obtain ⟨t_next, ht_next, hbad_next⟩ := hno r ⟨hr_pos, hr_le⟩
            have ht_next_lt : t_next < t_prev := by dsimp [r] at ht_next; linarith [ht_next.2]
            have ht_next_Ioo : t_next ∈ Ioo t₀ (t₀ + r₁) := ⟨ht_next.1, ht_next_lt.trans ht_prev.2⟩
            have h_le := hanti ht_next_Ioo ht_prev ht_next_lt
            have h_lt : sigmaMinWith δ (φ t_next) < sigmaMaxWith δ (φ t_next) := by
              have hle := sigmaMinWith_le_sigmaMaxWith δ (φ t_next)
              have hne : sigmaMinWith δ (φ t_next) ≠ sigmaMaxWith δ (φ t_next) := fun heq ↦
                hbad_next ((mem_lambdaSetWith_iff_sigmaMinWith_eq_sigmaMaxWith' hhn2 hδ
                  (hpos₁ t_next ⟨ht_next_Ioo.1, ht_next_Ioo.2.le⟩).1).mpr heq)
              omega
            exact ⟨t_next, ht_next_Ioo, hbad_next, by omega⟩
        obtain ⟨t_big, _, _, hk_big⟩ := hseq (n + 1)
        have hle_n := sigmaMaxWith_le_n δ (φ t_big)
        omega
      obtain ⟨r₂, ⟨hr₂_pos, hr₂_le⟩, hlam₂⟩ := hbad
      have hconst_loc : ∀ s ∈ Ioo t₀ (t₀ + r₂), ∃ r > 0,
          ∀ t ∈ Ioo (s - r) (s + r) ∩ Ioo t₀ (t₀ + r₂),
            sigmaWith δ (φ t) = sigmaWith δ (φ s) := by
        intro s hs
        have hs_Ioo : s ∈ Ioo c d := hsub₁ ⟨hs.1, by linarith [hs.2]⟩
        obtain ⟨rs, hrs, _, hrs_eq⟩ := locally_constant_sigmaWith_at hs_Ioo hφ_cont (hlam₂ s hs)
        exact ⟨rs, hrs, fun t ht ↦ (hrs_eq t ht.1).2⟩
      have hmid_mem : t₀ + r₂ / 2 ∈ Ioo t₀ (t₀ + r₂) := ⟨by linarith, by linarith⟩
      let c_plus := sigmaWith δ (φ (t₀ + r₂ / 2))
      have hc_eq : ∀ t ∈ Ioo t₀ (t₀ + r₂), sigmaWith δ (φ t) = c_plus := fun t ht ↦
        constant_on_Ioo_of_locally_constant hconst_loc ht hmid_mem
      have hh_le_c : sigmaMinWith δ (φ t₀) ≤ c_plus := by
        obtain ⟨rb, hrb, hb_bounds, _⟩ := exists_ball_sigmaMinWith_sigmaMaxWith δ (φ t₀)
        have hIoo : Ioo c d ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ht₀
        have hφ_cAt : ContinuousAt φ t₀ :=
          (hφ_cont.continuousWithinAt (Ioo_subset_Icc_self ht₀)).continuousAt
            (Filter.mem_of_superset hIoo Ioo_subset_Icc_self)
        obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ :=
          Metric.mem_nhds_iff.mp (hφ_cAt.eventually (Metric.ball_mem_nhds (φ t₀) hrb))
        let t_pick := t₀ + min (r₂ / 2) (δ₀ / 2)
        have ht_pick_r₂ : t_pick ∈ Ioo t₀ (t₀ + r₂) :=
          ⟨by dsimp [t_pick]; linarith [lt_min (half_pos hr₂_pos) (half_pos hδ₀)],
            by dsimp [t_pick]; linarith [min_le_left (r₂ / 2) (δ₀ / 2)]⟩
        have ht_pick_ball : t_pick ∈ Metric.ball t₀ δ₀ := by
          rw [Metric.mem_ball, Real.dist_eq]
          dsimp [t_pick]
          rw [add_sub_cancel_left, abs_of_pos (lt_min (half_pos hr₂_pos) (half_pos hδ₀))]
          linarith [min_le_right (r₂ / 2) (δ₀ / 2)]
        rw [← hc_eq t_pick ht_pick_r₂]
        exact (hb_bounds (φ t_pick) ⟨hδ₀_ball ht_pick_ball, hlam₂ t_pick ht_pick_r₂⟩).1
      have hc_le_h : c_plus ≤ sigmaMinWith δ (φ t₀) := by
        by_contra hlt_h
        have h_lt_c : sigmaMinWith δ (φ t₀) < c_plus := Nat.lt_of_not_le hlt_h
        let h := sigmaMinWith δ (φ t₀)
        have hc_le_d : c ≤ d := hcd.le
        have hparam : Continuous (fun p : ℝ × (Fin n → ℝ) ↦
            linearPropagatorSol A c d hc_le_d t₀ p.1 p.2) :=
          (continuous_linearPropagatorSol_param hc_le_d hA_cont).comp
            ((continuous_snd).prodMk ((continuous_fst).prodMk continuous_const))
        have hA_cAt : ContinuousAt A t₀ :=
          (hA_cont.continuousWithinAt (Ioo_subset_Icc_self ht₀)).continuousAt
            (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht₀) Ioo_subset_Icc_self)
        have hA_prod_cAt : ContinuousAt (fun p : ℝ × (Fin n → ℝ) ↦ A p.1) (t₀, φ t₀) :=
          hA_cAt.comp continuousAt_fst
        have hev_G1 : ∀ᶠ p in 𝓝 (t₀, φ t₀), ∀ j : Fin n, φ t₀ j ≠ 0 →
            0 < φ t₀ j * linearPropagatorSol A c d hc_le_d t₀ p.1 p.2 j := by
          rw [Filter.eventually_all]
          intro j
          by_cases hj : φ t₀ j = 0
          · exact Filter.Eventually.of_forall fun _ hne ↦ absurd hj hne
          · have hcont : ContinuousAt (fun p : ℝ × (Fin n → ℝ) ↦
                φ t₀ j * linearPropagatorSol A c d hc_le_d t₀ p.1 p.2 j) (t₀, φ t₀) :=
              continuousAt_const.mul ((continuous_apply j).continuousAt.comp hparam.continuousAt)
            have hval : φ t₀ j * linearPropagatorSol A c d hc_le_d t₀ t₀ (φ t₀) j =
                φ t₀ j * φ t₀ j := by
              rw [linearPropagatorSol_self hc_le_d hA_cont]
            have hpos : 0 < φ t₀ j * linearPropagatorSol A c d hc_le_d t₀ t₀ (φ t₀) j := by
              rw [hval]; exact mul_self_pos.mpr hj
            exact (hcont.eventually (isOpen_Ioi.mem_nhds hpos)).mono fun _ hp _ ↦ hp
        have hev_G2 : ∀ᶠ p in 𝓝 (t₀, φ t₀), ∀ i ∈ activeZeroSetWith δ (φ t₀),
            0 < δ i * φ t₀ (ODE.cyclicPrev i) *
              ((A p.1).mulVec (linearPropagatorSol A c d hc_le_d t₀ p.1 p.2) i) := by
          rw [Filter.eventually_all]
          intro i
          by_cases hi : i ∈ activeZeroSetWith δ (φ t₀)
          · have hcont_mv : ContinuousAt (fun p : ℝ × (Fin n → ℝ) ↦
                (A p.1).mulVec (linearPropagatorSol A c d hc_le_d t₀ p.1 p.2) i) (t₀, φ t₀) := by
              simp only [Matrix.mulVec, dotProduct]
              refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
              have hAk : ContinuousAt (fun p : ℝ × (Fin n → ℝ) ↦ A p.1 i k) (t₀, φ t₀) :=
                (evalMatEntry n i k).continuous.continuousAt.comp hA_prod_cAt
              have hsolk : ContinuousAt (fun p : ℝ × (Fin n → ℝ) ↦
                  linearPropagatorSol A c d hc_le_d t₀ p.1 p.2 k) (t₀, φ t₀) :=
                (continuous_apply k).continuousAt.comp hparam.continuousAt
              exact hAk.mul hsolk
            have hcont : ContinuousAt (fun p : ℝ × (Fin n → ℝ) ↦
                δ i * φ t₀ (ODE.cyclicPrev i) *
                  ((A p.1).mulVec (linearPropagatorSol A c d hc_le_d t₀ p.1 p.2) i))
                (t₀, φ t₀) := continuousAt_const.mul hcont_mv
            have hval : (A t₀).mulVec (linearPropagatorSol A c d hc_le_d t₀ t₀ (φ t₀)) =
                (A t₀).mulVec (φ t₀) := by
              rw [linearPropagatorSol_self hc_le_d hA_cont]
            have hpos : 0 < δ i * φ t₀ (ODE.cyclicPrev i) *
                ((A t₀).mulVec (linearPropagatorSol A c d hc_le_d t₀ t₀ (φ t₀)) i) := by
              rw [hval]
              exact activeZeroDerivPos hδ (hA t₀ (Ioo_subset_Icc_self ht₀)) hi
            exact (hcont.eventually (isOpen_Ioi.mem_nhds hpos)).mono fun _ hp _ ↦ hp
          · exact Filter.Eventually.of_forall fun _ hmem ↦ absurd hmem hi
        have hIoo_prod : ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝 (t₀, φ t₀), p.1 ∈ Ioo c d :=
          continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht₀)
        obtain ⟨η, hη, hη_ball⟩ :=
          Metric.mem_nhds_iff.mp (hIoo_prod.and (hev_G1.and hev_G2))
        let δ₁ := min (r₂ / 2) (η / 2)
        have hδ₁ : 0 < δ₁ := lt_min (half_pos hr₂_pos) (half_pos hη)
        let ρ₁ := η / 2
        have hρ₁ : 0 < ρ₁ := half_pos hη
        let s₁ := t₀ + δ₁ / 2
        have hs₁_r₂ : s₁ ∈ Ioo t₀ (t₀ + r₂) :=
          ⟨by dsimp [s₁]; linarith,
            by dsimp [s₁, δ₁]; linarith [min_le_left (r₂ / 2) (η / 2)]⟩
        have hs₁_open : φ s₁ ∈ {x : Fin n → ℝ | h < sigmaMinWith δ x} := by
          change h < sigmaMinWith δ (φ s₁)
          rw [sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith (hlam₂ s₁ hs₁_r₂),
            hc_eq s₁ hs₁_r₂]
          exact h_lt_c
        obtain ⟨ε₁, hε₁, hε₁_sub⟩ :=
          Metric.isOpen_iff.mp (isOpen_upperOpenSetWith δ h) (φ s₁) hs₁_open
        have hslice_s₁ : Continuous (fun z : Fin n → ℝ ↦
            linearPropagatorSol A c d hc_le_d t₀ s₁ z) :=
          hparam.comp (continuous_const.prodMk continuous_id)
        have hφs₁_eq : linearPropagatorSol A c d hc_le_d t₀ s₁ (φ t₀) = φ s₁ := by
          have hs₁_Icc : s₁ ∈ Icc c d :=
            Ioo_subset_Icc_self (hsub₁ ⟨hs₁_r₂.1, by linarith [hs₁_r₂.2, hr₂_le]⟩)
          exact (eq_linearPropagatorSol_of_hasDerivAt hc_le_d hA_cont hφ_cont hφ_deriv
            (Ioo_subset_Icc_self ht₀) hs₁_Icc).symm
        have hev_s₁ : ∀ᶠ z : Fin n → ℝ in 𝓝 (φ t₀),
            linearPropagatorSol A c d hc_le_d t₀ s₁ z ∈ Metric.ball (φ s₁) ε₁ :=
          (hslice_s₁.continuousAt (x := φ t₀)).eventually
            (by dsimp only; rw [hφs₁_eq]; exact Metric.ball_mem_nhds (φ s₁) hε₁)
        obtain ⟨ρ₂, hρ₂, hρ₂_ball⟩ := Metric.mem_nhds_iff.mp hev_s₁
        let ρ := min ρ₁ ρ₂
        have hρ : 0 < ρ := lt_min hρ₁ hρ₂
        obtain ⟨z', ⟨hz'_ball, hz'_O⟩, hz'_sig, hz'_act⟩ :=
          exists_ball_sigmaMinWith_activeZero_witness hδ (φ t₀) hρ
        let ψ : ℝ → Fin n → ℝ := fun t ↦ linearPropagatorSol A c d hc_le_d t₀ t z'
        have hz'_mem_eta : ∀ t ∈ Icc t₀ (t₀ + δ₁), (t, z') ∈ Metric.ball (t₀, φ t₀) η := by
          intro t ht
          rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            have h1 : t - t₀ ≤ δ₁ := by linarith [ht.2]
            have h2 : δ₁ ≤ η / 2 := min_le_right _ _
            linarith
          · have hdz : dist z' (φ t₀) < ρ := Metric.mem_ball.mp hz'_ball
            have hle_eta : ρ ≤ η / 2 := min_le_left _ _
            linarith
        have hψ_Ioo : Icc t₀ (t₀ + δ₁) ⊆ Ioo c d := fun t ht ↦
          (hη_ball (hz'_mem_eta t ht)).1
        have hψ_cont : ContinuousOn ψ (Icc t₀ (t₀ + δ₁)) :=
          (hparam.comp (continuous_id.prodMk continuous_const)).continuousOn
        have hψ_deriv : ∀ t ∈ Icc t₀ (t₀ + δ₁), HasDerivAt ψ ((A t).mulVec (ψ t)) t :=
          fun t ht ↦ hasDerivAt_linearPropagatorSol hc_le_d hA_cont t₀
            (Ioo_subset_Icc_self (hψ_Ioo ht)) z'
        have hψ_zc : ∀ t ∈ Ioo t₀ (t₀ + δ₁), ψ t ≠ 0 ∧ zeroCount (ψ t) < q := by
          intro t ht
          have hmem_t := hη_ball (hz'_mem_eta t ⟨ht.1.le, ht.2.le⟩)
          have hnz_t : ∀ j : Fin n, φ t₀ j ≠ 0 → 0 < φ t₀ j * ψ t j := hmem_t.2.1
          obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hφ₀
          change φ t₀ j₀ ≠ 0 at hj₀
          have hψt_nz : ψ t ≠ 0 := fun h0 ↦ by
            have hp := hnz_t j₀ hj₀
            rw [h0, Pi.zero_apply, mul_zero] at hp
            exact lt_irrefl _ hp
          have hact_t : ∀ i ∈ activeZeroSetWith δ (φ t₀),
              0 < δ i * φ t₀ (ODE.cyclicPrev i) * ψ t i := by
            intro i hi
            let g : ℝ → ℝ := fun τ ↦ δ i * φ t₀ (ODE.cyclicPrev i) * ψ τ i
            let g' : ℝ → ℝ := fun τ ↦ δ i * φ t₀ (ODE.cyclicPrev i) * ((A τ).mulVec (ψ τ) i)
            have hg_cont : ContinuousOn g (Icc t₀ t) :=
              continuousOn_const.mul ((continuous_apply i).comp_continuousOn
                (hψ_cont.mono (Icc_subset_Icc_right ht.2.le)))
            have hg_deriv : ∀ τ ∈ Ioo t₀ t, HasDerivAt g (g' τ) τ := fun τ hτ ↦
              ((hasDerivAt_pi.mp (hψ_deriv τ ⟨hτ.1.le, hτ.2.le.trans ht.2.le⟩)) i).const_mul _
            obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope g g' ht.1 hg_cont hg_deriv
            have hs_Icc : s ∈ Icc t₀ (t₀ + δ₁) := ⟨hs.1.le, hs.2.le.trans ht.2.le⟩
            have hg'_pos : 0 < g' s := (hη_ball (hz'_mem_eta s hs_Icc)).2.2 i hi
            have hg0_pos : 0 < g t₀ := by
              have hself : ψ t₀ = z' := linearPropagatorSol_self hc_le_d hA_cont t₀ z'
              dsimp [g]; rw [hself]; exact hz'_act i hi
            have hsub_pos : 0 < t - t₀ := sub_pos.mpr ht.1
            have hdiff_pos : 0 < g t - g t₀ := by
              have hdiv : 0 < (g t - g t₀) / (t - t₀) := hs_eq ▸ hg'_pos
              exact (div_pos_iff_of_pos_right hsub_pos).mp hdiv
            linarith
          have hlt_q := zeroCount_lt_of_sign_agree_activeZero hφ₀ hlam₀ hnz_t hact_t
          exact ⟨hψt_nz, lt_of_lt_of_le hlt_q hzq⟩
        have hψ_loc : ∀ s ∈ Ioo t₀ (t₀ + δ₁), ∃ r > 0,
            (∀ t ∈ Ioo (s - r) s ∩ Ioo t₀ (t₀ + δ₁),
              sigmaMaxWith δ (ψ t) = sigmaMaxWith δ (ψ s)) ∧
            (∀ t ∈ Ioo s (s + r) ∩ Ioo t₀ (t₀ + δ₁),
              sigmaMaxWith δ (ψ t) = sigmaMinWith δ (ψ s)) := by
          intro s hs
          have hA_Icc : ∀ t ∈ Icc t₀ (t₀ + δ₁), IsStrictPrevTwoPositiveWith δ (A t) :=
            fun t ht ↦ hA t (Ioo_subset_Icc_self (hψ_Ioo ht))
          have hA_c' : ContinuousOn A (Icc t₀ (t₀ + δ₁)) :=
            hA_cont.mono fun t ht ↦ Ioo_subset_Icc_self (hψ_Ioo ht)
          have hψ_lt_q := (hψ_zc s hs).2
          have hψ_nz := (hψ_zc s hs).1
          have hψ_d' : ∀ t ∈ Ioo t₀ (t₀ + δ₁), HasDerivAt ψ ((A t).mulVec (ψ t)) t :=
            fun t ht ↦ hψ_deriv t (Ioo_subset_Icc_self ht)
          obtain ⟨rf, hrf, _, hrf_res⟩ := ih (zeroCount (ψ s)) hψ_lt_q δ hδ t₀ (t₀ + δ₁)
            (lt_add_of_pos_right t₀ hδ₁) A hA_c' hA_Icc ψ hψ_cont hψ_d' s hs hψ_nz le_rfl
          have hfwd_wrap : ∀ (δ' : Fin n → ℝ) (hδ' : ∀ i, δ' i = 1 ∨ δ' i = -1)
              (c' d' : ℝ) (hc'd' : c' < d') (A' : ℝ → Matrix (Fin n) (Fin n) ℝ)
              (hA'_c : ContinuousOn A' (Icc c' d'))
              (hA' : ∀ t ∈ Icc c' d', IsStrictPrevTwoPositiveWith δ' (A' t))
              (φ' : ℝ → Fin n → ℝ) (hφ'_c : ContinuousOn φ' (Icc c' d'))
              (hφ'_d : ∀ t ∈ Ioo c' d', HasDerivAt φ' ((A' t).mulVec (φ' t)) t)
              (s₀ : ℝ) (hs₀ : s₀ ∈ Ioo c' d') (hφ'₀ : φ' s₀ ≠ 0)
              (hzs₀ : zeroCount (φ' s₀) ≤ zeroCount (ψ s)),
              ∃ r > 0, Ioo s₀ (s₀ + r) ⊆ Ioo c' d' ∧
                ∀ t ∈ Ioo s₀ (s₀ + r), φ' t ∈ lambdaSetWith δ' ∧
                  sigmaWith δ' (φ' t) = sigmaMinWith δ' (φ' s₀) :=
            fun δ' hδ' c' d' hc'd' A' hA'_c hA' φ' hφ'_c hφ'_d s₀ hs₀ hφ'₀ hzs₀ ↦
              ih (zeroCount (φ' s₀)) (hzs₀.trans_lt hψ_lt_q) δ' hδ' c' d' hc'd' A' hA'_c hA'
                φ' hφ'_c hφ'_d s₀ hs₀ hφ'₀ le_rfl
          obtain ⟨rb, hrb, _, hrb_res⟩ := exists_backward_right_from_forward hδ
            (lt_add_of_pos_right t₀ hδ₁) hA_c' hA_Icc hψ_cont hψ_d' hs hψ_nz hfwd_wrap
          refine ⟨min rf rb, lt_min hrf hrb, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · have ht_rb : t ∈ Ioo (s - rb) s :=
              ⟨by linarith [ht.1.1, min_le_right rf rb], ht.1.2⟩
            obtain ⟨hlam_t, hsig_t⟩ := hrb_res t ht_rb
            rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hlam_t, hsig_t]
          · have ht_rf : t ∈ Ioo s (s + rf) :=
              ⟨ht.1.1, by linarith [ht.1.2, min_le_left rf rb]⟩
            obtain ⟨hlam_t, hsig_t⟩ := hrf_res t ht_rf
            rw [sigmaMaxWith_eq_sigmaWith_of_mem_lambdaSetWith hlam_t, hsig_t]
        have hψ_anti :=
          antitone_sigmaMinMax_of_local (fun _ _ ↦ sigmaMinWith_le_sigmaMaxWith δ _) hψ_loc
        have hψ₀_lam : ψ t₀ ∈ lambdaSetWith δ := by
          have hself : ψ t₀ = z' := linearPropagatorSol_self hc_le_d hA_cont t₀ z'
          rw [hself]
          exact nonZeroSet_subset_lambdaSetWith δ hz'_O
        obtain ⟨U, hU_open, ht₀U, hU_sub, hU_const⟩ :=
          locally_constant_sigmaWith_on_lambdaSetWith hψ₀_lam
        have hψ_cAt : ContinuousWithinAt ψ (Icc t₀ (t₀ + δ₁)) t₀ :=
          hψ_cont.continuousWithinAt (left_mem_Icc.mpr (lt_add_of_pos_right t₀ hδ₁).le)
        obtain ⟨δ₀, hδ₀, hδ₀_ball⟩ := Metric.mem_nhdsWithin_iff.mp
          (hψ_cAt (hU_open.mem_nhds ht₀U))
        let u₁ := t₀ + min (δ₁ / 4) (δ₀ / 2)
        have h4 : (0 : ℝ) < 4 := by norm_num
        have hu₁_Ioo : u₁ ∈ Ioo t₀ (t₀ + δ₁) :=
          ⟨(by dsimp [u₁]; linarith [lt_min (div_pos hδ₁ h4) (half_pos hδ₀)]),
           (by dsimp [u₁]; linarith [min_le_left (δ₁ / 4) (δ₀ / 2)])⟩
        have hu₁_lt_s₁ : u₁ < s₁ := by
          dsimp [u₁, s₁]
          linarith [min_le_left (δ₁ / 4) (δ₀ / 2)]
        have hs₁_Ioo : s₁ ∈ Ioo t₀ (t₀ + δ₁) := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
        have hu₁_ball : u₁ ∈ Metric.ball t₀ δ₀ ∩ Icc t₀ (t₀ + δ₁) := by
          refine ⟨Metric.mem_ball.mpr ?_, Ioo_subset_Icc_self hu₁_Ioo⟩
          rw [Real.dist_eq]; dsimp [u₁]
          rw [add_sub_cancel_left,
            abs_of_pos (lt_min (div_pos hδ₁ h4) (half_pos hδ₀))]
          linarith [min_le_right (δ₁ / 4) (δ₀ / 2)]
        have hu₁_U : ψ u₁ ∈ U := hδ₀_ball hu₁_ball
        have hu₁_sig : sigmaMinWith δ (ψ u₁) = h := by
          rw [sigmaMinWith_eq_sigmaWith_of_mem_lambdaSetWith (hU_sub hu₁_U),
            hU_const (ψ u₁) hu₁_U]
          have hself : ψ t₀ = z' := linearPropagatorSol_self hc_le_d hA_cont t₀ z'
          rw [hself, hz'_sig]
        have hmax_le_h : sigmaMaxWith δ (ψ s₁) ≤ h := by
          rw [← hu₁_sig]
          exact hψ_anti hu₁_Ioo hs₁_Ioo hu₁_lt_s₁
        have hs₁_mem_open : ψ s₁ ∈ {x : Fin n → ℝ | h < sigmaMinWith δ x} := by
          refine hε₁_sub (hρ₂_ball ?_)
          exact Metric.ball_subset_ball (min_le_right ρ₁ ρ₂) hz'_ball
        have hlt_min : h < sigmaMinWith δ (ψ s₁) := hs₁_mem_open
        have hmin_le_max : sigmaMinWith δ (ψ s₁) ≤ sigmaMaxWith δ (ψ s₁) :=
          sigmaMinWith_le_sigmaMaxWith δ (ψ s₁)
        omega
      exact ⟨r₂, hr₂_pos, fun t ht ↦ hsub₁ ⟨ht.1, by linarith [ht.2]⟩, fun t ht ↦
        ⟨hlam₂ t ht, by rw [hc_eq t ht]; exact le_antisymm hc_le_h hh_le_c⟩⟩

/-- Symmetric `IsStrictNextTwoPositiveWith` right-side corollary via `reversePerm` index
reversal. -/
theorem exists_Ioo_right_mem_lambdaSetWith_of_isStrictNextTwoPositiveWith {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {c d : ℝ} (hcd : c < d)
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA_cont : ContinuousOn A (Icc c d))
    (hA : ∀ t ∈ Icc c d, IsStrictNextTwoPositiveWith δ (A t))
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Icc c d))
    (hφ_deriv : ∀ t ∈ Ioo c d, HasDerivAt φ ((A t).mulVec (φ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo c d) (hφ₀ : φ t₀ ≠ 0) :
    ∃ r > 0, Ioo t₀ (t₀ + r) ⊆ Ioo c d ∧
      ∀ t ∈ Ioo t₀ (t₀ + r),
        φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMinWith δ (φ t₀) := by
  let δ_rev := reverseFeedback δ
  let A_rev : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ reverseConj (A t)
  let φ_rev : ℝ → Fin n → ℝ := fun t ↦ φ t ∘ reversePerm n
  have hδ_rev : ∀ i : Fin n, δ_rev i = 1 ∨ δ_rev i = -1 := reverseFeedback_pm_one hδ
  have hA_rev_cont : ContinuousOn A_rev (Icc c d) := by
    have hsub : ContinuousOn (fun t (i j : Fin n) ↦ A t (reversePerm n i) (reversePerm n j))
        (Icc c d) := by
      rw [continuousOn_pi]; intro i; rw [continuousOn_pi]; intro j
      exact (evalMatEntry n (reversePerm n i) (reversePerm n j)).continuous.comp_continuousOn
        hA_cont
    refine hsub.congr fun t _ ↦ ?_
    ext i j
    exact reverseConj_apply (A t) i j
  have hA_rev : ∀ t ∈ Icc c d, IsStrictPrevTwoPositiveWith δ_rev (A_rev t) := fun t ht ↦
    (isStrictPrevTwoPositiveWith_reverseConj_iff δ (A t)).mpr (hA t ht)
  have hφ_rev_cont : ContinuousOn φ_rev (Icc c d) := by
    rw [continuousOn_pi]; intro i
    exact (continuous_apply (reversePerm n i)).comp_continuousOn hφ_cont
  have hφ_rev_deriv : ∀ t ∈ Ioo c d, HasDerivAt φ_rev ((A_rev t).mulVec (φ_rev t)) t :=
    fun t ht ↦ by
      rw [hasDerivAt_pi]; intro i
      have hcoord := (hasDerivAt_pi.mp (hφ_deriv t ht)) (reversePerm n i)
      refine hcoord.congr_deriv ?_
      change (A t).mulVec (φ t) (reversePerm n i) =
        (reverseConj (A t)).mulVec (φ t ∘ reversePerm n) i
      exact (reverseConj_mulVec (A t) (φ t) i).symm
  have hφ_rev_nz : φ_rev t₀ ≠ 0 := fun h ↦ by
    apply hφ₀; ext i
    have hi := congrFun h (reversePerm n i)
    simpa [φ_rev] using hi
  obtain ⟨r, hr, hsub, hres⟩ :=
    exists_Ioo_right_mem_lambdaSetWith_of_isStrictPrevTwoPositiveWith (zeroCount (φ_rev t₀))
      δ_rev hδ_rev c d hcd A_rev hA_rev_cont hA_rev φ_rev hφ_rev_cont hφ_rev_deriv
      t₀ ht₀ hφ_rev_nz le_rfl
  refine ⟨r, hr, hsub, fun t ht ↦ ?_⟩
  obtain ⟨hlam, hsig⟩ := hres t ht
  rw [mem_lambdaSetWith_comp_reversePerm_iff] at hlam
  rw [sigmaWith_comp_reversePerm, sigmaMinWith_comp_reversePerm] at hsig
  exact ⟨hlam, hsig⟩

/-- Full two-sided local constancy for any continuous `2`-positive matrix family `A` on `Ioo c d`
that is strongly `2`-positive at `t₀ ∈ Ioo c d`. -/
theorem exists_nhds_punctured_mem_lambdaSetWith_of_isStronglyTwoPositiveWith {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {c d : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA_cont : ContinuousOn A (Ioo c d))
    (hA2 : ∀ t ∈ Ioo c d, IsTwoPositiveWith δ (A t))
    {φ : ℝ → Fin n → ℝ} (hφ_cont : ContinuousOn φ (Ioo c d))
    (hφ_deriv : ∀ t ∈ Ioo c d, HasDerivAt φ ((A t).mulVec (φ t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo c d) (hAt₀ : IsStronglyTwoPositiveWith δ (A t₀))
    (hφ₀ : φ t₀ ≠ 0) :
    ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ Ioo c d ∧
      (∀ t ∈ Ioo t₀ (t₀ + r),
        φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMinWith δ (φ t₀)) ∧
      (∀ t ∈ Ioo (t₀ - r) t₀,
        φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMaxWith δ (φ t₀)) := by
  have hA_cAt : ContinuousAt A t₀ :=
    hA_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)
  rcases (isStronglyTwoPositiveWith_def δ (A t₀) ▸ hAt₀) with hprev₀ | hnext₀
  · have hev_prev : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo c d ∧
        ∀ i : Fin n, 0 < δ i * A t i (ODE.cyclicPrev i) := by
      have hIoo_t₀ : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo c d := isOpen_Ioo.mem_nhds ht₀
      refine hIoo_t₀.and (Filter.eventually_all.mpr fun i ↦ ?_)
      have hcont_e : ContinuousAt (fun t : ℝ ↦ δ i * A t i (ODE.cyclicPrev i)) t₀ :=
        continuousAt_const.mul
          ((evalMatEntry n i (ODE.cyclicPrev i)).continuous.continuousAt.comp hA_cAt)
      exact hcont_e.eventually
        (isOpen_Ioi.mem_nhds ((isStrictPrevTwoPositiveWith_iff.mp hprev₀).2 i))
    obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp hev_prev
    let c' := t₀ - η / 2
    let d' := t₀ + η / 2
    have hc'd' : c' < d' := by dsimp [c', d']; linarith
    have hsub_ball' : Icc c' d' ⊆ Metric.ball t₀ η := fun t ht ↦ Metric.mem_ball.mpr <| by
      rw [Real.dist_eq]; dsimp [c', d'] at ht
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hsub_Icc : Icc c' d' ⊆ Ioo c d := fun t ht ↦ (hη_ball (hsub_ball' ht)).1
    have hA_Icc : ∀ t ∈ Icc c' d', IsStrictPrevTwoPositiveWith δ (A t) := fun t ht ↦
      isStrictPrevTwoPositiveWith_iff.mpr ⟨hA2 t (hsub_Icc ht), (hη_ball (hsub_ball' ht)).2⟩
    have hA_c' : ContinuousOn A (Icc c' d') := hA_cont.mono hsub_Icc
    have hφ_c' : ContinuousOn φ (Icc c' d') := hφ_cont.mono hsub_Icc
    have hφ_d' : ∀ t ∈ Ioo c' d', HasDerivAt φ ((A t).mulVec (φ t)) t :=
      fun t ht ↦ hφ_deriv t (hsub_Icc (Ioo_subset_Icc_self ht))
    have ht₀' : t₀ ∈ Ioo c' d' := ⟨by dsimp [c']; linarith, by dsimp [d']; linarith⟩
    obtain ⟨rf, hrf, _, hres_f⟩ :=
      exists_Ioo_right_mem_lambdaSetWith_of_isStrictPrevTwoPositiveWith (zeroCount (φ t₀))
        δ hδ c' d' hc'd' A hA_c' hA_Icc φ hφ_c' hφ_d' t₀ ht₀' hφ₀ le_rfl
    have hfwd_wrap : ∀ (δ' : Fin n → ℝ) (_ : ∀ i, δ' i = 1 ∨ δ' i = -1)
        (c'' d'' : ℝ) (_ : c'' < d'') (A' : ℝ → Matrix (Fin n) (Fin n) ℝ)
        (_ : ContinuousOn A' (Icc c'' d''))
        (_ : ∀ t ∈ Icc c'' d'', IsStrictPrevTwoPositiveWith δ' (A' t))
        (φ' : ℝ → Fin n → ℝ) (_ : ContinuousOn φ' (Icc c'' d''))
        (_ : ∀ t ∈ Ioo c'' d'', HasDerivAt φ' ((A' t).mulVec (φ' t)) t)
        (s₀ : ℝ) (_ : s₀ ∈ Ioo c'' d'') (_ : φ' s₀ ≠ 0)
        (_ : zeroCount (φ' s₀) ≤ zeroCount (φ t₀)),
        ∃ r > 0, Ioo s₀ (s₀ + r) ⊆ Ioo c'' d'' ∧
          ∀ t ∈ Ioo s₀ (s₀ + r), φ' t ∈ lambdaSetWith δ' ∧
            sigmaWith δ' (φ' t) = sigmaMinWith δ' (φ' s₀) :=
      fun δ' hδ' c'' d'' hc''d'' A' hA'_c hA' φ' hφ'_c hφ'_d s₀ hs₀ hφ'₀ _ ↦
        exists_Ioo_right_mem_lambdaSetWith_of_isStrictPrevTwoPositiveWith (zeroCount (φ' s₀))
          δ' hδ' c'' d'' hc''d'' A' hA'_c hA' φ' hφ'_c hφ'_d s₀ hs₀ hφ'₀ le_rfl
    obtain ⟨rb, hrb, _, hres_b⟩ :=
      exists_backward_right_from_forward hδ hc'd' hA_c' hA_Icc hφ_c' hφ_d' ht₀' hφ₀ hfwd_wrap
    let r := min (min rf rb) (η / 2)
    have hr : 0 < r := lt_min (lt_min hrf hrb) (half_pos hη)
    refine ⟨r, hr,
      fun t ht ↦ hsub_Icc
        ⟨by dsimp [c']; linarith [ht.1, min_le_right (min rf rb) (η / 2)],
         by dsimp [d']; linarith [ht.2, min_le_right (min rf rb) (η / 2)]⟩,
      fun t ht ↦ hres_f t
        ⟨ht.1, by linarith [ht.2, min_le_left rf rb, min_le_left (min rf rb) (η / 2)]⟩,
      fun t ht ↦ hres_b t
        ⟨by linarith [ht.1, min_le_right rf rb, min_le_left (min rf rb) (η / 2)], ht.2⟩⟩
  · have hev_next : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo c d ∧
        ∀ i : Fin n, 0 < δ (ODE.cyclicNext i) * A t i (ODE.cyclicNext i) := by
      have hIoo_t₀ : ∀ᶠ t in 𝓝 t₀, t ∈ Ioo c d := isOpen_Ioo.mem_nhds ht₀
      refine hIoo_t₀.and (Filter.eventually_all.mpr fun i ↦ ?_)
      have hcont_e : ContinuousAt (fun t : ℝ ↦ δ (ODE.cyclicNext i) * A t i (ODE.cyclicNext i))
          t₀ :=
        continuousAt_const.mul
          ((evalMatEntry n i (ODE.cyclicNext i)).continuous.continuousAt.comp hA_cAt)
      exact hcont_e.eventually
        (isOpen_Ioi.mem_nhds ((isStrictNextTwoPositiveWith_iff.mp hnext₀).2 i))
    obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhds_iff.mp hev_next
    let c' := t₀ - η / 2
    let d' := t₀ + η / 2
    have hc'd' : c' < d' := by dsimp [c', d']; linarith
    have hsub_ball' : Icc c' d' ⊆ Metric.ball t₀ η := fun t ht ↦ Metric.mem_ball.mpr <| by
      rw [Real.dist_eq]; dsimp [c', d'] at ht
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have hsub_Icc : Icc c' d' ⊆ Ioo c d := fun t ht ↦ (hη_ball (hsub_ball' ht)).1
    have hA_Icc : ∀ t ∈ Icc c' d', IsStrictNextTwoPositiveWith δ (A t) := fun t ht ↦
      isStrictNextTwoPositiveWith_iff.mpr ⟨hA2 t (hsub_Icc ht), (hη_ball (hsub_ball' ht)).2⟩
    have hA_c' : ContinuousOn A (Icc c' d') := hA_cont.mono hsub_Icc
    have hφ_c' : ContinuousOn φ (Icc c' d') := hφ_cont.mono hsub_Icc
    have hφ_d' : ∀ t ∈ Ioo c' d', HasDerivAt φ ((A t).mulVec (φ t)) t :=
      fun t ht ↦ hφ_deriv t (hsub_Icc (Ioo_subset_Icc_self ht))
    have ht₀' : t₀ ∈ Ioo c' d' := ⟨by dsimp [c']; linarith, by dsimp [d']; linarith⟩
    obtain ⟨rf, hrf, _, hres_f⟩ :=
      exists_Ioo_right_mem_lambdaSetWith_of_isStrictNextTwoPositiveWith hδ hc'd' hA_c' hA_Icc
        hφ_c' hφ_d' ht₀' hφ₀
    let δ' := -δ
    let A' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ -A (-τ)
    let φ' : ℝ → Fin n → ℝ := fun τ ↦ φ (-τ)
    have hδ' : ∀ i : Fin n, δ' i = 1 ∨ δ' i = -1 := fun i ↦ by
      rcases hδ i with h | h
      · exact Or.inr (by simp [δ', h])
      · exact Or.inl (by simp [δ', h])
    have hmaps_cc : MapsTo Neg.neg (Icc (-d') (-c')) (Icc c' d') := fun τ hτ ↦
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hA'_c : ContinuousOn A' (Icc (-d') (-c')) :=
      (hA_c'.comp continuousOn_neg hmaps_cc).neg
    have hA'_Icc : ∀ τ ∈ Icc (-d') (-c'), IsStrictNextTwoPositiveWith δ' (A' τ) := fun τ hτ ↦
      (isStrictNextTwoPositiveWith_neg δ (A (-τ))).mpr (hA_Icc (-τ) (hmaps_cc hτ))
    have hφ'_c : ContinuousOn φ' (Icc (-d') (-c')) := hφ_c'.comp continuousOn_neg hmaps_cc
    have hφ'_d : ∀ τ ∈ Ioo (-d') (-c'), HasDerivAt φ' ((A' τ).mulVec (φ' τ)) τ :=
      fun τ hτ ↦ by
        have hτ_Ioo : -τ ∈ Ioo c' d' := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
        have hc := (hφ_d' (-τ) hτ_Ioo).scomp τ (hasDerivAt_neg τ)
        have hsmul : (-1 : ℝ) • ((A (-τ)).mulVec (φ (-τ))) = (A' τ).mulVec (φ' τ) := by
          ext i; simp [A', φ', Matrix.mulVec, dotProduct]
        exact hc.congr_deriv (by simpa using hsmul)
    have ht₀'' : -t₀ ∈ Ioo (-d') (-c') := ⟨by linarith [ht₀'.2], by linarith [ht₀'.1]⟩
    have hφ'₀ : φ' (-t₀) ≠ 0 := by simpa [φ'] using hφ₀
    obtain ⟨rb, hrb, _, hres_b_neg⟩ :=
      exists_Ioo_right_mem_lambdaSetWith_of_isStrictNextTwoPositiveWith hδ' (by linarith)
        hA'_c hA'_Icc hφ'_c hφ'_d ht₀'' hφ'₀
    have hres_b : ∀ t ∈ Ioo (t₀ - rb) t₀,
        φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMaxWith δ (φ t₀) := fun t ht ↦ by
      have hm : -t ∈ Ioo (-t₀) (-t₀ + rb) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨hlam', hsig'⟩ := hres_b_neg (-t) hm
      have hlam : φ t ∈ lambdaSetWith δ := by
        have h1 : φ t = φ' (-t) := by simp [φ']
        rw [h1]; exact (lambdaSetWith_neg δ) ▸ hlam'
      have hδne : ∀ i : Fin n, δ i ≠ 0 := fun i ↦ by rcases hδ i with h | h <;> norm_num [h]
      have hneg_sig := sigmaWith_neg_feedback_of_mem_lambdaSetWith hδne hlam
      have hneg_min := sigmaMinWith_neg_feedback hδne (φ t₀)
      have h1 : sigmaWith δ' (φ' (-t)) = sigmaWith (-δ) (φ t) := by simp [δ', φ']
      have h2 : sigmaMinWith δ' (φ' (-t₀)) = sigmaMinWith (-δ) (φ t₀) := by simp [δ', φ']
      rw [h1, h2, hneg_min] at hsig'
      have hsum : sigmaWith (-δ) (φ t) = n - sigmaWith δ (φ t) := by omega
      rw [hsum] at hsig'
      have hb1 : sigmaWith δ (φ t) ≤ n := sigmaWith_le_n δ (φ t)
      have hb2 : sigmaMaxWith δ (φ t₀) ≤ n := sigmaMaxWith_le_n δ (φ t₀)
      exact ⟨hlam, by omega⟩
    let r := min (min rf rb) (η / 2)
    have hr : 0 < r := lt_min (lt_min hrf hrb) (half_pos hη)
    refine ⟨r, hr,
      fun t ht ↦ hsub_Icc
        ⟨by dsimp [c']; linarith [ht.1, min_le_right (min rf rb) (η / 2)],
         by dsimp [d']; linarith [ht.2, min_le_right (min rf rb) (η / 2)]⟩,
      fun t ht ↦ hres_f t
        ⟨ht.1, by linarith [ht.2, min_le_left rf rb, min_le_left (min rf rb) (η / 2)]⟩,
      fun t ht ↦ hres_b t
        ⟨by linarith [ht.1, min_le_right rf rb, min_le_left (min rf rb) (η / 2)], ht.2⟩⟩

end LocalStronglyTwoPositive

end Papers.arxiv_2401_08137
