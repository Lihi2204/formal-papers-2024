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

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Basic

/-!
# Converse of Sign-Variation Monotonicity (Proposition 3.3 Repaired `(ii) ⇒ (i)`)

This module formalizes the repaired converse of Proposition `\ref{th-monotone of NmM}` in
Section 3 of Gao–Zhou (`arXiv:2401.08137`, `main.tex` L429–449, L783–867):

1. **Non-strict cyclic `2`-positivity (`isTwoPositiveWith_of_converse_drop`)**:
   Whenever every nontrivial solution `φ` on `(a, b)` satisfies the sign-variation drop condition
   at `t₀ ∈ (a, b)` for `3 ≤ n`, `A(t)` satisfies `IsTwoPositiveWith δ (A t)` at every
   `t ∈ (a, b)`.
2. **Open dense irreducibility (`prop3_3_converse`, `prop3_3_converse_feedbackSign`)**:
   In addition to `IsTwoPositiveWith δ (A t)` on `(a, b)`, every proper nonempty subset
   `S : Finset (Fin n)` has an open and dense active coupling locus
   `{t ∈ (a, b) | ∃ i ∈ S, ∃ j ∉ S, A t i j ≠ 0}` in `(a, b)`.

## Main declarations

- `Papers.«arxiv-2401.08137».prop3_3_converse`: repaired converse `(ii) ⇒` `IsTwoPositiveWith`
  everywhere plus open dense irreducibility on `(a, b)` for `3 ≤ n`.
- `Papers.«arxiv-2401.08137».prop3_3_converse_feedbackSign`: specialization of
  `prop3_3_converse` to `feedbackSign` (`IsTwoPositiveMatrix`, `lambdaSet`, `sigma`, `sigmaMin`,
  `sigmaMax`).

## Source correspondence

Corresponds to `main.tex` (Section 3, L429–449, L783–867):
`\label{th-monotone of NmM}` converse direction `(ii) ⇒ (i)`.

## Formalization notes

- Proposition `\ref{th-monotone of NmM}` (`main.tex` L429–449, L783–867) states `(ii) ⇒ (i)`
  verbatim, which fails for `n = 2` (diagonal/constant cyclic entries) and for `n ≥ 3` cyclic
  matrices where two non-opposite directed edges vanish (e.g. `A = ![![0,0,-1], ![0,0,1],
  ![-1,1,0]]` for `n = 3`, which is everywhere `2`-positive and irreducible yet `∏ prev +
  ∏ next =
  0`; see `Counterexamples.lean` and `README.md#formalization-notes`). `prop3_3_converse`
  establishes the
  sharp valid converse for `3 ≤ n`: `IsTwoPositiveWith` everywhere plus open dense irreducibility.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Set Topology
open scoped Matrix

section Prop33Converse

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private lemma global_sol_on_Ioo {a b t₀ : ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : ContinuousOn A (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b) (x₀ : Fin n → ℝ) :
    ∃ φ : ℝ → Fin n → ℝ,
      ContinuousOn φ (Ioo a b) ∧ φ t₀ = x₀ ∧
      ∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t := by
  let c : ℕ → ℝ := fun k ↦ t₀ - (t₀ - a) * (1 - 1 / (k + 2 : ℝ))
  let d : ℕ → ℝ := fun k ↦ t₀ + (b - t₀) * (1 - 1 / (k + 2 : ℝ))
  have hc_lt_t₀ : ∀ k : ℕ, c k < t₀ := fun k ↦ by
    have h1 : (0 : ℝ) < 1 - 1 / (k + 2 : ℝ) := by
      have hk : (2 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hdiv : 1 / (k + 2 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    have ha : 0 < t₀ - a := sub_pos.mpr ht₀.1
    dsimp [c]
    linarith [mul_pos ha h1]
  have ht₀_lt_d : ∀ k : ℕ, t₀ < d k := fun k ↦ by
    have h1 : (0 : ℝ) < 1 - 1 / (k + 2 : ℝ) := by
      have hk : (2 : ℝ) ≤ (k + 2 : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
      have hdiv : 1 / (k + 2 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk
      linarith
    have hb : 0 < b - t₀ := sub_pos.mpr ht₀.2
    dsimp [d]
    linarith [mul_pos hb h1]
  have hsub_k : ∀ k : ℕ, Icc (c k) (d k) ⊆ Ioo a b := fun k s hs ↦ by
    have hk_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have h1_lt : 1 - 1 / (k + 2 : ℝ) < 1 := sub_lt_self 1 (one_div_pos.mpr hk_pos)
    have ha : 0 < t₀ - a := sub_pos.mpr ht₀.1
    have hb : 0 < b - t₀ := sub_pos.mpr ht₀.2
    have hca : a < c k := by dsimp [c]; nlinarith
    have hdb : d k < b := by dsimp [d]; nlinarith
    exact ⟨lt_of_lt_of_le hca hs.1, lt_of_le_of_lt hs.2 hdb⟩
  have hcd_le : ∀ k : ℕ, c k ≤ d k := fun k ↦ ((hc_lt_t₀ k).trans (ht₀_lt_d k)).le
  have hmono : ∀ {k m : ℕ}, k ≤ m → Icc (c k) (d k) ⊆ Icc (c m) (d m) := fun {k m} hkm s hs ↦ by
    have hk_pos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have hkm_r : (k + 2 : ℝ) ≤ (m + 2 : ℝ) := by exact_mod_cast (Nat.add_le_add_right hkm 2)
    have hdiv : 1 / (m + 2 : ℝ) ≤ 1 / (k + 2 : ℝ) := one_div_le_one_div_of_le hk_pos hkm_r
    have ha : 0 < t₀ - a := sub_pos.mpr ht₀.1
    have hb : 0 < b - t₀ := sub_pos.mpr ht₀.2
    have hcm : c m ≤ c k := by dsimp [c]; nlinarith
    have hdm : d k ≤ d m := by dsimp [d]; nlinarith
    exact ⟨hcm.trans hs.1, hs.2.trans hdm⟩
  have hex : ∀ t ∈ Ioo a b, ∃ k : ℕ, t ∈ Ioo (c k) (d k) := fun t ht ↦ by
    have ha : 0 < t₀ - a := sub_pos.mpr ht₀.1
    have hb : 0 < b - t₀ := sub_pos.mpr ht₀.2
    let δ := min ((t - a) / (t₀ - a)) ((b - t) / (b - t₀))
    have hδ_pos : 0 < δ := lt_min (div_pos (sub_pos.mpr ht.1) ha) (div_pos (sub_pos.mpr ht.2) hb)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
    have hk_lt : 1 / (k + 2 : ℝ) < δ := by
      have h1 : (1 : ℝ) / (k + 2 : ℝ) < 1 / (k + 1 : ℝ) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact h1.trans hk
    have hk1 : 1 / (k + 2 : ℝ) < (t - a) / (t₀ - a) := hk_lt.trans_le (min_le_left _ _)
    have hk2 : 1 / (k + 2 : ℝ) < (b - t) / (b - t₀) := hk_lt.trans_le (min_le_right _ _)
    have hct : c k < t := by
      dsimp [c]
      rw [lt_div_iff₀ ha] at hk1
      linarith
    have htd : t < d k := by
      dsimp [d]
      rw [lt_div_iff₀ hb] at hk2
      linarith
    exact ⟨k, hct, htd⟩
  let Φ : ℕ → ℝ → Fin n → ℝ := fun k t ↦ linearPropagatorSol A (c k) (d k) (hcd_le k) t₀ t x₀
  have hΦ_agree : ∀ {k m : ℕ}, k ≤ m → ∀ t ∈ Icc (c k) (d k), Φ m t = Φ k t := by
    intro k m hkm t ht
    have hψ_cont : Continuous (Φ m) :=
      (continuous_linearPropagatorSol_param (hcd_le m) (hA_cont.mono (hsub_k m))).comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hψ_deriv : ∀ s ∈ Ioo (c k) (d k), HasDerivAt (Φ m) ((A s).mulVec (Φ m s)) s :=
      fun s hs ↦ hasDerivAt_linearPropagatorSol (hcd_le m) (hA_cont.mono (hsub_k m)) t₀
        (hmono hkm (Ioo_subset_Icc_self hs)) x₀
    have ht₀_k : t₀ ∈ Icc (c k) (d k) := ⟨(hc_lt_t₀ k).le, (ht₀_lt_d k).le⟩
    have heq := eq_linearPropagatorSol_of_hasDerivAt (hcd_le k) (hA_cont.mono (hsub_k k))
      hψ_cont.continuousOn hψ_deriv ht₀_k ht
    have hself : Φ m t₀ = x₀ :=
      linearPropagatorSol_self (hcd_le m) (hA_cont.mono (hsub_k m)) t₀ x₀
    dsimp [Φ] at heq hself ⊢
    rwa [hself] at heq
  have hΦ_indep : ∀ k₁ k₂ : ℕ, ∀ t ∈ Ioo (c k₁) (d k₁), t ∈ Ioo (c k₂) (d k₂) →
      Φ k₁ t = Φ k₂ t := fun k₁ k₂ t ht₁ ht₂ ↦ by
    have h1 := hΦ_agree (le_max_left k₁ k₂) t (Ioo_subset_Icc_self ht₁)
    have h2 := hΦ_agree (le_max_right k₁ k₂) t (Ioo_subset_Icc_self ht₂)
    exact h1.symm.trans h2
  classical
  let φ : ℝ → Fin n → ℝ := fun t ↦ if ht : t ∈ Ioo a b then Φ (Nat.find (hex t ht)) t else 0
  have hφ_eq : ∀ k : ℕ, ∀ t ∈ Ioo (c k) (d k), φ t = Φ k t := fun k t ht ↦ by
    have ht_ab : t ∈ Ioo a b := hsub_k k (Ioo_subset_Icc_self ht)
    simp only [φ, ht_ab, ↓reduceDIte]
    exact hΦ_indep _ k t (Nat.find_spec (hex t ht_ab)) ht
  have hφ_deriv : ∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t := fun t ht ↦ by
    obtain ⟨k, hk⟩ := hex t ht
    have hderiv_k := hasDerivAt_linearPropagatorSol (hcd_le k) (hA_cont.mono (hsub_k k)) t₀
      (Ioo_subset_Icc_self hk) x₀
    have hev : φ =ᶠ[𝓝 t] Φ k := by
      filter_upwards [isOpen_Ioo.mem_nhds hk] with s hs
      exact hφ_eq k s hs
    exact (hderiv_k.congr_of_eventuallyEq hev).congr_deriv
      (congrArg (A t).mulVec (hφ_eq k t hk).symm)
  refine ⟨φ, fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt, ?_, hφ_deriv⟩
  have ht₀_0 : t₀ ∈ Ioo (c 0) (d 0) := ⟨hc_lt_t₀ 0, ht₀_lt_d 0⟩
  rw [hφ_eq 0 t₀ ht₀_0]
  exact linearPropagatorSol_self (hcd_le 0) (hA_cont.mono (hsub_k 0)) t₀ x₀

private lemma single_zero_right_sign_of_sigmaMinWith (hn : 3 ≤ n) {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {i : Fin n} {x₀ y : Fin n → ℝ}
    (hx₀_i : x₀ i = 0) (hx₀_oth : ∀ j : Fin n, j ≠ i → x₀ j ≠ 0)
    (hx₀_bad : 0 < δ i * δ (ODE.cyclicNext i) * x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i))
    (hy_lam : y ∈ lambdaSetWith δ) (hy_pres : PreservesNonzeroSigns x₀ y)
    (hy_min : sigmaWith δ y = sigmaMinWith δ x₀) :
    0 < δ i * x₀ (ODE.cyclicPrev i) * y i := by
  have hδne : ∀ j : Fin n, δ j ≠ 0 := fun j ↦ by rcases hδ j with h | h <;> norm_num [h]
  have hne_pk : ODE.cyclicPrev i ≠ i := cyclicPrev_ne_self (by omega) i
  have hne_nk : ODE.cyclicNext i ≠ i := cyclicNext_ne_self (by omega) i
  have hprev_nz : x₀ (ODE.cyclicPrev i) ≠ 0 := hx₀_oth _ hne_pk
  have hnext_nz : x₀ (ODE.cyclicNext i) ≠ 0 := hx₀_oth _ hne_nk
  have hy_prev_pos : 0 < x₀ (ODE.cyclicPrev i) * y (ODE.cyclicPrev i) := hy_pres.apply hprev_nz
  have hy_next_pos : 0 < x₀ (ODE.cyclicNext i) * y (ODE.cyclicNext i) := hy_pres.apply hnext_nz
  have hy_prev_nz : y (ODE.cyclicPrev i) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hy_prev_pos; exact lt_irrefl _ hy_prev_pos
  have hy_next_nz : y (ODE.cyclicNext i) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hy_next_pos; exact lt_irrefl _ hy_next_pos
  have hy_prod_pos :
      0 < δ i * δ (ODE.cyclicNext i) * y (ODE.cyclicNext i) * y (ODE.cyclicPrev i) := by
    have hmul :
        (x₀ (ODE.cyclicNext i) * y (ODE.cyclicNext i)) *
          (x₀ (ODE.cyclicPrev i) * y (ODE.cyclicPrev i)) *
          (δ i * δ (ODE.cyclicNext i) * y (ODE.cyclicNext i) * y (ODE.cyclicPrev i)) =
        (y (ODE.cyclicNext i) ^ 2 * y (ODE.cyclicPrev i) ^ 2) *
          (δ i * δ (ODE.cyclicNext i) * x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i)) := by
      ring
    have hp1 := mul_pos hy_next_pos hy_prev_pos
    have hp2 := mul_pos (mul_pos (sq_pos_of_ne_zero hy_next_nz) (sq_pos_of_ne_zero hy_prev_nz))
      hx₀_bad
    rw [← hmul] at hp2
    exact (mul_pos_iff.mp hp2).elim (fun h ↦ h.2) (fun h ↦ absurd h.1 hp1.not_gt)
  have hy_i_nz : y i ≠ 0 := fun h ↦ by
    have hlt := mem_lambdaSetWith_iff.mp hy_lam i h
    linarith
  have hy_O : y ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
    by_cases hj : j = i
    · rwa [hj]
    · have hp := hy_pres.apply (hx₀_oth j hj)
      intro h0; rw [h0, mul_zero] at hp; exact lt_irrefl _ hp
  have hne0 : δ i * x₀ (ODE.cyclicPrev i) * y i ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hδne i) hprev_nz) hy_i_nz
  by_contra hnot
  have hneg : δ i * x₀ (ODE.cyclicPrev i) * y i < 0 :=
    lt_of_le_of_ne (not_lt.mp hnot) hne0
  let y' : Fin n → ℝ := fun j ↦ if j = i then -y i else y j
  have hy'_O : y' ∈ nonZeroSet := mem_nonZeroSet_iff.mpr fun j ↦ by
    dsimp [y']; split_ifs with h
    · exact neg_ne_zero.mpr hy_i_nz
    · exact mem_nonZeroSet_iff.mp hy_O j
  have hy'_pres : PreservesNonzeroSigns x₀ y' := preservesNonzeroSigns_iff.mpr fun j hj ↦ by
    have hji : j ≠ i := fun h ↦ hj (h ▸ hx₀_i)
    dsimp [y']; simp only [hji, ↓reduceIte]
    exact hy_pres.apply hj
  have ha_neg : δ i * y i * y (ODE.cyclicPrev i) < 0 := by
    have hmul : x₀ (ODE.cyclicPrev i) ^ 2 * (δ i * y i * y (ODE.cyclicPrev i)) =
        (δ i * x₀ (ODE.cyclicPrev i) * y i) * (x₀ (ODE.cyclicPrev i) * y (ODE.cyclicPrev i)) := by
      ring
    have hr := mul_neg_of_neg_of_pos hneg hy_prev_pos
    rw [← hmul] at hr
    exact (mul_neg_iff.mp hr).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.1 (sq_pos_of_ne_zero hprev_nz).not_gt)
  have hb_neg : δ (ODE.cyclicNext i) * y (ODE.cyclicNext i) * y i < 0 := by
    have hprod :
        (δ i * y i * y (ODE.cyclicPrev i)) * (δ (ODE.cyclicNext i) * y (ODE.cyclicNext i) * y i) =
          (δ i * δ (ODE.cyclicNext i) * y (ODE.cyclicNext i) * y (ODE.cyclicPrev i)) * y i ^ 2 := by
      ring
    have hp := mul_pos hy_prod_pos (sq_pos_of_ne_zero hy_i_nz)
    rw [← hprod] at hp
    exact (mul_pos_iff.mp hp).elim (fun h ↦ absurd h.1 ha_neg.not_gt) (fun h ↦ h.2)
  have hsig_lt : sigmaWith δ y' < sigmaWith δ y := by
    classical
    rw [sigmaWith_eq_card_le_zero_of_mem_nonZeroSet δ hy'_O hδne,
      sigmaWith_eq_card_le_zero_of_mem_nonZeroSet δ hy_O hδne]
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji
        have hy'i : y' j = -y j := by simp [y']
        have hy'p : y' (ODE.cyclicPrev j) = y (ODE.cyclicPrev j) := by simp [y', hne_pk]
        rw [hy'i, hy'p] at hj
        linarith
      · by_cases hjn : j = ODE.cyclicNext i
        · subst hjn
          have hy'n : y' (ODE.cyclicNext i) = y (ODE.cyclicNext i) := by simp [y', hne_nk]
          have hy'p : y' (ODE.cyclicPrev (ODE.cyclicNext i)) = -y i := by
            rw [ODE.cyclicPrev_cyclicNext]; simp [y']
          rw [hy'n, hy'p] at hj
          linarith
        · have hj_prev : ODE.cyclicPrev j ≠ i := fun h ↦
            hjn (by have := congrArg ODE.cyclicNext h; rwa [ODE.cyclicNext_cyclicPrev] at this)
          have hy'j : y' j = y j := by simp [y', hji]
          have hy'p : y' (ODE.cyclicPrev j) = y (ODE.cyclicPrev j) := by simp [y', hj_prev]
          rwa [hy'j, hy'p] at hj
    · have hi_mem :
          i ∈ Finset.univ.filter (fun j : Fin n ↦ δ j * y j * y (ODE.cyclicPrev j) ≤ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, ha_neg.le⟩
      rw [← heq] at hi_mem
      have hi_le := (Finset.mem_filter.mp hi_mem).2
      have hy'i : y' i = -y i := by simp [y']
      have hy'p : y' (ODE.cyclicPrev i) = y (ODE.cyclicPrev i) := by simp [y', hne_pk]
      rw [hy'i, hy'p] at hi_le
      linarith
  have hmin_le : sigmaMinWith δ x₀ ≤ sigmaWith δ y' :=
    sigmaMinWith_le_sigmaWith_of_preservesNonzeroSigns hy'_O hy'_pres
  omega

private lemma isTwoPositiveWith_of_converse_drop (hn : 3 ≤ n) {a b : ℝ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : ContinuousOn A (Ioo a b))
    (h_drop : ∀ (t₀ : ℝ), t₀ ∈ Ioo a b → ∀ (x₀ : Fin n → ℝ), x₀ ≠ 0 → x₀ ∉ lambdaSetWith δ →
      ∀ (φ : ℝ → Fin n → ℝ), ContinuousOn φ (Ioo a b) →
        (∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t) → φ t₀ = x₀ →
        ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b ∧
          (∀ t ∈ Ioo t₀ (t₀ + r),
            φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMinWith δ x₀) ∧
          (∀ t ∈ Ioo (t₀ - r) t₀,
            φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMaxWith δ x₀)) :
    ∀ t ∈ Ioo a b, IsTwoPositiveWith δ (A t) := by
  have hδsq : ∀ i : Fin n, δ i * δ i = 1 := fun i ↦ by rcases hδ i with h | h <;> simp [h]
  have hderiv_nonneg : ∀ (t₀ : ℝ), t₀ ∈ Ioo a b → ∀ (i : Fin n) (x₀ : Fin n → ℝ),
      x₀ i = 0 → (∀ j : Fin n, j ≠ i → x₀ j ≠ 0) →
      0 < δ i * δ (ODE.cyclicNext i) * x₀ (ODE.cyclicNext i) * x₀ (ODE.cyclicPrev i) →
      0 ≤ δ i * x₀ (ODE.cyclicPrev i) * ((A t₀).mulVec x₀ i) := by
    intro t₀ ht₀ i x₀ hx₀_i hx₀_oth hx₀_bad
    have hne_pk : ODE.cyclicPrev i ≠ i := cyclicPrev_ne_self (by omega) i
    have hx₀_nz : x₀ ≠ 0 := fun h ↦ hx₀_oth _ hne_pk (congrFun h _)
    have hx₀_nlam : x₀ ∉ lambdaSetWith δ := fun h ↦ by
      have hlt := mem_lambdaSetWith_iff.mp h i hx₀_i
      linarith
    obtain ⟨φ, hφ_cont, hφ_init, hφ_deriv⟩ := global_sol_on_Ioo hA_cont ht₀ x₀
    obtain ⟨r, hr, _, hright, _⟩ := h_drop t₀ ht₀ x₀ hx₀_nz hx₀_nlam φ hφ_cont hφ_deriv hφ_init
    obtain ⟨r_p, hr_p, hpres_ball⟩ := exists_ball_preservesNonzeroSigns x₀
    have hφ_cAt : ContinuousAt φ t₀ := hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)
    have hball_nhds : Metric.ball x₀ r_p ∈ 𝓝 (φ t₀) := by
      rw [hφ_init]; exact Metric.ball_mem_nhds x₀ hr_p
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hφ_cAt hball_nhds)
    have h_pos_ev : ∀ t ∈ Ioo t₀ (t₀ + min r r₁),
        0 < δ i * x₀ (ODE.cyclicPrev i) * φ t i := fun t ht ↦ by
      have ht_r : t ∈ Ioo t₀ (t₀ + r) :=
        ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith [min_le_left r r₁])⟩
      have ht_ball : t ∈ Metric.ball t₀ r₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
        linarith [ht.2, min_le_right r r₁]
      obtain ⟨hlam_t, hsig_t⟩ := hright t ht_r
      have hφ_ball : φ t ∈ Metric.ball x₀ r_p := hball₁ ht_ball
      exact single_zero_right_sign_of_sigmaMinWith hn hδ hx₀_i hx₀_oth hx₀_bad hlam_t
        (hpres_ball (φ t) hφ_ball) hsig_t
    let g : ℝ → ℝ := fun t ↦ δ i * x₀ (ODE.cyclicPrev i) * φ t i
    have hg_deriv : HasDerivAt g (δ i * x₀ (ODE.cyclicPrev i) * ((A t₀).mulVec x₀ i)) t₀ := by
      let proj := ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i
      have hcoord : HasDerivAt (fun t ↦ φ t i) ((A t₀).mulVec (φ t₀) i) t₀ :=
        proj.hasFDerivAt.comp_hasDerivAt t₀ (hφ_deriv t₀ ht₀)
      have hc := hcoord.const_mul (δ i * x₀ (ODE.cyclicPrev i))
      rwa [hφ_init] at hc
    have hg₀ : g t₀ = 0 := by dsimp [g]; rw [hφ_init, hx₀_i, mul_zero]
    have hslope : Filter.Tendsto (slope g t₀) (𝓝[>] t₀)
        (𝓝 (δ i * x₀ (ODE.cyclicPrev i) * ((A t₀).mulVec x₀ i))) :=
      (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
        (nhdsWithin_mono t₀ fun _ (ht : t₀ < _) ↦ ne_of_gt ht)
    refine ge_of_tendsto hslope ?_
    refine eventually_nhdsWithin_iff.mpr ?_
    have hmem : Ioo (t₀ - min r r₁) (t₀ + min r r₁) ∈ 𝓝 t₀ :=
      Ioo_mem_nhds (by linarith [lt_min hr hr₁]) (by linarith [lt_min hr hr₁])
    refine Filter.mem_of_superset hmem fun t ht (ht_gt : t₀ < t) ↦ ?_
    have ht_mem : t ∈ Ioo t₀ (t₀ + min r r₁) := ⟨ht_gt, ht.2⟩
    have hgt_0 : 0 < g t := h_pos_ev t ht_mem
    rw [slope_def_field, hg₀, sub_zero]
    exact (div_pos hgt_0 (sub_pos.mpr ht_gt)).le
  intro t₀ ht₀
  have hzero : ∀ i j : Fin n, j ≠ i → j ≠ ODE.cyclicPrev i → j ≠ ODE.cyclicNext i →
      A t₀ i j = 0 := by
    intro i j hij hprev hnext
    have hne_np : ODE.cyclicNext i ≠ ODE.cyclicPrev i := cyclicNext_ne_cyclicPrev hn i
    have hne_pk : ODE.cyclicPrev i ≠ i := cyclicPrev_ne_self (by omega) i
    have hne_nk : ODE.cyclicNext i ≠ i := cyclicNext_ne_self (by omega) i
    have hmul_c : ∀ R : ℝ, 0 < R →
        let x : ℝ → Fin n → ℝ := fun M k ↦
          if k = i then 0
          else if k = ODE.cyclicPrev i then 1
          else if k = ODE.cyclicNext i then δ i * δ (ODE.cyclicNext i)
          else if k = j then M
          else 1
        0 ≤ δ i * ((A t₀).mulVec (x R) i) ∧ 0 ≤ δ i * ((A t₀).mulVec (x (-R)) i) := by
      intro R hR x
      have hx_props : ∀ M : ℝ, M ≠ 0 →
          x M i = 0 ∧ (∀ k, k ≠ i → x M k ≠ 0) ∧
          0 < δ i * δ (ODE.cyclicNext i) * x M (ODE.cyclicNext i) * x M (ODE.cyclicPrev i) ∧
          x M (ODE.cyclicPrev i) = 1 := by
        intro M hM
        refine ⟨by simp [x], fun k hk ↦ ?_, ?_, ?_⟩
        · dsimp [x]; simp only [hk, ↓reduceIte]
          split_ifs
          · exact one_ne_zero
          · rcases hδ i with hdi | hdi <;> rcases hδ (ODE.cyclicNext i) with hdn | hdn <;>
              norm_num [hdi, hdn]
          · exact hM
          · exact one_ne_zero
        · have hx_n : x M (ODE.cyclicNext i) = δ i * δ (ODE.cyclicNext i) := by
            dsimp [x]; simp [hne_nk, hne_np]
          have hx_p : x M (ODE.cyclicPrev i) = 1 := by dsimp [x]; simp [hne_pk]
          rw [hx_n, hx_p]
          have heq : δ i * δ (ODE.cyclicNext i) * (δ i * δ (ODE.cyclicNext i)) * 1 =
              (δ i * δ i) * (δ (ODE.cyclicNext i) * δ (ODE.cyclicNext i)) := by ring
          rw [heq, hδsq i, hδsq (ODE.cyclicNext i), one_mul]
          exact one_pos
        · dsimp [x]; simp [hne_pk]
      obtain ⟨h1, h2, h3, h4⟩ := hx_props R hR.ne'
      obtain ⟨h1', h2', h3', h4'⟩ := hx_props (-R) (neg_ne_zero.mpr hR.ne')
      refine ⟨?_, ?_⟩
      · have hd := hderiv_nonneg t₀ ht₀ i (x R) h1 h2 h3
        rwa [h4, mul_one] at hd
      · have hd := hderiv_nonneg t₀ ht₀ i (x (-R)) h1' h2' h3'
        rwa [h4', mul_one] at hd
    let c₀ : ℝ := ∑ k ∈ Finset.univ.erase j,
      A t₀ i k *
        (if k = i then 0
        else if k = ODE.cyclicPrev i then 1
        else if k = ODE.cyclicNext i then δ i * δ (ODE.cyclicNext i)
        else 1)
    have hsplit : ∀ M : ℝ,
        (A t₀).mulVec (fun k ↦
          if k = i then 0
          else if k = ODE.cyclicPrev i then 1
          else if k = ODE.cyclicNext i then δ i * δ (ODE.cyclicNext i)
          else if k = j then M
          else 1) i = c₀ + A t₀ i j * M := fun M ↦ by
      rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hj_val : (if j = i then 0
          else if j = ODE.cyclicPrev i then 1
          else if j = ODE.cyclicNext i then δ i * δ (ODE.cyclicNext i)
          else if j = j then M else 1) = M := by
        simp [hij, hprev, hnext]
      rw [hj_val, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp only [hkj, ↓reduceIte]
    by_contra hA_nz
    have hpos_d : 0 < |δ i * A t₀ i j| := by
      have hδne : δ i ≠ 0 := by rcases hδ i with h | h <;> norm_num [h]
      exact abs_pos.mpr (mul_ne_zero hδne hA_nz)
    let R := (|δ i * c₀| + 1) / |δ i * A t₀ i j|
    have hR : 0 < R := div_pos (by positivity) hpos_d
    obtain ⟨hp, hm⟩ := hmul_c R hR
    rw [hsplit R, mul_add] at hp
    rw [hsplit (-R), mul_add] at hm
    have hbound1 : -(δ i * c₀) ≤ δ i * A t₀ i j * R := by linarith
    have hbound2 : -(δ i * c₀) ≤ -(δ i * A t₀ i j * R) := by linarith
    have h_abs_le : |δ i * A t₀ i j| * R ≤ |δ i * c₀| := by
      rw [← abs_of_pos hR, ← abs_mul, abs_le]
      exact ⟨by linarith [le_abs_self (δ i * c₀)], by linarith [le_abs_self (δ i * c₀)]⟩
    have h_eq : |δ i * A t₀ i j| * R = |δ i * c₀| + 1 := by
      dsimp [R]; exact mul_div_cancel₀ _ hpos_d.ne'
    linarith
  have h_eps : ∀ i : Fin n, ∀ ε : ℝ, 0 < ε →
      0 ≤ δ i * A t₀ i (ODE.cyclicPrev i) +
        ε * (δ (ODE.cyclicNext i) * A t₀ i (ODE.cyclicNext i)) := fun i ε hε ↦ by
    have hne_pk : ODE.cyclicPrev i ≠ i := cyclicPrev_ne_self (by omega) i
    have hne_nk : ODE.cyclicNext i ≠ i := cyclicNext_ne_self (by omega) i
    have hne_np : ODE.cyclicNext i ≠ ODE.cyclicPrev i := cyclicNext_ne_cyclicPrev hn i
    let x : Fin n → ℝ := fun k ↦
      if k = i then 0
      else if k = ODE.cyclicPrev i then 1
      else if k = ODE.cyclicNext i then ε * δ i * δ (ODE.cyclicNext i)
      else 1
    have h1 : x i = 0 := by simp [x]
    have h2 : ∀ k : Fin n, k ≠ i → x k ≠ 0 := fun k hk ↦ by
      dsimp [x]; simp only [hk, ↓reduceIte]
      split_ifs
      · exact one_ne_zero
      · exact mul_ne_zero (mul_ne_zero hε.ne' (by rcases hδ i with h | h <;> norm_num [h]))
          (by rcases hδ (ODE.cyclicNext i) with h | h <;> norm_num [h])
      · exact one_ne_zero
    have h3 : 0 < δ i * δ (ODE.cyclicNext i) * x (ODE.cyclicNext i) * x (ODE.cyclicPrev i) := by
      have hxn : x (ODE.cyclicNext i) = ε * δ i * δ (ODE.cyclicNext i) := by
        dsimp [x]; simp [hne_nk, hne_np]
      have hxp : x (ODE.cyclicPrev i) = 1 := by dsimp [x]; simp [hne_pk]
      rw [hxn, hxp]
      have heq : δ i * δ (ODE.cyclicNext i) * (ε * δ i * δ (ODE.cyclicNext i)) * 1 =
          ε * ((δ i * δ i) * (δ (ODE.cyclicNext i) * δ (ODE.cyclicNext i))) := by ring
      rw [heq, hδsq i, hδsq (ODE.cyclicNext i), one_mul, mul_one]
      exact hε
    have hd := hderiv_nonneg t₀ ht₀ i x h1 h2 h3
    have hxp : x (ODE.cyclicPrev i) = 1 := by dsimp [x]; simp [hne_pk]
    have hxn : x (ODE.cyclicNext i) = ε * δ i * δ (ODE.cyclicNext i) := by
      dsimp [x]; simp [hne_nk, hne_np]
    have hmv : (A t₀).mulVec x i = A t₀ i (ODE.cyclicPrev i) +
        ε * δ i * δ (ODE.cyclicNext i) * A t₀ i (ODE.cyclicNext i) := by
      rw [Matrix.mulVec, dotProduct]
      let S : Finset (Fin n) := {ODE.cyclicPrev i, ODE.cyclicNext i}
      have hzero_out : ∀ k ∈ Finset.univ, k ∉ S → A t₀ i k * x k = 0 := fun k _ hkS ↦ by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hkS
        by_cases hki : k = i
        · subst hki; simp [h1]
        · rw [hzero i k hki hkS.1 hkS.2, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) hzero_out, Finset.sum_pair hne_np.symm,
        hxp, hxn]
      ring
    rw [hxp, mul_one, hmv] at hd
    have hrew : δ i * (A t₀ i (ODE.cyclicPrev i) +
          ε * δ i * δ (ODE.cyclicNext i) * A t₀ i (ODE.cyclicNext i)) =
        δ i * A t₀ i (ODE.cyclicPrev i) +
          (δ i * δ i) * (ε * (δ (ODE.cyclicNext i) * A t₀ i (ODE.cyclicNext i))) := by ring
    rw [hrew, hδsq i, one_mul] at hd
    exact hd
  refine isTwoPositiveWith_iff.mpr ⟨hzero, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_contra hlt
    have hp : δ i * A t₀ i (ODE.cyclicPrev i) < 0 := not_le.mp hlt
    let q := δ (ODE.cyclicNext i) * A t₀ i (ODE.cyclicNext i)
    let ε := (-(δ i * A t₀ i (ODE.cyclicPrev i))) / (2 * (|q| + 1))
    have hε : 0 < ε := div_pos (by linarith) (by positivity)
    have hbound := h_eps i ε hε
    have hq_le : ε * q ≤ ε * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) hε.le
    have hq_lt : ε * |q| < (-(δ i * A t₀ i (ODE.cyclicPrev i))) / 2 := by
      have h1 : |q| < |q| + 1 := lt_add_one _
      have h2 : ε * |q| < ε * (|q| + 1) := mul_lt_mul_of_pos_left h1 hε
      have h3 : ε * (|q| + 1) = (-(δ i * A t₀ i (ODE.cyclicPrev i))) / 2 := by
        dsimp [ε]
        have hpos : (0 : ℝ) < |q| + 1 := by positivity
        field_simp [hpos.ne']
      linarith
    linarith
  · by_contra hlt
    have hq : δ (ODE.cyclicNext i) * A t₀ i (ODE.cyclicNext i) < 0 := not_le.mp hlt
    let p := δ i * A t₀ i (ODE.cyclicPrev i)
    let q := δ (ODE.cyclicNext i) * A t₀ i (ODE.cyclicNext i)
    let ε := (|p| + 1) / (-q)
    have hε : 0 < ε := div_pos (by positivity) (by linarith)
    have hbound := h_eps i ε hε
    have hnq : -q ≠ 0 := neg_ne_zero.mpr hq.ne
    have heq : ε * q = -(|p| + 1) := by
      calc ((|p| + 1) / (-q)) * q = -(((|p| + 1) / (-q)) * (-q)) := by ring
        _ = -(|p| + 1) := by rw [div_mul_cancel₀ _ hnq]
    change 0 ≤ p + ε * q at hbound
    rw [heq] at hbound
    linarith [le_abs_self p]

/-- Sharp converse of sign-variation monotonicity for `3 ≤ n`: the punctured sign-variation drop
property on `(a, b)` for a continuous matrix family `A` implies that `A t` is `2`-positive for `δ`
at every `t ∈ (a, b)` and that for every proper nonempty subset `S : Finset (Fin n)`, the active
coupling locus `{t ∈ (a, b) | ∃ i ∈ S, ∃ j ∉ S, A t i j ≠ 0}` is open and dense in `(a, b)`. -/
theorem prop3_3_converse (hn : 3 ≤ n) {a b : ℝ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : ContinuousOn A (Ioo a b))
    (h_drop : ∀ (t₀ : ℝ), t₀ ∈ Ioo a b → ∀ (x₀ : Fin n → ℝ), x₀ ≠ 0 → x₀ ∉ lambdaSetWith δ →
      ∀ (φ : ℝ → Fin n → ℝ), ContinuousOn φ (Ioo a b) →
        (∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t) → φ t₀ = x₀ →
        ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b ∧
          (∀ t ∈ Ioo t₀ (t₀ + r),
            φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMinWith δ x₀) ∧
          (∀ t ∈ Ioo (t₀ - r) t₀,
            φ t ∈ lambdaSetWith δ ∧ sigmaWith δ (φ t) = sigmaMaxWith δ x₀)) :
    (∀ t ∈ Ioo a b, IsTwoPositiveWith δ (A t)) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      let U := {t ∈ Ioo a b | ∃ i ∈ S, ∃ j ∉ S, A t i j ≠ 0}
      IsOpen U ∧ Ioo a b ⊆ closure U := by
  refine ⟨isTwoPositiveWith_of_converse_drop hn hδ hA_cont h_drop, fun S hS_ne hS_univ ↦ ?_⟩
  intro U
  have hU_open : IsOpen U := by
    let Mset : Set (Matrix (Fin n) (Fin n) ℝ) :=
      {M : Matrix (Fin n) (Fin n) ℝ | ∃ i ∈ S, ∃ j ∉ S, M i j ≠ 0}
    have hM_open : IsOpen Mset := by
      have heq : Mset = ⋃ i ∈ S, ⋃ j ∈ Finset.univ \ S,
          {M : Matrix (Fin n) (Fin n) ℝ | M i j ≠ 0} := by
        ext M
        simp [Mset]
      rw [heq]
      refine isOpen_biUnion fun i _ ↦ isOpen_biUnion fun j _ ↦ ?_
      exact isOpen_ne.preimage ((continuous_apply j).comp (continuous_apply i))
    have hU_eq : U = Ioo a b ∩ A ⁻¹' Mset := rfl
    rw [hU_eq]
    exact hA_cont.isOpen_inter_preimage isOpen_Ioo hM_open
  refine ⟨hU_open, fun t₀ ht₀ ↦ ?_⟩
  by_contra ht₀_cl
  have hopen_c : IsOpen (Ioo a b ∩ (closure U)ᶜ) :=
    isOpen_Ioo.inter isClosed_closure.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen_c t₀ ⟨ht₀, ht₀_cl⟩
  have hr_sub : Icc (t₀ - r / 2) (t₀ + r / 2) ⊆ Ioo a b ∩ (closure U)ᶜ := fun t ht ↦
    hball (Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have hzero_S : ∀ t ∈ Icc (t₀ - r / 2) (t₀ + r / 2), ∀ i ∈ S, ∀ j ∉ S, A t i j = 0 := by
    intro t ht i hi j hj
    by_contra hnz
    have htU : t ∈ U := ⟨(hr_sub ht).1, i, hi, j, hj, hnz⟩
    exact (hr_sub ht).2 (subset_closure htU)
  obtain ⟨i₀, hi₀⟩ := hS_ne
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, k ∉ S := by
    by_contra h; push Not at h
    exact hS_univ (Finset.eq_univ_iff_forall.mpr h)
  have hne_pk : ODE.cyclicPrev i₀ ≠ i₀ := cyclicPrev_ne_self (by omega) i₀
  have hne_nk : ODE.cyclicNext i₀ ≠ i₀ := cyclicNext_ne_self (by omega) i₀
  have hne_np : ODE.cyclicNext i₀ ≠ ODE.cyclicPrev i₀ := cyclicNext_ne_cyclicPrev hn i₀
  have hx₀_ex : ∃ x₀ : Fin n → ℝ, x₀ ≠ 0 ∧ (∀ i ∈ S, x₀ i = 0) ∧
      (x₀ ∉ lambdaSetWith δ) ∧
      ((ODE.cyclicNext i₀ ∈ S ∨ ODE.cyclicPrev i₀ ∈ S) ∨
        0 < δ i₀ * δ (ODE.cyclicNext i₀) * x₀ (ODE.cyclicNext i₀) * x₀ (ODE.cyclicPrev i₀)) := by
    by_cases h_adj : ODE.cyclicNext i₀ ∈ S ∨ ODE.cyclicPrev i₀ ∈ S
    · let x₀ : Fin n → ℝ := fun j ↦ if j ∈ S then 0 else 1
      refine ⟨x₀, fun h ↦ by have := congrFun h k₀; simp [x₀, hk₀] at this,
        fun i hi ↦ by simp [x₀, hi], ?_, Or.inl h_adj⟩
      intro hlam
      rcases h_adj with hnx | hpr
      · exact (adjacent_ne_zero_of_mem_lambdaSetWith hlam i₀).elim
          (fun hn0 ↦ hn0 (by simp [x₀, hi₀])) (fun hn0 ↦ hn0 (by simp [x₀, hnx]))
      · have h := adjacent_ne_zero_of_mem_lambdaSetWith hlam (ODE.cyclicPrev i₀)
        rw [ODE.cyclicNext_cyclicPrev] at h
        exact h.elim (fun hn0 ↦ hn0 (by simp [x₀, hpr])) (fun hn0 ↦ hn0 (by simp [x₀, hi₀]))
    · push Not at h_adj
      let x₀ : Fin n → ℝ := fun j ↦
        if j ∈ S then 0 else if j = ODE.cyclicNext i₀ then δ i₀ * δ (ODE.cyclicNext i₀) else 1
      have hxp : x₀ (ODE.cyclicPrev i₀) = 1 := by
        dsimp [x₀]; simp [h_adj.2, hne_np.symm]
      have hxn : x₀ (ODE.cyclicNext i₀) = δ i₀ * δ (ODE.cyclicNext i₀) := by
        dsimp [x₀]; simp [h_adj.1]
      have hx_bad :
          0 < δ i₀ * δ (ODE.cyclicNext i₀) * x₀ (ODE.cyclicNext i₀) * x₀ (ODE.cyclicPrev i₀) := by
        rw [hxn, hxp]
        have hsq : ∀ i : Fin n, δ i * δ i = 1 := fun i ↦ by rcases hδ i with h | h <;> simp [h]
        have heq : δ i₀ * δ (ODE.cyclicNext i₀) * (δ i₀ * δ (ODE.cyclicNext i₀)) * 1 =
            (δ i₀ * δ i₀) * (δ (ODE.cyclicNext i₀) * δ (ODE.cyclicNext i₀)) := by ring
        rw [heq, hsq i₀, hsq (ODE.cyclicNext i₀), one_mul]
        exact one_pos
      refine ⟨x₀, ?_, fun i hi ↦ by simp [x₀, hi], fun hlam ↦ ?_, Or.inr hx_bad⟩
      · intro h
        have := congrFun h (ODE.cyclicPrev i₀)
        rw [hxp] at this
        norm_num at this
      · have hlt := mem_lambdaSetWith_iff.mp hlam i₀ (by simp [x₀, hi₀])
        linarith
  obtain ⟨x₀, hx₀_nz, hx₀_S, hx₀_nlam, hx₀_dich⟩ := hx₀_ex
  obtain ⟨φ, hφ_cont, hφ_init, hφ_deriv⟩ := global_sol_on_Ioo hA_cont ht₀ x₀
  let c := t₀ - r / 2
  let d := t₀ + r / 2
  have hcd : c ≤ d := by dsimp [c, d]; linarith
  have hφ_S_zero : ∀ t ∈ Icc c d, ∀ i ∈ S, φ t i = 0 := by
    let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦
      Matrix.of fun i j ↦ if i ∈ S ∧ j ∈ S then A t i j else 0
    let y : ℝ → Fin n → ℝ := fun t i ↦ if i ∈ S then φ t i else 0
    have hB_cont : ContinuousOn B (Icc c d) := by
      change ContinuousOn (fun t (i j : Fin n) ↦ B t i j) (Icc c d)
      rw [continuousOn_pi]; intro i
      rw [continuousOn_pi]; intro j
      dsimp [B]
      split_ifs
      · exact ((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
          (hA_cont.mono fun t ht ↦ (hr_sub ht).1)
      · exact continuousOn_const
    have hy_cont : ContinuousOn y (Icc c d) := by
      rw [continuousOn_pi]; intro i
      dsimp [y]
      split_ifs
      · exact (continuous_apply i).comp_continuousOn (hφ_cont.mono fun t ht ↦ (hr_sub ht).1)
      · exact continuousOn_const
    have hy_deriv : ∀ t ∈ Ioo c d, HasDerivAt y ((B t).mulVec (y t)) t := fun t ht ↦ by
      rw [hasDerivAt_pi]; intro i
      by_cases hi : i ∈ S
      · let proj := ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i
        have hd : HasDerivAt (fun s ↦ φ s i) ((A t).mulVec (φ t) i) t :=
          proj.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t (hr_sub (Ioo_subset_Icc_self ht)).1)
        have heq_f : (fun s ↦ y s i) = fun s ↦ φ s i := funext fun s ↦ by simp [y, hi]
        have heq_rhs : (B t).mulVec (y t) i = (A t).mulVec (φ t) i := by
          rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ S
          · simp [B, y, hi, hj]
          · simp only [B, Matrix.of_apply, y, hi, hj, and_false, ↓reduceIte, mul_zero]
            rw [hzero_S t (Ioo_subset_Icc_self ht) i hi j hj, zero_mul]
        rw [heq_f, heq_rhs]
        exact hd
      · have heq_f : (fun s ↦ y s i) = fun _ ↦ 0 := funext fun s ↦ by simp [y, hi]
        have heq_rhs : (B t).mulVec (y t) i = 0 := by
          rw [Matrix.mulVec, dotProduct]
          exact Finset.sum_eq_zero fun j _ ↦ by simp [B, hi]
        rw [heq_f, heq_rhs]
        exact hasDerivAt_const t (0 : ℝ)
    have hy_t₀ : t₀ ∈ Icc c d := ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
    have hy₀ : y t₀ = 0 := by
      ext i; dsimp [y]; split_ifs with hi
      · rw [hφ_init, hx₀_S i hi]
      · rfl
    intro t ht i hi
    have hsol := eq_linearPropagatorSol_of_hasDerivAt hcd hB_cont hy_cont hy_deriv hy_t₀ ht
    dsimp only at hsol
    rw [hy₀, linearPropagatorSol_def, Matrix.mulVec_zero] at hsol
    simpa [y, hi] using congrFun hsol i
  obtain ⟨r', hr', _, hright, _⟩ := h_drop t₀ ht₀ x₀ hx₀_nz hx₀_nlam φ hφ_cont hφ_deriv hφ_init
  obtain ⟨r_p, hr_p, hpres_ball⟩ := exists_ball_preservesNonzeroSigns x₀
  have hφ_cAt : ContinuousAt φ t₀ := hφ_cont.continuousAt (isOpen_Ioo.mem_nhds ht₀)
  have hball_nhds : Metric.ball x₀ r_p ∈ 𝓝 (φ t₀) := by
    rw [hφ_init]; exact Metric.ball_mem_nhds x₀ hr_p
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hφ_cAt hball_nhds)
  have hr4 : 0 < r / 4 := by linarith
  let t_p := t₀ + min (r / 4) (min (r' / 2) (r₁ / 2))
  have ht_p_Icc : t_p ∈ Icc c d :=
    ⟨by dsimp [t_p, c]; linarith [lt_min hr4 (lt_min (half_pos hr') (half_pos hr₁))],
     by dsimp [t_p, d]; linarith [min_le_left (r / 4) (min (r' / 2) (r₁ / 2))]⟩
  have ht_p_r' : t_p ∈ Ioo t₀ (t₀ + r') :=
    ⟨by dsimp [t_p]; linarith [lt_min hr4 (lt_min (half_pos hr') (half_pos hr₁))],
     by dsimp [t_p]; linarith [((min_le_right (r / 4) (min (r' / 2) (r₁ / 2))).trans
        (min_le_left (r' / 2) (r₁ / 2)))]⟩
  have ht_p_ball : t_p ∈ Metric.ball t₀ r₁ := by
    rw [Metric.mem_ball, Real.dist_eq]; dsimp [t_p]
    have hmin_pos : 0 < min (r / 4) (min (r' / 2) (r₁ / 2)) :=
      lt_min hr4 (lt_min (half_pos hr') (half_pos hr₁))
    rw [add_sub_cancel_left, abs_of_pos hmin_pos]
    linarith [((min_le_right (r / 4) (min (r' / 2) (r₁ / 2))).trans
      (min_le_right (r' / 2) (r₁ / 2)))]
  have hlam_t : φ t_p ∈ lambdaSetWith δ := (hright t_p ht_p_r').1
  rcases hx₀_dich with (hnx | hpr) | hx₀_pos
  · exact (adjacent_ne_zero_of_mem_lambdaSetWith hlam_t i₀).elim
      (fun h ↦ h (hφ_S_zero t_p ht_p_Icc i₀ hi₀)) (fun h ↦ h (hφ_S_zero t_p ht_p_Icc _ hnx))
  · have h := adjacent_ne_zero_of_mem_lambdaSetWith hlam_t (ODE.cyclicPrev i₀)
    rw [ODE.cyclicNext_cyclicPrev] at h
    exact h.elim (fun h' ↦ h' (hφ_S_zero t_p ht_p_Icc _ hpr))
      (fun h' ↦ h' (hφ_S_zero t_p ht_p_Icc i₀ hi₀))
  · have hφ_ball : φ t_p ∈ Metric.ball x₀ r_p := hball₁ ht_p_ball
    have hpres := hpres_ball (φ t_p) hφ_ball
    have hxt_i₀ : φ t_p i₀ = 0 := hφ_S_zero t_p ht_p_Icc i₀ hi₀
    have hlt := mem_lambdaSetWith_iff.mp hlam_t i₀ hxt_i₀
    have hxn_nz : x₀ (ODE.cyclicNext i₀) ≠ 0 := fun h ↦ by
      rw [h, mul_zero, zero_mul] at hx₀_pos; exact lt_irrefl _ hx₀_pos
    have hxp_nz : x₀ (ODE.cyclicPrev i₀) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hx₀_pos; exact lt_irrefl _ hx₀_pos
    have hp1 := hpres.apply hxn_nz
    have hp2 := hpres.apply hxp_nz
    have hyn_nz : φ t_p (ODE.cyclicNext i₀) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hp1; exact lt_irrefl _ hp1
    have hyp_nz : φ t_p (ODE.cyclicPrev i₀) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hp2; exact lt_irrefl _ hp2
    have hmul : (x₀ (ODE.cyclicNext i₀) * φ t_p (ODE.cyclicNext i₀)) *
        (x₀ (ODE.cyclicPrev i₀) * φ t_p (ODE.cyclicPrev i₀)) *
        (δ i₀ * δ (ODE.cyclicNext i₀) * φ t_p (ODE.cyclicNext i₀) *
          φ t_p (ODE.cyclicPrev i₀)) =
        (φ t_p (ODE.cyclicNext i₀) ^ 2 * φ t_p (ODE.cyclicPrev i₀) ^ 2) *
          (δ i₀ * δ (ODE.cyclicNext i₀) * x₀ (ODE.cyclicNext i₀) *
            x₀ (ODE.cyclicPrev i₀)) := by ring
    have hr := mul_pos (mul_pos (sq_pos_of_ne_zero hyn_nz) (sq_pos_of_ne_zero hyp_nz)) hx₀_pos
    rw [← hmul] at hr
    have hneg_prod := mul_neg_of_pos_of_neg (mul_pos hp1 hp2) hlt
    linarith

/-- Specialization of the sharp sign-variation drop converse (`3 ≤ n`) to the negative cyclic
feedback signature `feedbackSign`. -/
theorem prop3_3_converse_feedbackSign (hn : 3 ≤ n) {a b : ℝ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA_cont : ContinuousOn A (Ioo a b))
    (h_drop : ∀ (t₀ : ℝ), t₀ ∈ Ioo a b → ∀ (x₀ : Fin n → ℝ), x₀ ≠ 0 → x₀ ∉ lambdaSet →
      ∀ (φ : ℝ → Fin n → ℝ), ContinuousOn φ (Ioo a b) →
        (∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t) → φ t₀ = x₀ →
        ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b ∧
          (∀ t ∈ Ioo t₀ (t₀ + r), φ t ∈ lambdaSet ∧ sigma (φ t) = sigmaMin x₀) ∧
          (∀ t ∈ Ioo (t₀ - r) t₀, φ t ∈ lambdaSet ∧ sigma (φ t) = sigmaMax x₀)) :
    (∀ t ∈ Ioo a b, IsTwoPositiveMatrix (A t)) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      let U := {t ∈ Ioo a b | ∃ i ∈ S, ∃ j ∉ S, A t i j ≠ 0}
      IsOpen U ∧ Ioo a b ⊆ closure U := by
  have h_drop' : ∀ (t₀ : ℝ), t₀ ∈ Ioo a b → ∀ (x₀ : Fin n → ℝ),
      x₀ ≠ 0 → x₀ ∉ lambdaSetWith feedbackSign →
      ∀ (φ : ℝ → Fin n → ℝ), ContinuousOn φ (Ioo a b) →
        (∀ t ∈ Ioo a b, HasDerivAt φ ((A t).mulVec (φ t)) t) → φ t₀ = x₀ →
        ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ Ioo a b ∧
          (∀ t ∈ Ioo t₀ (t₀ + r),
            φ t ∈ lambdaSetWith feedbackSign ∧
              sigmaWith feedbackSign (φ t) = sigmaMinWith feedbackSign x₀) ∧
          (∀ t ∈ Ioo (t₀ - r) t₀,
            φ t ∈ lambdaSetWith feedbackSign ∧
              sigmaWith feedbackSign (φ t) = sigmaMaxWith feedbackSign x₀) := by
    simpa [lambdaSetWith_feedbackSign, sigmaWith_feedbackSign, sigmaMinWith_feedbackSign,
      sigmaMaxWith_feedbackSign] using h_drop
  have hfb : ∀ i : Fin n, feedbackSign i = 1 ∨ feedbackSign i = -1 := fun i ↦ by
    by_cases hi : i.val = 0 <;> simp [feedbackSign_def, hi]
  obtain ⟨h2, hirr⟩ := prop3_3_converse hn hfb hA_cont h_drop'
  exact ⟨fun t ht ↦ (isTwoPositiveWith_feedbackSign (A t)).mp (h2 t ht), hirr⟩

end Prop33Converse

end Papers.arxiv_2401_08137
