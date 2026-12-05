module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Tanganelli Castrillón, "An elementary
   proof of the existence and uniqueness of solutions to an initial value problem",
   arXiv:2411.06149, https://arxiv.org/abs/2411.06149. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2411.06149/README.md.
-/

public import Papers.arxiv_2411_06149.Existence

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Contraction–MVT Uniqueness and Main IVP Theorem

Formalization of Lemma 6 and Theorem 1 (and its translated form for general `t₀ ∈ ℝ`) of
Luca Tanganelli Castrillón, *An elementary proof of the existence and uniqueness of solutions to an
initial value problem* (`arXiv:2411.06149`, https://arxiv.org/abs/2411.06149).

We prove:
1. **Elementary uniqueness lemma** (`eqOn_zero_of_abs_deriv_le`, Lemma 6): if `u : ℝ → ℝ` is
   differentiable on `[0, b]` (`b ≥ 0`) with `u 0 = 0` and `|u'(t)| ≤ K * |u(t)|` (`K > 0`),
   then `u(t) = 0` for all `t ∈ [0, b]`, proved directly by the paper's iterative Mean Value
   Theorem contraction on intervals of length `< 1 / (2 K)` (without integration or Grönwall).
2. **A priori box containment for any IVP solution** (`solution_mem_rect`): any solution `x` on
   `[0, a]` with `x 0 = x₀`, `(t, x t) ∈ D`, and `x'(t) = f(t, x(t))` must satisfy
   `(t, x t) ∈ rect 0 x₀ a M` for all `t ∈ [0, a]`, proved by the paper's infimum + IVT + MVT
   contradiction argument.
3. **Existence and uniqueness** (`existsUnique_ivpSol`, Theorem 1, and
   `existsUnique_ivpSol_translated`): under `IsLipschitzBoundedOnRect f D t₀ x₀ a M L`, the IVP
   admits a unique solution on `[t₀, t₀ + a]`, coinciding with `ivpSol`.

## Main declarations

- `Papers.«arxiv-2411.06149».eqOn_zero_of_abs_deriv_le`: Lemma 6 (iterative MVT vanishing lemma).
- `Papers.«arxiv-2411.06149».solution_mem_rect`: a priori containment `(t, x t) ∈ rect 0 x₀ a M`
  for arbitrary differentiable solutions.
- `Papers.«arxiv-2411.06149».existsUnique_ivpSol`: Theorem 1 (`t₀ = 0`) — existence and uniqueness
  on `[0, a]`.
- `Papers.«arxiv-2411.06149».existsUnique_ivpSol_translated`: translated Theorem 1 (`t₀ ∈ ℝ`) —
  existence and uniqueness on `[t₀, t₀ + a]`.
- `Papers.«arxiv-2411.06149».expExample_satisfies_isLipschitzBoundedOnRect`: concrete non-vacuity
  and uniqueness witness for `x'(t) = x(t)`, `x(0) = 1` on `[0, 1 / 2]`.

## Source correspondence

- `main.tex` (Section 1):
  - Lemma 6 (`lemma`): `eqOn_zero_of_abs_deriv_le`.
  - Theorem 1 (`theor`): `solution_mem_rect`, `existsUnique_ivpSol`,
    `existsUnique_ivpSol_translated`.

-/

public section

open Filter Set Topology

namespace Papers.arxiv_2411_06149

/-! ### Iterative MVT uniqueness lemma -/

/-- If `b ≥ 0`, `K > 0`, and `u : ℝ → ℝ` is differentiable at every `t ∈ [0, b]` within `[0, b]`
with derivative `u' t` satisfying `u 0 = 0` and `|u' t| ≤ K * |u t|` for all `t ∈ [0, b]`, then
`u t = 0` for all `t ∈ [0, b]`. -/
theorem eqOn_zero_of_abs_deriv_le {u u' : ℝ → ℝ} {b K : ℝ} (hb : 0 ≤ b) (hK : 0 < K)
    (hu_deriv : ∀ t ∈ Icc 0 b, HasDerivWithinAt u (u' t) (Icc 0 b) t)
    (hu0 : u 0 = 0)
    (hbound : ∀ t ∈ Icc 0 b, |u' t| ≤ K * |u t|) :
    ∀ t ∈ Icc 0 b, u t = 0 := by
  have hu_cont : ContinuousOn u (Icc 0 b) := fun t ht ↦ (hu_deriv t ht).continuousWithinAt
  obtain ⟨A₀, hA₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  let A : ℝ := max A₀ 1
  have hA_pos : 0 < A := by positivity
  have hu_bdd : ∀ t ∈ Icc 0 b, |u t| ≤ A := fun t ht ↦ by
    have hnorm : |u t| ≤ A₀ := by simpa [Real.norm_eq_abs] using hA₀ t ht
    exact hnorm.trans (le_max_left A₀ 1)
  have h_step : ∀ {s t₀ : ℝ}, s ∈ Icc 0 b → u s = 0 → t₀ ∈ Icc 0 b →
      s < t₀ → t₀ < s + 1 / (2 * K) → u t₀ = 0 := by
    intro s t₀ hs hus ht₀ hst₀ hdist
    have h_mvt : ∀ p ∈ Ioc s t₀, ∃ q ∈ Ioo s p,
        u p = u' q * (p - s) ∧ |u p| ≤ (1 / 2) * |u q| := by
      intro p hp
      have hp_mem : p ∈ Icc 0 b := ⟨hs.1.trans hp.1.le, hp.2.trans ht₀.2⟩
      have h_sub_Icc : Icc s p ⊆ Icc 0 b := Icc_subset_Icc hs.1 hp_mem.2
      have h_cont_sp : ContinuousOn u (Icc s p) := hu_cont.mono h_sub_Icc
      have h_deriv_sp : ∀ q ∈ Ioo s p, HasDerivAt u (u' q) q := fun q hq ↦ by
        have hq_mem : q ∈ Ioo 0 b := ⟨hs.1.trans_lt hq.1, hq.2.trans_le hp_mem.2⟩
        exact (hu_deriv q ⟨hq_mem.1.le, hq_mem.2.le⟩).hasDerivAt
          (Icc_mem_nhds (hs.1.trans_lt hq.1) (hq.2.trans_le hp_mem.2))
      obtain ⟨q, hq, hslope⟩ := exists_hasDerivAt_eq_slope u u' hp.1 h_cont_sp h_deriv_sp
      have hps_pos : 0 < p - s := sub_pos.mpr hp.1
      have hu_eq : u p = u' q * (p - s) := by
        have h1 : u p - u s = u' q * (p - s) := by
          rw [hslope, div_mul_cancel₀ _ hps_pos.ne']
        rwa [hus, sub_zero] at h1
      have hq_mem : q ∈ Icc 0 b := h_sub_Icc ⟨hq.1.le, hq.2.le⟩
      have hps_le : p - s ≤ 1 / (2 * K) := by linarith [hp.2]
      have h_abs : |u p| ≤ (1 / 2) * |u q| := by
        calc
          |u p| = |u' q * (p - s)| := by rw [hu_eq]
          _ = |u' q| * (p - s) := by rw [abs_mul, abs_of_pos hps_pos]
          _ ≤ (K * |u q|) * (1 / (2 * K)) := by
              gcongr
              exact hbound q hq_mem
          _ = (1 / 2) * |u q| := by
              have hK_ne : K ≠ 0 := hK.ne'
              field_simp [hK_ne]
      exact ⟨q, hq, hu_eq, h_abs⟩
    have h_iter : ∀ n : ℕ, ∃ t : ℝ, t ∈ Ioc s t₀ ∧ |u t₀| ≤ (1 / 2 : ℝ) ^ n * |u t| := by
      intro n
      induction n with
      | zero => exact ⟨t₀, ⟨hst₀, le_rfl⟩, by simp⟩
      | succ n ih =>
        obtain ⟨t_n, ht_n_mem, h_le_n⟩ := ih
        obtain ⟨t_next, ht_next_oo, _, ht_next_le⟩ := h_mvt t_n ht_n_mem
        refine ⟨t_next, ⟨ht_next_oo.1, ht_next_oo.2.le.trans ht_n_mem.2⟩, ?_⟩
        calc
          |u t₀| ≤ (1 / 2 : ℝ) ^ n * |u t_n| := h_le_n
          _ ≤ (1 / 2 : ℝ) ^ n * ((1 / 2) * |u t_next|) := by gcongr
          _ = (1 / 2 : ℝ) ^ (n + 1) * |u t_next| := by rw [pow_succ]; ring
    have h_le_pow : ∀ n : ℕ, |u t₀| ≤ A * (1 / 2 : ℝ) ^ n := fun n ↦ by
      obtain ⟨t_n, ht_n_mem, h_le_n⟩ := h_iter n
      have ht_n_icc : t_n ∈ Icc 0 b := ⟨hs.1.trans ht_n_mem.1.le, ht_n_mem.2.trans ht₀.2⟩
      calc
        |u t₀| ≤ (1 / 2 : ℝ) ^ n * |u t_n| := h_le_n
        _ ≤ (1 / 2 : ℝ) ^ n * A := by gcongr; exact hu_bdd t_n ht_n_icc
        _ = A * (1 / 2 : ℝ) ^ n := by ring
    have h_zero : Tendsto (fun n : ℕ ↦ A * (1 / 2 : ℝ) ^ n) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    have h_abs0 : |u t₀| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds h_zero
      (Eventually.of_forall h_le_pow)
    exact abs_nonpos_iff.mp h_abs0
  have h_interval : ∀ {s : ℝ}, s ∈ Icc 0 b → u s = 0 →
      ∀ t ∈ Icc 0 b, s ≤ t → t < s + 1 / (2 * K) → u t = 0 := by
    intro s hs hus t ht hst hdist
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact hus
    · exact h_step hs hus ht hlt hdist
  have h_step_nat : ∀ n : ℕ, ∀ t ∈ Icc 0 b, t ≤ (n : ℝ) * (1 / (3 * K)) → u t = 0 := by
    intro n
    induction n with
    | zero =>
      intro t ht ht0
      have ht_eq : t = 0 := le_antisymm (by linarith) ht.1
      rwa [ht_eq]
    | succ n ih =>
      intro t ht htn
      let s : ℝ := min b ((n : ℝ) * (1 / (3 * K)))
      have hs_mem : s ∈ Icc 0 b := ⟨le_min hb (by positivity), min_le_left _ _⟩
      have hus : u s = 0 := ih s hs_mem (min_le_right _ _)
      by_cases hts : t ≤ s
      · exact ih t ht (hts.trans (min_le_right _ _))
      · have hs_lt : s < t := lt_of_not_ge hts
        have hs_eq : s = (n : ℝ) * (1 / (3 * K)) := by
          dsimp [s]
          rw [min_eq_right]
          by_contra hcon
          push Not at hcon
          have hsb : s = b := min_eq_left hcon.le
          linarith [ht.2, hs_lt]
        have h_dist : t < s + 1 / (2 * K) := by
          have h13_lt_12 : 1 / (3 * K) < 1 / (2 * K) := by
            exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
          have h_le : t ≤ s + 1 / (3 * K) := by
            rw [hs_eq]
            push_cast at htn
            linarith
          exact h_le.trans_lt (by linarith)
        exact h_interval hs_mem hus t ht hs_lt.le h_dist
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (b * (3 * K))
  refine h_step_nat n t ht ?_
  have hb_le : b ≤ (n : ℝ) * (1 / (3 * K)) := by
    have h3K : 0 < 3 * K := by positivity
    rw [mul_one_div, le_div_iff₀ h3K]
    exact hn.le
  exact ht.2.trans hb_le

/-! ### A priori box containment and uniqueness -/

/-- A priori box containment: any solution `x : ℝ → ℝ` on `[0, a]` with `x 0 = x₀` and
`x'(t) = f(t, x(t))` satisfies `(t, x t) ∈ rect 0 x₀ a M` for all `t ∈ [0, a]`. -/
theorem solution_mem_rect {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {x : ℝ → ℝ}
    (hx_deriv : ∀ t ∈ Icc 0 a, HasDerivWithinAt x (f (t, x t)) (Icc 0 a) t)
    (hx0 : x 0 = x₀) :
    ∀ t ∈ Icc 0 a, (t, x t) ∈ rect 0 x₀ a M := by
  have hx_cont : ContinuousOn x (Icc 0 a) := fun t ht ↦ (hx_deriv t ht).continuousWithinAt
  by_contra hcon
  push Not at hcon
  obtain ⟨t_bad, ht_bad, ht_bad_not⟩ := hcon
  let S : Set ℝ := {τ ∈ Icc 0 a | M * a ≤ |x τ - x₀|}
  have h_bad_gt : M * a < |x t_bad - x₀| := by
    by_contra hle
    push Not at hle
    obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hle
    exact ht_bad_not ⟨⟨ht_bad.1, by linarith [ht_bad.2]⟩, ⟨by linarith, by linarith⟩⟩
  have h_tau_mem : t_bad ∈ S := ⟨ht_bad, h_bad_gt.le⟩
  have hS_ne : S.Nonempty := ⟨t_bad, h_tau_mem⟩
  have hS_closed : IsClosed S := by
    have hcont_sub : ContinuousOn (fun τ ↦ |x τ - x₀|) (Icc 0 a) :=
      (hx_cont.sub continuousOn_const).abs
    have hcl := hcont_sub.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := M * a))
    simpa [S, inter_def] using hcl
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  let t : ℝ := sInf S
  have ht_mem_S : t ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_icc : t ∈ Icc 0 a := ht_mem_S.1
  have ht_ge : M * a ≤ |x t - x₀| := ht_mem_S.2
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht_icc.1 ?_
    intro h0
    have h0_mem : 0 ∈ S := h0 ▸ ht_mem_S
    have hMa_le_0 : M * a ≤ 0 := by simpa [S, hx0] using h0_mem.2
    have hMa_pos : 0 < M * a := mul_pos hf.M_pos hf.a_pos
    linarith
  have h_lt_before : ∀ τ ∈ Ico 0 t, |x τ - x₀| < M * a := by
    intro τ hτ
    by_contra hge
    push Not at hge
    have hτ_mem : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans ht_icc.2⟩, hge⟩
    have hle : t ≤ τ := csInf_le hS_bdd hτ_mem
    linarith [hτ.2]
  have h_rect_before : ∀ τ ∈ Ico 0 t, (τ, x τ) ∈ rect 0 x₀ a M := fun τ hτ ↦ by
    obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp (h_lt_before τ hτ).le
    exact ⟨⟨hτ.1, by linarith [hτ.2, ht_icc.2]⟩, ⟨by linarith, by linarith⟩⟩
  have ht_lt_a : t < a := by
    refine lt_of_le_of_ne ht_icc.2 ?_
    intro hta
    have ht_bad_le : a ≤ t_bad := by
      have := csInf_le hS_bdd h_tau_mem
      linarith
    have ht_bad_eq : t_bad = a := le_antisymm ht_bad.2 ht_bad_le
    have h_gt_a : M * a < |x a - x₀| := ht_bad_eq ▸ h_bad_gt
    have hcont_at : ContinuousWithinAt (fun τ ↦ |x τ - x₀|) (Ico 0 a) a := by
      have hsub : Ico 0 a ⊆ Icc 0 a := Ico_subset_Icc_self
      exact ((hx_cont.sub continuousOn_const).abs a ⟨hf.a_pos.le, le_rfl⟩).mono hsub
    have h_nhds : ∀ᶠ τ in nhdsWithin a (Ico 0 a), |x τ - x₀| ≤ M * a := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (h_lt_before τ (hta.symm ▸ hτ)).le
    have : (nhdsWithin a (Ico 0 a)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ico hf.a_pos.ne]; exact ⟨hf.a_pos.le, le_rfl⟩)
    have h_le_a : |x a - x₀| ≤ M * a :=
      le_of_tendsto hcont_at.tendsto h_nhds
    linarith
  let target : ℝ := M * (t + a) / 2
  have h_target_gt : M * t < target := by
    dsimp [target]
    nlinarith [hf.M_pos]
  have h_target_lt : target < M * a := by
    dsimp [target]
    nlinarith [hf.M_pos]
  have h_target_pos : 0 < target := lt_of_le_of_lt (mul_nonneg hf.M_pos.le ht_pos.le) h_target_gt
  have hφ_cont : ContinuousOn (fun τ ↦ |x τ - x₀|) (Icc 0 t) :=
    ((hx_cont.mono (Icc_subset_Icc_right ht_icc.2)).sub continuousOn_const).abs
  have hφ0 : |x 0 - x₀| = 0 := by simp [hx0]
  have h_ivt : target ∈ Set.Ioo (|x 0 - x₀|) (|x t - x₀|) := by
    rw [hφ0]
    exact ⟨h_target_pos, lt_of_lt_of_le h_target_lt ht_ge⟩
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Ioo ht_pos.le hφ_cont h_ivt
  have hs_pos : 0 < s := hs_mem.1
  have hs_lt_t : s < t := hs_mem.2
  have h_sub_Icc : Icc 0 s ⊆ Icc 0 a := Icc_subset_Icc_right (hs_lt_t.le.trans ht_icc.2)
  have h_cont_0s : ContinuousOn x (Icc 0 s) := hx_cont.mono h_sub_Icc
  have h_deriv_0s : ∀ w ∈ Ioo 0 s, HasDerivAt x (f (w, x w)) w := fun w hw ↦ by
    have hw_oo : w ∈ Ioo 0 a := ⟨hw.1, hw.2.trans_le (hs_lt_t.le.trans ht_icc.2)⟩
    exact (hx_deriv w (Ioo_subset_Icc_self hw_oo)).hasDerivAt (Icc_mem_nhds hw_oo.1 hw_oo.2)
  obtain ⟨w, hw_mem, hw_slope⟩ := exists_hasDerivAt_eq_slope x (fun w ↦ f (w, x w))
    hs_pos h_cont_0s h_deriv_0s
  have hw_lt_t : w < t := hw_mem.2.trans hs_lt_t
  have hw_rect : (w, x w) ∈ rect 0 x₀ a M := h_rect_before w ⟨hw_mem.1.le, hw_lt_t⟩
  have hf_bound : |f (w, x w)| ≤ M := hf.bound _ hw_rect
  have hw_slope_abs : |f (w, x w)| = |x s - x₀| / s := by
    rw [hw_slope, hx0, sub_zero, abs_div, abs_of_pos hs_pos]
  have hs_eq' : |x s - x₀| = target := hs_eq
  have h_contra : M < |f (w, x w)| := by
    rw [hw_slope_abs, lt_div_iff₀ hs_pos, hs_eq']
    calc
      M * s < M * t := mul_lt_mul_of_pos_left hs_lt_t hf.M_pos
      _ < target := h_target_gt
  linarith

/-- Existence and uniqueness for the initial value problem at `t₀ = 0`: under
`IsLipschitzBoundedOnRect f D 0 x₀ a M L`, `ivpSol f x₀ a` satisfies `x 0 = x₀`,
`(t, x t) ∈ D`, and `HasDerivWithinAt x (f (t, x t)) (Icc 0 a) t` for all `t ∈ [0, a]`, and any
other solution on `[0, a]` agrees with it on `[0, a]`. -/
theorem existsUnique_ivpSol {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) :
    (ivpSol f x₀ a 0 = x₀ ∧
      (∀ t ∈ Icc 0 a, (t, ivpSol f x₀ a t) ∈ D) ∧
      (∀ t ∈ Icc 0 a, HasDerivWithinAt (ivpSol f x₀ a) (f (t, ivpSol f x₀ a t)) (Icc 0 a) t)) ∧
    (∀ y : ℝ → ℝ, y 0 = x₀ → (∀ t ∈ Icc 0 a, (t, y t) ∈ D) →
      (∀ t ∈ Icc 0 a, HasDerivWithinAt y (f (t, y t)) (Icc 0 a) t) →
      EqOn y (ivpSol f x₀ a) (Icc 0 a)) := by
  refine ⟨⟨ivpSol_zero hf, fun t ht ↦ hf.subset_domain (ivpSol_mem_rect hf ht),
    fun t ht ↦ hasDerivWithinAt_ivpSol hf ht⟩, ?_⟩
  intro y hy0 _ hy_deriv
  have hy_rect : ∀ t ∈ Icc 0 a, (t, y t) ∈ rect 0 x₀ a M :=
    solution_mem_rect hf hy_deriv hy0
  have hx_rect : ∀ t ∈ Icc 0 a, (t, ivpSol f x₀ a t) ∈ rect 0 x₀ a M :=
    fun t ht ↦ ivpSol_mem_rect hf ht
  let u : ℝ → ℝ := fun t ↦ y t - ivpSol f x₀ a t
  let u' : ℝ → ℝ := fun t ↦ f (t, y t) - f (t, ivpSol f x₀ a t)
  have hu_eq0 : ∀ t ∈ Icc 0 a, u t = 0 := by
    refine eqOn_zero_of_abs_deriv_le (u := u) (u' := u') hf.a_pos.le hf.L_pos ?_
      (by simp [u, hy0, ivpSol_zero hf]) ?_
    · intro t ht
      exact (hy_deriv t ht).sub (hasDerivWithinAt_ivpSol hf ht)
    · intro t ht
      have hlip := hf.lipschitz _ (hy_rect t ht) _ (hx_rect t ht)
      rwa [sub_self, abs_zero, zero_add] at hlip
  intro t ht
  exact sub_eq_zero.mp (hu_eq0 t ht)

/-- Translated existence and uniqueness for arbitrary `t₀ ∈ ℝ`: under
`IsLipschitzBoundedOnRect f D t₀ x₀ a M L`, there exists a solution `x : ℝ → ℝ` on `[t₀, t₀ + a]`
with `x t₀ = x₀`, `(t, x t) ∈ D`, and `HasDerivWithinAt x (f (t, x t)) (Icc t₀ (t₀ + a)) t` for
all `t ∈ [t₀, t₀ + a]`, and any two such solutions agree on `[t₀, t₀ + a]`. -/
theorem existsUnique_ivpSol_translated {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {t₀ x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D t₀ x₀ a M L) :
    ∃ x : ℝ → ℝ,
      (x t₀ = x₀ ∧
        (∀ t ∈ Icc t₀ (t₀ + a), (t, x t) ∈ D) ∧
        (∀ t ∈ Icc t₀ (t₀ + a), HasDerivWithinAt x (f (t, x t)) (Icc t₀ (t₀ + a)) t)) ∧
      (∀ y : ℝ → ℝ, y t₀ = x₀ → (∀ t ∈ Icc t₀ (t₀ + a), (t, y t) ∈ D) →
        (∀ t ∈ Icc t₀ (t₀ + a), HasDerivWithinAt y (f (t, y t)) (Icc t₀ (t₀ + a)) t) →
        EqOn y x (Icc t₀ (t₀ + a))) := by
  let f₀ : ℝ × ℝ → ℝ := fun p ↦ f (p.1 + t₀, p.2)
  let D₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 + t₀, p.2) ∈ D}
  have hf₀ : IsLipschitzBoundedOnRect f₀ D₀ 0 x₀ a M L := hf.shift
  obtain ⟨⟨hx0, hxD, hx_deriv⟩, huniq⟩ := existsUnique_ivpSol hf₀
  refine ⟨fun t ↦ ivpSol f₀ x₀ a (t - t₀), ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa using hx0
  · intro t ht
    have ht₀ : t - t₀ ∈ Icc 0 a := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    simpa [D₀, sub_add_cancel] using hxD (t - t₀) ht₀
  · intro t ht
    have ht₀ : t - t₀ ∈ Icc 0 a := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (Icc t₀ (t₀ + a)) (Icc 0 a) := fun s hs ↦
      ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have hcomp := (hx_deriv (t - t₀) ht₀).comp t
      ((hasDerivWithinAt_id t (Icc t₀ (t₀ + a))).sub_const t₀) hmaps
    simpa [f₀, Function.comp_def, sub_add_cancel] using hcomp
  · intro y hy0 hyD hy_deriv t ht
    let y₀ : ℝ → ℝ := fun s ↦ y (s + t₀)
    have hy₀_init : y₀ 0 = x₀ := by simpa [y₀] using hy0
    have hy₀_D : ∀ s ∈ Icc 0 a, (s, y₀ s) ∈ D₀ := fun s hs ↦
      hyD (s + t₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hy₀_deriv : ∀ s ∈ Icc 0 a, HasDerivWithinAt y₀ (f₀ (s, y₀ s)) (Icc 0 a) s := by
      intro s hs
      have hst : s + t₀ ∈ Icc t₀ (t₀ + a) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hmaps : MapsTo (fun r : ℝ ↦ r + t₀) (Icc 0 a) (Icc t₀ (t₀ + a)) := fun r hr ↦
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hcomp := (hy_deriv (s + t₀) hst).comp s
        ((hasDerivWithinAt_id s (Icc 0 a)).add_const t₀) hmaps
      simpa [y₀, f₀, Function.comp_def] using hcomp
    have heq := huniq y₀ hy₀_init hy₀_D hy₀_deriv ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    simpa [y₀, sub_add_cancel] using heq

/-! ### Non-vacuity and uniqueness witness -/

/-- Concrete intended-domain witness: `f(t, x) = x` satisfies `IsLipschitzBoundedOnRect` on
`rect 0 1 (1 / 2) 2 = [0, 1 / 2] × [0, 2]` with `a = 1 / 2`, `M = 2`, `L = 1`, and uniqueness
identifies `ivpSol` on `[0, 1 / 2]` with `Real.exp`. -/
theorem expExample_satisfies_isLipschitzBoundedOnRect :
    IsLipschitzBoundedOnRect (fun p : ℝ × ℝ ↦ p.2) (rect 0 1 (1 / 2) 2) 0 1 (1 / 2) 2 1 ∧
      EqOn Real.exp (ivpSol (fun p : ℝ × ℝ ↦ p.2) 1 (1 / 2)) (Icc 0 (1 / 2)) := by
  have hbox : IsLipschitzBoundedOnRect
      (fun p : ℝ × ℝ ↦ p.2) (rect 0 1 (1 / 2) 2) 0 1 (1 / 2) 2 1 := by
    refine ⟨by norm_num, by norm_num, one_pos, Subset.rfl, ?_, ?_⟩
    · intro u _ v _
      have h0 : 0 ≤ |u.1 - v.1| := abs_nonneg _
      linarith [le_add_of_nonneg_left (a := |u.2 - v.2|) h0]
    · intro u hu
      rw [mem_rect_iff] at hu
      rw [abs_le]
      constructor <;> linarith [hu.2.1, hu.2.2]
  refine ⟨hbox, (existsUnique_ivpSol hbox).2 Real.exp Real.exp_zero ?_ ?_⟩
  · intro t ht
    rw [mem_rect_iff]
    refine ⟨⟨ht.1, by linarith [ht.2]⟩, ?_, ?_⟩
    · linarith [(Real.exp_pos t).le]
    · have hle : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have hpos : 0 < 1 - t := by linarith [ht.2]
      have hinv : Real.exp t ≤ (1 - t)⁻¹ := by
        calc
          Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
          _ ≤ (1 - t)⁻¹ := inv_anti₀ hpos hle
      have h_half : (1 - t)⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ hpos]
        linarith [ht.2]
      linarith
  · intro t _
    exact (Real.hasDerivAt_exp t).hasDerivWithinAt

end Papers.arxiv_2411_06149
