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

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Papers.arxiv_2411_06149.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Continuous Extension, Dyadic Slope Limit, and IVP Existence

Formalization of Definition 4, Lemma 5, Corollary 1, Propositions 2–3, and the translated IVP
existence theorem for arbitrary initial times `t₀ ∈ ℝ` of Luca Tanganelli Castrillón, *An
elementary proof of the existence and uniqueness of solutions to an initial value problem*
(`arXiv:2411.06149`, https://arxiv.org/abs/2411.06149).

Building on `Papers.«arxiv-2411.06149».Defs`, we establish:
1. **Continuous extension** (`ivpSol`, `ivpSol_eq_dyadicLimit`, `abs_ivpSol_sub_le`,
   `ivpSol_mem_rect`): Definition 4, Lemma 5, and Corollary 1 extending `dyadicLimit` to all of
   `[0, a]`, preserving `M`-Lipschitz continuity and box containment.
2. **Dyadic difference-quotient convergence** (`tendsto_dyadicLimit_slope`): Proposition 2
   showing `(x_{c_n} - x_{d_n}) / (c_n - d_n) → f(t, x(t))` whenever `c_n < d_n` both converge
   to `t ∈ [0, a]`.
3. **Differentiability and translated IVP existence** (`hasDerivWithinAt_ivpSol`,
   `hasDerivAt_ivpSol`, `exists_ivpSol_translated`): Proposition 3 on `[0, a]` and its translation
   to `[t₀, t₀ + a]`.

## Main declarations

- `Papers.«arxiv-2411.06149».ivpSol`, `Papers.«arxiv-2411.06149».ivpSol_eq_dyadicLimit`,
  `Papers.«arxiv-2411.06149».abs_ivpSol_sub_le`, `Papers.«arxiv-2411.06149».ivpSol_mem_rect`:
  extended solution on `[0, a]`, `M`-Lipschitz regularity, and box containment.
- `Papers.«arxiv-2411.06149».tendsto_dyadicLimit_slope`:
  Proposition 2 (dyadic difference-quotient limit).
- `Papers.«arxiv-2411.06149».hasDerivWithinAt_ivpSol`,
  `Papers.«arxiv-2411.06149».hasDerivAt_ivpSol`,
  `Papers.«arxiv-2411.06149».exists_ivpSol_translated`:
  Proposition 3 (`x'(t) = f(t, x(t))` on `[0, a]`) and translated IVP existence on `[t₀, t₀ + a]`.

## Source correspondence

- `main.tex` (Section 1):
  - Definition 4 (`defi`): `ivpSol`, `ivpSol_eq_dyadicLimit`.
  - Lemma 5 (`lemma`): `abs_ivpSol_sub_le`.
  - Corollary 1 (`coro`): `ivpSol_mem_rect`.
  - Proposition 2 (`prop`): `tendsto_dyadicLimit_slope`.
  - Proposition 3 (`prop`): `hasDerivWithinAt_ivpSol`, `hasDerivAt_ivpSol`,
    `exists_ivpSol_translated`.

-/

public section

open Filter Set Topology

namespace Papers.arxiv_2411_06149

/-! ### Continuous extension `x : [0, a] → ℝ` -/

/-- Continuous extension `ivpSol f x₀ a t = lim_{n → ∞} x_{d_n}` for `t ∈ [0, a]` along any
sequence `(d_n) ⊂ dyadicGrid a` converging to `t` (totalized to `x₀` outside `[0, a]`). -/
@[expose] noncomputable def ivpSol (f : ℝ × ℝ → ℝ) (x₀ a t : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃ d : ℕ → ℝ, (∀ n, d n ∈ dyadicGrid a) ∧ Tendsto d atTop (nhds t)
      then limUnder atTop (fun n ↦ dyadicLimit f x₀ a (h.choose n))
      else x₀

/-- For any `t ∈ [0, a]` and any sequence `(d_n) ⊂ dyadicGrid a` converging to `t`,
`dyadicLimit f x₀ a (d n) → ivpSol f x₀ a t`. -/
theorem tendsto_dyadicLimit_ivpSol {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t : ℝ} {d : ℕ → ℝ}
    (hd : ∀ n, d n ∈ dyadicGrid a) (hdt : Tendsto d atTop (nhds t)) :
    Tendsto (fun n ↦ dyadicLimit f x₀ a (d n)) atTop (nhds (ivpSol f x₀ a t)) := by
  classical
  have hex : ∃ d' : ℕ → ℝ, (∀ n, d' n ∈ dyadicGrid a) ∧ Tendsto d' atTop (nhds t) :=
    ⟨d, hd, hdt⟩
  rw [ivpSol, dite_eq_left hex]
  obtain ⟨y, hy⟩ := dyadicLimit_seq_convergent hf hd hdt
  obtain ⟨y', hy'⟩ := dyadicLimit_seq_convergent hf hex.choose_spec.1 hex.choose_spec.2
  have hlim : limUnder atTop (fun n ↦ dyadicLimit f x₀ a (hex.choose n)) = y' := hy'.limUnder_eq
  have hyy' : y = y' :=
    dyadicLimit_seq_lim_eq hf hd hex.choose_spec.1 hdt hex.choose_spec.2 hy hy'
  rwa [hlim, ← hyy']

/-- Agreement on the dyadic grid: `ivpSol f x₀ a d = dyadicLimit f x₀ a d` for
`d ∈ dyadicGrid a`. -/
theorem ivpSol_eq_dyadicLimit {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {d : ℝ} (hd : d ∈ dyadicGrid a) :
    ivpSol f x₀ a d = dyadicLimit f x₀ a d := by
  have ht := tendsto_dyadicLimit_ivpSol hf (fun _ ↦ hd) tendsto_const_nhds
  exact tendsto_nhds_unique ht tendsto_const_nhds

/-- Initial condition at `0`: `ivpSol f x₀ a 0 = x₀`. -/
theorem ivpSol_zero {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) :
    ivpSol f x₀ a 0 = x₀ := by
  rw [ivpSol_eq_dyadicLimit hf (zero_mem_dyadicGrid a), dyadicLimit_zero]

/-- `M`-Lipschitz regularity of `ivpSol` on `[0, a]`:
`|ivpSol f x₀ a t - ivpSol f x₀ a s| ≤ M * |t - s|` for `t, s ∈ [0, a]`. -/
theorem abs_ivpSol_sub_le {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t s : ℝ}
    (ht : t ∈ Icc 0 a) (hs : s ∈ Icc 0 a) :
    |ivpSol f x₀ a t - ivpSol f x₀ a s| ≤ M * |t - s| := by
  obtain ⟨c, hc, hct⟩ := exists_seq_dyadicGrid_tendsto hf.a_pos ht
  obtain ⟨d, hd, hds⟩ := exists_seq_dyadicGrid_tendsto hf.a_pos hs
  have hxc := tendsto_dyadicLimit_ivpSol hf hc hct
  have hxd := tendsto_dyadicLimit_ivpSol hf hd hds
  have hlhs : Tendsto (fun n ↦ |dyadicLimit f x₀ a (c n) - dyadicLimit f x₀ a (d n)|)
      atTop (nhds |ivpSol f x₀ a t - ivpSol f x₀ a s|) := (hxc.sub hxd).abs
  have hrhs : Tendsto (fun n ↦ M * |c n - d n|) atTop (nhds (M * |t - s|)) :=
    tendsto_const_nhds.mul (hct.sub hds).abs
  refine le_of_tendsto_of_tendsto hlhs hrhs ?_
  exact Eventually.of_forall fun n ↦ abs_dyadicLimit_sub_le hf (hc n) (hd n)

/-- Continuity of `ivpSol f x₀ a` on the closed interval `[0, a]`. -/
lemma continuousOn_ivpSol {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) :
    ContinuousOn (ivpSol f x₀ a) (Icc 0 a) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε / M, div_pos hε hf.M_pos, fun s hs hts ↦ ?_⟩
  rw [Real.dist_eq] at hts ⊢
  calc
    |ivpSol f x₀ a s - ivpSol f x₀ a t| ≤ M * |s - t| := abs_ivpSol_sub_le hf hs ht
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hts hf.M_pos
    _ = ε := mul_div_cancel₀ ε hf.M_pos.ne'

/-- Box containment of `ivpSol`: `(t, ivpSol f x₀ a t) ∈ rect 0 x₀ a M` for all `t ∈ [0, a]`. -/
theorem ivpSol_mem_rect {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t : ℝ} (ht : t ∈ Icc 0 a) :
    (t, ivpSol f x₀ a t) ∈ rect 0 x₀ a M := by
  have hbd : |ivpSol f x₀ a t - x₀| ≤ M * a := by
    have h1 := abs_ivpSol_sub_le hf ht ⟨le_rfl, hf.a_pos.le⟩
    rw [ivpSol_zero hf, sub_zero, abs_of_nonneg ht.1] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ht.2 hf.M_pos.le)
  obtain ⟨hlo, hhi⟩ := abs_sub_le_iff.mp hbd
  rw [mem_rect_iff]
  exact ⟨⟨ht.1, by linarith [ht.2]⟩, ⟨by linarith, by linarith⟩⟩

/-! ### Dyadic difference-quotient limit -/

private lemma eulerIter_telescope {f : ℝ × ℝ → ℝ} (x₀ a : ℝ) (m k₀ k : ℕ) :
    eulerIter f x₀ a m (k₀ + k) - eulerIter f x₀ a m k₀ =
      (a / (2 : ℝ) ^ m) * ∑ j ∈ Finset.range k,
        f (a * ((k₀ + j : ℕ) : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m (k₀ + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, eulerIter_succ, Finset.sum_range_succ, mul_add]
    linarith

private lemma dyadicLimit_mem_rect {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {d : ℝ} (hd : d ∈ dyadicGrid a) :
    (d, dyadicLimit f x₀ a d) ∈ rect 0 x₀ a M := by
  rw [← ivpSol_eq_dyadicLimit hf hd]
  exact ivpSol_mem_rect hf (dyadicGrid_subset_Icc hf.a_pos.le hd)

/-- Bound on a single pair `(c, d) ∈ D × D` with `c < d`:
`|(x_c - x_d) / (c - d) - f(t, x(t))| ≤ L * (M + 1) * max |c - t| |d - t|`. -/
private lemma dyadicLimit_slope_bound {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t c d : ℝ}
    (ht : t ∈ Icc 0 a) (hc : c ∈ dyadicGrid a) (hd : d ∈ dyadicGrid a) (hcd : c < d) :
    |(dyadicLimit f x₀ a c - dyadicLimit f x₀ a d) / (c - d) - f (t, ivpSol f x₀ a t)| ≤
      L * (M + 1) * max |c - t| |d - t| := by
  let μ := max |c - t| |d - t|
  have h_eps : ∀ ε > 0,
      |(dyadicLimit f x₀ a c - dyadicLimit f x₀ a d) / (c - d) - f (t, ivpSol f x₀ a t)| ≤
        L * ε + L * (M + 1) * μ := by
    intro ε hε
    have hC_nonneg : 0 ≤ eulerConvConst a M L :=
      eulerConvConst_nonneg hf.a_pos.le hf.M_pos.le hf.L_pos.le
    obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, 2 * eulerConvConst a M L / (2 : ℝ) ^ m₀ < ε := by
      have h_lim : Tendsto (fun m : ℕ ↦ 2 * eulerConvConst a M L * (1 / 2 : ℝ) ^ m)
          atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp (h_lim.eventually (gt_mem_nhds hε))
      refine ⟨m₀, ?_⟩
      simpa [one_div_pow, div_eq_mul_inv] using hm₀ m₀ le_rfl
    let m₁ := max (max (firstGridLevel a c) (firstGridLevel a d)) m₀
    have hm_tend : Tendsto (fun m ↦ |(eulerIterOnDyadic f x₀ a m c -
          eulerIterOnDyadic f x₀ a m d) / (c - d) - f (t, ivpSol f x₀ a t)|)
        atTop (nhds |(dyadicLimit f x₀ a c - dyadicLimit f x₀ a d) / (c - d) -
          f (t, ivpSol f x₀ a t)|) :=
      ((((tendsto_eulerIterOnDyadic hf hc).sub
        (tendsto_eulerIterOnDyadic hf hd)).div_const (c - d)).sub tendsto_const_nhds).abs
    refine le_of_tendsto hm_tend ?_
    rw [eventually_atTop]
    refine ⟨m₁, fun m hm ↦ ?_⟩
    have hmc : firstGridLevel a c ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
    have hmd : firstGridLevel a d ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
    have hmm₀ : m₀ ≤ m := le_trans (le_max_right _ _) hm
    obtain ⟨k₁, hk₁, hck₁⟩ := exists_dyadic_coord_of_firstGridLevel_le hc hmc
    obtain ⟨k₂, hk₂, hdk₂⟩ := exists_dyadic_coord_of_firstGridLevel_le hd hmd
    have hk_lt : k₁ < k₂ := by
      rw [hck₁, hdk₂] at hcd
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have : a * (k₁ : ℝ) < a * (k₂ : ℝ) := (div_lt_div_iff_of_pos_right h2).mp hcd
      exact_mod_cast (mul_lt_mul_iff_right₀ hf.a_pos).mp this
    set r := k₂ - k₁
    have hr_pos : 0 < r := Nat.sub_pos_of_lt hk_lt
    have hk₂_eq : k₁ + r = k₂ := Nat.add_sub_cancel' hk_lt.le
    have hcd_eq : d - c = a * (r : ℝ) / (2 : ℝ) ^ m := by
      rw [hck₁, hdk₂, ← hk₂_eq]
      push_cast
      ring
    have h_quot : (eulerIterOnDyadic f x₀ a m c - eulerIterOnDyadic f x₀ a m d) / (c - d) =
        (∑ j ∈ Finset.range r,
          f (a * ((k₁ + j : ℕ) : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m (k₁ + j))) / (r : ℝ) := by
      rw [hck₁, hdk₂, eulerIterOnDyadic_eq hf.a_pos.ne' hk₁,
        eulerIterOnDyadic_eq hf.a_pos.ne' hk₂, ← hk₂_eq]
      have hneg : -(eulerIter f x₀ a m (k₁ + r) - eulerIter f x₀ a m k₁) / -(d - c) =
          (eulerIter f x₀ a m k₁ - eulerIter f x₀ a m (k₁ + r)) / (a * (k₁ : ℝ) / (2 : ℝ) ^ m -
            a * ((k₁ + r : ℕ) : ℝ) / (2 : ℝ) ^ m) := by
        rw [hck₁, hdk₂, ← hk₂_eq]
        ring_nf
      rw [← hneg, neg_div_neg_eq, eulerIter_telescope x₀ a m k₁ r, hcd_eq]
      have ha : a ≠ 0 := hf.a_pos.ne'
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr_pos.ne'
      have h2 : (2 : ℝ) ^ m ≠ 0 := by positivity
      field_simp
    have h_err_sum :
        |(eulerIterOnDyadic f x₀ a m c - eulerIterOnDyadic f x₀ a m d) / (c - d) -
          f (t, ivpSol f x₀ a t)| =
        |∑ j ∈ Finset.range r,
          (f (a * ((k₁ + j : ℕ) : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m (k₁ + j)) -
            f (t, ivpSol f x₀ a t))| / (r : ℝ) := by
      rw [h_quot]
      have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have h_sub : (∑ j ∈ Finset.range r,
            f (a * ((k₁ + j : ℕ) : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m (k₁ + j))) / (r : ℝ) -
            f (t, ivpSol f x₀ a t) =
          (∑ j ∈ Finset.range r,
            (f (a * ((k₁ + j : ℕ) : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m (k₁ + j)) -
              f (t, ivpSol f x₀ a t))) / (r : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_div,
          mul_div_cancel_left₀ _ hr_pos_r.ne']
      rw [h_sub, abs_div, abs_of_pos hr_pos_r]
    have h_term : ∀ j ∈ Finset.range r,
        |f (a * ((k₁ + j : ℕ) : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m (k₁ + j)) -
          f (t, ivpSol f x₀ a t)| ≤ L * ε + L * (M + 1) * μ := fun j hj ↦ by
      have hj_lt : j < r := Finset.mem_range.mp hj
      have hkj_le : k₁ + j ≤ 2 ^ m := by omega
      set p_j := a * ((k₁ + j : ℕ) : ℝ) / (2 : ℝ) ^ m
      have hp_mem : p_j ∈ dyadicGrid a := ⟨m, k₁ + j, hkj_le, rfl⟩
      have hp_rect : (p_j, eulerIter f x₀ a m (k₁ + j)) ∈ rect 0 x₀ a M :=
        (eulerIter_mem_rect hf m (k₁ + j) hkj_le).2
      have hp_lim_rect : (p_j, dyadicLimit f x₀ a p_j) ∈ rect 0 x₀ a M :=
        dyadicLimit_mem_rect hf hp_mem
      have ht_rect : (t, ivpSol f x₀ a t) ∈ rect 0 x₀ a M := ivpSol_mem_rect hf ht
      have h_part1 : |f (p_j, eulerIter f x₀ a m (k₁ + j)) - f (p_j, dyadicLimit f x₀ a p_j)| ≤
          L * ε := by
        have hlip := hf.lipschitz _ hp_rect _ hp_lim_rect
        rw [sub_self, abs_zero, zero_add] at hlip
        refine hlip.trans (mul_le_mul_of_nonneg_left ?_ hf.L_pos.le)
        rw [← eulerIterOnDyadic_eq hf.a_pos.ne' hkj_le]
        have hfl_p : firstGridLevel a p_j ≤ m := firstGridLevel_le hkj_le rfl
        have hbd_p := abs_eulerIterOnDyadic_sub_dyadicLimit_le hf hp_mem hfl_p
        have hpow_le : (2 : ℝ) ^ m₀ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hmm₀
        have hdiv_le : 2 * eulerConvConst a M L / (2 : ℝ) ^ m ≤
            2 * eulerConvConst a M L / (2 : ℝ) ^ m₀ :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hpow_le
        exact hbd_p.trans (hdiv_le.trans hm₀.le)
      have h_part2 : |f (p_j, dyadicLimit f x₀ a p_j) - f (t, ivpSol f x₀ a t)| ≤
          L * (M + 1) * μ := by
        have hlip := hf.lipschitz _ hp_lim_rect _ ht_rect
        have h_ivp : |dyadicLimit f x₀ a p_j - ivpSol f x₀ a t| ≤ M * |p_j - t| := by
          rw [← ivpSol_eq_dyadicLimit hf hp_mem]
          exact abs_ivpSol_sub_le hf (dyadicGrid_subset_Icc hf.a_pos.le hp_mem) ht
        have hp_le_μ : |p_j - t| ≤ μ := by
          have hcp : c ≤ p_j := by
            rw [hck₁]
            have hle_k : (k₁ : ℝ) ≤ ((k₁ + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k₁ j
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_k hf.a_pos.le)
              (by positivity)
          have hpd : p_j ≤ d := by
            rw [hdk₂]
            have hle_k : ((k₁ + j : ℕ) : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast by omega
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle_k hf.a_pos.le)
              (by positivity)
          rw [abs_le]
          have hc_le := abs_le.mp ((le_max_left _ _).trans (le_refl μ))
          have hd_le := abs_le.mp ((le_max_right _ _).trans (le_refl μ))
          exact ⟨by linarith, by linarith⟩
        calc
          |f (p_j, dyadicLimit f x₀ a p_j) - f (t, ivpSol f x₀ a t)|
              ≤ L * (|p_j - t| + |dyadicLimit f x₀ a p_j - ivpSol f x₀ a t|) := hlip
          _ ≤ L * (|p_j - t| + M * |p_j - t|) := by
              have hL_nn : 0 ≤ L := hf.L_pos.le
              gcongr
          _ = L * (M + 1) * |p_j - t| := by ring
          _ ≤ L * (M + 1) * μ :=
              mul_le_mul_of_nonneg_left hp_le_μ (mul_nonneg hf.L_pos.le (by linarith [hf.M_pos]))
      calc
        |f (p_j, eulerIter f x₀ a m (k₁ + j)) - f (t, ivpSol f x₀ a t)|
            ≤ |f (p_j, eulerIter f x₀ a m (k₁ + j)) - f (p_j, dyadicLimit f x₀ a p_j)| +
              |f (p_j, dyadicLimit f x₀ a p_j) - f (t, ivpSol f x₀ a t)| := abs_sub_le _ _ _
        _ ≤ L * ε + L * (M + 1) * μ := add_le_add h_part1 h_part2
    rw [h_err_sum]
    have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    calc
      |∑ j ∈ Finset.range r,
          (f (a * ((k₁ + j : ℕ) : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m (k₁ + j)) -
            f (t, ivpSol f x₀ a t))| / (r : ℝ)
          ≤ (∑ j ∈ Finset.range r,
              |f (a * ((k₁ + j : ℕ) : ℝ) / (2 : ℝ) ^ m, eulerIter f x₀ a m (k₁ + j)) -
                f (t, ivpSol f x₀ a t)|) / (r : ℝ) :=
            div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hr_pos_r.le
      _ ≤ (∑ _j ∈ Finset.range r, (L * ε + L * (M + 1) * μ)) / (r : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum h_term) hr_pos_r.le
      _ = L * ε + L * (M + 1) * μ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              mul_div_cancel_left₀ _ hr_pos_r.ne']
  have h_zero : Tendsto (fun ε : ℝ ↦ L * ε + L * (M + 1) * μ) (nhdsWithin 0 (Ioi 0))
      (nhds (L * 0 + L * (M + 1) * μ)) :=
    ((tendsto_id.const_mul L).add_const _).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto h_zero (eventually_nhdsWithin_of_forall fun ε hε ↦ h_eps ε hε)

/-- Dyadic difference-quotient convergence: if `(c_n), (d_n) ⊂ dyadicGrid a` both converge to
`t ∈ [0, a]` with `c_n < d_n` for all `n`, then `(x_{c_n} - x_{d_n}) / (c_n - d_n) → f(t, x(t))`. -/
theorem tendsto_dyadicLimit_slope {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t : ℝ} (ht : t ∈ Icc 0 a)
    {c d : ℕ → ℝ} (hc : ∀ n, c n ∈ dyadicGrid a) (hd : ∀ n, d n ∈ dyadicGrid a)
    (hct : Tendsto c atTop (nhds t)) (hdt : Tendsto d atTop (nhds t))
    (hcd : ∀ n, c n < d n) :
    Tendsto (fun n ↦ (dyadicLimit f x₀ a (c n) - dyadicLimit f x₀ a (d n)) / (c n - d n))
      atTop (nhds (f (t, ivpSol f x₀ a t))) := by
  have hμ : Tendsto (fun n ↦ L * (M + 1) * max |c n - t| |d n - t|) atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ |c n - t|) atTop (nhds 0) := by
      simpa using (hct.sub (tendsto_const_nhds (x := t))).abs
    have h2 : Tendsto (fun n ↦ |d n - t|) atTop (nhds 0) := by
      simpa using (hdt.sub (tendsto_const_nhds (x := t))).abs
    simpa using tendsto_const_nhds.mul (h1.max h2)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hμ
  simpa [Real.norm_eq_abs] using dyadicLimit_slope_bound hf ht (hc n) (hd n) (hcd n)

/-! ### Differentiability and translated IVP existence -/

/-- Auxiliary: given a sequence `u n → t` with `t < u n` in `[0, a]`, construct dyadic sequences
`t < c n < d n < u n` with `(d n - c n) / (u n - t) → 1`. -/
private lemma exists_dyadic_bracket_right {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc 0 a)
    {u : ℕ → ℝ} (hu_mem : ∀ n, u n ∈ Icc 0 a) (hut : ∀ n, t < u n)
    (hu_tend : Tendsto u atTop (nhds t)) :
    ∃ c d : ℕ → ℝ, (∀ n, c n ∈ dyadicGrid a) ∧ (∀ n, d n ∈ dyadicGrid a) ∧
      (∀ n, t < c n ∧ c n < d n ∧ d n < u n) ∧
      Tendsto c atTop (nhds t) ∧ Tendsto d atTop (nhds t) ∧
      Tendsto (fun n ↦ (d n - c n) / (u n - t)) atTop (nhds 1) := by
  have h_step : ∀ n : ℕ, ∃ c d : ℝ, c ∈ dyadicGrid a ∧ d ∈ dyadicGrid a ∧
      t < c ∧ c < d ∧ d < u n ∧ (u n - t) - 4 * ((u n - t) / (n + 5 : ℝ)) ≤ d - c := by
    intro n
    set δ := (u n - t) / (n + 5 : ℝ)
    have hδ : 0 < δ := div_pos (sub_pos.mpr (hut n)) (by positivity)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, a / (2 : ℝ) ^ m < δ := by
      have h0 : Tendsto (fun m : ℕ ↦ a * (1 / 2 : ℝ) ^ m) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      obtain ⟨m, hm⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds hδ))
      refine ⟨m, ?_⟩
      simpa [one_div_pow, div_eq_mul_inv] using hm m le_rfl
    have h_step_pos : 0 < a / (2 : ℝ) ^ m := by positivity
    obtain ⟨k₁, hk₁_lt, hk₁_lo, hk₁_hi⟩ := exists_dyadic_interval_around ha m ht
    have h_diff_u : 4 * (a / (2 : ℝ) ^ m) < u n - t := by
      have hn5 : (4 : ℝ) ≤ (n + 5 : ℝ) := by linarith
      calc
        4 * (a / (2 : ℝ) ^ m) ≤ (n + 5 : ℝ) * (a / (2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hn5 h_step_pos.le
        _ < (n + 5 : ℝ) * δ := mul_lt_mul_of_pos_left hm (by positivity)
        _ = u n - t := by dsimp [δ]; field_simp
    obtain ⟨k₂, hk₂_lt, hk₂_lo, hk₂_hi⟩ := exists_dyadic_interval_around ha m (hu_mem n)
    have hk₁₂ : k₁ + 4 ≤ k₂ := by
      by_contra hcon
      push Not at hcon
      have h_le : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) + 4 := by exact_mod_cast by omega
      have h_bound : u n - t ≤ 4 * (a / (2 : ℝ) ^ m) := by
        calc
          u n - t ≤ a * ((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - a * (k₁ : ℝ) / (2 : ℝ) ^ m :=
              by linarith
          _ = (((k₂ : ℝ) + 1) - (k₁ : ℝ)) * (a / (2 : ℝ) ^ m) := by push_cast; ring
          _ ≤ 4 * (a / (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right (by linarith) h_step_pos.le
      linarith
    let jc : ℕ := if t < a * ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m then k₁ + 1 else k₁ + 2
    let jd : ℕ := if a * (k₂ : ℝ) / (2 : ℝ) ^ m < u n then k₂ else k₂ - 1
    have hjc_le : jc ≤ k₁ + 2 := by dsimp [jc]; split_ifs <;> omega
    have hjd_ge : k₂ - 1 ≤ jd := by dsimp [jd]; split_ifs <;> omega
    have hjd_le : jd ≤ k₂ := by dsimp [jd]; split_ifs <;> omega
    have hjc_lt_jd : jc < jd := by dsimp [jc, jd]; split_ifs <;> omega
    have hjd_grid : jd ≤ 2 ^ m := le_trans hjd_le hk₂_lt.le
    have hjc_grid : jc ≤ 2 ^ m := le_trans hjc_lt_jd.le hjd_grid
    let c := a * (jc : ℝ) / (2 : ℝ) ^ m
    let d := a * (jd : ℝ) / (2 : ℝ) ^ m
    have htc : t < c := by
      dsimp [c, jc]
      split_ifs with hlt
      · exact hlt
      · have heq : t = a * ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m :=
          le_antisymm hk₁_hi (le_of_not_gt hlt)
        rw [heq]
        push_cast
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) ha) (by positivity)
    have hdu : d < u n := by
      dsimp [d, jd]
      split_ifs with hlt
      · exact hlt
      · have heq : u n = a * (k₂ : ℝ) / (2 : ℝ) ^ m := le_antisymm (le_of_not_gt hlt) hk₂_lo
        rw [heq]
        have hk₂_pos : 0 < k₂ := by omega
        have hcast : ((k₂ - 1 : ℕ) : ℝ) = (k₂ : ℝ) - 1 := by rw [Nat.cast_sub hk₂_pos]; norm_num
        rw [hcast]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) ha) (by positivity)
    have hcd : c < d := by
      dsimp [c, d]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hjc_lt_jd) ha)
        (by positivity)
    have h_len : (u n - t) - 4 * δ ≤ d - c := by
      have h_ct : c - t ≤ 2 * (a / (2 : ℝ) ^ m) := by
        have h_c_hi : c ≤ a * ((k₁ + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          dsimp [c]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hjc_le) ha.le) (by positivity)
        calc
          c - t ≤ a * ((k₁ + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m - a * (k₁ : ℝ) / (2 : ℝ) ^ m := by
              linarith
          _ = 2 * (a / (2 : ℝ) ^ m) := by push_cast; ring
      have h_ud : u n - d ≤ 2 * (a / (2 : ℝ) ^ m) := by
        have h_d_lo : a * ((k₂ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ d := by
          dsimp [d]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hjd_ge) ha.le) (by positivity)
        have hk₂_pos : 0 < k₂ := by omega
        have hcast : ((k₂ - 1 : ℕ) : ℝ) = (k₂ : ℝ) - 1 := by rw [Nat.cast_sub hk₂_pos]; norm_num
        calc
          u n - d ≤ a * ((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m -
              a * ((k₂ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by linarith
          _ = 2 * (a / (2 : ℝ) ^ m) := by rw [hcast]; push_cast; ring
      linarith
    exact ⟨c, d, ⟨m, jc, hjc_grid, rfl⟩, ⟨m, jd, hjd_grid, rfl⟩, htc, hcd, hdu, h_len⟩
  classical
  choose c d hc hd htc hcd hdu hlen using h_step
  refine ⟨c, d, hc, hd, fun n ↦ ⟨htc n, hcd n, hdu n⟩, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_tend
      (fun n ↦ (htc n).le) (fun n ↦ ((hcd n).trans (hdu n)).le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_tend
      (fun n ↦ ((htc n).trans (hcd n)).le) (fun n ↦ (hdu n).le)
  · have h_lo : ∀ n : ℕ, 1 - 4 / ((n : ℝ) + 5) ≤ (d n - c n) / (u n - t) := fun n ↦ by
      have hut_pos : 0 < u n - t := sub_pos.mpr (hut n)
      have h1 : (u n - t) * (1 - 4 / ((n : ℝ) + 5)) ≤ d n - c n := by
        have := hlen n
        linarith [show (u n - t) - 4 * ((u n - t) / (n + 5 : ℝ)) =
          (u n - t) * (1 - 4 / ((n : ℝ) + 5)) by ring]
      exact (le_div_iff₀ hut_pos).mpr (by linarith)
    have h_hi : ∀ n : ℕ, (d n - c n) / (u n - t) ≤ 1 := fun n ↦ by
      have hut_pos : 0 < u n - t := sub_pos.mpr (hut n)
      exact (div_le_one hut_pos).mpr (by linarith [htc n, hdu n])
    have h_lower_lim : Tendsto (fun n : ℕ ↦ 1 - 4 / ((n : ℝ) + 5)) atTop (nhds (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 5)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h_nat
    rw [sub_zero] at h_lower_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lower_lim tendsto_const_nhds h_lo h_hi

/-- Auxiliary: given a sequence `u n → t` with `u n < t` in `[0, a]`, construct dyadic sequences
`u n < c n < d n < t` with `(d n - c n) / (t - u n) → 1`. -/
private lemma exists_dyadic_bracket_left {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : t ∈ Icc 0 a)
    {u : ℕ → ℝ} (hu_mem : ∀ n, u n ∈ Icc 0 a) (hut : ∀ n, u n < t)
    (hu_tend : Tendsto u atTop (nhds t)) :
    ∃ c d : ℕ → ℝ, (∀ n, c n ∈ dyadicGrid a) ∧ (∀ n, d n ∈ dyadicGrid a) ∧
      (∀ n, u n < c n ∧ c n < d n ∧ d n < t) ∧
      Tendsto c atTop (nhds t) ∧ Tendsto d atTop (nhds t) ∧
      Tendsto (fun n ↦ (d n - c n) / (t - u n)) atTop (nhds 1) := by
  have h_step : ∀ n : ℕ, ∃ c d : ℝ, c ∈ dyadicGrid a ∧ d ∈ dyadicGrid a ∧
      u n < c ∧ c < d ∧ d < t ∧ (t - u n) - 4 * ((t - u n) / (n + 5 : ℝ)) ≤ d - c := by
    intro n
    set δ := (t - u n) / (n + 5 : ℝ)
    have hδ : 0 < δ := div_pos (sub_pos.mpr (hut n)) (by positivity)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, a / (2 : ℝ) ^ m < δ := by
      have h0 : Tendsto (fun m : ℕ ↦ a * (1 / 2 : ℝ) ^ m) atTop (nhds 0) := by
        simpa using tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
      obtain ⟨m, hm⟩ := eventually_atTop.mp (h0.eventually (gt_mem_nhds hδ))
      refine ⟨m, ?_⟩
      simpa [one_div_pow, div_eq_mul_inv] using hm m le_rfl
    have h_step_pos : 0 < a / (2 : ℝ) ^ m := by positivity
    obtain ⟨k₁, hk₁_lt, hk₁_lo, hk₁_hi⟩ := exists_dyadic_interval_around ha m (hu_mem n)
    have h_diff_t : 4 * (a / (2 : ℝ) ^ m) < t - u n := by
      have hn5 : (4 : ℝ) ≤ (n + 5 : ℝ) := by linarith
      calc
        4 * (a / (2 : ℝ) ^ m) ≤ (n + 5 : ℝ) * (a / (2 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right hn5 h_step_pos.le
        _ < (n + 5 : ℝ) * δ := mul_lt_mul_of_pos_left hm (by positivity)
        _ = t - u n := by dsimp [δ]; field_simp
    obtain ⟨k₂, hk₂_lt, hk₂_lo, hk₂_hi⟩ := exists_dyadic_interval_around ha m ht
    have hk₁₂ : k₁ + 4 ≤ k₂ := by
      by_contra hcon
      push Not at hcon
      have h_le : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) + 4 := by exact_mod_cast by omega
      have h_bound : t - u n ≤ 4 * (a / (2 : ℝ) ^ m) := by
        calc
          t - u n ≤ a * ((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m - a * (k₁ : ℝ) / (2 : ℝ) ^ m :=
              by linarith
          _ = (((k₂ : ℝ) + 1) - (k₁ : ℝ)) * (a / (2 : ℝ) ^ m) := by push_cast; ring
          _ ≤ 4 * (a / (2 : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_right (by linarith) h_step_pos.le
      linarith
    let jc : ℕ := if u n < a * ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m then k₁ + 1 else k₁ + 2
    let jd : ℕ := if a * (k₂ : ℝ) / (2 : ℝ) ^ m < t then k₂ else k₂ - 1
    have hjc_le : jc ≤ k₁ + 2 := by dsimp [jc]; split_ifs <;> omega
    have hjd_ge : k₂ - 1 ≤ jd := by dsimp [jd]; split_ifs <;> omega
    have hjd_le : jd ≤ k₂ := by dsimp [jd]; split_ifs <;> omega
    have hjc_lt_jd : jc < jd := by dsimp [jc, jd]; split_ifs <;> omega
    have hjd_grid : jd ≤ 2 ^ m := le_trans hjd_le hk₂_lt.le
    have hjc_grid : jc ≤ 2 ^ m := le_trans hjc_lt_jd.le hjd_grid
    let c := a * (jc : ℝ) / (2 : ℝ) ^ m
    let d := a * (jd : ℝ) / (2 : ℝ) ^ m
    have huc : u n < c := by
      dsimp [c, jc]
      split_ifs with hlt
      · exact hlt
      · have heq : u n = a * ((k₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m :=
          le_antisymm hk₁_hi (le_of_not_gt hlt)
        rw [heq]
        push_cast
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) ha) (by positivity)
    have hdt : d < t := by
      dsimp [d, jd]
      split_ifs with hlt
      · exact hlt
      · have heq : t = a * (k₂ : ℝ) / (2 : ℝ) ^ m := le_antisymm (le_of_not_gt hlt) hk₂_lo
        rw [heq]
        have hk₂_pos : 0 < k₂ := by omega
        have hcast : ((k₂ - 1 : ℕ) : ℝ) = (k₂ : ℝ) - 1 := by rw [Nat.cast_sub hk₂_pos]; norm_num
        rw [hcast]
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) ha) (by positivity)
    have hcd : c < d := by
      dsimp [c, d]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hjc_lt_jd) ha)
        (by positivity)
    have h_len : (t - u n) - 4 * δ ≤ d - c := by
      have h_cu : c - u n ≤ 2 * (a / (2 : ℝ) ^ m) := by
        have h_c_hi : c ≤ a * ((k₁ + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          dsimp [c]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hjc_le) ha.le) (by positivity)
        calc
          c - u n ≤ a * ((k₁ + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m - a * (k₁ : ℝ) / (2 : ℝ) ^ m := by
              linarith
          _ = 2 * (a / (2 : ℝ) ^ m) := by push_cast; ring
      have h_td : t - d ≤ 2 * (a / (2 : ℝ) ^ m) := by
        have h_d_lo : a * ((k₂ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ d := by
          dsimp [d]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hjd_ge) ha.le) (by positivity)
        have hk₂_pos : 0 < k₂ := by omega
        have hcast : ((k₂ - 1 : ℕ) : ℝ) = (k₂ : ℝ) - 1 := by rw [Nat.cast_sub hk₂_pos]; norm_num
        calc
          t - d ≤ a * ((k₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m -
              a * ((k₂ - 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by linarith
          _ = 2 * (a / (2 : ℝ) ^ m) := by rw [hcast]; push_cast; ring
      linarith
    exact ⟨c, d, ⟨m, jc, hjc_grid, rfl⟩, ⟨m, jd, hjd_grid, rfl⟩, huc, hcd, hdt, h_len⟩
  classical
  choose c d hc hd huc hcd hdt hlen using h_step
  refine ⟨c, d, hc, hd, fun n ↦ ⟨huc n, hcd n, hdt n⟩, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hu_tend tendsto_const_nhds
      (fun n ↦ (huc n).le) (fun n ↦ ((hcd n).trans (hdt n)).le)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le hu_tend tendsto_const_nhds
      (fun n ↦ ((huc n).trans (hcd n)).le) (fun n ↦ (hdt n).le)
  · have h_lo : ∀ n : ℕ, 1 - 4 / ((n : ℝ) + 5) ≤ (d n - c n) / (t - u n) := fun n ↦ by
      have hut_pos : 0 < t - u n := sub_pos.mpr (hut n)
      have h1 : (t - u n) * (1 - 4 / ((n : ℝ) + 5)) ≤ d n - c n := by
        have := hlen n
        linarith [show (t - u n) - 4 * ((t - u n) / (n + 5 : ℝ)) =
          (t - u n) * (1 - 4 / ((n : ℝ) + 5)) by ring]
      exact (le_div_iff₀ hut_pos).mpr (by linarith)
    have h_hi : ∀ n : ℕ, (d n - c n) / (t - u n) ≤ 1 := fun n ↦ by
      have hut_pos : 0 < t - u n := sub_pos.mpr (hut n)
      exact (div_le_one hut_pos).mpr (by linarith [huc n, hdt n])
    have h_lower_lim : Tendsto (fun n : ℕ ↦ 1 - 4 / ((n : ℝ) + 5)) atTop (nhds (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h_nat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 5)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h_nat
    rw [sub_zero] at h_lower_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h_lower_lim tendsto_const_nhds h_lo h_hi

private lemma hasDerivWithinAt_ivpSol_right {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t : ℝ} (ht : t ∈ Ico 0 a) :
    HasDerivWithinAt (ivpSol f x₀ a) (f (t, ivpSol f x₀ a t)) (Ioc t a) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Ioc t a \ {t} = Ioc t a := by
    ext s; simp only [Set.mem_sdiff, mem_Ioc, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ne_of_gt h.1⟩⟩
  rw [hdiff, Filter.tendsto_iff_seq_tendsto]
  intro u hu
  rw [tendsto_nhdsWithin_iff] at hu
  obtain ⟨hu_tend, hu_ev⟩ := hu
  rw [eventually_atTop] at hu_ev
  obtain ⟨N, hN⟩ := hu_ev
  have hu_shift_mem : ∀ n, u (n + N) ∈ Icc 0 a := fun n ↦
    ⟨ht.1.trans (hN (n + N) (Nat.le_add_left N n)).1.le, (hN (n + N) (Nat.le_add_left N n)).2⟩
  have hu_shift_lt : ∀ n, t < u (n + N) := fun n ↦ (hN (n + N) (Nat.le_add_left N n)).1
  have hu_shift_tend : Tendsto (fun n ↦ u (n + N)) atTop (nhds t) :=
    hu_tend.comp (tendsto_add_atTop_nat N)
  obtain ⟨c, d, hc, hd, hcd_ord, hct, hdt, hratio⟩ :=
    exists_dyadic_bracket_right hf.a_pos ⟨ht.1, ht.2.le⟩ hu_shift_mem hu_shift_lt hu_shift_tend
  have h_slope_cd := tendsto_dyadicLimit_slope hf ⟨ht.1, ht.2.le⟩ hc hd hct hdt
    (fun n ↦ (hcd_ord n).2.1)
  have h_mid : Tendsto
      (fun n ↦ (dyadicLimit f x₀ a (d n) - dyadicLimit f x₀ a (c n)) / (u (n + N) - t))
      atTop (nhds (f (t, ivpSol f x₀ a t))) := by
    have h_eq : ∀ n, (dyadicLimit f x₀ a (d n) - dyadicLimit f x₀ a (c n)) / (u (n + N) - t) =
        ((dyadicLimit f x₀ a (c n) - dyadicLimit f x₀ a (d n)) / (c n - d n)) *
          ((d n - c n) / (u (n + N) - t)) := fun n ↦ by
      have hcd_ne : c n - d n ≠ 0 := sub_ne_zero.mpr (hcd_ord n).2.1.ne
      field_simp [hcd_ne]
      ring
    simp_rw [h_eq]
    simpa using h_slope_cd.mul hratio
  have h_err1 : Tendsto (fun n ↦ (u (n + N) - d n) / (u (n + N) - t)) atTop (nhds 0) := by
    have h1 : ∀ n, (u (n + N) - d n) / (u (n + N) - t) =
        (1 - (d n - c n) / (u (n + N) - t)) - (c n - t) / (u (n + N) - t) := fun n ↦ by
      have hut_ne : u (n + N) - t ≠ 0 := sub_ne_zero.mpr (hu_shift_lt n).ne'
      field_simp [hut_ne]
      ring
    have h_nonneg : ∀ n, 0 ≤ (u (n + N) - d n) / (u (n + N) - t) := fun n ↦
      div_nonneg (sub_nonneg.mpr (hcd_ord n).2.2.le) (sub_pos.mpr (hu_shift_lt n)).le
    have h_le : ∀ n, (u (n + N) - d n) / (u (n + N) - t) ≤
        1 - (d n - c n) / (u (n + N) - t) := fun n ↦ by
      have h_ct_nonneg : 0 ≤ (c n - t) / (u (n + N) - t) :=
        div_nonneg (sub_nonneg.mpr (hcd_ord n).1.le) (sub_pos.mpr (hu_shift_lt n)).le
      linarith [h1 n]
    refine squeeze_zero h_nonneg h_le ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have h_err2 : Tendsto (fun n ↦ (c n - t) / (u (n + N) - t)) atTop (nhds 0) := by
    have h1 : ∀ n, (c n - t) / (u (n + N) - t) =
        (1 - (d n - c n) / (u (n + N) - t)) - (u (n + N) - d n) / (u (n + N) - t) := fun n ↦ by
      have hut_ne : u (n + N) - t ≠ 0 := sub_ne_zero.mpr (hu_shift_lt n).ne'
      field_simp [hut_ne]
      ring
    have h_nonneg : ∀ n, 0 ≤ (c n - t) / (u (n + N) - t) := fun n ↦
      div_nonneg (sub_nonneg.mpr (hcd_ord n).1.le) (sub_pos.mpr (hu_shift_lt n)).le
    have h_le : ∀ n, (c n - t) / (u (n + N) - t) ≤
        1 - (d n - c n) / (u (n + N) - t) := fun n ↦ by
      have h_ud_nonneg : 0 ≤ (u (n + N) - d n) / (u (n + N) - t) :=
        div_nonneg (sub_nonneg.mpr (hcd_ord n).2.2.le) (sub_pos.mpr (hu_shift_lt n)).le
      linarith [h1 n]
    refine squeeze_zero h_nonneg h_le ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have h_shift : Tendsto (fun n ↦ slope (ivpSol f x₀ a) t (u (n + N))) atTop
      (nhds (f (t, ivpSol f x₀ a t))) := by
    have h_bound : ∀ n, |slope (ivpSol f x₀ a) t (u (n + N)) -
        (dyadicLimit f x₀ a (d n) - dyadicLimit f x₀ a (c n)) / (u (n + N) - t)| ≤
        M * ((u (n + N) - d n) / (u (n + N) - t)) +
          M * ((c n - t) / (u (n + N) - t)) := fun n ↦ by
      have hut_pos : 0 < u (n + N) - t := sub_pos.mpr (hu_shift_lt n)
      have h_eq_d : dyadicLimit f x₀ a (d n) = ivpSol f x₀ a (d n) :=
        (ivpSol_eq_dyadicLimit hf (hd n)).symm
      have h_eq_c : dyadicLimit f x₀ a (c n) = ivpSol f x₀ a (c n) :=
        (ivpSol_eq_dyadicLimit hf (hc n)).symm
      rw [slope_def_field, h_eq_d, h_eq_c]
      have hsplit : (ivpSol f x₀ a (u (n + N)) - ivpSol f x₀ a t) / (u (n + N) - t) -
          (ivpSol f x₀ a (d n) - ivpSol f x₀ a (c n)) / (u (n + N) - t) =
          (ivpSol f x₀ a (u (n + N)) - ivpSol f x₀ a (d n)) / (u (n + N) - t) +
          (ivpSol f x₀ a (c n) - ivpSol f x₀ a t) / (u (n + N) - t) := by
        ring
      rw [hsplit]
      have hd_mem : d n ∈ Icc 0 a := dyadicGrid_subset_Icc hf.a_pos.le (hd n)
      have hc_mem : c n ∈ Icc 0 a := dyadicGrid_subset_Icc hf.a_pos.le (hc n)
      have hb1 : |ivpSol f x₀ a (u (n + N)) - ivpSol f x₀ a (d n)| ≤ M * (u (n + N) - d n) := by
        have h := abs_ivpSol_sub_le hf (hu_shift_mem n) hd_mem
        rwa [abs_of_nonneg (sub_nonneg.mpr (hcd_ord n).2.2.le)] at h
      have hb2 : |ivpSol f x₀ a (c n) - ivpSol f x₀ a t| ≤ M * (c n - t) := by
        have h := abs_ivpSol_sub_le hf hc_mem ⟨ht.1, ht.2.le⟩
        rwa [abs_of_nonneg (sub_nonneg.mpr (hcd_ord n).1.le)] at h
      calc
        |(ivpSol f x₀ a (u (n + N)) - ivpSol f x₀ a (d n)) / (u (n + N) - t) +
            (ivpSol f x₀ a (c n) - ivpSol f x₀ a t) / (u (n + N) - t)|
            ≤ |(ivpSol f x₀ a (u (n + N)) - ivpSol f x₀ a (d n)) / (u (n + N) - t)| +
              |(ivpSol f x₀ a (c n) - ivpSol f x₀ a t) / (u (n + N) - t)| := abs_add_le _ _
        _ = |ivpSol f x₀ a (u (n + N)) - ivpSol f x₀ a (d n)| / (u (n + N) - t) +
            |ivpSol f x₀ a (c n) - ivpSol f x₀ a t| / (u (n + N) - t) := by
            rw [abs_div, abs_div, abs_of_pos hut_pos]
        _ ≤ (M * (u (n + N) - d n)) / (u (n + N) - t) +
            (M * (c n - t)) / (u (n + N) - t) := by gcongr
        _ = M * ((u (n + N) - d n) / (u (n + N) - t)) +
            M * ((c n - t) / (u (n + N) - t)) := by ring
    have h_rhs : Tendsto (fun n ↦ M * ((u (n + N) - d n) / (u (n + N) - t)) +
        M * ((c n - t) / (u (n + N) - t))) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul h_err1).add (tendsto_const_nhds.mul h_err2)
    have h_norm : Tendsto (fun n ↦ slope (ivpSol f x₀ a) t (u (n + N)) -
        (dyadicLimit f x₀ a (d n) - dyadicLimit f x₀ a (c n)) / (u (n + N) - t))
        atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_rhs
      simpa [Real.norm_eq_abs] using h_bound n
    simpa using h_norm.add h_mid
  exact (tendsto_add_atTop_iff_nat N).mp h_shift

private lemma hasDerivWithinAt_ivpSol_left {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t : ℝ} (ht : t ∈ Ioc 0 a) :
    HasDerivWithinAt (ivpSol f x₀ a) (f (t, ivpSol f x₀ a t)) (Ico 0 t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hdiff : Ico 0 t \ {t} = Ico 0 t := by
    ext s; simp only [Set.mem_sdiff, mem_Ico, mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ne_of_lt h.2⟩⟩
  rw [hdiff, Filter.tendsto_iff_seq_tendsto]
  intro u hu
  rw [tendsto_nhdsWithin_iff] at hu
  obtain ⟨hu_tend, hu_ev⟩ := hu
  rw [eventually_atTop] at hu_ev
  obtain ⟨N, hN⟩ := hu_ev
  have hu_shift_mem : ∀ n, u (n + N) ∈ Icc 0 a := fun n ↦
    ⟨(hN (n + N) (Nat.le_add_left N n)).1, (hN (n + N) (Nat.le_add_left N n)).2.le.trans ht.2⟩
  have hu_shift_lt : ∀ n, u (n + N) < t := fun n ↦ (hN (n + N) (Nat.le_add_left N n)).2
  have hu_shift_tend : Tendsto (fun n ↦ u (n + N)) atTop (nhds t) :=
    hu_tend.comp (tendsto_add_atTop_nat N)
  obtain ⟨c, d, hc, hd, hcd_ord, hct, hdt, hratio⟩ :=
    exists_dyadic_bracket_left hf.a_pos ⟨ht.1.le, ht.2⟩ hu_shift_mem hu_shift_lt hu_shift_tend
  have h_slope_cd := tendsto_dyadicLimit_slope hf ⟨ht.1.le, ht.2⟩ hc hd hct hdt
    (fun n ↦ (hcd_ord n).2.1)
  have h_mid : Tendsto
      (fun n ↦ (dyadicLimit f x₀ a (d n) - dyadicLimit f x₀ a (c n)) / (t - u (n + N)))
      atTop (nhds (f (t, ivpSol f x₀ a t))) := by
    have h_eq : ∀ n, (dyadicLimit f x₀ a (d n) - dyadicLimit f x₀ a (c n)) / (t - u (n + N)) =
        ((dyadicLimit f x₀ a (c n) - dyadicLimit f x₀ a (d n)) / (c n - d n)) *
          ((d n - c n) / (t - u (n + N))) := fun n ↦ by
      have hcd_ne : c n - d n ≠ 0 := sub_ne_zero.mpr (hcd_ord n).2.1.ne
      field_simp [hcd_ne]
      ring
    simp_rw [h_eq]
    simpa using h_slope_cd.mul hratio
  have h_err1 : Tendsto (fun n ↦ (t - d n) / (t - u (n + N))) atTop (nhds 0) := by
    have h1 : ∀ n, (t - d n) / (t - u (n + N)) =
        (1 - (d n - c n) / (t - u (n + N))) - (c n - u (n + N)) / (t - u (n + N)) := fun n ↦ by
      have hut_ne : t - u (n + N) ≠ 0 := sub_ne_zero.mpr (hu_shift_lt n).ne'
      field_simp [hut_ne]
      ring
    have h_nonneg : ∀ n, 0 ≤ (t - d n) / (t - u (n + N)) := fun n ↦
      div_nonneg (sub_nonneg.mpr (hcd_ord n).2.2.le) (sub_pos.mpr (hu_shift_lt n)).le
    have h_le : ∀ n, (t - d n) / (t - u (n + N)) ≤
        1 - (d n - c n) / (t - u (n + N)) := fun n ↦ by
      have h_cu_nonneg : 0 ≤ (c n - u (n + N)) / (t - u (n + N)) :=
        div_nonneg (sub_nonneg.mpr (hcd_ord n).1.le) (sub_pos.mpr (hu_shift_lt n)).le
      linarith [h1 n]
    refine squeeze_zero h_nonneg h_le ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have h_err2 : Tendsto (fun n ↦ (c n - u (n + N)) / (t - u (n + N))) atTop (nhds 0) := by
    have h1 : ∀ n, (c n - u (n + N)) / (t - u (n + N)) =
        (1 - (d n - c n) / (t - u (n + N))) - (t - d n) / (t - u (n + N)) := fun n ↦ by
      have hut_ne : t - u (n + N) ≠ 0 := sub_ne_zero.mpr (hu_shift_lt n).ne'
      field_simp [hut_ne]
      ring
    have h_nonneg : ∀ n, 0 ≤ (c n - u (n + N)) / (t - u (n + N)) := fun n ↦
      div_nonneg (sub_nonneg.mpr (hcd_ord n).1.le) (sub_pos.mpr (hu_shift_lt n)).le
    have h_le : ∀ n, (c n - u (n + N)) / (t - u (n + N)) ≤
        1 - (d n - c n) / (t - u (n + N)) := fun n ↦ by
      have h_td_nonneg : 0 ≤ (t - d n) / (t - u (n + N)) :=
        div_nonneg (sub_nonneg.mpr (hcd_ord n).2.2.le) (sub_pos.mpr (hu_shift_lt n)).le
      linarith [h1 n]
    refine squeeze_zero h_nonneg h_le ?_
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hratio
  have h_shift : Tendsto (fun n ↦ slope (ivpSol f x₀ a) t (u (n + N))) atTop
      (nhds (f (t, ivpSol f x₀ a t))) := by
    have h_norm : Tendsto (fun n ↦ slope (ivpSol f x₀ a) t (u (n + N)) -
        (dyadicLimit f x₀ a (d n) - dyadicLimit f x₀ a (c n)) / (t - u (n + N)))
        atTop (nhds 0) := by
      have h_bound : ∀ n, |slope (ivpSol f x₀ a) t (u (n + N)) -
          (dyadicLimit f x₀ a (d n) - dyadicLimit f x₀ a (c n)) / (t - u (n + N))| ≤
          M * ((t - d n) / (t - u (n + N))) +
            M * ((c n - u (n + N)) / (t - u (n + N))) := fun n ↦ by
        have hut_pos : 0 < t - u (n + N) := sub_pos.mpr (hu_shift_lt n)
        have h_eq_d : dyadicLimit f x₀ a (d n) = ivpSol f x₀ a (d n) :=
          (ivpSol_eq_dyadicLimit hf (hd n)).symm
        have h_eq_c : dyadicLimit f x₀ a (c n) = ivpSol f x₀ a (c n) :=
          (ivpSol_eq_dyadicLimit hf (hc n)).symm
        rw [slope_def_field, h_eq_d, h_eq_c]
        have hsplit : (ivpSol f x₀ a (u (n + N)) - ivpSol f x₀ a t) / (u (n + N) - t) -
            (ivpSol f x₀ a (d n) - ivpSol f x₀ a (c n)) / (t - u (n + N)) =
            (ivpSol f x₀ a t - ivpSol f x₀ a (d n)) / (t - u (n + N)) +
            (ivpSol f x₀ a (c n) - ivpSol f x₀ a (u (n + N))) / (t - u (n + N)) := by
          have hut_ne : u (n + N) - t ≠ 0 := sub_ne_zero.mpr (hu_shift_lt n).ne
          have htu_ne : t - u (n + N) ≠ 0 := hut_pos.ne'
          field_simp [hut_ne, htu_ne]
          ring
        rw [hsplit]
        have hd_mem : d n ∈ Icc 0 a := dyadicGrid_subset_Icc hf.a_pos.le (hd n)
        have hc_mem : c n ∈ Icc 0 a := dyadicGrid_subset_Icc hf.a_pos.le (hc n)
        have hb1 : |ivpSol f x₀ a t - ivpSol f x₀ a (d n)| ≤ M * (t - d n) := by
          have h := abs_ivpSol_sub_le hf ⟨ht.1.le, ht.2⟩ hd_mem
          rwa [abs_of_nonneg (sub_nonneg.mpr (hcd_ord n).2.2.le)] at h
        have hb2 : |ivpSol f x₀ a (c n) - ivpSol f x₀ a (u (n + N))| ≤ M * (c n - u (n + N)) := by
          have h := abs_ivpSol_sub_le hf hc_mem (hu_shift_mem n)
          rwa [abs_of_nonneg (sub_nonneg.mpr (hcd_ord n).1.le)] at h
        calc
          |(ivpSol f x₀ a t - ivpSol f x₀ a (d n)) / (t - u (n + N)) +
              (ivpSol f x₀ a (c n) - ivpSol f x₀ a (u (n + N))) / (t - u (n + N))|
              ≤ |(ivpSol f x₀ a t - ivpSol f x₀ a (d n)) / (t - u (n + N))| +
                |(ivpSol f x₀ a (c n) - ivpSol f x₀ a (u (n + N))) / (t - u (n + N))| :=
              abs_add_le _ _
          _ = |ivpSol f x₀ a t - ivpSol f x₀ a (d n)| / (t - u (n + N)) +
              |ivpSol f x₀ a (c n) - ivpSol f x₀ a (u (n + N))| / (t - u (n + N)) := by
              rw [abs_div, abs_div, abs_of_pos hut_pos]
          _ ≤ (M * (t - d n)) / (t - u (n + N)) +
              (M * (c n - u (n + N))) / (t - u (n + N)) := by gcongr
          _ = M * ((t - d n) / (t - u (n + N))) +
              M * ((c n - u (n + N)) / (t - u (n + N))) := by ring
      have h_rhs : Tendsto (fun n ↦ M * ((t - d n) / (t - u (n + N))) +
          M * ((c n - u (n + N)) / (t - u (n + N)))) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds.mul h_err1).add (tendsto_const_nhds.mul h_err2)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_rhs
      simpa [Real.norm_eq_abs] using h_bound n
    simpa using h_norm.add h_mid
  exact (tendsto_add_atTop_iff_nat N).mp h_shift

private lemma hasDerivWithinAt_self_singleton {g : ℝ → ℝ} {g' x : ℝ} :
    HasDerivWithinAt g g' {x} x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp

/-- Differentiability of `ivpSol f x₀ a` within `[0, a]` at every `t ∈ [0, a]`, with derivative
`f (t, ivpSol f x₀ a t)`. -/
theorem hasDerivWithinAt_ivpSol {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t : ℝ} (ht : t ∈ Icc 0 a) :
    HasDerivWithinAt (ivpSol f x₀ a) (f (t, ivpSol f x₀ a t)) (Icc 0 a) t := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0t
  · have hR := hasDerivWithinAt_ivpSol_right hf ⟨le_rfl, hf.a_pos⟩
    have h_union : Icc 0 a = Ioc 0 a ∪ {0} := by
      ext s
      simp only [mem_Icc, mem_union, mem_Ioc, mem_singleton_iff]
      constructor
      · rintro ⟨h0s, hsa⟩
        rcases eq_or_lt_of_le h0s with rfl | h0s'
        · exact Or.inr rfl
        · exact Or.inl ⟨h0s', hsa⟩
      · rintro (⟨h0s, hsa⟩ | rfl)
        · exact ⟨h0s.le, hsa⟩
        · exact ⟨le_rfl, hf.a_pos.le⟩
    rw [h_union]
    exact hR.union hasDerivWithinAt_self_singleton
  · rcases eq_or_lt_of_le ht.2 with rfl | hta
    · have hL := hasDerivWithinAt_ivpSol_left hf ⟨h0t, le_rfl⟩
      have h_union : Icc 0 t = Ico 0 t ∪ {t} := by
        ext s
        simp only [mem_Icc, mem_union, mem_Ico, mem_singleton_iff]
        constructor
        · rintro ⟨h0s, hst⟩
          rcases eq_or_lt_of_le hst with heq | hlt
          · exact Or.inr heq
          · exact Or.inl ⟨h0s, hlt⟩
        · rintro (⟨h0s, hst⟩ | rfl)
          · exact ⟨h0s, hst.le⟩
          · exact ⟨h0t.le, le_rfl⟩
      rw [h_union]
      exact hL.union hasDerivWithinAt_self_singleton
    · have hR := hasDerivWithinAt_ivpSol_right hf ⟨h0t.le, hta⟩
      have hL := hasDerivWithinAt_ivpSol_left hf ⟨h0t, hta.le⟩
      have h_union : Icc 0 a = Ico 0 t ∪ {t} ∪ Ioc t a := by
        ext s
        simp only [mem_Icc, mem_union, mem_Ico, mem_singleton_iff, mem_Ioc]
        constructor
        · rintro ⟨h0s, hsa⟩
          rcases lt_trichotomy s t with hlt | rfl | hgt
          · exact Or.inl (Or.inl ⟨h0s, hlt⟩)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hgt, hsa⟩
        · rintro ((⟨h0s, hst⟩ | rfl) | ⟨hts, hsa⟩)
          · exact ⟨h0s, hst.le.trans hta.le⟩
          · exact ⟨h0t.le, hta.le⟩
          · exact ⟨h0t.le.trans hts.le, hsa⟩
      rw [h_union]
      exact (hL.union hasDerivWithinAt_self_singleton).union hR

/-- Interior two-sided differentiability: at every `t ∈ (0, a)`, `ivpSol f x₀ a` has the
classical derivative `f (t, ivpSol f x₀ a t)`. -/
theorem hasDerivAt_ivpSol {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D 0 x₀ a M L) {t : ℝ} (ht : t ∈ Ioo 0 a) :
    HasDerivAt (ivpSol f x₀ a) (f (t, ivpSol f x₀ a t)) t :=
  (hasDerivWithinAt_ivpSol hf ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Translated IVP existence for arbitrary `t₀ ∈ ℝ`: under
`IsLipschitzBoundedOnRect f D t₀ x₀ a M L`, there exists `x : ℝ → ℝ` with `x t₀ = x₀`,
`(t, x t) ∈ rect t₀ x₀ a M ⊆ D` for all `t ∈ [t₀, t₀ + a]`,
`HasDerivWithinAt x (f (t, x t)) (Icc t₀ (t₀ + a)) t` on `[t₀, t₀ + a]`, and two-sided
`HasDerivAt x (f (t, x t)) t` on `(t₀, t₀ + a)`. -/
theorem exists_ivpSol_translated {f : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {t₀ x₀ a M L : ℝ}
    (hf : IsLipschitzBoundedOnRect f D t₀ x₀ a M L) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧
      (∀ t ∈ Icc t₀ (t₀ + a), (t, x t) ∈ rect t₀ x₀ a M) ∧
      (∀ t ∈ Icc t₀ (t₀ + a), (t, x t) ∈ D) ∧
      (∀ t ∈ Icc t₀ (t₀ + a), HasDerivWithinAt x (f (t, x t)) (Icc t₀ (t₀ + a)) t) ∧
      (∀ t ∈ Ioo t₀ (t₀ + a), HasDerivAt x (f (t, x t)) t) := by
  let f₀ : ℝ × ℝ → ℝ := fun p ↦ f (p.1 + t₀, p.2)
  let D₀ : Set (ℝ × ℝ) := {p : ℝ × ℝ | (p.1 + t₀, p.2) ∈ D}
  have hf₀ : IsLipschitzBoundedOnRect f₀ D₀ 0 x₀ a M L := hf.shift
  let y : ℝ → ℝ := ivpSol f₀ x₀ a
  refine ⟨fun t ↦ y (t - t₀), ?_, ?_, ?_, ?_, ?_⟩
  · simp [y, ivpSol_zero hf₀]
  · intro t ht
    have ht₀ : t - t₀ ∈ Icc 0 a := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    have hy := ivpSol_mem_rect hf₀ ht₀
    rw [mem_rect_iff] at hy ⊢
    exact ⟨ht, hy.2⟩
  · intro t ht
    have ht₀ : t - t₀ ∈ Icc 0 a := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    have hy := ivpSol_mem_rect hf₀ ht₀
    rw [mem_rect_iff] at hy
    exact hf.subset_domain ⟨ht, hy.2⟩
  · intro t ht
    have ht₀ : t - t₀ ∈ Icc 0 a := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    have hy_deriv := hasDerivWithinAt_ivpSol hf₀ ht₀
    have hmaps : MapsTo (fun s : ℝ ↦ s - t₀) (Icc t₀ (t₀ + a)) (Icc 0 a) := fun s hs ↦
      ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have hcomp := hy_deriv.comp t ((hasDerivWithinAt_id t (Icc t₀ (t₀ + a))).sub_const t₀) hmaps
    simpa [f₀, y, Function.comp_def, sub_add_cancel] using hcomp
  · intro t ht
    have ht₀ : t - t₀ ∈ Ioo 0 a := ⟨sub_pos.mpr ht.1, by linarith [ht.2]⟩
    have hy_deriv := hasDerivAt_ivpSol hf₀ ht₀
    have hcomp := hy_deriv.comp t ((hasDerivAt_id t).sub_const t₀)
    simpa [f₀, y, Function.comp_def, sub_add_cancel] using hcomp

end Papers.arxiv_2411_06149
