module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01563.QuasicliqueDefs
public import Papers.arxiv_2403_01563.Concentration
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Papers.arxiv_2403_01563.ExtensionProperty

/-!
# Ordered Quasiclique Multiplicity and Asymptotic Helpers for `arXiv:2403.01563v1`

This module formalizes Section 8.3 (Claim 8.7 and Proposition 6.9) together with shared asymptotic
and graph-counting helpers for *The $k$-representation number of the random graph*
(`arXiv:2403.01563v1`) under standard Lean axioms, uniformly for base sets of size $l \in \{0, 2\}$:

- Shared asymptotic parameter bounds (`eventually_two_mul_constC_log_sq_le_exp_rpow`,
  `eventually_log_sq_le_rpow`, `quasiclique_param_bounds`) and induced-edge insertion identity
  (`inducedEdges_insert`).
- Section 8.3: Claim 8.7 (`claim8_7_multiplicity_lower`) and Proposition 6.9
  (`proposition6_9_ordered_quasicliques_count`).

## Main declarations

- `Papers.«arxiv-2403.01563».claim8_7_multiplicity_lower`
- `Papers.«arxiv-2403.01563».proposition6_9_ordered_quasicliques_count`

## Source correspondence

- `Section6.tex`: `\label{thm: multiplicity}`.
- `Section8.tex`: `\label{claim: multiplicity}` (Section 8.3).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset MeasureTheory ProbabilityTheory Real SimpleGraph

/-! ### 1. Asymptotic Parameter Bounds and Combinatorial Helpers -/

private theorem one_lt_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : (1 : ℝ) < Real.log n := by
  have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : Real.exp 1 < (n : ℝ) :=
    lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log n := Real.log_lt_log (Real.exp_pos 1) hexp

/-- Eventually for large $n$, $2 c \log^2 n \le \exp(c_1 (\log n)^{2\varepsilon})$. -/
theorem eventually_two_mul_constC_log_sq_le_exp_rpow {c₁ ε : ℝ} (hc₁ : 0 < c₁) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      2 * constC * (Real.log n) ^ 2 ≤ Real.exp (c₁ * (Real.log n) ^ (2 * ε)) := by
  let k : ℕ := Nat.ceil (1 / ε) + 1
  have hk_gt : 2 < (k : ℝ) * (2 * ε) := by
    have hk1 : 1 / ε < (k : ℝ) := by
      have : (Nat.ceil (1 / ε) : ℝ) < (k : ℝ) := by dsimp [k]; push_cast; linarith
      exact lt_of_le_of_lt (Nat.le_ceil _) this
    have hmul : (1 / ε) * (2 * ε) < (k : ℝ) * (2 * ε) :=
      mul_lt_mul_of_pos_right hk1 (by positivity)
    have hid : (1 / ε) * (2 * ε) = 2 := by field_simp [hε.ne']
    linarith
  have hexp_pos : 0 < (k : ℝ) * (2 * ε) - 2 := sub_pos.mpr hk_gt
  let C : ℝ := 2 * constC * (k.factorial : ℝ) / c₁ ^ k
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have htend_pow : Tendsto (fun n : ℕ ↦ (Real.log n) ^ ((k : ℝ) * (2 * ε) - 2)) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp htend_log
  filter_upwards [Filter.eventually_ge_atTop 3, htend_pow.eventually_ge_atTop C] with n hn3 hpow
  have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
  have hy_nn : 0 ≤ c₁ * (Real.log n) ^ (2 * ε) := by positivity
  have h1 := Real.pow_div_factorial_le_exp (c₁ * (Real.log n) ^ (2 * ε)) hy_nn k
  have hpow_eq : (c₁ * (Real.log n) ^ (2 * ε)) ^ k =
      c₁ ^ k * (Real.log n) ^ ((k : ℝ) * (2 * ε)) := by
    rw [mul_pow, ← Real.rpow_natCast ((Real.log n) ^ (2 * ε)) k,
      ← Real.rpow_mul hlog_pos.le, mul_comm (2 * ε) (k : ℝ)]
  have hsplit : (Real.log n) ^ ((k : ℝ) * (2 * ε)) =
      (Real.log n) ^ (2 : ℝ) * (Real.log n) ^ ((k : ℝ) * (2 * ε) - 2) := by
    rw [← Real.rpow_add hlog_pos]; congr 1; ring
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hck_pos : (0 : ℝ) < c₁ ^ k := by positivity
  have hbound : 2 * constC * (Real.log n) ^ 2 ≤
      c₁ ^ k * (Real.log n) ^ ((k : ℝ) * (2 * ε)) / (k.factorial : ℝ) := by
    rw [hsplit, ← Real.rpow_two (Real.log n), le_div_iff₀ hfac_pos]
    have hmul := mul_le_mul_of_nonneg_left hpow
      (by positivity : 0 ≤ c₁ ^ k * (Real.log n) ^ (2 : ℝ))
    have hLHS : c₁ ^ k * (Real.log n) ^ (2 : ℝ) * C =
        2 * constC * (Real.log n) ^ (2 : ℝ) * (k.factorial : ℝ) := by
      dsimp [C]; field_simp [hck_pos.ne']
    linarith
  calc 2 * constC * (Real.log n) ^ 2
      ≤ c₁ ^ k * (Real.log n) ^ ((k : ℝ) * (2 * ε)) / (k.factorial : ℝ) := hbound
    _ = (c₁ * (Real.log n) ^ (2 * ε)) ^ k / (k.factorial : ℝ) := by rw [← hpow_eq]
    _ ≤ Real.exp (c₁ * (Real.log n) ^ (2 * ε)) := h1

/-- Eventually for large $n$, $M \log^2 n \le n^r$ for any $r > 0$. -/
theorem eventually_log_sq_le_rpow {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * (Real.log n) ^ 2 ≤ (n : ℝ) ^ r := by
  rcases le_or_gt M 0 with hM | hM
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : M * (Real.log n) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hM (sq_nonneg _)
    exact h1.trans (Real.rpow_nonneg hn_pos.le _)
  · have ho : (fun x : ℝ ↦ (Real.log x) ^ (2 : ℝ)) =o[atTop] (fun x : ℝ ↦ x ^ r) :=
      isLittleO_log_rpow_rpow_atTop (2 : ℝ) hr
    have hb := ho.bound (show (0 : ℝ) < 1 / M by positivity)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
      Filter.eventually_ge_atTop 3] with n hbn hn3
    have hlog_pos : 0 < Real.log n := lt_trans zero_lt_one (one_lt_log_of_three_le hn3)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.rpow_two] at hbn
    have hmul := mul_le_mul_of_nonneg_left hbn hM.le
    have hid : M * (1 / M * (n : ℝ) ^ r) = (n : ℝ) ^ r := by field_simp [hM.ne']
    linarith

/-- Standing parameter consequences for Section 8: once $n \ge n_0(\varepsilon, B)$, all bounds on
$\log n$, $\alpha$, $t$, $\alpha^2 \log n$, and $\alpha \cdot c \log n$ hold uniformly. -/
theorem quasiclique_param_bounds {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 0 ≤ B) :
    ∃ n₀ : ℕ, ∀ ⦃n t : ℕ⦄ ⦃α : ℝ⦄, n₀ ≤ n →
      (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log n⌋₊ →
      3 ≤ n ∧ 1 < Real.log n ∧ 0 < α ∧ α ^ (-2 : ℤ) ≤ Real.log n ∧
        (t : ℝ) ≤ constC * (Real.log n) ^ 2 ∧
        (Real.log n) ^ (2 * ε) ≤ α ^ 2 * Real.log n ∧
        B ≤ constC * Real.log n ∧ B ≤ (t : ℝ) ∧ t ≤ n ∧
        B ≤ α * (constC * Real.log n) := by
  have htend_log : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ n : ℕ in atTop, max 1 B ≤ constC * Real.log n := by
    have h := htend_log.eventually_ge_atTop (max 1 B / constC)
    filter_upwards [h] with n hn
    have hmul := mul_le_mul_of_nonneg_left hn constC_pos.le
    have hid : constC * (max 1 B / constC) = max 1 B := by field_simp [constC_pos.ne']
    linarith
  have hev_t_lb : ∀ᶠ n : ℕ in atTop, B + 1 ≤ 4 * constC * Real.log n := by
    have h := htend_log.eventually_ge_atTop ((B + 1) / (4 * constC))
    filter_upwards [h] with n hn
    have h4c : 0 < 4 * constC := mul_pos (by norm_num) constC_pos
    have hmul := mul_le_mul_of_nonneg_left hn h4c.le
    have hid : 4 * constC * ((B + 1) / (4 * constC)) = B + 1 := by field_simp [constC_pos.ne']
    linarith
  have hev_t_n : ∀ᶠ n : ℕ in atTop, constC * (Real.log n) ^ 2 ≤ (n : ℝ) := by
    simpa [Real.rpow_one] using eventually_log_sq_le_rpow (r := 1) one_pos constC
  have hev_alpha_log : ∀ᶠ n : ℕ in atTop, B ≤ constC * (Real.log n) ^ ((1 / 2 : ℝ) + ε) := by
    have h := ((tendsto_rpow_atTop (by positivity : 0 < (1 / 2 : ℝ) + ε)).comp
      htend_log).eventually_ge_atTop (B / constC)
    filter_upwards [h] with n hn
    dsimp only [Function.comp_apply] at hn
    have hmul := mul_le_mul_of_nonneg_left hn constC_pos.le
    have hid : constC * (B / constC) = B := by field_simp [constC_pos.ne']
    linarith
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp
    ((Filter.eventually_ge_atTop 3).and
      (hev_log.and (hev_t_lb.and (hev_t_n.and hev_alpha_log))))
  refine ⟨n₀, fun n t α hn hα₁ hα₂ ht ↦ ?_⟩
  obtain ⟨hn3, hlogB, ht_lb, ht_n, hαlog⟩ := hn₀ n hn
  have hlog_gt : (1 : ℝ) < Real.log n := one_lt_log_of_three_le hn3
  have hlog_pos : 0 < Real.log n := by linarith
  have hinv_pos : 0 < 1 / Real.log n := by positivity
  have hα_pos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos hinv_pos _) hα₁
  obtain ⟨hinv_sq, ht_le⟩ := t_le_constC_log_sq hn3 hε hα₁ ht
  have hα_rpow_eq : (1 / Real.log n) ^ ((1 / 2 : ℝ) - ε) = (Real.log n) ^ (ε - 1 / 2) := by
    rw [one_div, Real.inv_rpow hlog_pos.le, ← Real.rpow_neg hlog_pos.le]
    congr 1; ring
  have hα_ge : (Real.log n) ^ (ε - 1 / 2) ≤ α := hα_rpow_eq ▸ hα₁
  have hα2_log : (Real.log n) ^ (2 * ε) ≤ α ^ 2 * Real.log n := by
    have h1 : (Real.log n) ^ (2 * ε - 1) ≤ α ^ 2 := by
      have hsq := mul_self_le_mul_self (Real.rpow_nonneg hlog_pos.le _) hα_ge
      rw [← Real.rpow_add hlog_pos, ← sq] at hsq
      convert hsq using 2; ring
    have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
    rw [← Real.rpow_add_one hlog_pos.ne'] at h2
    convert h2 using 2; ring
  have hα_inv_sq : (4 : ℝ) ≤ α ^ (-2 : ℤ) := by
    have hsq : α ^ 2 ≤ 1 / 4 := by nlinarith
    rw [zpow_neg, zpow_two, ← sq]
    exact (le_inv_comm₀ (by positivity) (pow_pos hα_pos 2)).mpr (by norm_num; exact hsq)
  have ht_ge_B : B ≤ (t : ℝ) := by
    have hfl : constC * α ^ (-2 : ℤ) * Real.log n - 1 < (t : ℝ) := by
      rw [ht]; exact Nat.sub_one_lt_floor _
    have h4 : 4 * constC * Real.log n ≤ constC * α ^ (-2 : ℤ) * Real.log n := by
      calc 4 * constC * Real.log n
          = constC * 4 * Real.log n := by ring
        _ ≤ constC * α ^ (-2 : ℤ) * Real.log n := by gcongr; exact constC_pos.le
    linarith
  have ht_le_n : t ≤ n := by exact_mod_cast le_trans ht_le ht_n
  have hα_constC : B ≤ α * (constC * Real.log n) := by
    have h1 : constC * (Real.log n) ^ ((1 / 2 : ℝ) + ε) ≤ α * (constC * Real.log n) := by
      have hmul := mul_le_mul_of_nonneg_right hα_ge hlog_pos.le
      rw [← Real.rpow_add_one hlog_pos.ne'] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul constC_pos.le
      convert hmul2 using 1
      · congr 2; ring
      · ring
    exact le_trans hαlog h1
  exact ⟨hn3, hlog_gt, hα_pos, hinv_sq, ht_le, hα2_log,
    le_trans (le_max_right 1 B) hlogB, ht_ge_B, ht_le_n, hα_constC⟩

/-- Inserting a fresh vertex `v ∉ S` adds `inducedDeg G S v` induced edges. -/
theorem inducedEdges_insert {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    {v : V} (hv : v ∉ S) :
    inducedEdges G (insert v S) = inducedEdges G S + inducedDeg G S v := by
  let _ : DecidableRel G.Adj := Classical.decRel _
  rw [inducedEdges_eq_card_filter_powersetCard, inducedEdges_eq_card_filter_powersetCard,
    inducedDeg_eq_card_filter]
  set P_all := ((insert v S).powersetCard 2).filter fun e ↦
    ∀ u ∈ e, ∀ w ∈ e, u ≠ w → G.Adj u w
  set P_S := (S.powersetCard 2).filter fun e ↦
    ∀ u ∈ e, ∀ w ∈ e, u ≠ w → G.Adj u w
  let P_v := (S.filter (G.Adj v)).image (fun w ↦ ({v, w} : Finset V))
  have hpart : P_all = P_S ∪ P_v := by
    ext e
    simp only [P_all, P_S, P_v, Finset.mem_union, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨hsub, hcard⟩, hadj⟩
      by_cases hve : v ∈ e
      · right
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        simp only [Finset.mem_insert, Finset.mem_singleton] at hve
        rcases hve with rfl | rfl
        · have hbS : b ∈ S := (Finset.mem_insert.mp (hsub (by simp))).resolve_left hab.symm
          exact ⟨b, ⟨hbS, hadj v (by simp) b (by simp) hab⟩, rfl⟩
        · have haS : a ∈ S := (Finset.mem_insert.mp (hsub (by simp))).resolve_left hab
          exact ⟨a, ⟨haS, hadj v (by simp) a (by simp) hab.symm⟩, Finset.pair_comm v a⟩
      · left
        refine ⟨⟨fun x hx ↦ (Finset.mem_insert.mp (hsub hx)).resolve_left
          (fun h ↦ hve (h ▸ hx)), hcard⟩, hadj⟩
    · rintro (⟨⟨hsub, hcard⟩, hadj⟩ | ⟨w, ⟨hwS, hadjvw⟩, rfl⟩)
      · exact ⟨⟨hsub.trans (Finset.subset_insert v S), hcard⟩, hadj⟩
      · have hvw : v ≠ w := fun h ↦ hv (h ▸ hwS)
        refine ⟨⟨Finset.insert_subset_iff.mpr ⟨by simp,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hwS)⟩,
          Finset.card_pair hvw⟩, fun a ha b hb hab ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadjvw
        · exact hadjvw.symm
        · exact (hab rfl).elim
  have hdisj : Disjoint P_S P_v := by
    rw [Finset.disjoint_left]
    intro e heS hev
    rw [Finset.mem_filter, Finset.mem_powersetCard] at heS
    rw [Finset.mem_image] at hev
    obtain ⟨w, _, rfl⟩ := hev
    exact hv (heS.1.1 (by simp))
  have hinj : Set.InjOn (fun w ↦ ({v, w} : Finset V)) (S.filter (G.Adj v)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hw₁S : w₁ ∈ S := (Finset.mem_filter.mp hw₁).1
    have hv₁ : v ≠ w₁ := fun h ↦ hv (h ▸ hw₁S)
    have hmem : w₁ ∈ ({v, w₂} : Finset V) := by
      change w₁ ∈ (fun w ↦ ({v, w} : Finset V)) w₂
      rw [← heq]; simp
    exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left hv₁.symm)
  rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj]

private theorem map_uniformOn_finset_of_const_fiber {α β : Type*} [DecidableEq β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {s : Finset α} {t : Finset β} {f : α → β} (hs : s.Nonempty)
    (hf_mem : ∀ x ∈ s, f x ∈ t) {c : ℕ} (hc : 0 < c)
    (hfiber : ∀ y ∈ t, (s.filter fun x ↦ f x = y).card = c) :
    (uniformOn (s : Set α)).map f = uniformOn (t : Set β) := by
  classical
  have hscard : s.card = t.card * c := by
    calc s.card = ∑ y ∈ t, (s.filter fun x ↦ f x = y).card :=
          Finset.card_eq_sum_card_fiberwise hf_mem
      _ = ∑ _y ∈ t, c := Finset.sum_congr rfl fun y hy ↦ hfiber y hy
      _ = t.card * c := by rw [Finset.sum_const, smul_eq_mul]
  have htpos : 0 < t.card := by
    have := Finset.card_pos.mpr hs
    nlinarith
  ext A hA
  rw [Measure.map_apply_of_aemeasurable (Finset.aemeasurable_uniformOn_finset s f) hA]
  have hfA : (uniformOn (s : Set α)) (f ⁻¹' A) =
      ((s.filter fun x ↦ f x ∈ A).card : ENNReal) / (s.card : ENNReal) := by
    have hsub : (s.filter fun x ↦ f x ∈ A : Finset α) ⊆ s := Finset.filter_subset _ _
    have heq : (s : Set α) ∩ f ⁻¹' A = ((s.filter fun x ↦ f x ∈ A : Finset α) : Set α) := by
      ext x; simp
    rw [← uniformOn_inter_self s.finite_toSet, heq, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr hsub]
  have htA : (uniformOn (t : Set β)) A =
      ((t.filter fun y ↦ y ∈ A).card : ENNReal) / (t.card : ENNReal) := by
    have hsub : (t.filter fun y ↦ y ∈ A : Finset β) ⊆ t := Finset.filter_subset _ _
    have heq : (t : Set β) ∩ A = ((t.filter fun y ↦ y ∈ A : Finset β) : Set β) := by
      ext y; simp
    rw [← uniformOn_inter_self t.finite_toSet, heq, uniformOn_apply_finset,
      Finset.inter_eq_right.mpr hsub]
  have hfib_A : (s.filter fun x ↦ f x ∈ A).card = (t.filter fun y ↦ y ∈ A).card * c := by
    have hmap : Set.MapsTo f (s.filter fun x ↦ f x ∈ A : Finset α)
        (t.filter fun y ↦ y ∈ A : Finset β) := fun x hx ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
      exact ⟨hf_mem x hx.1, hx.2⟩
    calc (s.filter fun x ↦ f x ∈ A).card
        = ∑ y ∈ t.filter fun y ↦ y ∈ A,
            ((s.filter fun x ↦ f x ∈ A).filter fun x ↦ f x = y).card :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ = ∑ _y ∈ t.filter fun y ↦ y ∈ A, c := by
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hy_mem : y ∈ t := (Finset.mem_filter.mp hy).1
          have hy_A : y ∈ A := (Finset.mem_filter.mp hy).2
          have hfilt : (s.filter fun x ↦ f x ∈ A).filter (fun x ↦ f x = y) =
              s.filter (fun x ↦ f x = y) := by
            ext x; simp only [Finset.mem_filter]
            exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hy_A⟩, h.2⟩⟩
          rw [hfilt, hfiber y hy_mem]
      _ = (t.filter fun y ↦ y ∈ A).card * c := by rw [Finset.sum_const, smul_eq_mul]
  rw [hfA, htA, hfib_A, hscard]
  push_cast
  have hc_ne : (c : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hc_top : (c : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top c
  rw [ENNReal.mul_div_mul_right _ _ hc_ne hc_top]

/-! ### 2. Section 8.3: Claim 8.7 and Proposition 6.9 -/

private theorem card_tupleFinset_of_injective {V : Type*} {m : ℕ} {x : Fin m → V}
    (hx : Function.Injective x) : (tupleFinset x).card = m := by
  classical
  calc (tupleFinset x).card
      = (Finset.univ : Finset (Fin m)).card := by
        refine (Finset.card_bij (fun (i : Fin m) _ ↦ x i)
          (fun i _ ↦ mem_tupleFinset_iff.mpr ⟨i, rfl⟩)
          (fun _ _ _ _ h ↦ hx h)
          (fun v hv ↦ by
            obtain ⟨i, rfl⟩ := mem_tupleFinset_iff.mp hv
            exact ⟨i, Finset.mem_univ _, rfl⟩)).symm
    _ = m := Finset.card_fin m

private theorem card_tuplePrefix_of_injective {V : Type*} {m : ℕ} {x : Fin m → V}
    (hx : Function.Injective x) {s : ℕ} (hs : s ≤ m) : (tuplePrefix x s).card = s := by
  classical
  calc (tuplePrefix x s).card
      = (Finset.range s).card := by
        refine (Finset.card_bij
          (fun (i : ℕ) (hi : i ∈ Finset.range s) ↦ x ⟨i, (Finset.mem_range.mp hi).trans_le hs⟩)
          (fun i hi ↦ mem_tuplePrefix_iff.mpr
            ⟨⟨i, (Finset.mem_range.mp hi).trans_le hs⟩, Finset.mem_range.mp hi, rfl⟩)
          (fun _ _ _ _ h ↦ congrArg Fin.val (hx h))
          (fun v hv ↦ by
            obtain ⟨k, hk, rfl⟩ := mem_tuplePrefix_iff.mp hv
            exact ⟨k.1, Finset.mem_range.mpr hk, rfl⟩)).symm
    _ = s := Finset.card_range s

private noncomputable def permExtensions {V : Type*} [Fintype V] {l : ℕ} (t : ℕ) (u : Fin l → V)
    (Q : Finset V) : Finset (Fin t → V) := by
  classical
  exact Finset.univ.filter fun x ↦
    Function.Injective x ∧ tupleFinset x = Q ∧ ∀ i : Fin l, ∀ h : i.1 < t, x ⟨i.1, h⟩ = u i

private theorem mem_permExtensions_iff {V : Type*} [Fintype V] {l t : ℕ} {u : Fin l → V}
    {Q : Finset V} {x : Fin t → V} :
    x ∈ permExtensions t u Q ↔
      Function.Injective x ∧ tupleFinset x = Q ∧ ∀ i : Fin l, ∀ h : i.1 < t, x ⟨i.1, h⟩ = u i := by
  dsimp [permExtensions]
  simp

private theorem tuplePrefix_init_eq {V : Type*} {l t : ℕ} {u : Fin l → V} {x : Fin t → V}
    (hlt : l ≤ t) (hx : ∀ i : Fin l, ∀ h : i.1 < t, x ⟨i.1, h⟩ = u i) :
    tuplePrefix x l = tupleFinset u := by
  classical
  ext v
  simp only [mem_tuplePrefix_iff, mem_tupleFinset_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k.1, hk⟩, (hx ⟨k.1, hk⟩ k.2).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i.1, i.2.trans_le hlt⟩, i.2, hx i (i.2.trans_le hlt)⟩

private theorem card_permExtensions {V : Type*} [Fintype V] {l t : ℕ} (u : Fin l → V)
    (hu : Function.Injective u) {Q : Finset V} (hQ : Q.card = t) (hUQ : tupleFinset u ⊆ Q)
    (hlt : l ≤ t) :
    (permExtensions t u Q).card = (t - l).factorial := by
  classical
  let U := tupleFinset u
  let R := Q \ U
  have hUcard : U.card = l := card_tupleFinset_of_injective hu
  have hRcard : R.card = t - l := by
    dsimp [R]; rw [Finset.card_sdiff_of_subset hUQ, hQ, hUcard]
  let eR : Fin (t - l) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
  rw [← Fintype.card_fin (t - l), ← Fintype.card_perm (α := Fin (t - l))]
  refine Finset.card_bij
    (fun x hx ↦
      have hx' := mem_permExtensions_iff.mp hx
      have hmemR : ∀ i : Fin (t - l), x ⟨l + i.1, by omega⟩ ∈ R := fun i ↦ by
        refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
        · have hmem : x ⟨l + i.1, by omega⟩ ∈ tupleFinset x :=
            mem_tupleFinset_iff.mpr ⟨⟨l + i.1, by omega⟩, rfl⟩
          rwa [hx'.2.1] at hmem
        · intro hmem
          obtain ⟨j, hj⟩ := mem_tupleFinset_iff.mp hmem
          have hxj : x ⟨j.1, j.2.trans_le hlt⟩ = x ⟨l + i.1, by omega⟩ := by
            rw [hx'.2.2 j (j.2.trans_le hlt), hj]
          have hval := congrArg Fin.val (hx'.1 hxj)
          dsimp only at hval
          have hjlt := j.2
          omega
      Equiv.ofBijective
        (fun i ↦ eR.symm ⟨x ⟨l + i.1, by omega⟩, hmemR i⟩)
        ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq ↦ by
          have h1 : (⟨x ⟨l + i₁.1, by omega⟩, hmemR i₁⟩ : R) =
              ⟨x ⟨l + i₂.1, by omega⟩, hmemR i₂⟩ := eR.symm.injective heq
          have h2 := congrArg Fin.val (hx'.1 (congrArg Subtype.val h1))
          dsimp only at h2
          exact Fin.ext (by omega)))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' := mem_permExtensions_iff.mp hx₁
    have hx₂' := mem_permExtensions_iff.mp hx₂
    ext k
    by_cases hkl : k.1 < l
    · rw [hx₁'.2.2 ⟨k.1, hkl⟩ k.2, hx₂'.2.2 ⟨k.1, hkl⟩ k.2]
    · have hk_ge : l ≤ k.1 := not_lt.mp hkl
      have hk_lt : k.1 < t := k.2
      have h1 := congrArg Subtype.val
        (eR.symm.injective (DFunLike.congr_fun heq ⟨k.1 - l, by omega⟩))
      have hidx : (⟨l + (k.1 - l), by omega⟩ : Fin t) = k := Fin.ext (Nat.add_sub_of_le hk_ge)
      simpa [hidx] using h1
  · intro σ _
    let x : Fin t → V := fun k ↦
      if h : k.1 < l then u ⟨k.1, h⟩ else (eR (σ ⟨k.1 - l, by omega⟩)).1
    have hx_inj : Function.Injective x := by
      intro k₁ k₂ heq
      dsimp [x] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (congrArg (fun z : Fin l ↦ z.1) (hu heq))
      · exfalso
        have hmem := (eR (σ ⟨k₂.1 - l, by omega⟩)).2
        have hUmem : u ⟨k₁.1, h1⟩ ∈ U := mem_tupleFinset_iff.mpr ⟨⟨k₁.1, h1⟩, rfl⟩
        rw [heq] at hUmem
        exact (Finset.mem_sdiff.mp hmem).2 hUmem
      · exfalso
        have hmem := (eR (σ ⟨k₁.1 - l, by omega⟩)).2
        have hUmem : u ⟨k₂.1, h2⟩ ∈ U := mem_tupleFinset_iff.mpr ⟨⟨k₂.1, h2⟩, rfl⟩
        rw [← heq] at hUmem
        exact (Finset.mem_sdiff.mp hmem).2 hUmem
      · have heq' := σ.injective (eR.injective (Subtype.ext heq))
        have hval := congrArg Fin.val heq'
        dsimp only at hval
        have hk₁ := not_lt.mp h1
        have hk₂ := not_lt.mp h2
        exact Fin.ext (by omega)
    have hx_finset : tupleFinset x = Q := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨k, rfl⟩ := mem_tupleFinset_iff.mp hv
        dsimp [x]
        split_ifs with hk
        · exact hUQ (mem_tupleFinset_iff.mpr ⟨⟨k.1, hk⟩, rfl⟩)
        · exact (Finset.mem_sdiff.mp (eR (σ ⟨k.1 - l, by omega⟩)).2).1
      · rw [card_tupleFinset_of_injective hx_inj, hQ]
    refine ⟨x, mem_permExtensions_iff.mpr ⟨hx_inj, hx_finset, fun i hi ↦ ?_⟩, ?_⟩
    · simp [x, i.2]
    · ext i
      have hnot : ¬ (l + i.1 < l) := by omega
      have hmemR : x ⟨l + i.1, by omega⟩ ∈ R := by
        dsimp [x]; rw [dite_eq_right hnot]; exact (eR (σ _)).2
      change (eR.symm ⟨x ⟨l + i.1, by omega⟩, hmemR⟩).1 = (σ i).1
      have heq : (⟨x ⟨l + i.1, by omega⟩, hmemR⟩ : R) = eR (σ i) :=
        Subtype.ext (by simp [x, hnot])
      rw [heq, Equiv.symm_apply_apply]

private theorem inducedEdges_tuplePrefix_eq {V : Type*} (G : SimpleGraph V) {l t : ℕ}
    (hlt : l ≤ t) {x : Fin t → V} (hx_inj : Function.Injective x) :
    ∀ m ≤ t, l ≤ m →
      inducedEdges G (tuplePrefix x m) = inducedEdges G (tuplePrefix x l) +
        ∑ s ∈ Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m),
          inducedDeg G (tuplePrefix x s.1) (x s) := by
  classical
  intro m hmt hlm
  induction m with
  | zero =>
    have hl0 : l = 0 := by omega
    subst hl0
    have hfilt : (Finset.univ.filter fun s : Fin t ↦ 0 ≤ s.1 ∧ s.1 < 0) = ∅ := by
      ext s; simp
    rw [hfilt, Finset.sum_empty, add_zero]
  | succ m ih =>
    rcases hlm.eq_or_lt with h_eq | hlt_m
    · subst h_eq
      have hfilt : (Finset.univ.filter fun s : Fin t ↦ m + 1 ≤ s.1 ∧ s.1 < m + 1) = ∅ := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; omega
      rw [hfilt, Finset.sum_empty, add_zero]
    · have hm_lt : m < t := hmt
      have hpref_succ : tuplePrefix x (m + 1) = insert (x ⟨m, hm_lt⟩) (tuplePrefix x m) := by
        ext v
        simp only [mem_tuplePrefix_iff, Finset.mem_insert]
        constructor
        · rintro ⟨k, hk, rfl⟩
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkm | rfl
          · right; exact ⟨k, hkm, rfl⟩
          · left; congr 1
        · rintro (rfl | ⟨k, hk, rfl⟩)
          · exact ⟨⟨m, hm_lt⟩, Nat.lt_succ_self m, rfl⟩
          · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      have hnot : x ⟨m, hm_lt⟩ ∉ tuplePrefix x m := by
        rw [mem_tuplePrefix_iff]
        rintro ⟨k, hk, heq⟩
        have hval := congrArg Fin.val (hx_inj heq)
        dsimp only at hval
        omega
      have hfilt : (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m + 1) =
          insert ⟨m, hm_lt⟩ (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        omega
      have hs_not : (⟨m, hm_lt⟩ : Fin t) ∉
          Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < m) := by simp
      rw [hpref_succ, inducedEdges_insert G (tuplePrefix x m) hnot,
        ih (Nat.le_of_succ_le hmt) (Nat.lt_succ_iff.mp hlt_m), hfilt,
        Finset.sum_insert hs_not]
      dsimp only
      omega

private theorem permExtensions_mem_admissibleTuples_of_inPM {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {α : ℝ} {l t : ℕ} {u : Fin l → V} {Q : Finset V}
    (hlt : l ≤ t) (hQT : inducedEdges G Q = quasicliqueEdges α t)
    {x : Fin t → V} (hx : x ∈ permExtensions t u Q)
    (hmid : ∀ s : Fin t, l ≤ s.1 → constC * Real.log (Fintype.card V) ≤ (s.1 : ℝ) →
      InPM (inducedDeg G (tuplePrefix x s.1) (x s) : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))) :
    x ∈ (admissibleTuples G α α t u).filter fun y ↦ tupleFinset y = Q := by
  classical
  obtain ⟨hx_inj, hx_finset, hx_u⟩ := mem_permExtensions_iff.mp hx
  rw [Finset.mem_filter, mem_admissibleTuples_iff]
  refine ⟨⟨fun s ↦ if l ≤ s.1 then inducedDeg G (tuplePrefix x s.1) (x s) else 0, ?_, ?_⟩,
    hx_finset⟩
  · rw [mem_backwardDegreeSeqs_iff]
    have hsum : quasicliqueEdges α t = inducedEdges G (tupleFinset u) +
        ∑ i : Fin t, if l ≤ i.1 then inducedDeg G (tuplePrefix x i.1) (x i) else 0 := by
      have htot := inducedEdges_tuplePrefix_eq G hlt hx_inj t le_rfl hlt
      have hpt : tuplePrefix x t = tupleFinset x := by
        ext v; simp [mem_tuplePrefix_iff, mem_tupleFinset_iff]
      have hfilt_eq : (Finset.univ.filter fun s : Fin t ↦ l ≤ s.1 ∧ s.1 < t) =
          Finset.univ.filter (fun s : Fin t ↦ l ≤ s.1) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_iff_left s.2
      rw [hpt, hx_finset, hQT, tuplePrefix_init_eq hlt hx_u, hfilt_eq] at htot
      rw [htot]
      congr 1
      rw [← Finset.sum_filter (p := fun i : Fin t ↦ l ≤ i.1)]
    refine ⟨fun i hi ↦ by simp [not_le.mpr hi], fun i hi ↦ ?_, fun i hi hlog ↦ ?_, hsum⟩
    · simp only [hi, ↓reduceIte]
      have hle : inducedDeg G (tuplePrefix x i.1) (x i) ≤ (tuplePrefix x i.1).card := by
        rw [inducedDeg_eq_card_filter]; exact Finset.card_filter_le _ _
      rw [card_tuplePrefix_of_injective hx_inj i.2.le] at hle
      exact hle
    · simpa [hi] using hmid i hi hlog
  · rw [mem_admissibleTuplesFor_iff]
    refine ⟨hx_u, fun s hls ↦ ?_⟩
    rw [mem_extNeighbors_iff]
    refine ⟨?_, by simp [hls]⟩
    rw [mem_tuplePrefix_iff]
    rintro ⟨k, hk, heq⟩
    have hval := congrArg Fin.val (hx_inj heq)
    omega

private theorem card_permExtensions_prefixSet_fiber {V : Type*} [Fintype V] [DecidableEq V]
    {l t : ℕ} (u : Fin l → V) (hu : Function.Injective u) {Q : Finset V} (hQ : Q.card = t)
    (hUQ : tupleFinset u ⊆ Q) (hlt : l ≤ t) {s : Fin t} (hls : l ≤ s.1)
    {v : V} (hv : v ∈ Q \ tupleFinset u)
    {A : Finset V} (hA : A ∈ ((Q \ tupleFinset u).erase v).powersetCard (s.1 - l)) :
    ((permExtensions t u Q).filter fun x ↦
        x s = v ∧ tuplePrefix x s.1 \ tupleFinset u = A).card =
      (s.1 - l).factorial * (t - 1 - s.1).factorial := by
  classical
  let U := tupleFinset u
  let R := Q \ U
  have hs_lt : s.1 < t := s.2
  have hUcard : U.card = l := card_tupleFinset_of_injective hu
  have hRcard : R.card = t - l := by
    dsimp [R]; rw [Finset.card_sdiff_of_subset hUQ, hQ, hUcard]
  obtain ⟨hA_sub, hA_card⟩ := Finset.mem_powersetCard.mp hA
  let B := R.erase v \ A
  have hB_card : B.card = t - 1 - s.1 := by
    have hRv : (R.erase v).card = t - l - 1 := by
      rw [Finset.card_erase_of_mem hv, hRcard]
    dsimp [B]
    rw [Finset.card_sdiff_of_subset hA_sub, hRv, hA_card]
    omega
  let eA : Fin (s.1 - l) ≃ A := (Fintype.equivFinOfCardEq (by simp [hA_card])).symm
  let eB : Fin (t - 1 - s.1) ≃ B := (Fintype.equivFinOfCardEq (by simp [hB_card])).symm
  rw [← Fintype.card_fin (s.1 - l), ← Fintype.card_fin (t - 1 - s.1), ← Fintype.card_perm,
    ← Fintype.card_perm, ← Fintype.card_prod]
  refine Finset.card_bij
    (fun x hx ↦
      have hx' := Finset.mem_filter.mp hx
      have hxp := mem_permExtensions_iff.mp hx'.1
      have hmemA : ∀ i : Fin (s.1 - l), x ⟨l + i.1, by omega⟩ ∈ A := fun i ↦ by
        have hi_lt := i.2
        have hmem_sdiff : x ⟨l + i.1, by omega⟩ ∈ tuplePrefix x s.1 \ U := by
          rw [Finset.mem_sdiff]
          refine ⟨mem_tuplePrefix_iff.mpr ⟨⟨l + i.1, by omega⟩, by dsimp only; omega, rfl⟩, ?_⟩
          intro hmem
          obtain ⟨j, hj⟩ := mem_tupleFinset_iff.mp hmem
          have hval := congrArg Fin.val (hxp.1 ((hxp.2.2 j (j.2.trans_le hlt)).trans hj))
          dsimp only at hval
          have hjlt := j.2
          omega
        rwa [hx'.2.2] at hmem_sdiff
      have hmemB : ∀ i : Fin (t - 1 - s.1), x ⟨s.1 + 1 + i.1, by omega⟩ ∈ B := fun i ↦ by
        have hi_lt := i.2
        have hmemQ : x ⟨s.1 + 1 + i.1, by omega⟩ ∈ Q := by
          have hmem : x ⟨s.1 + 1 + i.1, by omega⟩ ∈ tupleFinset x :=
            mem_tupleFinset_iff.mpr ⟨⟨s.1 + 1 + i.1, by omega⟩, rfl⟩
          rwa [hxp.2.1] at hmem
        have hnotU : x ⟨s.1 + 1 + i.1, by omega⟩ ∉ U := by
          intro hmem
          obtain ⟨j, hj⟩ := mem_tupleFinset_iff.mp hmem
          have hval := congrArg Fin.val (hxp.1 ((hxp.2.2 j (j.2.trans_le hlt)).trans hj))
          dsimp only at hval
          have hjlt := j.2
          omega
        have hnev : x ⟨s.1 + 1 + i.1, by omega⟩ ≠ v := by
          intro heqv
          have heqv' : x ⟨s.1 + 1 + i.1, by omega⟩ = x s := heqv.trans hx'.2.1.symm
          have hval := congrArg Fin.val (hxp.1 heqv')
          dsimp only at hval
          omega
        have hnotA : x ⟨s.1 + 1 + i.1, by omega⟩ ∉ A := by
          intro hmemA
          rw [← hx'.2.2, Finset.mem_sdiff] at hmemA
          obtain ⟨k, hk, heqk⟩ := mem_tuplePrefix_iff.mp hmemA.1
          have hval := congrArg Fin.val (hxp.1 heqk)
          dsimp only at hval
          omega
        exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hnev, Finset.mem_sdiff.mpr ⟨hmemQ, hnotU⟩⟩, hnotA⟩
      (Equiv.ofBijective
        (fun i ↦ eA.symm ⟨x ⟨l + i.1, by omega⟩, hmemA i⟩)
        ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq ↦ by
          have h1 := congrArg Subtype.val (eA.symm.injective heq)
          have h2 := congrArg Fin.val (hxp.1 h1)
          dsimp only at h2
          exact Fin.ext (by omega)),
       Equiv.ofBijective
        (fun i ↦ eB.symm ⟨x ⟨s.1 + 1 + i.1, by omega⟩, hmemB i⟩)
        ((Finite.injective_iff_bijective).mp fun i₁ i₂ heq ↦ by
          have h1 := congrArg Subtype.val (eB.symm.injective heq)
          have h2 := congrArg Fin.val (hxp.1 h1)
          dsimp only at h2
          exact Fin.ext (by omega))))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro x₁ hx₁ x₂ hx₂ heq
    have hxp₁ := mem_permExtensions_iff.mp (Finset.mem_filter.mp hx₁).1
    have hxp₂ := mem_permExtensions_iff.mp (Finset.mem_filter.mp hx₂).1
    have hv₁ := (Finset.mem_filter.mp hx₁).2.1
    have hv₂ := (Finset.mem_filter.mp hx₂).2.1
    ext k
    by_cases h1 : k.1 < l
    · rw [hxp₁.2.2 ⟨k.1, h1⟩ k.2, hxp₂.2.2 ⟨k.1, h1⟩ k.2]
    · by_cases h2 : k.1 < s.1
      · have hk1 := not_lt.mp h1
        have hfst := DFunLike.congr_fun (congrArg Prod.fst heq) ⟨k.1 - l, by omega⟩
        have hval := congrArg Subtype.val (eA.symm.injective hfst)
        simpa [show l + (k.1 - l) = k.1 by omega] using hval
      · by_cases h3 : k.1 = s.1
        · rw [Fin.ext h3, hv₁, hv₂]
        · have hk2 := not_lt.mp h2
          have hklt := k.2
          have hsnd := DFunLike.congr_fun (congrArg Prod.snd heq) ⟨k.1 - (s.1 + 1), by omega⟩
          have hval := congrArg Subtype.val (eB.symm.injective hsnd)
          simpa [show s.1 + 1 + (k.1 - (s.1 + 1)) = k.1 by omega] using hval
  · rintro ⟨σ₁, σ₂⟩ _
    let x : Fin t → V := fun k ↦
      if h1 : k.1 < l then u ⟨k.1, h1⟩
      else if h2 : k.1 < s.1 then (eA (σ₁ ⟨k.1 - l, by omega⟩)).1
      else if h3 : k.1 = s.1 then v
      else (eB (σ₂ ⟨k.1 - (s.1 + 1), by omega⟩)).1
    have hx_mem_U : ∀ {w : V}, w ∈ U → w ∉ R := fun hw hR ↦ (Finset.mem_sdiff.mp hR).2 hw
    have hx_inj : Function.Injective x := by
      have hlt_imp : ∀ k₁ k₂ : Fin t, k₁.1 < k₂.1 → x k₁ = x k₂ → False := by
        intro k₁ k₂ h12 heq
        by_cases hk₂_l : k₂.1 < l
        · have hk₁_l : k₁.1 < l := lt_trans h12 hk₂_l
          have hval : (⟨k₁.1, hk₁_l⟩ : Fin l) = ⟨k₂.1, hk₂_l⟩ :=
            hu (by simpa [x, hk₁_l, hk₂_l] using heq)
          have hval' := congrArg (fun z : Fin l ↦ z.1) hval
          dsimp only at hval'; omega
        · have hk₂_l' := not_lt.mp hk₂_l
          by_cases hk₂_s : k₂.1 < s.1
          · have hx₂_A : x k₂ ∈ A := by
              dsimp [x]; rw [dite_eq_right hk₂_l, dite_eq_left hk₂_s]; exact (eA _).2
            have hx₂_R : x k₂ ∈ R := (Finset.mem_erase.mp (hA_sub hx₂_A)).2
            by_cases hk₁_l : k₁.1 < l
            · have hx₁_U : x k₁ ∈ U := by
                dsimp [x]; rw [dite_eq_left hk₁_l]; exact mem_tupleFinset_iff.mpr ⟨_, rfl⟩
              exact hx_mem_U hx₁_U (heq ▸ hx₂_R)
            · have hk₁_l' := not_lt.mp hk₁_l
              have hk₁_s : k₁.1 < s.1 := lt_trans h12 hk₂_s
              have heq' : (eA (σ₁ ⟨k₁.1 - l, by omega⟩)).1 =
                  (eA (σ₁ ⟨k₂.1 - l, by omega⟩)).1 := by
                dsimp only [x] at heq
                rwa [dite_eq_right hk₁_l, dite_eq_left hk₁_s,
                  dite_eq_right hk₂_l, dite_eq_left hk₂_s] at heq
              have hval := congrArg (fun z : Fin (s.1 - l) ↦ z.1)
                (σ₁.injective (eA.injective (Subtype.ext heq')))
              dsimp only at hval; omega
          · have hk₂_s' := not_lt.mp hk₂_s
            by_cases hk₂_eq : k₂.1 = s.1
            · have hx₂_v : x k₂ = v := by
                dsimp [x]
                rw [dite_eq_right hk₂_l, dite_eq_right hk₂_s, dite_eq_left hk₂_eq]
              by_cases hk₁_l : k₁.1 < l
              · have hx₁_U : x k₁ ∈ U := by
                  dsimp [x]; rw [dite_eq_left hk₁_l]; exact mem_tupleFinset_iff.mpr ⟨_, rfl⟩
                exact hx_mem_U hx₁_U (heq ▸ hx₂_v ▸ hv)
              · have hk₁_l' := not_lt.mp hk₁_l
                have hk₁_s : k₁.1 < s.1 := lt_of_lt_of_eq h12 hk₂_eq
                have hx₁_A : x k₁ ∈ A := by
                  dsimp [x]; rw [dite_eq_right hk₁_l, dite_eq_left hk₁_s]; exact (eA _).2
                have hnev := (Finset.mem_erase.mp (hA_sub hx₁_A)).1
                exact hnev (heq.trans hx₂_v)
            · have hx₂_B : x k₂ ∈ B := by
                dsimp [x]
                rw [dite_eq_right hk₂_l, dite_eq_right hk₂_s, dite_eq_right hk₂_eq]
                exact (eB _).2
              have hx₂_erase := (Finset.mem_sdiff.mp hx₂_B).1
              have hx₂_R := (Finset.mem_erase.mp hx₂_erase).2
              have hx₂_nev := (Finset.mem_erase.mp hx₂_erase).1
              have hx₂_notA := (Finset.mem_sdiff.mp hx₂_B).2
              by_cases hk₁_l : k₁.1 < l
              · have hx₁_U : x k₁ ∈ U := by
                  dsimp [x]; rw [dite_eq_left hk₁_l]; exact mem_tupleFinset_iff.mpr ⟨_, rfl⟩
                exact hx_mem_U hx₁_U (heq ▸ hx₂_R)
              · have hk₁_l' := not_lt.mp hk₁_l
                by_cases hk₁_s : k₁.1 < s.1
                · have hx₁_A : x k₁ ∈ A := by
                    dsimp [x]; rw [dite_eq_right hk₁_l, dite_eq_left hk₁_s]; exact (eA _).2
                  exact hx₂_notA (heq ▸ hx₁_A)
                · by_cases hk₁_eq : k₁.1 = s.1
                  · have hx₁_v : x k₁ = v := by
                      dsimp [x]
                      rw [dite_eq_right hk₁_l, dite_eq_right hk₁_s, dite_eq_left hk₁_eq]
                    exact hx₂_nev (heq.symm.trans hx₁_v)
                  · have hk₁_s' := not_lt.mp hk₁_s
                    have hk₁_lt := k₁.2
                    have hk₂_lt := k₂.2
                    have heq' : (eB (σ₂ ⟨k₁.1 - (s.1 + 1), by omega⟩)).1 =
                        (eB (σ₂ ⟨k₂.1 - (s.1 + 1), by omega⟩)).1 := by
                      dsimp only [x] at heq
                      rwa [dite_eq_right hk₁_l, dite_eq_right hk₁_s, dite_eq_right hk₁_eq,
                        dite_eq_right hk₂_l, dite_eq_right hk₂_s, dite_eq_right hk₂_eq] at heq
                    have hval := congrArg (fun z : Fin (t - 1 - s.1) ↦ z.1)
                      (σ₂.injective (eB.injective (Subtype.ext heq')))
                    dsimp only at hval; omega
      intro k₁ k₂ heq
      rcases lt_trichotomy k₁.1 k₂.1 with hlt12 | heq12 | hgt12
      · exact (hlt_imp k₁ k₂ hlt12 heq).elim
      · exact Fin.ext heq12
      · exact (hlt_imp k₂ k₁ hgt12 heq.symm).elim
    have hx_Q : tupleFinset x = Q := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro w hw
        obtain ⟨k, rfl⟩ := mem_tupleFinset_iff.mp hw
        dsimp [x]
        split_ifs
        · exact hUQ (mem_tupleFinset_iff.mpr ⟨_, rfl⟩)
        · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hA_sub (eA _).2)).2).1
        · exact (Finset.mem_sdiff.mp hv).1
        · exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (eB _).2).1).2).1
      · rw [card_tupleFinset_of_injective hx_inj, hQ]
    have hx_u : ∀ i : Fin l, ∀ h : i.1 < t, x ⟨i.1, h⟩ = u i := fun i _ ↦ by
      simp [x, i.2]
    have hx_s : x s = v := by
      have h1 : ¬ s.1 < l := not_lt.mpr hls
      simp [x, h1]
    have hx_pref_A : tuplePrefix x s.1 \ U = A := by
      have hsub : tuplePrefix x s.1 \ U ⊆ A := by
        intro w hw
        obtain ⟨hpref, hnotU⟩ := Finset.mem_sdiff.mp hw
        obtain ⟨k, hks, rfl⟩ := mem_tuplePrefix_iff.mp hpref
        dsimp [x]
        split_ifs with h1
        · exact (hnotU (mem_tupleFinset_iff.mpr ⟨⟨k.1, h1⟩, by simp [x, h1]⟩)).elim
        · exact (eA _).2
      have hcard_pref : (tuplePrefix x s.1 \ U).card = A.card := by
        have hUsub : U ⊆ tuplePrefix x s.1 := by
          dsimp [U]
          rw [← tuplePrefix_init_eq hlt hx_u]
          intro w hw
          obtain ⟨k, hkl, rfl⟩ := mem_tuplePrefix_iff.mp hw
          exact mem_tuplePrefix_iff.mpr ⟨k, lt_of_lt_of_le hkl hls, rfl⟩
        rw [Finset.card_sdiff_of_subset hUsub, card_tuplePrefix_of_injective hx_inj s.2.le,
          hUcard, hA_card]
      exact Finset.eq_of_subset_of_card_le hsub hcard_pref.ge
    refine ⟨x, Finset.mem_filter.mpr ⟨mem_permExtensions_iff.mpr ⟨hx_inj, hx_Q, hx_u⟩,
      hx_s, hx_pref_A⟩, ?_⟩
    ext i
    · have hi_lt := i.2
      have h1 : ¬ (l + i.1 < l) := by omega
      have h2 : l + i.1 < s.1 := by omega
      have hmemA' : x ⟨l + i.1, by omega⟩ ∈ A := by
        dsimp [x]; rw [dite_eq_right h1, dite_eq_left h2]; exact (eA _).2
      change (eA.symm ⟨x ⟨l + i.1, by omega⟩, hmemA'⟩).1 = (σ₁ i).1
      have heq : (⟨x ⟨l + i.1, by omega⟩, hmemA'⟩ : A) = eA (σ₁ i) := by
        apply Subtype.ext; dsimp [x]; rw [dite_eq_right h1, dite_eq_left h2]; congr 2; ext; simp
      rw [heq, Equiv.symm_apply_apply]
    · have hi_lt := i.2
      have h1 : ¬ (s.1 + 1 + i.1 < l) := by omega
      have h2 : ¬ (s.1 + 1 + i.1 < s.1) := by omega
      have h3 : s.1 + 1 + i.1 ≠ s.1 := by omega
      have hmemB' : x ⟨s.1 + 1 + i.1, by omega⟩ ∈ B := by
        dsimp [x]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]; exact (eB _).2
      change (eB.symm ⟨x ⟨s.1 + 1 + i.1, by omega⟩, hmemB'⟩).1 = (σ₂ i).1
      have heq : (⟨x ⟨s.1 + 1 + i.1, by omega⟩, hmemB'⟩ : B) = eB (σ₂ i) := by
        apply Subtype.ext
        dsimp [x]; rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h3]; congr 2; ext; simp
      rw [heq, Equiv.symm_apply_apply]

private theorem claim8_7_fiber_bad_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {α : ℝ} {t l : ℕ} (u : Fin l → V) (hu : Function.Injective u)
    {Q : Finset V} (hQcard : Q.card = t)
    (hQdeg : ∀ v ∈ Q, InPM (inducedDeg G Q v : ℝ) ((1 / 2 + α) * (t : ℝ)) (3 * α / 4 * (t : ℝ)))
    (hUQ : tupleFinset u ⊆ Q) (hl : l = 0 ∨ l = 2) (ht1280 : 1280 ≤ t)
    (hα_pos : 0 < α) (hα₂ : α ≤ 1 / 2)
    (hαlog : 1280 ≤ α * (constC * Real.log (Fintype.card V)))
    {s : Fin t} (hls : l ≤ s.1) (hs_log : constC * Real.log (Fintype.card V) ≤ (s.1 : ℝ))
    {v : V} (hv : v ∈ Q \ tupleFinset u)
    [inst : DecidablePred fun x : Fin t → V ↦
      ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))] :
    ((((permExtensions t u Q).filter fun x ↦ x s = v).filter fun x ↦
        ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
          ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))).card : ℝ) ≤
      2 * Real.exp (-(α ^ 2 * constC * Real.log (Fintype.card V) / 75)) *
        (((permExtensions t u Q).filter fun x ↦ x s = v).card : ℝ) := by
  let PermQv := (permExtensions t u Q).filter fun x ↦ x s = v
  classical
  set n := Fintype.card V
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  have hclog_pos : 0 < constC * Real.log n := by
    by_contra hle
    have : α * (constC * Real.log n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα_pos.le (not_lt.mp hle)
    linarith
  have hs_pos : (0 : ℝ) < (s.1 : ℝ) := lt_of_lt_of_le hclog_pos hs_log
  set U := tupleFinset u
  set R := Q \ U
  have hUcard : U.card = l := card_tupleFinset_of_injective hu
  have hRcard : R.card = t - l := by dsimp [R]; rw [Finset.card_sdiff_of_subset hUQ, hQcard, hUcard]
  let _ : MeasurableSpace (Fin t → V) := ⊤
  let _ : MeasurableSpace (Finset V) := ⊤
  let prefixSet : (Fin t → V) → Finset V := fun x ↦ tuplePrefix x s.1 \ U
  let M' := t - l - 1
  let m' := s.1 - l
  let d' := ((R.erase v).filter (G.Adj v)).card
  let a := inducedDeg G U v
  have hvQ : v ∈ Q := (Finset.mem_sdiff.mp hv).1
  have hR_erase_card : (R.erase v).card = M' := by
    dsimp [M']; rw [Finset.card_erase_of_mem hv, hRcard]
  have hm'_le_M' : m' ≤ M' := by dsimp [m', M']; have hs_lt := s.2; omega
  obtain ⟨A₀, hA₀⟩ : ((R.erase v).powersetCard m').Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_powersetCard, hR_erase_card]; exact Nat.choose_pos hm'_le_M')
  have hc_pos : 0 < (s.1 - l).factorial * (t - 1 - s.1).factorial := by positivity
  have hfib_eq : ∀ A : Finset V, (PermQv.filter fun x ↦ prefixSet x = A) =
      (permExtensions t u Q).filter fun x ↦ x s = v ∧ tuplePrefix x s.1 \ tupleFinset u = A :=
    fun A ↦ by ext x; simp only [PermQv, prefixSet, U, Finset.mem_filter, and_assoc]
  have hPermQv_ne : PermQv.Nonempty := by
    have hfib0 := card_permExtensions_prefixSet_fiber u hu hQcard hUQ hlt hls hv hA₀
    rw [← hfib_eq A₀] at hfib0
    have : 0 < (PermQv.filter fun x ↦ prefixSet x = A₀).card := hfib0 ▸ hc_pos
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp this
    exact ⟨x₀, (Finset.mem_filter.mp hx₀).1⟩
  have hpref_sub : ∀ x ∈ PermQv, prefixSet x ⊆ R.erase v := by
    intro x hx w hw
    obtain ⟨hxP, hxs⟩ := Finset.mem_filter.mp hx
    have hxp := mem_permExtensions_iff.mp hxP
    obtain ⟨hpref, hnotU⟩ := Finset.mem_sdiff.mp hw
    obtain ⟨k, hks, rfl⟩ := mem_tuplePrefix_iff.mp hpref
    have hne : x k ≠ v := by
      rw [← hxs]; intro heq
      have hval := congrArg Fin.val (hxp.1 heq)
      omega
    have hwQ : x k ∈ Q := by rw [← hxp.2.1]; exact mem_tupleFinset_iff.mpr ⟨k, rfl⟩
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨hwQ, hnotU⟩⟩
  have hUsub_pref : ∀ x ∈ PermQv, U ⊆ tuplePrefix x s.1 := by
    intro x hx
    have hxp := mem_permExtensions_iff.mp (Finset.mem_filter.mp hx).1
    dsimp [U]; rw [← tuplePrefix_init_eq hlt hxp.2.2]
    intro w hw
    obtain ⟨k, hkl, rfl⟩ := mem_tuplePrefix_iff.mp hw
    exact mem_tuplePrefix_iff.mpr ⟨k, lt_of_lt_of_le hkl hls, rfl⟩
  let Pv : Measure (Fin t → V) := uniformOn (PermQv : Set (Fin t → V))
  let _ : IsProbabilityMeasure Pv := isProbabilityMeasure_uniformOn PermQv.finite_toSet hPermQv_ne
  have hmap_pref : Pv.map prefixSet =
      uniformOn (((R.erase v).powersetCard m') : Set (Finset V)) := by
    refine map_uniformOn_finset_of_const_fiber hPermQv_ne (fun x hx ↦ ?_) hc_pos
      (fun A hA ↦ by
        rw [hfib_eq A]
        exact card_permExtensions_prefixSet_fiber u hu hQcard hUQ hlt hls hv hA)
    rw [Finset.mem_powersetCard]
    have hxp := mem_permExtensions_iff.mp (Finset.mem_filter.mp hx).1
    refine ⟨hpref_sub x hx, ?_⟩
    dsimp [prefixSet, m']
    rw [Finset.card_sdiff_of_subset (hUsub_pref x hx),
      card_tuplePrefix_of_injective hxp.1 s.2.le, hUcard]
  let H : (Fin t → V) → ℕ := fun x ↦ (prefixSet x ∩ (R.erase v).filter (G.Adj v)).card
  have hlawH : HasLaw H (TauCeti.Probability.hypergeometricMeasure M' d' m') Pv := by
    refine ⟨measurable_from_top.aemeasurable, ?_⟩
    have hcomp : H = (fun A : Finset V ↦ (A ∩ (R.erase v).filter (G.Adj v)).card) ∘ prefixSet := rfl
    rw [hcomp, ← Measure.map_map measurable_from_top measurable_from_top, hmap_pref,
      Finset.map_card_inter_uniformOn_powersetCard, hR_erase_card,
      Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  have hdeg_split : ∀ x ∈ PermQv, inducedDeg G (tuplePrefix x s.1) v = a + H x := by
    intro x hx
    have hpref_split : tuplePrefix x s.1 = U ∪ prefixSet x :=
      (Finset.union_sdiff_of_subset (hUsub_pref x hx)).symm
    have hdisj : Disjoint (U.filter (G.Adj v)) ((prefixSet x).filter (G.Adj v)) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_sdiff_self_right
    dsimp [a]
    rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter, hpref_split, Finset.filter_union,
      Finset.card_union_of_disjoint hdisj]
    congr 2; ext w; simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun ⟨hw, hadj⟩ ↦ ⟨hw, hpref_sub x hx hw, hadj⟩, fun ⟨hw, _, hadj⟩ ↦ ⟨hw, hadj⟩⟩
  have hQ_split : inducedDeg G Q v = a + d' := by
    have hQ_eq : Q = U ∪ R := (Finset.union_sdiff_of_subset hUQ).symm
    have hR_filt : R.filter (G.Adj v) = (R.erase v).filter (G.Adj v) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hwR, hadj⟩ ↦ ⟨⟨(G.ne_of_adj hadj).symm, hwR⟩, hadj⟩,
        fun ⟨⟨_, hwR⟩, hadj⟩ ↦ ⟨hwR, hadj⟩⟩
    have hdisj : Disjoint (U.filter (G.Adj v)) ((R.erase v).filter (G.Adj v)) := by
      rw [← hR_filt]; exact Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) disjoint_sdiff_self_right
    dsimp [a, d']
    rw [inducedDeg_eq_card_filter, inducedDeg_eq_card_filter, hQ_eq, Finset.filter_union, hR_filt,
      Finset.card_union_of_disjoint hdisj]
  have ha_le2 : a ≤ 2 := by
    have h1 : a ≤ U.card := by
      dsimp [a]; rw [inducedDeg_eq_card_filter]; exact Finset.card_filter_le _ _
    rcases hl with rfl | rfl <;> omega
  have hd'_le_M' : d' ≤ M' := by
    rw [← hR_erase_card]; exact Finset.card_filter_le _ _
  have hd'_inPM : InPM (d' : ℝ) ((1 / 2 + α) * (t : ℝ)) ((31 * α / 40) * (t : ℝ)) := by
    have hQpm := inPM_iff_abs_sub_le.mp (hQdeg v hvQ)
    have har : (a : ℝ) ≤ 2 := by exact_mod_cast ha_le2
    have hαt : 80 ≤ α * (t : ℝ) := by
      have : 1280 ≤ α * (t : ℝ) := by
        have ht_s : (s.1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast s.2.le
        exact hαlog.trans ((mul_le_mul_of_nonneg_left hs_log hα_pos.le).trans
          (mul_le_mul_of_nonneg_left ht_s hα_pos.le))
      linarith
    rw [hQ_split, Nat.cast_add] at hQpm
    rw [inPM_iff_abs_sub_le]
    have htri : |(d' : ℝ) - (1 / 2 + α) * (t : ℝ)| ≤
        |(a : ℝ) + (d' : ℝ) - (1 / 2 + α) * (t : ℝ)| + (a : ℝ) := by
      have : (d' : ℝ) - (1 / 2 + α) * (t : ℝ) =
          ((a : ℝ) + (d' : ℝ) - (1 / 2 + α) * (t : ℝ)) - (a : ℝ) := by ring
      rw [this]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg (a := (a : ℝ)) (Nat.cast_nonneg a)])
    linarith
  set μ' : ℝ := (d' : ℝ) * (m' : ℝ) / (M' : ℝ)
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast (by omega : 0 < M')
  have hμ'_le_s : μ' ≤ (s.1 : ℝ) := by
    dsimp [μ']
    have h1 : (d' : ℝ) * (m' : ℝ) / (M' : ℝ) ≤ (m' : ℝ) := by
      rw [div_le_iff₀ hM'_pos]
      exact_mod_cast (Nat.mul_le_mul_right m' hd'_le_M').trans_eq (Nat.mul_comm M' m')
    have h2 : (m' : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast Nat.sub_le s.1 l
    exact h1.trans h2
  have hmean_inPM : InPM ((a : ℝ) + μ') ((1 / 2 + α) * (s.1 : ℝ)) ((4 * α / 5) * (s.1 : ℝ)) := by
    have hΔ := inPM_iff_abs_sub_le.mp hd'_inPM
    set Δ : ℝ := (d' : ℝ) - (1 / 2 + α) * (t : ℝ)
    have hd'_eq : (d' : ℝ) = (1 / 2 + α) * (t : ℝ) + Δ := by dsimp [Δ]; ring
    have hm'_r : (m' : ℝ) = (s.1 : ℝ) - (l : ℝ) := Nat.cast_sub hls
    have hM'_r : (M' : ℝ) = (t : ℝ) - (l : ℝ) - 1 := by
      dsimp [M']
      have hl2 : l ≤ 2 := by rcases hl with rfl | rfl <;> omega
      have h1 : l + 1 ≤ t := by omega
      have h2 : t - l - 1 = t - (l + 1) := by omega
      rw [h2, Nat.cast_sub h1]; push_cast; ring
    have hid : (a : ℝ) + μ' - (1 / 2 + α) * (s.1 : ℝ) =
        (a : ℝ) + Δ * ((m' : ℝ) / (M' : ℝ)) +
          (1 / 2 + α) * (((l : ℝ) + 1) * (s.1 : ℝ) - (l : ℝ) * (t : ℝ)) / (M' : ℝ) := by
      dsimp [μ']; rw [hd'_eq]; field_simp [hM'_pos.ne']; rw [hm'_r, hM'_r]; ring
    have htr : (1280 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1280
    have hM'_ge : (t : ℝ) - 3 ≤ (M' : ℝ) := by
      have hl2 : (l : ℝ) ≤ 2 := by rcases hl with rfl | rfl <;> norm_num
      linarith
    have hM'_gt : (t : ℝ) / 2 ≤ (M' : ℝ) := by linarith
    have hterm3 :
        |(1 / 2 + α) * (((l : ℝ) + 1) * (s.1 : ℝ) - (l : ℝ) * (t : ℝ)) / (M' : ℝ)| ≤ 6 := by
      have hst : (s.1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast s.2.le
      have hl2 : (l : ℝ) ≤ 2 := by rcases hl with rfl | rfl <;> norm_num
      have hnum : |((l : ℝ) + 1) * (s.1 : ℝ) - (l : ℝ) * (t : ℝ)| ≤ 3 * (t : ℝ) := by
        have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        rw [abs_sub_le_iff]
        constructor <;> nlinarith
      have h12 : (1 / 2 + α) ≤ 1 := by linarith
      calc |(1 / 2 + α) * (((l : ℝ) + 1) * (s.1 : ℝ) - (l : ℝ) * (t : ℝ)) / (M' : ℝ)|
          = (1 / 2 + α) * |((l : ℝ) + 1) * (s.1 : ℝ) - (l : ℝ) * (t : ℝ)| / (M' : ℝ) := by
            rw [abs_div, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hM'_pos]
        _ ≤ 1 * (3 * (t : ℝ)) / ((t : ℝ) / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul h12 hnum (abs_nonneg _) (by positivity))
              (by positivity) hM'_gt
        _ = 6 := by field_simp [show (t : ℝ) ≠ 0 by linarith]; norm_num
    have hΔt : |Δ| * ((m' : ℝ) / (M' : ℝ)) ≤
        (31 * α / 40) * (1 + 3 / ((t : ℝ) - 3)) * (s.1 : ℝ) := by
      have hΔs : |Δ| * (m' : ℝ) ≤ (31 * α / 40) * (t : ℝ) * (m' : ℝ) :=
        mul_le_mul_of_nonneg_right hΔ (Nat.cast_nonneg _)
      have htm : (t : ℝ) * (m' : ℝ) / (M' : ℝ) ≤ (1 + 3 / ((t : ℝ) - 3)) * (s.1 : ℝ) := by
        have hm_le_s : (m' : ℝ) ≤ (s.1 : ℝ) := by exact_mod_cast Nat.sub_le s.1 l
        have ht_M : (t : ℝ) / (M' : ℝ) ≤ 1 + 3 / ((t : ℝ) - 3) := by
          calc (t : ℝ) / (M' : ℝ) ≤ ((M' : ℝ) + 3) / (M' : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hM'_pos.le
            _ = 1 + 3 / (M' : ℝ) := by field_simp [hM'_pos.ne']
            _ ≤ 1 + 3 / ((t : ℝ) - 3) := by gcongr; linarith
        calc (t : ℝ) * (m' : ℝ) / (M' : ℝ) = ((t : ℝ) / (M' : ℝ)) * (m' : ℝ) := by ring
          _ ≤ (1 + 3 / ((t : ℝ) - 3)) * (s.1 : ℝ) :=
              mul_le_mul ht_M hm_le_s (Nat.cast_nonneg _)
                (add_nonneg zero_le_one (div_nonneg (by norm_num) (by linarith)))
      calc |Δ| * ((m' : ℝ) / (M' : ℝ)) = (|Δ| * (m' : ℝ)) / (M' : ℝ) := by ring
        _ ≤ ((31 * α / 40) * (t : ℝ) * (m' : ℝ)) / (M' : ℝ) :=
            div_le_div_of_nonneg_right hΔs hM'_pos.le
        _ = (31 * α / 40) * ((t : ℝ) * (m' : ℝ) / (M' : ℝ)) := by ring
        _ ≤ (31 * α / 40) * ((1 + 3 / ((t : ℝ) - 3)) * (s.1 : ℝ)) :=
            mul_le_mul_of_nonneg_left htm (by positivity)
        _ = (31 * α / 40) * (1 + 3 / ((t : ℝ) - 3)) * (s.1 : ℝ) := by ring
    have h3_t : 3 / ((t : ℝ) - 3) ≤ 1 / 124 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have h8_s : 8 ≤ (α / 160) * (s.1 : ℝ) := by
      have : 1280 ≤ α * (s.1 : ℝ) := hαlog.trans (mul_le_mul_of_nonneg_left hs_log hα_pos.le)
      linarith
    have har : (a : ℝ) ≤ 2 := by exact_mod_cast ha_le2
    rw [inPM_iff_abs_sub_le, hid]
    have htri : |(a : ℝ) + Δ * ((m' : ℝ) / (M' : ℝ)) +
          (1 / 2 + α) * (((l : ℝ) + 1) * (s.1 : ℝ) - (l : ℝ) * (t : ℝ)) / (M' : ℝ)| ≤
        |(a : ℝ)| + |Δ * ((m' : ℝ) / (M' : ℝ))| + 6 :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) hterm3)
    rw [abs_of_nonneg (a := (a : ℝ)) (Nat.cast_nonneg a), abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hM'_pos.le)] at htri
    have h31 : (31 * α / 40) * (1 + 3 / ((t : ℝ) - 3)) * (s.1 : ℝ) ≤
        (31 * α / 40 + α / 160) * (s.1 : ℝ) := by
      have : 31 * α / 40 * (3 / ((t : ℝ) - 3)) ≤ α / 160 := by
        have := mul_le_mul_of_nonneg_left h3_t (by positivity : 0 ≤ 31 * α / 40)
        linarith
      nlinarith [hs_pos]
    linarith
  have hμ'_pos : 0 < μ' := by
    have := (inPM_iff.mp hmean_inPM).1
    have ha2 : (a : ℝ) ≤ 2 := by exact_mod_cast ha_le2
    have : 1280 ≤ α * (s.1 : ℝ) := hαlog.trans (mul_le_mul_of_nonneg_left hs_log hα_pos.le)
    linarith
  set δ : ℝ := (α * (s.1 : ℝ) / 5) / μ'
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]; rw [div_lt_one hμ'_pos]
    have := (inPM_iff.mp hmean_inPM).1
    have ha2 : (a : ℝ) ≤ 2 := by exact_mod_cast ha_le2
    have : 1280 ≤ α * (s.1 : ℝ) := hαlog.trans (mul_le_mul_of_nonneg_left hs_log hα_pos.le)
    nlinarith [hs_pos]
  have hsub_ev : {x ∈ (PermQv : Set (Fin t → V)) |
      ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))} ⊆
      {x | δ * ((d' : ℝ) * (m' : ℝ) / (M' : ℝ)) ≤
        |(H x : ℝ) - (d' : ℝ) * (m' : ℝ) / (M' : ℝ)|} := by
    intro x ⟨hxQ, hbad⟩
    simp only [Set.mem_ofPred_eq, inPM_iff_abs_sub_le, not_le] at hbad ⊢
    rw [hdeg_split x hxQ, Nat.cast_add] at hbad
    have hm_abs := inPM_iff_abs_sub_le.mp hmean_inPM
    have htri := abs_sub_le ((a : ℝ) + (H x : ℝ)) ((a : ℝ) + μ') ((1 / 2 + α) * (s.1 : ℝ))
    have heq1 : (a : ℝ) + (H x : ℝ) - ((a : ℝ) + μ') = (H x : ℝ) - μ' := by ring
    rw [heq1] at htri
    have hδμ : δ * ((d' : ℝ) * (m' : ℝ) / (M' : ℝ)) = α * (s.1 : ℝ) / 5 := by
      dsimp [δ]; exact div_mul_cancel₀ _ hμ'_pos.ne'
    rw [hδμ]
    change α * (s.1 : ℝ) < _ at hbad
    change α * (s.1 : ℝ) / 5 ≤ |(H x : ℝ) - μ'|
    linarith
  have hch := hypergeometric_chernoff_two_sided hlawH hd'_le_M' hm'_le_M' hδ0 hδ1
  have hP_eq : Pv.real {x | ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))} =
      ((PermQv.filter fun x ↦ ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))).card : ℝ) / (PermQv.card : ℝ) := by
    have h1 := Finset.measureReal_map_uniformOn_finset_apply PermQv id
      (t := {x | ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))}) trivial
    rw [Measure.map_id] at h1
    rw [h1]; congr 1
    exact congrArg (fun S : Finset (Fin t → V) ↦ (S.card : ℝ)) (by ext x; simp)
  have hP_inter : Pv.real {x | ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))} =
      Pv.real {x ∈ (PermQv : Set (Fin t → V)) |
        ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
          ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))} := by
    rw [measureReal_def, measureReal_def]; congr 1
    exact (uniformOn_inter_self PermQv.finite_toSet).symm
  have hlt_exp : Pv.real {x | ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))} ≤
      2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) := by
    rw [hP_inter]
    have hmono : Pv.real {x ∈ (PermQv : Set (Fin t → V)) |
          ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
            ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))} ≤
        Pv.real {x | δ * ((d' : ℝ) * (m' : ℝ) / (M' : ℝ)) ≤
          |(H x : ℝ) - (d' : ℝ) * (m' : ℝ) / (M' : ℝ)|} :=
      measureReal_mono (μ := Pv) hsub_ev (measure_ne_top Pv _)
    refine (hmono.trans_lt hch).le.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num))
    have hsq : δ ^ 2 * ((d' : ℝ) * (m' : ℝ) / (M' : ℝ)) / 3 =
        α ^ 2 * (s.1 : ℝ) ^ 2 / (75 * μ') := by
      change δ ^ 2 * μ' / 3 = α ^ 2 * (s.1 : ℝ) ^ 2 / (75 * μ')
      dsimp [δ]; field_simp [hμ'_pos.ne']; ring
    rw [hsq]
    have h75μ : 75 * μ' ≤ 75 * (s.1 : ℝ) := by linarith
    calc α ^ 2 * constC * Real.log n / 75
        = α ^ 2 * (constC * Real.log n) / 75 := by ring
      _ ≤ α ^ 2 * (s.1 : ℝ) / 75 := by gcongr
      _ = α ^ 2 * (s.1 : ℝ) ^ 2 / (75 * (s.1 : ℝ)) := by field_simp [hs_pos.ne']
      _ ≤ α ^ 2 * (s.1 : ℝ) ^ 2 / (75 * μ') :=
          div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (sq_nonneg _))
            (mul_pos (by norm_num) hμ'_pos) h75μ
  rw [hP_eq] at hlt_exp
  have hPermQv_pos : (0 : ℝ) < (PermQv.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr hPermQv_ne
  have hbad_eq : (@Finset.filter (Fin t → V) (fun x ↦
        ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
          ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))) inst PermQv) =
      PermQv.filter fun x ↦ ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
        ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ)) := by
    ext x; simp only [Finset.mem_filter]
  rw [hbad_eq]
  exact (div_le_iff₀ hPermQv_pos).mp hlt_exp

/-- Section 8.3, Claim 8.7 (`\label{claim: multiplicity}`): every $\alpha$-quasiclique $Q$
containing $U$ contributes at least $(1 - n^{-3 A \alpha^2})(t - l)!$ tuples to
$\overrightarrow{\mathcal{B}}_\alpha(U)$. -/
theorem claim8_7_multiplicity_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {α : ℝ} {t l : ℕ}
      (u : Fin l → V) (Q : Finset V),
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      Q ∈ quasicliquesContaining G α t (tupleFinset u) →
      (1 - (Fintype.card V : ℝ) ^ (-3 * constA * α ^ 2)) * ((t - l).factorial : ℝ) ≤
        (((admissibleTuples G α α t u).filter fun x ↦ tupleFinset x = Q).card : ℝ) := by
  classical
  obtain ⟨n₀, hn₀⟩ := quasiclique_param_bounds hε (by norm_num : (0 : ℝ) ≤ 1280)
  have hc₂ : 0 < constC / 75 - 3 * constA := by
    rw [constA_eq_div]
    linarith [constC_pos]
  obtain ⟨n₂, hn₂⟩ := Filter.eventually_atTop.mp
    (eventually_two_mul_constC_log_sq_le_exp_rpow hc₂ hε)
  refine ⟨max n₀ n₂, fun {V} _ _ G {α t l} u Q hn hα₁ hα₂ ht hl hu hQ ↦ ?_⟩
  set n := Fintype.card V
  obtain ⟨_, _, hα_pos, _, ht_le, hα2_log, hclog, ht1280, _, hαlog⟩ :=
    hn₀ (le_trans (le_max_left n₀ n₂) hn) hα₁ hα₂ ht
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_nat : 1280 ≤ t := by exact_mod_cast ht1280
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  obtain ⟨hQmem, hUQ⟩ := mem_quasicliquesContaining_iff.mp hQ
  obtain ⟨hQcard, hQT, hQdeg⟩ := mem_quasicliques_iff.mp hQmem
  set U := tupleFinset u
  set R := Q \ U
  have hUcard : U.card = l := card_tupleFinset_of_injective hu
  have hRcard : R.card = t - l := by
    dsimp [R]; rw [Finset.card_sdiff_of_subset hUQ, hQcard, hUcard]
  let PermQ := permExtensions t u Q
  have hPermQ_card : PermQ.card = (t - l).factorial :=
    card_permExtensions u hu hQcard hUQ hlt
  have hxs_mem_R : ∀ {x : Fin t → V} {s : Fin t}, x ∈ PermQ → l ≤ s.1 → x s ∈ R := by
    intro x s hx hls
    have hxp := mem_permExtensions_iff.mp hx
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [← hxp.2.1]; exact mem_tupleFinset_iff.mpr ⟨s, rfl⟩
    · intro hmem
      obtain ⟨j, hj⟩ := mem_tupleFinset_iff.mp hmem
      have hval := congrArg Fin.val (hxp.1 ((hxp.2.2 j (j.2.trans_le hlt)).trans hj))
      dsimp only at hval
      have hjlt := j.2
      omega
  let S_mid : Finset (Fin t) :=
    Finset.univ.filter fun s : Fin t ↦ l ≤ s.1 ∧ constC * Real.log n ≤ (s.1 : ℝ)
  let bad_s : Fin t → Finset (Fin t → V) := fun s ↦
    PermQ.filter fun x ↦ ¬ InPM (inducedDeg G (tuplePrefix x s.1) (x s) : ℝ)
      ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))
  have hbad_bound : ∀ s ∈ S_mid,
      (bad_s s).card ≤
        2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) * ((t - l).factorial : ℝ) := by
    intro s hs
    obtain ⟨_, hls, hs_log⟩ := Finset.mem_filter.mp hs
    have hpart_bad : (bad_s s).card = ∑ v ∈ R,
        ((PermQ.filter fun x ↦ x s = v).filter fun x ↦
          ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
            ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))).card := by
      rw [Finset.card_eq_sum_card_fiberwise (fun x hx ↦ hxs_mem_R (Finset.mem_filter.mp hx).1 hls)]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg Finset.card ?_
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hxP, hbad⟩, hxs⟩ ↦ ⟨⟨hxP, hxs⟩, hxs ▸ hbad⟩,
        fun ⟨⟨hxP, hxs⟩, hbad⟩ ↦ ⟨⟨hxP, hxs.symm ▸ hbad⟩, hxs⟩⟩
    have hpart_all : (t - l).factorial = ∑ v ∈ R, (PermQ.filter fun x ↦ x s = v).card := by
      rw [← hPermQ_card]
      exact Finset.card_eq_sum_card_fiberwise fun x hx ↦ hxs_mem_R hx hls
    have hv_bound : ∀ v ∈ R,
        (((PermQ.filter fun x ↦ x s = v).filter fun x ↦
          ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
            ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))).card : ℝ) ≤
          2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) *
            ((PermQ.filter fun x ↦ x s = v).card : ℝ) :=
      fun v hv ↦ claim8_7_fiber_bad_bound G u hu hQcard hQdeg hUQ hl ht_nat hα_pos hα₂ hαlog
        hls hs_log hv
    rw [hpart_bad, Nat.cast_sum]
    calc ∑ v ∈ R, (((PermQ.filter fun x ↦ x s = v).filter fun x ↦
            ¬ InPM (inducedDeg G (tuplePrefix x s.1) v : ℝ)
              ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))).card : ℝ)
        ≤ ∑ v ∈ R, 2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) *
            ((PermQ.filter fun x ↦ x s = v).card : ℝ) := Finset.sum_le_sum hv_bound
      _ = 2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) *
            (∑ v ∈ R, ((PermQ.filter fun x ↦ x s = v).card : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = 2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) * ((t - l).factorial : ℝ) := by
          congr 1; exact_mod_cast hpart_all.symm
  let goodPermQ : Finset (Fin t → V) := PermQ.filter fun x ↦
    ∀ s : Fin t, l ≤ s.1 → constC * Real.log n ≤ (s.1 : ℝ) →
      InPM (inducedDeg G (tuplePrefix x s.1) (x s) : ℝ) ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))
  let badPermQ : Finset (Fin t → V) := PermQ.filter fun x ↦
    ¬ ∀ s : Fin t, l ≤ s.1 → constC * Real.log n ≤ (s.1 : ℝ) →
      InPM (inducedDeg G (tuplePrefix x s.1) (x s) : ℝ) ((1 / 2 + α) * (s.1 : ℝ)) (α * (s.1 : ℝ))
  have hbad_total : (badPermQ.card : ℝ) ≤
      (n : ℝ) ^ (-3 * constA * α ^ 2) * ((t - l).factorial : ℝ) := by
    have hsub : badPermQ ⊆ S_mid.biUnion bad_s := by
      intro x hx
      rw [Finset.mem_filter] at hx
      push Not at hx
      obtain ⟨hxP, s, hls, hlog, hbad⟩ := hx
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hls, hlog⟩,
        Finset.mem_filter.mpr ⟨hxP, hbad⟩⟩
    have hcard_le : (badPermQ.card : ℝ) ≤ ∑ s ∈ S_mid, ((bad_s s).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hsum_le : ∑ s ∈ S_mid, ((bad_s s).card : ℝ) ≤
        (S_mid.card : ℝ) * (2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) *
          ((t - l).factorial : ℝ)) := by
      calc ∑ s ∈ S_mid, ((bad_s s).card : ℝ)
          ≤ ∑ _s ∈ S_mid, 2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) *
              ((t - l).factorial : ℝ) := Finset.sum_le_sum hbad_bound
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hS_le : (S_mid.card : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (Fintype.card_fin t).le
    have h2t_exp : (t : ℝ) * (2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75))) ≤
        (n : ℝ) ^ (-3 * constA * α ^ 2) := by
      have h4 : 2 * constC * (Real.log n) ^ 2 ≤
          Real.exp ((constC / 75 - 3 * constA) * α ^ 2 * Real.log n) := by
        have hbase := hn₂ n (le_trans (le_max_right n₀ n₂) hn)
        have hexp : (constC / 75 - 3 * constA) * (Real.log n) ^ (2 * ε) ≤
            (constC / 75 - 3 * constA) * α ^ 2 * Real.log n := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hα2_log hc₂.le
        exact hbase.trans (Real.exp_le_exp.mpr hexp)
      calc (t : ℝ) * (2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)))
          ≤ 2 * constC * (Real.log n) ^ 2 *
              Real.exp (-(α ^ 2 * constC * Real.log n / 75)) := by
            have : (t : ℝ) * 2 ≤ 2 * constC * (Real.log n) ^ 2 := by linarith
            nlinarith [Real.exp_pos (-(α ^ 2 * constC * Real.log n / 75))]
        _ ≤ Real.exp ((constC / 75 - 3 * constA) * α ^ 2 * Real.log n) *
              Real.exp (-(α ^ 2 * constC * Real.log n / 75)) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = Real.exp (-3 * constA * α ^ 2 * Real.log n) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = (n : ℝ) ^ (-3 * constA * α ^ 2) := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log n)]
    calc (badPermQ.card : ℝ)
        ≤ (S_mid.card : ℝ) * (2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)) *
            ((t - l).factorial : ℝ)) := hcard_le.trans hsum_le
      _ ≤ ((t : ℝ) * (2 * Real.exp (-(α ^ 2 * constC * Real.log n / 75)))) *
            ((t - l).factorial : ℝ) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hS_le (by positivity)) (Nat.cast_nonneg _)
      _ ≤ (n : ℝ) ^ (-3 * constA * α ^ 2) * ((t - l).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right h2t_exp (Nat.cast_nonneg _)
  have hgood_sub : goodPermQ ⊆ (admissibleTuples G α α t u).filter fun x ↦ tupleFinset x = Q := by
    intro x hx
    obtain ⟨hxP, hmid⟩ := Finset.mem_filter.mp hx
    exact permExtensions_mem_admissibleTuples_of_inPM G hlt hQT hxP hmid
  have hsplit_r : (goodPermQ.card : ℝ) + (badPermQ.card : ℝ) = ((t - l).factorial : ℝ) := by
    rw [← hPermQ_card]
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hgood_card : (1 - (n : ℝ) ^ (-3 * constA * α ^ 2)) * ((t - l).factorial : ℝ) ≤
      (goodPermQ.card : ℝ) := by linarith
  exact hgood_card.trans (by exact_mod_cast Finset.card_le_card hgood_sub)

private theorem injective_of_mem_admissibleTuplesFor {V : Type*} [Fintype V]
    {G : SimpleGraph V} {l t : ℕ} {u : Fin l → V} (hu : Function.Injective u)
    {j : Fin t → ℕ} {x : Fin t → V} (hx : x ∈ admissibleTuplesFor G u j) :
    Function.Injective x := by
  obtain ⟨hxu, hxext⟩ := mem_admissibleTuplesFor_iff.mp hx
  have hlt_imp : ∀ a b : Fin t, a.1 < b.1 → x a = x b → False := fun a b hlt hab ↦ by
    by_cases hb : b.1 < l
    · have ha : a.1 < l := lt_trans hlt hb
      have heq' : u ⟨a.1, ha⟩ = u ⟨b.1, hb⟩ := by
        rw [← hxu ⟨a.1, ha⟩ a.2, ← hxu ⟨b.1, hb⟩ b.2, hab]
      have hval := congrArg Fin.val (hu heq')
      dsimp only at hval
      omega
    · have hnot := (mem_extNeighbors_iff.mp (hxext b (not_lt.mp hb))).1
      apply hnot
      rw [← hab]
      exact mem_tuplePrefix_iff.mpr ⟨a, hlt, rfl⟩
  intro a b hab
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact (hlt_imp a b hlt hab).elim
  · exact Fin.ext heq
  · exact (hlt_imp b a hgt hab.symm).elim

/-- Section 6.2 & 8.3, Proposition 6.9 (`\label{thm: multiplicity}`): the number of ordered
$\alpha$-quasiclique tuples $\overrightarrow{\mathcal{Q}}_\alpha(U)$ satisfies
$|\overrightarrow{\mathcal{Q}}_\alpha(U)| = (1 \pm n^{-3 A \alpha^2})(t - l)!
|\mathcal{Q}_G^{\alpha, t}(U)|$. -/
theorem proposition6_9_ordered_quasicliques_count {ε : ℝ} (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) {α : ℝ} {t l : ℕ}
      (u : Fin l → V),
      n₁ ≤ Fintype.card V →
      (1 / Real.log (Fintype.card V)) ^ ((1 / 2 : ℝ) - ε) ≤ α →
      α ≤ 1 / 2 →
      t = ⌊constC * α ^ (-2 : ℤ) * Real.log (Fintype.card V)⌋₊ →
      (l = 0 ∨ l = 2) →
      Function.Injective u →
      InPM ((orderedQuasicliques G α α t u).card : ℝ)
        (((t - l).factorial : ℝ) *
          ((quasicliquesContaining G α t (tupleFinset u)).card : ℝ))
        ((Fintype.card V : ℝ) ^ (-3 * constA * α ^ 2) *
          (((t - l).factorial : ℝ) *
            ((quasicliquesContaining G α t (tupleFinset u)).card : ℝ))) := by
  classical
  obtain ⟨n₀, hn₀⟩ := quasiclique_param_bounds hε (by norm_num : (0 : ℝ) ≤ 10)
  obtain ⟨n₁, hn₁⟩ := claim8_7_multiplicity_lower hε
  refine ⟨max n₀ n₁, fun {V} _ G {α t l} u hn hα₁ hα₂ ht hl hu ↦ ?_⟩
  set n := Fintype.card V
  obtain ⟨_, _, _, _, _, _, _, ht10, _, _⟩ := hn₀ (le_trans (le_max_left n₀ n₁) hn) hα₁ hα₂ ht
  have ht_nat : 10 ≤ t := by exact_mod_cast ht10
  have hlt : l ≤ t := by rcases hl with rfl | rfl <;> omega
  let Qs := quasicliquesContaining G α t (tupleFinset u)
  have hmap : Set.MapsTo tupleFinset (orderedQuasicliques G α α t u : Set (Fin t → V))
      (Qs : Set (Finset V)) := fun x hx ↦
    (mem_orderedQuasicliques_iff.mp (Finset.mem_coe.mp hx)).2
  have hpart : (orderedQuasicliques G α α t u).card =
      ∑ Q ∈ Qs, ((admissibleTuples G α α t u).filter fun x ↦ tupleFinset x = Q).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun Q hQ ↦ congrArg Finset.card ?_
    ext x
    simp only [Finset.mem_filter, mem_orderedQuasicliques_iff]
    exact ⟨fun ⟨⟨hx, _⟩, heq⟩ ↦ ⟨hx, heq⟩, fun ⟨hx, heq⟩ ↦ ⟨⟨hx, heq ▸ hQ⟩, heq⟩⟩
  have hfib_ub : ∀ Q ∈ Qs,
      (((admissibleTuples G α α t u).filter fun x ↦ tupleFinset x = Q).card : ℝ) ≤
        (1 + (n : ℝ) ^ (-3 * constA * α ^ 2)) * ((t - l).factorial : ℝ) := by
    intro Q hQ
    obtain ⟨hQmem, hUQ⟩ := mem_quasicliquesContaining_iff.mp hQ
    obtain ⟨hQcard, _, _⟩ := mem_quasicliques_iff.mp hQmem
    have hsub : (admissibleTuples G α α t u).filter (fun x ↦ tupleFinset x = Q) ⊆
        permExtensions t u Q := by
      intro x hx
      rw [Finset.mem_filter, mem_admissibleTuples_iff] at hx
      obtain ⟨⟨j, _, hj⟩, hxQ⟩ := hx
      have hx_inj : Function.Injective x := injective_of_mem_admissibleTuplesFor hu hj
      exact mem_permExtensions_iff.mpr ⟨hx_inj, hxQ, (mem_admissibleTuplesFor_iff.mp hj).1⟩
    have hle : (((admissibleTuples G α α t u).filter fun x ↦ tupleFinset x = Q).card : ℝ) ≤
        ((t - l).factorial : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_permExtensions u hu hQcard hUQ hlt)
    have herr_nn : 0 ≤ (n : ℝ) ^ (-3 * constA * α ^ 2) * ((t - l).factorial : ℝ) := by positivity
    linarith
  have hfib_lb : ∀ Q ∈ Qs,
      (1 - (n : ℝ) ^ (-3 * constA * α ^ 2)) * ((t - l).factorial : ℝ) ≤
        (((admissibleTuples G α α t u).filter fun x ↦ tupleFinset x = Q).card : ℝ) :=
    fun Q hQ ↦ hn₁ G u Q (le_trans (le_max_right n₀ n₁) hn) hα₁ hα₂ ht hl hu hQ
  rw [hpart, Nat.cast_sum, inPM_iff]
  constructor
  · calc ((t - l).factorial : ℝ) * (Qs.card : ℝ) -
          (n : ℝ) ^ (-3 * constA * α ^ 2) * (((t - l).factorial : ℝ) * (Qs.card : ℝ))
        = ∑ _Q ∈ Qs, (1 - (n : ℝ) ^ (-3 * constA * α ^ 2)) * ((t - l).factorial : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ Q ∈ Qs,
            (((admissibleTuples G α α t u).filter fun x ↦ tupleFinset x = Q).card : ℝ) :=
          Finset.sum_le_sum hfib_lb
  · calc ∑ Q ∈ Qs,
            (((admissibleTuples G α α t u).filter fun x ↦ tupleFinset x = Q).card : ℝ)
        ≤ ∑ _Q ∈ Qs, (1 + (n : ℝ) ^ (-3 * constA * α ^ 2)) * ((t - l).factorial : ℝ) :=
          Finset.sum_le_sum hfib_ub
      _ = ((t - l).factorial : ℝ) * (Qs.card : ℝ) +
          (n : ℝ) ^ (-3 * constA * α ^ 2) * (((t - l).factorial : ℝ) * (Qs.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
end Papers.arxiv_2403_01563
