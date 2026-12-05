module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ivan Titov, "Extending the Limit Theorem of Barmpalias and Lewis-Pye to all reals",
arXiv:2407.14445 (2024), https://arxiv.org/abs/2407.14445. Original paper copyright (c) 2024
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2407_14445.MillerInterval
public import Papers.arxiv_2407_14445.MillerComb
public import Papers.arxiv_2407_14445.MillerMeasure
public import Mathlib.Data.List.Sublists
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Papers.arxiv_2407_14445.Defs

/-!
# Slope Sets, Alternating Coverage, and Uniform Computability for Miller's Test

This module formalizes the interval and slope-set lemmas, the alternating-sequence lower bound,
the `List.sublists` characterization of `millerCoverall`, and the uniform computability of
`millerTest`, `millerCoverRat`, and `millerCoverallRat` from Section 2.2 of `arXiv:2407.14445`
under standard Lean axioms:

- Properties of $\gamma, \delta$, pair intervals $R[p, q]$, slope sets $S, T$, and the
  alternating-sequence lower bound underlying infinite covering (`claim:properties-gamma-delta`,
  `claim:properties-of-intervals`, `claim:set-s-and-t-are-disjoint`,
  `claim:intervals-with-endpoints-in-s-and-t`, `infinite-covering`).
- Sorted `sampleOfFinset` inclusion/sublist lemmas and the `List.sublists` characterization of
  `millerCoverall`.
- Uniform computability of `millerTest`, `millerCoverRat`, and `millerCoverallRat`.

## Main declarations

- `millerDelta_lt_millerGamma`, `millerPairInterval_len_of_le`, `millerPairInterval_empty_of_lt`,
  `millerPairInterval_subset_and_len_diff`, `millerSetS`, `millerSetT`,
  `millerSetS_disjoint_millerSetT`, `mem_millerPairInterval_of_mem_S_mem_T`,
  `le_millerCover_of_alternating`, `le_millerCoverset_of_alternating`.
- `sampleOfFinset_pairwise_fst_lt`, `sampleOfFinset_eq_of_pairwise_fst_lt`,
  `sampleOfFinset_take_eq`, `sublist_sampleOfFinset_of_subset`,
  `le_millerCoverall_of_subset`, `millerCoverall_mono`, `millerCoverall_eq_foldr_sublists`,
  `millerCoverallRat`, `millerCoverall_ratCast`.
- `computable_millerTest`, `computable_millerCoverRat`, `computable_millerCoverallRat`.

## Source correspondence

- `main.tex` (`arXiv:2407.14445`):
  - `\label{claim:properties-gamma-delta}`, `\label{infinite-covering}`:
    elementary interval/slope lemmas, `le_millerCover_of_alternating`, and
    `le_millerCoverset_of_alternating`.
  - Section 2.2 uniform computability of $M(Q)$ and $\mathrm{coverall}_Q$:
    `computable_millerTest`, `computable_millerCoverRat`, `computable_millerCoverallRat`.

## Formalization Notes

- In `\label{claim:properties-gamma-delta}` (`main.tex:776`), $\gamma(q) - \delta(q) > 0$ is
  asserted whenever $g(q)$ is defined, overlooking $q = 0 \in [0, \beta) \cap \mathbb{Q}$
  where $\gamma(0, g(0)) - \delta(0, g(0)) = 0$ (`millerGamma_sub_millerDelta_zero_counterexample`).
  Both `millerGamma_sub_millerDelta_pos` and `millerDelta_lt_millerGamma` carry the sharp positive
  hypothesis `0 < p.1`.
-/

public section

namespace Papers.arxiv_2407_14445

open scoped Topology
open Computability MeasureTheory

/-! ### Elementary interval properties, slope sets `S`/`T`, and alternating coverage -/

/-- Positivity of $\gamma(p) - \delta(p) = (d - c) p_1$ for $c < d$ and $0 < p_1$. -/
theorem millerGamma_sub_millerDelta_pos {c d : ℚ} {p : ℚ × ℚ} (hc : c < d) (hp : 0 < p.1) :
    0 < millerGamma c p - millerDelta d p := by
  rw [millerGamma_sub_millerDelta]
  exact mul_pos (sub_pos.mpr hc) hp

/-- Strict inequality $\delta(p) < \gamma(p)$ for $c < d$ and $0 < p_1$. -/
theorem millerDelta_lt_millerGamma {c d : ℚ} {p : ℚ × ℚ} (hc : c < d) (hp : 0 < p.1) :
    millerDelta d p < millerGamma c p :=
  sub_pos.mp (millerGamma_sub_millerDelta_pos hc hp)

/-- Counterexample showing that `0 < γ(q, g(q)) - δ(q, g(q))` fails at `q = 0 ∈ Dom(g)` even for
a genuine translation function on `[0, 1)`: with `g(q) = q / 2`, `c = 0`, `d = 1 / 2`, and
`β = 1 / 2`, `0 ∈ [0, β) ∩ ℚ` is in the domain of `g` and `γ(0, g(0)) = 0 = δ(0, g(0))`. -/
theorem millerGamma_sub_millerDelta_zero_counterexample :
    let c : ℚ := 0
    let d : ℚ := 1 / 2
    let g : ℚ → ℚ := fun q ↦ q / 2
    c < d ∧ (∀ q : ℚ, 0 ≤ q → q < 1 → 0 ≤ g q ∧ g q < 1) ∧
      millerGamma c (0, g 0) = millerDelta d (0, g 0) ∧
      ¬ (0 < millerGamma c (0, g 0) - millerDelta d (0, g 0)) := by
  intro c d g
  refine ⟨by norm_num, fun q hq0 hq1 ↦ ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩,
    ?_, ?_⟩
  · simp [millerGamma_eq, millerDelta_eq, g, c, d]
  · simp

/-- Strict monotonicity of $q \mapsto \gamma(q, g(q)) - \delta(q, g(q))$ for $c < d$. -/
theorem millerGamma_sub_millerDelta_strictMono {c d : ℚ} (hc : c < d) (g : ℚ → ℚ) :
    StrictMono fun q : ℚ ↦ millerGamma c (q, g q) - millerDelta d (q, g q) := by
  intro q₁ q₂ hq
  simp only [millerGamma_sub_millerDelta]
  exact mul_lt_mul_of_pos_left hq (sub_pos.mpr hc)

/-- Convergence of $\gamma(r_n, g(r_n)) - \delta(r_n, g(r_n))$ to $(d - c)\beta$ along any
rational sequence converging to $\beta$. -/
theorem tendsto_millerGamma_sub_millerDelta (c d : ℚ) (g : ℚ → ℚ) {r : ℕ → ℚ} {β : ℝ}
    (hr : Filter.Tendsto (fun n ↦ (r n : ℝ)) Filter.atTop (nhds β)) :
    Filter.Tendsto
      (fun n ↦ ((millerGamma c (r n, g (r n)) - millerDelta d (r n, g (r n)) : ℚ) : ℝ))
      Filter.atTop (nhds (((d - c : ℚ) : ℝ) * β)) := by
  have heq : (fun n ↦ ((millerGamma c (r n, g (r n)) - millerDelta d (r n, g (r n)) : ℚ) : ℝ)) =
      fun n ↦ ((d - c : ℚ) : ℝ) * (r n : ℝ) := by
    ext n
    exact_mod_cast millerGamma_sub_millerDelta c d (r n, g (r n))
  rw [heq]
  exact hr.const_mul _

/-- Left endpoint of $R[p, q]$ is $(d - c) p_1$. -/
theorem millerPairInterval_fst (c d : ℚ) (p q : ℚ × ℚ) :
    (millerPairInterval c d p q).1 = (d - c) * p.1 := by
  rw [millerPairInterval_eq]

/-- Nonemptiness and length $\gamma(q) - \gamma(p)$ of $R[p, q]$ when $\gamma(p) \le \gamma(q)$. -/
theorem millerPairInterval_len_of_le {c d : ℚ} {p q : ℚ × ℚ}
    (h : millerGamma c p ≤ millerGamma c q) :
    (millerPairInterval c d p q).1 ≤ (millerPairInterval c d p q).2 ∧
      (millerPairInterval c d p q).2 - (millerPairInterval c d p q).1 =
        millerGamma c q - millerGamma c p := by
  rw [millerPairInterval_eq]
  have hdiff := millerGamma_sub_millerDelta c d p
  exact ⟨by linarith, by linarith⟩

/-- Emptiness of the real interval $R[p, q]$ when $\gamma(q) < \gamma(p)$. -/
theorem millerPairInterval_empty_of_lt {c d : ℚ} {p q : ℚ × ℚ}
    (h : millerGamma c q < millerGamma c p) :
    Set.Icc ((millerPairInterval c d p q).1 : ℝ) ((millerPairInterval c d p q).2 : ℝ) = ∅ :=
  by
  rw [millerPairInterval_eq, Set.Icc_eq_empty_iff]
  push Not
  have hdiff := millerGamma_sub_millerDelta c d p
  exact_mod_cast (by linarith : millerGamma c q - millerDelta d p < (d - c) * p.1)

/-- Diagonal pair interval $R[p, p]$ has length $0$. -/
theorem millerPairInterval_self_len (c d : ℚ) (p : ℚ × ℚ) :
    (millerPairInterval c d p p).2 - (millerPairInterval c d p p).1 = 0 :=
  (millerPairInterval_len_of_le le_rfl).2.trans (sub_self _)

/-- Right-endpoint expansion of nonempty $R[p, q]$ to $R[p, q']$ when
$\gamma(p) \le \gamma(q) \le \gamma(q')$: inclusion, nonemptiness, shared left endpoint, and
interval-length increment $\gamma(q') - \gamma(q)$. -/
theorem millerPairInterval_subset_and_len_diff {c d : ℚ} {p q q' : ℚ × ℚ}
    (hpq : millerGamma c p ≤ millerGamma c q) (hqq' : millerGamma c q ≤ millerGamma c q') :
    Set.Icc ((millerPairInterval c d p q).1 : ℝ) ((millerPairInterval c d p q).2 : ℝ) ⊆
        Set.Icc ((millerPairInterval c d p q').1 : ℝ) ((millerPairInterval c d p q').2 : ℝ) ∧
      (millerPairInterval c d p q).1 ≤ (millerPairInterval c d p q).2 ∧
      (millerPairInterval c d p q).1 = (millerPairInterval c d p q').1 ∧
      max ((millerPairInterval c d p q').2 - (millerPairInterval c d p q').1) 0 -
          max ((millerPairInterval c d p q).2 - (millerPairInterval c d p q).1) 0 =
        millerGamma c q' - millerGamma c q := by
  have hle1 := (millerPairInterval_len_of_le (d := d) hpq).1
  have hle2 := (millerPairInterval_len_of_le (d := d) (hpq.trans hqq')).1
  refine ⟨?_, hle1,
    (millerPairInterval_fst c d p q).trans (millerPairInterval_fst c d p q').symm, ?_⟩
  · simp only [millerPairInterval_eq]
    intro x hx
    exact ⟨hx.1, hx.2.trans (by exact_mod_cast sub_le_sub_right hqq' (millerDelta d p))⟩
  · rw [max_eq_left (sub_nonneg.mpr hle1), max_eq_left (sub_nonneg.mpr hle2)]
    simp only [millerPairInterval_eq]
    ring

/-- The set $S = \{q \in \mathrm{dom} \mid q < \beta \land \delta(q, g(q)) < \alpha - d\beta\}$. -/
def millerSetS (d : ℚ) (g : ℚ → ℚ) (dom : Set ℚ) (β α : ℝ) : Set ℚ :=
  {q ∈ dom | (q : ℝ) < β ∧ (millerDelta d (q, g q) : ℝ) < α - (d : ℝ) * β}

/-- Unfolding identity for `millerSetS`. -/
theorem millerSetS_def (d : ℚ) (g : ℚ → ℚ) (dom : Set ℚ) (β α : ℝ) :
    millerSetS d g dom β α =
      {q ∈ dom | (q : ℝ) < β ∧ (millerDelta d (q, g q) : ℝ) < α - (d : ℝ) * β} := by rfl

@[simp, grind =]
theorem mem_millerSetS_iff {d : ℚ} {g : ℚ → ℚ} {dom : Set ℚ} {β α : ℝ} {q : ℚ} :
    q ∈ millerSetS d g dom β α ↔
      q ∈ dom ∧ (q : ℝ) < β ∧ (millerDelta d (q, g q) : ℝ) < α - (d : ℝ) * β := Iff.rfl

/-- Difference-quotient characterization of `millerSetS`: `(α - g(q)) / (β - q) > d`. -/
theorem mem_millerSetS_iff_slope {d : ℚ} {g : ℚ → ℚ} {dom : Set ℚ} {β α : ℝ} {q : ℚ} :
    q ∈ millerSetS d g dom β α ↔
      q ∈ dom ∧ (q : ℝ) < β ∧ (d : ℝ) < (α - (g q : ℝ)) / (β - (q : ℝ)) := by
  rw [mem_millerSetS_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hq ↦ ?_
  rw [lt_div_iff₀ (sub_pos.mpr hq), millerDelta_eq]
  push_cast
  constructor <;> intro h <;> linarith

/-- The set $T = \{q \in \mathrm{dom} \mid q < \beta \land \alpha - c\beta < \gamma(q, g(q))\}$. -/
def millerSetT (c : ℚ) (g : ℚ → ℚ) (dom : Set ℚ) (β α : ℝ) : Set ℚ :=
  {q ∈ dom | (q : ℝ) < β ∧ α - (c : ℝ) * β < (millerGamma c (q, g q) : ℝ)}

/-- Unfolding identity for `millerSetT`. -/
theorem millerSetT_def (c : ℚ) (g : ℚ → ℚ) (dom : Set ℚ) (β α : ℝ) :
    millerSetT c g dom β α =
      {q ∈ dom | (q : ℝ) < β ∧ α - (c : ℝ) * β < (millerGamma c (q, g q) : ℝ)} := by rfl

@[simp, grind =]
theorem mem_millerSetT_iff {c : ℚ} {g : ℚ → ℚ} {dom : Set ℚ} {β α : ℝ} {q : ℚ} :
    q ∈ millerSetT c g dom β α ↔
      q ∈ dom ∧ (q : ℝ) < β ∧ α - (c : ℝ) * β < (millerGamma c (q, g q) : ℝ) := Iff.rfl

/-- Difference-quotient characterization of `millerSetT`: `(α - g(q)) / (β - q) < c`. -/
theorem mem_millerSetT_iff_slope {c : ℚ} {g : ℚ → ℚ} {dom : Set ℚ} {β α : ℝ} {q : ℚ} :
    q ∈ millerSetT c g dom β α ↔
      q ∈ dom ∧ (q : ℝ) < β ∧ (α - (g q : ℝ)) / (β - (q : ℝ)) < (c : ℝ) := by
  rw [mem_millerSetT_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hq ↦ ?_
  rw [div_lt_iff₀ (sub_pos.mpr hq), millerGamma_eq]
  push_cast
  constructor <;> intro h <;> linarith

/-- Disjointness of the slope sets $S$ and $T$ for $c < d$. -/
theorem millerSetS_disjoint_millerSetT {c d : ℚ} (hc : c < d) (g : ℚ → ℚ) (dom : Set ℚ)
    (β α : ℝ) : Disjoint (millerSetS d g dom β α) (millerSetT c g dom β α) := by
  rw [Set.disjoint_left]
  intro q hS hT
  rw [mem_millerSetS_iff] at hS
  rw [mem_millerSetT_iff] at hT
  have hdiff : ((millerGamma c (q, g q) - millerDelta d (q, g q) : ℚ) : ℝ) =
      (((d - c) * q : ℚ) : ℝ) := by
    exact_mod_cast millerGamma_sub_millerDelta c d (q, g q)
  have hdc : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
  have hmul : ((d - c : ℚ) : ℝ) * (q : ℝ) < ((d - c : ℚ) : ℝ) * β :=
    mul_lt_mul_of_pos_left hS.2.1 hdc
  push_cast at hdiff hmul
  linarith [hS.2.2, hT.2.2]

/-- Every interval $R[q, q']$ with $q \in S$ and $q' \in T$ contains $(d - c)\beta$ in its
interior (and hence in $R[q, q']$). -/
theorem mem_millerPairInterval_of_mem_S_mem_T {c d : ℚ} (hc : c < d) {g : ℚ → ℚ} {dom : Set ℚ}
    {β α : ℝ} {q q' : ℚ} (hq : q ∈ millerSetS d g dom β α) (hq' : q' ∈ millerSetT c g dom β α) :
    ((d - c : ℚ) : ℝ) * β ∈
      Set.Icc ((millerPairInterval c d (q, g q) (q', g q')).1 : ℝ)
        ((millerPairInterval c d (q, g q) (q', g q')).2 : ℝ) := by
  rw [mem_millerSetS_iff] at hq
  rw [mem_millerSetT_iff] at hq'
  rw [millerPairInterval_eq, Set.mem_Icc]
  have hdc : (0 : ℝ) < ((d - c : ℚ) : ℝ) := by exact_mod_cast sub_pos.mpr hc
  have hleft : (((d - c) * q : ℚ) : ℝ) < ((d - c : ℚ) : ℝ) * β := by
    simpa only [Rat.cast_mul] using mul_lt_mul_of_pos_left hq.2.1 hdc
  refine ⟨hleft.le, ?_⟩
  push_cast
  linarith [hq.2.2, hq'.2.2]

/-- Any $q \in S$ and $q' \in T$ automatically satisfy $\gamma(q) < \gamma(q')$ for $c < d$. -/
theorem millerGamma_lt_of_mem_S_mem_T {c d : ℚ} (hc : c < d) {g : ℚ → ℚ} {dom : Set ℚ}
    {β α : ℝ} {q q' : ℚ} (hq : q ∈ millerSetS d g dom β α) (hq' : q' ∈ millerSetT c g dom β α) :
    millerGamma c (q, g q) < millerGamma c (q', g q') := by
  have hnotT : q ∉ millerSetT c g dom β α :=
    Set.disjoint_left.mp (millerSetS_disjoint_millerSetT hc g dom β α) hq
  rw [mem_millerSetS_iff] at hq
  rw [mem_millerSetT_iff] at hnotT hq'
  have hle : (millerGamma c (q, g q) : ℝ) ≤ α - (c : ℝ) * β := by
    by_contra hlt
    exact hnotT ⟨hq.1, hq.2.1, not_le.mp hlt⟩
  exact_mod_cast hle.trans_lt hq'.2.2

private lemma list_map_range_sum_nat (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Alternating-sequence coverage bound: if `pts` has length `2k + 1` with strictly increasing
first coordinates and alternating $S$/$T$ endpoint and $\gamma$-inequalities around `x`, then
`k ≤ millerCover c d pts x`. -/
theorem le_millerCover_of_alternating {c d : ℚ} {pts : List (ℚ × ℚ)} {k : ℕ} {x : ℝ}
    (hc : c < d) (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hlen : pts.length = 2 * k + 1)
    (hlo : ∀ i < k, (((d - c) * (pts.getD (2 * i + 1) (0, 0)).1 : ℚ) : ℝ) ≤ x)
    (hhi : ∀ i < k, x ≤ ((ptGamma c pts (2 * i + 2) - ptDelta d pts (2 * i + 1) : ℚ) : ℝ))
    (hg1 : ∀ i < k, ptGamma c pts (2 * i + 1) < ptGamma c pts (2 * i + 2))
    (hg2 : ∀ i < k, ptGamma c pts (2 * i + 2) < ptGamma c pts (2 * i)) :
    k ≤ millerCover c d pts x := by
  have hne : pts ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [millerCover_def, millerTest_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    millerStageIntervals_def, hlen, Nat.add_sub_cancel, List.map_map, list_map_range_sum_nat]
  set odds : Finset ℕ := (Finset.range k).image (fun i ↦ 2 * i + 1)
  have hsub : odds ⊆ Finset.range (2 * k + 1) := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi ⊢; omega
  have hcard : odds.card = k := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by omega), Finset.card_range]
  have hones : ∀ u ∈ odds, 1 ≤
      (Set.Icc ((millerPairInterval c d (pts.getD u (0, 0))
        (pts.getD (millerRightIdx c d pts (2 * k) u) (0, 0))).1 : ℝ)
        ((millerPairInterval c d (pts.getD u (0, 0))
        (pts.getD (millerRightIdx c d pts (2 * k) u) (0, 0))).2 : ℝ)).indicator
        (fun _ ↦ (1 : ℕ)) x := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi_mem, rfl⟩
    have hi : i < k := Finset.mem_range.mp hi_mem
    have ht0 : millerT0 c pts (2 * i + 2) = some (2 * i) := by
      rw [millerT0_some_iff]
      refine ⟨by omega, hg2 i hi, fun z hz1 hz2 ↦ ?_⟩
      obtain rfl : z = 2 * i + 1 := by omega
      exact (hg1 i hi).le
    have hstart : millerStairStart c pts (2 * i + 2) = 2 * i + 1 := by
      simp [millerStairStart_def, ht0]
    have hstair : millerStair c d pts (2 * i + 2) = [(2 * i + 1, 2 * i + 1)] := by
      rw [millerStair_def, hstart]
      dsimp only
      rw [show 2 * i + 2 - (2 * i + 1) = 1 by omega, millerStairAux_succ]
      simp only [show 2 * i + 1 < 2 * i + 2 by omega, ↓reduceIte,
        show 2 * i + 2 - 1 - (2 * i + 1) = 0 by omega, rangeMin_zero, rangeMax_zero,
        millerStairAux_zero]
    have hr_step : millerRightIdx c d pts (2 * i + 2) (2 * i + 1) = 2 * i + 2 := by
      have hmem := millerRightIdx_of_mem_stair hc hsort (by omega : 0 < 2 * i + 2)
        (by omega : 2 * i + 2 < pts.length) (h := 0) (by simp [hstair])
      simpa [hstair] using hmem
    have hmono := millerGamma_rightIdx_mono hc hsort (by omega : 2 * i + 2 ≤ 2 * k)
      (by omega : 2 * k < pts.length) (2 * i + 1)
    rw [hr_step] at hmono
    simp only [Set.indicator_apply, Set.mem_Icc, millerPairInterval_eq]
    rw [ite_eq_left_iff.mpr]
    intro hnot
    exfalso; apply hnot
    refine ⟨hlo i hi, (hhi i hi).trans ?_⟩
    simp only [ptGamma_eq, ptDelta_eq] at hmono ⊢
    exact_mod_cast sub_le_sub_right hmono _
  have hsum_odds := Finset.card_nsmul_le_sum odds _ 1 hones
  rw [smul_eq_mul, mul_one, hcard] at hsum_odds
  exact hsum_odds.trans (Finset.sum_le_sum_of_subset hsub)

/-! ### Sorted `sampleOfFinset` helpers, `List.sublists`, and uniform computability -/

private lemma sublist_of_pairwise_lt_subset {L₁ L₂ : List ℚ}
    (h1 : L₁.Pairwise (· < ·)) (h2 : L₂.Pairwise (· < ·))
    (hsub : ∀ x ∈ L₁, x ∈ L₂) : List.Sublist L₁ L₂ := by
  induction L₂ generalizing L₁ with
  | nil =>
    cases L₁ with
    | nil => exact List.Sublist.slnil
    | cons a s => exact absurd (hsub a List.mem_cons_self) List.not_mem_nil
  | cons b t ih =>
    rw [List.pairwise_cons] at h2
    cases L₁ with
    | nil => exact List.nil_sublist _
    | cons a s =>
      have h1' := List.pairwise_cons.mp h1
      rcases List.mem_cons.mp (hsub a List.mem_cons_self) with rfl | hat
      · refine List.Sublist.cons_cons a (ih h1'.2 h2.2 fun x hx ↦ ?_)
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem _ hx)) with rfl | hxt
        · exact absurd (h1'.1 x hx) (lt_irrefl _)
        · exact hxt
      · refine List.Sublist.cons b (ih h1 h2.2 fun x hx ↦ ?_)
        rcases List.mem_cons.mp (hsub x hx) with rfl | hxt
        · rcases List.mem_cons.mp hx with rfl | hxs
          · exact hat
          · exact absurd ((h2.1 a hat).trans (h1'.1 _ hxs)) (lt_irrefl _)
        · exact hxt

private lemma eq_of_pairwise_lt_iff {L₁ L₂ : List ℚ}
    (h1 : L₁.Pairwise (· < ·)) (h2 : L₂.Pairwise (· < ·))
    (heq : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ :=
  List.Sublist.antisymm
    (sublist_of_pairwise_lt_subset h1 h2 fun x hx ↦ (heq x).mp hx)
    (sublist_of_pairwise_lt_subset h2 h1 fun x hx ↦ (heq x).mpr hx)

private lemma sort_pairwise_lt (Q : Finset ℚ) : (Q.sort (· ≤ ·)).Pairwise (· < ·) := by
  have aux : ∀ L : List ℚ, L.Pairwise (· ≤ ·) → L.Nodup → L.Pairwise (· < ·) := by
    intro L hp hnd
    induction L with
    | nil => simp
    | cons a t ih =>
      rw [List.pairwise_cons] at hp ⊢
      rw [List.nodup_cons] at hnd
      exact ⟨fun b hb ↦ lt_of_le_of_ne (hp.1 b hb) (fun heq ↦ hnd.1 (heq ▸ hb)),
        ih hp.2 hnd.2⟩
  exact aux _ (Q.pairwise_sort (· ≤ ·)) (Q.sort_nodup (· ≤ ·))

/-- The first coordinates of `sampleOfFinset g Q` are strictly increasing. -/
theorem sampleOfFinset_pairwise_fst_lt (g : ℚ → ℚ) (Q : Finset ℚ) :
    ((sampleOfFinset g Q).map Prod.fst).Pairwise (· < ·) := by
  rw [sampleOfFinset_def, List.map_map]
  simpa [Function.comp_def] using sort_pairwise_lt Q

/-- Any sample list with strictly increasing first coordinates and second coordinates given by `g`
equals `sampleOfFinset g` of its first-coordinate `Finset`. -/
theorem sampleOfFinset_eq_of_pairwise_fst_lt {g : ℚ → ℚ} {pts : List (ℚ × ℚ)}
    (hsort : (pts.map Prod.fst).Pairwise (· < ·))
    (hg : ∀ p ∈ pts, p.2 = g p.1) :
    sampleOfFinset g (pts.map Prod.fst).toFinset = pts := by
  have hfst : ((pts.map Prod.fst).toFinset).sort (· ≤ ·) = pts.map Prod.fst :=
    eq_of_pairwise_lt_iff (sort_pairwise_lt _) hsort fun x ↦ by
      rw [Finset.mem_sort, List.mem_toFinset]
  rw [sampleOfFinset_def, hfst, List.map_map]
  have hmap : List.map ((fun q ↦ (q, g q)) ∘ Prod.fst) pts = List.map id pts :=
    List.map_congr_left fun p hp ↦ Prod.ext rfl (hg p hp).symm
  exact hmap.trans (List.map_id pts)

/-- Taking the first `m` elements of `sampleOfFinset g Q` agrees with `sampleOfFinset g` on the
first `m` sorted elements of `Q`. -/
theorem sampleOfFinset_take_eq (g : ℚ → ℚ) (Q : Finset ℚ) (m : ℕ) :
    sampleOfFinset g (((Q.sort (· ≤ ·)).take m).toFinset) = (sampleOfFinset g Q).take m := by
  have h1 : (((sampleOfFinset g Q).take m).map Prod.fst).Pairwise (· < ·) := by
    rw [List.map_take]
    exact (sampleOfFinset_pairwise_fst_lt g Q).sublist (List.take_sublist _ _)
  have h2 : ∀ p ∈ (sampleOfFinset g Q).take m, p.2 = g p.1 := by
    intro p hp
    have hp' := List.mem_of_mem_take hp
    rw [sampleOfFinset_def, List.mem_map] at hp'
    rcases hp' with ⟨q, _, rfl⟩; rfl
  have heq := sampleOfFinset_eq_of_pairwise_fst_lt h1 h2
  have hmap : ((sampleOfFinset g Q).take m).map Prod.fst = (Q.sort (· ≤ ·)).take m := by
    rw [List.map_take, sampleOfFinset_def, List.map_map]
    simp [Function.comp_def]
  rwa [hmap] at heq

/-- If $H \subseteq Q$, then `sampleOfFinset g H` is a sublist of `sampleOfFinset g Q`. -/
theorem sublist_sampleOfFinset_of_subset (g : ℚ → ℚ) {H Q : Finset ℚ} (hH : H ⊆ Q) :
    List.Sublist (sampleOfFinset g H) (sampleOfFinset g Q) := by
  rw [sampleOfFinset_def, sampleOfFinset_def]
  refine List.Sublist.map _ (sublist_of_pairwise_lt_subset (sort_pairwise_lt H)
    (sort_pairwise_lt Q) fun q hq ↦ ?_)
  rw [Finset.mem_sort] at hq ⊢
  exact hH hq

/-- Alternating-sequence bound on `millerCoverset`: if $r : \mathbb{N} \to \mathbb{Q}$ is strictly
increasing with $r_{2i} \in T$, $r_{2i+1} \in S$, and $\gamma(r_{2i+2}) < \gamma(r_{2i})$ for all
$i < k$, then $k \le \mathrm{coverset}_H((d - c)\beta)$ on $H = \{r_0, \dots, r_{2k}\}$. -/
theorem le_millerCoverset_of_alternating {c d : ℚ} (hc : c < d) {g : ℚ → ℚ} {dom : Set ℚ}
    {β α : ℝ} {r : ℕ → ℚ} (hr_mono : StrictMono r) {k : ℕ}
    (hT : ∀ i ≤ k, r (2 * i) ∈ millerSetT c g dom β α)
    (hS : ∀ i < k, r (2 * i + 1) ∈ millerSetS d g dom β α)
    (hg2 : ∀ i < k, millerGamma c (r (2 * i + 2), g (r (2 * i + 2))) <
      millerGamma c (r (2 * i), g (r (2 * i)))) :
    k ≤ millerCoverset c d g ((Finset.range (2 * k + 1)).image r) (((d - c : ℚ) : ℝ) * β) :=
  by
  set pts : List (ℚ × ℚ) := (List.range (2 * k + 1)).map fun m ↦ (r m, g (r m))
  have hfst : pts.map Prod.fst = (List.range (2 * k + 1)).map r := by
    simp [pts, List.map_map, Function.comp_def]
  have hsort : (pts.map Prod.fst).Pairwise (· < ·) := by
    rw [hfst, List.pairwise_map]
    exact List.pairwise_lt_range.imp fun {a b} hab ↦ hr_mono hab
  have hfin : (pts.map Prod.fst).toFinset = (Finset.range (2 * k + 1)).image r := by
    ext q; simp [hfst]
  have hsample : sampleOfFinset g ((Finset.range (2 * k + 1)).image r) = pts := by
    rw [← hfin]
    refine sampleOfFinset_eq_of_pairwise_fst_lt hsort fun p hp ↦ ?_
    rcases List.mem_map.mp hp with ⟨m, _, rfl⟩; rfl
  rw [millerCoverset_def, hsample]
  have hgetD : ∀ m < 2 * k + 1, pts.getD m (0, 0) = (r m, g (r m)) := by
    intro m hm
    have hlen : m < pts.length := by simp [pts, hm]
    rw [List.getD_eq_getElem _ _ hlen]
    simp [pts]
  refine le_millerCover_of_alternating hc hsort (by simp [pts])
    (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_) (fun i hi ↦ ?_)
  · rw [hgetD (2 * i + 1) (by omega)]
    have hmem := mem_millerPairInterval_of_mem_S_mem_T hc (hS i hi) (hT (i + 1) (by omega))
    rw [millerPairInterval_eq, Set.mem_Icc] at hmem
    exact hmem.1
  · simp only [ptGamma_eq, ptDelta_eq, hgetD (2 * i + 2) (by omega),
      hgetD (2 * i + 1) (by omega)]
    have hmem := mem_millerPairInterval_of_mem_S_mem_T hc (hS i hi) (hT (i + 1) (by omega))
    rw [millerPairInterval_eq, Set.mem_Icc] at hmem
    simpa only [show 2 * (i + 1) = 2 * i + 2 by ring] using hmem.2
  · simp only [ptGamma_eq, hgetD (2 * i + 1) (by omega), hgetD (2 * i + 2) (by omega)]
    simpa only [show 2 * (i + 1) = 2 * i + 2 by ring] using
      millerGamma_lt_of_mem_S_mem_T hc (hS i hi) (hT (i + 1) (by omega))
  · simp only [ptGamma_eq, hgetD (2 * i + 2) (by omega), hgetD (2 * i) (by omega)]
    exact hg2 i hi

/-- Subset bound $\mathrm{coverset}_H(x) \le \mathrm{coverall}_Q(x)$ for $H \subseteq Q$. -/
theorem le_millerCoverall_of_subset (c d : ℚ) (g : ℚ → ℚ) {H Q : Finset ℚ} (h : H ⊆ Q) (x : ℝ) :
    millerCoverset c d g H x ≤ millerCoverall c d g Q x := by
  rw [millerCoverall_def]
  exact Finset.le_sup (f := fun S ↦ millerCoverset c d g S x) (Finset.mem_powerset.mpr h)

/-- Monotonicity of `millerCoverall` with respect to subset inclusion $Q_1 \subseteq Q_2$. -/
theorem millerCoverall_mono (c d : ℚ) (g : ℚ → ℚ) {Q₁ Q₂ : Finset ℚ} (h : Q₁ ⊆ Q₂) (x : ℝ) :
    millerCoverall c d g Q₁ x ≤ millerCoverall c d g Q₂ x := by
  rw [millerCoverall_def, millerCoverall_def]
  exact Finset.sup_mono (Finset.powerset_mono.mpr h)

private lemma foldr_max_le_iff {L : List ℕ} {B : ℕ} :
    L.foldr max 0 ≤ B ↔ ∀ a ∈ L, a ≤ B := by
  induction L with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma le_foldr_max_of_mem {L : List ℕ} {a : ℕ} (ha : a ∈ L) :
    a ≤ L.foldr max 0 :=
  (foldr_max_le_iff.mp le_rfl) a ha

/-- Characterization of `millerCoverall` via `List.sublists` of `sampleOfFinset g Q`. -/
theorem millerCoverall_eq_foldr_sublists (c d : ℚ) (g : ℚ → ℚ) (Q : Finset ℚ) (x : ℝ) :
    millerCoverall c d g Q x =
      (((sampleOfFinset g Q).sublists.map fun H ↦ millerCover c d H x).foldr max 0) := by
  rw [millerCoverall_def]
  refine le_antisymm (Finset.sup_le fun H hH ↦ ?_) (foldr_max_le_iff.mpr fun v hv ↦ ?_)
  · rw [millerCoverset_def]
    refine le_foldr_max_of_mem (List.mem_map.mpr ⟨sampleOfFinset g H, ?_, rfl⟩)
    rw [List.mem_sublists, sampleOfFinset_def, sampleOfFinset_def]
    refine List.Sublist.map _ (sublist_of_pairwise_lt_subset (sort_pairwise_lt H)
      (sort_pairwise_lt Q) fun q hq ↦ ?_)
    rw [Finset.mem_sort] at hq ⊢
    exact Finset.mem_powerset.mp hH hq
  · rcases List.mem_map.mp hv with ⟨sub, hsub_mem, rfl⟩
    have hsub : List.Sublist sub (sampleOfFinset g Q) := List.mem_sublists.mp hsub_mem
    set H : Finset ℚ := (sub.map Prod.fst).toFinset
    have hHQ : H ∈ Q.powerset := by
      rw [Finset.mem_powerset]
      intro q hq
      rcases List.mem_map.mp (List.mem_toFinset.mp hq) with ⟨p, hp, rfl⟩
      have hpQ := hsub.subset hp
      rw [sampleOfFinset_def, List.mem_map] at hpQ
      rcases hpQ with ⟨q', hq', rfl⟩
      exact (Finset.mem_sort _).mp hq'
    have hsub_eq : sampleOfFinset g H = sub := by
      refine sampleOfFinset_eq_of_pairwise_fst_lt
        ((sampleOfFinset_pairwise_fst_lt g Q).sublist (hsub.map _)) fun p hp ↦ ?_
      have hpQ := hsub.subset hp
      rw [sampleOfFinset_def, List.mem_map] at hpQ
      rcases hpQ with ⟨q', _, rfl⟩; rfl
    rw [← hsub_eq, ← millerCoverset_def]
    exact Finset.le_sup (f := fun S ↦ millerCoverset c d g S x) hHQ

/-- Computable rational-argument `coverall` multiplicity over all sublists of `pts`. -/
def millerCoverallRat (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℚ) : ℕ :=
  ((pts.sublists.map fun H ↦ millerCoverRat c d H x).foldr max 0)

/-- Unfolding identity for `millerCoverallRat`. -/
theorem millerCoverallRat_def (c d : ℚ) (pts : List (ℚ × ℚ)) (x : ℚ) :
    millerCoverallRat c d pts x =
      ((pts.sublists.map fun H ↦ millerCoverRat c d H x).foldr max 0) := by rfl

/-- Bridge between `millerCoverall` at a rational point `(x : ℝ)` and `millerCoverallRat`. -/
theorem millerCoverall_ratCast (c d : ℚ) (g : ℚ → ℚ) (Q : Finset ℚ) (x : ℚ) :
    millerCoverall c d g Q (x : ℝ) = millerCoverallRat c d (sampleOfFinset g Q) x := by
  rw [millerCoverall_eq_foldr_sublists, millerCoverallRat_def]
  congr 1
  exact List.map_congr_left fun H _ ↦ millerCover_ratCast c d H x

/-! #### Uniform computability of `millerTest`, `millerCoverRat`, and `millerCoverallRat` -/

private lemma primrec_sublists' {α : Type*} [Primcodable α] :
    Primrec (@List.sublists' α) := by
  have hstep : Primrec₂ fun (_ : List α) (p : α × List α × List (List α)) ↦
      p.2.2 ++ p.2.2.map (List.cons p.1) := by
    refine Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_
    refine Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) ?_
    exact Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  refine (Primrec.list_rec Primrec.id (Primrec.const [[]]) hstep).of_eq fun L ↦ ?_
  dsimp only [id]
  induction L with
  | nil => simp
  | cons a l ih => simp only [List.sublists'_cons, ← ih]

private lemma primrec_sublists {α : Type*} [Primcodable α] :
    Primrec (@List.sublists α) := by
  have hcomp : Primrec fun L : List α ↦ (List.sublists' L.reverse).map List.reverse :=
    Primrec.list_map (primrec_sublists'.comp Primrec.list_reverse)
      (Primrec.list_reverse.comp Primrec.snd).to₂
  refine hcomp.of_eq fun L ↦ ?_
  rw [List.sublists'_reverse, List.map_map]
  have hid : (List.reverse ∘ @List.reverse α) = id := funext List.reverse_reverse
  rw [hid, List.map_id]

private def stairTableEntry (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ)
    (prev : List (List (ℕ × ℕ))) (lo : ℕ) : List (ℕ × ℕ) :=
  if lo < j then
    let s := rangeMin (ptDelta d pts) lo (j - 1 - lo)
    let t := rangeMax (ptGamma c pts) s (j - 1 - s)
    (s, t) :: prev.getD (t + 1) []
  else []

private def stairTable (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) : ℕ → List (List (ℕ × ℕ))
  | 0 => (List.range (j + 1)).map fun _ ↦ []
  | fuel + 1 => (List.range (j + 1)).map (stairTableEntry c d pts j (stairTable c d pts j fuel))

private lemma stairTable_length (c d : ℚ) (pts : List (ℚ × ℚ)) (j fuel : ℕ) :
    (stairTable c d pts j fuel).length = j + 1 := by
  cases fuel <;> simp [stairTable]

private lemma stairTable_getD_eq (c d : ℚ) (pts : List (ℚ × ℚ)) (j : ℕ) :
    ∀ fuel lo, lo ≤ j →
      (stairTable c d pts j fuel).getD lo [] = millerStairAux c d pts j fuel lo := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hlo
    have hlt : lo < (stairTable c d pts j 0).length := by rw [stairTable_length]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp [stairTable, millerStairAux_zero]
  | succ f ih =>
    intro lo hlo
    have hlt : lo < (stairTable c d pts j (f + 1)).length := by rw [stairTable_length]; omega
    rw [List.getD_eq_getElem _ _ hlt]
    simp only [stairTable, stairTableEntry, List.getElem_map, List.getElem_range,
      millerStairAux_succ]
    split_ifs with hltj
    · set s := rangeMin (ptDelta d pts) lo (j - 1 - lo)
      set t := rangeMax (ptGamma c pts) s (j - 1 - s)
      have hs1 := (rangeMin_spec (ptDelta d pts) lo (j - 1 - lo)).1
      have hs2 := (rangeMin_spec (ptDelta d pts) lo (j - 1 - lo)).2.1
      have ht2 := (rangeMax_spec (ptGamma c pts) s (j - 1 - s)).2.1
      rw [ih (t + 1) (by omega)]
    · rfl

private def stairLookupStep (i : ℕ) (acc : Option ℕ × ℕ) (st : ℕ × ℕ) : Option ℕ × ℕ :=
  (match acc.1 with
   | some r => some r
   | none => if i = st.1 then some acc.2 else none, st.2)

private def stairLookupFold (i tPrev : ℕ) (L : List (ℕ × ℕ)) : Option ℕ :=
  (L.foldl (stairLookupStep i) (none, tPrev)).1

private lemma stairLookupFold_eq (i : ℕ) :
    ∀ (L : List (ℕ × ℕ)) (tPrev : ℕ), stairLookupFold i tPrev L = stairLookup i tPrev L := by
  have aux : ∀ (L : List (ℕ × ℕ)) (res : Option ℕ) (cur : ℕ),
      (L.foldl (stairLookupStep i) (res, cur)).1 =
      match res with
      | some r => some r
      | none => stairLookup i cur L := by
    intro L
    induction L with
    | nil => intro res cur; cases res <;> simp [stairLookup_nil]
    | cons p rest ih =>
      rcases p with ⟨s, t⟩
      intro res cur
      cases res with
      | some r => simp only [List.foldl_cons, stairLookupStep]; exact ih (some r) t
      | none =>
        simp only [List.foldl_cons, stairLookupStep, stairLookup_cons_eq]
        split_ifs with his
        · exact ih (some cur) t
        · exact ih none t
  intro L tPrev
  exact aux L none tPrev

private lemma computable_millerGamma (c : ℚ) : Computable (millerGamma c) :=
  (computable_rat_sub.comp Computable.snd
    (computable_rat_mul.comp (Computable.const c) Computable.fst)).of_eq
    fun p ↦ (millerGamma_eq c p).symm

private lemma computable_millerDelta (d : ℚ) : Computable (millerDelta d) :=
  (computable_rat_sub.comp Computable.snd
    (computable_rat_mul.comp (Computable.const d) Computable.fst)).of_eq
    fun p ↦ (millerDelta_eq d p).symm

private lemma computable_ptGamma (c : ℚ) : Computable₂ (ptGamma c) :=
  Computable₂.mk (((computable_millerGamma c).comp
    ((Primrec.list_getD (0, 0)).to_comp.comp Computable.fst Computable.snd)).of_eq
    fun p ↦ (ptGamma_eq c p.1 p.2).symm)

private lemma computable_ptDelta (d : ℚ) : Computable₂ (ptDelta d) :=
  Computable₂.mk (((computable_millerDelta d).comp
    ((Primrec.list_getD (0, 0)).to_comp.comp Computable.fst Computable.snd)).of_eq
    fun p ↦ (ptDelta_eq d p.1 p.2).symm)

private lemma computable_rangeMin_ptDelta (d : ℚ) :
    Computable fun p : List (ℚ × ℚ) × ℕ × ℕ ↦ rangeMin (ptDelta d p.1) p.2.1 p.2.2 := by
  have hc_ptD := computable_ptDelta d
  have hidx : Computable fun q : (List (ℚ × ℚ) × ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.2.1 + q.2.1 + 1 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (Computable.const 1)
  have hstep : Computable fun q : (List (ℚ × ℚ) × ℕ × ℕ) × (ℕ × ℕ) ↦
      if ptDelta d q.1.1 (q.1.2.1 + q.2.1 + 1) ≤ ptDelta d q.1.1 q.2.2 then
        q.1.2.1 + q.2.1 + 1
      else q.2.2 :=
    (Computable.cond
      (computable_decide_rat_le
        (hc_ptD.comp (Computable.fst.comp Computable.fst) hidx)
        (hc_ptD.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd)))
      hidx (Computable.snd.comp Computable.snd)).of_eq fun q ↦ by simp
  refine (Computable.nat_rec (Computable.snd.comp Computable.snd)
    (Computable.fst.comp Computable.snd) hstep.to₂).of_eq fun p ↦ ?_
  dsimp only
  induction p.2.2 with
  | zero => simp [rangeMin_zero]
  | succ k ih => rw [rangeMin_succ, ← ih]

private lemma computable_rangeMax_ptGamma (c : ℚ) :
    Computable fun p : List (ℚ × ℚ) × ℕ × ℕ ↦ rangeMax (ptGamma c p.1) p.2.1 p.2.2 := by
  have hc_ptG := computable_ptGamma c
  have hidx : Computable fun q : (List (ℚ × ℚ) × ℕ × ℕ) × (ℕ × ℕ) ↦ q.1.2.1 + q.2.1 + 1 :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.fst.comp Computable.snd))
      (Computable.const 1)
  have hstep : Computable fun q : (List (ℚ × ℚ) × ℕ × ℕ) × (ℕ × ℕ) ↦
      if ptGamma c q.1.1 q.2.2 ≤ ptGamma c q.1.1 (q.1.2.1 + q.2.1 + 1) then
        q.1.2.1 + q.2.1 + 1
      else q.2.2 :=
    (Computable.cond
      (computable_decide_rat_le
        (hc_ptG.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.snd))
        (hc_ptG.comp (Computable.fst.comp Computable.fst) hidx))
      hidx (Computable.snd.comp Computable.snd)).of_eq fun q ↦ by simp
  refine (Computable.nat_rec (Computable.snd.comp Computable.snd)
    (Computable.fst.comp Computable.snd) hstep.to₂).of_eq fun p ↦ ?_
  dsimp only
  induction p.2.2 with
  | zero => simp [rangeMax_zero]
  | succ k ih => rw [rangeMax_succ, ← ih]

private lemma computable_millerStairStart (c : ℚ) : Computable₂ (millerStairStart c) := by
  have hc_ptG := computable_ptGamma c
  have hstep : Computable fun q : (List (ℚ × ℚ) × ℕ) × (ℕ × Option ℕ) ↦
      if ptGamma c q.1.1 q.1.2 < ptGamma c q.1.1 q.2.1 then some q.2.1 else q.2.2 :=
    (Computable.cond
      (computable_decide_rat_lt
        (hc_ptG.comp (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst))
        (hc_ptG.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)))
      (Computable.option_some.comp (Computable.fst.comp Computable.snd))
      (Computable.snd.comp Computable.snd)).of_eq fun q ↦ by simp
  have hc_t0 : Computable₂ (millerT0 c) := by
    refine Computable₂.mk ((Computable.nat_rec Computable.snd (Computable.const none)
      hstep.to₂).of_eq fun p ↦ ?_)
    dsimp only; rw [millerT0_def]
    suffices ∀ m, Nat.rec none
        (fun y IH ↦ if ptGamma c p.1 p.2 < ptGamma c p.1 y then some y else IH) m =
        millerT0Aux c p.1 p.2 m from this p.2
    intro m; induction m with
    | zero => simp [millerT0Aux_zero]
    | succ k ih => rw [millerT0Aux_succ, ← ih]
  refine Computable₂.mk ((Computable.option_casesOn (hc_t0.comp Computable.fst Computable.snd)
    (Computable.const 0) (Computable.succ.comp Computable.snd).to₂).of_eq fun p ↦ ?_)
  rw [millerStairStart_def]; cases millerT0 c p.1 p.2 <;> rfl

private lemma computable_stairTableEntry (c d : ℚ) :
    Computable fun x : (List (ℚ × ℚ) × ℕ × List (List (ℕ × ℕ))) × ℕ ↦
      stairTableEntry c d x.1.1 x.1.2.1 x.1.2.2 x.2 := by
  have hpts : Computable fun x : (List (ℚ × ℚ) × ℕ × List (List (ℕ × ℕ))) × ℕ ↦ x.1.1 :=
    Computable.fst.comp Computable.fst
  have hj : Computable fun x : (List (ℚ × ℚ) × ℕ × List (List (ℕ × ℕ))) × ℕ ↦ x.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hprev : Computable fun x : (List (ℚ × ℚ) × ℕ × List (List (ℕ × ℕ))) × ℕ ↦ x.1.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.fst)
  have hj1 : Computable fun x : (List (ℚ × ℚ) × ℕ × List (List (ℕ × ℕ))) × ℕ ↦ x.1.2.1 - 1 :=
    Primrec.nat_sub.to_comp.comp hj (Computable.const 1)
  have hs : Computable fun x : (List (ℚ × ℚ) × ℕ × List (List (ℕ × ℕ))) × ℕ ↦
      rangeMin (ptDelta d x.1.1) x.2 (x.1.2.1 - 1 - x.2) :=
    (computable_rangeMin_ptDelta d).comp
      (hpts.pair (Computable.snd.pair (Primrec.nat_sub.to_comp.comp hj1 Computable.snd)))
  have ht : Computable fun x : (List (ℚ × ℚ) × ℕ × List (List (ℕ × ℕ))) × ℕ ↦
      rangeMax (ptGamma c x.1.1) (rangeMin (ptDelta d x.1.1) x.2 (x.1.2.1 - 1 - x.2))
        (x.1.2.1 - 1 - rangeMin (ptDelta d x.1.1) x.2 (x.1.2.1 - 1 - x.2)) :=
    (computable_rangeMax_ptGamma c).comp
      (hpts.pair (hs.pair (Primrec.nat_sub.to_comp.comp hj1 hs)))
  have hlt_b : Computable fun x : (List (ℚ × ℚ) × ℕ × List (List (ℕ × ℕ))) × ℕ ↦
      decide (x.2 < x.1.2.1) :=
    (PrimrecRel.comp Primrec.nat_lt Primrec.snd
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).decide.to_comp
  exact (Computable.cond hlt_b
    (Computable.list_cons.comp (hs.pair ht)
      ((Primrec.list_getD []).to_comp.comp hprev (Computable.succ.comp ht)))
    (Computable.const [])).of_eq fun x ↦ by simp [stairTableEntry]

private lemma computable_millerStair (c d : ℚ) : Computable₂ (millerStair c d) := by
  have hbase : Computable fun p : List (ℚ × ℚ) × ℕ × ℕ ↦
      (List.range (p.2.1 + 1)).map fun _ ↦ ([] : List (ℕ × ℕ)) :=
    Computable.list_map
      (Primrec.list_range.to_comp.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))
      (Computable.const []).to₂
  have hent := computable_stairTableEntry c d
  have hstep : Computable fun q : (List (ℚ × ℚ) × ℕ × ℕ) × (ℕ × List (List (ℕ × ℕ))) ↦
      (List.range (q.1.2.1 + 1)).map (stairTableEntry c d q.1.1 q.1.2.1 q.2.2) :=
    Computable.list_map
      (Primrec.list_range.to_comp.comp
        (Computable.succ.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))))
      (hent.comp (((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
          (Computable.snd.comp (Computable.snd.comp Computable.fst)))).pair Computable.snd)).to₂
  have hc_table : Computable fun p : List (ℚ × ℚ) × ℕ × ℕ ↦ stairTable c d p.1 p.2.1 p.2.2 := by
    refine (Computable.nat_rec (Computable.snd.comp Computable.snd) hbase hstep.to₂).of_eq
      fun p ↦ ?_
    dsimp only
    induction p.2.2 with
    | zero => rfl
    | succ f ih => simp only [stairTable, ← ih]
  have hlo : Computable fun p : List (ℚ × ℚ) × ℕ ↦ millerStairStart c p.1 p.2 :=
    (computable_millerStairStart c).comp Computable.fst Computable.snd
  refine Computable₂.mk (((Primrec.list_getD []).to_comp.comp
    (hc_table.comp (Computable.fst.pair (Computable.snd.pair
      (Primrec.nat_sub.to_comp.comp Computable.snd hlo)))) hlo).of_eq fun p ↦ ?_)
  rw [millerStair_def, stairTable_getD_eq c d p.1 p.2 _ _ (millerStairStart_le c p.1 p.2)]

private lemma primrec_stairLookup :
    Primrec fun p : ℕ × ℕ × List (ℕ × ℕ) ↦ stairLookup p.1 p.2.1 p.2.2 := by
  have hstep : Primrec₂ fun (p : ℕ × ℕ × List (ℕ × ℕ)) (q : (Option ℕ × ℕ) × (ℕ × ℕ)) ↦
      stairLookupStep p.1 q.1 q.2 := by
    have hnone_branch : Primrec fun q : (ℕ × ℕ × List (ℕ × ℕ)) × (Option ℕ × ℕ) × (ℕ × ℕ) ↦
        if q.1.1 = q.2.2.1 then some q.2.1.2 else none :=
      (Primrec.cond
        (Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).decide
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.const none)).of_eq fun q ↦ by simp
    have hscrut : Primrec fun q : (ℕ × ℕ × List (ℕ × ℕ)) × (Option ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.1.1 :=
      (Primrec.fst : Primrec (Prod.fst : Option ℕ × ℕ → Option ℕ)).comp
        ((Primrec.fst : Primrec (Prod.fst : (Option ℕ × ℕ) × (ℕ × ℕ) → Option ℕ × ℕ)).comp
          Primrec.snd)
    have hsnd2 : Primrec fun q : (ℕ × ℕ × List (ℕ × ℕ)) × (Option ℕ × ℕ) × (ℕ × ℕ) ↦ q.2.2.2 :=
      (Primrec.snd : Primrec (Prod.snd : ℕ × ℕ → ℕ)).comp
        ((Primrec.snd : Primrec (Prod.snd : (Option ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ)).comp
          Primrec.snd)
    have hop :=
      Primrec.option_casesOn hscrut hnone_branch (Primrec.option_some.comp Primrec₂.right).to₂
    refine (Primrec.pair hop hsnd2).to₂.of_eq fun p q ↦ ?_
    rcases q with ⟨⟨_ | val, _⟩, _, _⟩ <;> simp [stairLookupStep]
  have hfold : Primrec fun p : ℕ × ℕ × List (ℕ × ℕ) ↦
      p.2.2.foldl (stairLookupStep p.1) (none, p.2.1) :=
    Primrec.list_foldl (Primrec.snd.comp Primrec.snd)
      ((Primrec.const none).pair (Primrec.fst.comp Primrec.snd)) hstep
  exact (Primrec.fst.comp hfold).of_eq fun p ↦ stairLookupFold_eq p.1 p.2.2 p.2.1

private lemma computable_millerRightIdx (c d : ℚ) :
    Computable fun p : List (ℚ × ℚ) × ℕ × ℕ ↦ millerRightIdx c d p.1 p.2.1 p.2.2 := by
  have hc_stair := computable_millerStair c d
  have hlu : Computable fun q : (List (ℚ × ℚ) × ℕ × ℕ) × (ℕ × ℕ) ↦
      stairLookup q.1.2.2 (q.2.1 + 1) (millerStair c d q.1.1 (q.2.1 + 1)) :=
    primrec_stairLookup.to_comp.comp
      ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair
        ((Computable.succ.comp (Computable.fst.comp Computable.snd)).pair
          (hc_stair.comp (Computable.fst.comp Computable.fst)
            (Computable.succ.comp (Computable.fst.comp Computable.snd)))))
  have hstep : Computable fun q : (List (ℚ × ℚ) × ℕ × ℕ) × (ℕ × ℕ) ↦
      match stairLookup q.1.2.2 (q.2.1 + 1) (millerStair c d q.1.1 (q.2.1 + 1)) with
      | some r => r
      | none => q.2.2 :=
    (Computable.option_casesOn hlu (Computable.snd.comp Computable.snd)
      Computable.snd.to₂).of_eq fun q ↦ by
      cases stairLookup q.1.2.2 (q.2.1 + 1) (millerStair c d q.1.1 (q.2.1 + 1)) <;> rfl
  refine (Computable.nat_rec (Computable.fst.comp Computable.snd)
    (Computable.snd.comp Computable.snd) hstep.to₂).of_eq fun p ↦ ?_
  dsimp only
  induction p.2.1 with
  | zero => simp [millerRightIdx_zero]
  | succ k ih =>
    change (match stairLookup p.2.2 (k + 1) (millerStair c d p.1 (k + 1)) with
        | some r => r
        | none => Nat.rec p.2.2 (fun y IH ↦
            match stairLookup p.2.2 (y + 1) (millerStair c d p.1 (y + 1)) with
            | some r => r
            | none => IH) k) =
      millerRightIdx c d p.1 (k + 1) p.2.2
    rw [ih, millerRightIdx_succ]
    rfl

/-- Uniform computability of Miller's finite test construction `millerTest c d`. -/
theorem computable_millerTest (c d : ℚ) : Computable (millerTest c d) := by
  have hc_pair : Computable₂ (millerPairInterval c d) :=
    Computable₂.mk ((Computable.pair
      (computable_rat_mul.comp (Computable.const (d - c)) (Computable.fst.comp Computable.fst))
      (computable_rat_sub.comp ((computable_millerGamma c).comp Computable.snd)
        ((computable_millerDelta d).comp Computable.fst))).of_eq
      fun pq ↦ (millerPairInterval_eq c d pq.1 pq.2).symm)
  have hc_getD : Computable₂ (fun (pts : List (ℚ × ℚ)) (i : ℕ) ↦ pts.getD i (0, 0)) :=
    (Primrec.list_getD (0, 0)).to_comp
  have hc_ridx := computable_millerRightIdx c d
  have hc_stage : Computable₂ (millerStageIntervals c d) := by
    have hmap : Computable fun p : List (ℚ × ℚ) × ℕ ↦
        (List.range p.1.length).map fun i ↦
          millerPairInterval c d (p.1.getD i (0, 0))
            (p.1.getD (millerRightIdx c d p.1 p.2 i) (0, 0)) :=
      Computable.list_map
        (Primrec.list_range.to_comp.comp (Computable.list_length.comp Computable.fst))
        (hc_pair.comp
          (hc_getD.comp (Computable.fst.comp Computable.fst) Computable.snd)
          (hc_getD.comp (Computable.fst.comp Computable.fst)
            (hc_ridx.comp ((Computable.fst.comp Computable.fst).pair
              ((Computable.snd.comp Computable.fst).pair Computable.snd))))).to₂
    exact Computable₂.mk (hmap.of_eq fun p ↦ (millerStageIntervals_def c d p.1 p.2).symm)
  have hempty : Computable fun pts : List (ℚ × ℚ) ↦ decide (pts.length = 0) :=
    (Primrec.eq.comp Primrec.list_length (Primrec.const 0)).decide.to_comp
  refine (Computable.cond hempty (Computable.const [])
    (hc_stage.comp Computable.id
      (Primrec.nat_sub.to_comp.comp Computable.list_length (Computable.const 1)))).of_eq
    fun pts ↦ ?_
  rw [millerTest_def]
  cases pts <;> simp

private lemma primrec_list_sum_nat : Primrec (List.sum : List ℕ → ℕ) := by
  refine (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun L ↦ ?_
  dsimp only [id]
  induction L with
  | nil => simp
  | cons a t ih => simp [List.sum_cons, ← ih]

/-- Uniform computability of `millerCoverRat c d`. -/
theorem computable_millerCoverRat (c d : ℚ) : Computable₂ (millerCoverRat c d) := by
  have hmem_b : Computable fun q : (List (ℚ × ℚ) × ℚ) × (ℚ × ℚ) ↦
      if q.2.1 ≤ q.1.2 ∧ q.1.2 ≤ q.2.2 then (1 : ℕ) else 0 := by
    have hcond : Computable fun q : (List (ℚ × ℚ) × ℚ) × (ℚ × ℚ) ↦
        decide (q.2.1 ≤ q.1.2) && decide (q.1.2 ≤ q.2.2) :=
      computable_bool_and
        (computable_decide_rat_le (Computable.fst.comp Computable.snd)
          (Computable.snd.comp Computable.fst))
        (computable_decide_rat_le (Computable.snd.comp Computable.fst)
          (Computable.snd.comp Computable.snd))
    exact (Computable.cond hcond (Computable.const 1) (Computable.const 0)).of_eq fun q ↦ by
      simp [Bool.and_eq_true]
  have hsum : Computable fun p : List (ℚ × ℚ) × ℚ ↦
      ((millerTest c d p.1).map fun I ↦ if I.1 ≤ p.2 ∧ p.2 ≤ I.2 then 1 else 0).sum :=
    primrec_list_sum_nat.to_comp.comp
      (Computable.list_map ((computable_millerTest c d).comp Computable.fst) hmem_b.to₂)
  exact Computable₂.mk (hsum.of_eq fun p ↦ (millerCoverRat_def c d p.1 p.2).symm)

private lemma primrec_foldr_max : Primrec (fun L : List ℕ ↦ L.foldr max 0) :=
  Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂

/-- Uniform computability of `millerCoverallRat c d`. -/
theorem computable_millerCoverallRat (c d : ℚ) : Computable₂ (millerCoverallRat c d) := by
  have hcov := computable_millerCoverRat c d
  have hfn : Computable fun p : List (ℚ × ℚ) × ℚ ↦
      (p.1.sublists.map fun H ↦ millerCoverRat c d H p.2).foldr max 0 :=
    primrec_foldr_max.to_comp.comp
      (Computable.list_map (primrec_sublists.to_comp.comp Computable.fst)
        (hcov.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂)
  exact Computable₂.mk (hfn.of_eq fun p ↦ (millerCoverallRat_def c d p.1 p.2).symm)

end Papers.arxiv_2407_14445
