module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Michel, Alex Scott, "Lower bounds for
   graph reconstruction with maximal independent set queries", arXiv:2404.03472,
   https://arxiv.org/abs/2404.03472v1, DOI: https://doi.org/10.1016/j.tcs.2025.115121. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03472.CoverFreeLower
public import Papers.arxiv_2404_03472.DeterministicSchemes

/-!
# Deterministic Non-Adaptive MIS Query Bounds

This module formalizes the cover-free sandwich and the deterministic non-adaptive lower and upper
query-complexity bounds for graph reconstruction with maximal independent set (MIS) queries from
Section 1 and Section 3 of Lukas Michel and Alex Scott, *Lower bounds for graph reconstruction
with maximal independent set queries* (`arXiv:2404.03472v1`,
`main.tex`), building on the generalized cover-free lower bounds in
`Papers.arxiv_2404_03472.CoverFreeLower` and the query-dual equivalence in
`Papers.arxiv_2404_03472.DeterministicSchemes`:

1. **Cover-free sandwich (`minMisQueries_le_coverFreeLength`, `coverFreeLength_le_minMisQueries`,
   `coverFreeLength_le_minMisQueries_and_le`)**: for every finite vertex type `V` with
   `3 ≤ Fintype.card V` and every maximum-degree bound `1 ≤ Δ`,
   $$t(n, 2, 2\Delta - 2) \le \mathrm{minMisQueries}(V, \Delta) \le t(n, 2, 2\Delta),$$
   paired with `minMisQueries_le_card_queries` connecting `minMisQueries` to arbitrary
   reconstructing non-adaptive strategies `MisNonAdaptiveStrategy`.
2. **Deterministic non-adaptive lower and upper bounds (`detNonAdaptive_lower_bound`,
   `detNonAdaptive_lower_bound_of_two_le`, `detNonAdaptive_upper_bound`)** and their direct
   strategy formulations (`detNonAdaptive_lower_bound_strategy`,
   `detNonAdaptive_lower_bound_strategy_of_two_le`, `detNonAdaptive_upper_bound_strategy`):
   matching $\Omega(\min\{n^2, \Delta^3 \log n / \log \max\{\Delta, 2\}\})$ lower bounds for
   $n \ge 3$, $\Delta \ge 1$ and $O(\Delta^3 \log n)$ upper bounds for $n \ge 2$, $\Delta \ge 1$,
   proved under standard Lean axioms.
3. **Concrete non-vacuity checks**: exact evaluation `minMisQueries_fin_three_one` ($= 3$) and
   joint instantiation `detNonAdaptive_bounds_fin_four` on `Fin 4` at `Δ = 1`.

## Main declarations

- `minMisQueries_le_card_queries`, `minMisQueries_le_coverFreeLength`,
  `coverFreeLength_le_minMisQueries`, `coverFreeLength_le_minMisQueries_and_le`.
- `detNonAdaptive_lower_bound`, `detNonAdaptive_lower_bound_of_two_le`,
  `detNonAdaptive_upper_bound`.
- `detNonAdaptive_lower_bound_strategy`, `detNonAdaptive_lower_bound_strategy_of_two_le`,
  `detNonAdaptive_upper_bound_strategy`.
- `minMisQueries_fin_three_one`, `detNonAdaptive_bounds_fin_four`.

## Source correspondence

From `main.tex` (`arXiv:2404.03472v1`):

- Section 1 & Section 3 (`\label{lem:detnonadboundscoverfree}`, L233–235, L386–394):
  `minMisQueries_le_coverFreeLength`, `coverFreeLength_le_minMisQueries`, and
  `coverFreeLength_le_minMisQueries_and_le`.
- Section 1 (`\label{thm:detnonadlowerbound}`, L218–225):
  `detNonAdaptive_lower_bound`, `detNonAdaptive_lower_bound_of_two_le`,
  `detNonAdaptive_lower_bound_strategy`, and `detNonAdaptive_lower_bound_strategy_of_two_le`.
- Section 1 (`\label{thm:detnonadupperbound}`, L212–216):
  `detNonAdaptive_upper_bound` and `detNonAdaptive_upper_bound_strategy`.

## Formalization Notes

In `\label{lem:detnonadboundscoverfree}`, the lower bound
$t(n, 2, 2\Delta - 2) \le \mathrm{minMisQueries}(V, \Delta)$ uses $|\mathcal{Q}^*| = n$
(injectivity of vertex slices $v \mapsto \mathcal{Q}_v$), which requires $3 \le n$: for $n = 2$
and $\Delta \ge 1$,
$\mathrm{minMisQueries}(\mathrm{Fin}\,2, \Delta) = 1 < 2 = t(2, 2, 2\Delta - 2)$. See
`Papers/arxiv_2404_03472/Errata.lean` for the formal counterexample.
-/

public section

namespace Papers.arxiv_2404_03472

open SimpleGraph

/-! ### 1. Minimal Query Complexity and Cover-Free Length -/

section CoverFreeSandwich

/-- Every deterministic non-adaptive strategy reconstructing all graphs on `V` of maximum degree
at most `Δ` makes at least `minMisQueries V Δ` queries. -/
theorem minMisQueries_le_card_queries {V : Type*} [Finite V] {S : MisNonAdaptiveStrategy V}
    {Δ : ℕ} (hS : S.ReconstructsWithin Δ) : minMisQueries V Δ ≤ S.queries.card := by
  obtain ⟨𝒬, hcard, h𝒬⟩ :=
    (exists_misNonAdaptiveStrategy_iff_exists_isMisQueryScheme Δ S.queries.card).mp
      ⟨S, le_rfl, hS⟩
  exact (minMisQueries_le h𝒬).trans hcard

/-- For every finite vertex type `V` and every degree bound `Δ`, the minimal deterministic
non-adaptive MIS query count is at most `Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ)`. -/
theorem minMisQueries_le_coverFreeLength (V : Type*) [Fintype V] (Δ : ℕ) :
    minMisQueries V Δ ≤ Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ) := by
  classical
  set n := Fintype.card V
  set t := Finset.coverFreeLength n 2 (2 * Δ)
  obtain ⟨ℛ, hℛcard, hℛcf⟩ := Finset.exists_isGenCoverFree_card_eq_coverFreeLength n 2 (2 * Δ)
  change ℛ.card = n at hℛcard
  have hcard_eq : Fintype.card V = Fintype.card ℛ := by simp [n, hℛcard]
  let e : V ≃ ℛ := Fintype.equivOfCardEq hcard_eq
  let q : Fin t → Finset V := fun x ↦ Finset.univ.filter fun v : V ↦ x ∈ (e v).1
  let 𝒬 : Finset (Finset V) := (Finset.univ : Finset (Fin t)).image q
  have h𝒬_card : 𝒬.card ≤ t := Finset.card_image_le.trans_eq (by simp)
  have h𝒬_scheme : IsMisQueryScheme Δ 𝒬 := by
    refine isMisQueryScheme_of_forall_memSlice fun u v huv W huW hvW hWcard ↦ ?_
    let 𝒜 : Finset (Finset (Fin t)) := {(e u).1, (e v).1}
    have heuv : (e u).1 ≠ (e v).1 := fun h ↦ huv (e.injective (Subtype.ext h))
    have h𝒜_mem : ∀ A ∈ 𝒜, A ∈ ℛ := fun A hA ↦ by
      rcases Finset.mem_insert.mp hA with rfl | hA'
      · exact (e u).2
      · rw [Finset.mem_singleton.mp hA']; exact (e v).2
    let ℬ : Finset (Finset (Fin t)) := W.image fun w ↦ (e w).1
    have hℬ_mem : ∀ B ∈ ℬ, B ∈ ℛ ∧ B ∉ 𝒜 := fun B hB ↦ by
      obtain ⟨w, hwW, rfl⟩ := Finset.mem_image.mp hB
      refine ⟨(e w).2, fun hBA ↦ ?_⟩
      rcases Finset.mem_insert.mp hBA with hwu | hBA'
      · exact huW (e.injective (Subtype.ext hwu) ▸ hwW)
      · exact hvW (e.injective (Subtype.ext (Finset.mem_singleton.mp hBA')) ▸ hwW)
    obtain ⟨x, hxA, hxB⟩ := hℛcf 𝒜 h𝒜_mem (Finset.card_pair heuv) ℬ hℬ_mem
      (Finset.card_image_le.trans hWcard)
    refine ⟨q x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ?_, ?_, fun w hwW hwq ↦ ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxA _ (Finset.mem_insert_self _ _)⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hxA _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
    · exact hxB _ (Finset.mem_image_of_mem _ hwW) (Finset.mem_filter.mp hwq).2
  exact (minMisQueries_le h𝒬_scheme).trans h𝒬_card

/-- For every finite vertex type `V` with `3 ≤ Fintype.card V` and every degree bound `1 ≤ Δ`,
`Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ - 2) ≤ minMisQueries V Δ`. -/
theorem coverFreeLength_le_minMisQueries {V : Type*} [Fintype V] {Δ : ℕ}
    (hV : 3 ≤ Fintype.card V) (hΔ : 1 ≤ Δ) :
    Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ - 2) ≤ minMisQueries V Δ := by
  classical
  obtain ⟨𝒬, h𝒬card, h𝒬⟩ := minMisQueries_spec V Δ
  have hcf := h𝒬.isGenCoverFree_queryDual hΔ
  have hdual_card := h𝒬.card_queryDual_eq hV hΔ
  have hsub : ∀ F ∈ queryDual 𝒬, F ⊆ 𝒬 := fun F hF ↦ by
    obtain ⟨v, rfl⟩ := mem_queryDual.mp hF
    exact Finset.memSlice_subset 𝒬 v
  have hle := Finset.coverFreeLength_le_card_ground (by omega : 0 < 2) hcf hsub
  rwa [hdual_card, h𝒬card] at hle

/-- Combined cover-free sandwich: for every finite vertex type `V` with `3 ≤ Fintype.card V` and
every degree bound `1 ≤ Δ`, `minMisQueries V Δ` lies between
`Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ - 2)` and
`Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ)`. -/
theorem coverFreeLength_le_minMisQueries_and_le (V : Type*) [Fintype V] (Δ : ℕ)
    (hV : 3 ≤ Fintype.card V) (hΔ : 1 ≤ Δ) :
    Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ - 2) ≤ minMisQueries V Δ ∧
      minMisQueries V Δ ≤ Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ) :=
  ⟨coverFreeLength_le_minMisQueries hV hΔ, minMisQueries_le_coverFreeLength V Δ⟩

end CoverFreeSandwich

/-! ### 2. Deterministic Non-Adaptive Lower and Upper Bounds -/

section AsymptoticBounds

/-- Deterministic non-adaptive MIS lower bound on minimal query complexity: there exists an
absolute constant `c > 0` such that for every finite vertex type `V` with `3 ≤ Fintype.card V` and
every degree bound `1 ≤ Δ`,
`c * min (n ^ 2) (Δ ^ 3 * Real.log n / Real.log (max Δ 2)) ≤ minMisQueries V Δ`. -/
theorem detNonAdaptive_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] (Δ : ℕ),
      3 ≤ Fintype.card V → 1 ≤ Δ →
      c * min ((Fintype.card V : ℝ) ^ 2)
          ((Δ : ℝ) ^ 3 * Real.log (Fintype.card V) / Real.log (max (Δ : ℝ) 2)) ≤
        minMisQueries V Δ := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_const_le_coverFreeLength (w := 2) (by omega)
  refine ⟨min (c₀ / 2) 1, lt_min (by positivity) zero_lt_one, fun V _ Δ hV hΔ ↦ ?_⟩
  set n : ℕ := Fintype.card V
  set c : ℝ := min (c₀ / 2) 1
  have hc_pos : 0 < c := lt_min (by positivity) zero_lt_one
  have hc_le1 : c ≤ 1 := min_le_right _ _
  have hc_le_half : c ≤ c₀ / 2 := min_le_left _ _
  have hlow : (Finset.coverFreeLength n 2 (2 * Δ - 2) : ℝ) ≤ minMisQueries V Δ := by
    exact_mod_cast coverFreeLength_le_minMisQueries hV hΔ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rcases Nat.eq_or_lt_of_le hΔ with rfl | hΔ2
  · rw [Nat.mul_one, Nat.sub_self] at hlow
    rw [show max ((1 : ℕ) : ℝ) 2 = 2 by norm_num]
    have hpow : (n : ℝ) ≤ (2 : ℝ) ^ Finset.coverFreeLength n 2 0 := by
      have h := Finset.two_mul_le_two_pow_coverFreeLength_two_zero (by omega : 2 ≤ n)
      exact_mod_cast (by omega : n ≤ 2 ^ Finset.coverFreeLength n 2 0)
    have hlog_le : Real.log n / Real.log 2 ≤ Finset.coverFreeLength n 2 0 := by
      refine (div_le_iff₀ (Real.log_pos one_lt_two)).mpr ?_
      exact (Real.log_le_log hn_pos hpow).trans_eq (Real.log_pow 2 _)
    have hmin_le : min ((n : ℝ) ^ 2)
        (((1 : ℕ) : ℝ) ^ 3 * Real.log n / Real.log 2) ≤ Real.log n / Real.log 2 := by
      simp only [Nat.cast_one, one_pow, one_mul]
      exact min_le_right _ _
    have hlog_nn : 0 ≤ Real.log n / Real.log 2 :=
      div_nonneg hlogn_pos.le (Real.log_pos one_lt_two).le
    calc
      c * min ((n : ℝ) ^ 2) (((1 : ℕ) : ℝ) ^ 3 * Real.log n / Real.log 2)
          ≤ 1 * (Real.log n / Real.log 2) := mul_le_mul hc_le1 hmin_le
            (le_min (sq_nonneg _) (by simpa using hlog_nn)) zero_le_one
      _ = Real.log n / Real.log 2 := one_mul _
      _ ≤ Finset.coverFreeLength n 2 0 := hlog_le
      _ ≤ minMisQueries V 1 := hlow
  · have hΔ_ge2_r : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ2
    rw [max_eq_left hΔ_ge2_r]
    have hlogΔ_pos : 0 < Real.log Δ := Real.log_pos (by linarith)
    by_cases hreg : 2 * Δ - 2 < n
    · set r : ℕ := 2 * Δ - 2
      have hr2 : 2 ≤ r := by omega
      have hΔ_le_r : Δ ≤ r := by omega
      have hr_le_sq : r ≤ Δ ^ 2 := by
        have h1 : r ≤ 2 * Δ := by omega
        have h2 : 2 * Δ ≤ Δ * Δ := Nat.mul_le_mul_right Δ hΔ2
        nlinarith [sq Δ]
      have hc₀_app := hc₀ n r (by omega) hreg
      rw [max_eq_left (by exact_mod_cast hr2 : (2 : ℝ) ≤ r)] at hc₀_app
      have hlogr_pos : 0 < Real.log r := Real.log_pos (by exact_mod_cast (by omega : 1 < r))
      have hlog_ratio : Real.log r ≤ 2 * Real.log Δ := by
        have h1 : Real.log r ≤ Real.log ((Δ : ℝ) ^ 2) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hr_le_sq)
        rwa [Real.log_pow, Nat.cast_ofNat] at h1
      have hr_pow : (Δ : ℝ) ^ 3 ≤ (r : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hΔ_le_r) 3
      have hbranch : (Δ : ℝ) ^ 3 * Real.log n / Real.log Δ ≤
          2 * ((r : ℝ) ^ 3 * Real.log n / Real.log r) := by
        calc
          (Δ : ℝ) ^ 3 * Real.log n / Real.log Δ
              = 2 * ((Δ : ℝ) ^ 3 * Real.log n / (2 * Real.log Δ)) := by ring
          _ ≤ 2 * ((r : ℝ) ^ 3 * Real.log n / Real.log r) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hr_pow hlogn_pos.le)
                hlogr_pos hlog_ratio
      have hmin_le : min ((n : ℝ) ^ 2) ((Δ : ℝ) ^ 3 * Real.log n / Real.log Δ) ≤
          2 * min ((n : ℝ) ^ 2) ((r : ℝ) ^ 3 * Real.log n / Real.log r) := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact min_le_min (by nlinarith [sq_nonneg (n : ℝ)]) hbranch
      calc
        c * min ((n : ℝ) ^ 2) ((Δ : ℝ) ^ 3 * Real.log n / Real.log Δ)
            ≤ (c₀ / 2) * (2 * min ((n : ℝ) ^ 2) ((r : ℝ) ^ 3 * Real.log n / Real.log r)) :=
              mul_le_mul hc_le_half hmin_le
                (le_min (sq_nonneg _) (by positivity)) (by positivity)
        _ = c₀ * min ((n : ℝ) ^ 2) ((r : ℝ) ^ 3 * Real.log n / Real.log r) := by ring
        _ ≤ Finset.coverFreeLength n 2 r := hc₀_app
        _ ≤ minMisQueries V Δ := hlow
    · set r : ℕ := n - 1
      have hr2 : 2 ≤ r := by omega
      have hmono : Finset.coverFreeLength n 2 r ≤ Finset.coverFreeLength n 2 (2 * Δ - 2) :=
        Finset.coverFreeLength_mono_right (by omega)
      have hc₀_app := hc₀ n r (by omega) (by omega)
      rw [max_eq_left (by exact_mod_cast hr2 : (2 : ℝ) ≤ r)] at hc₀_app
      have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr2
      have hlogr_pos : 0 < Real.log r := Real.log_pos (by linarith)
      have hlogr_le_n : Real.log r ≤ Real.log n :=
        Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le n 1)
      have hn_eq_r1 : (n : ℝ) = (r : ℝ) + 1 := by
        exact_mod_cast (by omega : n = r + 1)
      have hn_sq_le : (n : ℝ) ^ 2 ≤ 2 * (r : ℝ) ^ 3 := by
        rw [hn_eq_r1]
        nlinarith [sq_nonneg (r : ℝ)]
      have hbranch : (n : ℝ) ^ 2 ≤ 2 * ((r : ℝ) ^ 3 * Real.log n / Real.log r) := by
        have hratio : 1 ≤ Real.log n / Real.log r := (one_le_div hlogr_pos).mpr hlogr_le_n
        calc
          (n : ℝ) ^ 2 ≤ 2 * ((r : ℝ) ^ 3 * 1) := by linarith
          _ ≤ 2 * ((r : ℝ) ^ 3 * (Real.log n / Real.log r)) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (by positivity))
                (by norm_num)
          _ = 2 * ((r : ℝ) ^ 3 * Real.log n / Real.log r) := by ring
      have hmin_le : min ((n : ℝ) ^ 2) ((Δ : ℝ) ^ 3 * Real.log n / Real.log Δ) ≤
          2 * min ((n : ℝ) ^ 2) ((r : ℝ) ^ 3 * Real.log n / Real.log r) := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact le_min ((min_le_left _ _).trans (by linarith [sq_nonneg (n : ℝ)]))
          ((min_le_left _ _).trans hbranch)
      calc
        c * min ((n : ℝ) ^ 2) ((Δ : ℝ) ^ 3 * Real.log n / Real.log Δ)
            ≤ (c₀ / 2) * (2 * min ((n : ℝ) ^ 2) ((r : ℝ) ^ 3 * Real.log n / Real.log r)) :=
              mul_le_mul hc_le_half hmin_le
                (le_min (sq_nonneg _) (by positivity)) (by positivity)
        _ = c₀ * min ((n : ℝ) ^ 2) ((r : ℝ) ^ 3 * Real.log n / Real.log r) := by ring
        _ ≤ Finset.coverFreeLength n 2 r := hc₀_app
        _ ≤ Finset.coverFreeLength n 2 (2 * Δ - 2) := by exact_mod_cast hmono
        _ ≤ minMisQueries V Δ := hlow

/-- Deterministic non-adaptive MIS lower bound on `minMisQueries V Δ` in the `2 ≤ Δ` regime, using
`Real.log Δ` directly in the denominator. -/
theorem detNonAdaptive_lower_bound_of_two_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] (Δ : ℕ),
      3 ≤ Fintype.card V → 2 ≤ Δ →
      c * min ((Fintype.card V : ℝ) ^ 2)
          ((Δ : ℝ) ^ 3 * Real.log (Fintype.card V) / Real.log Δ) ≤
        minMisQueries V Δ := by
  obtain ⟨c, hc, hbound⟩ := detNonAdaptive_lower_bound
  refine ⟨c, hc, fun V _ Δ hV hΔ ↦ ?_⟩
  have h := hbound V Δ hV (by omega)
  rwa [max_eq_left (by exact_mod_cast hΔ : (2 : ℝ) ≤ Δ)] at h

/-- Deterministic non-adaptive MIS upper bound on `minMisQueries V Δ`: there exists an absolute
constant `C > 0` such that for every finite vertex type `V` with `2 ≤ Fintype.card V` and every
degree bound `1 ≤ Δ`,
`(minMisQueries V Δ : ℝ) ≤ C * ((Δ : ℝ) ^ 3 * Real.log (Fintype.card V))`. -/
theorem detNonAdaptive_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type*) [Fintype V] (Δ : ℕ),
      2 ≤ Fintype.card V → 1 ≤ Δ →
      (minMisQueries V Δ : ℝ) ≤ C * ((Δ : ℝ) ^ 3 * Real.log (Fintype.card V)) := by
  refine ⟨672, by norm_num, fun V _ Δ hV hΔ ↦ ?_⟩
  have h1 : (minMisQueries V Δ : ℝ) ≤ Finset.coverFreeLength (Fintype.card V) 2 (2 * Δ) := by
    exact_mod_cast minMisQueries_le_coverFreeLength V Δ
  have h2 := PaperLib.Finset.coverFreeLength_two_le
    (n := Fintype.card V) (r := 2 * Δ) hV (by omega)
  refine h1.trans (h2.trans_eq ?_)
  push_cast
  ring

/-- Strategy-level deterministic non-adaptive MIS lower bound: there exists an absolute constant
`c > 0` such that every non-adaptive strategy `S : MisNonAdaptiveStrategy V` reconstructing all
graphs of maximum degree at most `Δ` on a vertex type `V` with `3 ≤ Fintype.card V` and `1 ≤ Δ`
satisfies `c * min (n ^ 2) (Δ ^ 3 * Real.log n / Real.log (max Δ 2)) ≤ S.queries.card`. -/
theorem detNonAdaptive_lower_bound_strategy :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] (Δ : ℕ) (S : MisNonAdaptiveStrategy V),
      3 ≤ Fintype.card V → 1 ≤ Δ → S.ReconstructsWithin Δ →
      c * min ((Fintype.card V : ℝ) ^ 2)
          ((Δ : ℝ) ^ 3 * Real.log (Fintype.card V) / Real.log (max (Δ : ℝ) 2)) ≤
        S.queries.card := by
  obtain ⟨c, hc, hbound⟩ := detNonAdaptive_lower_bound
  refine ⟨c, hc, fun V _ Δ S hV hΔ hS ↦ (hbound V Δ hV hΔ).trans ?_⟩
  exact_mod_cast minMisQueries_le_card_queries hS

/-- Strategy-level deterministic non-adaptive MIS lower bound in the `2 ≤ Δ` regime, with
`Real.log Δ` in the denominator. -/
theorem detNonAdaptive_lower_bound_strategy_of_two_le :
    ∃ c : ℝ, 0 < c ∧ ∀ (V : Type*) [Fintype V] (Δ : ℕ) (S : MisNonAdaptiveStrategy V),
      3 ≤ Fintype.card V → 2 ≤ Δ → S.ReconstructsWithin Δ →
      c * min ((Fintype.card V : ℝ) ^ 2)
          ((Δ : ℝ) ^ 3 * Real.log (Fintype.card V) / Real.log Δ) ≤
        S.queries.card := by
  obtain ⟨c, hc, hbound⟩ := detNonAdaptive_lower_bound_of_two_le
  refine ⟨c, hc, fun V _ Δ S hV hΔ hS ↦ (hbound V Δ hV hΔ).trans ?_⟩
  exact_mod_cast minMisQueries_le_card_queries hS

/-- Strategy-level deterministic non-adaptive MIS upper bound: there exists an absolute constant
`C > 0` such that for every finite vertex type `V` with `2 ≤ Fintype.card V` and every degree
bound `1 ≤ Δ`, there exists a reconstructing non-adaptive strategy `S : MisNonAdaptiveStrategy V`
making at most `C * (Δ ^ 3 * Real.log (Fintype.card V))` queries. -/
theorem detNonAdaptive_upper_bound_strategy :
    ∃ C : ℝ, 0 < C ∧ ∀ (V : Type*) [Fintype V] (Δ : ℕ),
      2 ≤ Fintype.card V → 1 ≤ Δ →
      ∃ S : MisNonAdaptiveStrategy V,
        (S.queries.card : ℝ) ≤ C * ((Δ : ℝ) ^ 3 * Real.log (Fintype.card V)) ∧
          S.ReconstructsWithin Δ := by
  obtain ⟨C, hC, hbound⟩ := detNonAdaptive_upper_bound
  refine ⟨C, hC, fun V _ Δ hV hΔ ↦ ?_⟩
  obtain ⟨𝒬, h𝒬card, h𝒬⟩ := minMisQueries_spec V Δ
  obtain ⟨S, hScard, hS⟩ :=
    (exists_misNonAdaptiveStrategy_iff_exists_isMisQueryScheme (V := V) Δ
      (minMisQueries V Δ)).mpr ⟨𝒬, h𝒬card.le, h𝒬⟩
  refine ⟨S, ?_, hS⟩
  exact (Nat.cast_le.mpr hScard).trans (hbound V Δ hV hΔ)

end AsymptoticBounds

/-! ### 3. Concrete Non-Vacuity Checks on `Fin 3` and `Fin 4` -/

section ConcreteChecks

/-- Exact non-adaptive query complexity on `Fin 3` with degree bound `1`:
`minMisQueries (Fin 3) 1 = 3`. -/
theorem minMisQueries_fin_three_one : minMisQueries (Fin 3) 1 = 3 := by
  refine le_antisymm ?_ ?_
  · have h := minMisQueries_le_choose_two (Fin 3) 1
    simpa using h
  · have h1 : Finset.coverFreeLength 3 2 0 ≤ minMisQueries (Fin 3) 1 := by
      simpa using coverFreeLength_le_minMisQueries (V := Fin 3) (Δ := 1) (by decide) le_rfl
    have h2 : 2 * 3 ≤ 2 ^ Finset.coverFreeLength 3 2 0 :=
      Finset.two_mul_le_two_pow_coverFreeLength_two_zero (by decide)
    by_contra hlt
    have hle2 : Finset.coverFreeLength 3 2 0 ≤ 2 := by omega
    have hpow : 2 ^ Finset.coverFreeLength 3 2 0 ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by omega) hle2
    omega

/-- Joint non-vacuity check on `Fin 4` at `Δ = 1`: verifies the sandwich
`coverFreeLength 4 2 0 ≤ minMisQueries (Fin 4) 1 ≤ coverFreeLength 4 2 2`, the concrete range
`3 ≤ minMisQueries (Fin 4) 1 ≤ 6`, dual-slice injectivity on `powersetCard 2`, and
`(2, 0)`-cover-freeness of the dual family. -/
theorem detNonAdaptive_bounds_fin_four :
    (Finset.coverFreeLength 4 2 0 ≤ minMisQueries (Fin 4) 1 ∧
        minMisQueries (Fin 4) 1 ≤ Finset.coverFreeLength 4 2 2) ∧
      (3 ≤ minMisQueries (Fin 4) 1 ∧ minMisQueries (Fin 4) 1 ≤ 6) ∧
      (queryDual ((Finset.univ : Finset (Fin 4)).powersetCard 2)).card = 4 ∧
      (queryDual ((Finset.univ : Finset (Fin 4)).powersetCard 2)).IsGenCoverFree 2 0 := by
  have hsand := coverFreeLength_le_minMisQueries_and_le (Fin 4) 1 (by decide) le_rfl
  simp only [Fintype.card_fin, Nat.mul_one, Nat.sub_self] at hsand
  have h2pow : 2 * 4 ≤ 2 ^ Finset.coverFreeLength 4 2 0 :=
    Finset.two_mul_le_two_pow_coverFreeLength_two_zero (by decide)
  have h3le : 3 ≤ minMisQueries (Fin 4) 1 := by
    by_contra hlt
    have hle2 : Finset.coverFreeLength 4 2 0 ≤ 2 := by omega
    have hpow : 2 ^ Finset.coverFreeLength 4 2 0 ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by omega) hle2
    omega
  have hle6 : minMisQueries (Fin 4) 1 ≤ 6 := by
    have h := minMisQueries_le_choose_two (Fin 4) 1
    simpa [Nat.choose] using h
  have hscheme : IsMisQueryScheme 1 ((Finset.univ : Finset (Fin 4)).powersetCard 2) :=
    exists_isMisQueryScheme_powersetCard_two 1
  have hdual_card : (queryDual ((Finset.univ : Finset (Fin 4)).powersetCard 2)).card = 4 := by
    simpa using hscheme.card_queryDual_eq (by decide) le_rfl
  have hdual_cf :
      (queryDual ((Finset.univ : Finset (Fin 4)).powersetCard 2)).IsGenCoverFree 2 0 :=
    hscheme.isGenCoverFree_queryDual le_rfl
  exact ⟨hsand, ⟨h3le, hle6⟩, hdual_card, hdual_cf⟩

end ConcreteChecks

end Papers.arxiv_2404_03472
