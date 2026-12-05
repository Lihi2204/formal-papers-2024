module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matías Azócar Carvajal, Giovanne Santos,
   Mathias Schacht, "Canonical Ramsey numbers for partite hypergraphs", arXiv:2411.16218,
   https://arxiv.org/abs/2411.16218. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16218.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Tactic.Positivity

/-!
# Extremal Bounds for Partite Hypergraphs

Real binomial coefficients, convexity and Jensen's inequality for $\binom{x}{t}$, the binomial
lower bound (2.3), and Proposition 2.1 (an unbalanced partite extension of Erdős's Kővári–Sós–Turán
theorem for hypergraphs) formalized in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2411_16218.realChoose`: the real binomial coefficient
  $\binom{x}{t} = x(x-1)\cdots(x-t+1)/t!$ (`realChoose_def`, `realChoose_zero`,
  `realChoose_natCast`, `realChoose_eq_zero_of_lt`, `realChoose_pos_of_gt`,
  `realChoose_nonneg_of_le`, `realChoose_mono`).
- `Papers.arxiv_2411_16218.convexOn_realChoose_Ici`,
  `Papers.arxiv_2411_16218.mul_realChoose_div_le_sum_choose`: convexity of $\binom{x}{t}$ on
  $[t-1, \infty)$ and Jensen's inequality for natural-number binomial coefficients.
- `Papers.arxiv_2411_16218.realChoose_gt_of_two_mul_le`: inequality (2.3) showing
  $(d/2)^t \binom{n}{t} < \binom{dn}{t}$ when $d > 0$, $t \ge 1$, and $dn \ge 2t$.
- `Papers.arxiv_2411_16218.PartiteHypergraph.card_copySet_gt_of_density`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.copySet_nonempty_of_density`,
  `Papers.arxiv_2411_16218.PartiteHypergraph.copySet_nonempty_of_density_const`:
  Proposition 2.1 and its copy-existence corollaries.

## Source correspondence

Corresponds to Section 2.1 of
`canonical-partite.tex` (lines 440–547):
- Equation (2.3) (`\label{eq:binom}`, lines 460–464): `realChoose_gt_of_two_mul_le`.
- Proposition 2.1 (`\label{prop:unbE64}`, equations `\label{eq:aE64}` and `\label{eq:cE64}`,
  lines 445–547): `PartiteHypergraph.card_copySet_gt_of_density`,
  `PartiteHypergraph.copySet_nonempty_of_density`,
  `PartiteHypergraph.copySet_nonempty_of_density_const`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2411_16218

/-! ### 1. Real Binomial Coefficients, Convexity, and Jensen's Inequality -/

/-- The real binomial coefficient $\binom{x}{t} = x(x - 1)\cdots(x - t + 1) / t!$. -/
noncomputable def realChoose (x : ℝ) (t : ℕ) : ℝ :=
  (descPochhammer ℝ t).eval x / (t.factorial : ℝ)

/-- Definitional unfolding of `realChoose`. -/
lemma realChoose_def (x : ℝ) (t : ℕ) :
    realChoose x t = (descPochhammer ℝ t).eval x / (t.factorial : ℝ) := by rfl

/-- Product representation `realChoose x t = (∏ i ∈ Finset.range t, (x - i)) / t!`. -/
private theorem realChoose_eq_prod_div (x : ℝ) (t : ℕ) :
    realChoose x t = (∏ i ∈ Finset.range t, (x - i)) / (t.factorial : ℝ) := by
  rw [realChoose_def, descPochhammer_eval_eq_prod_range]

/-- $\binom{x}{0} = 1$ for every `x : ℝ`. -/
@[simp] theorem realChoose_zero (x : ℝ) : realChoose x 0 = 1 := by
  rw [realChoose_def, descPochhammer_zero, Polynomial.eval_one, Nat.factorial_zero,
    Nat.cast_one, div_one]

/-- On natural numbers `n : ℕ`, `realChoose (n : ℝ) t` agrees with `(n.choose t : ℝ)`. -/
@[simp] theorem realChoose_natCast (n t : ℕ) : realChoose (n : ℝ) t = (n.choose t : ℝ) := by
  rw [realChoose_def, Nat.cast_choose_eq_descPochhammer_div]

/-- For `n < t`, `realChoose (n : ℝ) t = 0`. -/
theorem realChoose_eq_zero_of_lt {n t : ℕ} (h : n < t) : realChoose (n : ℝ) t = 0 := by
  rw [realChoose_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero]

/-- `realChoose x t` is strictly positive for `x > t - 1`. -/
theorem realChoose_pos_of_gt {x : ℝ} {t : ℕ} (hx : (t : ℝ) - 1 < x) : 0 < realChoose x t := by
  rw [realChoose_def]
  exact div_pos (descPochhammer_pos hx) (Nat.cast_pos.mpr (Nat.factorial_pos t))

/-- `realChoose x t` is nonnegative for `x ≥ t - 1`. -/
theorem realChoose_nonneg_of_le {x : ℝ} {t : ℕ} (hx : (t : ℝ) - 1 ≤ x) : 0 ≤ realChoose x t := by
  rw [realChoose_def]
  exact div_nonneg (descPochhammer_nonneg hx) (Nat.cast_nonneg _)

/-- `realChoose · t` is monotone on `[t - 1, ∞)`. -/
theorem realChoose_mono (t : ℕ) :
    MonotoneOn (fun x ↦ realChoose x t) (Set.Ici ((t : ℝ) - 1)) := by
  intro a ha b hb hab
  dsimp only
  rw [realChoose_def, realChoose_def]
  exact div_le_div_of_nonneg_right (monotoneOn_descPochhammer_eval t ha hb hab)
    (Nat.cast_nonneg _)

/-- `realChoose ((t : ℝ) - 1) t = 0` whenever `1 ≤ t`. -/
private theorem realChoose_sub_one_self {t : ℕ} (ht : 1 ≤ t) :
    realChoose ((t : ℝ) - 1) t = 0 := by
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
    rw [Nat.cast_sub ht, Nat.cast_one]
  rw [← hcast]
  exact realChoose_eq_zero_of_lt (Nat.sub_lt ht Nat.one_pos)

/-- Convexity of `(descPochhammer ℝ k).eval` on `Set.Ici ((t : ℝ) - 1)` for `k ≤ t`. -/
private theorem convexOn_descPochhammer_Ici {k t : ℕ} (hk : k ≤ t) :
    ConvexOn ℝ (Set.Ici ((t : ℝ) - 1)) (fun x ↦ (descPochhammer ℝ k).eval x) := by
  induction k with
  | zero =>
    simpa [descPochhammer_zero] using
      (convexOn_const (1 : ℝ) (convex_Ici ((t : ℝ) - 1)) : ConvexOn ℝ _ (fun _ : ℝ ↦ (1 : ℝ)))
  | succ k ih =>
    have hk_le : k ≤ t := Nat.le_of_succ_le hk
    have hprev := ih hk_le
    let s : Set ℝ := Set.Ici ((t : ℝ) - 1)
    have hs : Convex ℝ s := convex_Ici _
    have hlin : ConvexOn ℝ s (fun x ↦ x - (k : ℝ)) := by
      refine ⟨hs, fun x _ y _ a b _ _ hab ↦ ?_⟩
      simp only [smul_eq_mul]
      nlinarith
    have hmono_k : MonotoneOn (fun x ↦ (descPochhammer ℝ k).eval x) s :=
      (monotoneOn_descPochhammer_eval k).mono fun x hx ↦
        le_trans (sub_le_sub_right (by exact_mod_cast hk_le) 1) hx
    have hmono_lin : MonotoneOn (fun x ↦ x - (k : ℝ)) s :=
      fun _ _ _ _ hab ↦ sub_le_sub_right hab _
    have hnonneg_k : ∀ ⦃x⦄, x ∈ s → 0 ≤ (descPochhammer ℝ k).eval x := fun x hx ↦
      descPochhammer_nonneg (le_trans (sub_le_sub_right (by exact_mod_cast hk_le) 1) hx)
    have hnonneg_lin : ∀ ⦃x⦄, x ∈ s → 0 ≤ x - (k : ℝ) := fun x hx ↦ by
      have hkt : (k : ℝ) ≤ (t : ℝ) - 1 := by
        have : (k : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hk
        linarith
      exact sub_nonneg.mpr (hkt.trans hx)
    have hmul := hprev.mul hlin hnonneg_k hnonneg_lin (hmono_k.monovaryOn hmono_lin)
    refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simpa [descPochhammer_succ_eval, smul_eq_mul] using hmul.2 hx hy ha hb hab

/-- `realChoose · t` is convex on `[t - 1, ∞)`. -/
theorem convexOn_realChoose_Ici (t : ℕ) :
    ConvexOn ℝ (Set.Ici ((t : ℝ) - 1)) (fun x ↦ realChoose x t) := by
  have h := (convexOn_descPochhammer_Ici (le_refl t)).smul
    (inv_nonneg.mpr (Nat.cast_nonneg t.factorial))
  refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h2 := h.2 hx hy ha hb hab
  simpa [realChoose_def, smul_eq_mul, div_eq_inv_mul] using h2

/-- Global convex extension of `realChoose · t` obtained by truncating to `0` below `t - 1`. -/
private noncomputable def truncRealChoose (t : ℕ) (x : ℝ) : ℝ :=
  if x < (t : ℝ) - 1 then 0 else realChoose x t

/-- On natural numbers `n : ℕ`, `truncRealChoose t (n : ℝ)` agrees with `(n.choose t : ℝ)`. -/
private theorem truncRealChoose_natCast (t n : ℕ) :
    truncRealChoose t (n : ℝ) = (n.choose t : ℝ) := by
  dsimp only [truncRealChoose]
  split_ifs with h
  · have hnt : n < t := by
      have : (n : ℝ) < (t : ℝ) := by linarith
      exact_mod_cast this
    rw [Nat.choose_eq_zero_of_lt hnt, Nat.cast_zero]
  · rw [realChoose_natCast]

private theorem truncRealChoose_nonneg {t : ℕ} (x : ℝ) : 0 ≤ truncRealChoose t x := by
  dsimp only [truncRealChoose]
  split_ifs with h
  · exact le_rfl
  · exact realChoose_nonneg_of_le (not_lt.mp h)

private lemma truncRealChoose_of_lt {t : ℕ} {x : ℝ} (h : x < (t : ℝ) - 1) :
    truncRealChoose t x = 0 := by
  dsimp only [truncRealChoose]
  split_ifs
  rfl

private lemma truncRealChoose_of_le {t : ℕ} {x : ℝ} (h : (t : ℝ) - 1 ≤ x) :
    truncRealChoose t x = realChoose x t := by
  dsimp only [truncRealChoose]
  split_ifs with hlt
  · exact absurd hlt (not_lt.mpr h)
  · rfl

/-- For `1 ≤ t`, `truncRealChoose t` is convex on all of `ℝ`. -/
private theorem convexOn_truncRealChoose {t : ℕ} (ht : 1 ≤ t) :
    ConvexOn ℝ Set.univ (truncRealChoose t) := by
  let c : ℝ := (t : ℝ) - 1
  have hc0 : realChoose c t = 0 := realChoose_sub_one_self ht
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases hxy : a * x + b * y < c
  · rw [truncRealChoose_of_lt hxy]
    exact add_nonneg (mul_nonneg ha (truncRealChoose_nonneg x))
      (mul_nonneg hb (truncRealChoose_nonneg y))
  · have hxy_le : c ≤ a * x + b * y := not_lt.mp hxy
    rw [truncRealChoose_of_le hxy_le]
    by_cases hx : x < c
    · by_cases hy : y < c
      · exfalso
        have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
        have hlt : a * x + b * y < a * c + b * c := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith
            subst hb1
            simpa using hy
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha_pos) h2
        have hac : a * c + b * c = c := by linear_combination c * hab
        linarith
      · have hy_ge : c ≤ y := not_lt.mp hy
        have hle : a * x + b * y ≤ a * c + b * y := by gcongr
        have hac_ge : c ≤ a * c + b * y := hxy_le.trans hle
        have hmono := realChoose_mono t hxy_le hac_ge hle
        have hconv := (convexOn_realChoose_Ici t).2 (le_refl c) hy_ge ha hb hab
        simp only [smul_eq_mul] at hconv
        calc realChoose (a * x + b * y) t
            ≤ realChoose (a * c + b * y) t := hmono
          _ ≤ a * realChoose c t + b * realChoose y t := hconv
          _ = a * truncRealChoose t x + b * truncRealChoose t y := by
            rw [truncRealChoose_of_lt hx, truncRealChoose_of_le hy_ge, hc0]
    · by_cases hy : y < c
      · have hx_ge : c ≤ x := not_lt.mp hx
        have hle : a * x + b * y ≤ a * x + b * c := by gcongr
        have hbc_ge : c ≤ a * x + b * c := hxy_le.trans hle
        have hmono := realChoose_mono t hxy_le hbc_ge hle
        have hconv := (convexOn_realChoose_Ici t).2 hx_ge (le_refl c) ha hb hab
        simp only [smul_eq_mul] at hconv
        calc realChoose (a * x + b * y) t
            ≤ realChoose (a * x + b * c) t := hmono
          _ ≤ a * realChoose x t + b * realChoose c t := hconv
          _ = a * truncRealChoose t x + b * truncRealChoose t y := by
            rw [truncRealChoose_of_le hx_ge, truncRealChoose_of_lt hy, hc0]
      · have hx_ge : c ≤ x := not_lt.mp hx
        have hy_ge : c ≤ y := not_lt.mp hy
        have hconv := (convexOn_realChoose_Ici t).2 hx_ge hy_ge ha hb hab
        simp only [smul_eq_mul] at hconv
        calc realChoose (a * x + b * y) t
            ≤ a * realChoose x t + b * realChoose y t := hconv
          _ = a * truncRealChoose t x + b * truncRealChoose t y := by
            rw [truncRealChoose_of_le hx_ge, truncRealChoose_of_le hy_ge]

/-- Jensen's inequality for natural-number binomial coefficients: if `s` is nonempty and the
average of `f` on `s` is at least `t - 1` (with `1 ≤ t`), then
`#s * realChoose ((∑ i ∈ s, f i) / #s) t ≤ ∑ i ∈ s, (f i).choose t`. -/
theorem mul_realChoose_div_le_sum_choose {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℕ) {t : ℕ} (ht : 1 ≤ t)
    (havg : (t : ℝ) - 1 ≤ (∑ i ∈ s, (f i : ℝ)) / (#s : ℝ)) :
    (#s : ℝ) * realChoose ((∑ i ∈ s, (f i : ℝ)) / (#s : ℝ)) t ≤
      ∑ i ∈ s, ((f i).choose t : ℝ) := by
  have hs_pos : (0 : ℝ) < (#s : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hs_ne : (#s : ℝ) ≠ 0 := hs_pos.ne'
  have hjensen := (convexOn_truncRealChoose ht).map_sum_le
    (t := s) (w := fun _ ↦ (#s : ℝ)⁻¹) (p := fun i ↦ (f i : ℝ))
    (fun _ _ ↦ inv_nonneg.mpr hs_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hs_ne])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum, truncRealChoose_natCast] at hjensen
  rw [inv_mul_eq_div, truncRealChoose, ite_eq_right_iff.mpr fun hlt ↦ absurd havg (not_le.mpr hlt)]
    at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen hs_pos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul

/-! ### 2. Real Binomial Lower Bound -/

/-- Binomial lower bound: for `d > 0`, `1 ≤ t`, and `d * n ≥ 2 * t`,
`(d / 2) ^ t * n.choose t < realChoose (d * n) t`. -/
theorem realChoose_gt_of_two_mul_le {d : ℝ} {n t : ℕ} (hd : 0 < d) (ht : 1 ≤ t)
    (hdn : (2 * t : ℝ) ≤ d * n) :
    (d / 2) ^ t * (n.choose t : ℝ) < realChoose (d * n) t := by
  by_cases hnt : n < t
  · rw [Nat.choose_eq_zero_of_lt hnt, Nat.cast_zero, mul_zero]
    refine realChoose_pos_of_gt ?_
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  · have htn : t ≤ n := not_lt.mp hnt
    rw [← realChoose_natCast n t, realChoose_eq_prod_div, realChoose_eq_prod_div]
    rw [mul_div_assoc', div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.factorial_pos t))]
    have hpow : (d / 2) ^ t = ∏ _i ∈ Finset.range t, (d / 2) := by
      rw [Finset.prod_const, Finset.card_range]
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_lt_prod_of_nonempty₀ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      ⟨0, Finset.mem_range.mpr ht⟩
    · have hi_lt : (i : ℝ) < (n : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hi).trans_le htn
      exact mul_pos (half_pos hd) (sub_pos.mpr hi_lt)
    · have hi_lt : (i : ℝ) < (t : ℝ) := by exact_mod_cast Finset.mem_range.mp hi
      have hdi : 0 ≤ d * (i : ℝ) / 2 := by positivity
      linarith

/-! ### 3. Proposition 2.1: Unbalanced Partite Extremal Bound -/

namespace PartiteHypergraph

/-- From the partite density hypothesis (`ha`) with `1 ≤ k` and `1 ≤ t i`, we obtain
`0 < H.density`. -/
private theorem density_pos_of_bound {k : ℕ} {α : Fin k → Type*}
    {V : ∀ i : Fin k, Finset (α i)} (hk : 1 ≤ k) (H : PartiteHypergraph k V)
    {t : Fin k → ℕ} (ht : ∀ i : Fin k, 1 ≤ t i)
    (ha : ∀ i : Fin k, (H.density / (4 : ℝ) ^ (k - 1)) ^ (∏ j ∈ Finset.Iio i, t j) *
      (#(V i) : ℝ) ≥ (2 * t i : ℝ)) :
    0 < H.density := by
  let i0 : Fin k := ⟨0, hk⟩
  have h0 := ha i0
  have hIio : Finset.Iio i0 = ∅ := by
    ext j
    simp [i0, Fin.lt_def]
  rw [hIio, Finset.prod_empty, pow_one] at h0
  have ht0 : (2 : ℝ) ≤ (2 * t i0 : ℝ) := by
    have : (1 : ℝ) ≤ (t i0 : ℝ) := by exact_mod_cast ht i0
    linarith
  have hpos : 0 < (H.density / (4 : ℝ) ^ (k - 1)) * (#(V i0) : ℝ) := by linarith
  have hd_nonneg : 0 ≤ H.density := H.density_nonneg
  by_contra hle
  have hd0 : H.density = 0 := le_antisymm (not_lt.mp hle) hd_nonneg
  simp [hd0] at hpos

/-- From the partite density hypothesis (`ha`), every part size satisfies `2 * t i ≤ #(V i)`
(and hence `t i ≤ #(V i)`). -/
private theorem two_mul_le_card_of_bound {k : ℕ} {α : Fin k → Type*}
    {V : ∀ i : Fin k, Finset (α i)} (H : PartiteHypergraph k V)
    {t : Fin k → ℕ}
    (ha : ∀ i : Fin k, (H.density / (4 : ℝ) ^ (k - 1)) ^ (∏ j ∈ Finset.Iio i, t j) *
      (#(V i) : ℝ) ≥ (2 * t i : ℝ)) (i : Fin k) :
    2 * t i ≤ #(V i) := by
  have hd_le : H.density / (4 : ℝ) ^ (k - 1) ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact H.density_le_one.trans (one_le_pow₀ (by norm_num))
  have hd_nonneg : 0 ≤ H.density / (4 : ℝ) ^ (k - 1) :=
    div_nonneg H.density_nonneg (by positivity)
  have hpow_le : (H.density / (4 : ℝ) ^ (k - 1)) ^ (∏ j ∈ Finset.Iio i, t j) ≤ 1 :=
    pow_le_one₀ hd_nonneg hd_le
  have hcast : (2 * t i : ℝ) ≤ (#(V i) : ℝ) := by
    calc (2 * t i : ℝ)
        ≤ (H.density / (4 : ℝ) ^ (k - 1)) ^ (∏ j ∈ Finset.Iio i, t j) * (#(V i) : ℝ) := ha i
      _ ≤ 1 * (#(V i) : ℝ) := mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)
      _ = (#(V i) : ℝ) := one_mul _
  exact_mod_cast hcast

/-- Base case `k = 1` of `#(H.copySet t)`: for a `1`-partite `1`-uniform hypergraph,
`#(H.copySet t) = (#H.edges).choose (t 0)`. -/
private theorem card_copySet_fin_one {α : Fin 1 → Type*} [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin 1, Finset (α i)} (H : PartiteHypergraph 1 V) (t : Fin 1 → ℕ) :
    #(H.copySet t) = (#H.edges).choose (t 0) := by
  let E₀ : Finset (α 0) := H.edges.image fun e ↦ e 0
  have hinj_eval : Function.Injective (fun e : ∀ i : Fin 1, α i ↦ e 0) := by
    intro e₁ e₂ h
    funext i
    obtain rfl := Fin.eq_zero i
    exact h
  have hcard_E₀ : #E₀ = #H.edges := Finset.card_image_of_injective H.edges hinj_eval
  rw [← hcard_E₀, ← Finset.card_powersetCard (t 0) E₀]
  refine Finset.card_nbij (fun U ↦ U 0) ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_coe, H.mem_copySet_iff] at hU
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun x hx ↦ ?_, hU.2.1 0⟩
    refine Finset.mem_image.mpr ⟨fun i ↦ (Fin.eq_zero i) ▸ x, hU.2.2 _ fun i ↦ ?_, rfl⟩
    obtain rfl := Fin.eq_zero i
    exact hx
  · intro U₁ _ U₂ _ h
    funext i
    obtain rfl := Fin.eq_zero i
    exact h
  · intro U₀ hU₀
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hU₀
    refine ⟨fun i ↦ (Fin.eq_zero i) ▸ U₀, ?_, rfl⟩
    rw [Finset.mem_coe, H.mem_copySet_iff]
    refine ⟨fun i x hx ↦ ?_, fun i ↦ ?_, fun e he ↦ ?_⟩
    · obtain rfl := Fin.eq_zero i
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp (hU₀.1 hx)
      exact H.edges_subset he 0
    · obtain rfl := Fin.eq_zero i
      exact hU₀.2
    · obtain ⟨e', he', he'0⟩ := Finset.mem_image.mp (hU₀.1 (he 0))
      have heeq : e = e' := hinj_eval he'0.symm
      exact heeq ▸ he'

/-- Induction helper for the unbalanced partite copy-counting bound indexed by `m = k - 1 : ℕ` so
that `k = m + 1 ≥ 1`. -/
private theorem card_copySet_gt_of_density_aux :
    ∀ (m : ℕ) {α : Fin (m + 1) → Type*} [∀ i, DecidableEq (α i)]
      {V : ∀ i : Fin (m + 1), Finset (α i)} (H : PartiteHypergraph (m + 1) V)
      {t : Fin (m + 1) → ℕ}, (∀ i : Fin (m + 1), 1 ≤ t i) →
      (∀ i : Fin (m + 1), (H.density / (4 : ℝ) ^ m) ^ (∏ j ∈ Finset.Iio i, t j) *
        (#(V i) : ℝ) ≥ (2 * t i : ℝ)) →
      (H.density / (2 : ℝ) ^ (2 * (m + 1) - 1)) ^ (∏ j : Fin (m + 1), t j) *
        ∏ j : Fin (m + 1), ((#(V j)).choose (t j) : ℝ) < (#(H.copySet t) : ℝ)
  | 0, α, _, V, H, t, ht, ha => by
    have hd_pos : 0 < H.density := H.density_pos_of_bound (Nat.le_refl 1) ht (by simpa using ha)
    have ha0 := ha 0
    have hIio0 : Finset.Iio (0 : Fin 1) = ∅ := by
      ext j
      simp
    rw [hIio0, Finset.prod_empty, pow_one] at ha0
    have hdn : (2 * t 0 : ℝ) ≤ H.density * (#(V 0) : ℝ) := by simpa using ha0
    have hgt := realChoose_gt_of_two_mul_le hd_pos (ht 0) hdn
    have he_eq : H.density * (#(V 0) : ℝ) = (#H.edges : ℝ) := by
      rw [H.card_edges_eq_density_mul_prod, Fin.prod_univ_one]
    rw [he_eq, realChoose_natCast, ← card_copySet_fin_one H t] at hgt
    simpa [Fin.prod_univ_one] using hgt
  | m + 1, α, _, V, H, t, ht, ha => by
    classical
    let k : ℕ := m + 1
    let α₀ : Fin k → Type _ := fun i ↦ α i.castSucc
    let V₀ : ∀ i : Fin k, Finset (α₀ i) := fun i ↦ V i.castSucc
    let t₀ : Fin k → ℕ := fun i ↦ t i.castSucc
    let t_last : ℕ := t (Fin.last k)
    let π₀ : ℕ := ∏ i : Fin k, t₀ i
    let P₀ : ℝ := ∏ i : Fin k, (#(V₀ i) : ℝ)
    let n_last : ℕ := #(V (Fin.last k))
    let C₀ : ℝ := ∏ i : Fin k, ((#(V₀ i)).choose (t₀ i) : ℝ)
    have hk_pos : 1 ≤ k := Nat.succ_pos m
    have ht₀ : ∀ i : Fin k, 1 ≤ t₀ i := fun i ↦ ht i.castSucc
    have ht_last : 1 ≤ t_last := ht (Fin.last k)
    have hπ₀_pos : 1 ≤ π₀ := Finset.one_le_prod fun i _ ↦ ht₀ i
    have hd_pos : 0 < H.density := H.density_pos_of_bound (Nat.succ_pos k) ht (by simpa using ha)
    have hV_ne : ∀ i : Fin (k + 1), (V i).Nonempty := H.nonempty_part_of_density_pos hd_pos
    have hP₀_pos : 0 < P₀ := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hV_ne i.castSucc).card_pos
    have hn_last_pos : (0 : ℝ) < (n_last : ℝ) := Nat.cast_pos.mpr (hV_ne (Fin.last k)).card_pos
    have hC₀_pos : 0 < C₀ := by
      refine Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.choose_pos ?_)
      have h2 := H.two_mul_le_card_of_bound (by simpa using ha) i.castSucc
      have ht0i : 1 ≤ t₀ i := ht₀ i
      change 2 * t₀ i ≤ #(V₀ i) at h2
      omega
    have hE_pos : (0 : ℝ) < (#H.edges : ℝ) :=
      Nat.cast_pos.mpr (H.density_pos_iff.mp hd_pos).card_pos
    have hE_eq : (#H.edges : ℝ) = H.density * (P₀ * (n_last : ℝ)) := by
      rw [H.card_edges_eq_density_mul_prod, Fin.prod_univ_castSucc]
    have hIio_castSucc : ∀ i : Fin k,
        ∏ j ∈ Finset.Iio i.castSucc, t j = ∏ j ∈ Finset.Iio i, t₀ j := by
      intro i
      refine Finset.prod_bij (fun j hj ↦ ⟨j.1,
        (Fin.lt_def.mp (Finset.mem_Iio.mp hj)).trans i.isLt⟩) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_Iio, Fin.lt_def, Fin.val_castSucc] at hj ⊢
        exact hj
      · intro j₁ _ j₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro j hj
        exact ⟨j.castSucc, Finset.mem_Iio.mpr (Fin.castSucc_lt_castSucc_iff.mpr
          (Finset.mem_Iio.mp hj)), rfl⟩
      · intro _ _
        rfl
    have hIio_last : ∏ j ∈ Finset.Iio (Fin.last k), t j = π₀ := by
      refine Finset.prod_bij (fun j hj ↦ ⟨j.1, Fin.lt_def.mp (Finset.mem_Iio.mp hj)⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun j _ ↦ ⟨j.castSucc, Finset.mem_Iio.mpr (Fin.castSucc_lt_last j), rfl⟩)
        (fun _ _ ↦ rfl)
    -- Heavy vertices `V_k^\star` in `V (Fin.last k)`.
    let V_star : Finset (α (Fin.last k)) :=
      (V (Fin.last k)).filter fun v ↦ (#H.edges : ℝ) / (2 * (n_last : ℝ)) ≤ (#(H.link v).edges : ℝ)
    let V_light : Finset (α (Fin.last k)) :=
      (V (Fin.last k)).filter fun v ↦ ¬ ((#H.edges : ℝ) / (2 * (n_last : ℝ)) ≤
        (#(H.link v).edges : ℝ))
    have hsum_split : ∑ v ∈ V_star, (#(H.link v).edges : ℝ) +
        ∑ v ∈ V_light, (#(H.link v).edges : ℝ) = (#H.edges : ℝ) := by
      have hnat : ∑ v ∈ V_star, #(H.link v).edges + ∑ v ∈ V_light, #(H.link v).edges =
          #H.edges := by
        rw [Finset.sum_filter_add_sum_filter_not, H.sum_card_link_edges]
      exact_mod_cast hnat
    have hlight_lt : ∑ v ∈ V_light, (#(H.link v).edges : ℝ) < (#H.edges : ℝ) / 2 := by
      by_cases hne : V_light.Nonempty
      · calc ∑ v ∈ V_light, (#(H.link v).edges : ℝ)
            < ∑ _v ∈ V_light, ((#H.edges : ℝ) / (2 * (n_last : ℝ))) := by
              refine Finset.sum_lt_sum_of_nonempty hne fun v hv ↦ ?_
              exact not_le.mp (Finset.mem_filter.mp hv).2
          _ = (#V_light : ℝ) * ((#H.edges : ℝ) / (2 * (n_last : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (n_last : ℝ) * ((#H.edges : ℝ) / (2 * (n_last : ℝ))) := by
              have hcard : (#V_light : ℝ) ≤ (n_last : ℝ) := by
                exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
              exact mul_le_mul_of_nonneg_right hcard (by positivity)
          _ = (#H.edges : ℝ) / 2 := by
              field_simp [hn_last_pos.ne']
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
    have hstar_sum_gt : (#H.edges : ℝ) / 2 < ∑ v ∈ V_star, (#(H.link v).edges : ℝ) := by
      linarith
    have hstar_ne : V_star.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hstar_sum_gt
      linarith
    have hstar_sum_ge : (#H.edges : ℝ) / 2 ≤ ∑ v ∈ V_star, (#(H.link v).edges : ℝ) :=
      hstar_sum_gt.le
    -- Apply inductive hypothesis to `H.link v` for every `v ∈ V_star`.
    have hlink_density : ∀ v ∈ V_star, H.density / 2 ≤ (H.link v).density := by
      intro v hv
      have hv_ge := (Finset.mem_filter.mp hv).2
      change (#H.edges : ℝ) / (2 * (n_last : ℝ)) ≤ (#(H.link v).edges : ℝ) at hv_ge
      rw [hE_eq] at hv_ge
      have hv_ge' : (H.density / 2) * P₀ ≤ (#(H.link v).edges : ℝ) := by
        have : H.density * (P₀ * (n_last : ℝ)) / (2 * (n_last : ℝ)) = (H.density / 2) * P₀ := by
          field_simp [hn_last_pos.ne']
        rwa [this] at hv_ge
      rw [PartiteHypergraph.density_def (H.link v)]
      exact (le_div_iff₀ hP₀_pos).mpr hv_ge'
    have hlink_ih : ∀ v ∈ V_star,
        ((H.link v).density / (2 : ℝ) ^ (2 * k - 1)) ^ π₀ * C₀ <
          (#((H.link v).copySet t₀) : ℝ) := by
      intro v hv
      refine card_copySet_gt_of_density_aux m (H.link v) ht₀ fun i ↦ ?_
      have hdiv_ge : H.density / (4 : ℝ) ^ k ≤ (H.link v).density / (4 : ℝ) ^ m := by
        have h4 : (4 : ℝ) ^ k = (4 : ℝ) ^ m * 4 := by
          change (4 : ℝ) ^ (m + 1) = (4 : ℝ) ^ m * 4
          rw [pow_succ]
        calc H.density / (4 : ℝ) ^ k
            ≤ H.density / (2 * (4 : ℝ) ^ m) := by
              refine div_le_div_of_nonneg_left hd_pos.le (by positivity) ?_
              rw [h4]
              linarith [pow_pos (by norm_num : (0 : ℝ) < 4) m]
          _ = (H.density / 2) / (4 : ℝ) ^ m := by ring
          _ ≤ (H.link v).density / (4 : ℝ) ^ m :=
              div_le_div_of_nonneg_right (hlink_density v hv) (by positivity)
      have hpow_ge : (H.density / (4 : ℝ) ^ k) ^ (∏ j ∈ Finset.Iio i, t₀ j) ≤
          ((H.link v).density / (4 : ℝ) ^ m) ^ (∏ j ∈ Finset.Iio i, t₀ j) :=
        pow_le_pow_left₀ (by positivity) hdiv_ge _
      calc (2 * t₀ i : ℝ)
          ≤ (H.density / (4 : ℝ) ^ k) ^ (∏ j ∈ Finset.Iio i.castSucc, t j) *
              (#(V i.castSucc) : ℝ) := ha i.castSucc
        _ = (H.density / (4 : ℝ) ^ k) ^ (∏ j ∈ Finset.Iio i, t₀ j) * (#(V₀ i) : ℝ) := by
              rw [hIio_castSucc i]
        _ ≤ ((H.link v).density / (4 : ℝ) ^ m) ^ (∏ j ∈ Finset.Iio i, t₀ j) * (#(V₀ i) : ℝ) :=
              mul_le_mul_of_nonneg_right hpow_ge (Nat.cast_nonneg _)
    -- Sum over `v ∈ V_star` and apply Jensen's inequality to `x ↦ x ^ π₀` (eq 2.6).
    have hsum_ih : ∑ v ∈ V_star, ((H.link v).density / (2 : ℝ) ^ (2 * k - 1)) ^ π₀ * C₀ <
        ∑ v ∈ V (Fin.last k), (#((H.link v).copySet t₀) : ℝ) := by
      refine lt_of_lt_of_le (Finset.sum_lt_sum_of_nonempty hstar_ne hlink_ih) ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Nat.cast_nonneg _
    have hstar_card_pos : (0 : ℝ) < (#V_star : ℝ) := Nat.cast_pos.mpr hstar_ne.card_pos
    have hjensen1 := (convexOn_pow (𝕜 := ℝ) π₀).map_sum_le
      (t := V_star) (w := fun _ ↦ (#V_star : ℝ)⁻¹) (p := fun v ↦ (#(H.link v).edges : ℝ))
      (fun _ _ ↦ inv_nonneg.mpr hstar_card_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hstar_card_pos.ne'])
      (fun _ _ ↦ Set.mem_Ici.mpr (Nat.cast_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen1
    have hpow_sum_ge :
        (n_last : ℝ) * (((#H.edges : ℝ) / 2) / (n_last : ℝ)) ^ π₀ ≤
          ∑ v ∈ V_star, (#(H.link v).edges : ℝ) ^ π₀ := by
      have h1 : (#V_star : ℝ) * (((#H.edges : ℝ) / 2) / (#V_star : ℝ)) ^ π₀ ≤
          (#V_star : ℝ) * ((#V_star : ℝ)⁻¹ * ∑ v ∈ V_star, (#(H.link v).edges : ℝ)) ^ π₀ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ π₀) hstar_card_pos.le
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hstar_sum_ge (inv_nonneg.mpr hstar_card_pos.le)
      have h2 : (#V_star : ℝ) * ((#V_star : ℝ)⁻¹ * ∑ v ∈ V_star, (#(H.link v).edges : ℝ)) ^ π₀ ≤
          ∑ v ∈ V_star, (#(H.link v).edges : ℝ) ^ π₀ := by
        have hmul := mul_le_mul_of_nonneg_left hjensen1 hstar_card_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hstar_card_pos.ne', one_mul] at hmul
      have h3 : (n_last : ℝ) * (((#H.edges : ℝ) / 2) / (n_last : ℝ)) ^ π₀ ≤
          (#V_star : ℝ) * (((#H.edges : ℝ) / 2) / (#V_star : ℝ)) ^ π₀ := by
        have hcard_le : (#V_star : ℝ) ≤ (n_last : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have hpow_n : (n_last : ℝ) ^ π₀ = (n_last : ℝ) ^ (π₀ - 1) * (n_last : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hπ₀_pos, pow_succ]
        have hpow_v : (#V_star : ℝ) ^ π₀ = (#V_star : ℝ) ^ (π₀ - 1) * (#V_star : ℝ) := by
          conv_lhs => rw [← Nat.sub_add_cancel hπ₀_pos, pow_succ]
        have hlhs_eq : (n_last : ℝ) * (((#H.edges : ℝ) / 2) / (n_last : ℝ)) ^ π₀ =
            ((#H.edges : ℝ) / 2) ^ π₀ / (n_last : ℝ) ^ (π₀ - 1) := by
          rw [div_pow, hpow_n]
          field_simp [hn_last_pos.ne']
        have hrhs_eq : (#V_star : ℝ) * (((#H.edges : ℝ) / 2) / (#V_star : ℝ)) ^ π₀ =
            ((#H.edges : ℝ) / 2) ^ π₀ / (#V_star : ℝ) ^ (π₀ - 1) := by
          rw [div_pow, hpow_v]
          field_simp [hstar_card_pos.ne']
        rw [hlhs_eq, hrhs_eq]
        have hnum_nn : 0 ≤ ((#H.edges : ℝ) / 2) ^ π₀ :=
          pow_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) _
        exact div_le_div_of_nonneg_left hnum_nn (pow_pos hstar_card_pos _)
          (pow_le_pow_left₀ hstar_card_pos.le hcard_le _)
      exact h3.trans (h1.trans h2)
    have h2_pow : (2 : ℝ) * (2 : ℝ) ^ (2 * k - 1) = (4 : ℝ) ^ k := by
      have hk2 : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
      calc (2 : ℝ) * (2 : ℝ) ^ (2 * k - 1)
          = (2 : ℝ) ^ (2 * k - 1 + 1) := by rw [pow_succ']
        _ = (2 : ℝ) ^ (2 * k) := by rw [hk2]
        _ = ((2 : ℝ) ^ 2) ^ k := by rw [pow_mul]
        _ = (4 : ℝ) ^ k := by norm_num
    have hE64_1 : (n_last : ℝ) * (H.density / (4 : ℝ) ^ k) ^ π₀ * C₀ <
        ∑ v ∈ V (Fin.last k), (#((H.link v).copySet t₀) : ℝ) := by
      let denom : ℝ := (2 : ℝ) ^ (2 * k - 1) * P₀
      have hdenom_pos : 0 < denom := by positivity
      have hsum_rewrite :
          ∑ v ∈ V_star, ((H.link v).density / (2 : ℝ) ^ (2 * k - 1)) ^ π₀ * C₀ =
            (C₀ / denom ^ π₀) * ∑ v ∈ V_star, (#(H.link v).edges : ℝ) ^ π₀ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [PartiteHypergraph.density_def (H.link v), div_div]
        have hden : (∏ i : Fin k, (#(V i.castSucc) : ℝ)) * (2 : ℝ) ^ (2 * k - 1) = denom := by
          dsimp only [denom, P₀, V₀]
          ring
        rw [hden, div_pow]
        ring
      have havg_eq : ((#H.edges : ℝ) / 2 / (n_last : ℝ)) / denom = H.density / (4 : ℝ) ^ k := by
        rw [hE_eq]
        dsimp only [denom]
        calc (H.density * (P₀ * (n_last : ℝ)) / 2 / (n_last : ℝ)) / ((2 : ℝ) ^ (2 * k - 1) * P₀)
            = H.density / ((2 : ℝ) * (2 : ℝ) ^ (2 * k - 1)) := by
              field_simp [hP₀_pos.ne', hn_last_pos.ne']
          _ = H.density / (4 : ℝ) ^ k := by rw [h2_pow]
      have hscale : (n_last : ℝ) * (H.density / (4 : ℝ) ^ k) ^ π₀ * C₀ ≤
          ∑ v ∈ V_star, ((H.link v).density / (2 : ℝ) ^ (2 * k - 1)) ^ π₀ * C₀ := by
        rw [hsum_rewrite, ← havg_eq, div_pow]
        calc (n_last : ℝ) * ((((#H.edges : ℝ) / 2 / (n_last : ℝ)) ^ π₀) / denom ^ π₀) * C₀
            = (C₀ / denom ^ π₀) * ((n_last : ℝ) * (((#H.edges : ℝ) / 2) / (n_last : ℝ)) ^ π₀) := by
              ring
          _ ≤ (C₀ / denom ^ π₀) * ∑ v ∈ V_star, (#(H.link v).edges : ℝ) ^ π₀ :=
              mul_le_mul_of_nonneg_left hpow_sum_ge (by positivity)
      exact hscale.trans_lt hsum_ih
    -- Double-count `(k)`-copies over `K_all = (completePartite V₀).copySet t₀`.
    let K_all := (completePartite V₀).copySet t₀
    have hcard_K_all : (#K_all : ℝ) = C₀ := by
      dsimp only [K_all, C₀]
      rw [card_copySet_completePartite, Nat.cast_prod]
    have hK_all_ne : K_all.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (#K_all : ℝ) := hcard_K_all.symm ▸ hC₀_pos
      exact_mod_cast this
    let V_of : (∀ i : Fin k, Finset (α₀ i)) → Finset (α (Fin.last k)) :=
      fun U₀ ↦ (V (Fin.last k)).filter fun v ↦ U₀ ∈ (H.link v).copySet t₀
    have hlink_sub_K : ∀ v ∈ V (Fin.last k), (H.link v).copySet t₀ ⊆ K_all := by
      intro v _ U₀ hU₀
      rw [mem_copySet_iff] at hU₀
      dsimp only [K_all]
      rw [copySet_completePartite, Fintype.mem_piFinset]
      intro i
      exact Finset.mem_powersetCard.mpr ⟨hU₀.1 i, hU₀.2.1 i⟩
    have hdouble :
        ∑ U₀ ∈ K_all, (#(V_of U₀) : ℝ) =
          ∑ v ∈ V (Fin.last k), (#((H.link v).copySet t₀) : ℝ) := by
      norm_cast
      simp only [V_of, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (hlink_sub_K v hv), Finset.card_eq_sum_ones]
    have hcopy_eq :
        #(H.copySet t) = ∑ U₀ ∈ K_all, (#(V_of U₀)).choose t_last := by
      have hsigma :
          ∑ U₀ ∈ K_all, (#(V_of U₀)).choose t_last =
            #(K_all.sigma fun U₀ ↦ (V_of U₀).powersetCard t_last) := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun U₀ _ ↦ (Finset.card_powersetCard t_last (V_of U₀)).symm
      rw [hsigma]
      symm
      refine Finset.card_nbij
        (fun p ↦ Fin.lastCases (motive := fun i ↦ Finset (α i)) p.2 p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard] at hp
        rw [Finset.mem_coe, H.finLastCases_mem_copySet_iff ht_last]
        refine ⟨hp.1, fun v hv ↦ (Finset.mem_filter.mp (hp.2.1 hv)).1, hp.2.2,
          fun v hv ↦ (Finset.mem_filter.mp (hp.2.1 hv)).2⟩
      · intro p₁ _ p₂ _ h
        have hlast : p₁.2 = p₂.2 := by
          have h' := congrFun h (Fin.last k)
          dsimp only [k] at h'
          rw [Fin.lastCases_last, Fin.lastCases_last] at h'
          exact h'
        have hinit : p₁.1 = p₂.1 := by
          funext i
          have h' := congrFun h i.castSucc
          dsimp only [k] at h'
          rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h'
          exact h'
        exact Sigma.ext hinit (heq_of_eq hlast)
      · intro U hU
        rw [Finset.mem_coe] at hU
        let U₀ : ∀ i : Fin k, Finset (α₀ i) := fun i ↦ U i.castSucc
        let U_last : Finset (α (Fin.last k)) := U (Fin.last k)
        have hrec : Fin.lastCases (motive := fun i ↦ Finset (α i)) U_last U₀ = U := by
          funext j
          induction j using Fin.lastCases with
          | last =>
            dsimp [k, U_last]
            rw [Fin.lastCases_last]
          | cast i =>
            dsimp [k, U₀]
            rw [Fin.lastCases_castSucc]
        have hmem := (H.finLastCases_mem_copySet_iff ht_last).mp (hrec.symm ▸ hU)
        refine ⟨⟨U₀, U_last⟩, ?_, hrec⟩
        rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_powersetCard]
        refine ⟨hmem.1, fun v hv ↦ Finset.mem_filter.mpr ⟨hmem.2.1 hv, hmem.2.2.2 v hv⟩,
          hmem.2.2.1⟩
    -- Second Jensen inequality + inequality (2.3).
    have ha_last : (2 * t_last : ℝ) ≤ (H.density / (4 : ℝ) ^ k) ^ π₀ * (n_last : ℝ) := by
      have h := ha (Fin.last k)
      rwa [hIio_last] at h
    have havg_lt : (H.density / (4 : ℝ) ^ k) ^ π₀ * (n_last : ℝ) <
        (∑ U₀ ∈ K_all, (#(V_of U₀) : ℝ)) / (#K_all : ℝ) := by
      rw [lt_div_iff₀ (hcard_K_all.symm ▸ hC₀_pos), hdouble, hcard_K_all]
      linarith [hE64_1]
    have havg_ge : (t_last : ℝ) - 1 ≤
        (∑ U₀ ∈ K_all, (#(V_of U₀) : ℝ)) / (#K_all : ℝ) := by
      have ht_le_2t : (t_last : ℝ) - 1 ≤ (2 * t_last : ℝ) := by
        have : (1 : ℝ) ≤ (t_last : ℝ) := by exact_mod_cast ht_last
        linarith
      exact ht_le_2t.trans (ha_last.trans havg_lt.le)
    have hjensen2 := mul_realChoose_div_le_sum_choose hK_all_ne (fun U₀ ↦ #(V_of U₀))
      ht_last havg_ge
    have hcopy_cast : (#(H.copySet t) : ℝ) =
        ∑ U₀ ∈ K_all, ((#(V_of U₀)).choose t_last : ℝ) := by
      exact_mod_cast hcopy_eq
    have hmono2 :
        realChoose ((H.density / (4 : ℝ) ^ k) ^ π₀ * (n_last : ℝ)) t_last ≤
          realChoose ((∑ U₀ ∈ K_all, (#(V_of U₀) : ℝ)) / (#K_all : ℝ)) t_last := by
      have hmem1 : (H.density / (4 : ℝ) ^ k) ^ π₀ * (n_last : ℝ) ∈
          Set.Ici ((t_last : ℝ) - 1) := by
        have : (t_last : ℝ) - 1 ≤ (2 * t_last : ℝ) := by
          have : (1 : ℝ) ≤ (t_last : ℝ) := by exact_mod_cast ht_last
          linarith
        exact this.trans ha_last
      exact realChoose_mono t_last hmem1 havg_ge havg_lt.le
    have hbinom := realChoose_gt_of_two_mul_le (d := (H.density / (4 : ℝ) ^ k) ^ π₀)
      (pow_pos (div_pos hd_pos (by positivity)) π₀) ht_last ha_last
    have hcombine : C₀ * (((H.density / (4 : ℝ) ^ k) ^ π₀ / 2) ^ t_last *
        (n_last.choose t_last : ℝ)) < (#(H.copySet t) : ℝ) := by
      calc C₀ * (((H.density / (4 : ℝ) ^ k) ^ π₀ / 2) ^ t_last * (n_last.choose t_last : ℝ))
          < C₀ * realChoose ((H.density / (4 : ℝ) ^ k) ^ π₀ * (n_last : ℝ)) t_last :=
            mul_lt_mul_of_pos_left hbinom hC₀_pos
        _ ≤ C₀ * realChoose ((∑ U₀ ∈ K_all, (#(V_of U₀) : ℝ)) / (#K_all : ℝ)) t_last :=
            mul_le_mul_of_nonneg_left hmono2 hC₀_pos.le
        _ ≤ (#(H.copySet t) : ℝ) := by
            rw [hcopy_cast, ← hcard_K_all]
            exact hjensen2
    -- Compare the final constant `(H.density / 2 ^ (2 * k + 1)) ^ (π₀ * t_last)`.
    have h2_pow' : (2 : ℝ) ^ (2 * (k + 1) - 1) = (4 : ℝ) ^ k * 2 := by
      have hk2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      have h2k_eq : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
        rw [pow_mul]
        norm_num
      rw [hk2, pow_succ, h2k_eq]
    have hbase_le : (H.density / (2 : ℝ) ^ (2 * (k + 1) - 1)) ^ π₀ ≤
        (H.density / (4 : ℝ) ^ k) ^ π₀ / 2 := by
      have hhalf_pow : (1 / 2 : ℝ) ^ π₀ ≤ 1 / 2 := by
        simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) ≤ 1) hπ₀_pos
      calc (H.density / (2 : ℝ) ^ (2 * (k + 1) - 1)) ^ π₀
          = ((H.density / (4 : ℝ) ^ k) * (1 / 2)) ^ π₀ := by
              rw [h2_pow', div_mul_eq_div_div]
              ring
        _ = (H.density / (4 : ℝ) ^ k) ^ π₀ * (1 / 2 : ℝ) ^ π₀ := mul_pow _ _ _
        _ ≤ (H.density / (4 : ℝ) ^ k) ^ π₀ * (1 / 2) :=
            mul_le_mul_of_nonneg_left hhalf_pow (by positivity)
        _ = (H.density / (4 : ℝ) ^ k) ^ π₀ / 2 := by ring
    have hpow_le : (H.density / (2 : ℝ) ^ (2 * (k + 1) - 1)) ^ (∏ j : Fin (k + 1), t j) ≤
        ((H.density / (4 : ℝ) ^ k) ^ π₀ / 2) ^ t_last := by
      rw [Fin.prod_univ_castSucc, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hbase_le t_last
    have hprod_choose : ∏ j : Fin (k + 1), ((#(V j)).choose (t j) : ℝ) =
        C₀ * (n_last.choose t_last : ℝ) := by
      rw [Fin.prod_univ_castSucc]
    calc (H.density / (2 : ℝ) ^ (2 * (k + 1) - 1)) ^ (∏ j : Fin (k + 1), t j) *
          ∏ j : Fin (k + 1), ((#(V j)).choose (t j) : ℝ)
        ≤ ((H.density / (4 : ℝ) ^ k) ^ π₀ / 2) ^ t_last * (C₀ * (n_last.choose t_last : ℝ)) := by
          rw [hprod_choose]
          exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = C₀ * (((H.density / (4 : ℝ) ^ k) ^ π₀ / 2) ^ t_last * (n_last.choose t_last : ℝ)) := by
          ring
      _ < (#(H.copySet t) : ℝ) := hcombine

/-- Unbalanced partite extremal lower bound: for `k ≥ 1`, positive `t : Fin k → ℕ`, and a
`k`-partite `k`-uniform hypergraph `H` satisfying `ha`, the copy set `H.copySet t` satisfies
`#(H.copySet t) > (H.density / 2 ^ (2 * k - 1)) ^ (∏ j, t j) * ∏ j, #(V j).choose (t j)`.
Moreover, `ha` forces `0 < H.density` and `2 * t i ≤ #(V i)` (hence `t i ≤ #(V i)`), so the
lower bound is strictly positive. -/
theorem card_copySet_gt_of_density {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin k, Finset (α i)} (hk : 1 ≤ k) (H : PartiteHypergraph k V)
    {t : Fin k → ℕ} (ht : ∀ i : Fin k, 1 ≤ t i)
    (ha : ∀ i : Fin k, (H.density / (4 : ℝ) ^ (k - 1)) ^ (∏ j ∈ Finset.Iio i, t j) *
      (#(V i) : ℝ) ≥ (2 * t i : ℝ)) :
    (H.density / (2 : ℝ) ^ (2 * k - 1)) ^ (∏ j : Fin k, t j) *
      ∏ j : Fin k, ((#(V j)).choose (t j) : ℝ) < (#(H.copySet t) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using card_copySet_gt_of_density_aux m H ht ha

/-- Under the unbalanced density-size condition `ha` with `k ≥ 1` and `1 ≤ t i`, `H.copySet t` is
nonempty (`ha` forces `0 < H.density` and `t i ≤ #(V i)`, making the copy-count lower bound
strictly positive). -/
theorem copySet_nonempty_of_density {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin k, Finset (α i)} (hk : 1 ≤ k) (H : PartiteHypergraph k V)
    {t : Fin k → ℕ} (ht : ∀ i : Fin k, 1 ≤ t i)
    (ha : ∀ i : Fin k, (H.density / (4 : ℝ) ^ (k - 1)) ^ (∏ j ∈ Finset.Iio i, t j) *
      (#(V i) : ℝ) ≥ (2 * t i : ℝ)) :
    (H.copySet t).Nonempty := by
  have hd_nonneg : 0 ≤ H.density := H.density_nonneg
  have hgt := H.card_copySet_gt_of_density hk ht ha
  have hpos : (0 : ℝ) < (#(H.copySet t) : ℝ) := lt_of_le_of_lt (by positivity) hgt
  exact Finset.card_pos.mp (by exact_mod_cast hpos)

/-- Constant-part-size specialization of `copySet_nonempty_of_density`: if `t₀ ≥ 1` and every
`i : Fin k` satisfies `(H.density / 4 ^ (k - 1)) ^ (t₀ ^ i.1) * #(V i) ≥ 2 * t₀`, then `H`
contains a copy of $K^{(k)}_{t_0,\dots,t_0}$. -/
theorem copySet_nonempty_of_density_const {k : ℕ} {α : Fin k → Type*} [∀ i, DecidableEq (α i)]
    {V : ∀ i : Fin k, Finset (α i)} (hk : 1 ≤ k) (H : PartiteHypergraph k V)
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (ha : ∀ i : Fin k, (H.density / (4 : ℝ) ^ (k - 1)) ^ (t₀ ^ i.1) * (#(V i) : ℝ) ≥
      (2 * t₀ : ℝ)) :
    (H.copySet fun _ ↦ t₀).Nonempty := by
  refine H.copySet_nonempty_of_density hk (fun _ ↦ ht₀) fun i ↦ ?_
  simpa [Finset.prod_const, Fin.card_Iio] using ha i

end PartiteHypergraph

end Papers.arxiv_2411_16218
