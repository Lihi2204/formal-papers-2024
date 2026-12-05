module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Garejelo, Farzollah Mirzapour, Ali
   Morassaei, "Some extensions from famous theorems for $h$-mid-convex function",
   arXiv:2409.02450, https://arxiv.org/abs/2409.02450. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2409.02450/README.md.
-/

public import Papers.arxiv_2409_02450.Defs

/-!
# Equal-Weight and Rational $h$-Jensen Inequalities and $h$-Convexity

This module formalizes Section 2 of `arXiv:2409.02450` under standard Lean axioms.

A key structural observation is that any function `h : ℝ → ℝ` that is super-multiplicative on
`(0, ∞)` and satisfies `t ≤ h t` for all `t > 0` is necessarily the identity on `(0, ∞)` (`h 1 ≤ 1`
follows from `h 1 * h 1 ≤ h 1`, hence `h 1 = 1`, and then `t * t⁻¹ ≤ h t * h t⁻¹ ≤ h 1 = 1` forces
`h t = t`). Consequently:
* continuity of `h` on `(0, ∞)` is automatic;
* the scalar inequalities `\label{I}` hold with equality `= 1`;
* every $h$-mid-convex function is mid-convex, so the equal-weight inequality `\label{eq11}` and
  positive-weight rational $h$-Jensen inequality `\label{eI}` hold without any sign restriction on
  `f`.

## Main declarations

* `Papers.«arxiv-2409.02450».eq_id_on_Ioi_of_isSuperMultiplicativeOn`: rigidity `h t = t` on
  `(0, ∞)` for any super-multiplicative function on `(0, ∞)` satisfying `t ≤ h t`.
* `Papers.«arxiv-2409.02450».scalar_ineq_of_isSuperMultiplicativeOn` and
  `Papers.«arxiv-2409.02450».scalar_ineq_succ_of_isSuperMultiplicativeOn`: the scalar
  inequalities `\label{I}`.
* `Papers.«arxiv-2409.02450».IsHMidConvexOn.equal_weight_jensen_le` and
  `Papers.«arxiv-2409.02450».IsHMidConvexOn.equal_weight_jensen_le_Icc`: equal-weight $h$-Jensen
  inequality `\label{eq11}`.
* `Papers.«arxiv-2409.02450».IsHMidConvexOn.rat_jensen_le_of_pos`,
  `Papers.«arxiv-2409.02450».IsHMidConvexOn.rat_jensen_le_Icc_of_pos`,
  `Papers.«arxiv-2409.02450».IsHMidConvexOn.rat_jensen_le_of_Ici`, and
  `Papers.«arxiv-2409.02450».IsHMidConvexOn.rat_jensen_le_of_nonneg`: rational $h$-Jensen
  inequality `\label{eI}` (`\label{t2.3}`).
* `Papers.«arxiv-2409.02450».IsHMidConvexOn.le_h_combo_Icc_of_continuousOn`,
  `Papers.«arxiv-2409.02450».IsHMidConvexOn.isHConvexOn_Icc_of_continuousOn`, and
  `Papers.«arxiv-2409.02450».IsHMidConvexOn.isHConvexOn_Icc_of_isMultiplicativeOn`: continuity
  criterion for $h$-convexity in the super-multiplicative and multiplicative cases.
* `Papers.«arxiv-2409.02450».not_isHConvexOn_const_neg_one` and
  `Papers.«arxiv-2409.02450».exists_not_rat_jensen_le_of_zero_weight`: explicit counterexamples for
  missing non-negativity of `f` and unconstrained `h 0` under zero weights.
* `Papers.«arxiv-2409.02450».sq_witness_sec2`: non-degenerate intended-domain witness on
  `[-1, 2]` with `f x = x ^ 2`.

## Source correspondence

* Section 2 of `arXiv:2409.02450`: unnumbered continuity criterion for $h$-mid-convexity and its
  multiplicative remark, `\label{eq11}`, `\label{I}`, `\label{t2.3}`, and `\label{eI}`.

## Formalization notes

* The Section 2 continuity theorem in `arXiv:2409.02450` asserts that a continuous
  $h$-mid-convex function `f` on `[a, b]` is $h$-convex, without assuming `f ≥ 0`. Since
  Varošanec's definition `\label{eq1111}` requires `f ≥ 0`, `f ≡ -1` with `h = id` on `[0, 1]`
  satisfies all stated hypotheses and the convexity inequality on `(0, 1)`, yet is not
  $h$-convex (`not_isHConvexOn_const_neg_one`). Adding `∀ x ∈ [a, b], 0 ≤ f x` yields full
  $h$-convexity (`IsHMidConvexOn.isHConvexOn_Icc_of_continuousOn`).
* `\label{t2.3}` assumes `h : ℝ⁺ → ℝ⁺` and allows weights `λ_i ∈ ℚ ∩ [0, 1]` (including
  `λ_i = 0`, evaluating `h(0)` outside `ℝ⁺ = (0, ∞)`). If `h(0) > 0` (e.g. `h(t) = 1` for
  `t ≤ 0` and `h(t) = t` for `t > 0`) and `f ≡ -1`, `\label{eI}` fails for weights `(1, 0)`
  (`exists_not_rat_jensen_le_of_zero_weight`). The inequality holds unconditionally for
  `λ_i ∈ ℚ ∩ (0, 1]` (`rat_jensen_le_of_pos`), and also for `λ_i ∈ ℚ ∩ [0, 1]` when either
  `h 0 = 0` (automatic on `[0, ∞)` with `0 ≤ h 0`, `rat_jensen_le_of_Ici`) or `f ≥ 0` and
  `0 ≤ h 0` (`rat_jensen_le_of_nonneg`).
-/

@[expose] public section

namespace Papers.arxiv_2409_02450

/-! ### Rigidity and Scalar Inequalities -/

/-- If `1 ∈ J`, `h` is super-multiplicative on `J`, and `1 ≤ h 1`, then `h 1 = 1`. -/
theorem eq_one_at_one_of_isSuperMultiplicativeOn {J : Set ℝ} {h : ℝ → ℝ}
    (h1 : (1 : ℝ) ∈ J) (hh : IsSuperMultiplicativeOn J h) (hle : 1 ≤ h 1) :
    h 1 = 1 := by
  have hsq : h 1 * h 1 ≤ h (1 * 1) := (isSuperMultiplicativeOn_iff.mp hh).2 h1 h1
  rw [mul_one] at hsq
  have hpos : 0 < h 1 := lt_of_lt_of_le zero_lt_one hle
  have hle1 : h 1 ≤ 1 := by
    have : h 1 * h 1 ≤ 1 * h 1 := by simpa using hsq
    exact le_of_mul_le_mul_right this hpos
  exact le_antisymm hle1 hle

/-- Any function `h : ℝ → ℝ` that is super-multiplicative on `(0, ∞)` and satisfies `t ≤ h t`
for all `t > 0` equals the identity `h t = t` on `(0, ∞)`. -/
theorem eq_id_on_Ioi_of_isSuperMultiplicativeOn {h : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) :
    ∀ t ∈ Set.Ioi 0, h t = t := by
  have h1 : h 1 = 1 :=
    eq_one_at_one_of_isSuperMultiplicativeOn (Set.mem_Ioi.mpr zero_lt_one) hh
      (hge 1 (Set.mem_Ioi.mpr zero_lt_one))
  intro t ht
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  have hinv_pos : 0 < t⁻¹ := inv_pos.mpr ht_pos
  have hinv_mem : t⁻¹ ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hinv_pos
  have hmul : h t * h t⁻¹ ≤ h (t * t⁻¹) := (isSuperMultiplicativeOn_iff.mp hh).2 ht hinv_mem
  rw [mul_inv_cancel₀ ht_pos.ne', h1] at hmul
  have ht_le : t ≤ h t := hge t ht
  have hinv_le : t⁻¹ ≤ h t⁻¹ := hge t⁻¹ hinv_mem
  have hht_nonneg : 0 ≤ h t := le_trans ht_pos.le ht_le
  have hprod : h t * t⁻¹ ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hinv_le hht_nonneg) hmul
  have hle : h t ≤ t := by
    have : h t * t⁻¹ ≤ t * t⁻¹ := by simpa [mul_inv_cancel₀ ht_pos.ne'] using hprod
    exact le_of_mul_le_mul_right this hinv_pos
  exact le_antisymm hle ht_le

/-- If `(0, ∞) ⊆ J`, `h` is super-multiplicative on `J`, and `t ≤ h t` for all `t > 0`, then
`h t = t` for all `t > 0`. -/
theorem eq_id_on_Ioi_of_isSuperMultiplicativeOn_of_subset {J : Set ℝ} {h : ℝ → ℝ}
    (hsub : Set.Ioi (0 : ℝ) ⊆ J) (hh : IsSuperMultiplicativeOn J h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) :
    ∀ t ∈ Set.Ioi 0, h t = t := by
  have hh_Ioi : IsSuperMultiplicativeOn (Set.Ioi 0) h := by
    rw [isSuperMultiplicativeOn_iff]
    refine ⟨fun x hx y hy ↦ mul_pos hx hy, fun x hx y hy ↦ ?_⟩
    exact (isSuperMultiplicativeOn_iff.mp hh).2 (hsub hx) (hsub hy)
  exact eq_id_on_Ioi_of_isSuperMultiplicativeOn hh_Ioi hge

/-- If `[0, ∞) ⊆ J`, `h` is super-multiplicative on `J`, `t ≤ h t` for all `t > 0`, and
`0 ≤ h 0`, then `h 0 = 0`. -/
theorem eq_zero_at_zero_of_isSuperMultiplicativeOn {J : Set ℝ} {h : ℝ → ℝ}
    (hsub : Set.Ici (0 : ℝ) ⊆ J) (hh : IsSuperMultiplicativeOn J h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (h0_nonneg : 0 ≤ h 0) :
    h 0 = 0 := by
  have h0_mem : (0 : ℝ) ∈ J := hsub (Set.mem_Ici.mpr le_rfl)
  have h2_mem : (2 : ℝ) ∈ J := hsub (Set.mem_Ici.mpr zero_le_two)
  have hmul : h 0 * h 2 ≤ h (0 * 2) := (isSuperMultiplicativeOn_iff.mp hh).2 h0_mem h2_mem
  have h2_ge : (2 : ℝ) ≤ h 2 := hge 2 (Set.mem_Ioi.mpr two_pos)
  rw [zero_mul] at hmul
  have h2h0 : h 0 * 2 ≤ h 0 * h 2 := mul_le_mul_of_nonneg_left h2_ge h0_nonneg
  linarith

/-- Continuity of `h` on `(0, ∞)` is automatic whenever `h` is super-multiplicative on `(0, ∞)`
and satisfies `t ≤ h t` for all `t > 0`. -/
theorem continuousOn_Ioi_of_isSuperMultiplicativeOn {h : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) :
    ContinuousOn h (Set.Ioi 0) :=
  continuousOn_id.congr (eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge)

/-- Exact scalar identity `h (m / n) * (1 - h ((m - n) / m)) = 1` for `0 < n < m` when `h` is
super-multiplicative on `(0, ∞)` and satisfies `t ≤ h t` on `(0, ∞)`. -/
theorem scalar_eq_one_of_isSuperMultiplicativeOn {h : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    h ((m : ℝ) / n) * (1 - h (((m - n : ℕ) : ℝ) / m)) = 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_trans hn hnm)
  have hsub_pos : (0 : ℝ) < ((m - n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hnm)
  have h1_mem : (m : ℝ) / n ∈ Set.Ioi (0 : ℝ) := div_pos hmR hnR
  have h2_mem : ((m - n : ℕ) : ℝ) / m ∈ Set.Ioi (0 : ℝ) := div_pos hsub_pos hmR
  rw [eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge _ h1_mem,
    eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge _ h2_mem, Nat.cast_sub hnm.le]
  field_simp [hnR.ne', hmR.ne']
  ring

/-- Scalar inequality `1 ≤ h (m / n) * (1 - h ((m - n) / m))` for `0 < n < m` under
super-multiplicativity and `t ≤ h t` on `(0, ∞)`. -/
theorem scalar_ineq_of_isSuperMultiplicativeOn {h : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    {m n : ℕ} (hn : 0 < n) (hnm : n < m) :
    1 ≤ h ((m : ℝ) / n) * (1 - h (((m - n : ℕ) : ℝ) / m)) :=
  (scalar_eq_one_of_isSuperMultiplicativeOn hh hge hn hnm).ge

/-- Scalar inequality `1 ≤ h (n / (n - 1)) * (1 - h (1 / n))` for `2 ≤ n` under
super-multiplicativity and `t ≤ h t` on `(0, ∞)`. -/
theorem scalar_ineq_succ_of_isSuperMultiplicativeOn {h : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ h ((n : ℝ) / ((n : ℝ) - 1)) * (1 - h (1 / (n : ℝ))) := by
  have hn_pos : 0 < n - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le Nat.one_lt_two hn)
  have hlt : n - 1 < n := Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos
  have hspec := scalar_ineq_of_isSuperMultiplicativeOn hh hge hn_pos hlt
  have h1 : n - (n - 1) = 1 := by omega
  have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
  rwa [h1, Nat.cast_one, h2] at hspec

/-! ### Bridge to Mid-Convexity and Equal-Weight $h$-Jensen Inequality -/

/-- Any $h$-mid-convex function on a convex set `I ⊆ ℝ` is mid-convex on `I` whenever `h` is
super-multiplicative on `(0, ∞)` and `t ≤ h t` on `(0, ∞)`. -/
theorem IsHMidConvexOn.isMidConvexOn {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hf : IsHMidConvexOn h I f) :
    IsMidConvexOn I f := by
  have hhalf : h (1 / 2) = 1 / 2 :=
    eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge (1 / 2) (Set.mem_Ioi.mpr (by norm_num))
  refine isMidConvexOn_iff.mpr ⟨hI, fun x hx y hy ↦ ?_⟩
  have hmid := (isHMidConvexOn_iff.mp hf) hx hy
  rw [hhalf] at hmid
  linarith

/-- Equal-weight $h$-Jensen inequality: for a positive integer `n`, any `x : Fin n → ℝ` in a
convex set `I`, and an $h$-mid-convex function `f` on `I` with `h` super-multiplicative and
`t ≤ h t` on `(0, ∞)`, `f ((∑ i, x i) / n) ≤ h (1 / n) * ∑ i, f (x i)`. -/
theorem IsHMidConvexOn.equal_weight_jensen_le {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hf : IsHMidConvexOn h I f)
    {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ i, x i ∈ I) :
    f ((∑ i, x i) / (n : ℝ)) ≤ h (1 / (n : ℝ)) * ∑ i, f (x i) := by
  have hf_mid : IsMidConvexOn I f := hf.isMidConvexOn hI hh hge
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let w : Fin n → ℚ := fun _ ↦ 1 / (n : ℚ)
  have hw_nonneg : ∀ i, 0 ≤ w i := fun _ ↦ by positivity
  have hw_sum : ∑ i, w i = 1 := by
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [w, hnQ]
  have hj := hf_mid.rat_jensen_le w x hw_nonneg hw_sum hx
  have harg : ∑ i, (w i : ℝ) * x i = (∑ i, x i) / (n : ℝ) := by
    simp [w, div_eq_inv_mul, Finset.mul_sum]
  have hrhs : ∑ i, (w i : ℝ) * f (x i) = (1 / (n : ℝ)) * ∑ i, f (x i) := by
    simp [w, Finset.mul_sum]
  have hinv : h (1 / (n : ℝ)) = 1 / (n : ℝ) :=
    eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge (1 / (n : ℝ))
      (Set.mem_Ioi.mpr (one_div_pos.mpr hnR))
  rw [harg, hrhs] at hj
  rwa [hinv]

/-- Equal-weight $h$-Jensen inequality specialized to a closed interval `Set.Icc a b`. -/
theorem IsHMidConvexOn.equal_weight_jensen_le_Icc {a b : ℝ} {h f : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Icc a b) f) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℝ) (hx : ∀ i, x i ∈ Set.Icc a b) :
    f ((∑ i, x i) / (n : ℝ)) ≤ h (1 / (n : ℝ)) * ∑ i, f (x i) :=
  hf.equal_weight_jensen_le (convex_Icc a b) hh hge hn x hx

/-! ### Rational $h$-Jensen Inequality -/

/-- Rational $h$-Jensen inequality for strictly positive rational weights: if `f` is
$h$-mid-convex on a convex set `I ⊆ ℝ`, `h` is super-multiplicative on `(0, ∞)` with `t ≤ h t`
on `(0, ∞)`, and `w : Fin n → ℚ` has positive entries summing to `1`, then
`f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, h (w i) * f (x i)` for any `x : Fin n → ℝ` in `I`. -/
theorem IsHMidConvexOn.rat_jensen_le_of_pos {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hf : IsHMidConvexOn h I f)
    {n : ℕ} (w : Fin n → ℚ) (x : Fin n → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, h (w i) * f (x i) := by
  have hf_mid : IsMidConvexOn I f := hf.isMidConvexOn hI hh hge
  have hj := hf_mid.rat_jensen_le w x (fun i ↦ (hw_pos i).le) hw_sum hx
  have hrhs : ∑ i, (w i : ℝ) * f (x i) = ∑ i, h (w i) * f (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi_pos : (w i : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (Rat.cast_pos.mpr (hw_pos i))
    rw [eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge _ hwi_pos]
  rwa [hrhs] at hj

/-- Rational $h$-Jensen inequality for strictly positive rational weights specialized to a closed
interval `Set.Icc a b`. -/
theorem IsHMidConvexOn.rat_jensen_le_Icc_of_pos {a b : ℝ} {h f : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Icc a b) f) {n : ℕ} (w : Fin n → ℚ) (x : Fin n → ℝ)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hx : ∀ i, x i ∈ Set.Icc a b) :
    f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, h (w i) * f (x i) :=
  hf.rat_jensen_le_of_pos (convex_Icc a b) hh hge w x hw_pos hw_sum hx

/-- Rational $h$-Jensen inequality for non-negative rational weights (`w i ∈ ℚ ∩ [0, 1]`) when
`h 0 = 0`. -/
theorem IsHMidConvexOn.rat_jensen_le_of_h_zero {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hh0 : h 0 = 0) (hf : IsHMidConvexOn h I f)
    {n : ℕ} (w : Fin n → ℚ) (x : Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, h (w i) * f (x i) := by
  have hf_mid : IsMidConvexOn I f := hf.isMidConvexOn hI hh hge
  have hj := hf_mid.rat_jensen_le w x hw_nonneg hw_sum hx
  have hrhs : ∑ i, (w i : ℝ) * f (x i) = ∑ i, h (w i) * f (x i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw_nonneg i) with hwi0 | hwi_pos
    · simp [← hwi0, hh0]
    · have hmem : (w i : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (Rat.cast_pos.mpr hwi_pos)
      rw [eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge _ hmem]
  rwa [hrhs] at hj

/-- Rational $h$-Jensen inequality for non-negative rational weights when `h` is
super-multiplicative and non-negative at `0` on `[0, ∞)` (where `h 0 = 0` is forced). -/
theorem IsHMidConvexOn.rat_jensen_le_of_Ici {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ici 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hh0_nonneg : 0 ≤ h 0) (hf : IsHMidConvexOn h I f)
    {n : ℕ} (w : Fin n → ℚ) (x : Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, h (w i) * f (x i) := by
  have hh_Ioi : IsSuperMultiplicativeOn (Set.Ioi 0) h := by
    rw [isSuperMultiplicativeOn_iff]
    exact ⟨fun x hx y hy ↦ mul_pos hx hy,
      fun x hx y hy ↦ (isSuperMultiplicativeOn_iff.mp hh).2 hx.le hy.le⟩
  have hh0 : h 0 = 0 := eq_zero_at_zero_of_isSuperMultiplicativeOn subset_rfl hh hge hh0_nonneg
  exact hf.rat_jensen_le_of_h_zero hI hh_Ioi hge hh0 w x hw_nonneg hw_sum hx

/-- Rational $h$-Jensen inequality for non-negative rational weights on `Set.Icc a b` when `h` is
super-multiplicative on `[0, ∞)` with `0 ≤ h 0` and `t ≤ h t` on `(0, ∞)`. -/
theorem IsHMidConvexOn.rat_jensen_le_Icc_of_Ici {a b : ℝ} {h f : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ici 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hh0_nonneg : 0 ≤ h 0) (hf : IsHMidConvexOn h (Set.Icc a b) f)
    {n : ℕ} (w : Fin n → ℚ) (x : Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hx : ∀ i, x i ∈ Set.Icc a b) :
    f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, h (w i) * f (x i) :=
  hf.rat_jensen_le_of_Ici (convex_Icc a b) hh hge hh0_nonneg w x hw_nonneg hw_sum hx

/-- Rational $h$-Jensen inequality for non-negative rational weights when `0 ≤ h 0` and `f` is
non-negative on `I` (without requiring `h 0 = 0`). -/
theorem IsHMidConvexOn.rat_jensen_le_of_nonneg {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hh0_nonneg : 0 ≤ h 0) (hf : IsHMidConvexOn h I f)
    (hf_nonneg : ∀ x ∈ I, 0 ≤ f x) {n : ℕ} (w : Fin n → ℚ) (x : Fin n → ℝ)
    (hw_nonneg : ∀ i, 0 ≤ w i) (hw_sum : ∑ i, w i = 1) (hx : ∀ i, x i ∈ I) :
    f (∑ i, (w i : ℝ) * x i) ≤ ∑ i, h (w i) * f (x i) := by
  have hf_mid : IsMidConvexOn I f := hf.isMidConvexOn hI hh hge
  have hj := hf_mid.rat_jensen_le w x hw_nonneg hw_sum hx
  have hrhs : ∑ i, (w i : ℝ) * f (x i) ≤ ∑ i, h (w i) * f (x i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw_nonneg i) with hwi0 | hwi_pos
    · rw [← hwi0]
      simp only [Rat.cast_zero, zero_mul]
      exact mul_nonneg hh0_nonneg (hf_nonneg _ (hx i))
    · have hmem : (w i : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (Rat.cast_pos.mpr hwi_pos)
      rw [eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge _ hmem]
  exact hj.trans hrhs

/-- Counterexample showing that if `h` is only constrained on `(0, ∞)` (leaving `h 0` free, e.g.,
`h t = if t ≤ 0 then 1 else t`) and `f` takes negative values, then a zero weight `w i = 0` can
violate the rational $h$-Jensen inequality on `[0, 1]`. -/
theorem exists_not_rat_jensen_le_of_zero_weight :
    ∃ (h f : ℝ → ℝ),
      IsSuperMultiplicativeOn (Set.Ioi 0) h ∧
      ContinuousOn h (Set.Ioi 0) ∧
      (∀ t, 0 ≤ h t) ∧
      (∀ t ∈ Set.Ici 0, t ≤ h t) ∧
      ContinuousOn f (Set.Icc 0 1) ∧
      IsHMidConvexOn h (Set.Icc 0 1) f ∧
      ∃ (n : ℕ) (w : Fin n → ℚ) (x : Fin n → ℝ),
        (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧ ∑ i, w i = 1 ∧ (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) ∧
          ∑ i, h (w i) * f (x i) < f (∑ i, (w i : ℝ) * x i) := by
  let h : ℝ → ℝ := fun t ↦ if t ≤ 0 then 1 else t
  let f : ℝ → ℝ := fun _ ↦ -1
  have hh_mul : IsSuperMultiplicativeOn (Set.Ioi 0) h := by
    rw [isSuperMultiplicativeOn_iff]
    refine ⟨fun x hx y hy ↦ mul_pos hx hy, fun x hx y hy ↦ ?_⟩
    have hx' : ¬ x ≤ 0 := not_le.mpr hx
    have hy' : ¬ y ≤ 0 := not_le.mpr hy
    have hxy' : ¬ x * y ≤ 0 := not_le.mpr (mul_pos hx hy)
    simp [h, hx', hy', hxy']
  have hh_cont : ContinuousOn h (Set.Ioi 0) :=
    continuousOn_id.congr fun t ht ↦ by simp [h, not_le.mpr ht]
  have hh_nonneg : ∀ t, 0 ≤ h t := by
    intro t
    dsimp [h]
    split_ifs with ht
    · exact zero_le_one
    · linarith
  have hh_ge : ∀ t ∈ Set.Ici 0, t ≤ h t := by
    intro t ht
    dsimp [h]
    split_ifs with ht0
    · linarith [Set.mem_Ici.mp ht]
    · exact le_rfl
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := continuousOn_const
  have hf_mid : IsHMidConvexOn h (Set.Icc 0 1) f := by
    rw [isHMidConvexOn_iff]
    intro x _ y _
    have hhalf : h (1 / 2) = 1 / 2 := by
      dsimp [h]
      split_ifs with hle <;> norm_num at *
    dsimp [f]
    rw [hhalf]
    norm_num
  refine ⟨h, f, hh_mul, hh_cont, hh_nonneg, hh_ge, hf_cont, hf_mid, 2, ![1, 0], ![0, 0], ?_⟩
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, by simp, fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  have h1 : h 1 = 1 := by
    dsimp [h]
    split_ifs with hle <;> norm_num at *
  have h0 : h 0 = 1 := by
    dsimp [h]
    simp
  simp [Fin.sum_univ_two, f, h1, h0]

/-! ### Continuity Criterion for $h$-Convexity and Multiplicative Remark -/

/-- Continuity criterion for the $h$-convexity inequality on `(0, 1)`: if `f` is continuous and
$h$-mid-convex on a convex set `I ⊆ ℝ`, and `h` is super-multiplicative on `(0, ∞)` with
`t ≤ h t` on `(0, ∞)`, then `f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y` for all
`x, y ∈ I` and `t ∈ (0, 1)`. -/
theorem IsHMidConvexOn.le_h_combo_of_continuousOn {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hf : IsHMidConvexOn h I f)
    (hf_cont : ContinuousOn f I) :
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
      f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y := by
  have hf_conv : ConvexOn ℝ I f := (hf.isMidConvexOn hI hh hge).convexOn_of_continuousOn hf_cont
  intro x hx y hy t ht
  have hconv := hf_conv.2 hx hy ht.1.le (sub_nonneg.mpr ht.2.le) (by ring)
  simp only [smul_eq_mul] at hconv
  rw [eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge t ht.1,
    eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge (1 - t) (sub_pos.mpr ht.2)]
  exact hconv

/-- Continuity criterion for the $h$-convexity inequality on `(0, 1)` specialized to a closed
interval `Set.Icc a b`. -/
theorem IsHMidConvexOn.le_h_combo_Icc_of_continuousOn {a b : ℝ} {h f : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Icc a b) f) (hf_cont : ContinuousOn f (Set.Icc a b)) :
    ∀ ⦃x⦄, x ∈ Set.Icc a b → ∀ ⦃y⦄, y ∈ Set.Icc a b → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
      f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y :=
  hf.le_h_combo_of_continuousOn (convex_Icc a b) hh hge hf_cont

/-- Endpoint-inclusive version of the continuity criterion for `t ∈ [0, 1]` when `h 0 = 0`. -/
theorem IsHMidConvexOn.le_h_combo_of_continuousOn_of_h_zero {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hh0 : h 0 = 0)
    (hf : IsHMidConvexOn h I f) (hf_cont : ContinuousOn f I) :
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc 0 1 →
      f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y := by
  have h1 : h 1 = 1 :=
    eq_id_on_Ioi_of_isSuperMultiplicativeOn hh hge 1 (Set.mem_Ioi.mpr zero_lt_one)
  intro x hx y hy t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [hh0, h1]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [hh0, h1]
    · exact hf.le_h_combo_of_continuousOn hI hh hge hf_cont hx hy ⟨ht0, ht1⟩

/-- Continuity criterion for $h$-convexity on a convex set `I ⊆ ℝ`: a continuous, non-negative,
$h$-mid-convex function on `I` is $h$-convex on `I` whenever `h` is super-multiplicative on
`(0, ∞)` and satisfies `t ≤ h t` on `(0, ∞)`. -/
theorem IsHMidConvexOn.isHConvexOn_of_continuousOn {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hf : IsHMidConvexOn h I f)
    (hf_cont : ContinuousOn f I) (hf_nonneg : ∀ x ∈ I, 0 ≤ f x) :
    IsHConvexOn h I f :=
  isHConvexOn_iff.mpr
    ⟨fun x hx ↦ hf_nonneg x hx, hf.le_h_combo_of_continuousOn hI hh hge hf_cont⟩

/-- Continuity criterion for $h$-convexity on a closed interval `Set.Icc a b` (repaired with the
non-negativity hypothesis `∀ x ∈ Set.Icc a b, 0 ≤ f x` required by `IsHConvexOn`). -/
theorem IsHMidConvexOn.isHConvexOn_Icc_of_continuousOn {a b : ℝ} {h f : ℝ → ℝ}
    (hh : IsSuperMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Icc a b) f) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    IsHConvexOn h (Set.Icc a b) f :=
  hf.isHConvexOn_of_continuousOn (convex_Icc a b) hh hge hf_cont hf_nonneg

/-- Multiplicative variant of the continuity criterion for the $h$-convexity inequality on
`I ⊆ ℝ`. -/
theorem IsHMidConvexOn.le_h_combo_of_isMultiplicativeOn {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hf : IsHMidConvexOn h I f)
    (hf_cont : ContinuousOn f I) :
    ∀ ⦃x⦄, x ∈ I → ∀ ⦃y⦄, y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
      f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y :=
  hf.le_h_combo_of_continuousOn hI hh.isSuperMultiplicativeOn hge hf_cont

/-- Multiplicative variant of the continuity criterion for the $h$-convexity inequality on
`Set.Icc a b`. -/
theorem IsHMidConvexOn.le_h_combo_Icc_of_isMultiplicativeOn {a b : ℝ} {h f : ℝ → ℝ}
    (hh : IsMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Icc a b) f) (hf_cont : ContinuousOn f (Set.Icc a b)) :
    ∀ ⦃x⦄, x ∈ Set.Icc a b → ∀ ⦃y⦄, y ∈ Set.Icc a b → ∀ ⦃t : ℝ⦄, t ∈ Set.Ioo 0 1 →
      f (t * x + (1 - t) * y) ≤ h t * f x + h (1 - t) * f y :=
  hf.le_h_combo_Icc_of_continuousOn hh.isSuperMultiplicativeOn hge hf_cont

/-- Multiplicative variant of the continuity criterion for $h$-convexity on a convex set
`I ⊆ ℝ`. -/
theorem IsHMidConvexOn.isHConvexOn_of_isMultiplicativeOn {I : Set ℝ} {h f : ℝ → ℝ}
    (hI : Convex ℝ I) (hh : IsMultiplicativeOn (Set.Ioi 0) h)
    (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t) (hf : IsHMidConvexOn h I f)
    (hf_cont : ContinuousOn f I) (hf_nonneg : ∀ x ∈ I, 0 ≤ f x) :
    IsHConvexOn h I f :=
  hf.isHConvexOn_of_continuousOn hI hh.isSuperMultiplicativeOn hge hf_cont hf_nonneg

/-- Multiplicative variant of the continuity criterion for $h$-convexity on `Set.Icc a b`. -/
theorem IsHMidConvexOn.isHConvexOn_Icc_of_isMultiplicativeOn {a b : ℝ} {h f : ℝ → ℝ}
    (hh : IsMultiplicativeOn (Set.Ioi 0) h) (hge : ∀ t ∈ Set.Ioi 0, t ≤ h t)
    (hf : IsHMidConvexOn h (Set.Icc a b) f) (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    IsHConvexOn h (Set.Icc a b) f :=
  hf.isHConvexOn_Icc_of_continuousOn hh.isSuperMultiplicativeOn hge hf_cont hf_nonneg

/-- Counterexample showing that non-negativity of `f` cannot be omitted in the continuity
criterion for $h$-convexity: `h = id` and `f ≡ -1` satisfy all hypotheses on `[0, 1]` (and even
satisfy the $h$-convexity inequality on `(0, 1)`), yet `f` fails the non-negativity requirement of
`IsHConvexOn id (Set.Icc 0 1) f`. -/
theorem not_isHConvexOn_const_neg_one :
    (0 : ℝ) < 1 ∧
      IsSuperMultiplicativeOn (Set.Ioi 0) id ∧
      ContinuousOn id (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), 0 < id t ∧ t ≤ id t) ∧
      ContinuousOn (fun _ : ℝ ↦ (-1 : ℝ)) (Set.Icc 0 1) ∧
      IsHMidConvexOn id (Set.Icc 0 1) (fun _ : ℝ ↦ -1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (-1 : ℝ) ≤ id t * (-1 : ℝ) + id (1 - t) * (-1 : ℝ)) ∧
      ¬ IsHConvexOn id (Set.Icc 0 1) (fun _ : ℝ ↦ -1) := by
  refine ⟨zero_lt_one, ?_, continuousOn_id, fun t ht ↦ ⟨ht, le_rfl⟩, continuousOn_const, ?_, ?_,
    ?_⟩
  · rw [isSuperMultiplicativeOn_iff]
    exact ⟨fun x hx y hy ↦ mul_pos hx hy, fun _ _ _ _ ↦ le_rfl⟩
  · rw [isHMidConvexOn_iff]
    intro x _ y _
    norm_num
  · intro _ _ _ _ t _
    simp only [id_eq]
    linarith
  · intro hconv
    have h0' : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hnonneg : (0 : ℝ) ≤ -1 := (isHConvexOn_iff.mp hconv).1 h0'
    norm_num at hnonneg

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Concrete non-degenerate witness on the positive-length interval `[-1, 2]` with `h = id` and
the nonlinear function `f x = x ^ 2`: all hypotheses of the continuity criterion and rational
$h$-Jensen inequality are simultaneously satisfied, yielding `IsHConvexOn id (Set.Icc (-1) 2) f`
and a concrete rational Jensen bound. -/
theorem sq_witness_sec2 :
    (-1 : ℝ) < 2 ∧
      IsMultiplicativeOn (Set.Ioi 0) id ∧
      IsSuperMultiplicativeOn (Set.Ici 0) id ∧
      ContinuousOn id (Set.Ioi 0) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), t ≤ id t) ∧
      0 ≤ (id : ℝ → ℝ) 0 ∧
      ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Icc (-1) 2) ∧
      IsHMidConvexOn id (Set.Icc (-1) 2) (fun x : ℝ ↦ x ^ 2) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 2, 0 ≤ x ^ 2) ∧
      IsHConvexOn id (Set.Icc (-1) 2) (fun x : ℝ ↦ x ^ 2) ∧
      (let w : Fin 2 → ℚ := ![1 / 3, 2 / 3]
       let x : Fin 2 → ℝ := ![-1, 2]
       (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ (∀ i, x i ∈ Set.Icc (-1 : ℝ) 2) ∧
         ((∑ i, (w i : ℝ) * x i) ^ 2 ≤ ∑ i, id (w i : ℝ) * (x i) ^ 2)) := by
  have hmul : IsMultiplicativeOn (Set.Ioi 0) id := by
    rw [isMultiplicativeOn_iff]
    exact ⟨fun x hx y hy ↦ mul_pos hx hy, fun _ _ _ _ ↦ rfl⟩
  have hsup : IsSuperMultiplicativeOn (Set.Ici 0) id := by
    rw [isSuperMultiplicativeOn_iff]
    exact ⟨fun x hx y hy ↦ mul_nonneg hx hy, fun _ _ _ _ ↦ le_rfl⟩
  have hf_cont : ContinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Icc (-1) 2) :=
    (continuous_pow 2).continuousOn
  have hf_mid : IsHMidConvexOn id (Set.Icc (-1) 2) (fun x : ℝ ↦ x ^ 2) := by
    rw [isHMidConvexOn_iff]
    intro x _ y _
    simp only [id_eq]
    nlinarith [sq_nonneg (x - y)]
  have hf_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 2, 0 ≤ x ^ 2 := fun x _ ↦ sq_nonneg x
  have hf_hconv : IsHConvexOn id (Set.Icc (-1) 2) (fun x : ℝ ↦ x ^ 2) :=
    hf_mid.isHConvexOn_Icc_of_isMultiplicativeOn hmul (fun _ _ ↦ le_rfl) hf_cont hf_nonneg
  refine ⟨by norm_num, hmul, hsup, continuousOn_id, fun _ _ ↦ le_rfl, le_rfl, hf_cont, hf_mid,
    hf_nonneg, hf_hconv, ?_⟩
  let w : Fin 2 → ℚ := ![1 / 3, 2 / 3]
  let x : Fin 2 → ℝ := ![-1, 2]
  have hw_pos : ∀ i, 0 < w i := fun i ↦ by fin_cases i <;> norm_num [w]
  have hw_sum : ∑ i, w i = 1 := by
    simp [Fin.sum_univ_two, w]
    norm_num
  have hx_mem : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 2 := fun i ↦ by fin_cases i <;> norm_num [x]
  exact ⟨hw_pos, hw_sum, hx_mem,
    hf_mid.rat_jensen_le_Icc_of_pos hmul.isSuperMultiplicativeOn (fun _ _ ↦ le_rfl)
      w x hw_pos hw_sum hx_mem⟩

end Papers.arxiv_2409_02450
