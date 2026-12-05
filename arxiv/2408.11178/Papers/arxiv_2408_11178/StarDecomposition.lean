module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.FourierBadSets

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Three-Term Fluctuation Decomposition and High-Frequency Bounds on the Star Network

Defines the Fourier truncation cutoff `fourierCutoff` and the three fluctuation components
`starZetaD` (decoupling), `starZetaH` (high Fourier modes), and `starZetaL` (low Fourier modes) on
the star network, proves the exact decomposition `starFluctuation = starZetaD + starZetaH +
starZetaL`, and establishes the shadowing decoupling estimate (`lemma:zeta1`) and high-mode decay
estimate (`lemma:zeta2`).

## Main declarations

* **Fourier cutoff & tail estimates**: `fourierCutoff`, `fourierCutoff_pos`, `le_fourierCutoff`,
  `tsum_inv_sq_tail_le`, `tsum_inv_pow_four_tail_le`.
* **Three-term decomposition**: `starZetaD`, `starZetaH`, `starZetaL`,
  `starFluctuation_eq_zetaD_add_zetaH_add_zetaL`.
* **Decoupling & high-mode bounds**: `abs_starZetaD_le` (`lemma:zeta1`),
  `norm_starZetaH_le` (`lemma:zeta2`).

## Source correspondence

Formalizes Section 2.1.3 (`(decoupling)`, `(HFM)`, `(LFM)`, `lemma:zeta1`, `lemma:zeta2`) of
`reduction_CMP_f2.tex`.
-/

public section

open scoped Real NNReal Topology

namespace Papers.arxiv_2408_11178

open MeasureTheory Filter

/-! ## Section 1: Fourier Cutoff and Elementary Tail Estimates -/

section TailBounds

/-- Explicit Fourier cutoff $D(\varepsilon) = \max\{1, \lceil \alpha K / (3 \pi^2 \varepsilon)
\rceil\}$ for splitting high and low Fourier modes (`lemma:zeta2`, `lemma:zeta_i3`). -/
noncomputable def fourierCutoff (α K ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (α * K / (3 * Real.pi ^ 2 * ε)))

theorem fourierCutoff_def (α K ε : ℝ) :
    fourierCutoff α K ε = max 1 (Nat.ceil (α * K / (3 * Real.pi ^ 2 * ε))) := by rfl

theorem fourierCutoff_pos (α K ε : ℝ) : 1 ≤ fourierCutoff α K ε := le_max_left 1 _

theorem le_fourierCutoff (α K ε : ℝ) :
    α * K / (3 * Real.pi ^ 2 * ε) ≤ (fourierCutoff α K ε : ℝ) :=
  (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)

private lemma natAbs_cast_eq_abs (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rcases le_total 0 n with h0 | h0
  · rw [abs_of_nonneg (by exact_mod_cast h0), ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
  · rw [abs_of_nonpos (by exact_mod_cast h0), ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h0,
      Int.cast_neg]

private lemma summable_nat_inv_sq : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  simpa [one_div] using hasSum_zeta_two.summable

private lemma summable_int_inv_sq : Summable fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹ :=
  summable_int_iff_summable_nat_and_neg.mpr
    ⟨summable_nat_inv_sq, by simpa using summable_nat_inv_sq⟩

private lemma summable_int_inv_pow_four : Summable fun n : ℤ ↦ ((n : ℝ) ^ 4)⁻¹ := by
  refine summable_int_inv_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← natAbs_cast_eq_abs]; exact_mod_cast Int.natAbs_pos.mpr hn
    have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
    exact inv_anti₀ (by positivity) (by nlinarith)

private lemma tsum_nat_inv_sq_add_le {D : ℕ} (hD : 1 ≤ D) :
    ∑' k : ℕ, (((k + (D + 1) : ℕ) : ℝ) ^ 2)⁻¹ ≤ (D : ℝ)⁻¹ := by
  refine ((summable_nat_add_iff (D + 1)).mpr summable_nat_inv_sq).tsum_le_of_sum_range_le fun N ↦ ?_
  have hstep : ∀ k : ℕ, (((k + (D + 1) : ℕ) : ℝ) ^ 2)⁻¹ ≤
      ((k + D : ℕ) : ℝ)⁻¹ - ((k + 1 + D : ℕ) : ℝ)⁻¹ := fun k ↦ by
    have h1 : (0 : ℝ) < ((k + D : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : (0 : ℝ) < ((k + 1 + D : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have heq : ((k + (D + 1) : ℕ) : ℝ) = ((k + 1 + D : ℕ) : ℝ) := by push_cast; ring
    have hsub : ((k + D : ℕ) : ℝ)⁻¹ - ((k + 1 + D : ℕ) : ℝ)⁻¹ =
        (((k + D : ℕ) : ℝ) * ((k + 1 + D : ℕ) : ℝ))⁻¹ := by
      have : ((k + 1 + D : ℕ) : ℝ) - ((k + D : ℕ) : ℝ) = 1 := by push_cast; ring
      field_simp; linarith
    rw [hsub, heq]
    exact inv_anti₀ (mul_pos h1 h2) (by rw [sq]; gcongr; linarith)
  calc ∑ k ∈ Finset.range N, (((k + (D + 1) : ℕ) : ℝ) ^ 2)⁻¹
      ≤ ∑ k ∈ Finset.range N, (((k + D : ℕ) : ℝ)⁻¹ - ((k + 1 + D : ℕ) : ℝ)⁻¹) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = ((0 + D : ℕ) : ℝ)⁻¹ - ((N + D : ℕ) : ℝ)⁻¹ :=
        Finset.sum_range_sub' (fun k ↦ ((k + D : ℕ) : ℝ)⁻¹) N
    _ ≤ (D : ℝ)⁻¹ := by rw [zero_add]; exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma tsum_int_tail_eq_two_mul_nat {D : ℕ} {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg : Summable fun k : ℕ ↦ g (k + (D + 1))) :
    ∑' n : {n : ℤ // (D : ℤ) < |n|}, g n.1.natAbs = 2 * ∑' k : ℕ, g (k + (D + 1)) := by
  let e : Bool × ℕ ≃ {n : ℤ // (D : ℤ) < |n|} :=
    { toFun := fun p ↦
        if p.1 then ⟨-((p.2 + (D + 1) : ℕ) : ℤ), by
          rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (by omega : D < p.2 + (D + 1))⟩
        else ⟨((p.2 + (D + 1) : ℕ) : ℤ), by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast (by omega : D < p.2 + (D + 1))⟩
      invFun := fun ⟨n, _⟩ ↦ (n < 0, n.natAbs - (D + 1))
      left_inv := fun ⟨b, k⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast, add_tsub_cancel_right]
          exact Prod.ext (decide_eq_false (by omega)) rfl
        · simp only [↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, add_tsub_cancel_right]
          exact Prod.ext (decide_eq_true (by omega)) rfl
      right_inv := fun ⟨n, hn⟩ ↦ by
        apply Subtype.ext
        have hlt : D + 1 ≤ n.natAbs := by
          have : (D : ℤ) < (n.natAbs : ℤ) := by rwa [← Int.natCast_natAbs] at hn
          omega
        by_cases hneg : n < 0
        · simp only [hneg, decide_true, ↓reduceIte, Nat.sub_add_cancel hlt]; omega
        · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_add_cancel hlt]
          omega }
  rw [← e.tsum_eq]
  have hval : ∀ p : Bool × ℕ, (e p).1.natAbs = p.2 + (D + 1) := fun ⟨b, k⟩ ↦ by
    cases b
    · simp only [e, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast]
    · simp only [e, Equiv.coe_fn_mk, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  simp_rw [hval]
  have hprod : Summable fun p : Bool × ℕ ↦ g (p.2 + (D + 1)) :=
    (summable_prod_of_nonneg (fun _ ↦ hg0 _)).mpr ⟨fun _ ↦ hg, Summable.of_finite⟩
  rw [hprod.tsum_prod]; simp [two_mul]

/-- Elementary tail bound $\sum_{|n| > D} n^{-2} \le 2 / D$ for `1 ≤ D`. -/
theorem tsum_inv_sq_tail_le {D : ℕ} (hD : 1 ≤ D) :
    ∑' n : {n : ℤ // (D : ℤ) < |n|}, ((n.1 : ℝ) ^ 2)⁻¹ ≤ 2 / (D : ℝ) := by
  have hconv : (fun n : {n : ℤ // (D : ℤ) < |n|} ↦ ((n.1 : ℝ) ^ 2)⁻¹) =
      fun n ↦ (((n.1.natAbs : ℕ) : ℝ) ^ 2)⁻¹ := by
    ext ⟨n, _⟩; rw [natAbs_cast_eq_abs, sq_abs]
  rw [hconv, tsum_int_tail_eq_two_mul_nat (fun _ ↦ by positivity)
    ((summable_nat_add_iff (D + 1)).mpr summable_nat_inv_sq), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (tsum_nat_inv_sq_add_le hD) (by positivity)

/-- Elementary tail bound $\sum_{|n| > D} n^{-4} \le 2 / D$ for `1 ≤ D`. -/
theorem tsum_inv_pow_four_tail_le {D : ℕ} (hD : 1 ≤ D) :
    ∑' n : {n : ℤ // (D : ℤ) < |n|}, ((n.1 : ℝ) ^ 4)⁻¹ ≤ 2 / (D : ℝ) := by
  refine (Summable.tsum_le_tsum (fun ⟨n, hn⟩ ↦ ?_)
    (summable_int_inv_pow_four.subtype _) (summable_int_inv_sq.subtype _)).trans
    (tsum_inv_sq_tail_le hD)
  have hn0 : n ≠ 0 := fun h0 ↦ by simp [h0] at hn; omega
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← natAbs_cast_eq_abs]; exact_mod_cast Int.natAbs_pos.mpr hn0
  have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
  exact inv_anti₀ (by positivity) (by nlinarith)

private lemma tsum_int_ne_zero_inv_sq :
    ∑' n : {n : ℤ // n ≠ 0}, ((n.1 : ℝ) ^ 2)⁻¹ = Real.pi ^ 2 / 3 := by
  have heq : (fun n : {n : ℤ // n ≠ 0} ↦ ((n.1 : ℝ) ^ 2)⁻¹) =
      fun n ↦ (((n.1.natAbs : ℕ) : ℝ) ^ 2)⁻¹ := by
    ext ⟨n, _⟩; rw [natAbs_cast_eq_abs, sq_abs]
  have hsub : ∑' n : {n : ℤ // n ≠ 0}, ((n.1 : ℝ) ^ 2)⁻¹ =
      ∑' n : {n : ℤ // (0 : ℤ) < |n|}, (((n.1.natAbs : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [heq]
    exact (Equiv.subtypeEquivRight fun n : ℤ ↦ abs_pos.symm).tsum_eq
      (fun n : {n : ℤ // (0 : ℤ) < |n|} ↦ (((n.1.natAbs : ℕ) : ℝ) ^ 2)⁻¹)
  have hnat : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ = Real.pi ^ 2 / 6 := by
    have hsplit := summable_nat_inv_sq.sum_add_tsum_nat_add 1
    rw [Finset.sum_range_one] at hsplit
    have htot : ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹ = Real.pi ^ 2 / 6 := by
      simpa [one_div] using hasSum_zeta_two.tsum_eq
    simpa [htot] using hsplit
  have h0 : ∑' n : {n : ℤ // (0 : ℤ) < |n|}, (((n.1.natAbs : ℕ) : ℝ) ^ 2)⁻¹ =
      2 * ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    tsum_int_tail_eq_two_mul_nat (D := 0) (fun _ ↦ by positivity)
      ((summable_nat_add_iff 1).mpr summable_nat_inv_sq)
  rw [hsub, h0, hnat]; ring

private lemma fourierCutoff_tail_pow_four_le {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε)
    {D : ℕ} (hD : fourierCutoff α K ε ≤ D) :
    2 * α * K / (2 * Real.pi) ^ 4 * ∑' n : {n : ℤ // (D : ℤ) < |n|}, ((n.1 : ℝ) ^ 4)⁻¹ ≤
      ε / 4 := by
  have hD1 : 1 ≤ D := (fourierCutoff_pos α K ε).trans hD
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hmul : α * K ≤ (D : ℝ) * (3 * Real.pi ^ 2 * ε) :=
    (div_le_iff₀ (by positivity)).mp ((le_fourierCutoff α K ε).trans (by exact_mod_cast hD))
  have hstep : 3 * Real.pi ^ 2 ≤ Real.pi ^ 4 := by
    have : 3 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
    nlinarith [sq_pos_of_pos Real.pi_pos]
  calc 2 * α * K / (2 * Real.pi) ^ 4 * ∑' n : {n : ℤ // (D : ℤ) < |n|}, ((n.1 : ℝ) ^ 4)⁻¹
      ≤ 2 * α * K / (2 * Real.pi) ^ 4 * (2 / (D : ℝ)) := by
        gcongr; exact tsum_inv_pow_four_tail_le hD1
    _ = α * K / (4 * Real.pi ^ 4 * (D : ℝ)) := by field_simp; ring
    _ ≤ ε / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_pos hε hDpos]

private lemma fourierCutoff_tail_sq_le {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε)
    {D : ℕ} (hD : fourierCutoff α K ε ≤ D) :
    α * K / (24 * Real.pi ^ 2) * ∑' n : {n : ℤ // (D : ℤ) < |n|}, ((n.1 : ℝ) ^ 2)⁻¹ ≤
      ε / 4 := by
  have hD1 : 1 ≤ D := (fourierCutoff_pos α K ε).trans hD
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD1
  have hmul : α * K ≤ (D : ℝ) * (3 * Real.pi ^ 2 * ε) :=
    (div_le_iff₀ (by positivity)).mp ((le_fourierCutoff α K ε).trans (by exact_mod_cast hD))
  calc α * K / (24 * Real.pi ^ 2) * ∑' n : {n : ℤ // (D : ℤ) < |n|}, ((n.1 : ℝ) ^ 2)⁻¹
      ≤ α * K / (24 * Real.pi ^ 2) * (2 / (D : ℝ)) := by
        gcongr; exact tsum_inv_sq_tail_le hD1
    _ = α * K / (12 * Real.pi ^ 2 * (D : ℝ)) := by field_simp; ring
    _ ≤ ε / 4 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith

end TailBounds

/-! ## Section 2: Three-Term Decomposition of the Star Fluctuation -/

section Decomposition

variable {Ω : Type*}

/-- Decoupling term $\zeta_d$ comparing the coupled leaf orbit `x` to its shadowing orbit `xs`
(`(decoupling)` in Section 2.1). -/
noncomputable def starZetaD (L : ℕ) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω)
    (α : ℝ) (ω : Ω) (x xs : ℕ → Fin (L + 1) → UnitAddCircle) (t : ℕ) : ℝ :=
  α * (L : ℝ)⁻¹ * ∑ j : Fin L, (h (θ^[t] ω) (x t 0) (x t j.succ) -
    h (θ^[t] ω) (x t 0) (xs t j.succ))

theorem starZetaD_def (L : ℕ) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω)
    (α : ℝ) (ω : Ω) (x xs : ℕ → Fin (L + 1) → UnitAddCircle) (t : ℕ) :
    starZetaD L h θ α ω x xs t =
      α * (L : ℝ)⁻¹ * ∑ j : Fin L, (h (θ^[t] ω) (x t 0) (x t j.succ) -
        h (θ^[t] ω) (x t 0) (xs t j.succ)) := by rfl

private noncomputable def modeCoeffSum (f : UnitAddCircle × UnitAddCircle → ℝ) (z : UnitAddCircle)
    (n₂ : ℤ) : ℂ :=
  torusFourierCoeff f 0 n₂ +
    ∑' n₁ : {n : ℤ // n ≠ 0}, torusFourierCoeff f n₁.1 n₂ * fourier n₁.1 z

private noncomputable def fourierModeFluct (L : ℕ) (m : Measure UnitAddCircle) (n₂ : ℤ)
    (y : Fin L → UnitAddCircle) : ℂ :=
  (L : ℂ)⁻¹ * ∑ j : Fin L, fourier n₂ (y j) - ∫ u : UnitAddCircle, fourier n₂ u ∂m

/-- High-Fourier-mode term $\zeta_h$ summing over $|n_2| > D$ (`(HFM)` in Section 2.1). -/
noncomputable def starZetaH (L : ℕ) (m : Measure UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → Fin (L + 1) → UnitAddCircle) (D t : ℕ) : ℂ :=
  (α : ℂ) * ∑' n₂ : {n : ℤ // (D : ℤ) < |n|},
    (torusFourierCoeff (Function.uncurry (h (θ^[t] ω))) 0 n₂.1 +
      ∑' n₁ : {n : ℤ // n ≠ 0},
        torusFourierCoeff (Function.uncurry (h (θ^[t] ω))) n₁.1 n₂.1 * fourier n₁.1 (x t 0)) *
      ((L : ℂ)⁻¹ * ∑ j : Fin L, fourier n₂.1 (xs t j.succ) -
        ∫ u : UnitAddCircle, fourier n₂.1 u ∂m)

theorem starZetaH_def (L : ℕ) (m : Measure UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → Fin (L + 1) → UnitAddCircle) (D t : ℕ) :
    starZetaH L m h θ α ω x xs D t =
      (α : ℂ) * ∑' n₂ : {n : ℤ // (D : ℤ) < |n|},
        (torusFourierCoeff (Function.uncurry (h (θ^[t] ω))) 0 n₂.1 +
          ∑' n₁ : {n : ℤ // n ≠ 0},
            torusFourierCoeff (Function.uncurry (h (θ^[t] ω))) n₁.1 n₂.1 * fourier n₁.1 (x t 0)) *
          ((L : ℂ)⁻¹ * ∑ j : Fin L, fourier n₂.1 (xs t j.succ) -
            ∫ u : UnitAddCircle, fourier n₂.1 u ∂m) := by rfl

/-- Low-Fourier-mode term $\zeta_\ell$ summing over $1 \le |n_2| \le D$ (`(LFM)` in Section 2.1). -/
noncomputable def starZetaL (L : ℕ) (m : Measure UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → Fin (L + 1) → UnitAddCircle) (D t : ℕ) : ℂ :=
  (α : ℂ) * ∑ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
    (torusFourierCoeff (Function.uncurry (h (θ^[t] ω))) 0 n₂ +
      ∑' n₁ : {n : ℤ // n ≠ 0},
        torusFourierCoeff (Function.uncurry (h (θ^[t] ω))) n₁.1 n₂ * fourier n₁.1 (x t 0)) *
      ((L : ℂ)⁻¹ * ∑ j : Fin L, fourier n₂ (xs t j.succ) -
        ∫ u : UnitAddCircle, fourier n₂ u ∂m)

theorem starZetaL_def (L : ℕ) (m : Measure UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → Fin (L + 1) → UnitAddCircle) (D t : ℕ) :
    starZetaL L m h θ α ω x xs D t =
      (α : ℂ) * ∑ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
        (torusFourierCoeff (Function.uncurry (h (θ^[t] ω))) 0 n₂ +
          ∑' n₁ : {n : ℤ // n ≠ 0},
            torusFourierCoeff (Function.uncurry (h (θ^[t] ω))) n₁.1 n₂ * fourier n₁.1 (x t 0)) *
          ((L : ℂ)⁻¹ * ∑ j : Fin L, fourier n₂ (xs t j.succ) -
            ∫ u : UnitAddCircle, fourier n₂ u ∂m) := by rfl

private lemma norm_fourier_eq_one (n : ℤ) (u : UnitAddCircle) : ‖fourier n u‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma norm_fourierModeFluct_le_two {L : ℕ} (hL : 1 ≤ L) (m : Measure UnitAddCircle)
    [IsProbabilityMeasure m] (n₂ : ℤ) (y : Fin L → UnitAddCircle) :
    ‖fourierModeFluct L m n₂ y‖ ≤ 2 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have h1 : ‖(L : ℂ)⁻¹ * ∑ j : Fin L, fourier n₂ (y j)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (L : ℝ)⁻¹ * ‖∑ j : Fin L, fourier n₂ (y j)‖
        ≤ (L : ℝ)⁻¹ * ∑ j : Fin L, ‖fourier n₂ (y j)‖ := by gcongr; exact norm_sum_le _ _
      _ = (L : ℝ)⁻¹ * (L : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hLpos.ne'
  have h2 : ‖∫ u : UnitAddCircle, fourier n₂ u ∂m‖ ≤ 1 := by
    calc ‖∫ u : UnitAddCircle, fourier n₂ u ∂m‖
        ≤ ∫ u : UnitAddCircle, ‖fourier n₂ u‖ ∂m := norm_integral_le_integral_norm _
      _ = 1 := by simp_rw [norm_fourier_eq_one]; simp
  exact (norm_sub_le _ _).trans (by linarith)

private lemma fourierModeFluct_zero {L : ℕ} (hL : 1 ≤ L) (m : Measure UnitAddCircle)
    [IsProbabilityMeasure m] (y : Fin L → UnitAddCircle) :
    fourierModeFluct L m 0 y = 0 := by
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [fourierModeFluct, inv_mul_cancel₀ hL0]

private lemma summable_norm_torusFourierCoeff_left {f : UnitAddCircle × UnitAddCircle → ℝ}
    (hf : IsTorusC4 f) (n₂ : ℤ) :
    Summable fun n₁ : ℤ ↦ ‖torusFourierCoeff f n₁ n₂‖ :=
  hf.summable_norm_torusFourierCoeff.comp_injective (i := fun n₁ : ℤ ↦ (n₁, n₂))
    fun _ _ h ↦ (Prod.mk.inj h).1

private lemma modeCoeffSum_eq_tsum {f : UnitAddCircle × UnitAddCircle → ℝ} (hf : IsTorusC4 f)
    (z : UnitAddCircle) (n₂ : ℤ) :
    modeCoeffSum f z n₂ = ∑' n₁ : ℤ, torusFourierCoeff f n₁ n₂ * fourier n₁ z := by
  have hs : Summable fun n₁ : ℤ ↦ torusFourierCoeff f n₁ n₂ * fourier n₁ z :=
    Summable.of_norm <| by simpa [norm_mul, norm_fourier_eq_one] using
      summable_norm_torusFourierCoeff_left hf n₂
  have hsplit := hs.tsum_eq_add_tsum_ite 0
  rw [fourier_zero, mul_one] at hsplit
  rw [modeCoeffSum, hsplit]
  congr 1
  rw [← tsum_subtype_eq_of_support_subset (s := {n : ℤ | n ≠ 0})]
  · exact tsum_congr fun ⟨n, hn⟩ ↦ by simp [hn]
  · intro n hn h0; exact hn (by simp [h0])

private lemma summable_modeCoeffSum_mul_fluct {f : UnitAddCircle × UnitAddCircle → ℝ}
    (hf : IsTorusC4 f) {L : ℕ} (hL : 1 ≤ L) (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (z : UnitAddCircle) (y : Fin L → UnitAddCircle) :
    Summable fun n₂ : ℤ ↦ modeCoeffSum f z n₂ * fourierModeFluct L m n₂ y := by
  have hprod : Summable fun p : ℤ × ℤ ↦ ‖torusFourierCoeff f p.2 p.1‖ :=
    hf.summable_norm_torusFourierCoeff.comp_injective Prod.swap_injective
  have h2 : Summable fun n₂ : ℤ ↦ ∑' n₁ : ℤ, ‖torusFourierCoeff f n₁ n₂‖ :=
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp hprod).2
  refine Summable.of_norm_bounded (g := fun n₂ : ℤ ↦ 2 * ∑' n₁ : ℤ, ‖torusFourierCoeff f n₁ n₂‖)
    (h2.mul_left 2) fun n₂ ↦ ?_
  rw [norm_mul, modeCoeffSum_eq_tsum hf]
  have h1 : Summable fun n₁ : ℤ ↦ ‖torusFourierCoeff f n₁ n₂ * fourier n₁ z‖ := by
    simpa [norm_mul, norm_fourier_eq_one] using summable_norm_torusFourierCoeff_left hf n₂
  have hcoeff : ‖∑' n₁ : ℤ, torusFourierCoeff f n₁ n₂ * fourier n₁ z‖ ≤
      ∑' n₁ : ℤ, ‖torusFourierCoeff f n₁ n₂‖ :=
    (norm_tsum_le_tsum_norm h1).trans_eq (by simp)
  calc ‖∑' n₁ : ℤ, torusFourierCoeff f n₁ n₂ * fourier n₁ z‖ * ‖fourierModeFluct L m n₂ y‖
      ≤ (∑' n₁ : ℤ, ‖torusFourierCoeff f n₁ n₂‖) * 2 :=
        mul_le_mul hcoeff (norm_fourierModeFluct_le_two hL m n₂ y) (norm_nonneg _)
          (tsum_nonneg fun _ ↦ norm_nonneg _)
    _ = 2 * ∑' n₁ : ℤ, ‖torusFourierCoeff f n₁ n₂‖ := mul_comm _ _

private lemma hasSum_integral_fourier {f : UnitAddCircle × UnitAddCircle → ℝ} (hf : IsTorusC4 f)
    (m : Measure UnitAddCircle) [IsProbabilityMeasure m] (z : UnitAddCircle) :
    HasSum (fun p : ℤ × ℤ ↦ torusFourierCoeff f p.1 p.2 * fourier p.1 z *
        ∫ u : UnitAddCircle, fourier p.2 u ∂m)
      (∫ u : UnitAddCircle, (f (z, u) : ℂ) ∂m) := by
  have hF : ∀ p : ℤ × ℤ, AEStronglyMeasurable
      (fun u : UnitAddCircle ↦ torusFourierCoeff f p.1 p.2 * fourier p.1 z * fourier p.2 u) m :=
    fun p ↦ (continuous_const.mul (fourier p.2).continuous).aestronglyMeasurable
  have hbound : ∀ p : ℤ × ℤ, ∀ᵐ u ∂m,
      ‖torusFourierCoeff f p.1 p.2 * fourier p.1 z * fourier p.2 u‖ ≤
        ‖torusFourierCoeff f p.1 p.2‖ := fun p ↦ ae_of_all m fun u ↦ by simp
  have hdom := hasSum_integral_of_dominated_convergence
    (bound := fun p _ ↦ ‖torusFourierCoeff f p.1 p.2‖)
    hF hbound (ae_of_all m fun _ ↦ hf.summable_norm_torusFourierCoeff)
    (integrable_const _) (ae_of_all m fun u ↦ hf.hasSum_torusFourierSeries z u)
  refine hdom.congr_fun fun p ↦ ?_
  rw [integral_const_mul]

/-- Exact three-term decomposition of the star mean-field fluctuation into
$\zeta_d + \zeta_h + \zeta_\ell$ (`Section 2.1`). -/
theorem starFluctuation_eq_zetaD_add_zetaH_add_zetaL {L : ℕ} (hL : 1 ≤ L)
    (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → Fin (L + 1) → UnitAddCircle) (D t : ℕ)
    (hC4 : IsTorusC4 (Function.uncurry (h (θ^[t] ω)))) :
    (starFluctuation L m h α (θ^[t] ω) (x t) : ℂ) =
      (starZetaD L h θ α ω x xs t : ℂ) +
        starZetaH L m h θ α ω x xs D t +
        starZetaL L m h θ α ω x xs D t := by
  let f : UnitAddCircle × UnitAddCircle → ℝ := Function.uncurry (h (θ^[t] ω))
  let z : UnitAddCircle := x t 0
  let y : Fin L → UnitAddCircle := fun j ↦ xs t j.succ
  have hreal : starFluctuation L m h α (θ^[t] ω) (x t) =
      starZetaD L h θ α ω x xs t +
        α * ((L : ℝ)⁻¹ * ∑ j : Fin L, f (z, y j) - ∫ u : UnitAddCircle, f (z, u) ∂m) := by
    rw [starFluctuation_def, starZetaD_def, Finset.sum_sub_distrib]
    simp only [f, z, y, Function.uncurry]; ring
  rw [hreal, Complex.ofReal_add, add_assoc]; congr 1
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum,
    (integral_complex_ofReal (f := fun u ↦ f (z, u))).symm]
  have hsum_avg : HasSum (fun p : ℤ × ℤ ↦ torusFourierCoeff f p.1 p.2 * fourier p.1 z *
      ((L : ℂ)⁻¹ * ∑ j : Fin L, fourier p.2 (y j)))
      ((L : ℂ)⁻¹ * ∑ j : Fin L, (f (z, y j) : ℂ)) :=
    ((hasSum_sum fun j _ ↦ hC4.hasSum_torusFourierSeries z (y j)).mul_left (L : ℂ)⁻¹).congr_fun
      fun p ↦ by rw [← Finset.mul_sum]; ring
  have hsum_diff : HasSum (fun p : ℤ × ℤ ↦
      torusFourierCoeff f p.1 p.2 * fourier p.1 z * fourierModeFluct L m p.2 y)
      ((L : ℂ)⁻¹ * ∑ j : Fin L, (f (z, y j) : ℂ) - ∫ u : UnitAddCircle, (f (z, u) : ℂ) ∂m) :=
    (hsum_avg.sub (hasSum_integral_fourier hC4 m z)).congr_fun fun p ↦ by
      simp only [fourierModeFluct]; ring
  have hs_prod : Summable fun p : ℤ × ℤ ↦
      torusFourierCoeff f p.1 p.2 * fourier p.1 z * fourierModeFluct L m p.2 y := by
    refine Summable.of_norm_bounded (g := fun p : ℤ × ℤ ↦ 2 * ‖torusFourierCoeff f p.1 p.2‖)
      (hC4.summable_norm_torusFourierCoeff.mul_left 2) fun p ↦ ?_
    rw [norm_mul, norm_mul, norm_fourier_eq_one, mul_one, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_fourierModeFluct_le_two hL m p.2 y) (norm_nonneg _)
  have htsum_eq : (L : ℂ)⁻¹ * ∑ j : Fin L, (f (z, y j) : ℂ) -
      ∫ u : UnitAddCircle, (f (z, u) : ℂ) ∂m =
      ∑' n₂ : ℤ, modeCoeffSum f z n₂ * fourierModeFluct L m n₂ y := by
    rw [← hsum_diff.tsum_eq, ← (Equiv.prodComm ℤ ℤ).tsum_eq]
    have hsw : Summable fun p : ℤ × ℤ ↦
        torusFourierCoeff f p.2 p.1 * fourier p.2 z * fourierModeFluct L m p.1 y :=
      hs_prod.comp_injective Prod.swap_injective
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [hsw.tsum_prod]
    exact tsum_congr fun n₂ ↦ by dsimp only; rw [tsum_mul_right, modeCoeffSum_eq_tsum hC4]
  rw [htsum_eq, starZetaH_def, starZetaL_def, ← mul_add]; congr 1
  let F : ℤ → ℂ := fun n₂ ↦ modeCoeffSum f z n₂ * fourierModeFluct L m n₂ y
  let S : Finset ℤ := Finset.Icc (-(D : ℤ)) (D : ℤ)
  rw [← (summable_modeCoeffSum_mul_fluct hC4 hL m z y).sum_add_tsum_compl (s := S), add_comm]
  have hS0 : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hlow : ∑ n₂ ∈ S, F n₂ = ∑ n₂ ∈ S.erase 0, F n₂ := by
    rw [← Finset.add_sum_erase S F hS0]
    simp [F, fourierModeFluct_zero hL m y]
  have hhigh : ∑' n₂ : ((S : Set ℤ)ᶜ : Set ℤ), F n₂.1 =
      ∑' n₂ : {n : ℤ // (D : ℤ) < |n|}, F n₂.1 := by
    let e : ((S : Set ℤ)ᶜ : Set ℤ) ≃ {n : ℤ // (D : ℤ) < |n|} :=
      Equiv.subtypeEquivRight fun n ↦ by
        simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_Icc, not_and_or, not_le,
          lt_abs]
        constructor
        · rintro (h | h)
          · right; omega
          · left; omega
        · rintro (h | h)
          · right; omega
          · left; omega
    exact e.tsum_eq fun n ↦ F n.1
  rw [hlow, hhigh]; rfl

/-! ## Section 3: Decoupling and High-Mode Estimates (`lemma:zeta1`, `lemma:zeta2`) -/

/-- **Lemma `lemma:zeta1`**: Under Lipschitz control in the second coordinate and uniform leaf
shadowing `dist (x t j.succ) (xs t j.succ) ≤ δs` with `4 * α * Lh * δs ≤ ε`, the decoupling term
satisfies `|starZetaD L h θ α ω x xs t| ≤ ε / 4` at every time `t`. -/
theorem abs_starZetaD_le {L : ℕ} (hL : 1 ≤ L) {h : Ω → UnitAddCircle → UnitAddCircle → ℝ}
    {θ : Ω → Ω} {α Lh δs ε : ℝ} (hα : 0 ≤ α) (hLh : 0 ≤ Lh)
    {ω : Ω} {x xs : ℕ → Fin (L + 1) → UnitAddCircle}
    (hLip : ∀ t z y₁ y₂, |h (θ^[t] ω) z y₁ - h (θ^[t] ω) z y₂| ≤ Lh * dist y₁ y₂)
    (hshad : ∀ t (j : Fin L), dist (x t j.succ) (xs t j.succ) ≤ δs)
    (hε : 4 * α * Lh * δs ≤ ε) (t : ℕ) :
    |starZetaD L h θ α ω x xs t| ≤ ε / 4 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [starZetaD_def, abs_mul, abs_of_nonneg (mul_nonneg hα (inv_nonneg.mpr hLpos.le))]
  calc α * (L : ℝ)⁻¹ * |∑ j : Fin L, (h (θ^[t] ω) (x t 0) (x t j.succ) -
          h (θ^[t] ω) (x t 0) (xs t j.succ))|
      ≤ α * (L : ℝ)⁻¹ * ∑ j : Fin L, |h (θ^[t] ω) (x t 0) (x t j.succ) -
          h (θ^[t] ω) (x t 0) (xs t j.succ)| := by gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ α * (L : ℝ)⁻¹ * ∑ _j : Fin L, (Lh * δs) := by
        gcongr with j
        exact (hLip t (x t 0) (x t j.succ) (xs t j.succ)).trans
          (mul_le_mul_of_nonneg_left (hshad t j) hLh)
    _ = α * Lh * δs := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← mul_assoc, mul_assoc α, inv_mul_cancel₀ hLpos.ne', mul_one, mul_assoc]
    _ ≤ ε / 4 := by linarith

/-- **Lemma `lemma:zeta2`**: Under uniform orbit-wise $C^4$ control `torusC4Norm ≤ K` and
Fourier cutoff `fourierCutoff α K ε ≤ D`, the high-frequency tail satisfies
`‖starZetaH L m h θ α ω x xs D t‖ ≤ ε / 2` at every time `t`. -/
theorem norm_starZetaH_le {L : ℕ} (hL : 1 ≤ L) (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {θ : Ω → Ω} {α K ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) {ω : Ω}
    {x xs : ℕ → Fin (L + 1) → UnitAddCircle} {D : ℕ} (hD : fourierCutoff α K ε ≤ D)
    (hC4 : ∀ t, IsTorusC4 (Function.uncurry (h (θ^[t] ω))) ∧
      torusC4Norm (Function.uncurry (h (θ^[t] ω))) ≤ K) (t : ℕ) :
    ‖starZetaH L m h θ α ω x xs D t‖ ≤ ε / 2 := by
  let f : UnitAddCircle × UnitAddCircle → ℝ := Function.uncurry (h (θ^[t] ω))
  have hf : IsTorusC4 f := (hC4 t).1
  have hfK : torusC4Norm f ≤ K := (hC4 t).2
  have hpi4 : (0 : ℝ) < (2 * Real.pi) ^ 4 := by positivity
  have hterm : ∀ n₂ : {n : ℤ // (D : ℤ) < |n|},
      ‖modeCoeffSum f (x t 0) n₂.1 * fourierModeFluct L m n₂.1 (fun j ↦ xs t j.succ)‖ ≤
      2 * K / (2 * Real.pi) ^ 4 * ((n₂.1 : ℝ) ^ 4)⁻¹ +
        K / (24 * Real.pi ^ 2) * ((n₂.1 : ℝ) ^ 2)⁻¹ := fun ⟨n₂, hn₂⟩ ↦ by
    have hn₂0 : n₂ ≠ 0 := fun h0 ↦ by simp [h0] at hn₂; omega
    have h0 : ‖torusFourierCoeff f 0 n₂‖ ≤ K / (2 * Real.pi) ^ 4 * ((n₂ : ℝ) ^ 4)⁻¹ :=
      ((hf.norm_torusFourierCoeff_zero_right_le hn₂0).trans
        (div_le_div_of_nonneg_right hfK (by positivity))).trans_eq (by ring)
    have hs1 : Summable fun n₁ : {n : ℤ // n ≠ 0} ↦
        ‖torusFourierCoeff f n₁.1 n₂ * fourier n₁.1 (x t 0)‖ := by
      simpa only [Function.comp_def, norm_mul, norm_fourier_eq_one, mul_one] using
        (summable_norm_torusFourierCoeff_left hf n₂).subtype (fun n : ℤ ↦ n ≠ 0)
    have h1 : ‖∑' n₁ : {n : ℤ // n ≠ 0}, torusFourierCoeff f n₁.1 n₂ * fourier n₁.1 (x t 0)‖ ≤
        K / (48 * Real.pi ^ 2) * ((n₂ : ℝ) ^ 2)⁻¹ := by
      have hg : Summable fun n₁ : {n : ℤ // n ≠ 0} ↦
          K / (2 * Real.pi) ^ 4 * ((n₂ : ℝ) ^ 2)⁻¹ * ((n₁.1 : ℝ) ^ 2)⁻¹ :=
        (summable_int_inv_sq.subtype _).mul_left _
      have hle := hs1.tsum_le_tsum (fun ⟨n₁, hn₁⟩ ↦ by
        rw [norm_mul, norm_fourier_eq_one, mul_one]
        exact ((hf.norm_torusFourierCoeff_ne_zero_le hn₁ hn₂0).trans
          (div_le_div_of_nonneg_right hfK (by positivity))).trans_eq (by ring)) hg
      calc ‖∑' n₁ : {n : ℤ // n ≠ 0}, torusFourierCoeff f n₁.1 n₂ * fourier n₁.1 (x t 0)‖
          ≤ ∑' n₁ : {n : ℤ // n ≠ 0},
              K / (2 * Real.pi) ^ 4 * ((n₂ : ℝ) ^ 2)⁻¹ * ((n₁.1 : ℝ) ^ 2)⁻¹ :=
            (norm_tsum_le_tsum_norm hs1).trans hle
        _ = K / (48 * Real.pi ^ 2) * ((n₂ : ℝ) ^ 2)⁻¹ := by
            rw [tsum_mul_left, tsum_int_ne_zero_inv_sq]; field_simp; ring
    have hcoeff : ‖modeCoeffSum f (x t 0) n₂‖ ≤
        K / (2 * Real.pi) ^ 4 * ((n₂ : ℝ) ^ 4)⁻¹ + K / (48 * Real.pi ^ 2) * ((n₂ : ℝ) ^ 2)⁻¹ :=
      (norm_add_le _ _).trans (add_le_add h0 h1)
    rw [norm_mul]
    exact (mul_le_mul hcoeff (norm_fourierModeFluct_le_two hL m n₂ _) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hs4 : Summable fun n₂ : {n : ℤ // (D : ℤ) < |n|} ↦
      2 * K / (2 * Real.pi) ^ 4 * ((n₂.1 : ℝ) ^ 4)⁻¹ :=
    (summable_int_inv_pow_four.subtype _).mul_left _
  have hs2 : Summable fun n₂ : {n : ℤ // (D : ℤ) < |n|} ↦
      K / (24 * Real.pi ^ 2) * ((n₂.1 : ℝ) ^ 2)⁻¹ :=
    (summable_int_inv_sq.subtype _).mul_left _
  have hs_norm : Summable fun n₂ : {n : ℤ // (D : ℤ) < |n|} ↦
      ‖modeCoeffSum f (x t 0) n₂.1 * fourierModeFluct L m n₂.1 (fun j ↦ xs t j.succ)‖ :=
    (hs4.add hs2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [starZetaH_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
  have hsum_le :
      ‖∑' n₂ : {n : ℤ // (D : ℤ) < |n|},
          modeCoeffSum f (x t 0) n₂.1 * fourierModeFluct L m n₂.1 (fun j ↦ xs t j.succ)‖ ≤
      2 * K / (2 * Real.pi) ^ 4 * ∑' n₂ : {n : ℤ // (D : ℤ) < |n|}, ((n₂.1 : ℝ) ^ 4)⁻¹ +
        K / (24 * Real.pi ^ 2) * ∑' n₂ : {n : ℤ // (D : ℤ) < |n|}, ((n₂.1 : ℝ) ^ 2)⁻¹ :=
    ((norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hterm (hs4.add hs2))).trans_eq
      (by rw [hs4.tsum_add hs2, tsum_mul_left, tsum_mul_left])
  calc α * ‖∑' n₂ : {n : ℤ // (D : ℤ) < |n|},
            modeCoeffSum f (x t 0) n₂.1 * fourierModeFluct L m n₂.1 (fun j ↦ xs t j.succ)‖
      ≤ 2 * α * K / (2 * Real.pi) ^ 4 * ∑' n₂ : {n : ℤ // (D : ℤ) < |n|}, ((n₂.1 : ℝ) ^ 4)⁻¹ +
          α * K / (24 * Real.pi ^ 2) * ∑' n₂ : {n : ℤ // (D : ℤ) < |n|}, ((n₂.1 : ℝ) ^ 2)⁻¹ :=
        (mul_le_mul_of_nonneg_left hsum_le hα.le).trans_eq (by ring)
    _ ≤ ε / 4 + ε / 4 :=
        add_le_add (fourierCutoff_tail_pow_four_le hα hK hε hD)
          (fourierCutoff_tail_sq_le hα hK hε hD)
    _ = ε / 2 := by ring

/-- Pointwise bound on a single complex Fourier mode's empirical deviation when the real cosine and
sine observables avoid their respective bad sets at threshold `εb`. -/
theorem norm_fourierModeDiff_le_of_not_badSets {V : Type*} {S : Finset V}
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] {u : V → UnitAddCircle}
    {εb : ℝ} (hεb : 0 ≤ εb) {n₂ : ℤ}
    (hcos : u ∉ badSet S m εb (fourierCos n₂.natAbs))
    (hsin : u ∉ badSet S m εb (fourierSin n₂.natAbs)) :
    ‖((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier n₂ (u j) - ∫ y : UnitAddCircle, fourier n₂ y ∂m)‖ ≤
      Real.sqrt 2 * εb := by
  have hcos_le : |(S.card : ℝ)⁻¹ * ∑ j ∈ S, fourierCos n₂.natAbs (u j) -
      ∫ y, fourierCos n₂.natAbs y ∂m| ≤ εb := not_lt.mp (by simpa [mem_badSet] using hcos)
  have hsin_le : |(S.card : ℝ)⁻¹ * ∑ j ∈ S, fourierSin n₂.natAbs (u j) -
      ∫ y, fourierSin n₂.natAbs y ∂m| ≤ εb := not_lt.mp (by simpa [mem_badSet] using hsin)
  let z : ℂ := (S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier n₂ (u j) - ∫ y : UnitAddCircle, fourier n₂ y ∂m
  have hint_f : Integrable (fun y : UnitAddCircle ↦ fourier n₂ y) m :=
    (fourier n₂).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre_z : z.re = (S.card : ℝ)⁻¹ * ∑ j ∈ S, (fourier n₂ (u j)).re -
      ∫ y : UnitAddCircle, (fourier n₂ y).re ∂m := by
    have h1 : ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier n₂ (u j)).re =
        (S.card : ℝ)⁻¹ * ∑ j ∈ S, (fourier n₂ (u j)).re := by
      rw [show (S.card : ℂ)⁻¹ = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.re_sum]
    rw [Complex.sub_re, h1]; simpa using (Complex.reCLM.integral_comp_comm hint_f).symm
  have him_z : z.im = (S.card : ℝ)⁻¹ * ∑ j ∈ S, (fourier n₂ (u j)).im -
      ∫ y : UnitAddCircle, (fourier n₂ y).im ∂m := by
    have h1 : ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier n₂ (u j)).im =
        (S.card : ℝ)⁻¹ * ∑ j ∈ S, (fourier n₂ (u j)).im := by
      rw [show (S.card : ℂ)⁻¹ = (((S.card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.im_ofReal_mul, Complex.im_sum]
    rw [Complex.sub_im, h1]; simpa using (Complex.imCLM.integral_comp_comm hint_f).symm
  have hre_abs : |z.re| ≤ εb := by
    have hfeq : ∀ y, (fourier n₂ y).re = fourierCos n₂.natAbs y := fun y ↦ by
      rcases Int.natAbs_eq n₂ with h | h
      · conv_lhs => rw [h]
        exact (fourierCos_apply _ _).symm
      · conv_lhs => rw [h]
        rw [fourier_neg, Complex.conj_re, fourierCos_apply]
    rw [hre_z]; simp_rw [hfeq]; exact hcos_le
  have him_abs : |z.im| ≤ εb := by
    rcases Int.natAbs_eq n₂ with h | h
    · have hfeq : ∀ y, (fourier n₂ y).im = fourierSin n₂.natAbs y := fun y ↦ by
        conv_lhs => rw [h]
        exact (fourierSin_apply _ _).symm
      rw [him_z]; simp_rw [hfeq]; exact hsin_le
    · have hfeq : ∀ y, (fourier n₂ y).im = -fourierSin n₂.natAbs y := fun y ↦ by
        conv_lhs => rw [h]
        rw [fourier_neg, Complex.conj_im, fourierSin_apply]
      have hneg_eq : z.im = -((S.card : ℝ)⁻¹ * ∑ j ∈ S, fourierSin n₂.natAbs (u j) -
          ∫ y, fourierSin n₂.natAbs y ∂m) := by
        rw [him_z]; simp_rw [hfeq]; rw [Finset.sum_neg_distrib, integral_neg]; ring
      rw [hneg_eq, abs_neg]; exact hsin_le
  have hsq : z.re ^ 2 + z.im ^ 2 ≤ (Real.sqrt 2 * εb) ^ 2 := by
    have hre2 : z.re ^ 2 ≤ εb ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.re]
    have him2 : z.im ^ 2 ≤ εb ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z.im]
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
  calc ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
    _ ≤ Real.sqrt ((Real.sqrt 2 * εb) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 2 * εb := Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hεb)

end Decomposition

end Papers.arxiv_2408_11178
