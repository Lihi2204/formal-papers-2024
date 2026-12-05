module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volodymyr Braiman, Anatoliy Malyarenko,
   Yuliya Mishura, Yevheniia Anastasiia Rudyk, "Properties of Shannon and R\'{e}nyi entropies of
   the Poisson distribution as the functions of intensity parameter", arXiv:2403.08805 (v1),
   https://arxiv.org/abs/2403.08805. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08805.RenyiMonotonicity

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# By-product Inequalities for Poisson Rényi Entropy (`arXiv:2403.08805`)

Formalization of the termwise derivative of `ψ(α, λ)` with respect to the intensity parameter
`λ > 0`, vanishing of the derivative remainder `R(1, λ)` at `α = 1`, sign determination of
`R(α, λ)` for `0 < α < 1` and `1 < α` from the strict monotonicity of `ψ(α, ·)`, series
splitting of `R(α, λ)`, the resulting by-product series inequalities (indexed over `ℕ+` and over
`ℕ`), termwise non-comparability (Section 4 Remark), and a concrete non-vacuity witness,
following Section 4 of `Poisson.tex` (`arXiv:2403.08805v1`).

## Main declarations

- `Papers.arxiv_2403_08805.hasDerivAt_poissonPsi`,
  `Papers.arxiv_2403_08805.deriv_poissonPsi`.
- `Papers.arxiv_2403_08805.poissonRemainder_one`,
  `Papers.arxiv_2403_08805.poissonRemainder_nonneg_of_lt_one`,
  `Papers.arxiv_2403_08805.poissonRemainder_nonpos_of_one_lt`.
- `Papers.arxiv_2403_08805.summable_byproduct_lhs`,
  `Papers.arxiv_2403_08805.poissonRemainder_eq_sub`,
  `Papers.arxiv_2403_08805.byproduct_ineq_of_lt_one`,
  `Papers.arxiv_2403_08805.byproduct_ineq_of_one_lt`.
- `Papers.arxiv_2403_08805.summable_byproduct_nat_lhs`,
  `Papers.arxiv_2403_08805.poissonRemainder_eq_sub_nat`,
  `Papers.arxiv_2403_08805.byproduct_ineq_nat_of_lt_one`,
  `Papers.arxiv_2403_08805.byproduct_ineq_nat_of_one_lt`.
- `Papers.arxiv_2403_08805.byproduct_pnat_term_lt_of_lt`,
  `Papers.arxiv_2403_08805.byproduct_pnat_term_gt_of_gt`,
  `Papers.arxiv_2403_08805.exists_byproductInequality_witness`.

## Source correspondence

In `Poisson.tex` (`arXiv:2403.08805v1`):
- Section 4 (`\psi'_\lambda(\alpha, \lambda)` and `R(1, \lambda) = 0`):
  `hasDerivAt_poissonPsi`, `deriv_poissonPsi`, `poissonRemainder_one`,
  `poissonRemainder_nonneg_of_lt_one`, `poissonRemainder_nonpos_of_one_lt`.
- Section 4, Lemma 2 (`\label{lem2}`, `\eqref{equi-1}`, `\eqref{equi-2}`):
  `summable_byproduct_lhs`, `poissonRemainder_eq_sub`, `byproduct_ineq_of_lt_one`,
  `byproduct_ineq_of_one_lt`, `summable_byproduct_nat_lhs`, `poissonRemainder_eq_sub_nat`,
  `byproduct_ineq_nat_of_lt_one`, `byproduct_ineq_nat_of_one_lt`.
- Section 4, Remark (termwise non-comparability): `byproduct_pnat_term_lt_of_lt`,
  `byproduct_pnat_term_gt_of_gt`.
- Concrete non-vacuity witness: `exists_byproductInequality_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2403_08805

open scoped BigOperators Topology
open Filter

/-! ### Derivative of `ψ(α, λ)` with respect to `λ` and sign of `R(α, λ)` -/

/-- For `0 < α` and `0 < lam`, `poissonPsi α` is differentiable at `lam` with derivative
`α * Real.exp (-α * lam) * poissonRemainder α lam`. -/
theorem hasDerivAt_poissonPsi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    HasDerivAt (poissonPsi α) (α * Real.exp (-α * lam) * poissonRemainder α lam) lam := by
  let a : ℝ := lam / 2
  let b : ℝ := max lam 1 + 1
  have ha : 0 < a := half_pos hlam
  have hb : 0 < b := by positivity
  have hlam_mem : lam ∈ Set.Ioo a b :=
    ⟨half_lt_self hlam, lt_add_of_le_of_pos (le_max_left _ _) one_pos⟩
  let g : ℕ → ℝ → ℝ := fun k x ↦ x ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α
  let g' : ℕ → ℝ → ℝ :=
    fun k x ↦ (α * (k : ℝ)) * x ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α
  let u : ℕ → ℝ :=
    fun k ↦ (α * a⁻¹) * ((k : ℝ) ^ 1 * b ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α)
  have hu : Summable u := (summable_rpow_div_factorial α hα b hb 1).mul_left (α * a⁻¹)
  have hg : ∀ k x, x ∈ Set.Ioo a b → HasDerivAt (g k) (g' k x) x := by
    intro k x hx
    exact (Real.hasDerivAt_rpow_const (Or.inl (ha.trans hx.1).ne')).div_const _
  have hg' : ∀ k x, x ∈ Set.Ioo a b → ‖g' k x‖ ≤ u k := by
    intro k x hx
    have hx_pos : 0 < x := ha.trans hx.1
    have hnn : 0 ≤ g' k x := by
      dsimp only [g']
      positivity
    rw [Real.norm_of_nonneg hnn]
    have hx_sub : x ^ (α * (k : ℝ) - 1) = x ^ (α * (k : ℝ)) * x⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hx_pos, Real.rpow_neg_one]
    have hpow_le : x ^ (α * (k : ℝ)) ≤ b ^ (α * (k : ℝ)) :=
      Real.rpow_le_rpow hx_pos.le hx.2.le (mul_nonneg hα.le (Nat.cast_nonneg k))
    have hinv_le : x⁻¹ ≤ a⁻¹ := (inv_le_inv₀ hx_pos ha).mpr hx.1.le
    have hx_bound : x ^ (α * (k : ℝ) - 1) ≤ b ^ (α * (k : ℝ)) * a⁻¹ := by
      rw [hx_sub]
      exact mul_le_mul hpow_le hinv_le (inv_nonneg.mpr hx_pos.le)
        (Real.rpow_nonneg hb.le _)
    have hmul_bound :
        (α * (k : ℝ)) * x ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α ≤
          (α * (k : ℝ)) * (b ^ (α * (k : ℝ)) * a⁻¹) / (k.factorial : ℝ) ^ α :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hx_bound (mul_nonneg hα.le (Nat.cast_nonneg k)))
        (Real.rpow_nonneg (Nat.cast_nonneg k.factorial) α)
    refine hmul_bound.trans_eq ?_
    dsimp only [u]
    rw [pow_one]
    ring
  have hglam : Summable (fun k ↦ g k lam) := by
    simpa [g] using summable_rpow_div_factorial α hα lam hlam 0
  have hderiv_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg'
    hlam_mem hglam hlam_mem
  have hsum_g' : Summable (fun k ↦ g' k lam) :=
    hu.of_norm_bounded fun k ↦ hg' k lam hlam_mem
  have hrem_eq :
      α⁻¹ * (∑' k : ℕ, g' k lam) - (∑' k : ℕ, g k lam) = poissonRemainder α lam := by
    rw [← tsum_mul_left, ← (hsum_g'.mul_left α⁻¹).tsum_sub hglam, poissonRemainder_def]
    refine tsum_congr fun k ↦ ?_
    dsimp only [g', g]
    have hlam_pow : lam ^ (α * (k : ℝ)) = lam * lam ^ (α * (k : ℝ) - 1) := by
      calc
        lam ^ (α * (k : ℝ)) = lam ^ (1 + (α * (k : ℝ) - 1)) := by ring_nf
        _ = lam ^ (1 : ℝ) * lam ^ (α * (k : ℝ) - 1) :=
          Real.rpow_add hlam 1 (α * (k : ℝ) - 1)
        _ = lam * lam ^ (α * (k : ℝ) - 1) := by rw [Real.rpow_one]
    rw [hlam_pow]
    field_simp [hα.ne']
  have hfn : poissonPsi α =
      fun x : ℝ ↦ Real.exp (-α * x) * ∑' k : ℕ, g k x := by
    ext x
    exact poissonPsi_def α x
  rw [hfn]
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-α * x)) (Real.exp (-α * lam) * (-α)) lam := by
    simpa using ((hasDerivAt_id lam).const_mul (-α)).exp
  have hmul := hexp.mul hderiv_tsum
  refine hmul.congr_deriv ?_
  rw [← hrem_eq]
  field_simp [hα.ne']
  ring

/-- For `0 < α` and `0 < lam`, `deriv (poissonPsi α) lam` equals
`α * Real.exp (-α * lam) * poissonRemainder α lam`. -/
theorem deriv_poissonPsi {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    deriv (poissonPsi α) lam = α * Real.exp (-α * lam) * poissonRemainder α lam :=
  (hasDerivAt_poissonPsi hα hlam).deriv

/-- At `α = 1`, the derivative remainder `poissonRemainder 1 lam` vanishes for `0 < lam`. -/
theorem poissonRemainder_one {lam : ℝ} (hlam : 0 < lam) :
    poissonRemainder 1 lam = 0 := by
  have hev : poissonPsi 1 =ᶠ[𝓝 lam] fun _ : ℝ ↦ (1 : ℝ) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds hlam) fun x hx ↦ poissonPsi_one x hx
  have hd0 : deriv (poissonPsi 1) lam = 0 :=
    ((hasDerivAt_const lam (1 : ℝ)).congr_of_eventuallyEq hev).deriv
  rw [deriv_poissonPsi zero_lt_one hlam] at hd0
  have hpos : 0 < 1 * Real.exp (-(1 : ℝ) * lam) := by positivity
  exact (mul_eq_zero.mp hd0).resolve_left hpos.ne'

private lemma slope_poissonPsi_eventually {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (∀ y ∈ Set.Ioi (0 : ℝ), y ≠ lam →
      (α < 1 → 0 ≤ slope (poissonPsi α) lam y) ∧
      (1 < α → slope (poissonPsi α) lam y ≤ 0)) := by
  intro y hy hne
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hden : y - lam < 0 := sub_neg.mpr hlt
    refine ⟨fun hα1 ↦ ?_, fun hα1 ↦ ?_⟩
    · have hle : poissonPsi α y ≤ poissonPsi α lam :=
        (strictMonoOn_poissonPsi hα hα1).monotoneOn hy hlam hlt.le
      exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) hden.le
    · have hle : poissonPsi α lam ≤ poissonPsi α y :=
        (strictAntiOn_poissonPsi hα1).antitoneOn hy hlam hlt.le
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) hden.le
  · have hden : 0 < y - lam := sub_pos.mpr hlt
    refine ⟨fun hα1 ↦ ?_, fun hα1 ↦ ?_⟩
    · have hle : poissonPsi α lam ≤ poissonPsi α y :=
        (strictMonoOn_poissonPsi hα hα1).monotoneOn hlam hy hlt.le
      exact div_nonneg (sub_nonneg.mpr hle) hden.le
    · have hle : poissonPsi α y ≤ poissonPsi α lam :=
        (strictAntiOn_poissonPsi hα1).antitoneOn hlam hy hlt.le
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hden.le

/-- For `0 < α < 1` and `0 < lam`, the derivative remainder `poissonRemainder α lam` is
nonnegative. -/
theorem poissonRemainder_nonneg_of_lt_one {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) : 0 ≤ poissonRemainder α lam := by
  have htend := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_poissonPsi hα0 hlam)
  have hev : ∀ᶠ y in 𝓝[≠] lam, (0 : ℝ) ≤ slope (poissonPsi α) lam y := by
    have hmem : Set.Ioi (0 : ℝ) ∩ {lam}ᶜ ∈ 𝓝[≠] lam :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlam)) self_mem_nhdsWithin
    refine Filter.eventually_of_mem hmem fun y hy ↦ ?_
    exact (slope_poissonPsi_eventually hα0 hlam y hy.1 hy.2).1 hα1
  have hd_nn : 0 ≤ α * Real.exp (-α * lam) * poissonRemainder α lam :=
    ge_of_tendsto htend hev
  have hpos : 0 < α * Real.exp (-α * lam) := by positivity
  exact nonneg_of_mul_nonneg_right hd_nn hpos

/-- For `1 < α` and `0 < lam`, the derivative remainder `poissonRemainder α lam` is
nonpositive. -/
theorem poissonRemainder_nonpos_of_one_lt {α lam : ℝ} (hα : 1 < α) (hlam : 0 < lam) :
    poissonRemainder α lam ≤ 0 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have htend := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_poissonPsi hα0 hlam)
  have hev : ∀ᶠ y in 𝓝[≠] lam, slope (poissonPsi α) lam y ≤ (0 : ℝ) := by
    have hmem : Set.Ioi (0 : ℝ) ∩ {lam}ᶜ ∈ 𝓝[≠] lam :=
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlam)) self_mem_nhdsWithin
    refine Filter.eventually_of_mem hmem fun y hy ↦ ?_
    exact (slope_poissonPsi_eventually hα0 hlam y hy.1 hy.2).2 hα
  have hd_np : α * Real.exp (-α * lam) * poissonRemainder α lam ≤ 0 :=
    le_of_tendsto htend hev
  have hpos : 0 < α * Real.exp (-α * lam) := by positivity
  exact nonpos_of_mul_nonpos_right hd_np hpos

/-! ### Series splitting and by-product inequalities (`ℕ+`-indexed and `ℕ`-indexed) -/

private lemma byproduct_pnat_term_eq {α lam : ℝ} (k : ℕ+) :
    (k : ℝ) * lam ^ (α * (k : ℝ) - 1) / ((k : ℕ).factorial : ℝ) ^ α =
      lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr k.pos
  have hk_eq : (k : ℕ) = ((k : ℕ) - 1) + 1 := (Nat.sub_add_cancel k.pos).symm
  have hfac : (((k : ℕ).factorial : ℝ)) = (k : ℝ) * (((k : ℕ) - 1).factorial : ℝ) := by
    conv_lhs => rw [hk_eq, Nat.factorial_succ]
    push_cast
    rw [Nat.cast_sub k.pos, Nat.cast_one]
    ring
  have hfac_rpow :
      (((k : ℕ).factorial : ℝ)) ^ α = (k : ℝ) ^ α * (((k : ℕ) - 1).factorial : ℝ) ^ α := by
    rw [hfac, Real.mul_rpow hk_pos.le (Nat.cast_nonneg _)]
  have hk_rpow : (k : ℝ) / (k : ℝ) ^ α = (k : ℝ) ^ (1 - α) := by
    rw [sub_eq_add_neg, Real.rpow_add hk_pos, Real.rpow_one, Real.rpow_neg hk_pos.le,
      div_eq_mul_inv]
  rw [hfac_rpow]
  calc
    (k : ℝ) * lam ^ (α * (k : ℝ) - 1) / ((k : ℝ) ^ α * (((k : ℕ) - 1).factorial : ℝ) ^ α)
      = lam ^ (α * (k : ℝ) - 1) * ((k : ℝ) / (k : ℝ) ^ α) /
          (((k : ℕ) - 1).factorial : ℝ) ^ α := by ring
    _ = lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α := by
        rw [hk_rpow]

private lemma summable_nat_mul_rpow_sub_one_div_factorial {α lam : ℝ} (hα : 0 < α)
    (hlam : 0 < lam) :
    Summable (fun k : ℕ ↦ (k : ℝ) * lam ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α) := by
  have hbase := (summable_rpow_div_factorial α hα lam hlam 1).mul_left lam⁻¹
  refine hbase.congr fun k ↦ ?_
  have hpow : lam ^ (α * (k : ℝ) - 1) = lam⁻¹ * lam ^ (α * (k : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hlam, Real.rpow_neg_one, mul_comm]
  rw [pow_one, hpow]
  ring

/-- For `0 < α` and `0 < lam`, the `ℕ+`-indexed series
`lam ^ (α * k - 1) * k ^ (1 - α) / ((k - 1)!) ^ α` is summable. -/
theorem summable_byproduct_lhs {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Summable (fun k : ℕ+ ↦
      lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α) := by
  have hsub := (summable_nat_mul_rpow_sub_one_div_factorial hα hlam).comp_injective
    (Subtype.coe_injective : Function.Injective (fun k : ℕ+ ↦ (k : ℕ)))
  exact hsub.congr fun k ↦ byproduct_pnat_term_eq k

/-- Splitting `poissonRemainder α lam` into the difference of the `ℕ+`-indexed and `ℕ`-indexed
series for `0 < α` and `0 < lam`. -/
theorem poissonRemainder_eq_sub {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    poissonRemainder α lam =
      (∑' k : ℕ+,
        lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α) -
      ∑' k : ℕ, lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α := by
  let f₁ : ℕ → ℝ := fun k ↦ (k : ℝ) * lam ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α
  let f₂ : ℕ → ℝ := fun k ↦ lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α
  have hf₁ : Summable f₁ := summable_nat_mul_rpow_sub_one_div_factorial hα hlam
  have hf₂ : Summable f₂ := by simpa [f₂] using summable_rpow_div_factorial α hα lam hlam 0
  have hsub_eq :
      (fun k : ℕ ↦ ((k : ℝ) - lam) * lam ^ (α * (k : ℝ) - 1) / (k.factorial : ℝ) ^ α) =
        fun k : ℕ ↦ f₁ k - f₂ k := by
    ext k
    dsimp only [f₁, f₂]
    have hlam_pow : lam * lam ^ (α * (k : ℝ) - 1) = lam ^ (α * (k : ℝ)) := by
      calc
        lam * lam ^ (α * (k : ℝ) - 1) = lam ^ (1 : ℝ) * lam ^ (α * (k : ℝ) - 1) := by
          rw [Real.rpow_one]
        _ = lam ^ (1 + (α * (k : ℝ) - 1)) :=
          (Real.rpow_add hlam 1 (α * (k : ℝ) - 1)).symm
        _ = lam ^ (α * (k : ℝ)) := by ring_nf
    rw [sub_mul, sub_div, hlam_pow]
  have hpnat :
      (∑' k : ℕ, f₁ k) =
        ∑' k : ℕ+,
          lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α := by
    rw [hf₁.tsum_eq_zero_add]
    have h0 : f₁ 0 = 0 := by simp [f₁]
    rw [h0, zero_add, ← Equiv.pnatEquivNat.symm.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    exact byproduct_pnat_term_eq (Equiv.pnatEquivNat.symm k)
  rw [poissonRemainder_def, hsub_eq, hf₁.tsum_sub hf₂, hpnat]

/-- Section 4, Lemma 2 (`\label{lem2}`, `\eqref{equi-1}`): for `0 < lam` and `0 < α < 1`, the
`ℕ`-indexed power-factorial series is bounded above by the `ℕ+`-indexed by-product series. -/
theorem byproduct_ineq_of_lt_one {lam α : ℝ} (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1) :
    ∑' k : ℕ, lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α ≤
      ∑' k : ℕ+,
        lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α := by
  have hnn := poissonRemainder_nonneg_of_lt_one hα0 hα1 hlam
  rw [poissonRemainder_eq_sub hα0 hlam] at hnn
  exact sub_nonneg.mp hnn

/-- Section 4, Lemma 2 (`\label{lem2}`, `\eqref{equi-2}`): for `0 < lam` and `1 < α`, the
`ℕ+`-indexed by-product series is bounded above by the `ℕ`-indexed power-factorial series. -/
theorem byproduct_ineq_of_one_lt {lam α : ℝ} (hlam : 0 < lam) (hα : 1 < α) :
    ∑' k : ℕ+,
        lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α ≤
      ∑' k : ℕ, lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α := by
  have hnp := poissonRemainder_nonpos_of_one_lt hα hlam
  rw [poissonRemainder_eq_sub (zero_lt_one.trans hα) hlam] at hnp
  exact sub_nonpos.mp hnp

private lemma tsum_pnat_byproduct_eq_nat (α lam : ℝ) :
    (∑' k : ℕ+,
      lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α) =
      ∑' k : ℕ,
        lam ^ (α * ((k : ℝ) + 1) - 1) * ((k : ℝ) + 1) ^ (1 - α) / (k.factorial : ℝ) ^ α := by
  rw [← Equiv.pnatEquivNat.symm.tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp [Nat.cast_add, Nat.cast_one]

/-- Shifted `ℕ`-indexed summability: for `0 < α` and `0 < lam`,
`lam ^ (α * (k + 1) - 1) * (k + 1) ^ (1 - α) / (k!) ^ α` is summable over `k : ℕ`. -/
theorem summable_byproduct_nat_lhs {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Summable (fun k : ℕ ↦
      lam ^ (α * ((k : ℝ) + 1) - 1) * ((k : ℝ) + 1) ^ (1 - α) / (k.factorial : ℝ) ^ α) := by
  have hsum := (Equiv.pnatEquivNat.symm.summable_iff).mpr (summable_byproduct_lhs hα hlam)
  refine hsum.congr fun k ↦ ?_
  simp [Nat.cast_add, Nat.cast_one]

/-- Shifted `ℕ`-indexed splitting of `poissonRemainder α lam` for `0 < α` and `0 < lam`. -/
theorem poissonRemainder_eq_sub_nat {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    poissonRemainder α lam =
      (∑' k : ℕ,
        lam ^ (α * ((k : ℝ) + 1) - 1) * ((k : ℝ) + 1) ^ (1 - α) / (k.factorial : ℝ) ^ α) -
      ∑' k : ℕ, lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α := by
  rw [poissonRemainder_eq_sub hα hlam, tsum_pnat_byproduct_eq_nat]

/-- Shifted `ℕ`-indexed by-product inequality for `0 < lam` and `0 < α < 1`. -/
theorem byproduct_ineq_nat_of_lt_one {lam α : ℝ} (hlam : 0 < lam) (hα0 : 0 < α) (hα1 : α < 1) :
    ∑' k : ℕ, lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α ≤
      ∑' k : ℕ,
        lam ^ (α * ((k : ℝ) + 1) - 1) * ((k : ℝ) + 1) ^ (1 - α) / (k.factorial : ℝ) ^ α := by
  rw [← tsum_pnat_byproduct_eq_nat]
  exact byproduct_ineq_of_lt_one hlam hα0 hα1

/-- Shifted `ℕ`-indexed by-product inequality for `0 < lam` and `1 < α`. -/
theorem byproduct_ineq_nat_of_one_lt {lam α : ℝ} (hlam : 0 < lam) (hα : 1 < α) :
    ∑' k : ℕ,
        lam ^ (α * ((k : ℝ) + 1) - 1) * ((k : ℝ) + 1) ^ (1 - α) / (k.factorial : ℝ) ^ α ≤
      ∑' k : ℕ, lam ^ (α * (k : ℝ)) / (k.factorial : ℝ) ^ α := by
  rw [← tsum_pnat_byproduct_eq_nat]
  exact byproduct_ineq_of_one_lt hlam hα

/-- Section 4 Remark (termwise non-comparability when `k < lam`): for `0 < lam`, `α : ℝ`, and
`k : ℕ+` with `(k : ℝ) < lam`, the `k`-th term of the `ℕ+`-indexed by-product series is strictly
smaller than the `k`-th term of the power-factorial series. -/
theorem byproduct_pnat_term_lt_of_lt {α lam : ℝ} (hlam : 0 < lam) {k : ℕ+}
    (hk : (k : ℝ) < lam) :
    lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α <
      lam ^ (α * (k : ℝ)) / ((k : ℕ).factorial : ℝ) ^ α := by
  rw [← byproduct_pnat_term_eq k]
  have hpow : lam ^ (α * (k : ℝ)) = lam * lam ^ (α * (k : ℝ) - 1) := by
    calc
      lam ^ (α * (k : ℝ)) = lam ^ (1 + (α * (k : ℝ) - 1)) := by ring_nf
      _ = lam ^ (1 : ℝ) * lam ^ (α * (k : ℝ) - 1) := Real.rpow_add hlam 1 (α * (k : ℝ) - 1)
      _ = lam * lam ^ (α * (k : ℝ) - 1) := by rw [Real.rpow_one]
  have hpos : 0 < lam ^ (α * (k : ℝ) - 1) / ((k : ℕ).factorial : ℝ) ^ α := by positivity
  rw [hpow, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_right hk hpos

/-- Section 4 Remark (termwise non-comparability when `lam < k`): for `0 < lam`, `α : ℝ`, and
`k : ℕ+` with `lam < (k : ℝ)`, the `k`-th term of the power-factorial series is strictly smaller
than the `k`-th term of the `ℕ+`-indexed by-product series. -/
theorem byproduct_pnat_term_gt_of_gt {α lam : ℝ} (hlam : 0 < lam) {k : ℕ+}
    (hk : lam < (k : ℝ)) :
    lam ^ (α * (k : ℝ)) / ((k : ℕ).factorial : ℝ) ^ α <
      lam ^ (α * (k : ℝ) - 1) * (k : ℝ) ^ (1 - α) / (((k : ℕ) - 1).factorial : ℝ) ^ α := by
  rw [← byproduct_pnat_term_eq k]
  have hpow : lam ^ (α * (k : ℝ)) = lam * lam ^ (α * (k : ℝ) - 1) := by
    calc
      lam ^ (α * (k : ℝ)) = lam ^ (1 + (α * (k : ℝ) - 1)) := by ring_nf
      _ = lam ^ (1 : ℝ) * lam ^ (α * (k : ℝ) - 1) := Real.rpow_add hlam 1 (α * (k : ℝ) - 1)
      _ = lam * lam ^ (α * (k : ℝ) - 1) := by rw [Real.rpow_one]
  have hpos : 0 < lam ^ (α * (k : ℝ) - 1) / ((k : ℕ).factorial : ℝ) ^ α := by positivity
  rw [hpow, mul_div_assoc, mul_div_assoc]
  exact mul_lt_mul_of_pos_right hk hpos

/-- Concrete non-vacuity witness instantiating `poissonRemainder 1 1 = 0`, the sign of
`poissonRemainder`, the by-product inequalities at `lam = 1` in both regimes `α = 1 / 2` and
`α = 2`, and termwise direction reversal at `lam = 3 / 2` between `k = 1` and `k = 2`. -/
theorem exists_byproductInequality_witness :
    poissonRemainder 1 1 = 0 ∧
      0 ≤ poissonRemainder (1 / 2) 1 ∧
      poissonRemainder 2 1 ≤ 0 ∧
      (∑' k : ℕ, (1 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ)) / (k.factorial : ℝ) ^ (1 / 2 : ℝ) ≤
        ∑' k : ℕ+,
          (1 : ℝ) ^ ((1 / 2 : ℝ) * (k : ℝ) - 1) * (k : ℝ) ^ (1 - (1 / 2 : ℝ)) /
            (((k : ℕ) - 1).factorial : ℝ) ^ (1 / 2 : ℝ)) ∧
      (∑' k : ℕ+,
        (1 : ℝ) ^ ((2 : ℝ) * (k : ℝ) - 1) * (k : ℝ) ^ (1 - (2 : ℝ)) /
          (((k : ℕ) - 1).factorial : ℝ) ^ (2 : ℝ) ≤
        ∑' k : ℕ, (1 : ℝ) ^ ((2 : ℝ) * (k : ℝ)) / (k.factorial : ℝ) ^ (2 : ℝ)) ∧
      ((3 / 2 : ℝ) ^ ((1 / 2 : ℝ) * ((1 : ℕ+) : ℝ) - 1) * ((1 : ℕ+) : ℝ) ^ (1 - (1 / 2 : ℝ)) /
          (((1 : ℕ) - 1).factorial : ℝ) ^ (1 / 2 : ℝ) <
        (3 / 2 : ℝ) ^ ((1 / 2 : ℝ) * ((1 : ℕ+) : ℝ)) / ((1 : ℕ).factorial : ℝ) ^ (1 / 2 : ℝ)) ∧
      ((3 / 2 : ℝ) ^ ((1 / 2 : ℝ) * ((2 : ℕ+) : ℝ)) / ((2 : ℕ).factorial : ℝ) ^ (1 / 2 : ℝ) <
        (3 / 2 : ℝ) ^ ((1 / 2 : ℝ) * ((2 : ℕ+) : ℝ) - 1) * ((2 : ℕ+) : ℝ) ^ (1 - (1 / 2 : ℝ)) /
          (((2 : ℕ) - 1).factorial : ℝ) ^ (1 / 2 : ℝ)) :=
  ⟨poissonRemainder_one zero_lt_one,
    poissonRemainder_nonneg_of_lt_one (by norm_num) (by norm_num) zero_lt_one,
    poissonRemainder_nonpos_of_one_lt (by norm_num) zero_lt_one,
    byproduct_ineq_of_lt_one zero_lt_one (by norm_num) (by norm_num),
    byproduct_ineq_of_one_lt zero_lt_one (by norm_num),
    byproduct_pnat_term_lt_of_lt (by norm_num) (k := 1) (by norm_num),
    byproduct_pnat_term_gt_of_gt (by norm_num) (k := 2) (by norm_num)⟩

end Papers.arxiv_2403_08805
