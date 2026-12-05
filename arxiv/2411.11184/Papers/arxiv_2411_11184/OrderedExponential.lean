module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "A Lie group corresponding
   to the free Lie algebra and its universality", arXiv:2411.11184,
   https://arxiv.org/abs/2411.11184. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2411_11184.FormalGroup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Ordered Exponentials in the Formal Free Lie Group

This module formalizes §1.5 of Yury A. Neretin, *A Lie group corresponding to the free Lie algebra
and its universality* (`arXiv:2411.11184`): left logarithmic derivatives of differentiable paths
in $\overline{\mathrm{Fr}}_n$ (Proposition 1.5, eq. (1.6)), ordered exponentials solving the
Cauchy and Volterra equations (Proposition 1.6 (a)–(b), eqs. (1.7)–(1.9)), and constant,
piecewise-constant, and shifted evaluation formulas.

## Main declarations

- `Papers.arxiv_2411_11184.hasDerivWithinAt_iff_forall_coeff`,
  `Papers.arxiv_2411_11184.hasDerivAt_iff_forall_coeff`,
  `Papers.arxiv_2411_11184.forall_hasDerivWithinAt_homogPart_iff`,
  `Papers.arxiv_2411_11184.forall_hasDerivAt_homogPart_iff`: Fréchet, homogeneous-component,
  and coefficientwise differentiability equivalences.
- `Papers.arxiv_2411_11184.derivWithin_left_log_mem_frComplete`,
  `Papers.arxiv_2411_11184.deriv_left_log_mem_frComplete`,
  `Papers.arxiv_2411_11184.deriv_left_log_mem_frComplete_of_forall`,
  `Papers.arxiv_2411_11184.proposition_1_5`: Proposition 1.5 (`pr:derivative`, eq. `eq:qq-prime`).
- `Papers.arxiv_2411_11184.orderedExp`, `Papers.arxiv_2411_11184.orderedExp_zero`,
  `Papers.arxiv_2411_11184.coeff_orderedExp_eq_integral`,
  `Papers.arxiv_2411_11184.orderedExp_absolutelyContinuous`,
  `Papers.arxiv_2411_11184.orderedExp_continuousOn`,
  `Papers.arxiv_2411_11184.orderedExp_volterra`,
  `Papers.arxiv_2411_11184.orderedExp_ae_hasDerivAt`,
  `Papers.arxiv_2411_11184.orderedExp_mem_FrCompleteSet`,
  `Papers.arxiv_2411_11184.orderedExp_unique_absolutelyContinuous`,
  `Papers.arxiv_2411_11184.orderedExp_unique_continuous_volterra`,
  `Papers.arxiv_2411_11184.proposition_1_6_a`, `Papers.arxiv_2411_11184.proposition_1_6_b`:
  Proposition 1.6 (`pr:ordered` (a)–(b), eqs. `eq:cauchy`, `eq:cauchy2`, `eq:volterra`).
- `Papers.arxiv_2411_11184.hasDerivAt_coeff_seriesExp_smul`,
  `Papers.arxiv_2411_11184.orderedExp_const`,
  `Papers.arxiv_2411_11184.eq_mul_seriesExp_of_volterra_const`,
  `Papers.arxiv_2411_11184.orderedExp_eq_mul_seriesExp_of_eqOn_Ioo`,
  `Papers.arxiv_2411_11184.orderedExp_piecewise_const`,
  `Papers.arxiv_2411_11184.orderedExp_shift`: constant, piecewise-constant, and shifted formulas.

## Source correspondence

- §1.5 (`arXiv:2411.11184`, `main.tex:681-820`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2411_11184

@[instance_reducible]
private def decidableEqWordOE (n : ℕ) : DecidableEq (Word n) :=
  fun α β ↦ decidable_of_iff (α.toList = β.toList) FreeMonoid.ext_iff.symm

attribute [local instance] decidableEqWordOE

/-! ### Differentiability in $\overline{\mathrm{Afr}}_n$ and Proposition 1.5 -/

private theorem hasDerivAtFilter_iff_forall_coeff {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {t₀ : ℝ} {L : Filter ℝ} :
    HasDerivAtFilter q q' (L ×ˢ pure t₀) ↔
      ∀ α : Word n, HasDerivAtFilter (fun t ↦ coeff α (q t)) (coeff α q') (L ×ˢ pure t₀) := by
  have h0 : ∀ᶠ p : ℝ × ℝ in L ×ˢ pure t₀,
      p.1 - p.2 = 0 → q p.1 - q p.2 - (p.1 - p.2) • q' = 0 :=
    Filter.Eventually.of_forall fun p hp ↦ by simp [sub_eq_zero.mp hp]
  have h0c : ∀ α : Word n, ∀ᶠ p : ℝ × ℝ in L ×ˢ pure t₀,
      p.1 - p.2 = 0 → coeff α (q p.1) - coeff α (q p.2) - (p.1 - p.2) • coeff α q' = 0 :=
    fun _ ↦ Filter.Eventually.of_forall fun p hp ↦ by simp [sub_eq_zero.mp hp]
  simp only [HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply]
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul h0]
  simp_rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul (h0c _)]
  rw [tendsto_iff_forall_coeff]
  exact forall_congr' fun α ↦ by simp only [coeff_smul, coeff_sub, coeff_zero, smul_eq_mul]

private theorem hasDerivAtFilter_homogPart_iff {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {t₀ : ℝ} {L : Filter ℝ} (j : ℕ) :
    HasDerivAtFilter (fun t ↦ homogPart j (q t)) (homogPart j q') (L ×ˢ pure t₀) ↔
      ∀ α : Word n, wordLength α = j →
        HasDerivAtFilter (fun t ↦ coeff α (q t)) (coeff α q') (L ×ˢ pure t₀) := by
  rw [hasDerivAtFilter_iff_forall_coeff]
  refine ⟨fun h α hα ↦ by simpa only [coeff_homogPart_of_eq hα] using h α, fun h α ↦ ?_⟩
  by_cases hα : wordLength α = j
  · simpa only [coeff_homogPart_of_eq hα] using h α hα
  · simp only [coeff_homogPart_of_ne hα]; exact hasDerivAtFilter_const (L ×ˢ pure t₀) (0 : ℝ)

/-- Differentiability within `s` in $\overline{\mathrm{Afr}}_n$ matches coefficientwise
differentiability within `s`. -/
theorem hasDerivWithinAt_iff_forall_coeff {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {s : Set ℝ} {t₀ : ℝ} :
    HasDerivWithinAt q q' s t₀ ↔
      ∀ α : Word n, HasDerivWithinAt (fun t ↦ coeff α (q t)) (coeff α q') s t₀ :=
  hasDerivAtFilter_iff_forall_coeff

/-- Differentiability in $\overline{\mathrm{Afr}}_n$ matches coefficientwise differentiability. -/
theorem hasDerivAt_iff_forall_coeff {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {t₀ : ℝ} :
    HasDerivAt q q' t₀ ↔
      ∀ α : Word n, HasDerivAt (fun t ↦ coeff α (q t)) (coeff α q') t₀ :=
  hasDerivAtFilter_iff_forall_coeff

/-- Differentiability within `s` of `t ↦ homogPart j (q t)` matches differentiability of
`coeff α (q t)` on words of length `j`. -/
theorem hasDerivWithinAt_homogPart_iff {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {s : Set ℝ} {t₀ : ℝ} (j : ℕ) :
    HasDerivWithinAt (fun t ↦ homogPart j (q t)) (homogPart j q') s t₀ ↔
      ∀ α : Word n, wordLength α = j →
        HasDerivWithinAt (fun t ↦ coeff α (q t)) (coeff α q') s t₀ :=
  hasDerivAtFilter_homogPart_iff j

/-- Differentiability of `t ↦ homogPart j (q t)` matches differentiability of `coeff α (q t)` on
words of length `j`. -/
theorem hasDerivAt_homogPart_iff {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {t₀ : ℝ} (j : ℕ) :
    HasDerivAt (fun t ↦ homogPart j (q t)) (homogPart j q') t₀ ↔
      ∀ α : Word n, wordLength α = j →
        HasDerivAt (fun t ↦ coeff α (q t)) (coeff α q') t₀ :=
  hasDerivAtFilter_homogPart_iff j

/-- Differentiability within `s` of all homogeneous components $q^{[j]}(t)$ matches
coefficientwise differentiability within `s`. -/
theorem forall_hasDerivWithinAt_homogPart_iff {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {s : Set ℝ} {t₀ : ℝ} :
    (∀ j : ℕ, HasDerivWithinAt (fun t ↦ homogPart j (q t)) (homogPart j q') s t₀) ↔
      ∀ α : Word n, HasDerivWithinAt (fun t ↦ coeff α (q t)) (coeff α q') s t₀ := by
  simp_rw [hasDerivWithinAt_homogPart_iff]
  exact ⟨fun h α ↦ h (wordLength α) α rfl, fun h _ α _ ↦ h α⟩

/-- Differentiability of all homogeneous components $q^{[j]}(t)$ matches coefficientwise
differentiability. -/
theorem forall_hasDerivAt_homogPart_iff {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {t₀ : ℝ} :
    (∀ j : ℕ, HasDerivAt (fun t ↦ homogPart j (q t)) (homogPart j q') t₀) ↔
      ∀ α : Word n, HasDerivAt (fun t ↦ coeff α (q t)) (coeff α q') t₀ := by
  simp_rw [hasDerivAt_homogPart_iff]
  exact ⟨fun h α ↦ h (wordLength α) α rfl, fun h _ α _ ↦ h α⟩

/-- Proposition 1.5 (`pr:derivative`, eq. `eq:qq-prime`), within-set version: if `q` takes values
in $\overline{\mathrm{Fr}}_n$ on `s`, `UniqueDiffWithinAt ℝ s t₀`, and each coefficient
`t ↦ coeff α (q t)` has derivative `coeff α q'` within `s` at `t₀`, then
$q(t_0)^{-1} q'(t_0) = q(t_0)^\circ q'(t_0) \in \overline{\mathfrak{fr}}_n$. -/
theorem derivWithin_left_log_mem_frComplete {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {s : Set ℝ} {t₀ : ℝ}
    (hs : UniqueDiffWithinAt ℝ s t₀) (hq : ∀ t ∈ s, q t ∈ FrCompleteSet n)
    (hd : ∀ α : Word n, HasDerivWithinAt (fun t ↦ coeff α (q t)) (coeff α q') s t₀) :
    starCirc (q t₀) * q' ∈ frComplete n := by
  have hcont : Filter.Tendsto q (𝓝[s] t₀) (𝓝 (q t₀)) :=
    tendsto_iff_forall_coeff.mpr fun α ↦ (hd α).continuousWithinAt
  have _ : (𝓝[s] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs.mem_closure
  have hq0 : q t₀ ∈ FrCompleteSet n :=
    (isClosed_FrCompleteSet n).mem_of_tendsto hcont
      (Filter.eventually_of_mem self_mem_nhdsWithin hq)
  have hcop_q' : coproductComplete n q' = tmulComplete q' (q t₀) + tmulComplete (q t₀) q' := by
    ext α β
    have hL : HasDerivWithinAt (fun t ↦ tensorCoeff α β (coproductComplete n (q t)))
        (tensorCoeff α β (coproductComplete n q')) s t₀ := by
      simp_rw [tensorCoeff_coproductComplete]
      exact HasDerivWithinAt.fun_sum fun μ _ ↦ (hd μ).mul_const _
    have hR : HasDerivWithinAt (fun t ↦ coeff α (q t) * coeff β (q t))
        (tensorCoeff α β (tmulComplete q' (q t₀) + tmulComplete (q t₀) q')) s t₀ := by
      simpa only [tensorCoeff_add, tensorCoeff_tmulComplete] using (hd α).fun_mul (hd β)
    have hEqOn : ∀ t ∈ s, coeff α (q t) * coeff β (q t) =
        tensorCoeff α β (coproductComplete n (q t)) := fun t ht ↦ by
      rw [(mem_FrCompleteSet_iff_coeff_one_and_coproduct.mp (hq t ht)).2, tensorCoeff_tmulComplete]
    have hEq0 : coeff α (q t₀) * coeff β (q t₀) = tensorCoeff α β (coproductComplete n (q t₀)) := by
      rw [(mem_FrCompleteSet_iff_coeff_one_and_coproduct.mp hq0).2, tensorCoeff_tmulComplete]
    exact hs.eq_deriv s (hL.congr hEqOn hEq0) hR
  rw [mem_frComplete_iff_coproduct, map_mul,
    (mem_FrCompleteSet_iff_coeff_one_and_coproduct.mp (starCirc_mem_FrCompleteSet hq0)).2,
    hcop_q', mul_add, tmulComplete_mul_tmulComplete, tmulComplete_mul_tmulComplete,
    starCirc_mul_of_mem_FrCompleteSet hq0]

/-- Proposition 1.5 (`pr:derivative`, eq. `eq:qq-prime`): if $q(t) \in \overline{\mathrm{Fr}}_n$
near $t_0$ and each coefficient $c_\alpha(q(t))$ has derivative $c_\alpha(q')$ at $t_0$, then
$q(t_0)^\circ q' \in \overline{\mathfrak{fr}}_n$. -/
theorem deriv_left_log_mem_frComplete {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {t₀ : ℝ}
    (hq : ∀ᶠ t in 𝓝 t₀, q t ∈ FrCompleteSet n)
    (hd : ∀ α : Word n, HasDerivAt (fun t ↦ coeff α (q t)) (coeff α q') t₀) :
    starCirc (q t₀) * q' ∈ frComplete n :=
  derivWithin_left_log_mem_frComplete (s := {t | q t ∈ FrCompleteSet n})
    (uniqueDiffWithinAt_of_mem_nhds hq) (fun _ ht ↦ ht) fun α ↦ (hd α).hasDerivWithinAt

/-- Convenience corollary of Proposition 1.5 when $q(t) \in \overline{\mathrm{Fr}}_n$ for all
$t \in \mathbb{R}$. -/
theorem deriv_left_log_mem_frComplete_of_forall {n : ℕ} {q : ℝ → AfrComplete n}
    {q' : AfrComplete n} {t₀ : ℝ} (hq : ∀ t : ℝ, q t ∈ FrCompleteSet n)
    (hd : ∀ α : Word n, HasDerivAt (fun t ↦ coeff α (q t)) (coeff α q') t₀) :
    starCirc (q t₀) * q' ∈ frComplete n :=
  deriv_left_log_mem_frComplete (Filter.Eventually.of_forall hq) hd

/-- Proposition 1.5 (`pr:derivative`, eq. `eq:qq-prime`) stated directly in terms of
differentiability of the homogeneous components $q^{[j]}(t)$. -/
theorem proposition_1_5 {n : ℕ} {q : ℝ → AfrComplete n} {q' : AfrComplete n} {t₀ : ℝ}
    (hq : ∀ᶠ t in 𝓝 t₀, q t ∈ FrCompleteSet n)
    (hd : ∀ j : ℕ, HasDerivAt (fun t ↦ homogPart j (q t)) (homogPart j q') t₀) :
    starCirc (q t₀) * q' ∈ frComplete n :=
  deriv_left_log_mem_frComplete hq (forall_hasDerivAt_homogPart_iff.mp hd)

/-! ### The ordered exponential $\mathcal{E}[\gamma; t]$ and Proposition 1.6 -/

private theorem wordLength_fst_lt_of_mem_mulAntidiagonal {n : ℕ} {α : Word n}
    {uv : Word n × Word n} (huv : uv ∈ Finset.mulAntidiagonal α) (h2 : uv.2 ≠ 1) :
    wordLength uv.1 < wordLength α := by
  have hlen : wordLength uv.1 + wordLength uv.2 = wordLength α := by
    rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv]
  have hpos : 0 < wordLength uv.2 := Nat.pos_of_ne_zero (mt wordLength_eq_zero.mp h2)
  omega

private def orderedExpCoeff {n : ℕ} (γ : ℝ → AfrComplete n) (α : Word n) : ℝ → ℝ :=
  if α = 1 then fun _ ↦ 1
  else fun t ↦
    ∫ τ in (0 : ℝ)..t,
      ∑ uv ∈ (Finset.mulAntidiagonal α).attach,
        if _h : uv.1.2 = 1 then 0
        else orderedExpCoeff γ uv.1.1 τ * coeff uv.1.2 (γ τ)
termination_by wordLength α
decreasing_by exact wordLength_fst_lt_of_mem_mulAntidiagonal uv.2 _h

/-- The ordered exponential $\mathcal{E}[\gamma; t] \in \overline{\mathrm{Afr}}_n$ defined
recursively by word length via iterated Volterra integration. -/
def orderedExp {n : ℕ} (γ : ℝ → AfrComplete n) (t : ℝ) : AfrComplete n :=
  ofCoeff n fun α ↦ orderedExpCoeff γ α t

@[simp]
theorem coeff_one_orderedExp {n : ℕ} (γ : ℝ → AfrComplete n) (t : ℝ) :
    coeff (1 : Word n) (orderedExp γ t) = 1 := by
  simp only [orderedExp, coeff_ofCoeff]; rw [orderedExpCoeff]; simp

@[simp]
theorem orderedExp_zero {n : ℕ} (γ : ℝ → AfrComplete n) : orderedExp γ 0 = 1 := by
  ext α
  rw [orderedExp, coeff_ofCoeff, coeff_one_eq_ite, orderedExpCoeff]
  split_ifs with hα
  · rfl
  · exact intervalIntegral.integral_same

private theorem coeff_orderedExp_of_ne {n : ℕ} (γ : ℝ → AfrComplete n) {α : Word n}
    (hα : α ≠ 1) (t : ℝ) :
    coeff α (orderedExp γ t) =
      ∫ τ in (0 : ℝ)..t, ∑ uv ∈ (Finset.mulAntidiagonal α).attach,
        if uv.1.2 = 1 then 0 else coeff uv.1.1 (orderedExp γ τ) * coeff uv.1.2 (γ τ) := by
  simp only [orderedExp, coeff_ofCoeff]
  conv_lhs => rw [orderedExpCoeff]
  rw [ite_eq_right hα]; simp only [dite_eq_ite]

private theorem coeff_mul_eq_attach_sum_of_coeff_one_zero {n : ℕ} {x y : AfrComplete n}
    (hy : coeff (1 : Word n) y = 0) (α : Word n) :
    (∑ uv ∈ (Finset.mulAntidiagonal α).attach,
        if uv.1.2 = 1 then 0 else coeff uv.1.1 x * coeff uv.1.2 y) = coeff α (x * y) := by
  rw [coeff_mul, ← Finset.sum_attach (Finset.mulAntidiagonal α)]
  refine Finset.sum_congr rfl fun uv _ ↦ ?_
  split_ifs with h2
  · rw [h2, hy, mul_zero]
  · rfl

private theorem coeff_one_mul_eq_zero_of_coeff_one_zero {n : ℕ} {x y : AfrComplete n}
    (hy : coeff (1 : Word n) y = 0) : coeff (1 : Word n) (x * y) = 0 := by
  rw [coeff_mul, Finset.sum_eq_single (1, 1)]
  · rw [hy, mul_zero]
  · intro uv huv hne
    have hlen : wordLength uv.1 + wordLength uv.2 = 0 := by
      rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp huv, wordLength_one]
    exact (hne (Prod.ext (wordLength_eq_zero.mp (by omega))
      (wordLength_eq_zero.mp (by omega)))).elim
  · simp

/-- When `γ` has vanishing constant term on `[0, 1]`, each coefficient of `orderedExp γ t`
satisfies the Volterra integral identity `eq:volterra`. -/
theorem coeff_orderedExp_eq_integral {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_pos : ∀ τ ∈ Set.Icc (0 : ℝ) 1, coeff (1 : Word n) (γ τ) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (α : Word n) :
    coeff α (orderedExp γ t) =
      coeff α 1 + ∫ τ in (0 : ℝ)..t, coeff α (orderedExp γ τ * γ τ) := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2
  by_cases hα : α = 1
  · subst hα
    rw [coeff_one_orderedExp, coeff_one_one,
      intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦
        coeff_one_mul_eq_zero_of_coeff_one_zero (hγ_pos τ (hsub hτ)),
      intervalIntegral.integral_zero, add_zero]
  · rw [coeff_one_of_ne hα, zero_add, coeff_orderedExp_of_ne γ hα t]
    exact intervalIntegral.integral_congr fun τ hτ ↦
      coeff_mul_eq_attach_sum_of_coeff_one_zero (hγ_pos τ (hsub hτ)) α

private theorem absolutelyContinuousOnInterval_const (c a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

private theorem absolutelyContinuousOnInterval_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) {a b : ℝ} (hf : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ i ∈ s, f i t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using absolutelyContinuousOnInterval_const 0 a b
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).fun_add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t ↦ ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  have h : (fun t ↦ ∑ i ∈ s, f i t) = ∑ i ∈ s, f i :=
    funext fun t ↦ (Finset.sum_apply t s f).symm
  rw [h]; exact IntervalIntegrable.sum s hf

private theorem eq_zero_on_Icc_of_ac_zero_ae_deriv {d : ℝ → ℝ}
    (hd_ac : AbsolutelyContinuousOnInterval d 0 1) (hd0 : d 0 = 0)
    (hd_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), HasDerivAt d 0 t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, d t = 0 := by
  have hd_u : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) 1 → HasDerivAt d 0 t := by
    rwa [Set.uIcc_of_le zero_le_one, ← MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  obtain ⟨C, hC⟩ := hd_ac.const_of_ae_hasDerivAt_zero hd_u
  intro t ht
  rw [hC t (by rwa [Set.uIcc_of_le zero_le_one]), ← hC 0 (by simp), hd0]

/-- If `E` is continuous on `[0, 1]` and every word coefficient of `γ` is interval integrable on
`0..1`, then every word coefficient of `E τ * γ τ` is interval integrable on `0..1`. -/
theorem intervalIntegrable_coeff_mul_of_continuousOn {n : ℕ} {E γ : ℝ → AfrComplete n}
    (hE : ContinuousOn E (Set.Icc (0 : ℝ) 1))
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1) (α : Word n) :
    IntervalIntegrable (fun τ ↦ coeff α (E τ * γ τ)) MeasureTheory.volume 0 1 := by
  simp_rw [coeff_mul]
  refine intervalIntegrable_finset_sum _ _ fun uv _ ↦ (hγ_int uv.2).continuousOn_mul ?_
  rw [Set.uIcc_of_le zero_le_one]; exact (continuous_coeff uv.1).comp_continuousOn hE

/-- Every word coefficient of `orderedExp γ` is absolutely continuous on `[0, 1]` whenever each
word coefficient of `γ` is interval integrable on `0..1`. -/
theorem orderedExp_absolutelyContinuous {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1) :
    ∀ α : Word n, AbsolutelyContinuousOnInterval (fun t ↦ coeff α (orderedExp γ t)) 0 1 := by
  suffices h : ∀ k : ℕ, ∀ α : Word n, wordLength α = k →
      AbsolutelyContinuousOnInterval (fun t ↦ coeff α (orderedExp γ t)) 0 1 from
    fun α ↦ h (wordLength α) α rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro α hαlen
    by_cases hα : α = 1
    · subst hα; simp_rw [coeff_one_orderedExp]; exact absolutelyContinuousOnInterval_const 1 0 1
    · have hfn : (fun t ↦ coeff α (orderedExp γ t)) = fun t ↦
          ∫ τ in (0 : ℝ)..t, ∑ uv ∈ (Finset.mulAntidiagonal α).attach,
            if uv.1.2 = 1 then 0 else coeff uv.1.1 (orderedExp γ τ) * coeff uv.1.2 (γ τ) :=
        funext fun t ↦ coeff_orderedExp_of_ne γ hα t
      rw [hfn]
      have hint : IntervalIntegrable (fun τ ↦
          ∑ uv ∈ (Finset.mulAntidiagonal α).attach,
            if uv.1.2 = 1 then 0 else coeff uv.1.1 (orderedExp γ τ) * coeff uv.1.2 (γ τ))
          MeasureTheory.volume 0 1 := by
        refine intervalIntegrable_finset_sum _ _ fun uv _ ↦ ?_
        by_cases h2 : uv.1.2 = 1
        · simp only [ite_eq_left h2]; exact intervalIntegrable_const
        · simp only [ite_eq_right h2]
          have hlt := wordLength_fst_lt_of_mem_mulAntidiagonal uv.2 h2
          exact (hγ_int uv.1.2).continuousOn_mul
            (ih (wordLength uv.1.1) (hαlen ▸ hlt) uv.1.1 rfl).continuousOn
      exact hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)

/-- `orderedExp γ` is continuous on `[0, 1]` in the Fréchet topology of $\overline{\mathrm{Afr}}_n$.
-/
theorem orderedExp_continuousOn {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1) :
    ContinuousOn (orderedExp γ) (Set.Icc (0 : ℝ) 1) := by
  rw [(homeomorphPi n).isInducing.continuousOn_iff, continuousOn_pi]
  exact fun α ↦ by
    simpa only [Function.comp_apply, homeomorphPi_apply, Set.uIcc_of_le zero_le_one] using
      (orderedExp_absolutelyContinuous hγ_int α).continuousOn

/-- Equation (1.9) (`eq:volterra`): for $\gamma : [0, 1] \to \overline{\mathfrak{fr}}_n$, the
ordered exponential satisfies the coefficientwise Volterra integral equation on `[0, 1]`. -/
theorem orderedExp_volterra {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α : Word n,
      coeff α (orderedExp γ t) =
        coeff α 1 + ∫ τ in (0 : ℝ)..t, coeff α (orderedExp γ τ * γ τ) :=
  fun _ ht α ↦ coeff_orderedExp_eq_integral
    (fun τ hτ ↦ mem_AfrCompletePos.mp (frComplete_le_AfrCompletePos (hγ_mem τ hτ))) ht α

/-- Equation (1.7) (`eq:cauchy`): for integrable $\gamma : [0, 1] \to \overline{\mathfrak{fr}}_n$,
each word coefficient of `orderedExp γ` satisfies the Cauchy ODE almost everywhere on `[0, 1]`. -/
theorem orderedExp_ae_hasDerivAt {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1) :
    ∀ α : Word n, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt (fun s ↦ coeff α (orderedExp γ s)) (coeff α (orderedExp γ t * γ t)) t := by
  have hγ_pos : ∀ τ ∈ Set.Icc (0 : ℝ) 1, coeff (1 : Word n) (γ τ) = 0 :=
    fun τ hτ ↦ mem_AfrCompletePos.mp (frComplete_le_AfrCompletePos (hγ_mem τ hτ))
  intro α
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  by_cases hα : α = 1
  · subst hα
    exact Filter.Eventually.of_forall fun t ht ↦ by
      simp_rw [coeff_one_orderedExp, coeff_one_mul_eq_zero_of_coeff_one_zero (hγ_pos t ht)]
      exact hasDerivAt_const t (1 : ℝ)
  · let F : ℝ → ℝ := fun τ ↦ ∑ uv ∈ (Finset.mulAntidiagonal α).attach,
      if uv.1.2 = 1 then 0 else coeff uv.1.1 (orderedExp γ τ) * coeff uv.1.2 (γ τ)
    have hF_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, F τ = coeff α (orderedExp γ τ * γ τ) :=
      fun τ hτ ↦ coeff_mul_eq_attach_sum_of_coeff_one_zero (hγ_pos τ hτ) α
    have hF_int : IntervalIntegrable F MeasureTheory.volume 0 1 := by
      refine (intervalIntegrable_coeff_mul_of_continuousOn
        (orderedExp_continuousOn hγ_int) hγ_int α).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      exact Filter.Eventually.of_forall fun τ hτ ↦ (hF_eq τ (by
        rw [Set.uIoc_of_le zero_le_one] at hτ; exact Set.Ioc_subset_Icc_self hτ)).symm
    rw [show (fun s ↦ coeff α (orderedExp γ s)) = fun s ↦ ∫ τ in (0 : ℝ)..s, F τ from
      funext fun s ↦ coeff_orderedExp_of_ne γ hα s]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hF_int] with t ht_deriv ht_mem
    rw [← hF_eq t ht_mem]
    exact ht_deriv (by rwa [Set.uIcc_of_le zero_le_one]) 0 (by simp)

/-- Group membership in Proposition 1.6: if $\gamma(t) \in \overline{\mathfrak{fr}}_n$ on `[0, 1]`
and its coefficients are integrable, then $\mathcal{E}[\gamma; t] \in \overline{\mathrm{Fr}}_n$
for all $t \in [0, 1]$. -/
theorem orderedExp_mem_FrCompleteSet {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, orderedExp γ t ∈ FrCompleteSet n := by
  have hgl : ∀ k : ℕ, ∀ α β : Word n, wordLength α + wordLength β = k →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        tensorCoeff α β (coproductComplete n (orderedExp γ t)) =
          coeff α (orderedExp γ t) * coeff β (orderedExp γ t) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α β hlen
      let L : ℝ → ℝ := fun t ↦ tensorCoeff α β (coproductComplete n (orderedExp γ t))
      let R : ℝ → ℝ := fun t ↦ coeff α (orderedExp γ t) * coeff β (orderedExp γ t)
      have hL_ac : AbsolutelyContinuousOnInterval L 0 1 := by
        have hL_eq : L = fun t ↦ ∑ μ ∈ finiteWordsOfLength n (wordLength α + wordLength β),
            (Nat.card {I : Finset (Fin (wordLength μ)) //
              subword μ I = α ∧ subword μ Iᶜ = β} : ℝ) * coeff μ (orderedExp γ t) :=
          funext fun t ↦ by
            simp only [L, tensorCoeff_coproductComplete]
            exact Finset.sum_congr rfl fun μ _ ↦ mul_comm _ _
        rw [hL_eq]
        exact absolutelyContinuousOnInterval_finset_sum _ _ fun μ _ ↦
          (orderedExp_absolutelyContinuous hγ_int μ).const_mul _
      have hD_ac : AbsolutelyContinuousOnInterval (fun t ↦ L t - R t) 0 1 :=
        hL_ac.fun_sub ((orderedExp_absolutelyContinuous hγ_int α).fun_mul
          (orderedExp_absolutelyContinuous hγ_int β))
      have hD0 : L 0 - R 0 = 0 := by
        simp only [L, R, orderedExp_zero, map_one, ← tmulComplete_one_one,
          tensorCoeff_tmulComplete, sub_self]
      have hae_fin : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
          ∀ μ ∈ finiteWordsOfLength n (wordLength α + wordLength β),
            HasDerivAt (fun s ↦ coeff μ (orderedExp γ s)) (coeff μ (orderedExp γ t * γ t)) t :=
        (finiteWordsOfLength n (wordLength α + wordLength β)).finite_toSet.eventually_all.mpr
          fun μ _ ↦ orderedExp_ae_hasDerivAt hγ_mem hγ_int μ
      have hD_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
          HasDerivAt (fun s ↦ L s - R s) 0 t := by
        filter_upwards [hae_fin, orderedExp_ae_hasDerivAt hγ_mem hγ_int α,
          orderedExp_ae_hasDerivAt hγ_mem hγ_int β,
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hμ hα hβ ht
        have hL_d : HasDerivAt L
            (tensorCoeff α β (coproductComplete n (orderedExp γ t * γ t))) t := by
          simp only [L, tensorCoeff_coproductComplete]
          exact HasDerivAt.fun_sum fun μ hμ_mem ↦ (hμ μ hμ_mem).mul_const _
        have hR_d : HasDerivAt R
            (tensorCoeff α β (tmulComplete (orderedExp γ t * γ t) (orderedExp γ t) +
              tmulComplete (orderedExp γ t) (orderedExp γ t * γ t))) t := by
          simpa only [tensorCoeff_add, tensorCoeff_tmulComplete] using hα.fun_mul hβ
        have hdiff_zero : tensorCoeff α β (coproductComplete n (orderedExp γ t * γ t)) -
            tensorCoeff α β (tmulComplete (orderedExp γ t * γ t) (orderedExp γ t) +
              tmulComplete (orderedExp γ t) (orderedExp γ t * γ t)) = 0 := by
          set E := orderedExp γ t
          set g := γ t
          have hg1 := mem_AfrCompletePos.mp (frComplete_le_AfrCompletePos (hγ_mem t ht))
          have hR_alg : tmulComplete (E * g) E + tmulComplete E (E * g) =
              tmulComplete E E * (tmulComplete g 1 + tmulComplete 1 g) := by
            rw [mul_add, tmulComplete_mul_tmulComplete, tmulComplete_mul_tmulComplete, mul_one]
          rw [map_mul, mem_frComplete_iff_coproduct.mp (hγ_mem t ht), hR_alg,
            ← tensorCoeff_sub, ← sub_mul, tensorCoeff_mul]
          refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
          have hp_len : wordLength p.1 + wordLength p.2 = wordLength α := by
            rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp hp]
          have hq_len : wordLength q.1 + wordLength q.2 = wordLength β := by
            rw [← wordLength_mul, Finset.mem_mulAntidiagonal.mp hq]
          by_cases h2 : p.2 = 1 ∧ q.2 = 1
          · rw [h2.1, h2.2, tensorCoeff_add, tensorCoeff_tmulComplete, tensorCoeff_tmulComplete,
              hg1, zero_mul, mul_zero, add_zero, mul_zero]
          · have hlt : wordLength p.1 + wordLength q.1 < k := by
              by_cases hp2 : p.2 = 1
              · have := wordLength_fst_lt_of_mem_mulAntidiagonal hq fun h ↦ h2 ⟨hp2, h⟩; omega
              · have := wordLength_fst_lt_of_mem_mulAntidiagonal hp hp2; omega
            rw [tensorCoeff_sub, tensorCoeff_tmulComplete,
              ih (wordLength p.1 + wordLength q.1) hlt p.1 q.1 rfl t ht, sub_self, zero_mul]
        simpa only [hdiff_zero] using hL_d.fun_sub hR_d
      exact fun t ht ↦ sub_eq_zero.mp (eq_zero_on_Icc_of_ac_zero_ae_deriv hD_ac hD0 hD_ae t ht)
  intro t ht
  rw [mem_FrCompleteSet_iff_coeff_one_and_coproduct]
  refine ⟨coeff_one_orderedExp γ t, ?_⟩
  ext α β
  rw [tensorCoeff_tmulComplete]
  exact hgl (wordLength α + wordLength β) α β rfl t ht

/-- Uniqueness in Proposition 1.6 (a): any solution `E` with `E 0 = 1`, absolutely continuous
coefficients on `[0, 1]`, and satisfying the Cauchy ODE a.e. on `[0, 1]` agrees with
`orderedExp γ` on `[0, 1]`. -/
theorem orderedExp_unique_absolutelyContinuous {n : ℕ} {γ E : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1)
    (hE0 : E 0 = 1)
    (hE_ac : ∀ α : Word n, AbsolutelyContinuousOnInterval (fun t ↦ coeff α (E t)) 0 1)
    (hE_deriv : ∀ α : Word n, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt (fun s ↦ coeff α (E s)) (coeff α (E t * γ t)) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, E t = orderedExp γ t := by
  have hγ_pos : ∀ τ ∈ Set.Icc (0 : ℝ) 1, coeff (1 : Word n) (γ τ) = 0 :=
    fun τ hτ ↦ mem_AfrCompletePos.mp (frComplete_le_AfrCompletePos (hγ_mem τ hτ))
  have hcoeff : ∀ k : ℕ, ∀ α : Word n, wordLength α = k →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, coeff α (E t) = coeff α (orderedExp γ t) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hαlen
      have hd_ac := (hE_ac α).fun_sub (orderedExp_absolutelyContinuous hγ_int α)
      have hd0 : coeff α (E 0) - coeff α (orderedExp γ 0) = 0 := by simp [hE0, orderedExp_zero]
      have hd_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
          HasDerivAt (fun s ↦ coeff α (E s) - coeff α (orderedExp γ s)) 0 t := by
        filter_upwards [hE_deriv α, orderedExp_ae_hasDerivAt hγ_mem hγ_int α,
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with t hEd hOd ht
        have heq_rhs : coeff α (E t * γ t) = coeff α (orderedExp γ t * γ t) := by
          rw [coeff_mul, coeff_mul]
          refine Finset.sum_congr rfl fun uv huv ↦ ?_
          by_cases h2 : uv.2 = 1
          · rw [h2, hγ_pos t ht, mul_zero, mul_zero]
          · have hlt := wordLength_fst_lt_of_mem_mulAntidiagonal huv h2
            rw [ih (wordLength uv.1) (hαlen ▸ hlt) uv.1 rfl t ht]
        simpa only [heq_rhs, sub_self] using hEd.fun_sub hOd
      exact fun t ht ↦ sub_eq_zero.mp (eq_zero_on_Icc_of_ac_zero_ae_deriv hd_ac hd0 hd_ae t ht)
  exact fun t ht ↦ AfrComplete.ext fun α ↦ hcoeff (wordLength α) α rfl t ht

/-- Any continuous solution of the Volterra integral equation (`eq:volterra`) on `[0, 1]` has
`E 0 = 1`, absolutely continuous word coefficients on `[0, 1]`, and satisfies the Cauchy ODE
(`eq:cauchy`) almost everywhere on `[0, 1]`. -/
theorem volterra_imp_absolutelyContinuous_and_ae_hasDerivAt {n : ℕ} {γ E : ℝ → AfrComplete n}
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1)
    (hE_cont : ContinuousOn E (Set.Icc (0 : ℝ) 1))
    (hE_vol : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α : Word n,
      coeff α (E t) = coeff α 1 + ∫ τ in (0 : ℝ)..t, coeff α (E τ * γ τ)) :
    E 0 = 1 ∧ (∀ α : Word n, AbsolutelyContinuousOnInterval (fun t ↦ coeff α (E t)) 0 1) ∧
      (∀ α : Word n, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s ↦ coeff α (E s)) (coeff α (E t * γ t)) t) := by
  refine ⟨AfrComplete.ext fun α ↦ by
      have h := hE_vol 0 ⟨le_rfl, zero_le_one⟩ α
      rwa [intervalIntegral.integral_same, add_zero] at h,
    fun α ↦ ?_, fun α ↦ ?_⟩
  · have hint := intervalIntegrable_coeff_mul_of_continuousOn hE_cont hγ_int α
    refine ((absolutelyContinuousOnInterval_const (coeff α 1) 0 1).fun_add
      (hint.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))).congr
      fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht; exact (hE_vol t ht α).symm
  · have hint := intervalIntegrable_coeff_mul_of_continuousOn hE_cont hγ_int α
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [MeasureTheory.ae_iff]
    have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [MeasureTheory.ae_iff]
    filter_upwards [IntervalIntegrable.ae_hasDerivAt_integral hint, hne0, hne1]
      with t hdt ht0 ht1 ht
    have hG : HasDerivAt (fun s ↦ coeff α 1 + ∫ τ in (0 : ℝ)..s, coeff α (E τ * γ τ))
        (coeff α (E t * γ t)) t := by
      simpa only [zero_add] using (hasDerivAt_const t (coeff α 1)).fun_add
        (hdt (by rwa [Set.uIcc_of_le zero_le_one]) 0 (by simp))
    have hmem_nhds : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t :=
      Icc_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ht0)) (lt_of_le_of_ne ht.2 ht1)
    exact hG.congr_of_eventuallyEq (Filter.eventually_of_mem hmem_nhds fun s hs ↦ hE_vol s hs α)

/-- Uniqueness in Proposition 1.6 (b): any continuous solution of the Volterra integral equation
(`eq:volterra`) on `[0, 1]` agrees with `orderedExp γ` on `[0, 1]`. -/
theorem orderedExp_unique_continuous_volterra {n : ℕ} {γ E : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1)
    (hE_cont : ContinuousOn E (Set.Icc (0 : ℝ) 1))
    (hE_vol : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α : Word n,
      coeff α (E t) = coeff α 1 + ∫ τ in (0 : ℝ)..t, coeff α (E τ * γ τ)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, E t = orderedExp γ t := by
  obtain ⟨hE0, hE_ac, hE_deriv⟩ :=
    volterra_imp_absolutelyContinuous_and_ae_hasDerivAt hγ_int hE_cont hE_vol
  exact orderedExp_unique_absolutelyContinuous hγ_mem hγ_int hE0 hE_ac hE_deriv

/-- Proposition 1.6 (a) (`pr:ordered`, eqs. `eq:cauchy`, `eq:cauchy2`): existence, group
membership in $\overline{\mathrm{Fr}}_n$, absolute continuity, a.e. Cauchy equation, and
uniqueness of the ordered exponential $\mathcal{E}[\gamma; t]$. -/
theorem proposition_1_6_a {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1) :
    orderedExp γ 0 = 1 ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, orderedExp γ t ∈ FrCompleteSet n) ∧
      (∀ α : Word n, AbsolutelyContinuousOnInterval (fun t ↦ coeff α (orderedExp γ t)) 0 1) ∧
      (∀ α : Word n, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        HasDerivAt (fun s ↦ coeff α (orderedExp γ s)) (coeff α (orderedExp γ t * γ t)) t) ∧
      (∀ E : ℝ → AfrComplete n, E 0 = 1 →
        (∀ α : Word n, AbsolutelyContinuousOnInterval (fun t ↦ coeff α (E t)) 0 1) →
        (∀ α : Word n, ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
          HasDerivAt (fun s ↦ coeff α (E s)) (coeff α (E t * γ t)) t) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, E t = orderedExp γ t) :=
  ⟨orderedExp_zero γ, orderedExp_mem_FrCompleteSet hγ_mem hγ_int,
   orderedExp_absolutelyContinuous hγ_int, orderedExp_ae_hasDerivAt hγ_mem hγ_int,
   fun _ hE0 hE_ac hE_deriv ↦
     orderedExp_unique_absolutelyContinuous hγ_mem hγ_int hE0 hE_ac hE_deriv⟩

/-- Proposition 1.6 (b) (`pr:ordered`, eq. `eq:volterra`): the ordered exponential is the unique
continuous solution on `[0, 1]` of the Volterra integral equation. -/
theorem proposition_1_6_b {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1) :
    ContinuousOn (orderedExp γ) (Set.Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α : Word n,
        coeff α (orderedExp γ t) =
          coeff α 1 + ∫ τ in (0 : ℝ)..t, coeff α (orderedExp γ τ * γ τ)) ∧
      (∀ E : ℝ → AfrComplete n, ContinuousOn E (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ α : Word n,
          coeff α (E t) = coeff α 1 + ∫ τ in (0 : ℝ)..t, coeff α (E τ * γ τ)) →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, E t = orderedExp γ t) :=
  ⟨orderedExp_continuousOn hγ_int, orderedExp_volterra hγ_mem,
   fun _ hE_cont hE_vol ↦ orderedExp_unique_continuous_volterra hγ_mem hγ_int hE_cont hE_vol⟩

/-! ### Constant, piecewise-constant, and shifted ordered exponentials -/

private theorem volterra_unique_on_Icc {n : ℕ} {a b : ℝ} {g : AfrComplete n}
    {γ E₁ E₂ : ℝ → AfrComplete n}
    (hγ_pos : ∀ τ ∈ Set.Icc a b, coeff (1 : Word n) (γ τ) = 0)
    (h1 : ∀ t ∈ Set.Icc a b, ∀ α : Word n,
      coeff α (E₁ t) = coeff α g + ∫ τ in a..t, coeff α (E₁ τ * γ τ))
    (h2 : ∀ t ∈ Set.Icc a b, ∀ α : Word n,
      coeff α (E₂ t) = coeff α g + ∫ τ in a..t, coeff α (E₂ τ * γ τ)) :
    ∀ t ∈ Set.Icc a b, E₁ t = E₂ t := by
  have hcoeff : ∀ k : ℕ, ∀ α : Word n, wordLength α = k →
      ∀ t ∈ Set.Icc a b, coeff α (E₁ t) = coeff α (E₂ t) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro α hαlen t ht
      rw [h1 t ht α, h2 t ht α]
      congr 1
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ_mem : τ ∈ Set.Icc a b := by
        rw [Set.uIcc_of_le ht.1] at hτ; exact ⟨hτ.1, le_trans hτ.2 ht.2⟩
      rw [coeff_mul, coeff_mul]
      refine Finset.sum_congr rfl fun uv huv ↦ ?_
      by_cases hu2 : uv.2 = 1
      · rw [hu2, hγ_pos τ hτ_mem, mul_zero, mul_zero]
      · have hlt := wordLength_fst_lt_of_mem_mulAntidiagonal huv hu2
        rw [ih (wordLength uv.1) (hαlen ▸ hlt) uv.1 rfl τ hτ_mem]
  exact fun t ht ↦ AfrComplete.ext fun α ↦ hcoeff (wordLength α) α rfl t ht

private theorem orderedExp_volterra_subinterval {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∀ t ∈ Set.Icc a b, ∀ α : Word n,
      coeff α (orderedExp γ t) =
        coeff α (orderedExp γ a) + ∫ τ in a..t, coeff α (orderedExp γ τ * γ τ) := by
  intro t ht α
  have hint := intervalIntegrable_coeff_mul_of_continuousOn
    (orderedExp_continuousOn hγ_int) hγ_int α
  have hint_0a := hint.mono_set (c := 0) (d := a) (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right (le_trans hab hb))
  have hint_at := hint.mono_set (c := a) (d := t) (by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha (le_trans ht.2 hb))
  rw [orderedExp_volterra hγ_mem t ⟨le_trans ha ht.1, le_trans ht.2 hb⟩ α,
    orderedExp_volterra hγ_mem a ⟨ha, le_trans hab hb⟩ α,
    ← intervalIntegral.integral_add_adjacent_intervals hint_0a hint_at, add_assoc]

/-- Derivative of each word coefficient of the one-parameter subgroup $s \mapsto \exp(s z)$
for $z \in {}^+\overline{\mathrm{Afr}}_n$. -/
theorem hasDerivAt_coeff_seriesExp_smul {n : ℕ} {z : AfrComplete n}
    (hz : z ∈ AfrCompletePos n) (α : Word n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ coeff α (seriesExp (s • z)))
      (coeff α (seriesExp (t • z) * z)) t := by
  have hpoly : (fun s : ℝ ↦ coeff α (seriesExp (s • z))) =
      fun s : ℝ ↦ ∑ m ∈ Finset.range (wordLength α + 1),
        ((m.factorial : ℝ)⁻¹ * coeff α (z ^ m)) * s ^ m :=
    funext fun s ↦ by
      rw [coeff_seriesExp]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_pow, coeff_smul]; ring
  rw [hpoly]
  have hd : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ Finset.range (wordLength α + 1),
        ((m.factorial : ℝ)⁻¹ * coeff α (z ^ m)) * s ^ m)
      (∑ m ∈ Finset.range (wordLength α + 1),
        ((m.factorial : ℝ)⁻¹ * coeff α (z ^ m)) * ((m : ℝ) * t ^ (m - 1))) t :=
    HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_pow m t).const_mul _
  convert hd using 1
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
  have hterm : ∑ m ∈ Finset.range (wordLength α),
      (((m + 1).factorial : ℝ)⁻¹ * coeff α (z ^ (m + 1))) * (((m + 1 : ℕ) : ℝ) * t ^ m) =
      ∑ m ∈ Finset.range (wordLength α), (m.factorial : ℝ)⁻¹ * coeff α ((t • z) ^ m * z) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [hfac, mul_inv, smul_pow, smul_mul_assoc, coeff_smul, ← pow_succ]; field_simp
  rw [hterm]
  by_cases hα : α = 1
  · subst hα
    rw [wordLength_one, Finset.range_zero, Finset.sum_empty,
      coeff_one_mul_eq_zero_of_coeff_one_zero (mem_AfrCompletePos.mp hz)]
  · have htz : t • z ∈ AfrCompletePos n := by
      rw [mem_AfrCompletePos, coeff_smul, mem_AfrCompletePos.mp hz, mul_zero]
    calc coeff α (seriesExp (t • z) * z)
        = ∑ uv ∈ Finset.mulAntidiagonal α,
            (∑ m ∈ Finset.range (wordLength α),
              (m.factorial : ℝ)⁻¹ * coeff uv.1 ((t • z) ^ m)) * coeff uv.2 z := by
          rw [coeff_mul]
          refine Finset.sum_congr rfl fun uv huv ↦ ?_
          by_cases h2 : uv.2 = 1
          · rw [h2, mem_AfrCompletePos.mp hz, mul_zero, mul_zero]
          · have hlt := wordLength_fst_lt_of_mem_mulAntidiagonal huv h2
            rw [coeff_seriesExp, Finset.sum_subset
              (Finset.range_mono (show wordLength uv.1 + 1 ≤ wordLength α by omega))
              fun m _ hm ↦ by
                rw [Finset.mem_range, not_lt] at hm
                rw [coeff_pow_eq_zero_of_wordLength_lt htz (by omega), mul_zero]]
      _ = ∑ m ∈ Finset.range (wordLength α), (m.factorial : ℝ)⁻¹ *
            ∑ uv ∈ Finset.mulAntidiagonal α, coeff uv.1 ((t • z) ^ m) * coeff uv.2 z := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun uv _ ↦ by ring
      _ = _ := Finset.sum_congr rfl fun m _ ↦ by rw [← coeff_mul]

/-- Constant-generator Volterra step: if `E` satisfies the Volterra integral equation with
constant generator $z \in {}^+\overline{\mathrm{Afr}}_n$ and initial value $g$ on `[a, b]`,
then $E(t) = g \exp((t - a) z)$ for all $t \in [a, b]$. -/
theorem eq_mul_seriesExp_of_volterra_const {n : ℕ} {a b : ℝ} {g z : AfrComplete n}
    (hz : z ∈ AfrCompletePos n) {E : ℝ → AfrComplete n}
    (hvol : ∀ t ∈ Set.Icc a b, ∀ α : Word n,
      coeff α (E t) = coeff α g + ∫ τ in a..t, coeff α (E τ * z)) :
    ∀ t ∈ Set.Icc a b, E t = g * seriesExp ((t - a) • z) := by
  let F : ℝ → AfrComplete n := fun t ↦ g * seriesExp ((t - a) • z)
  have hF_deriv : ∀ α : Word n, ∀ t : ℝ,
      HasDerivAt (fun s ↦ coeff α (F s)) (coeff α (F t * z)) t := by
    intro α t
    rw [show (fun s ↦ coeff α (F s)) = fun s ↦ ∑ uv ∈ Finset.mulAntidiagonal α,
        coeff uv.1 g * coeff uv.2 (seriesExp ((s - a) • z)) from funext fun s ↦ coeff_mul α g _]
    have hd : HasDerivAt (fun s ↦ ∑ uv ∈ Finset.mulAntidiagonal α,
          coeff uv.1 g * coeff uv.2 (seriesExp ((s - a) • z)))
        (∑ uv ∈ Finset.mulAntidiagonal α,
          coeff uv.1 g * coeff uv.2 (seriesExp ((t - a) • z) * z)) t := by
      refine HasDerivAt.fun_sum fun uv _ ↦ ?_
      have hcomp := (hasDerivAt_coeff_seriesExp_smul hz uv.2 (t - a)).comp t
        ((hasDerivAt_id' t).sub_const a)
      simpa only [Function.comp_def, mul_one] using hcomp.const_mul (coeff uv.1 g)
    convert hd using 1
    rw [mul_assoc, coeff_mul]
  have hF_cont : Continuous F :=
    continuous_iff_forall_coeff.mpr fun β ↦
      continuous_iff_continuousAt.mpr fun t ↦ (hF_deriv β t).continuousAt
  have hF_vol : ∀ t ∈ Set.Icc a b, ∀ α : Word n,
      coeff α (F t) = coeff α g + ∫ τ in a..t, coeff α (F τ * z) := by
    intro t _ α
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hF_deriv α τ)
      (((continuous_coeff α).comp (hF_cont.mul continuous_const)).intervalIntegrable a t)
    have hFa : F a = g := by simp [F]
    rw [hftc, hFa]; ring
  exact volterra_unique_on_Icc (fun _ _ ↦ mem_AfrCompletePos.mp hz) hvol hF_vol

/-- On any subinterval `[a, b] ⊆ [0, 1]` where `γ` equals a constant `z ∈ frComplete n` on
`(a, b)`, the ordered exponential advances by right multiplication with `seriesExp ((t - a) • z)`.
-/
theorem orderedExp_eq_mul_seriesExp_of_eqOn_Ioo {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {z : AfrComplete n} (hz : z ∈ frComplete n) (hconst : ∀ τ ∈ Set.Ioo a b, γ τ = z) :
    ∀ t ∈ Set.Icc a b, orderedExp γ t = orderedExp γ a * seriesExp ((t - a) • z) := by
  refine eq_mul_seriesExp_of_volterra_const (frComplete_le_AfrCompletePos hz) fun t ht α ↦ ?_
  rw [orderedExp_volterra_subinterval hγ_mem hγ_int ha hab hb t ht α]
  congr 1
  refine intervalIntegral.integral_congr_uIoo fun τ hτ ↦ ?_
  rw [Set.uIoo_of_le ht.1] at hτ
  rw [hconst τ ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩]

/-- For a constant path $z \in \overline{\mathfrak{fr}}_n$, the ordered exponential reduces to
the usual formal exponential $\mathcal{E}[z; t] = \exp(t z)$. -/
theorem orderedExp_const {n : ℕ} {z : AfrComplete n} (hz : z ∈ frComplete n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    orderedExp (fun _ ↦ z) t = seriesExp (t • z) := by
  simpa only [orderedExp_zero, one_mul, sub_zero] using
    orderedExp_eq_mul_seriesExp_of_eqOn_Ioo (fun _ _ ↦ hz) (fun _ ↦ intervalIntegrable_const)
      le_rfl zero_le_one le_rfl hz (fun _ _ ↦ rfl) t ht

/-- Ordered exponential of a piecewise-constant path on a finite partition
`0 = pts 0 ≤ pts 1 ≤ ... ≤ pts N = 1` equals the ordered product of exponentials. -/
theorem orderedExp_piecewise_const {n : ℕ} {γ : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1)
    {N : ℕ} {pts : ℕ → ℝ} (h0 : pts 0 = 0) (hN : pts N = 1)
    (hmono : ∀ k < N, pts k ≤ pts (k + 1)) {zs : ℕ → AfrComplete n}
    (hzs : ∀ k < N, zs k ∈ frComplete n)
    (hpiece : ∀ k < N, ∀ τ ∈ Set.Ioo (pts k) (pts (k + 1)), γ τ = zs k) :
    orderedExp γ 1 =
      ((List.range N).map fun k ↦ seriesExp ((pts (k + 1) - pts k) • zs k)).prod := by
  have hle_trans : ∀ {i j : ℕ}, i ≤ j → j ≤ N → pts i ≤ pts j := by
    intro i j hij hjN
    induction hij with
    | refl => exact le_rfl
    | @step m _ ih =>
      exact le_trans (ih (Nat.le_of_succ_le hjN)) (hmono m (Nat.lt_of_succ_le hjN))
  have hstep : ∀ m ≤ N, orderedExp γ (pts m) =
      ((List.range m).map fun k ↦ seriesExp ((pts (k + 1) - pts k) • zs k)).prod := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have h0m : 0 ≤ pts m := h0 ▸ hle_trans (Nat.zero_le m) (Nat.le_of_lt hm_lt)
      have hm1 : pts (m + 1) ≤ 1 := hN ▸ hle_trans hm le_rfl
      have hmul := orderedExp_eq_mul_seriesExp_of_eqOn_Ioo hγ_mem hγ_int h0m
        (hmono m hm_lt) hm1 (hzs m hm_lt) (hpiece m hm_lt) (pts (m + 1)) ⟨hmono m hm_lt, le_rfl⟩
      rw [hmul, ih (Nat.le_of_lt hm_lt), List.range_succ, List.map_append, List.prod_append,
        List.map_singleton, List.prod_singleton]
  simpa only [hN] using hstep N le_rfl

/-- Cocycle shift property for ordered exponentials: if `F` satisfies the Volterra equation on
`[c, 1]` with `F c = 1` and generator `γ`, then `orderedExp γ t = orderedExp γ c * F t` for all
`t ∈ [c, 1]`. -/
theorem orderedExp_shift {n : ℕ} {γ F : ℝ → AfrComplete n}
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frComplete n)
    (hγ_int : ∀ α : Word n,
      IntervalIntegrable (fun t ↦ coeff α (γ t)) MeasureTheory.volume 0 1)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (hF_cont : ContinuousOn F (Set.Icc c 1))
    (hF_vol : ∀ t ∈ Set.Icc c 1, ∀ α : Word n,
      coeff α (F t) = coeff α 1 + ∫ τ in c..t, coeff α (F τ * γ τ)) :
    ∀ t ∈ Set.Icc c 1, orderedExp γ t = orderedExp γ c * F t := by
  let H : ℝ → AfrComplete n := fun t ↦ orderedExp γ c * F t
  have hH_vol : ∀ t ∈ Set.Icc c 1, ∀ α : Word n,
      coeff α (H t) = coeff α (orderedExp γ c) + ∫ τ in c..t, coeff α (H τ * γ τ) := by
    intro t ht α
    have hF_int : ∀ β : Word n,
        IntervalIntegrable (fun τ ↦ coeff β (F τ * γ τ)) MeasureTheory.volume c t := fun β ↦ by
      simp_rw [coeff_mul]
      refine intervalIntegrable_finset_sum _ _ fun uv _ ↦ ?_
      have hcont : ContinuousOn (fun τ ↦ coeff uv.1 (F τ)) (Set.uIcc c t) := by
        rw [Set.uIcc_of_le ht.1]
        exact ((continuous_coeff uv.1).comp_continuousOn hF_cont).mono
          (Set.Icc_subset_Icc_right ht.2)
      have hγ_ct := (hγ_int uv.2).mono_set (c := c) (d := t) (by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]
        exact Set.Icc_subset_Icc hc.1 ht.2)
      exact hγ_ct.continuousOn_mul hcont
    calc coeff α (H t)
        = ∑ uv ∈ Finset.mulAntidiagonal α, coeff uv.1 (orderedExp γ c) *
            (coeff uv.2 1 + ∫ τ in c..t, coeff uv.2 (F τ * γ τ)) := by
          rw [coeff_mul]; exact Finset.sum_congr rfl fun uv _ ↦ by rw [hF_vol t ht uv.2]
      _ = (∑ uv ∈ Finset.mulAntidiagonal α, coeff uv.1 (orderedExp γ c) * coeff uv.2 1) +
            ∑ uv ∈ Finset.mulAntidiagonal α,
              ∫ τ in c..t, coeff uv.1 (orderedExp γ c) * coeff uv.2 (F τ * γ τ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, intervalIntegral.integral_const_mul]
      _ = coeff α (orderedExp γ c) + ∫ τ in c..t, coeff α (H τ * γ τ) := by
          rw [← coeff_mul, mul_one, ← intervalIntegral.integral_finsetSum
            fun uv _ ↦ (hF_int uv.2).const_mul _]
          congr 1
          exact intervalIntegral.integral_congr fun τ _ ↦ by simp only [H, mul_assoc, coeff_mul]
  exact volterra_unique_on_Icc
    (fun τ hτ ↦ mem_AfrCompletePos.mp (frComplete_le_AfrCompletePos
      (hγ_mem τ ⟨le_trans hc.1 hτ.1, hτ.2⟩)))
    (orderedExp_volterra_subinterval hγ_mem hγ_int hc.1 hc.2 le_rfl) hH_vol

end Papers.arxiv_2411_11184
