/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. D. Appleby, Emmet Lawless,
   "Weighted $L_\infty$ Asymptotic Characterisation of Perturbed Autonomous Linear Ordinary and
   Stochastic Differential Equations: Part I -- ODEs", arXiv:2410.16421,
   https://arxiv.org/abs/2410.16421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import Papers.arxiv_2410_16421.Decomposition
public import Papers.arxiv_2410_16421.Multidimensional
public import Papers.arxiv_2410_16421.VectorReps

import PaperLib.Analysis.Matrix.TransientGrowth.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Derivative Bounds and Multi-Weight Exact Asymptotics

Weighted $O(\gamma)$, $o(\gamma)$, and multi-weight exact $\limsup \in (0, \infty)$
characterisations relating pointwise forcing $F$, moving averages $F_\theta$, solutions $x$, and
derivatives $x'$ for Hurwitz-stable linear ODEs $x'(t) = A x(t) + F(t)$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.16421».derivative_bounds_zero`,
  `Papers.«arxiv-2410.16421».derivative_bounds_zero_bigO`,
  `Papers.«arxiv-2410.16421».derivative_bounds_zero_littleO`.
- `Papers.«arxiv-2410.16421».derivative_bounds_i`,
  `Papers.«arxiv-2410.16421».derivative_bounds_i_unit`,
  `Papers.«arxiv-2410.16421».derivative_bounds_ii`,
  `Papers.«arxiv-2410.16421».derivative_bounds_iii`.
- `Papers.«arxiv-2410.16421».exists_derivative_bounds_i_witness`,
  `Papers.«arxiv-2410.16421».exists_derivative_bounds_iii_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2410.16421v1`):
- `\label{thm.derivativebounds0}` (`\label{eq.Fthetagamma}`): `derivative_bounds_zero`,
  `derivative_bounds_zero_bigO`, `derivative_bounds_zero_littleO` (generalized by omitting
  continuity of $\gamma$).
- `\label{thm.derivativebounds}`: `derivative_bounds_i`, `derivative_bounds_i_iff`,
  `derivative_bounds_i_unit`, `derivative_bounds_ii`, `derivative_bounds_iii` (generalized by
  omitting continuity of $\gamma$ and $\Gamma$), with non-vacuity witnesses
  `exists_derivative_bounds_i_witness` and `exists_derivative_bounds_iii_witness`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Papers.arxiv_2410_16421

/-! ### 1. ODE Derivative Bridges and Moving-Average Estimates from Forcing Bounds -/

private lemma deriv_sol_eventuallyEq {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x) :
    deriv x =ᶠ[atTop] fun t ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A (x t) + F t :=
  (eventually_gt_atTop (0 : ℝ)).mono fun _ ht ↦ hx.deriv_of_pos hF ht

private lemma forcing_eventuallyEq_deriv_sub {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hx : IsVectorSol A F x) :
    F =ᶠ[atTop] fun t ↦ deriv x t - Matrix.toEuclideanCLM (𝕜 := ℝ) A (x t) :=
  (deriv_sol_eventuallyEq hF hx).mono fun _ h ↦ eq_sub_of_add_eq' h.symm

private lemma clm_comp_isBigO {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂)
    {u : ℝ → E₁} {γ : ℝ → ℝ} (hu : u =O[atTop] γ) :
    (fun t ↦ L (u t)) =O[atTop] γ :=
  (Asymptotics.IsBigO.of_bound ‖L‖ (Eventually.of_forall fun t ↦ L.le_opNorm (u t))).trans hu

private lemma clm_comp_isLittleO {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (L : E₁ →L[ℝ] E₂)
    {u : ℝ → E₁} {γ : ℝ → ℝ} (hu : u =o[atTop] γ) :
    (fun t ↦ L (u t)) =o[atTop] γ :=
  (Asymptotics.IsBigO.of_bound ‖L‖
    (Eventually.of_forall fun t ↦ L.le_opNorm (u t))).trans_isLittleO hu

private lemma movingAvg_unit_bound_of_forcing_isBigO {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) (hFO : F =O[atTop] γ) :
    ∃ K > 0, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t := by
  obtain ⟨K, hK, hF_bd⟩ := (norm_isBigO_iff_forall_nonneg_of_nondec hF hγ).mp hFO
  refine ⟨K, hK, fun θ hθ t ht ↦ ?_⟩
  let a : ℝ := max (t - θ) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have hat : a ≤ t := max_le (sub_le_self t hθ.1) ht
  have hta : t - a ≤ 1 := by linarith [le_max_left (t - θ) 0, hθ.2]
  have hF_int : IntervalIntegrable F volume a t :=
    intervalIntegrable_of_continuousOn_Ici hF ha0 ht
  rw [movingAvg_def]
  calc ‖∫ s in a..t, F s‖
    _ ≤ ∫ s in a..t, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm hat
    _ ≤ ∫ _ in a..t, (K * γ t) := intervalIntegral.integral_mono_on hat hF_int.norm
        intervalIntegrable_const fun s hs ↦ (hF_bd s (ha0.trans hs.1)).trans
          (mul_le_mul_of_nonneg_left (hγ.mono (ha0.trans hs.1) ht hs.2) hK.le)
    _ = (t - a) * (K * γ t) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ ≤ 1 * (K * γ t) := mul_le_mul_of_nonneg_right hta (mul_nonneg hK.le (hγ.pos ht).le)
    _ = K * γ t := one_mul _

private lemma integral_sub_isLittleO_of_forcing_isLittleO {d : ℕ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) (hFo : F =o[atTop] γ) {θ : ℝ} (hθ : 0 < θ) :
    (fun t ↦ ∫ s in (t - θ)..t, F s) =o[atTop] γ := by
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hc' : 0 < c / θ := div_pos hc hθ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hFo hc')
  refine (eventually_ge_atTop (max T₀ 0 + θ)).mono fun t ht ↦ ?_
  have htT₀ : T₀ ≤ t - θ := by linarith [le_max_left T₀ 0]
  have htθ : 0 ≤ t - θ := by linarith [le_max_right T₀ 0]
  have ht0 : 0 ≤ t := htθ.trans (sub_le_self t hθ.le)
  have hsub : t - θ ≤ t := sub_le_self t hθ.le
  have hF_int : IntervalIntegrable F volume (t - θ) t :=
    intervalIntegrable_of_continuousOn_Ici hF htθ ht0
  have hbound : ∫ s in (t - θ)..t, ‖F s‖ ≤ θ * ((c / θ) * γ t) := by
    calc ∫ s in (t - θ)..t, ‖F s‖
      _ ≤ ∫ _ in (t - θ)..t, ((c / θ) * γ t) :=
          intervalIntegral.integral_mono_on hsub hF_int.norm intervalIntegrable_const
            fun s hs ↦ by
              have hs0 : 0 ≤ s := htθ.trans hs.1
              have hsT₀ : T₀ ≤ s := htT₀.trans hs.1
              have hle := hT₀ s hsT₀
              rw [Real.norm_of_nonneg (hγ.pos hs0).le] at hle
              exact hle.trans (mul_le_mul_of_nonneg_left (hγ.mono hs0 ht0 hs.2) hc'.le)
      _ = θ * ((c / θ) * γ t) := by
          simp [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel]; ring
  rw [Real.norm_of_nonneg (hγ.pos ht0).le]
  calc ‖∫ s in (t - θ)..t, F s‖
    _ ≤ ∫ s in (t - θ)..t, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm hsub
    _ ≤ θ * ((c / θ) * γ t) := hbound
    _ = c * γ t := by field_simp [hθ.ne']

/-! ### 2. Forcing vs. Solution and Derivative Bounds -/

/-- For Hurwitz-stable $A$ and positive non-decreasing $\gamma$, $F = O(\gamma)$ if and only if
$x = O(\gamma)$ and $x' = O(\gamma)$ (without requiring continuity of $\gamma$). -/
theorem derivative_bounds_zero_bigO {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (F =O[atTop] γ) ↔ (x =O[atTop] γ ∧ deriv x =O[atTop] γ) := by
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  constructor
  · intro hFO
    obtain ⟨K, hK, hbd⟩ := movingAvg_unit_bound_of_forcing_isBigO hF hγ hFO
    have hxO : x =O[atTop] γ := (multid_bigO_sol_iff hF hA hx hγ).mp ⟨1, one_pos, K, hK, hbd⟩
    have hdxO : deriv x =O[atTop] γ :=
      ((clm_comp_isBigO opB hxO).add hFO).congr' (deriv_sol_eventuallyEq hF hx).symm
        EventuallyEq.rfl
    exact ⟨hxO, hdxO⟩
  · rintro ⟨hxO, hdxO⟩
    exact (hdxO.sub (clm_comp_isBigO opB hxO)).congr' (forcing_eventuallyEq_deriv_sub hF hx).symm
      EventuallyEq.rfl

/-- For Hurwitz-stable $A$ and positive non-decreasing $\gamma$, $F = o(\gamma)$ if and only if
$x = o(\gamma)$ and $x' = o(\gamma)$ (without requiring continuity of $\gamma$). -/
theorem derivative_bounds_zero_littleO {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (F =o[atTop] γ) ↔ (x =o[atTop] γ ∧ deriv x =o[atTop] γ) := by
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  constructor
  · intro hFo
    have hxo : x =o[atTop] γ := (multid_littleO_forall_pos_iff hF hA hx hγ).mp
      fun θ hθ ↦ integral_sub_isLittleO_of_forcing_isLittleO hF hγ hFo hθ
    have hdxo : deriv x =o[atTop] γ :=
      ((clm_comp_isLittleO opB hxo).add hFo).congr' (deriv_sol_eventuallyEq hF hx).symm
        EventuallyEq.rfl
    exact ⟨hxo, hdxo⟩
  · rintro ⟨hxo, hdxo⟩
    exact (hdxo.sub (clm_comp_isLittleO opB hxo)).congr' (forcing_eventuallyEq_deriv_sub hF hx).symm
      EventuallyEq.rfl

/-- Equivalence of $O(\gamma)$ and $o(\gamma)$ bounds between forcing $F$ and the pair $(x, x')$
for Hurwitz-stable systems with positive non-decreasing weights $\gamma$ (without requiring
continuity of $\gamma$). -/
theorem derivative_bounds_zero {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    ((F =O[atTop] γ) ↔ (x =O[atTop] γ ∧ deriv x =O[atTop] γ)) ∧
      ((F =o[atTop] γ) ↔ (x =o[atTop] γ ∧ deriv x =o[atTop] γ)) :=
  ⟨derivative_bounds_zero_bigO hF hA hx hγ, derivative_bounds_zero_littleO hF hA hx hγ⟩

/-! ### 3. Exact Derivative-Bound Characterisations (`thm.derivativebounds`) -/

private lemma hasExactLimsup_deriv_iff_forcing_of_isLittleO {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} {F x : ℝ → EuclideanSpace ℝ (Fin d)}
    (hF : ContinuousOn F (Ici 0)) (hx : IsVectorSol A F x) {Γ : ℝ → ℝ}
    (hΓ : IsNondecWeight Γ) (hxo : x =o[atTop] Γ) :
    HasExactLimsup (fun t ↦ ‖F t‖ / Γ t) ↔ HasExactLimsup (fun t ↦ ‖deriv x t‖ / Γ t) := by
  let opB := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hBx_o : (fun t ↦ opB (x t)) =o[atTop] Γ := clm_comp_isLittleO opB hxo
  have hBx_O : (fun t ↦ opB (x t)) =O[atTop] Γ := hBx_o.isBigO
  have hO_iff : (F =O[atTop] Γ) ↔ (deriv x =O[atTop] Γ) := by
    refine ⟨fun hFO ↦ ?_, fun hdxO ↦ ?_⟩
    · exact (hBx_O.add hFO).congr' (deriv_sol_eventuallyEq hF hx).symm EventuallyEq.rfl
    · exact (hdxO.sub hBx_O).congr' (forcing_eventuallyEq_deriv_sub hF hx).symm EventuallyEq.rfl
  have ho_iff : (F =o[atTop] Γ) ↔ (deriv x =o[atTop] Γ) := by
    refine ⟨fun hFo ↦ ?_, fun hdxo ↦ ?_⟩
    · exact (hBx_o.add hFo).congr' (deriv_sol_eventuallyEq hF hx).symm EventuallyEq.rfl
    · exact (hdxo.sub hBx_o).congr' (forcing_eventuallyEq_deriv_sub hF hx).symm EventuallyEq.rfl
  rw [hasExactLimsup_norm_div_iff fun _ ht ↦ hΓ.pos ht,
    hasExactLimsup_norm_div_iff fun _ ht ↦ hΓ.pos ht, hO_iff, ho_iff]

/-- Under $\gamma = o(\Gamma)$ for positive non-decreasing weights $\gamma, \Gamma$, exact
$\gamma$-rate moving-average behaviour plus exact $\Gamma$-rate forcing holds if and only if $x$
and $x'$ have exact $\gamma$- and $\Gamma$-rates respectively, and both sides imply
$x = o(\Gamma)$. -/
theorem derivative_bounds_i {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) {γ Γ : ℝ → ℝ} (hγ : IsNondecWeight γ)
    (hΓ : IsNondecWeight Γ) (hγΓ : γ =o[atTop] Γ) :
    (((∃ Δ > 0, ∃ K > 0, ∃ θ' > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop) ∧
        HasExactLimsup (fun t ↦ ‖F t‖ / Γ t)) ↔
      (HasExactLimsup (fun t ↦ ‖x t‖ / γ t) ∧ HasExactLimsup (fun t ↦ ‖deriv x t‖ / Γ t))) ∧
      ((HasExactLimsup (fun t ↦ ‖x t‖ / γ t) ∧ HasExactLimsup (fun t ↦ ‖deriv x t‖ / Γ t)) →
        x =o[atTop] Γ) := by
  have hx_iff := finite_dim_rate_exact_norm_iff hF hA hx hγ
  have hB_littleO :
      (HasExactLimsup (fun t ↦ ‖x t‖ / γ t) ∧ HasExactLimsup (fun t ↦ ‖deriv x t‖ / Γ t)) →
        x =o[atTop] Γ := fun ⟨hx_ex, _⟩ ↦
    ((hasExactLimsup_norm_div_iff fun _ ht ↦ hγ.pos ht).mp hx_ex).1.trans_isLittleO hγΓ
  refine ⟨?_, hB_littleO⟩
  constructor
  · rintro ⟨hA_mv, hF_ex⟩
    have hx_ex : HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := hx_iff.mp hA_mv
    have hxo : x =o[atTop] Γ :=
      ((hasExactLimsup_norm_div_iff fun _ ht ↦ hγ.pos ht).mp hx_ex).1.trans_isLittleO hγΓ
    exact ⟨hx_ex, (hasExactLimsup_deriv_iff_forcing_of_isLittleO hF hx hΓ hxo).mp hF_ex⟩
  · rintro ⟨hx_ex, hdx_ex⟩
    have hxo : x =o[atTop] Γ := hB_littleO ⟨hx_ex, hdx_ex⟩
    exact ⟨hx_iff.mpr hx_ex,
      (hasExactLimsup_deriv_iff_forcing_of_isLittleO hF hx hΓ hxo).mpr hdx_ex⟩

/-- Equivalence projection of `derivative_bounds_i`. -/
lemma derivative_bounds_i_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) {γ Γ : ℝ → ℝ} (hγ : IsNondecWeight γ)
    (hΓ : IsNondecWeight Γ) (hγΓ : γ =o[atTop] Γ) :
    ((∃ Δ > 0, ∃ K > 0, ∃ θ' > 0,
        (∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop) ∧
        HasExactLimsup (fun t ↦ ‖F t‖ / Γ t)) ↔
      (HasExactLimsup (fun t ↦ ‖x t‖ / γ t) ∧ HasExactLimsup (fun t ↦ ‖deriv x t‖ / Γ t)) :=
  (derivative_bounds_i hF hA hx hγ hΓ hγΓ).1

/-- Fixed unit-lag form of `derivative_bounds_i` with uniform moving-average bound over
$\theta \in [0, 1]$. -/
theorem derivative_bounds_i_unit {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) {γ Γ : ℝ → ℝ} (hγ : IsNondecWeight γ)
    (hΓ : IsNondecWeight Γ) (hγΓ : γ =o[atTop] Γ) :
    ((∃ K > 0, ∃ θ' > 0,
        (∀ θ ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ∧
        0 < Filter.limsup (fun t ↦ ‖∫ s in (t - θ')..t, F s‖ / γ t) atTop) ∧
        HasExactLimsup (fun t ↦ ‖F t‖ / Γ t)) ↔
      (HasExactLimsup (fun t ↦ ‖x t‖ / γ t) ∧ HasExactLimsup (fun t ↦ ‖deriv x t‖ / Γ t)) := by
  rw [← derivative_bounds_i_iff hF hA hx hγ hΓ hγΓ]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨K, hK, θ', hθ', hbd, hpos⟩
    exact ⟨1, one_pos, K, hK, θ', hθ', hbd, hpos⟩
  · rintro ⟨Δ, hΔ, K, hK, θ', hθ', hbd, hpos⟩
    obtain ⟨y, hy, _⟩ := IsVectorUnitSol.exists_eq_variationOfConstants hF
    have h13 : (∃ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
        y =O[atTop] γ := (multid_bigO hF hA hx hy hγ).out 1 3
    have h23 : (∀ Δ > 0, ∃ K > 0, ∀ θ ∈ Icc 0 Δ, ∀ t ≥ 0, ‖movingAvg F θ t‖ ≤ K * γ t) ↔
        y =O[atTop] γ := (multid_bigO hF hA hx hy hγ).out 2 3
    have hyO : y =O[atTop] γ := h13.mp ⟨Δ, hΔ, K, hK, hbd⟩
    obtain ⟨K₁, hK₁, hbd₁⟩ := h23.mpr hyO 1 one_pos
    exact ⟨K₁, hK₁, θ', hθ', hbd₁, hpos⟩

/-- For Hurwitz-stable $A$ and positive non-decreasing $\gamma$, $F = O(\gamma)$ together with a
positive component moving-average $\limsup$ holds if and only if
$\limsup_{t \to \infty} \|x(t)\| / \gamma(t) \in (0, \infty)$ and $x' = O(\gamma)$. -/
theorem derivative_bounds_ii {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) {γ : ℝ → ℝ} (hγ : IsNondecWeight γ) :
    (∃ θ' > 0, ∃ i : Fin d, F =O[atTop] γ ∧
        0 < Filter.limsup (fun t ↦ |∫ s in (t - θ')..t, (F s).ofLp i| / γ t) atTop) ↔
      (HasExactLimsup (fun t ↦ ‖x t‖ / γ t) ∧ deriv x =O[atTop] γ) := by
  constructor
  · rintro ⟨θ', hθ', i, hFO, hpos⟩
    obtain ⟨hxO, hdxO⟩ := (derivative_bounds_zero_bigO hF hA hx hγ).mp hFO
    obtain ⟨K, hK, hbd⟩ := movingAvg_unit_bound_of_forcing_isBigO hF hγ hFO
    have hx_ex := (finite_dim_rate_exact_sol_iff hF hA hx hγ).mp
      ⟨1, one_pos, K, hK, hbd, i, θ', hθ', hpos⟩
    exact ⟨hx_ex, hdxO⟩
  · rintro ⟨hx_ex, hdxO⟩
    have hxO : x =O[atTop] γ := ((hasExactLimsup_norm_div_iff fun _ ht ↦ hγ.pos ht).mp hx_ex).1
    have hFO : F =O[atTop] γ := (derivative_bounds_zero_bigO hF hA hx hγ).mpr ⟨hxO, hdxO⟩
    obtain ⟨Δ, hΔ, K, hK, hbd, i, θ', hθ', hpos⟩ :=
      (finite_dim_rate_exact_sol_iff hF hA hx hγ).mpr hx_ex
    exact ⟨θ', hθ', i, hFO, hpos⟩

/-- For Hurwitz-stable $A$ and positive non-decreasing $\gamma$, if
$\limsup_{t \to \infty} \|x(t)\| / \gamma(t) \in (0, \infty)$ and $x' = o(\gamma)$, then
$\limsup_{t \to \infty} \|F(t)\| / \gamma(t) \in (0, \infty)$. -/
theorem derivative_bounds_iii {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {F x : ℝ → EuclideanSpace ℝ (Fin d)} (hF : ContinuousOn F (Ici 0))
    (hA : A.IsHurwitzStable) (hx : IsVectorSol A F x) {γ : ℝ → ℝ} (hγ : IsNondecWeight γ)
    (hx_ex : HasExactLimsup (fun t ↦ ‖x t‖ / γ t)) (hdxo : deriv x =o[atTop] γ) :
    HasExactLimsup (fun t ↦ ‖F t‖ / γ t) := by
  obtain ⟨hxO, hx_nt⟩ := (hasExactLimsup_norm_div_iff fun _ ht ↦ hγ.pos ht).mp hx_ex
  have hFO : F =O[atTop] γ :=
    (derivative_bounds_zero_bigO hF hA hx hγ).mpr ⟨hxO, hdxo.isBigO⟩
  refine (hasExactLimsup_norm_div_iff fun _ ht ↦ hγ.pos ht).mpr ⟨hFO, fun hFo ↦ ?_⟩
  exact hx_nt ((derivative_bounds_zero_littleO hF hA hx hγ).mp hFo).1

/-! ### 4. Concrete 2D Non-Diagonal Hurwitz Non-Vacuity Witnesses -/

private lemma witness_matrix_isHurwitz :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![0, -2]]
    A 0 1 ≠ 0 ∧ A.IsHurwitzStable := by
  intro A
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hA_upper : A.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hA_char : A.charpoly =
      (Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.X - Polynomial.C (-2 : ℝ)) := by
    rw [Matrix.charpoly_of_isUpperTriangular A hA_upper, Fin.prod_univ_two]
    simp [A]
  have hA_spec : A.spectralAbscissa = -1 := by
    rw [Matrix.spectralAbscissa_real_eq_sSup_charpoly]
    have hset : Complex.re '' {z : ℂ | Polynomial.aeval z A.charpoly = 0} = {-1, -2} := by
      ext r
      simp only [mem_image, mem_ofPred_eq, hA_char, map_mul, map_sub, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
        mul_eq_zero, sub_eq_zero, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨z, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨(-1 : ℂ), Or.inl (by simp), by simp⟩
        · exact ⟨(-2 : ℂ), Or.inr (by simp), by simp⟩
    rw [hset]
    exact le_antisymm (csSup_le (by simp) fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num)
      (le_csSup ⟨-1, fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num⟩ (by simp))
  exact ⟨hA01, (Matrix.isHurwitzStable_iff_spectralAbscissa_lt_zero A).mpr (by linarith)⟩

private lemma witness_matrix_apply_e0_e1 :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![0, -2]]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    Matrix.toEuclideanCLM (𝕜 := ℝ) A e₀ = (-1 : ℝ) • e₀ ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) A e₁ = e₀ + (-2 : ℝ) • e₁ := by
  intro A e₀ e₁
  constructor <;> refine PiLp.ext fun i ↦ ?_ <;> fin_cases i <;>
    simp [A, e₀, e₁, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]

/-- Non-vacuity witness for `derivative_bounds_i` and `finite_dim_rate_exact` on the 2D
non-diagonal Hurwitz-stable matrix $A = \begin{pmatrix} -1 & 1 \\ 0 & -2 \end{pmatrix}$ with
$\gamma(t) = e^{t^2}$, $\Gamma(t) = (2 t + 1) e^{t^2}$, $\gamma = o(\Gamma)$, and nonzero
initial value $x(0) = e_0 + e_1 \ne 0$. -/
theorem exists_derivative_bounds_i_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F x : ℝ → EuclideanSpace ℝ (Fin 2)) (γ Γ : ℝ → ℝ),
      A 0 1 ≠ 0 ∧ A.IsHurwitzStable ∧ ContinuousOn F (Ici 0) ∧ IsVectorSol A F x ∧
      x 0 ≠ 0 ∧ IsNondecWeight γ ∧ IsNondecWeight Γ ∧ γ =o[atTop] Γ ∧
      HasExactLimsup (fun t ↦ ‖F t‖ / Γ t) ∧ HasExactLimsup (fun t ↦ ‖x t‖ / γ t) ∧
      HasExactLimsup (fun t ↦ ‖deriv x t‖ / Γ t) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![0, -2]]
  obtain ⟨hA01, hA⟩ := witness_matrix_isHurwitz
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  obtain ⟨hAe₀, hAe₁⟩ := witness_matrix_apply_e0_e1
  let γ : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2)
  let Γ : ℝ → ℝ := fun t ↦ (2 * t + 1) * Real.exp (t ^ 2)
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (Γ t - Real.exp (-2 * t)) • e₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ γ t • e₀ + Real.exp (-2 * t) • e₁
  have hγ : IsNondecWeight γ := ⟨fun _ _ ↦ Real.exp_pos _, fun a (ha : 0 ≤ a) b _ hab ↦
    Real.exp_le_exp.mpr (pow_le_pow_left₀ ha hab 2)⟩
  have hΓ : IsNondecWeight Γ := ⟨fun t ht ↦ mul_pos (by linarith) (Real.exp_pos _),
    fun a (ha : 0 ≤ a) b _ hab ↦ mul_le_mul (by linarith)
      (Real.exp_le_exp.mpr (pow_le_pow_left₀ ha hab 2)) (Real.exp_pos _).le (by linarith)⟩
  have hγΓ : γ =o[atTop] Γ := by
    refine (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hΓ.pos ht).mpr ?_
    have hlim : Tendsto (fun t : ℝ ↦ (2 * t + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
        (tendsto_id.const_mul_atTop two_pos))
    refine hlim.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t _ ↦ ?_)
    dsimp only [γ, Γ]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, div_mul_cancel_right₀ (Real.exp_pos _).ne']
  have hF_cont : ContinuousOn F (Ici 0) := by
    have hΓ_cont : Continuous Γ :=
      ((continuous_const.mul continuous_id).add continuous_const).mul
        (Real.continuous_exp.comp (continuous_id.pow 2))
    exact ((hΓ_cont.sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn).smul
      continuousOn_const
  have hx_sol : IsVectorSol A F x := by
    refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t _ ↦ ?_) fun T hT ↦
      intervalIntegrable_of_continuousOn_Ici hF_cont le_rfl hT.le
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by simp)
    have hdγ : HasDerivAt γ (2 * t * γ t) t :=
      (hpow.exp).congr_deriv (by dsimp only [γ]; ring)
    have hde : HasDerivAt (fun s ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
      (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).congr_deriv (by simp only [id_eq]; ring)
    refine ((hdγ.smul_const e₀).add (hde.smul_const e₁)).congr_deriv ?_
    dsimp only [x, F, Γ, γ]
    rw [map_add, map_smul, map_smul, hAe₀, hAe₁]
    module
  have hx0_ne : x 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [x, γ, e₀, e₁] at h0
  have hx_ex : HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
    have hlim : Tendsto (fun t ↦ ‖x t‖ / γ t) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))) ε hε
      refine ⟨max T 0, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      have hγ_ge1 : 1 ≤ γ t := Real.one_le_exp (sq_nonneg t)
      have h1 : |‖x t‖ - γ t| ≤ Real.exp (-2 * t) := by
        have heq : γ t = ‖γ t • e₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hγ.pos ht0).le, he₀_norm, mul_one]
        rw [heq]
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_
        rw [show x t - γ t • e₀ = Real.exp (-2 * t) • e₁ by dsimp only [x]; abel,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₁_norm, mul_one]
      have h0 := hT t ((le_max_left _ _).trans ht)
      rw [Real.dist_eq, Function.comp_apply, id_eq, sub_zero,
        abs_of_pos (Real.exp_pos _)] at h0
      rw [Real.dist_eq, show ‖x t‖ / γ t - 1 = (‖x t‖ - γ t) / γ t by
        field_simp [(hγ.pos ht0).ne'], abs_div, abs_of_pos (hγ.pos ht0)]
      exact ((div_le_iff₀ (hγ.pos ht0)).mpr (h1.trans (le_mul_of_one_le_right
        (Real.exp_pos _).le hγ_ge1))).trans_lt h0
    exact ⟨hlim.isBoundedUnder_le, by rw [hlim.limsup_eq]; exact one_pos⟩
  have hF_ex : HasExactLimsup (fun t ↦ ‖F t‖ / Γ t) := by
    have heq : (fun t ↦ ‖F t‖ / Γ t) =ᶠ[atTop] fun t ↦ 1 - Real.exp (-2 * t) / Γ t :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ by
        have hΓ_ge1 : 1 ≤ Γ t := by
          have : 1 ≤ 2 * t + 1 := by linarith
          have : 1 ≤ Real.exp (t ^ 2) := Real.one_le_exp (sq_nonneg t)
          dsimp only [Γ]; nlinarith
        have hle1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have hdiff_nn : 0 ≤ Γ t - Real.exp (-2 * t) := by linarith
        dsimp only [F]
        rw [norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hdiff_nn, sub_div,
          div_self (hΓ.pos ht).ne']
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
    have hdiv_zero : Tendsto (fun t ↦ Real.exp (-2 * t) / Γ t) atTop (𝓝 0) :=
      squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        div_nonneg (Real.exp_pos _).le (hΓ.pos ht).le)
        ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
          div_le_self (Real.exp_pos _).le (by
            have : 1 ≤ 2 * t + 1 := by linarith
            have : 1 ≤ Real.exp (t ^ 2) := Real.one_le_exp (sq_nonneg t)
            dsimp only [Γ]; nlinarith))
        hexp_lim
    have hlim0 : Tendsto (fun t ↦ 1 - Real.exp (-2 * t) / Γ t) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv_zero
    rw [sub_zero] at hlim0
    have hlim : Tendsto (fun t ↦ ‖F t‖ / Γ t) atTop (𝓝 1) := Tendsto.congr' heq.symm hlim0
    exact ⟨hlim.isBoundedUnder_le, by rw [hlim.limsup_eq]; exact one_pos⟩
  have hdx_ex : HasExactLimsup (fun t ↦ ‖deriv x t‖ / Γ t) := by
    have hx_o : x =o[atTop] Γ :=
      ((hasExactLimsup_norm_div_iff fun _ ht ↦ hγ.pos ht).mp hx_ex).1.trans_isLittleO hγΓ
    exact (hasExactLimsup_deriv_iff_forcing_of_isLittleO hF_cont hx_sol hΓ hx_o).mp hF_ex
  exact ⟨A, F, x, γ, Γ, hA01, hA, hF_cont, hx_sol, hx0_ne, hγ, hΓ, hγΓ, hF_ex, hx_ex, hdx_ex⟩

/-- Non-vacuity witness for `derivative_bounds_iii` on the 2D non-diagonal Hurwitz-stable
matrix $A = \begin{pmatrix} -1 & 1 \\ 0 & -2 \end{pmatrix}$ with $\gamma(t) = t + 1$, where
$\limsup_{t \to \infty} \|x(t)\| / \gamma(t) = 1 \in (0, \infty)$ while $x' = o(\gamma)$,
yielding $\limsup_{t \to \infty} \|F(t)\| / \gamma(t) = 1 \in (0, \infty)$. -/
theorem exists_derivative_bounds_iii_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (F x : ℝ → EuclideanSpace ℝ (Fin 2)) (γ : ℝ → ℝ),
      A 0 1 ≠ 0 ∧ A.IsHurwitzStable ∧ ContinuousOn F (Ici 0) ∧ IsVectorSol A F x ∧
      x 0 ≠ 0 ∧ IsNondecWeight γ ∧ HasExactLimsup (fun t ↦ ‖x t‖ / γ t) ∧
      deriv x =o[atTop] γ ∧ HasExactLimsup (fun t ↦ ‖F t‖ / γ t) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-1 : ℝ), 1], ![0, -2]]
  obtain ⟨hA01, hA⟩ := witness_matrix_isHurwitz
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  obtain ⟨hAe₀, hAe₁⟩ := witness_matrix_apply_e0_e1
  let γ : ℝ → ℝ := fun t ↦ t + 1
  let F : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t + 2 - Real.exp (-2 * t)) • e₀
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (t + 1) • e₀ + Real.exp (-2 * t) • e₁
  have hγ : IsNondecWeight γ := ⟨fun t ht ↦ by dsimp only [γ]; linarith,
    fun a _ b _ hab ↦ by dsimp only [γ]; linarith⟩
  have hF_cont : ContinuousOn F (Ici 0) :=
    ((continuous_id.add continuous_const).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.smul
      continuousOn_const
  have hdx_val : ∀ t : ℝ, HasDerivAt x (e₀ + (-2 * Real.exp (-2 * t)) • e₁) t := by
    intro t
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := (hasDerivAt_id t).add_const 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t :=
      (((hasDerivAt_id t).const_mul (-2 : ℝ)).exp).congr_deriv (by simp only [id_eq]; ring)
    refine ((hd1.smul_const e₀).add (hd2.smul_const e₁)).congr_deriv ?_
    simp only [one_smul]
  have hx_sol : IsVectorSol A F x := by
    refine ODE.IsLinearCaratheodorySolFrom.of_hasDerivAt (fun t _ ↦ ?_) fun T hT ↦
      intervalIntegrable_of_continuousOn_Ici hF_cont le_rfl hT.le
    refine (hdx_val t).congr_deriv ?_
    dsimp only [x, F]
    rw [map_add, map_smul, map_smul, hAe₀, hAe₁]
    module
  have hx0_ne : x 0 ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp [x, e₀, e₁] at h0
  have hx_ex : HasExactLimsup (fun t ↦ ‖x t‖ / γ t) := by
    have hlim : Tendsto (fun t ↦ ‖x t‖ / γ t) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))) ε hε
      refine ⟨max T 0, fun t ht ↦ ?_⟩
      have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
      have hγ_ge1 : 1 ≤ γ t := by dsimp only [γ]; linarith
      have h1 : |‖x t‖ - γ t| ≤ Real.exp (-2 * t) := by
        have heq : γ t = ‖γ t • e₀‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hγ.pos ht0).le, he₀_norm, mul_one]
        rw [heq]
        refine (abs_norm_sub_norm_le _ _).trans_eq ?_
        rw [show x t - γ t • e₀ = Real.exp (-2 * t) • e₁ by dsimp only [x, γ]; abel,
          norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, he₁_norm, mul_one]
      have h0 := hT t ((le_max_left _ _).trans ht)
      rw [Real.dist_eq, Function.comp_apply, id_eq, sub_zero,
        abs_of_pos (Real.exp_pos _)] at h0
      rw [Real.dist_eq, show ‖x t‖ / γ t - 1 = (‖x t‖ - γ t) / γ t by
        field_simp [(hγ.pos ht0).ne'], abs_div, abs_of_pos (hγ.pos ht0)]
      exact ((div_le_iff₀ (hγ.pos ht0)).mpr (h1.trans (le_mul_of_one_le_right
        (Real.exp_pos _).le hγ_ge1))).trans_lt h0
    exact ⟨hlim.isBoundedUnder_le, by rw [hlim.limsup_eq]; exact one_pos⟩
  have hdxo : deriv x =o[atTop] γ := by
    refine (isLittleO_iff_tendsto_norm_div_zero fun _ ht ↦ hγ.pos ht).mpr ?_
    have hbd_lim : Tendsto (fun t : ℝ ↦ (1 + 2 * Real.exp (-2 * t)) / (t + 1)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun t : ℝ ↦ (1 : ℝ) + 2 * Real.exp (-2 * t)) atTop (𝓝 (1 + 2 * 0)) :=
        tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp
          (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))).const_mul 2)
      have hden : Tendsto (fun t : ℝ ↦ t + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 tendsto_id
      exact hnum.div_atTop hden
    refine squeeze_zero' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      div_nonneg (norm_nonneg _) (hγ.pos ht).le)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_) hbd_lim
    rw [(hdx_val t).deriv]
    refine div_le_div_of_nonneg_right ?_ (hγ.pos ht).le
    refine (norm_add_le _ _).trans ?_
    rw [he₀_norm, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_two,
      abs_of_pos (Real.exp_pos _), he₁_norm, mul_one]
  exact ⟨A, F, x, γ, hA01, hA, hF_cont, hx_sol, hx0_ne, hγ, hx_ex, hdxo,
    derivative_bounds_iii hF_cont hA hx_sol hγ hx_ex hdxo⟩

end Papers.arxiv_2410_16421
