module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Vassilis Kalantzis,
   Yousef Saad, "Cucheb: A GPU implementation of the filtered Lanczos procedure",
   arXiv:2409.15053, https://arxiv.org/abs/2409.15053, DOI:
   https://doi.org/10.1016/j.cpc.2017.06.016. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Parseval

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Chebyshev Filter Polynomials and Optimal Degree Selection

This module develops the Chebyshev polynomial filter theory in `L²(measureT)` on `[-1, 1]` with
respect to the Chebyshev weight `(1 - z²)⁻¹/² dz` (`Polynomial.Chebyshev.measureT`). Given a
spectral target interval `[α, β] ⊆ [-1, 1]`, the ideal step filter `(Set.Icc α β).indicator 1`
defines an element `idealFilterLp α β` of `L²(measureT)` whose Chebyshev expansion has closed-form
Jackson coefficients `chebyshevFilterCoeff α β i`. Truncating this series at degree `m` produces
the polynomial filter `chebyshevFilterPoly α β m`, which is the best `L²(measureT)` polynomial
approximation of degree at most `m` to the ideal filter, converges to `idealFilterLp α β` in
`L²(measureT)`, fails to converge uniformly on `[-1, 1]` whenever `(α, β) ≠ (-1, 1)`, and induces
the optimal truncation degree `optimalFilterDegree α β ε`.

## Main declarations

* `Papers.arxiv_2409_15053.chebyshevT_three_term_nat`,
  `Papers.arxiv_2409_15053.chebyshevT_eval_three_term_nat`:
  three-term recurrence `T_{i+1}(z) = 2 z T_i(z) - T_{i-1}(z)` for `i ≥ 1`.
* `Papers.arxiv_2409_15053.integral_Icc_chebyshevT_mul_div_sqrt`: interval-integral orthogonality
  relation for Chebyshev polynomials of the first kind on `[-1, 1]`.
* `Papers.arxiv_2409_15053.topologicalClosure_span_chebyshevT_lp_eq_top`: density of the Chebyshev
  span in `L²(measureT)`.
* `Papers.arxiv_2409_15053.memLp_indicator_Icc_measureT`,
  `Papers.arxiv_2409_15053.idealFilterLp`,
  `Papers.arxiv_2409_15053.norm_sq_idealFilterLp`,
  `Papers.arxiv_2409_15053.norm_idealFilterLp_pos_iff`: the ideal
  step filter in `L²(measureT)` and its squared norm `arccos α - arccos β`.
* `Papers.arxiv_2409_15053.chebyshevFilterIntegralCoeff`,
  `Papers.arxiv_2409_15053.chebyshevFilterCoeff`,
  `Papers.arxiv_2409_15053.chebyshevFilterIntegralCoeff_eq_chebyshevFilterCoeff`,
  `Papers.arxiv_2409_15053.chebyshevFilterCoeff_symm_odd`: integral and analytical Chebyshev filter
  coefficients, their equality on `[-1, 1]`, and vanishing of odd modes on symmetric intervals.
* `Papers.arxiv_2409_15053.chebyshevFilterPoly`,
  `Papers.arxiv_2409_15053.chebyshevFilterLp`,
  `Papers.arxiv_2409_15053.natDegree_chebyshevFilterPoly_le`,
  `Papers.arxiv_2409_15053.chebyshevFilterPoly_eval_neg_symm`,
  `Papers.arxiv_2409_15053.chebyshevFilterPoly_full_interval`: degree-`m` truncated Chebyshev filter
  polynomial, its `L²(measureT)` embedding, degree bound, even parity for `[-β, β]`, and identity
  on `[-1, 1]`.
* `Papers.arxiv_2409_15053.hasSum_chebyshevFilterLp`,
  `Papers.arxiv_2409_15053.tendsto_chebyshevFilterLp`,
  `Papers.arxiv_2409_15053.tendsto_norm_sub_chebyshevFilterLp`,
  `Papers.arxiv_2409_15053.norm_sq_sub_chebyshevFilterLp`,
  `Papers.arxiv_2409_15053.antitone_norm_sub_chebyshevFilterLp`,
  `Papers.arxiv_2409_15053.norm_sub_chebyshevFilterLp_le_of_natDegree_le`: `L²(measureT)` series
  convergence, closed-form squared truncation error, error monotonicity, and best-approximation
  optimality among polynomials of degree at most `m`.
* `Papers.arxiv_2409_15053.not_tendstoUniformlyOn_chebyshevFilterPoly`,
  `Papers.arxiv_2409_15053.tendstoUniformlyOn_chebyshevFilterPoly_iff`: failure of uniform
  convergence on `[-1, 1]` whenever `(α, β) ≠ (-1, 1)` and exact uniform-convergence
  characterization.
* `Papers.arxiv_2409_15053.admissibleFilterDegrees`,
  `Papers.arxiv_2409_15053.optimalFilterDegree`,
  `Papers.arxiv_2409_15053.admissibleFilterDegrees_nonempty`,
  `Papers.arxiv_2409_15053.optimalFilterDegree_mem`,
  `Papers.arxiv_2409_15053.optimalFilterDegree_pos`,
  `Papers.arxiv_2409_15053.norm_sub_chebyshevFilterLp_optimalFilterDegree_lt`,
  `Papers.arxiv_2409_15053.norm_sub_chebyshevFilterLp_lt_of_ge_optimalFilterDegree`,
  `Papers.arxiv_2409_15053.le_norm_sub_chebyshevFilterLp_of_lt_optimalFilterDegree`,
  `Papers.arxiv_2409_15053.optimalFilterDegree_antitone_eps`,
  `Papers.arxiv_2409_15053.optimalFilterDegree_full_interval`: optimal filter degree
  `min { m > 0 : ‖p_m - φ‖ < ε ‖φ‖ }`, minimality, tolerance monotonicity, and full-interval value.

## Source correspondence

* Eq. (7) and Section 2.2 (lines 344–362): `chebyshevT_three_term_nat`,
  `chebyshevT_eval_three_term_nat`, `integral_Icc_chebyshevT_mul_div_sqrt`,
  `topologicalClosure_span_chebyshevT_lp_eq_top`.
* Section 2.2 Chebyshev series and analytical coefficients (lines 363–385):
  `memLp_indicator_Icc_measureT`, `idealFilterLp`, `norm_sq_idealFilterLp`,
  `norm_idealFilterLp_pos_iff`, `chebyshevFilterIntegralCoeff`, `chebyshevFilterCoeff`,
  `chebyshevFilterIntegralCoeff_eq_chebyshevFilterCoeff`, `chebyshevFilterCoeff_symm_odd`.
* Section 2.2 truncated polynomial filter and lack of uniform convergence (lines 386–397):
  `chebyshevFilterPoly`, `chebyshevFilterLp`, `natDegree_chebyshevFilterPoly_le`,
  `chebyshevFilterPoly_eval_neg_symm`, `chebyshevFilterPoly_full_interval`,
  `hasSum_chebyshevFilterLp`, `tendsto_chebyshevFilterLp`, `tendsto_norm_sub_chebyshevFilterLp`,
  `norm_sq_sub_chebyshevFilterLp`, `antitone_norm_sub_chebyshevFilterLp`,
  `norm_sub_chebyshevFilterLp_le_of_natDegree_le`,
  `not_tendstoUniformlyOn_chebyshevFilterPoly`, `tendstoUniformlyOn_chebyshevFilterPoly_iff`.
* Eq. (19) in Section 3.2.3 (lines 711–719): `admissibleFilterDegrees`,
  `optimalFilterDegree`, `admissibleFilterDegrees_nonempty`, `optimalFilterDegree_mem`,
  `optimalFilterDegree_pos`, `norm_sub_chebyshevFilterLp_optimalFilterDegree_lt`,
  `norm_sub_chebyshevFilterLp_lt_of_ge_optimalFilterDegree`,
  `le_norm_sub_chebyshevFilterLp_of_lt_optimalFilterDegree`, `optimalFilterDegree_antitone_eps`.
-/

public section

namespace Papers.arxiv_2409_15053

open MeasureTheory Polynomial
open scoped Polynomial

/-! ### Chebyshev recurrence, orthogonality, and completeness bridges -/

/-- Interval integrals against `(1 - z²)⁻¹/²` on `[-1, 1]` agree with integrals against
`Polynomial.Chebyshev.measureT`. -/
private lemma integral_div_sqrt_eq_integral_measureT (f : ℝ → ℝ) :
    (∫ z in (-1 : ℝ)..1, f z / Real.sqrt (1 - z ^ 2)) =
      ∫ z, f z ∂Polynomial.Chebyshev.measureT := by
  rw [Polynomial.Chebyshev.integral_measureT]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [div_eq_mul_inv, Real.sqrt_inv]

/-- Three-term recurrence `T_{i+1} = 2 X T_i - T_{i-1}` for real Chebyshev polynomials of the
first kind indexed by `ℕ` for `1 ≤ i`. -/
theorem chebyshevT_three_term_nat {i : ℕ} (hi : 1 ≤ i) :
    Polynomial.Chebyshev.T ℝ (i + 1) =
      2 * Polynomial.X * Polynomial.Chebyshev.T ℝ i - Polynomial.Chebyshev.T ℝ (i - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp [add_assoc]

/-- Pointwise evaluation form `T_{i+1}(z) = 2 z T_i(z) - T_{i-1}(z)` of the Chebyshev three-term
recurrence for `1 ≤ i`. -/
theorem chebyshevT_eval_three_term_nat {i : ℕ} (hi : 1 ≤ i) (z : ℝ) :
    (Polynomial.Chebyshev.T ℝ (i + 1)).eval z =
      2 * z * (Polynomial.Chebyshev.T ℝ i).eval z -
        (Polynomial.Chebyshev.T ℝ (i - 1)).eval z := by
  have h := congrArg (Polynomial.eval z) (chebyshevT_three_term_nat hi)
  simpa [mul_assoc] using h

/-- Weighted interval-integral orthogonality relation on `[-1, 1]` for real Chebyshev polynomials
of the first kind: the integral equals `π` for `i = j = 0`, `π / 2` for `i = j > 0`, and `0` for
`i ≠ j`. -/
theorem integral_Icc_chebyshevT_mul_div_sqrt (i j : ℕ) :
    ∫ z in (-1 : ℝ)..1,
      ((Polynomial.Chebyshev.T ℝ i).eval z * (Polynomial.Chebyshev.T ℝ j).eval z) /
        Real.sqrt (1 - z ^ 2) =
      if i = j then (if i = 0 then Real.pi else Real.pi / 2) else 0 := by
  rw [integral_div_sqrt_eq_integral_measureT,
    TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0 <;> simp [hi]
  · simp [hij]

/-- Each normalized Chebyshev `L²(measureT)` mode is the reciprocal norm multiple of the
corresponding unnormalized Chebyshev polynomial evaluation. -/
private lemma normalizedChebyshevTLp_eq_inv_sqrt_smul (i : ℕ) :
    TauCeti.normalizedChebyshevTLp ℝ i =
      (Real.sqrt (TauCeti.chebyshevTNormSq i))⁻¹ •
        TauCeti.polynomialEvalChebyshevLp ℝ (Polynomial.Chebyshev.T ℝ i) := by
  rw [TauCeti.polynomialEvalChebyshevLp_T ℝ i, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (TauCeti.chebyshevTNormSq_pos i)), one_smul]

/-- The linear span of the unnormalized Chebyshev polynomial evaluations in `L²(measureT)` agrees
with the linear span of the normalized Chebyshev modes. -/
private lemma span_chebyshevT_lp_eq_span_normalized :
    Submodule.span ℝ
      (Set.range fun i : ℕ ↦ TauCeti.polynomialEvalChebyshevLp ℝ (Polynomial.Chebyshev.T ℝ i)) =
      Submodule.span ℝ (Set.range (TauCeti.normalizedChebyshevTLp ℝ)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [TauCeti.polynomialEvalChebyshevLp_T ℝ i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [normalizedChebyshevTLp_eq_inv_sqrt_smul i]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Completeness of the Chebyshev polynomials of the first kind in `L²(measureT)`: the topological
closure of their linear span is the entire Hilbert space. -/
theorem topologicalClosure_span_chebyshevT_lp_eq_top :
    (Submodule.span ℝ
      (Set.range fun i : ℕ ↦
        TauCeti.polynomialEvalChebyshevLp ℝ (Polynomial.Chebyshev.T ℝ i))).topologicalClosure =
      ⊤ := by
  rw [span_chebyshevT_lp_eq_span_normalized, ← TauCeti.coe_chebyshevTHilbertBasis ℝ]
  exact (TauCeti.chebyshevTHilbertBasis ℝ).dense_span

/-! ### Ideal step filter in `L²(measureT)` and analytical filter coefficients -/

/-- The indicator function `(Set.Icc α β).indicator 1` of any closed interval belongs to
`L²(measureT)`. -/
theorem memLp_indicator_Icc_measureT (α β : ℝ) :
    MeasureTheory.MemLp ((Set.Icc α β).indicator (1 : ℝ → ℝ)) 2 Polynomial.Chebyshev.measureT := by
  refine MemLp.of_bound (measurable_one.indicator measurableSet_Icc).aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun z ↦ ?_
  by_cases hz : z ∈ Set.Icc α β <;> simp [hz]

/-- The ideal spectral step filter `(Set.Icc α β).indicator 1` regarded as an element of
`L²(measureT)`. -/
noncomputable def idealFilterLp (α β : ℝ) :
    MeasureTheory.Lp ℝ 2 Polynomial.Chebyshev.measureT :=
  (memLp_indicator_Icc_measureT α β).toLp ((Set.Icc α β).indicator (1 : ℝ → ℝ))

theorem idealFilterLp_def (α β : ℝ) :
    idealFilterLp α β =
      (memLp_indicator_Icc_measureT α β).toLp ((Set.Icc α β).indicator (1 : ℝ → ℝ)) := by
  rfl

/-- Any representative of `idealFilterLp α β` agrees `measureT`-almost everywhere with
`(Set.Icc α β).indicator 1`. -/
theorem coeFn_idealFilterLp (α β : ℝ) :
    ⇑(idealFilterLp α β) =ᵐ[Polynomial.Chebyshev.measureT]
      (Set.Icc α β).indicator (1 : ℝ → ℝ) :=
  MemLp.coeFn_toLp (memLp_indicator_Icc_measureT α β)

/-- Trigonometric change of variables for Chebyshev-measure integrals restricted to
`[α, β] ⊆ [-1, 1]`: integrating `(Set.Icc α β).indicator 1 * g` against `measureT` transforms into
integrating `θ ↦ g (cos θ)` over `[arccos β, arccos α]`. -/
private lemma integral_indicator_Icc_mul_measureT {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) (g : ℝ → ℝ) :
    ∫ z, (Set.Icc α β).indicator (1 : ℝ → ℝ) z * g z ∂Polynomial.Chebyshev.measureT =
      ∫ θ in Real.arccos β..Real.arccos α, g (Real.cos θ) := by
  have hβ0 : 0 ≤ Real.arccos β := Real.arccos_nonneg β
  have hαπ : Real.arccos α ≤ Real.pi := Real.arccos_le_pi α
  have hβα : Real.arccos β ≤ Real.arccos α := Real.arccos_le_arccos hαβ
  rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos,
    intervalIntegral.integral_of_le Real.pi_nonneg,
    intervalIntegral.integral_of_le hβα]
  have hcos_iff : ∀ θ ∈ Set.Icc 0 Real.pi,
      Real.cos θ ∈ Set.Icc α β ↔ θ ∈ Set.Icc (Real.arccos β) (Real.arccos α) := by
    intro θ hθ
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa [Real.arccos_cos hθ.1 hθ.2] using Real.arccos_le_arccos h2,
        by simpa [Real.arccos_cos hθ.1 hθ.2] using Real.arccos_le_arccos h1⟩
    · rintro ⟨h1, h2⟩
      have hcos_anti := Real.strictAntiOn_cos.antitoneOn
      exact ⟨by simpa [Real.cos_arccos hα (hαβ.trans hβ)] using
          hcos_anti hθ ⟨Real.arccos_nonneg α, hαπ⟩ h2,
        by simpa [Real.cos_arccos (hα.trans hαβ) hβ] using
          hcos_anti ⟨hβ0, hβα.trans hαπ⟩ hθ h1⟩
  have hcongr : ∀ θ ∈ Set.Ioc 0 Real.pi,
      (Set.Icc α β).indicator (1 : ℝ → ℝ) (Real.cos θ) * g (Real.cos θ) =
        (Set.Icc (Real.arccos β) (Real.arccos α)).indicator (fun t ↦ g (Real.cos t)) θ := by
    intro θ hθ
    have hmem := hcos_iff θ ⟨hθ.1.le, hθ.2⟩
    by_cases h : θ ∈ Set.Icc (Real.arccos β) (Real.arccos α)
    · simp [h, hmem.mpr h]
    · simp [h, mt hmem.mp h]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hae_ne : ∀ᵐ θ ∂(volume.restrict (Set.Ioc 0 Real.pi)), θ ≠ Real.arccos β :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (Real.arccos β)))
  have hae_ind :
      (Set.Icc (Real.arccos β) (Real.arccos α)).indicator (fun t ↦ g (Real.cos t))
        =ᵐ[volume.restrict (Set.Ioc 0 Real.pi)]
      (Set.Ioc (Real.arccos β) (Real.arccos α)).indicator (fun t ↦ g (Real.cos t)) := by
    filter_upwards [hae_ne] with θ hθ
    have hiff :
        θ ∈ Set.Icc (Real.arccos β) (Real.arccos α) ↔
          θ ∈ Set.Ioc (Real.arccos β) (Real.arccos α) :=
      ⟨fun h ↦ ⟨lt_of_le_of_ne h.1 hθ.symm, h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
    by_cases h : θ ∈ Set.Ioc (Real.arccos β) (Real.arccos α)
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  rw [integral_congr_ae hae_ind, setIntegral_indicator measurableSet_Ioc]
  have hsub : Set.Ioc (Real.arccos β) (Real.arccos α) ⊆ Set.Ioc 0 Real.pi :=
    fun _ hθ ↦ ⟨lt_of_le_of_lt hβ0 hθ.1, hθ.2.trans hαπ⟩
  rw [Set.inter_eq_right.mpr hsub]

/-- Squared `L²(measureT)` norm of the ideal step filter on `[α, β] ⊆ [-1, 1]`. -/
theorem norm_sq_idealFilterLp {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    ‖idealFilterLp α β‖ ^ 2 = Real.arccos α - Real.arccos β := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  have hae :
      (fun z ↦ inner ℝ (idealFilterLp α β z) (idealFilterLp α β z))
        =ᵐ[Polynomial.Chebyshev.measureT]
      fun z ↦ (Set.Icc α β).indicator (1 : ℝ → ℝ) z * 1 := by
    filter_upwards [coeFn_idealFilterLp α β] with z hz
    rw [hz]
    by_cases h : z ∈ Set.Icc α β <;> simp [h]
  rw [integral_congr_ae hae, integral_indicator_Icc_mul_measureT hα hαβ hβ]
  simp

/-- Positivity characterization of `‖idealFilterLp α β‖` for `[α, β] ⊆ [-1, 1]`: the ideal filter
is nonzero in `L²(measureT)` if and only if `α < β`. -/
theorem norm_idealFilterLp_pos_iff {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    0 < ‖idealFilterLp α β‖ ↔ α < β := by
  have hsq : 0 < ‖idealFilterLp α β‖ ↔ 0 < ‖idealFilterLp α β‖ ^ 2 := by
    constructor
    · intro h
      exact sq_pos_of_pos h
    · intro h
      nlinarith [norm_nonneg (idealFilterLp α β)]
  rw [hsq, norm_sq_idealFilterLp hα hαβ hβ, sub_pos]
  exact ⟨fun h ↦ lt_of_le_of_ne hαβ fun heq ↦ (heq ▸ h).false,
    fun h ↦ Real.arccos_lt_arccos hα h hβ⟩

/-- At a degenerate singleton interval `[α, α]`, the ideal filter vanishes in `L²(measureT)`. -/
@[simp, grind =]
theorem idealFilterLp_self (α : ℝ) : idealFilterLp α α = 0 := by
  by_cases hα : α ∈ Set.Icc (-1 : ℝ) 1
  · rw [← norm_eq_zero]
    have hsq := norm_sq_idealFilterLp hα.1 le_rfl hα.2
    rw [sub_self, sq_eq_zero_iff] at hsq
    exact hsq
  · rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [coeFn_idealFilterLp α α, TauCeti.ae_mem_Icc_measureT] with z hz hmem
    rw [hz, Pi.zero_apply, Set.Icc_self]
    have hne : z ≠ α := fun heq ↦ hα (heq ▸ hmem)
    simp [hne]

/-- Integral Chebyshev expansion coefficient
`b_i = ((2 - δ_{i0}) / π) ∫_{-1}^1 φ(z) T_i(z) / √(1 - z²) dz` of the ideal filter
`φ = (Set.Icc α β).indicator 1`. -/
noncomputable def chebyshevFilterIntegralCoeff (α β : ℝ) (i : ℕ) : ℝ :=
  ((2 - if i = 0 then (1 : ℝ) else 0) / Real.pi) *
    ∫ z in (-1 : ℝ)..1,
      ((Set.Icc α β).indicator (1 : ℝ → ℝ) z * (Polynomial.Chebyshev.T ℝ i).eval z) /
        Real.sqrt (1 - z ^ 2)

theorem chebyshevFilterIntegralCoeff_def (α β : ℝ) (i : ℕ) :
    chebyshevFilterIntegralCoeff α β i =
      ((2 - if i = 0 then (1 : ℝ) else 0) / Real.pi) *
        ∫ z in (-1 : ℝ)..1,
          ((Set.Icc α β).indicator (1 : ℝ → ℝ) z * (Polynomial.Chebyshev.T ℝ i).eval z) /
            Real.sqrt (1 - z ^ 2) := by
  rfl

/-- Closed-form analytical Jackson coefficient `b_i` of the Chebyshev series of
`(Set.Icc α β).indicator 1`. -/
noncomputable def chebyshevFilterCoeff (α β : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then (Real.arccos α - Real.arccos β) / Real.pi
  else 2 * (Real.sin ((i : ℝ) * Real.arccos α) - Real.sin ((i : ℝ) * Real.arccos β)) /
    ((i : ℝ) * Real.pi)

theorem chebyshevFilterCoeff_def (α β : ℝ) (i : ℕ) :
    chebyshevFilterCoeff α β i =
      if i = 0 then (Real.arccos α - Real.arccos β) / Real.pi
      else 2 * (Real.sin ((i : ℝ) * Real.arccos α) - Real.sin ((i : ℝ) * Real.arccos β)) /
        ((i : ℝ) * Real.pi) := by
  rfl

@[simp, grind =]
theorem chebyshevFilterCoeff_zero (α β : ℝ) :
    chebyshevFilterCoeff α β 0 = (Real.arccos α - Real.arccos β) / Real.pi := by
  simp [chebyshevFilterCoeff]

/-- Formula for the `i`-th analytical Chebyshev filter coefficient in positive degree `0 < i`. -/
theorem chebyshevFilterCoeff_of_pos (α β : ℝ) {i : ℕ} (hi : 0 < i) :
    chebyshevFilterCoeff α β i =
      2 * (Real.sin ((i : ℝ) * Real.arccos α) - Real.sin ((i : ℝ) * Real.arccos β)) /
        ((i : ℝ) * Real.pi) := by
  simp [chebyshevFilterCoeff, hi.ne']

/-- Exact equality between the Chebyshev integral coefficient and the closed-form analytical
formula for `[α, β] ⊆ [-1, 1]` and all degrees `i : ℕ`. -/
theorem chebyshevFilterIntegralCoeff_eq_chebyshevFilterCoeff {α β : ℝ} (hα : -1 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 1) (i : ℕ) :
    chebyshevFilterIntegralCoeff α β i = chebyshevFilterCoeff α β i := by
  rw [chebyshevFilterIntegralCoeff_def, integral_div_sqrt_eq_integral_measureT,
    integral_indicator_Icc_mul_measureT hα hαβ hβ]
  by_cases hi : i = 0
  · subst hi
    simp [chebyshevFilterCoeff_zero]
    ring
  · have hi_real : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hi
    rw [chebyshevFilterCoeff_of_pos α β (Nat.pos_of_ne_zero hi)]
    simp only [hi, ↓reduceIte, sub_zero]
    have hcos : ∀ θ : ℝ,
        (Polynomial.Chebyshev.T ℝ i).eval (Real.cos θ) = Real.cos ((i : ℝ) * θ) :=
      fun _ ↦ by simp
    simp_rw [hcos]
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hi_real, integral_cos,
      smul_eq_mul]
    field_simp [hi_real, Real.pi_ne_zero]

/-- On the full spectral interval `[-1, 1]`, the zeroth Chebyshev filter coefficient equals `1`. -/
theorem chebyshevFilterCoeff_full_interval_zero :
    chebyshevFilterCoeff (-1) 1 0 = 1 := by
  simp [Real.pi_ne_zero]

/-- On the full spectral interval `[-1, 1]`, all positive-degree Chebyshev filter coefficients
vanish. -/
@[simp, grind =]
theorem chebyshevFilterCoeff_full_interval_succ (i : ℕ) :
    chebyshevFilterCoeff (-1) 1 (i + 1) = 0 := by
  rw [chebyshevFilterCoeff_of_pos (-1) 1 (Nat.succ_pos i), Real.arccos_neg_one, Real.arccos_one,
    mul_zero, Real.sin_zero, sub_zero, Real.sin_nat_mul_pi, mul_zero, zero_div]

@[simp, grind =]
theorem chebyshevFilterCoeff_self (α : ℝ) (i : ℕ) :
    chebyshevFilterCoeff α α i = 0 := by
  by_cases hi : i = 0 <;> simp [chebyshevFilterCoeff, hi]

/-- On any symmetric interval `[-β, β]`, all odd-degree Chebyshev filter coefficients vanish. -/
theorem chebyshevFilterCoeff_symm_odd (β : ℝ) (k : ℕ) :
    chebyshevFilterCoeff (-β) β (2 * k + 1) = 0 := by
  rw [chebyshevFilterCoeff_of_pos (-β) β (Nat.succ_pos (2 * k)), Real.arccos_neg]
  have hsin :
      Real.sin ((↑(2 * k + 1) : ℝ) * (Real.pi - Real.arccos β)) =
        Real.sin ((↑(2 * k + 1) : ℝ) * Real.arccos β) := by
    have harg :
        (↑(2 * k + 1) : ℝ) * (Real.pi - Real.arccos β) =
          Real.pi - (↑(2 * k + 1) : ℝ) * Real.arccos β + ((k : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_int_mul_two_pi _ (k : ℤ), Real.sin_pi_sub]
  rw [hsin, sub_self, mul_zero, zero_div]

/-- Normalization factor identity `(2 - δ_{i0}) / π = (chebyshevTNormSq i)⁻¹`. -/
private lemma two_sub_ite_div_pi_eq_inv_normSq (i : ℕ) :
    (2 - if i = 0 then (1 : ℝ) else 0) / Real.pi = (TauCeti.chebyshevTNormSq i)⁻¹ := by
  by_cases hi : i = 0
  · subst hi
    simp
    ring
  · simp [hi]

/-- Coordinate of `idealFilterLp α β` in `TauCeti.chebyshevTHilbertBasis ℝ` in terms of
`chebyshevFilterCoeff α β i` for `[α, β] ⊆ [-1, 1]`. -/
private lemma chebyshevTHilbertBasis_repr_idealFilterLp {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) (i : ℕ) :
    (TauCeti.chebyshevTHilbertBasis ℝ).repr (idealFilterLp α β) i =
      Real.sqrt (TauCeti.chebyshevTNormSq i) * chebyshevFilterCoeff α β i := by
  have hpos := TauCeti.chebyshevTNormSq_pos i
  rw [TauCeti.chebyshevTHilbertBasis_repr_apply,
    ← chebyshevFilterIntegralCoeff_eq_chebyshevFilterCoeff hα hαβ hβ i,
    chebyshevFilterIntegralCoeff_def, two_sub_ite_div_pi_eq_inv_normSq,
    integral_div_sqrt_eq_integral_measureT]
  have hae :
      (fun x : ℝ ↦ (algebraMap ℝ ℝ) (TauCeti.normalizedChebyshevT i x) * idealFilterLp α β x)
        =ᵐ[Polynomial.Chebyshev.measureT]
      fun x : ℝ ↦ (Real.sqrt (TauCeti.chebyshevTNormSq i))⁻¹ *
        ((Set.Icc α β).indicator (1 : ℝ → ℝ) x * (Polynomial.Chebyshev.T ℝ i).eval x) := by
    filter_upwards [coeFn_idealFilterLp α β] with x hx
    rw [hx, TauCeti.normalizedChebyshevT_def]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, div_eq_mul_inv]
    ring
  rw [integral_congr_ae hae, integral_const_mul]
  field_simp [Real.sqrt_ne_zero'.mpr hpos, hpos.ne']
  rw [Real.sq_sqrt hpos.le]
  ring

/-! ### Truncated filter polynomial, `L²(measureT)` convergence, Parseval, and optimality -/

/-- Truncated degree-`m` Chebyshev filter polynomial `p_m = ∑_{i=0}^m b_i T_i`. -/
noncomputable def chebyshevFilterPoly (α β : ℝ) (m : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (m + 1), chebyshevFilterCoeff α β i • Polynomial.Chebyshev.T ℝ i

theorem chebyshevFilterPoly_def (α β : ℝ) (m : ℕ) :
    chebyshevFilterPoly α β m =
      ∑ i ∈ Finset.range (m + 1), chebyshevFilterCoeff α β i • Polynomial.Chebyshev.T ℝ i := by
  rfl

/-- Recurrence in the truncation degree `m` for `chebyshevFilterPoly`. -/
theorem chebyshevFilterPoly_succ (α β : ℝ) (m : ℕ) :
    chebyshevFilterPoly α β (m + 1) =
      chebyshevFilterPoly α β m +
        chebyshevFilterCoeff α β (m + 1) • Polynomial.Chebyshev.T ℝ (m + 1) := by
  rw [chebyshevFilterPoly_def, chebyshevFilterPoly_def, Finset.sum_range_succ]
  push_cast
  rfl

@[simp, grind =]
theorem chebyshevFilterPoly_eval (α β : ℝ) (m : ℕ) (z : ℝ) :
    (chebyshevFilterPoly α β m).eval z =
      ∑ i ∈ Finset.range (m + 1),
        chebyshevFilterCoeff α β i * (Polynomial.Chebyshev.T ℝ i).eval z := by
  induction m with
  | zero => simp [chebyshevFilterPoly_def]
  | succ m ih =>
    rw [chebyshevFilterPoly_succ, Polynomial.eval_add, Polynomial.eval_smul, smul_eq_mul,
      Finset.sum_range_succ, ih]
    push_cast
    rfl

/-- Embedding of the truncated Chebyshev filter polynomial `chebyshevFilterPoly α β m` into
`L²(measureT)`. -/
noncomputable def chebyshevFilterLp (α β : ℝ) (m : ℕ) :
    MeasureTheory.Lp ℝ 2 Polynomial.Chebyshev.measureT :=
  TauCeti.polynomialEvalChebyshevLp ℝ (chebyshevFilterPoly α β m)

theorem chebyshevFilterLp_def (α β : ℝ) (m : ℕ) :
    chebyshevFilterLp α β m =
      TauCeti.polynomialEvalChebyshevLp ℝ (chebyshevFilterPoly α β m) := by
  rfl

/-- Expansion of `chebyshevFilterLp α β m` as a partial sum in `L²(measureT)`. -/
theorem chebyshevFilterLp_eq_sum (α β : ℝ) (m : ℕ) :
    chebyshevFilterLp α β m =
      ∑ i ∈ Finset.range (m + 1),
        chebyshevFilterCoeff α β i •
          TauCeti.polynomialEvalChebyshevLp ℝ (Polynomial.Chebyshev.T ℝ i) := by
  rw [chebyshevFilterLp_def, chebyshevFilterPoly_def, map_sum]
  simp only [map_smul]

/-- Pointwise almost-everywhere representative of `chebyshevFilterLp α β m`. -/
theorem coeFn_chebyshevFilterLp (α β : ℝ) (m : ℕ) :
    ⇑(chebyshevFilterLp α β m) =ᵐ[Polynomial.Chebyshev.measureT]
      fun z ↦ (chebyshevFilterPoly α β m).eval z := by
  simpa [chebyshevFilterLp_def] using
    TauCeti.coeFn_polynomialEvalChebyshevLp ℝ (chebyshevFilterPoly α β m)

/-- The truncated Chebyshev filter polynomial `chebyshevFilterPoly α β m` has degree at most `m`. -/
theorem natDegree_chebyshevFilterPoly_le (α β : ℝ) (m : ℕ) :
    (chebyshevFilterPoly α β m).natDegree ≤ m := by
  rw [chebyshevFilterPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [Polynomial.Chebyshev.natDegree_T]
  simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

/-- On any symmetric interval `[-β, β]`, the truncated Chebyshev filter polynomial is an even
function on `ℝ`. -/
theorem chebyshevFilterPoly_eval_neg_symm (β : ℝ) (m : ℕ) (z : ℝ) :
    (chebyshevFilterPoly (-β) β m).eval (-z) = (chebyshevFilterPoly (-β) β m).eval z := by
  simp only [chebyshevFilterPoly_eval]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases i.even_or_odd with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hneg : ((k + k : ℕ) : ℤ).negOnePow = 1 := by
      refine Int.negOnePow_even _ ⟨k, ?_⟩
      push_cast
      ring
    rw [Polynomial.Chebyshev.T_eval_neg, hneg]
    simp
  · rw [chebyshevFilterCoeff_symm_odd β k, zero_mul, zero_mul]

/-- On the full interval `[-1, 1]`, every truncated Chebyshev filter polynomial is identically
`1`. -/
@[simp, grind =]
theorem chebyshevFilterPoly_full_interval (m : ℕ) :
    chebyshevFilterPoly (-1) 1 m = 1 := by
  rw [chebyshevFilterPoly_def, Finset.sum_range_succ']
  simp

@[simp, grind =]
theorem chebyshevFilterPoly_self (α : ℝ) (m : ℕ) :
    chebyshevFilterPoly α α m = 0 := by
  simp [chebyshevFilterPoly_def]

/-- Each unnormalized Chebyshev term `b_i • T_i` in `L²(measureT)` agrees with the corresponding
orthonormal basis projection term `⟪ψ_i, φ⟫ • ψ_i` for `[α, β] ⊆ [-1, 1]`. -/
private lemma chebyshevFilter_term_eq_basis_term {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) (i : ℕ) :
    chebyshevFilterCoeff α β i •
        TauCeti.polynomialEvalChebyshevLp ℝ (Polynomial.Chebyshev.T ℝ i) =
      ((TauCeti.chebyshevTHilbertBasis ℝ).repr (idealFilterLp α β) i) •
        TauCeti.normalizedChebyshevTLp ℝ i := by
  rw [chebyshevTHilbertBasis_repr_idealFilterLp hα hαβ hβ i,
    TauCeti.polynomialEvalChebyshevLp_T ℝ i, smul_smul, mul_comm]

/-- Convergent Chebyshev series of the ideal step filter `idealFilterLp α β` in `L²(measureT)` for
`[α, β] ⊆ [-1, 1]`. -/
theorem hasSum_chebyshevFilterLp {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    HasSum
      (fun i : ℕ ↦
        chebyshevFilterCoeff α β i •
          TauCeti.polynomialEvalChebyshevLp ℝ (Polynomial.Chebyshev.T ℝ i))
      (idealFilterLp α β) := by
  have hexp := (TauCeti.chebyshevTHilbertBasis ℝ).hasSum_repr (idealFilterLp α β)
  simpa only [TauCeti.coe_chebyshevTHilbertBasis,
    ← chebyshevFilter_term_eq_basis_term hα hαβ hβ] using hexp

/-- The truncated Chebyshev filter `chebyshevFilterLp α β m` converges to `idealFilterLp α β` in
`L²(measureT)` as `m → ∞` for `[α, β] ⊆ [-1, 1]`. -/
theorem tendsto_chebyshevFilterLp {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (chebyshevFilterLp α β) Filter.atTop (nhds (idealFilterLp α β)) := by
  have hsum := (hasSum_chebyshevFilterLp hα hαβ hβ).tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, ← chebyshevFilterLp_eq_sum] using hsum

/-- The `L²(measureT)` approximation error `‖chebyshevFilterLp α β m - idealFilterLp α β‖` tends to
`0` as `m → ∞` for `[α, β] ⊆ [-1, 1]`. -/
theorem tendsto_norm_sub_chebyshevFilterLp {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Filter.Tendsto (fun m ↦ ‖chebyshevFilterLp α β m - idealFilterLp α β‖)
      Filter.atTop (nhds 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_chebyshevFilterLp hα hαβ hβ)

/-- Orthogonality of the truncation residual `chebyshevFilterLp α β m - idealFilterLp α β` against
the first `m + 1` normalized Chebyshev modes for `[α, β] ⊆ [-1, 1]`. -/
private lemma inner_normalizedChebyshevTLp_sub_eq_zero {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) {m i : ℕ} (hi : i ∈ Finset.range (m + 1)) :
    inner ℝ (TauCeti.normalizedChebyshevTLp ℝ i)
      (chebyshevFilterLp α β m - idealFilterLp α β) = 0 := by
  have hortho := TauCeti.orthonormal_normalizedChebyshevTLp_real
  have hpm :
      chebyshevFilterLp α β m =
        ∑ j ∈ Finset.range (m + 1),
          ((TauCeti.chebyshevTHilbertBasis ℝ).repr (idealFilterLp α β) j) •
            TauCeti.normalizedChebyshevTLp ℝ j := by
    rw [chebyshevFilterLp_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ chebyshevFilter_term_eq_basis_term hα hαβ hβ j
  rw [inner_sub_right, hpm, hortho.inner_right_sum _ hi,
    (TauCeti.chebyshevTHilbertBasis ℝ).repr_apply_apply, TauCeti.coe_chebyshevTHilbertBasis,
    sub_self]

/-- Orthogonality of the truncation residual `chebyshevFilterLp α β m - idealFilterLp α β` against
every vector in the span of the first `m + 1` normalized Chebyshev modes. -/
private lemma inner_sub_chebyshevFilterLp_eq_zero_of_mem_span {α β : ℝ} (hα : -1 ≤ α)
    (hαβ : α ≤ β) (hβ : β ≤ 1) {m : ℕ} {w : Lp ℝ 2 Polynomial.Chebyshev.measureT}
    (hw : w ∈ Submodule.span ℝ (TauCeti.normalizedChebyshevTLp ℝ '' ↑(Finset.range (m + 1)))) :
    inner ℝ w (chebyshevFilterLp α β m - idealFilterLp α β) = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hw
  rintro _ ⟨i, hi, rfl⟩
  exact inner_normalizedChebyshevTLp_sub_eq_zero hα hαβ hβ hi

/-- `chebyshevFilterLp α β m` lies in the span of the first `m + 1` normalized Chebyshev modes. -/
private lemma chebyshevFilterLp_mem_span_range (α β : ℝ) (m : ℕ) :
    chebyshevFilterLp α β m ∈
      Submodule.span ℝ (TauCeti.normalizedChebyshevTLp ℝ '' ↑(Finset.range (m + 1))) := by
  rw [chebyshevFilterLp_eq_sum]
  refine Submodule.sum_mem _ fun i hi ↦ ?_
  rw [TauCeti.polynomialEvalChebyshevLp_T ℝ i, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

/-- Closed-form Parseval identity for the squared `L²(measureT)` truncation error of the degree-`m`
Chebyshev filter polynomial on `[α, β] ⊆ [-1, 1]`. -/
theorem norm_sq_sub_chebyshevFilterLp {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1)
    (m : ℕ) :
    ‖chebyshevFilterLp α β m - idealFilterLp α β‖ ^ 2 =
      (Real.arccos α - Real.arccos β) -
        (Real.pi * chebyshevFilterCoeff α β 0 ^ 2 +
          (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 m, chebyshevFilterCoeff α β i ^ 2) := by
  set p := chebyshevFilterLp α β m
  set φ := idealFilterLp α β
  have horth : inner ℝ p (φ - p) = 0 := by
    rw [← neg_sub p φ, inner_neg_right,
      inner_sub_chebyshevFilterLp_eq_zero_of_mem_span hα hαβ hβ
        (chebyshevFilterLp_mem_span_range α β m),
      neg_zero]
  have hpyth : ‖φ‖ ^ 2 = ‖p‖ ^ 2 + ‖p - φ‖ ^ 2 := by
    have hadd : p + (φ - p) = φ := add_sub_cancel p φ
    have hsq := norm_add_sq_real p (φ - p)
    rw [hadd, horth, mul_zero, add_zero, norm_sub_rev φ p] at hsq
    exact hsq
  have hp_norm :
      ‖p‖ ^ 2 =
        Real.pi * chebyshevFilterCoeff α β 0 ^ 2 +
          (Real.pi / 2) * ∑ i ∈ Finset.Icc 1 m, chebyshevFilterCoeff α β i ^ 2 := by
    have hp_sum :
        p = ∑ i ∈ Finset.range (m + 1),
          (chebyshevFilterCoeff α β i * Real.sqrt (TauCeti.chebyshevTNormSq i)) •
            TauCeti.normalizedChebyshevTLp ℝ i := by
      dsimp only [p]
      rw [chebyshevFilterLp_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [TauCeti.polynomialEvalChebyshevLp_T ℝ i, smul_smul]
    rw [← real_inner_self_eq_norm_sq, hp_sum,
      TauCeti.orthonormal_normalizedChebyshevTLp_real.inner_sum]
    have hterm :
        ∀ i ∈ Finset.range (m + 1),
          (starRingEnd ℝ) (chebyshevFilterCoeff α β i * Real.sqrt (TauCeti.chebyshevTNormSq i)) *
              (chebyshevFilterCoeff α β i * Real.sqrt (TauCeti.chebyshevTNormSq i)) =
            TauCeti.chebyshevTNormSq i * chebyshevFilterCoeff α β i ^ 2 := by
      intro i _
      have hpos := (TauCeti.chebyshevTNormSq_pos i).le
      simp only [RCLike.conj_to_real]
      calc
        (chebyshevFilterCoeff α β i * Real.sqrt (TauCeti.chebyshevTNormSq i)) *
            (chebyshevFilterCoeff α β i * Real.sqrt (TauCeti.chebyshevTNormSq i))
            = Real.sqrt (TauCeti.chebyshevTNormSq i) ^ 2 * chebyshevFilterCoeff α β i ^ 2 := by
              ring
        _ = TauCeti.chebyshevTNormSq i * chebyshevFilterCoeff α β i ^ 2 := by
              rw [Real.sq_sqrt hpos]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp), TauCeti.chebyshevTNormSq_zero]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_ne : i ≠ 0 := by
      have h1 := (Finset.mem_Icc.mp hi).1
      omega
    rw [TauCeti.chebyshevTNormSq_of_ne_zero hi_ne]
  rw [norm_sq_idealFilterLp hα hαβ hβ, hp_norm] at hpyth
  linarith

/-- Increasing the truncation degree `m` monotonically decreases (in the non-strict sense) the
`L²(measureT)` approximation error on `[α, β] ⊆ [-1, 1]`. -/
theorem antitone_norm_sub_chebyshevFilterLp {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    Antitone (fun m : ℕ ↦ ‖chebyshevFilterLp α β m - idealFilterLp α β‖) := by
  intro m₁ m₂ hm
  have hsub :
      ∑ i ∈ Finset.Icc 1 m₁, chebyshevFilterCoeff α β i ^ 2 ≤
        ∑ i ∈ Finset.Icc 1 m₂, chebyshevFilterCoeff α β i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hm) fun _ _ _ ↦ sq_nonneg _
  have hsq :
      ‖chebyshevFilterLp α β m₂ - idealFilterLp α β‖ ^ 2 ≤
        ‖chebyshevFilterLp α β m₁ - idealFilterLp α β‖ ^ 2 := by
    rw [norm_sq_sub_chebyshevFilterLp hα hαβ hβ m₁, norm_sq_sub_chebyshevFilterLp hα hαβ hβ m₂]
    nlinarith [Real.pi_pos]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Every real polynomial of degree at most `m` embeds via `polynomialEvalChebyshevLp` into the
span of the first `m + 1` normalized Chebyshev modes. -/
private lemma polynomialEvalChebyshevLp_mem_span_range_of_natDegree_le {m : ℕ} {q : ℝ[X]}
    (hq : q.natDegree ≤ m) :
    TauCeti.polynomialEvalChebyshevLp ℝ q ∈
      Submodule.span ℝ (TauCeti.normalizedChebyshevTLp ℝ '' ↑(Finset.range (m + 1))) := by
  have hunit : ∀ i ≤ m, IsUnit ((Polynomial.Chebyshev.chebyshevTSequence ℝ) i).leadingCoeff := by
    intro i _
    change IsUnit (Polynomial.Chebyshev.T ℝ i).leadingCoeff
    rw [Polynomial.Chebyshev.leadingCoeff_T]
    exact IsUnit.pow _ (Ne.isUnit (by norm_num : (2 : ℝ) ≠ 0))
  have hmem_poly :
      q ∈ Submodule.span ℝ ((Polynomial.Chebyshev.chebyshevTSequence ℝ) '' Set.Iic m) := by
    rw [(Polynomial.Chebyshev.chebyshevTSequence ℝ).span_degreeLE hunit, Polynomial.mem_degreeLE]
    exact Polynomial.degree_le_of_natDegree_le hq
  let S := Submodule.span ℝ (TauCeti.normalizedChebyshevTLp ℝ '' ↑(Finset.range (m + 1)))
  refine Submodule.span_induction ?_
    ((TauCeti.polynomialEvalChebyshevLp ℝ).map_zero ▸ S.zero_mem)
    (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact S.add_mem hx hy)
    (fun c _ _ hx ↦ by rw [map_smul]; exact S.smul_mem c hx) hmem_poly
  rintro _ ⟨i, hi, rfl⟩
  change TauCeti.polynomialEvalChebyshevLp ℝ (Polynomial.Chebyshev.T ℝ i) ∈ S
  rw [TauCeti.polynomialEvalChebyshevLp_T ℝ i]
  have hi_range : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  exact S.smul_mem _ (Submodule.subset_span ⟨i, hi_range, rfl⟩)

/-- Best `L²(measureT)` polynomial approximation property: among all real polynomials `q` of degree
at most `m`, `chebyshevFilterPoly α β m` minimizes the `L²(measureT)` distance to the ideal filter
`idealFilterLp α β` for `[α, β] ⊆ [-1, 1]`. -/
theorem norm_sub_chebyshevFilterLp_le_of_natDegree_le {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) {m : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ m) :
    ‖chebyshevFilterLp α β m - idealFilterLp α β‖ ≤
      ‖TauCeti.polynomialEvalChebyshevLp ℝ q - idealFilterLp α β‖ := by
  set p := chebyshevFilterLp α β m
  set φ := idealFilterLp α β
  set Q := TauCeti.polynomialEvalChebyshevLp ℝ q
  have hQ_sub_p :
      Q - p ∈ Submodule.span ℝ (TauCeti.normalizedChebyshevTLp ℝ '' ↑(Finset.range (m + 1))) :=
    Submodule.sub_mem _ (polynomialEvalChebyshevLp_mem_span_range_of_natDegree_le hq)
      (chebyshevFilterLp_mem_span_range α β m)
  have horth : inner ℝ (Q - p) (p - φ) = 0 :=
    inner_sub_chebyshevFilterLp_eq_zero_of_mem_span hα hαβ hβ hQ_sub_p
  have hpyth : ‖Q - φ‖ ^ 2 = ‖Q - p‖ ^ 2 + ‖p - φ‖ ^ 2 := by
    have hsplit : (Q - p) + (p - φ) = Q - φ := sub_add_sub_cancel Q p φ
    have hsq := norm_add_sq_real (Q - p) (p - φ)
    rw [hsplit, horth, mul_zero, add_zero] at hsq
    exact hsq
  have hle : ‖p - φ‖ ^ 2 ≤ ‖Q - φ‖ ^ 2 := by
    nlinarith [sq_nonneg ‖Q - p‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-! ### Discontinuity of the ideal filter and failure of uniform convergence -/

/-- For `[α, β] ⊆ [-1, 1]`, the ideal step filter `(Set.Icc α β).indicator 1` is continuous on
`[-1, 1]` if and only if `[α, β] = [-1, 1]`. -/
theorem continuousOn_indicator_Icc_iff {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ 1) :
    ContinuousOn ((Set.Icc α β).indicator (1 : ℝ → ℝ)) (Set.Icc (-1) 1) ↔ α = -1 ∧ β = 1 := by
  constructor
  · intro hcont
    by_contra hne
    have hlt : -1 < α ∨ β < 1 := by
      rcases eq_or_lt_of_le hα with rfl | h1
      · right
        exact lt_of_le_of_ne hβ fun h2 ↦ hne ⟨rfl, h2⟩
      · exact Or.inl h1
    rcases hlt with hα_lt | hβ_lt
    · have hsub : Set.Icc (-1) α ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc_right (hαβ.trans hβ)
      have hivt := intermediate_value_Icc hα_lt.le (hcont.mono hsub)
      have hleft : (Set.Icc α β).indicator (1 : ℝ → ℝ) (-1) = 0 :=
        Set.indicator_of_notMem (fun h : (-1 : ℝ) ∈ Set.Icc α β ↦ hα_lt.not_ge h.1) _
      have hright : (Set.Icc α β).indicator (1 : ℝ → ℝ) α = 1 := by simp [hαβ]
      rw [hleft, hright] at hivt
      obtain ⟨z, _, hz⟩ := @hivt (1 / 2) ⟨by norm_num, by norm_num⟩
      by_cases hmem : z ∈ Set.Icc α β <;> simp [hmem] at hz
    · have hsub : Set.Icc β 1 ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc_left (hα.trans hαβ)
      have hivt := intermediate_value_Icc' hβ_lt.le (hcont.mono hsub)
      have hleft : (Set.Icc α β).indicator (1 : ℝ → ℝ) β = 1 := by simp [hαβ]
      have hright : (Set.Icc α β).indicator (1 : ℝ → ℝ) 1 = 0 :=
        Set.indicator_of_notMem (fun h : (1 : ℝ) ∈ Set.Icc α β ↦ hβ_lt.not_ge h.2) _
      rw [hleft, hright] at hivt
      obtain ⟨z, _, hz⟩ := @hivt (1 / 2) ⟨by norm_num, by norm_num⟩
      by_cases hmem : z ∈ Set.Icc α β <;> simp [hmem] at hz
  · rintro ⟨rfl, rfl⟩
    exact continuousOn_const.congr fun z hz ↦ Set.indicator_of_mem hz _

/-- Whenever `[α, β] ⊆ [-1, 1]` is a proper subinterval `(α, β) ≠ (-1, 1)`, the truncated Chebyshev
filter polynomials fail to converge uniformly to `(Set.Icc α β).indicator 1` on `[-1, 1]`. -/
theorem not_tendstoUniformlyOn_chebyshevFilterPoly {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) (hne : (α, β) ≠ (-1, 1)) :
    ¬ TendstoUniformlyOn (fun m z ↦ (chebyshevFilterPoly α β m).eval z)
        ((Set.Icc α β).indicator (1 : ℝ → ℝ)) Filter.atTop (Set.Icc (-1) 1) := by
  intro hunif
  have hfreq :
      ∃ᶠ m : ℕ in Filter.atTop,
        ContinuousOn (fun z ↦ (chebyshevFilterPoly α β m).eval z) (Set.Icc (-1) 1) :=
    (Filter.Eventually.of_forall fun m ↦
      (chebyshevFilterPoly α β m).continuous.continuousOn).frequently
  have hcont := hunif.continuousOn hfreq
  have hab := (continuousOn_indicator_Icc_iff hα hαβ hβ).mp hcont
  exact hne (Prod.ext hab.1 hab.2)

/-- Sharp characterization of uniform convergence of `chebyshevFilterPoly α β m` on `[-1, 1]` for
`[α, β] ⊆ [-1, 1]`: uniform convergence holds if and only if `α = -1 ∧ β = 1`. -/
theorem tendstoUniformlyOn_chebyshevFilterPoly_iff {α β : ℝ} (hα : -1 ≤ α) (hαβ : α ≤ β)
    (hβ : β ≤ 1) :
    TendstoUniformlyOn (fun m z ↦ (chebyshevFilterPoly α β m).eval z)
        ((Set.Icc α β).indicator (1 : ℝ → ℝ)) Filter.atTop (Set.Icc (-1) 1) ↔
      α = -1 ∧ β = 1 := by
  constructor
  · intro hunif
    by_contra hne
    exact not_tendstoUniformlyOn_chebyshevFilterPoly hα hαβ hβ
      (fun hpair ↦ hne ⟨Prod.mk.inj hpair |>.1, Prod.mk.inj hpair |>.2⟩) hunif
  · rintro ⟨rfl, rfl⟩
    have hconst :
        TendstoUniformlyOn (fun (_ : ℕ) (_ : ℝ) ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
          Filter.atTop (Set.Icc (-1) 1) :=
      tendsto_const_nhds.tendstoUniformlyOn_const (Set.Icc (-1) 1)
    refine (hconst.congr ?_).congr_right fun z hz ↦ by simp [hz]
    exact Filter.Eventually.of_forall fun m z _ ↦ by simp

/-! ### Optimal filter degree -/

/-- Set of positive polynomial degrees `m > 0` achieving relative `L²(measureT)` filter error
strictly below `ε`: `{m > 0 | ‖p_m - φ‖ < ε ‖φ‖}`. -/
def admissibleFilterDegrees (α β ε : ℝ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ ‖chebyshevFilterLp α β m - idealFilterLp α β‖ < ε * ‖idealFilterLp α β‖}

theorem admissibleFilterDegrees_def (α β ε : ℝ) :
    admissibleFilterDegrees α β ε =
      {m : ℕ |
        0 < m ∧ ‖chebyshevFilterLp α β m - idealFilterLp α β‖ < ε * ‖idealFilterLp α β‖} := by
  rfl

@[simp, grind =]
theorem mem_admissibleFilterDegrees_iff {α β ε : ℝ} {m : ℕ} :
    m ∈ admissibleFilterDegrees α β ε ↔
      0 < m ∧ ‖chebyshevFilterLp α β m - idealFilterLp α β‖ < ε * ‖idealFilterLp α β‖ := by
  rfl

/-- Optimal Chebyshev filter truncation degree `m = min { m > 0 : ‖p_m - φ‖ < ε ‖φ‖ }`. -/
noncomputable def optimalFilterDegree (α β ε : ℝ) : ℕ :=
  sInf (admissibleFilterDegrees α β ε)

theorem optimalFilterDegree_def (α β ε : ℝ) :
    optimalFilterDegree α β ε = sInf (admissibleFilterDegrees α β ε) := by
  rfl

/-- For every nondegenerate subinterval `[α, β] ⊆ [-1, 1]` with `α < β` and every positive
tolerance `0 < ε`, there exists a positive polynomial degree achieving relative `L²(measureT)`
error strictly below `ε`. -/
theorem admissibleFilterDegrees_nonempty {α β ε : ℝ} (hα : -1 ≤ α) (hαβ : α < β) (hβ : β ≤ 1)
    (hε : 0 < ε) :
    (admissibleFilterDegrees α β ε).Nonempty := by
  have hnorm_pos : 0 < ‖idealFilterLp α β‖ :=
    (norm_idealFilterLp_pos_iff hα hαβ.le hβ).mpr hαβ
  have hbound_pos : 0 < ε * ‖idealFilterLp α β‖ := mul_pos hε hnorm_pos
  have hev :
      ∀ᶠ m : ℕ in Filter.atTop,
        ‖chebyshevFilterLp α β m - idealFilterLp α β‖ < ε * ‖idealFilterLp α β‖ :=
    (tendsto_norm_sub_chebyshevFilterLp hα hαβ.le hβ).eventually (gt_mem_nhds hbound_pos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  exact ⟨M + 1, Nat.succ_pos M, hM (M + 1) (Nat.le_succ M)⟩

/-- The optimal filter degree satisfies the admissibility condition `0 < m` and
`‖p_m - φ‖ < ε ‖φ‖` whenever `-1 ≤ α < β ≤ 1` and `0 < ε`. -/
theorem optimalFilterDegree_mem {α β ε : ℝ} (hα : -1 ≤ α) (hαβ : α < β) (hβ : β ≤ 1)
    (hε : 0 < ε) :
    optimalFilterDegree α β ε ∈ admissibleFilterDegrees α β ε :=
  Nat.sInf_mem (admissibleFilterDegrees_nonempty hα hαβ hβ hε)

/-- Positivity of `optimalFilterDegree α β ε` for `-1 ≤ α < β ≤ 1` and `0 < ε`. -/
theorem optimalFilterDegree_pos {α β ε : ℝ} (hα : -1 ≤ α) (hαβ : α < β) (hβ : β ≤ 1)
    (hε : 0 < ε) :
    0 < optimalFilterDegree α β ε :=
  (optimalFilterDegree_mem hα hαβ hβ hε).1

/-- The optimal filter degree achieves relative `L²(measureT)` error strictly below `ε`. -/
theorem norm_sub_chebyshevFilterLp_optimalFilterDegree_lt {α β ε : ℝ} (hα : -1 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) (hε : 0 < ε) :
    ‖chebyshevFilterLp α β (optimalFilterDegree α β ε) - idealFilterLp α β‖ <
      ε * ‖idealFilterLp α β‖ :=
  (optimalFilterDegree_mem hα hαβ hβ hε).2

/-- Every degree `m ≥ optimalFilterDegree α β ε` satisfies the relative `L²(measureT)` error bound
`‖p_m - φ‖ < ε ‖φ‖` for `-1 ≤ α < β ≤ 1` and `0 < ε`. -/
theorem norm_sub_chebyshevFilterLp_lt_of_ge_optimalFilterDegree {α β ε : ℝ} (hα : -1 ≤ α)
    (hαβ : α < β) (hβ : β ≤ 1) (hε : 0 < ε) {m : ℕ} (hm : optimalFilterDegree α β ε ≤ m) :
    ‖chebyshevFilterLp α β m - idealFilterLp α β‖ < ε * ‖idealFilterLp α β‖ :=
  (antitone_norm_sub_chebyshevFilterLp hα hαβ.le hβ hm).trans_lt
    (norm_sub_chebyshevFilterLp_optimalFilterDegree_lt hα hαβ hβ hε)

/-- Minimality of `optimalFilterDegree α β ε`: every positive degree `0 < k` strictly below
`optimalFilterDegree α β ε` has `L²(measureT)` error at least `ε ‖φ‖`. -/
theorem le_norm_sub_chebyshevFilterLp_of_lt_optimalFilterDegree {α β ε : ℝ} {k : ℕ}
    (hk₀ : 0 < k) (hk : k < optimalFilterDegree α β ε) :
    ε * ‖idealFilterLp α β‖ ≤ ‖chebyshevFilterLp α β k - idealFilterLp α β‖ := by
  have hnot_mem : k ∉ admissibleFilterDegrees α β ε := fun hm ↦ hk.not_ge (Nat.sInf_le hm)
  rw [mem_admissibleFilterDegrees_iff, not_and, not_lt] at hnot_mem
  exact hnot_mem hk₀

/-- Relaxing the error tolerance from `ε₁` to `ε₂ ≥ ε₁` does not increase `optimalFilterDegree`
for `-1 ≤ α < β ≤ 1` and `0 < ε₁`. -/
theorem optimalFilterDegree_antitone_eps {α β ε₁ ε₂ : ℝ} (hα : -1 ≤ α) (hαβ : α < β)
    (hβ : β ≤ 1) (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    optimalFilterDegree α β ε₂ ≤ optimalFilterDegree α β ε₁ := by
  refine csInf_le_csInf ⟨0, fun _ _ ↦ Nat.zero_le _⟩
    (admissibleFilterDegrees_nonempty hα hαβ hβ hε₁) ?_
  intro m hm
  rw [mem_admissibleFilterDegrees_iff] at hm ⊢
  exact ⟨hm.1, hm.2.trans_le (mul_le_mul_of_nonneg_right hε (norm_nonneg _))⟩

/-- On the full spectral interval `[-1, 1]`, the optimal positive filter degree equals `1` for
every tolerance `0 < ε`. -/
theorem optimalFilterDegree_full_interval {ε : ℝ} (hε : 0 < ε) :
    optimalFilterDegree (-1) 1 ε = 1 := by
  have hpos : 1 ≤ optimalFilterDegree (-1) 1 ε :=
    optimalFilterDegree_pos le_rfl (by norm_num) le_rfl hε
  refine le_antisymm ?_ hpos
  refine Nat.sInf_le ?_
  rw [mem_admissibleFilterDegrees_iff]
  refine ⟨Nat.one_pos, ?_⟩
  have heq : chebyshevFilterLp (-1) 1 1 = idealFilterLp (-1) 1 := by
    apply Lp.ext
    filter_upwards [coeFn_chebyshevFilterLp (-1) 1 1, coeFn_idealFilterLp (-1) 1,
      TauCeti.ae_mem_Icc_measureT] with z hp hφ hz
    rw [hp, hφ, chebyshevFilterPoly_full_interval, Polynomial.eval_one, Set.indicator_of_mem hz]
    rfl
  rw [heq, sub_self, norm_zero]
  exact mul_pos hε ((norm_idealFilterLp_pos_iff le_rfl (by norm_num) le_rfl).mpr (by norm_num))

end Papers.arxiv_2409_15053
