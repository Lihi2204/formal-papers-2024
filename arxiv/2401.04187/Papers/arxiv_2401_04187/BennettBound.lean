module

/- Source paper attribution (adapted work):
   Adapted from: Harvey Diamond, Mark Kon, and Louise Raphael,
   "Asymptotics of the Minimal Feedback Arc Set in Erdős-Rényi Graphs",
   arXiv:2401.04187 (v1), https://arxiv.org/abs/2401.04187.
   Copyright (c) 2024 Harvey Diamond, Mark Kon, Louise Raphael.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2401_04187.FixedProbability

import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Bennett Concentration Bounds for the Raw Feedback Arc Ratio

This module formalizes Section 3 of Harvey Diamond, Mark Kon, and Louise Raphael,
*Asymptotics of the Minimal Feedback Arc Set in Erdős–Rényi Graphs* (`arXiv:2401.04187v1`),
applying Bennett's unit-upper-bound inequality (`Papers.arxiv_2401_04187.bennett_inequality_one`)
to the centered upper- and lower-triangular arc-indicator family of
`Digraph.binomialRandomMeasure (Fin n) p` to derive sharp tail bounds on
`Papers.arxiv_2401_04187.rawRatioEvent n (1 + ε)` for sparse edge probabilities `p ≤ 1 / 2`:

1. **Bennett rate bound (`Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_bennett`)**:
   exact Bennett exponential bound in terms of `ProbabilityTheory.bennettRate` under
   `(p : ℝ) ≤ 1 / 2`, `0 ≤ ε`, and `(1 + ε) * (p : ℝ) ≤ 1`.
2. **Explicit Bernstein–Taylor remainder bound
   (`Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_bennett_explicit`)**:
   analytic reduction via `ProbabilityTheory.bernstein_rate_le_bennettRate` giving an explicit
   `(1 - ε / (3 + ε))` remainder factor in the exponent.
3. **Asymptotic `O(ε)` remainder form
   (`Papers.arxiv_2401_04187.exists_isBigO_measureReal_rawRatioEvent_le_bennett`)**:
   uniform exponential bound with an `O(ε)` relative error term as `ε → 0⁺`.

## Main declarations

- `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_bennett`
- `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_bennett_explicit`
- `Papers.arxiv_2401_04187.exists_isBigO_measureReal_rawRatioEvent_le_bennett`

## Source correspondence

- `feedback_arc_set_arxiv.tex` (`arXiv:2401.04187v1`):
  - Section 3, Theorem 3.2, Equation (4):
    `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_bennett`.
  - Section 3, Theorem 3.2, Equation (5):
    `Papers.arxiv_2401_04187.measureReal_rawRatioEvent_le_bennett_explicit`,
    `Papers.arxiv_2401_04187.exists_isBigO_measureReal_rawRatioEvent_le_bennett`.
-/

@[expose] public section

namespace Papers.arxiv_2401_04187

open Digraph MeasureTheory ProbabilityTheory
open scoped Finset Nat unitInterval

section BennettBounds

private noncomputable def bennettSummand (n : ℕ) (p : unitInterval) (ε : ℝ) :
    upperTriangularPairs (Fin n) ⊕ lowerTriangularPairs (Fin n) → Digraph (Fin n) → ℝ :=
  Sum.elim (fun e D ↦ arcIndicator e.1 D - (p : ℝ))
    (fun e D ↦ -(1 + ε) * (arcIndicator e.1 D - (p : ℝ)))

private lemma measurable_bennettSummand (n : ℕ) (p : unitInterval) (ε : ℝ)
    (i : upperTriangularPairs (Fin n) ⊕ lowerTriangularPairs (Fin n)) :
    Measurable (bennettSummand n p ε i) := by
  rcases i with e | e
  · exact (measurable_arcIndicator e.1).sub_const _
  · exact ((measurable_arcIndicator e.1).sub_const _).const_mul _

private lemma iIndepFun_bennettSummand (n : ℕ) (p : unitInterval) (ε : ℝ) :
    iIndepFun (bennettSummand n p ε) (binomialRandomMeasure (Fin n) p) := by
  let ι := upperTriangularPairs (Fin n) ⊕ lowerTriangularPairs (Fin n)
  let f : ι → {e : Fin n × Fin n // e.1 ≠ e.2} :=
    Sum.elim
      (fun e ↦ ⟨e.1, ne_of_lt (mem_upperTriangularPairs_iff.mp e.2)⟩)
      (fun e ↦ ⟨e.1, ne_of_gt (mem_lowerTriangularPairs_iff.mp e.2)⟩)
  have hf_inj : Function.Injective f := by
    rintro (e₁ | e₁) (e₂ | e₂) h
    · exact congrArg Sum.inl (Subtype.ext (Subtype.mk.inj h))
    · exfalso
      have h1 := mem_upperTriangularPairs_iff.mp e₁.2
      have h2 := mem_lowerTriangularPairs_iff.mp e₂.2
      have heq : e₁.1 = e₂.1 := Subtype.mk.inj h
      rw [heq] at h1
      exact lt_asymm h1 h2
    · exfalso
      have h1 := mem_lowerTriangularPairs_iff.mp e₁.2
      have h2 := mem_upperTriangularPairs_iff.mp e₂.2
      have heq : e₁.1 = e₂.1 := Subtype.mk.inj h
      rw [heq] at h1
      exact lt_asymm h1 h2
    · exact congrArg Sum.inr (Subtype.ext (Subtype.mk.inj h))
  let g : ι → ℝ → ℝ :=
    Sum.elim (fun _ x ↦ x - (p : ℝ)) (fun _ x ↦ -(1 + ε) * (x - (p : ℝ)))
  have hg_meas : ∀ i : ι, Measurable (g i) := by
    rintro (_ | _)
    · exact measurable_id.sub_const _
    · exact (measurable_id.sub_const _).const_mul _
  have hcomp :
      (fun (i : ι) (D : Digraph (Fin n)) ↦ g i (arcIndicator (f i).1 D)) =
        bennettSummand n p ε := by
    ext (e | e) D <;> rfl
  rw [← hcomp]
  exact ((iIndepFun_arcIndicator (Fin n) p).precomp hf_inj).comp g hg_meas

private lemma sum_variance_bennettSummand_eq (n : ℕ) (p : unitInterval) (ε : ℝ) :
    ∑ i ∈ (Finset.univ :
        Finset (upperTriangularPairs (Fin n) ⊕ lowerTriangularPairs (Fin n))),
        Var[bennettSummand n p ε i; binomialRandomMeasure (Fin n) p] =
      (1 + (1 + ε) ^ 2) * (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  set μ := binomialRandomMeasure (Fin n) p
  have hvar_arc : ∀ e : Fin n × Fin n, e.1 ≠ e.2 →
      Var[fun D : Digraph (Fin n) ↦ arcIndicator e D; μ] = (p : ℝ) * (1 - (p : ℝ)) :=
    fun e he ↦ TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure
      (hasLaw_arcIndicator_bernoulli p he)
  rw [Fintype.sum_sum_type]
  have hUp : ∑ e : upperTriangularPairs (Fin n), Var[bennettSummand n p ε (Sum.inl e); μ] =
      (n.choose 2 : ℝ) * ((p : ℝ) * (1 - (p : ℝ))) := by
    have hterm : ∀ e : upperTriangularPairs (Fin n),
        Var[bennettSummand n p ε (Sum.inl e); μ] = (p : ℝ) * (1 - (p : ℝ)) := fun e ↦ by
      change Var[fun D ↦ arcIndicator e.1 D - (p : ℝ); μ] = (p : ℝ) * (1 - (p : ℝ))
      rw [variance_sub_const (measurable_arcIndicator e.1).aestronglyMeasurable,
        hvar_arc e.1 (ne_of_lt (mem_upperTriangularPairs_iff.mp e.2))]
    simp [hterm, card_upperTriangularPairs]
  have hLo : ∑ e : lowerTriangularPairs (Fin n), Var[bennettSummand n p ε (Sum.inr e); μ] =
      (n.choose 2 : ℝ) * ((1 + ε) ^ 2 * ((p : ℝ) * (1 - (p : ℝ)))) := by
    have hterm : ∀ e : lowerTriangularPairs (Fin n),
        Var[bennettSummand n p ε (Sum.inr e); μ] = (1 + ε) ^ 2 * ((p : ℝ) * (1 - (p : ℝ))) :=
      fun e ↦ by
        change Var[fun D ↦ -(1 + ε) * (arcIndicator e.1 D - (p : ℝ)); μ] =
          (1 + ε) ^ 2 * ((p : ℝ) * (1 - (p : ℝ)))
        rw [variance_const_mul, neg_sq,
          variance_sub_const (measurable_arcIndicator e.1).aestronglyMeasurable,
          hvar_arc e.1 (ne_of_gt (mem_lowerTriangularPairs_iff.mp e.2))]
    simp [hterm, card_lowerTriangularPairs]
  rw [hUp, hLo]
  ring

private lemma sum_bennettSummand_eq (n : ℕ) (p : unitInterval) (ε : ℝ) (D : Digraph (Fin n)) :
    ∑ i ∈ (Finset.univ :
        Finset (upperTriangularPairs (Fin n) ⊕ lowerTriangularPairs (Fin n))),
        bennettSummand n p ε i D =
      (D.forwardArcCount id : ℝ) - (1 + ε) * (D.backwardArcCount id : ℝ) +
        (n.choose 2 : ℝ) * (p : ℝ) * ε := by
  rw [Fintype.sum_sum_type]
  have hUp : ∑ e : upperTriangularPairs (Fin n), bennettSummand n p ε (Sum.inl e) D =
      (D.forwardArcCount id : ℝ) - (n.choose 2 : ℝ) * (p : ℝ) := by
    change ∑ e : upperTriangularPairs (Fin n), (arcIndicator e.1 D - (p : ℝ)) = _
    rw [Finset.sum_sub_distrib,
      Finset.sum_coe_sort (upperTriangularPairs (Fin n)) (fun e ↦ arcIndicator e D),
      cast_forwardArcCount_id_eq_sum_arcIndicator]
    simp [card_upperTriangularPairs]
  have hLo : ∑ e : lowerTriangularPairs (Fin n), bennettSummand n p ε (Sum.inr e) D =
      -(1 + ε) * ((D.backwardArcCount id : ℝ) - (n.choose 2 : ℝ) * (p : ℝ)) := by
    change ∑ e : lowerTriangularPairs (Fin n), -(1 + ε) * (arcIndicator e.1 D - (p : ℝ)) = _
    rw [← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_coe_sort (lowerTriangularPairs (Fin n)) (fun e ↦ arcIndicator e D),
      cast_backwardArcCount_id_eq_sum_arcIndicator]
    simp [card_lowerTriangularPairs]
  rw [hUp, hLo]
  ring

/-- **Bennett tail bound for the raw forward-to-backward arc ratio**: for any `n : ℕ`,
`p : unitInterval` with `(p : ℝ) ≤ 1 / 2`, and `ε ≥ 0` satisfying `(1 + ε) * (p : ℝ) ≤ 1`,
`(binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
  Real.exp (-(1 + (1 + ε) ^ 2) * (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
    ProbabilityTheory.bennettRate (ε / ((1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))))`. -/
theorem measureReal_rawRatioEvent_le_bennett (n : ℕ) {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) {ε : ℝ} (hε : 0 ≤ ε) (hrp : (1 + ε) * (p : ℝ) ≤ 1) :
    (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
      Real.exp (-(1 + (1 + ε) ^ 2) * (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
        ProbabilityTheory.bennettRate (ε / ((1 + (1 + ε) ^ 2) * (1 - (p : ℝ))))) := by
  set μ := binomialRandomMeasure (Fin n) p
  by_cases hdeg : n.choose 2 = 0 ∨ (p : ℝ) = 0 ∨ ε = 0
  · have hexp0 :
        -(1 + (1 + ε) ^ 2) * (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
            ProbabilityTheory.bennettRate (ε / ((1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))) = 0 := by
      rcases hdeg with hK | hp0 | hε0
      · simp [hK]
      · simp [hp0]
      · simp [hε0]
    rw [hexp0, Real.exp_zero]
    exact measureReal_le_one
  · push Not at hdeg
    rcases hdeg with ⟨hK_ne, hp0_ne, hε0_ne⟩
    have hK_pos : (0 : ℝ) < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK_ne)
    have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne (unitInterval.nonneg p) (Ne.symm hp0_ne)
    have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0_ne)
    have hq_pos : 0 < 1 - (p : ℝ) := by linarith
    let ι := upperTriangularPairs (Fin n) ⊕ lowerTriangularPairs (Fin n)
    let Z := bennettSummand n p ε
    have hDiff_abs : ∀ (e : Fin n × Fin n) (D : Digraph (Fin n)),
        |arcIndicator e D - (p : ℝ)| ≤ 1 := fun e D ↦ by
      have hIcc := arcIndicator_mem_Icc e D
      exact abs_le.mpr
        ⟨by linarith [hIcc.1, unitInterval.le_one p],
         by linarith [hIcc.2, unitInterval.nonneg p]⟩
    have hZ_Lp : ∀ i ∈ (Finset.univ : Finset ι), MemLp (Z i) 2 μ := fun i _ ↦ by
      refine MemLp.of_bound (measurable_bennettSummand n p ε i).aestronglyMeasurable (1 + ε)
        (ae_of_all μ fun D ↦ ?_)
      rcases i with e | e
      · simpa [Z, bennettSummand, Real.norm_eq_abs] using (hDiff_abs e.1 D).trans (by linarith)
      · have h1 : |-(1 + ε) * (arcIndicator e.1 D - (p : ℝ))| =
            (1 + ε) * |arcIndicator e.1 D - (p : ℝ)| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (by linarith)]
        change ‖bennettSummand n p ε (Sum.inr e) D‖ ≤ 1 + ε
        simp only [bennettSummand, Sum.elim_inr, Real.norm_eq_abs, h1]
        simpa using mul_le_mul_of_nonneg_left (hDiff_abs e.1 D) (by linarith)
    have hInt_arc : ∀ e : Fin n × Fin n,
        Integrable (fun D : Digraph (Fin n) ↦ arcIndicator e D) μ := fun e ↦
      Integrable.of_mem_Icc 0 1 (measurable_arcIndicator e).aemeasurable
        (ae_of_all μ (arcIndicator_mem_Icc e))
    have hmean_arc : ∀ e : Fin n × Fin n, e.1 ≠ e.2 →
        μ[fun D : Digraph (Fin n) ↦ arcIndicator e D] = (p : ℝ) := fun e he ↦
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hasLaw_arcIndicator_bernoulli p he)
    have hmean : ∀ i ∈ (Finset.univ : Finset ι), μ[Z i] = 0 := by
      rintro (e | e) _
      · have he : e.1.1 ≠ e.1.2 := ne_of_lt (mem_upperTriangularPairs_iff.mp e.2)
        change μ[fun D ↦ arcIndicator e.1 D - (p : ℝ)] = 0
        rw [integral_sub (hInt_arc e.1) (integrable_const _), integral_const,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hmean_arc e.1 he, sub_self]
      · have he : e.1.1 ≠ e.1.2 := ne_of_gt (mem_lowerTriangularPairs_iff.mp e.2)
        change μ[fun D ↦ -(1 + ε) * (arcIndicator e.1 D - (p : ℝ))] = 0
        rw [integral_const_mul, integral_sub (hInt_arc e.1) (integrable_const _), integral_const,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, hmean_arc e.1 he, sub_self,
          mul_zero]
    have hb : ∀ i ∈ (Finset.univ : Finset ι), ∀ᵐ D ∂μ, Z i D ≤ 1 := by
      rintro (e | e) _
      · refine ae_of_all μ fun D ↦ ?_
        have hIcc := arcIndicator_mem_Icc e.1 D
        change arcIndicator e.1 D - (p : ℝ) ≤ 1
        linarith [hIcc.2, unitInterval.nonneg p]
      · refine ae_of_all μ fun D ↦ ?_
        have hIcc := arcIndicator_mem_Icc e.1 D
        change -(1 + ε) * (arcIndicator e.1 D - (p : ℝ)) ≤ 1
        nlinarith [hIcc.1]
    let t : ℝ := (n.choose 2 : ℝ) * (p : ℝ) * ε
    have ht_pos : 0 < t := mul_pos (mul_pos hK_pos hp_pos) hε_pos
    have hBen := bennett_inequality_one
      (iIndepFun_bennettSummand n p ε) hZ_Lp hmean hb ht_pos
    have hset_eq : {D : Digraph (Fin n) | t ≤ ∑ i ∈ (Finset.univ : Finset ι), Z i D} =
        rawRatioEvent n (1 + ε) := by
      ext D
      rw [Set.mem_ofPred_eq, sum_bennettSummand_eq, mem_rawRatioEvent_iff]
      dsimp only [t]
      constructor <;> intro h <;> linarith
    have hvar_sum := sum_variance_bennettSummand_eq n p ε
    have hrate_arg :
        t / ∑ i ∈ (Finset.univ : Finset ι), Var[Z i; μ] =
          ε / ((1 + (1 + ε) ^ 2) * (1 - (p : ℝ))) := by
      rw [hvar_sum]
      dsimp only [t]
      have hden : 1 + (1 + ε) ^ 2 ≠ 0 := by positivity
      field_simp [hK_pos.ne', hp_pos.ne', hq_pos.ne', hden]
    rw [hset_eq, hrate_arg, hvar_sum] at hBen
    refine hBen.trans_eq (congrArg Real.exp ?_)
    ring

/-- **Explicit Bernstein–Taylor form of the Bennett tail bound**: for any `n : ℕ`,
`p : unitInterval` with `(p : ℝ) ≤ 1 / 2`, and `ε ≥ 0` satisfying `(1 + ε) * (p : ℝ) ≤ 1`,
`(binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
  Real.exp (-((n.choose 2 : ℝ) * (p : ℝ) * ε ^ 2 /
    (2 * (1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))) * (1 - ε / (3 + ε)))`. -/
theorem measureReal_rawRatioEvent_le_bennett_explicit (n : ℕ) {p : unitInterval}
    (hp : (p : ℝ) ≤ 1 / 2) {ε : ℝ} (hε : 0 ≤ ε) (hrp : (1 + ε) * (p : ℝ) ≤ 1) :
    (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
      Real.exp (-((n.choose 2 : ℝ) * (p : ℝ) * ε ^ 2 /
        (2 * (1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))) * (1 - ε / (3 + ε))) := by
  have hben := measureReal_rawRatioEvent_le_bennett n hp hε hrp
  have h1r : 2 ≤ 1 + (1 + ε) ^ 2 := by nlinarith
  have h1p : (1 / 2 : ℝ) ≤ 1 - (p : ℝ) := by linarith
  have hAq : 1 ≤ (1 + (1 + ε) ^ 2) * (1 - (p : ℝ)) := by nlinarith
  set u : ℝ := ε / ((1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))
  have hu_nonneg : 0 ≤ u := div_nonneg hε (by linarith)
  have hu_le_eps : u ≤ ε := div_le_self hε hAq
  have hrate := ProbabilityTheory.bernstein_rate_le_bennettRate hu_nonneg
  have h3_pos : 0 < 3 + ε := by linarith
  have hbern_mono :
      u ^ 2 / (2 * (1 + ε / 3)) ≤ u ^ 2 / (2 * (1 + u / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
  have hrate_eps : u ^ 2 / (2 * (1 + ε / 3)) ≤ ProbabilityTheory.bennettRate u :=
    hbern_mono.trans hrate
  have hcoef_nonneg : 0 ≤ (1 + (1 + ε) ^ 2) * (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hK : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
    have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    positivity
  have hmul := mul_le_mul_of_nonneg_left hrate_eps hcoef_nonneg
  have halg :
      (1 + (1 + ε) ^ 2) * (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
          (u ^ 2 / (2 * (1 + ε / 3))) =
        ((n.choose 2 : ℝ) * (p : ℝ) * ε ^ 2 / (2 * (1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))) *
          (1 - ε / (3 + ε)) := by
    have hA_ne : 1 + (1 + ε) ^ 2 ≠ 0 := by linarith
    have hq_ne : 1 - (p : ℝ) ≠ 0 := by linarith
    have h1eps_ne : 1 + ε / 3 ≠ 0 := by linarith
    dsimp only [u]
    field_simp [hA_ne, hq_ne, h1eps_ne, h3_pos.ne']
    ring
  rw [halg] at hmul
  have hexp :
      -(1 + (1 + ε) ^ 2) * (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) *
          ProbabilityTheory.bennettRate u ≤
        -((n.choose 2 : ℝ) * (p : ℝ) * ε ^ 2 / (2 * (1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))) *
          (1 - ε / (3 + ε)) := by
    linarith
  exact hben.trans (Real.exp_le_exp.mpr hexp)

/-- **Asymptotic `O(ε)` form of the Bennett tail bound**: there exists `f =O[𝓝[≥] 0] id` such
that for all `n : ℕ`, `p : unitInterval` with `(p : ℝ) ≤ 1 / 2`, and `ε ≥ 0` satisfying
`(1 + ε) * (p : ℝ) ≤ 1`,
`(binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
  Real.exp (-((n.choose 2 : ℝ) * (p : ℝ) * ε ^ 2 /
    (2 * (1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))) * (1 + f ε))`. -/
theorem exists_isBigO_measureReal_rawRatioEvent_le_bennett :
    ∃ f : ℝ → ℝ, f =O[nhdsWithin 0 (Set.Ici 0)] id ∧
      ∀ (n : ℕ) (p : unitInterval), (p : ℝ) ≤ 1 / 2 →
        ∀ (ε : ℝ), 0 ≤ ε → (1 + ε) * (p : ℝ) ≤ 1 →
          (binomialRandomMeasure (Fin n) p).real (rawRatioEvent n (1 + ε)) ≤
            Real.exp (-((n.choose 2 : ℝ) * (p : ℝ) * ε ^ 2 /
              (2 * (1 + (1 + ε) ^ 2) * (1 - (p : ℝ)))) * (1 + f ε)) := by
  refine ⟨fun ε ↦ -ε / (3 + ε), ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (1 / 3) ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 ≤ ε)
    have h3 : 0 < 3 + ε := by linarith
    have hdiv : -ε / (3 + ε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) h3.le
    have hnorm : ‖-ε / (3 + ε)‖ = ε / (3 + ε) := by
      rw [Real.norm_eq_abs, abs_of_nonpos hdiv, neg_div, neg_neg]
    rw [hnorm, id_eq, Real.norm_eq_abs, abs_of_nonneg hε]
    calc
      ε / (3 + ε) ≤ ε / 3 := div_le_div_of_nonneg_left hε (by norm_num) (by linarith)
      _ = 1 / 3 * ε := by ring
  · intro n p hp ε hε hrp
    simpa [sub_eq_add_neg, neg_div] using
      measureReal_rawRatioEvent_le_bennett_explicit n hp hε hrp

end BennettBounds

end Papers.arxiv_2401_04187
