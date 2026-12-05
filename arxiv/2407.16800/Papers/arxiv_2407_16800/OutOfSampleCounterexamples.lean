module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pallage, Antoine Lesage-Landry,
   "Wasserstein Distributionally Robust Shallow Convex Neural Networks", arXiv:2407.16800 (v1),
   https://arxiv.org/abs/2407.16800. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16800.OutOfSampleBounds
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.Statistics.Nonparametric.PartitionHistogram.Defs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Section 4 Counterexamples and Non-Vacuity Witness for WaDiRo-SCNN Out-of-Sample Bounds

Formalization of the Section 4 (`\label{sec:osp}`, `main.tex:566–636`) errata counterexamples and
intended-domain non-vacuity witness for `arXiv:2407.16800v1`:

1. **`rademacher_signed_sum_upper_bound_counterexample`**: refutes the pointwise Rademacher sign-sum
   inequality (`main.tex:627–628`) on `N = 2, P = 1, d = 2` within `scnnLossClass 2 S 1` by
   exhibiting orthogonal unit-modified-norm inputs on which `sSup |∑ σ_j g(z_j)| > |∑ σ_j ψ| = 0`
   at `σ₀ = (+1, -1)`, and `𝔼_σ [sSup (2 / 2) * |∑ σ_j g(z_j)|] > 𝔼_σ [(2 / 2) * |∑ σ_j ψ|]`.
2. **`wdr1_outOfSample_unrepaired_counterexample`**: unified intended-domain counterexample
   (`N = 400, P = 1, d = 1000, δ = 1 / 2, ε = 1 / 2, ζ = 49 / 100`) satisfying Assumptions 1, 2
   (`Rhat = 1`), 3 (`Bstar = 1`, achieved by exact `IsWDR1Optimal` weights on the full-support
   event `{ω | ∀ j, ω j ∈ Set.range atom}`), and 4 (`p = 1` and `p = 2` with
   `R = 1 / 2, S_bd = 1 / 2, T = 0`), while the un-repaired `WDR1-SCNNT` Proposition 2 Parts 1 &
   2 and Proposition 3 (`\label{pr:osp2}`, `l = 1`) all fail almost surely
   (`μ.real ≤ 0 < 1 - δ`).
3. **`wdr2_outOfSample_intended_witness`**: non-degenerate `WDR2-SCNNT` witness
   (`N = 2, P = 2, d = 2, ε = 1 / 2, δ = 1 / 2`) jointly satisfying Assumptions 1, 2, 3, and 4 and
   exact `IsWDR2Optimal` optimality.

## Source correspondence & errata

- `main.tex` (`arXiv:2407.16800v1`), Section 4 (`\label{sec:osp}`, `main.tex:566–636`).
- See `README.md#formalization-notes` for details of the `√(2Pd + 1)` Rademacher factor in
  `WDR1-SCNNT` and the pointwise signed-sum step at `main.tex:627–628`.

All proofs rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_16800

open MeasureTheory ProbabilityTheory Filter Set
open scoped InnerProductSpace ENNReal Topology

noncomputable section

/-! ### 1. Counterexample to Pointwise Signed-Sum Step (`main.tex:627–628`) -/

private lemma sSup_scnn_signed_sum_ge {d : ℕ} (S : Fin 1 → EuclideanSpace ℝ (Fin d))
    (z : Fin 2 → EuclideanSpace ℝ (Fin d) × ℝ) (Bstar : ℝ)
    (ε : Fin 2 → ℤˣ) (β : Fin (2 * (1 * d) + 1) → ℝ) (hβ : ‖WithLp.toLp 2 β‖ ≤ Bstar) :
    |(∑ j : Fin 2, ((ε j : ℤ) : ℝ) * |dotProduct β (modifiedSample S (z j).1 (z j).2)|)| ≤
      sSup ((fun g : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ ↦
        |∑ j : Fin 2, ((ε j : ℤ) : ℝ) * g (z j)|) '' scnnLossClass 2 S Bstar) := by
  have hmem : (fun w ↦ |dotProduct β (modifiedSample S w.1 w.2)|) ∈ scnnLossClass 2 S Bstar :=
    mem_scnnLossClass_iff.mpr ⟨β, hβ, rfl⟩
  have hbdd : BddAbove ((fun g : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ ↦
      |∑ j : Fin 2, ((ε j : ℤ) : ℝ) * g (z j)|) '' scnnLossClass 2 S Bstar) := by
    let Rmax : ℝ := ∑ j : Fin 2, ‖modifiedSampleLp 2 S (z j).1 (z j).2‖
    have hB0 : 0 ≤ Bstar := (norm_nonneg _).trans hβ
    refine ⟨Bstar * Rmax, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_scnnLossClass_iff.mp hg
    have : ENNReal.HolderConjugate 2 2 :=
      ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
    calc |(∑ j : Fin 2, ((ε j : ℤ) : ℝ) * |dotProduct γ (modifiedSample S (z j).1 (z j).2)|)|
        ≤ ∑ j : Fin 2,
            |(((ε j : ℤ) : ℝ) * |dotProduct γ (modifiedSample S (z j).1 (z j).2)|)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin 2, |dotProduct γ (modifiedSample S (z j).1 (z j).2)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, abs_abs]
          rcases Int.units_eq_one_or (ε j) with hε | hε <;> simp [hε]
      _ ≤ ∑ j : Fin 2, Bstar * ‖modifiedSampleLp 2 S (z j).1 (z j).2‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [modifiedSampleLp_def]
          exact (abs_dotProduct_le_norm_mul_norm (p := 2) (q := 2) γ _).trans
            (mul_le_mul_of_nonneg_right hγ (norm_nonneg _))
      _ = Bstar * Rmax := by simp only [Rmax, Fin.sum_univ_two]; ring
  exact le_csSup hbdd ⟨_, hmem, rfl⟩

/-- **Counterexample to `main.tex:627–628`**: for `P = 1, d = 2, N = 2`, there exist `S`,
`z = (z₀, z₁)`, `Bstar = 1`, and `ψ = 1` bounding `g ∈ scnnLossClass 2 S 1` pointwise on `z₀, z₁`
(`0 ≤ g(z_j) ≤ 1`) such that:
1. At `σ₀ = (+1, -1)`, `|∑ σ₀_j ψ| = 0 < (√2)⁻¹ ≤ sSup_{g ∈ G} |∑ σ₀_j g(z_j)|`, directly refuting
   `|∑ σ_j g(z_j)| ≤ |∑ σ_j ψ|` in `main.tex:627–628`; and
2. `𝔼_σ [(2 / 2) * |∑ σ_j ψ|] = 1 < 3 / (2 √2) ≤ 𝔼_σ [sSup_{g ∈ G} (2 / 2) * |∑ σ_j g(z_j)|]`,
   directly refuting the intermediate expected Rademacher upper bound in `main.tex:628`. -/
theorem rademacher_signed_sum_upper_bound_counterexample :
    ∃ (S : Fin 1 → EuclideanSpace ℝ (Fin 2)) (z : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ)
      (Bstar ψ : ℝ) (σ₀ : Fin 2 → ℤˣ),
      (∀ g ∈ scnnLossClass 2 S Bstar, ∀ j : Fin 2, 0 ≤ g (z j) ∧ g (z j) ≤ ψ) ∧
      |∑ j : Fin 2, ((σ₀ j : ℤ) : ℝ) * ψ| <
        sSup ((fun g : (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ ↦
          |∑ j : Fin 2, ((σ₀ j : ℤ) : ℝ) * g (z j)|) '' scnnLossClass 2 S Bstar) ∧
      Finset.expect (Finset.univ : Finset (Fin 2 → ℤˣ))
          (fun σ ↦ ((2 : ℝ) / 2) * |∑ j : Fin 2, ((σ j : ℤ) : ℝ) * ψ|) <
        Finset.expect (Finset.univ : Finset (Fin 2 → ℤˣ)) fun σ ↦
          sSup ((fun g : (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ ↦
            ((2 : ℝ) / 2) * |∑ j : Fin 2, ((σ j : ℤ) : ℝ) * g (z j)|) ''
              scnnLossClass 2 S Bstar) := by
  let S : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
  let c : ℝ := (Real.sqrt 2)⁻¹
  let z₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (WithLp.toLp 2 ![c, 0], 0)
  let z₁ : EuclideanSpace ℝ (Fin 2) × ℝ := (WithLp.toLp 2 ![0, c], 0)
  let z : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ := ![z₀, z₁]
  let σ₀ : Fin 2 → ℤˣ := ![1, -1]
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hc_sq : c ^ 2 = 2⁻¹ := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt zero_le_two]
  have hact0 : actBit z₀.1 (S 0) = 1 := by
    apply actBit_of_nonneg
    simp [z₀, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hc_pos.le]
  have hact1 : actBit z₁.1 (S 0) = 1 := by
    apply actBit_of_nonneg
    simp [z₁, S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, hc_pos.le]
  have hmod_norm : ∀ j : Fin 2, ‖modifiedSampleLp 2 S (z j).1 (z j).2‖ = 1 := fun j ↦ by
    have hsq : ‖modifiedSampleLp 2 S (z j).1 (z j).2‖ ^ 2 = 1 := by
      rw [norm_modifiedSampleLp_two_sq, Fin.sum_univ_one, Fin.sum_univ_two]
      fin_cases j
      · change 2 * (z₀.1 0 * actBit z₀.1 (S 0)) ^ 2 + 2 * (z₀.1 1 * actBit z₀.1 (S 0)) ^ 2 +
            z₀.2 ^ 2 = 1
        rw [hact0]
        change 2 * (c * 1) ^ 2 + 2 * (0 * 1) ^ 2 + 0 ^ 2 = 1
        linarith [hc_sq]
      · change 2 * (z₁.1 0 * actBit z₁.1 (S 0)) ^ 2 + 2 * (z₁.1 1 * actBit z₁.1 (S 0)) ^ 2 +
            z₁.2 ^ 2 = 1
        rw [hact1]
        change 2 * (0 * 1) ^ 2 + 2 * (c * 1) ^ 2 + 0 ^ 2 = 1
        linarith [hc_sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  let idxInl0 : Fin 5 := Fin.castSucc (modFeatureIdxEquiv 1 2 (Sum.inl (0, 0)))
  let idxInl1 : Fin 5 := Fin.castSucc (modFeatureIdxEquiv 1 2 (Sum.inl (0, 1)))
  let idxInr0 : Fin 5 := Fin.castSucc (modFeatureIdxEquiv 1 2 (Sum.inr (0, 0)))
  let idxInr1 : Fin 5 := Fin.castSucc (modFeatureIdxEquiv 1 2 (Sum.inr (0, 1)))
  have hz0_inl0 : modifiedSample S z₀.1 z₀.2 idxInl0 = c := by
    dsimp [idxInl0]; rw [modifiedSample_castSucc, modifiedFeature_inl, hact0]; simp [z₀]
  have hz0_inl1 : modifiedSample S z₀.1 z₀.2 idxInl1 = 0 := by
    dsimp [idxInl1]; rw [modifiedSample_castSucc, modifiedFeature_inl, hact0]; simp [z₀]
  have hz0_inr0 : modifiedSample S z₀.1 z₀.2 idxInr0 = c := by
    dsimp [idxInr0]; rw [modifiedSample_castSucc, modifiedFeature_inr, hact0]; simp [z₀]
  have hz0_inr1 : modifiedSample S z₀.1 z₀.2 idxInr1 = 0 := by
    dsimp [idxInr1]; rw [modifiedSample_castSucc, modifiedFeature_inr, hact0]; simp [z₀]
  have hz1_inl0 : modifiedSample S z₁.1 z₁.2 idxInl0 = 0 := by
    dsimp [idxInl0]; rw [modifiedSample_castSucc, modifiedFeature_inl, hact1]; simp [z₁]
  have hz1_inl1 : modifiedSample S z₁.1 z₁.2 idxInl1 = c := by
    dsimp [idxInl1]; rw [modifiedSample_castSucc, modifiedFeature_inl, hact1]; simp [z₁]
  have hz1_inr0 : modifiedSample S z₁.1 z₁.2 idxInr0 = 0 := by
    dsimp [idxInr0]; rw [modifiedSample_castSucc, modifiedFeature_inr, hact1]; simp [z₁]
  have hz1_inr1 : modifiedSample S z₁.1 z₁.2 idxInr1 = c := by
    dsimp [idxInr1]; rw [modifiedSample_castSucc, modifiedFeature_inr, hact1]; simp [z₁]
  let β₀ : Fin (2 * (1 * 2) + 1) → ℝ := fun idx ↦ if idx = idxInl0 then 1 else 0
  have hβ₀_norm : ‖WithLp.toLp 2 β₀‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 β₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [β₀]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have hβ₀_val0 : dotProduct β₀ (modifiedSample S (z 0).1 (z 0).2) = c := by
    change dotProduct β₀ (modifiedSample S z₀.1 z₀.2) = c
    simp [dotProduct, β₀, hz0_inl0]
  have hβ₀_val1 : dotProduct β₀ (modifiedSample S (z 1).1 (z 1).2) = 0 := by
    change dotProduct β₀ (modifiedSample S z₁.1 z₁.2) = 0
    simp [dotProduct, β₀, hz1_inl0]
  let β₁ : Fin (2 * (1 * 2) + 1) → ℝ :=
    fun idx ↦ if idx = Fin.last 4 then 0 else 2⁻¹
  have hβ₁_norm : ‖WithLp.toLp 2 β₁‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 β₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
      simp [β₁]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_one]
  have hβ₁_val : ∀ j : Fin 2, dotProduct β₁ (modifiedSample S (z j).1 (z j).2) = c := fun j ↦ by
    rw [dotProduct, Fin.sum_univ_castSucc, sum_modFeatureIdx,
      Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two]
    have hne : ∀ s : (Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2),
        Fin.castSucc (modFeatureIdxEquiv 1 2 s) ≠ Fin.last 4 := fun s ↦ Fin.castSucc_ne_last _
    have hlast : β₁ (Fin.last 4) = 0 := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hne_val : ∀ s : (Fin 1 × Fin 2) ⊕ (Fin 1 × Fin 2),
        β₁ (Fin.castSucc (modFeatureIdxEquiv 1 2 s)) = 2⁻¹ :=
      fun s ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hne s)
    fin_cases j
    · change (β₁ idxInl0 * modifiedSample S z₀.1 z₀.2 idxInl0 +
          β₁ idxInl1 * modifiedSample S z₀.1 z₀.2 idxInl1) +
        (β₁ idxInr0 * modifiedSample S z₀.1 z₀.2 idxInr0 +
          β₁ idxInr1 * modifiedSample S z₀.1 z₀.2 idxInr1) +
        β₁ (Fin.last 4) * modifiedSample S z₀.1 z₀.2 (Fin.last 4) = c
      rw [hne_val (.inl (0, 0)), hne_val (.inl (0, 1)), hne_val (.inr (0, 0)),
        hne_val (.inr (0, 1)), hlast, hz0_inl0, hz0_inl1, hz0_inr0, hz0_inr1]
      ring
    · change (β₁ idxInl0 * modifiedSample S z₁.1 z₁.2 idxInl0 +
          β₁ idxInl1 * modifiedSample S z₁.1 z₁.2 idxInl1) +
        (β₁ idxInr0 * modifiedSample S z₁.1 z₁.2 idxInr0 +
          β₁ idxInr1 * modifiedSample S z₁.1 z₁.2 idxInr1) +
        β₁ (Fin.last 4) * modifiedSample S z₁.1 z₁.2 (Fin.last 4) = c
      rw [hne_val (.inl (0, 0)), hne_val (.inl (0, 1)), hne_val (.inr (0, 0)),
        hne_val (.inr (0, 1)), hlast, hz1_inl0, hz1_inl1, hz1_inr0, hz1_inr1]
      ring
  refine ⟨S, z, 1, 1, σ₀, ?_, ?_, ?_⟩
  · intro g hg j
    obtain ⟨β, hβ, rfl⟩ := mem_scnnLossClass_iff.mp hg
    have : ENNReal.HolderConjugate 2 2 :=
      ENNReal.holderConjugate_iff.mpr ENNReal.inv_two_add_inv_two
    refine ⟨abs_nonneg _, ?_⟩
    calc |dotProduct β (modifiedSample S (z j).1 (z j).2)|
        ≤ ‖WithLp.toLp 2 β‖ * ‖WithLp.toLp 2 (modifiedSample S (z j).1 (z j).2)‖ :=
          abs_dotProduct_le_norm_mul_norm (p := 2) (q := 2) β _
      _ ≤ 1 * 1 := by
          rw [← modifiedSampleLp_def, hmod_norm j]
          exact mul_le_mul_of_nonneg_right hβ zero_le_one
      _ = 1 := one_mul 1
  · have hsup_ge := sSup_scnn_signed_sum_ge S z 1 σ₀ β₀ hβ₀_norm
    have hsum_β₀ : |(∑ j : Fin 2, ((σ₀ j : ℤ) : ℝ) *
        |dotProduct β₀ (modifiedSample S (z j).1 (z j).2)|)| = c := by
      rw [Fin.sum_univ_two, hβ₀_val0, hβ₀_val1]
      simp [σ₀, abs_of_pos hc_pos]
    have hsum_psi : |∑ j : Fin 2, ((σ₀ j : ℤ) : ℝ) * (1 : ℝ)| = 0 := by
      rw [Fin.sum_univ_two]; simp [σ₀]
    rw [hsum_psi]
    exact hc_pos.trans_le (hsum_β₀ ▸ hsup_ge)
  · have sum_fin2_fun : ∀ F : (Fin 2 → ℤˣ) → ℝ,
        (∑ σ : Fin 2 → ℤˣ, F σ) =
          F ![1, 1] + F ![1, -1] + F ![-1, 1] + F ![-1, -1] := fun F ↦ by
      let e : ℤˣ × ℤˣ ≃ (Fin 2 → ℤˣ) :=
        { toFun := fun p ↦ ![p.1, p.2]
          invFun := fun σ ↦ (σ 0, σ 1)
          left_inv := fun _ ↦ rfl
          right_inv := fun σ ↦ by ext i; fin_cases i <;> rfl }
      have hu : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
      rw [← Equiv.sum_comp e F, Fintype.sum_prod_type]
      simp only [hu, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
      change F ![1, 1] + F ![1, -1] + (F ![-1, 1] + F ![-1, -1]) = _
      ring
    have h4 : (Finset.univ : Finset (Fin 2 → ℤˣ)).card = 4 := by
      simp [Fintype.card_pi, Fintype.card_units_int]
    have hlhs : Finset.expect (Finset.univ : Finset (Fin 2 → ℤˣ))
        (fun σ ↦ ((2 : ℝ) / 2) * |∑ j : Fin 2, ((σ j : ℤ) : ℝ) * (1 : ℝ)|) = 1 := by
      rw [Finset.expect_eq_sum_div_card, h4, sum_fin2_fun]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one,
        Units.val_neg, Int.cast_one, Int.cast_neg]
      norm_num
    have hdiv2 : ((2 : ℝ) / 2) = 1 := by norm_num
    have hsup_ge_each : ∀ σ : Fin 2 → ℤˣ,
        (if ((σ 0 : ℤ) : ℝ) * ((σ 1 : ℤ) : ℝ) = 1 then 2 * c else c) ≤
          sSup ((fun g : (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ ↦
            ((2 : ℝ) / 2) * |∑ j : Fin 2, ((σ j : ℤ) : ℝ) * g (z j)|) ''
              scnnLossClass 2 S 1) := fun σ ↦ by
      simp_rw [hdiv2, one_mul]
      by_cases hsame : ((σ 0 : ℤ) : ℝ) * ((σ 1 : ℤ) : ℝ) = 1
      · simp only [hsame, ↓reduceIte]
        have hsup := sSup_scnn_signed_sum_ge S z 1 σ β₁ hβ₁_norm
        have hsum_eq : |(∑ j : Fin 2, ((σ j : ℤ) : ℝ) *
            |dotProduct β₁ (modifiedSample S (z j).1 (z j).2)|)| = 2 * c := by
          rw [Fin.sum_univ_two, hβ₁_val 0, hβ₁_val 1, abs_of_pos hc_pos]
          rcases Int.units_eq_one_or (σ 0) with h0 | h0 <;>
          rcases Int.units_eq_one_or (σ 1) with h1 | h1 <;>
            simp only [h0, h1, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg,
              one_mul, neg_one_mul] at hsame ⊢
          · rw [← two_mul, abs_of_pos (by positivity)]
          · norm_num at hsame
          · norm_num at hsame
          · have hneg2 : -c + -c = -(2 * c) := by ring
            rw [hneg2, abs_neg, abs_of_pos (by positivity)]
        exact hsum_eq ▸ hsup
      · simp only [hsame, ↓reduceIte]
        have hsup := sSup_scnn_signed_sum_ge S z 1 σ β₀ hβ₀_norm
        have hsum_eq : |(∑ j : Fin 2, ((σ j : ℤ) : ℝ) *
            |dotProduct β₀ (modifiedSample S (z j).1 (z j).2)|)| = c := by
          rw [Fin.sum_univ_two, hβ₀_val0, hβ₀_val1, abs_zero, mul_zero, add_zero,
            abs_of_pos hc_pos, abs_mul, abs_of_pos hc_pos]
          rcases Int.units_eq_one_or (σ 0) with h0 | h0 <;> simp [h0]
        exact hsum_eq ▸ hsup
    have hexp_ge : Finset.expect (Finset.univ : Finset (Fin 2 → ℤˣ))
        (fun σ ↦ if ((σ 0 : ℤ) : ℝ) * ((σ 1 : ℤ) : ℝ) = 1 then 2 * c else c) =
        3 * c / 2 := by
      rw [Finset.expect_eq_sum_div_card, h4, sum_fin2_fun]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Units.val_neg,
        Int.cast_one, Int.cast_neg, mul_one, mul_neg]
      norm_num
      ring
    have hlt : 1 < 3 * c / 2 := by
      have hlt_sq : (1 : ℝ) ^ 2 < (3 * c / 2) ^ 2 := by
        rw [show (3 * c / 2) ^ 2 = (9 / 4 : ℝ) * c ^ 2 by ring, hc_sq]; norm_num
      have hc0 : 0 ≤ 3 * c / 2 := by positivity
      nlinarith [sq_nonneg (3 * c / 2 - 1), hlt_sq]
    calc Finset.expect (Finset.univ : Finset (Fin 2 → ℤˣ))
            (fun σ ↦ ((2 : ℝ) / 2) * |∑ j : Fin 2, ((σ j : ℤ) : ℝ) * (1 : ℝ)|)
        = 1 := hlhs
      _ < 3 * c / 2 := hlt
      _ = Finset.expect (Finset.univ : Finset (Fin 2 → ℤˣ))
            (fun σ ↦ if ((σ 0 : ℤ) : ℝ) * ((σ 1 : ℤ) : ℝ) = 1 then 2 * c else c) := hexp_ge.symm
      _ ≤ Finset.expect (Finset.univ : Finset (Fin 2 → ℤˣ)) _ :=
            Finset.expect_le_expect (s := Finset.univ) fun σ _ ↦ hsup_ge_each σ

/-! ### 2. Unified Counterexample for Un-repaired `WDR1-SCNNT` (`pr:osp1` and `pr:osp2`) -/

private def basisHalf {d : ℕ} (k : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (2⁻¹ : ℝ) • EuclideanSpace.single k (1 : ℝ)

private lemma basisHalf_apply {d : ℕ} (k j : Fin d) :
    basisHalf k j = if j = k then (2⁻¹ : ℝ) else 0 := by
  simp [basisHalf, PiLp.smul_apply, PiLp.single_apply]

private lemma basisHalf_injective {d : ℕ} : Function.Injective (@basisHalf d) := by
  intro i j hij
  have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hij
  simp only [basisHalf_apply, ↓reduceIte] at h
  by_contra hne
  have h' : (2⁻¹ : ℝ) = if i = j then 2⁻¹ else 0 := h
  rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq hne] at h'
  norm_num at h'

private def allOnesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ 1)

private lemma inner_basisHalf_allOnes {d : ℕ} (k : Fin d) :
    ⟪basisHalf k, allOnesVec d⟫_ℝ = 2⁻¹ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, WithLp.ofLp_toLp, allOnesVec, basisHalf_apply]
  simp

private lemma actBit_basisHalf_allOnes {d : ℕ} (k : Fin d) :
    actBit (basisHalf k) (allOnesVec d) = 1 :=
  actBit_of_nonneg (by rw [inner_basisHalf_allOnes]; norm_num)

private lemma norm_modifiedSampleLp_one_basisHalf {d : ℕ} (k : Fin d) :
    ‖modifiedSampleLp 1 (fun _ : Fin 1 ↦ allOnesVec d) (basisHalf k) 0‖ = 1 := by
  rw [norm_modifiedSampleLp_one_eq, Fin.sum_univ_one]
  simp only [actBit_basisHalf_allOnes, mul_one, abs_zero, add_zero, basisHalf_apply]
  rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  norm_num

private lemma norm_snoc_basisHalf_one {d : ℕ} (k : Fin d) :
    ‖WithLp.toLp 1 (Fin.snoc (WithLp.ofLp (basisHalf k)) 0 : Fin (d + 1) → ℝ)‖ = 2⁻¹ ∧
    ‖WithLp.toLp 1 (WithLp.ofLp (basisHalf k))‖ = 2⁻¹ := by
  have hx : ‖WithLp.toLp 1 (WithLp.ofLp (basisHalf k))‖ = 2⁻¹ := by
    rw [PiLp.norm_eq_of_L1]
    simp only [Real.norm_eq_abs, basisHalf_apply]
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    norm_num
  refine ⟨?_, hx⟩
  rw [norm_toLp_one_snoc, hx, abs_zero, add_zero]

private lemma norm_snoc_basisHalf_two {d : ℕ} (k : Fin d) :
    ‖WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (basisHalf k)) 0 : Fin (d + 1) → ℝ)‖ = 2⁻¹ ∧
    ‖basisHalf k‖ = 2⁻¹ := by
  have hx : ‖basisHalf k‖ = 2⁻¹ := by
    rw [basisHalf, norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single]
    norm_num
  refine ⟨?_, hx⟩
  rw [norm_toLp_two_snoc, hx, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by norm_num)]

private lemma wdr1_counterexample_slack_le :
    ospSlack 1 1 (1 / 2) 400 ≤ 27 / 100 := by
  have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 13863 / 10000 := by
    have h4 : (2 / (1 / 2 : ℝ)) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hsqrt400 : Real.sqrt (400 : ℝ) = 20 := by
    rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad : (2 : ℝ) * 1 * 1 / Real.sqrt 400 = 1 / 10 := by rw [hsqrt400]; norm_num
  have hmcd : 1 * 1 * Real.sqrt (8 * Real.log (2 / (1 / 2 : ℝ)) / 400) ≤ 17 / 100 := by
    have hlt : 8 * Real.log (2 / (1 / 2 : ℝ)) / 400 ≤ (17 / 100 : ℝ) ^ 2 := by linarith
    calc 1 * 1 * Real.sqrt (8 * Real.log (2 / (1 / 2 : ℝ)) / 400)
        = Real.sqrt (8 * Real.log (2 / (1 / 2 : ℝ)) / 400) := by ring
      _ ≤ Real.sqrt ((17 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt hlt
      _ = 17 / 100 := Real.sqrt_sq (by norm_num)
  rw [ospSlack_def]
  linarith [hrad, hmcd]

private lemma card_filter_unseen_ge {α : Type*} (n m : ℕ) (hn : 0 < n) (atom : Fin n → α)
    (hatom : Function.Injective atom) (ω : Fin m → α) (hm : m ≤ n) :
    n - m ≤ (@Finset.filter (Fin n) (fun k ↦ ∀ j : Fin m, ω j ≠ atom k)
      (Classical.decPred _) Finset.univ).card := by
  let dH : DecidablePred (fun k ↦ ∃ j : Fin m, ω j = atom k) := Classical.decPred _
  let dU : DecidablePred (fun k ↦ ∀ j : Fin m, ω j ≠ atom k) := Classical.decPred _
  let hit : Finset (Fin n) := @Finset.filter (Fin n) _ dH Finset.univ
  let unseenSet : Finset (Fin n) := @Finset.filter (Fin n) _ dU Finset.univ
  let f : Fin m → Fin n := fun j ↦
    @dite (Fin n) (∃ k : Fin n, ω j = atom k) (Classical.dec _)
      (fun hk ↦ Classical.choose hk) (fun _ ↦ ⟨0, hn⟩)
  let img : Finset (Fin n) := Finset.univ.image f
  have hsub : hit ⊆ img := by
    intro k hk
    dsimp only [hit] at hk
    rw [@Finset.mem_filter _ _ dH] at hk
    obtain ⟨_, j, hj⟩ := hk
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩
    have hex : ∃ k' : Fin n, ω j = atom k' := ⟨k, hj⟩
    have hd : f j = Classical.choose hex := by
      dsimp only [f]
      exact dite_eq_left hex
    rw [hd]
    exact hatom ((Classical.choose_spec hex).symm.trans hj)
  have hhit_le : hit.card ≤ m :=
    (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp))
  have hdisj : Disjoint unseenSet hit := Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    dsimp only [unseenSet] at hk1
    dsimp only [hit] at hk2
    rw [@Finset.mem_filter _ _ dU] at hk1
    rw [@Finset.mem_filter _ _ dH] at hk2
    obtain ⟨_, j, hj⟩ := hk2
    exact hk1.2 j hj
  have hunion : unseenSet ∪ hit = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun k ↦ ?_
    rw [Finset.mem_union]
    by_cases h : ∃ j : Fin m, ω j = atom k
    · refine Or.inr ?_; dsimp only [hit]; rw [@Finset.mem_filter _ _ dH]
      exact ⟨Finset.mem_univ k, h⟩
    · refine Or.inl ?_; dsimp only [unseenSet]; rw [@Finset.mem_filter _ _ dU]
      exact ⟨Finset.mem_univ k, fun j hj ↦ h ⟨j, hj⟩⟩
  have hpart : unseenSet.card + hit.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  change n - m ≤ unseenSet.card
  omega

/-- **Unified intended-domain counterexample refuting the un-repaired `WDR1-SCNNT`
Proposition 2 Parts 1 & 2 AND Proposition 3 (`\label{pr:osp2}`, `l = 1`)**:
on `N = 400`, `P = 1`, `d = 1000`, `δ = 1 / 2`, `ε = 1 / 2`, and `ζ = 49 / 100`, with uniform
distribution `P₀` on the 1000 orthogonal atoms `(basisHalf k, 0)`, Assumptions 1, 2 (`Rhat = 1`),
3 (`Bstar = 1`, realized by exact `IsWDR1Optimal` weights on almost every draw — indeed for all
`ω` supported on the atoms, whose complement has measure `0`), and 4 (`p = 1` and `p = 2` with
`R = 1 / 2, S_bd = 1 / 2, T = 0`, so `psi1 1 1 (1 / 2) = 1`) all hold simultaneously, yet on the
full-measure support event the un-repaired expected bound and Markov tail bound fail everywhere
(`μ.real ≤ 0 < 1 - δ`). -/
theorem wdr1_outOfSample_unrepaired_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Fin 400 → Ω → EuclideanSpace ℝ (Fin 1000) × ℝ)
      (S : Fin 1 → EuclideanSpace ℝ (Fin 1000))
      (νStar ωStar : Ω → Fin 1 → EuclideanSpace ℝ (Fin 1000)),
      let P₀ := μ.map (Z 0)
      let F_S := modifiedSampleDist 1 S P₀
      ProbabilityTheory.IsIIDSample Z P₀ μ ∧
      IsBoundedModifiedSample 1 S P₀ 1 ∧
      IsBoundedOriginalSample 1 P₀ (1 / 2) (1 / 2) 0 ∧
      IsBoundedOriginalSample 2 P₀ (1 / 2) (1 / 2) 0 ∧
      (∀ᵐ ω ∂μ, IsWDR1Optimal (fun j ↦ (Z j ω).1) (fun j ↦ (Z j ω).2) S (1 / 2)
        (νStar ω) (ωStar ω) 1 0) ∧
      (∀ ω, ‖WithLp.toLp ⊤ (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ 1) ∧
      (ospSlack 1 1 (1 / 2) 400 < (49 : ℝ) / 100) ∧
      μ.real {ω : Ω |
        let β := scnnRegWeight (νStar ω) (ωStar ω)
        let emp := (400 : ℝ)⁻¹ *
          ∑ j : Fin 400, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
        (∫ zHat, |dotProduct β (WithLp.ofLp zHat)| ∂F_S) ≤ emp + ospSlack 1 1 (1 / 2) 400} <
        1 - (1 / 2 : ℝ) ∧
      μ.real {ω : Ω |
        let β := scnnRegWeight (νStar ω) (ωStar ω)
        let emp := (400 : ℝ)⁻¹ *
          ∑ j : Fin 400, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
        F_S.real {zHat | emp + (49 : ℝ) / 100 ≤ |dotProduct β (WithLp.ofLp zHat)|} ≤
          (emp + ospSlack 1 1 (1 / 2) 400) / (emp + (49 : ℝ) / 100)} <
        1 - (1 / 2 : ℝ) ∧
      μ.real (IsOspPacEvent Z S νStar ωStar P₀
        (2 * psi1 1 1 (1 / 2) / Real.sqrt 400 +
          1 * 1 * Real.sqrt (8 * Real.log (2 / (1 / 2)) / 400))) <
        1 - (1 / 2 : ℝ) := by
  let atom : Fin 1000 → EuclideanSpace ℝ (Fin 1000) × ℝ := fun k ↦ (basisHalf k, 0)
  let P₀ : Measure (EuclideanSpace ℝ (Fin 1000) × ℝ) :=
    (TauCeti.Probability.empiricalFiniteMeasure atom : Measure (EuclideanSpace ℝ (Fin 1000) × ℝ))
  let Ω : Type := Fin 400 → EuclideanSpace ℝ (Fin 1000) × ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Fin 400 ↦ P₀)
  let Z : Fin 400 → Ω → EuclideanSpace ℝ (Fin 1000) × ℝ := fun j ω ↦ ω j
  let S : Fin 1 → EuclideanSpace ℝ (Fin 1000) := fun _ ↦ allOnesVec 1000
  let unseen : Ω → Finset (Fin 1000) := fun ω ↦
    @Finset.filter (Fin 1000) (fun k ↦ ∀ j : Fin 400, ω j ≠ atom k) (Classical.decPred _)
      Finset.univ
  let νStar : Ω → Fin 1 → EuclideanSpace ℝ (Fin 1000) := fun ω _ ↦
    WithLp.toLp 2 (fun k ↦ if k ∈ unseen ω then (1 : ℝ) else 0)
  let ωStar : Ω → Fin 1 → EuclideanSpace ℝ (Fin 1000) := fun _ _ ↦ 0
  have hP₀_eq : μ.map (Z 0) = P₀ := (measurePreserving_eval (fun _ : Fin 400 ↦ P₀) 0).map_eq
  have hZ_iid : ProbabilityTheory.IsIIDSample Z P₀ μ := isIIDSample_pi_eval P₀
  have hP₀_ae_atom : ∀ᵐ z ∂P₀, ∃ k : Fin 1000, z = atom k := by
    have hs : MeasurableSet (Set.range atom) := (Set.finite_range atom).measurableSet
    rw [ae_iff]
    dsimp only [P₀]
    have h0 : (TauCeti.Probability.empiricalFiniteMeasure atom :
        Measure (EuclideanSpace ℝ (Fin 1000) × ℝ)) (Set.range atom)ᶜ = 0 := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_apply hs.compl]
      simp [Set.mem_range]
    convert h0 using 2; ext z; simp [Set.mem_range, eq_comm]
  have hbZ : IsBoundedModifiedSample 1 S P₀ 1 := by
    rw [isBoundedModifiedSample_iff]
    refine ⟨zero_le_one, ?_⟩
    filter_upwards [hP₀_ae_atom] with z ⟨k, hzk⟩
    rw [hzk]
    exact (norm_modifiedSampleLp_one_basisHalf k).le
  have hbO1 : IsBoundedOriginalSample 1 P₀ (1 / 2) (1 / 2) 0 := by
    rw [isBoundedOriginalSample_iff]
    refine ⟨by norm_num, by norm_num, le_rfl, ?_⟩
    filter_upwards [hP₀_ae_atom] with z ⟨k, hzk⟩
    rw [hzk]
    obtain ⟨h1, h2⟩ := norm_snoc_basisHalf_one k
    exact ⟨by simpa [one_div] using h1.le, by simpa [one_div] using h2.le, by norm_num⟩
  have hbO2 : IsBoundedOriginalSample 2 P₀ (1 / 2) (1 / 2) 0 := by
    rw [isBoundedOriginalSample_iff]
    refine ⟨by norm_num, by norm_num, le_rfl, ?_⟩
    filter_upwards [hP₀_ae_atom] with z ⟨k, hzk⟩
    rw [hzk]
    obtain ⟨h1, h2⟩ := norm_snoc_basisHalf_two k
    exact ⟨by simpa [one_div] using h1.le, by simpa [one_div] using h2.le, by norm_num⟩
  have hdot_atom : ∀ (ω : Ω) (k : Fin 1000),
      dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
        (modifiedSample S (atom k).1 (atom k).2) =
        if k ∈ unseen ω then (2⁻¹ : ℝ) else 0 := fun ω k ↦ by
    rw [dotProduct_scnnRegWeight_modifiedSample, scnnPredict_def, Fin.sum_univ_one]
    change actBit (basisHalf k) (S 0) * ⟪basisHalf k, νStar ω 0 - ωStar ω 0⟫_ℝ - 0 = _
    rw [show S 0 = allOnesVec 1000 from rfl, actBit_basisHalf_allOnes k, one_mul, sub_zero]
    simp only [ωStar, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      star_trivial, νStar, basisHalf_apply]
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by simp [hb]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    by_cases hk : k ∈ unseen ω <;> simp [hk]
  have hβ_abs : ∀ (ω : Ω) (idx : Fin (2 * (1 * 1000) + 1)),
      |scnnRegWeight (νStar ω) (ωStar ω) idx| ≤ 1 := fun ω idx ↦ by
    refine Fin.lastCases (by rw [scnnRegWeight_last]; norm_num) (fun idx₀ ↦ ?_) idx
    rw [scnnRegWeight_castSucc]
    obtain ⟨s, rfl⟩ := (modFeatureIdxEquiv 1 1000).surjective idx₀
    rcases s with ⟨i, k⟩ | ⟨i, k⟩
    · rw [scnnFeatureWeight_inl]
      simp only [νStar]
      split_ifs <;> norm_num
    · rw [scnnFeatureWeight_inr]
      simp [ωStar]
  have hB : ∀ ω : Ω, ‖WithLp.toLp ⊤ (scnnRegWeight (νStar ω) (ωStar ω))‖ ≤ 1 := fun ω ↦ by
    rw [PiLp.norm_toLp]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun idx ↦ ?_
    simpa only [Real.norm_eq_abs] using hβ_abs ω idx
  have hSlack_lt : ospSlack 1 1 (1 / 2) 400 < (49 : ℝ) / 100 :=
    wdr1_counterexample_slack_le.trans_lt (by norm_num)
  have hatom_inj : Function.Injective atom := fun k₁ k₂ h ↦
    basisHalf_injective (congrArg Prod.fst h)
  have hunseen_card : ∀ ω : Ω, 600 ≤ (unseen ω).card := fun ω ↦
    card_filter_unseen_ge 1000 400 (by decide) atom hatom_inj ω (by decide)
  have hSupp_ae : ∀ᵐ ω ∂μ, ∀ j : Fin 400, ∃ k : Fin 1000, ω j = atom k := by
    rw [ae_all_iff]
    intro j
    have hmp := measurePreserving_eval (fun _ : Fin 400 ↦ P₀) j
    have hs : MeasurableSet
        {z : EuclideanSpace ℝ (Fin 1000) × ℝ | ∃ k : Fin 1000, z = atom k} := by
      have hset : {z : EuclideanSpace ℝ (Fin 1000) × ℝ | ∃ k : Fin 1000, z = atom k} =
          Set.range atom := by
        ext z; simp [Set.mem_range, eq_comm]
      rw [hset]
      exact (Set.finite_range atom).measurableSet
    exact (ae_map_iff hmp.aemeasurable hs).mp (hmp.map_eq.symm ▸ hP₀_ae_atom)
  have hOpt_on : ∀ (ω : Ω) (hω : ∀ j : Fin 400, ∃ k : Fin 1000, ω j = atom k),
      IsWDR1Optimal (fun j ↦ (ω j).1) (fun j ↦ (ω j).2) S (1 / 2)
        (νStar ω) (ωStar ω) 1 0 := fun ω hω ↦ by
    have hzero : ∀ j : Fin 400,
        dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
          (modifiedSample S (ω j).1 (ω j).2) = 0 := fun j ↦ by
      obtain ⟨k, hjk⟩ := hω j
      rw [hjk, hdot_atom ω k]
      have hk_not : k ∉ unseen ω := fun hk ↦ by
        simp only [unseen, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hk j hjk
      simp [hk_not]
    have hcone : scnnConeFeasible (fun j ↦ (ω j).1) S (νStar ω) (ωStar ω) :=
      scnnConeFeasible_iff.mpr fun i ↦ by
        rw [Subsingleton.elim i 0]
        refine ⟨mem_activationCone_iff.mpr fun j ↦ ?_, zero_mem_activationCone _ _⟩
        obtain ⟨k, hjk⟩ := hω j
        rw [actDiag_apply_same, hjk]
        have hact : actBit (atom k).1 (S 0) = 1 := actBit_basisHalf_allOnes k
        have hnn : 0 ≤ ⟪(atom k).1, νStar ω 0⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_nonneg fun m _ ↦ ?_
          simp only [star_trivial, atom, basisHalf_apply, νStar]
          split_ifs <;> norm_num
        rw [hact]
        linarith
    have hfeas : WDR1Feasible (fun j ↦ (ω j).1) (fun j ↦ (ω j).2) S (νStar ω) (ωStar ω) 1 0 := by
      rw [wdr1Feasible_iff]
      exact ⟨fun idx ↦ (le_abs_self _).trans (hβ_abs ω idx),
        fun idx ↦ (neg_le_abs _).trans (hβ_abs ω idx),
        fun j ↦ by rw [hzero j]; exact le_rfl,
        fun j ↦ by rw [hzero j, neg_zero]; exact le_rfl, hcone⟩
    refine isWDR1Optimal_iff.mpr ⟨hfeas, ⟨(νStar ω, ωStar ω, 1, 0), hfeas, rfl⟩, ?_⟩
    rintro _ ⟨⟨ν', ω', a', c'⟩, hv', rfl⟩
    obtain ⟨ha1, _, hc'⟩ := hv'.bounds
    have hcsum : 0 ≤ (400 : ℝ)⁻¹ * ∑ j : Fin 400, c' j :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ (abs_nonneg _).trans (hc' j))
    simp only [wdrSlackObj_apply, Pi.zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
    linarith
  have hemp_on : ∀ (ω : Ω) (hω : ∀ j : Fin 400, ∃ k : Fin 1000, ω j = atom k),
      (400 : ℝ)⁻¹ * ∑ j : Fin 400,
        |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
          (modifiedSample S (ω j).1 (ω j).2)| = 0 := fun ω hω ↦ by
    have hz : ∀ j : Fin 400, dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
        (modifiedSample S (ω j).1 (ω j).2) = 0 := fun j ↦ by
      obtain ⟨k, hjk⟩ := hω j
      rw [hjk, hdot_atom ω k]
      have hk_not : k ∉ unseen ω := fun hk ↦ by
        simp only [unseen, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact hk j hjk
      simp [hk_not]
    simp [hz]
  have hint_on : ∀ ω : Ω,
      (3 : ℝ) / 10 ≤ ∫ z, |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
        (modifiedSample S z.1 z.2)| ∂P₀ := fun ω ↦ by
    have hint_eq : (∫ z, |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
          (modifiedSample S z.1 z.2)| ∂P₀) =
        ((1000 : ℕ) : ℝ)⁻¹ * ∑ k : Fin 1000,
          |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
            (modifiedSample S (atom k).1 (atom k).2)| := by
      dsimp only [P₀]
      rw [TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
      simp [Fintype.card_fin]
    rw [hint_eq]
    have hsum_eq : (∑ k : Fin 1000, |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
          (modifiedSample S (atom k).1 (atom k).2)|) =
        ((unseen ω).card : ℝ) * (2⁻¹ : ℝ) := by
      have hterm : ∀ k : Fin 1000, |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
            (modifiedSample S (atom k).1 (atom k).2)| =
          if k ∈ unseen ω then (2⁻¹ : ℝ) else 0 := fun k ↦ by
        rw [hdot_atom ω k]; split_ifs <;> norm_num
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hcard : (600 : ℝ) ≤ (unseen ω).card := by exact_mod_cast hunseen_card ω
    push_cast
    linarith
  have htail_on : ∀ ω : Ω,
      (6 : ℝ) / 10 ≤ (modifiedSampleDist 1 S P₀).real
        {zHat | 0 + (49 : ℝ) / 100 ≤ |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
          (WithLp.ofLp zHat)|} := fun ω ↦ by
    let Tset : Set (EuclideanSpace ℝ (Fin 1000) × ℝ) :=
      {z : EuclideanSpace ℝ (Fin 1000) × ℝ |
        0 + (49 : ℝ) / 100 ≤ |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
          (modifiedSample S z.1 z.2)|}
    have hmeas_fn : Measurable fun z : EuclideanSpace ℝ (Fin 1000) × ℝ ↦
        |dotProduct (scnnRegWeight (νStar ω) (ωStar ω)) (modifiedSample S z.1 z.2)| :=
      continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun idx _ ↦
          measurable_const.mul ((measurable_pi_apply idx).comp (measurable_modifiedSample S)))
    have hmeas_set : MeasurableSet Tset := measurableSet_le measurable_const hmeas_fn
    have hpre : (modifiedSampleDist 1 S P₀).real
        {zHat | 0 + (49 : ℝ) / 100 ≤ |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
          (WithLp.ofLp zHat)|} = P₀.real Tset := by
      have hmS := measurable_modifiedSampleLp 1 S
      have hset_mod : MeasurableSet
          {zHat : PiLp 1 (fun _ : Fin (2 * (1 * 1000) + 1) ↦ ℝ) |
            0 + (49 : ℝ) / 100 ≤ |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
              (WithLp.ofLp zHat)|} :=
        measurableSet_le measurable_const
          (continuous_abs.measurable.comp
            (Finset.measurable_sum Finset.univ fun idx _ ↦
              measurable_const.mul ((measurable_pi_apply idx).comp (WithLp.measurable_ofLp 1 _))))
      rw [Measure.real, modifiedSampleDist_def, Measure.map_apply hmS hset_mod]
      have hpre_eq : (fun z : EuclideanSpace ℝ (Fin 1000) × ℝ ↦ modifiedSampleLp 1 S z.1 z.2) ⁻¹'
          {zHat | 0 + (49 : ℝ) / 100 ≤ |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
            (WithLp.ofLp zHat)|} = Tset := by
        ext z; simp [Tset, ofLp_modifiedSampleLp]
      rw [hpre_eq, Measure.real]
    rw [hpre]
    change (TauCeti.Probability.empiricalFiniteMeasure atom :
      Measure (EuclideanSpace ℝ (Fin 1000) × ℝ)).real Tset ≥ (6 : ℝ) / 10
    rw [← MeasureTheory.integral_indicator_one hmeas_set,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    have hcard : (600 : ℝ) ≤ (unseen ω).card := by exact_mod_cast hunseen_card ω
    have hsum_ge : ((unseen ω).card : ℝ) ≤
        ∑ k : Fin 1000, Tset.indicator (fun _ ↦ (1 : ℝ)) (atom k) := by
      calc ((unseen ω).card : ℝ)
          = ∑ _k ∈ unseen ω, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ k ∈ unseen ω, Tset.indicator (fun _ ↦ (1 : ℝ)) (atom k) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hmem : atom k ∈ Tset := by
              change 0 + (49 : ℝ) / 100 ≤
                |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
                  (modifiedSample S (atom k).1 (atom k).2)|
              rw [hdot_atom ω k, ite_eq_left_iff.mpr fun hno ↦ absurd hk hno]
              norm_num
            rw [Set.indicator_of_mem hmem]
        _ ≤ ∑ k : Fin 1000, Tset.indicator (fun _ ↦ (1 : ℝ)) (atom k) :=
            Finset.sum_le_univ_sum_of_nonneg fun k ↦
              Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    rw [Fintype.card_fin]
    have hdiv_ge : (6 : ℝ) / 10 ≤ ((1000 : ℕ) : ℝ)⁻¹ * ((unseen ω).card : ℝ) := by
      push_cast; linarith
    exact hdiv_ge.trans (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
  have hrhs_lt : ∀ ω : Ω,
      (0 + ospSlack 1 1 (1 / 2) 400) / (0 + (49 : ℝ) / 100) < (6 : ℝ) / 10 := fun _ ↦ by
    have hle_num : 0 + ospSlack 1 1 (1 / 2) 400 ≤ 27 / 100 := by
      linarith [wdr1_counterexample_slack_le]
    have hle : (0 + ospSlack 1 1 (1 / 2) 400) / (0 + (49 : ℝ) / 100) ≤
        (27 / 100 : ℝ) / (49 / 100 : ℝ) := by
      rw [zero_add, zero_add]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num : (0 : ℝ) ≤ 49 / 100)
    exact hle.trans_lt (by norm_num)
  have hslack27 : ospSlack 1 1 (1 / 2) 400 < (3 : ℝ) / 10 :=
    wdr1_counterexample_slack_le.trans_lt (by norm_num)
  have hnull_of_ae_not : ∀ E : Set Ω, (∀ᵐ ω ∂μ, ω ∉ E) → μ.real E < 1 - (1 / 2 : ℝ) :=
    fun E hE ↦ by
    have hμE : μ E = 0 := by
      convert ae_iff.mp hE using 2
      ext ω; simp
    rw [Measure.real, hμE, ENNReal.toReal_zero]; norm_num
  refine ⟨Ω, inferInstance, μ, inferInstance, Z, S, νStar, ωStar, ?_⟩
  rw [hP₀_eq]
  refine ⟨hZ_iid, hbZ, hbO1, hbO2, ?_, hB, hSlack_lt, ?_, ?_, ?_⟩
  · filter_upwards [hSupp_ae] with ω hω
    exact hOpt_on ω hω
  · refine hnull_of_ae_not _ ?_
    filter_upwards [hSupp_ae] with ω hω
    change ¬ ((∫ zHat, |dotProduct (scnnRegWeight (νStar ω) (ωStar ω)) (WithLp.ofLp zHat)|
        ∂modifiedSampleDist 1 S P₀) ≤
      (400 : ℝ)⁻¹ * ∑ j : Fin 400,
        |dotProduct (scnnRegWeight (νStar ω) (ωStar ω)) (modifiedSample S (ω j).1 (ω j).2)| +
        ospSlack 1 1 (1 / 2) 400)
    rw [not_le, integral_modifiedSampleDist_abs_dotProduct, hemp_on ω hω, zero_add]
    linarith [hint_on ω, hslack27]
  · refine hnull_of_ae_not _ ?_
    filter_upwards [hSupp_ae] with ω hω
    change ¬ ((modifiedSampleDist 1 S P₀).real {zHat |
        (400 : ℝ)⁻¹ * ∑ j : Fin 400,
          |dotProduct (scnnRegWeight (νStar ω) (ωStar ω)) (modifiedSample S (ω j).1 (ω j).2)| +
          (49 : ℝ) / 100 ≤
        |dotProduct (scnnRegWeight (νStar ω) (ωStar ω)) (WithLp.ofLp zHat)|} ≤
      ((400 : ℝ)⁻¹ * ∑ j : Fin 400,
          |dotProduct (scnnRegWeight (νStar ω) (ωStar ω)) (modifiedSample S (ω j).1 (ω j).2)| +
          ospSlack 1 1 (1 / 2) 400) /
        ((400 : ℝ)⁻¹ * ∑ j : Fin 400,
          |dotProduct (scnnRegWeight (νStar ω) (ωStar ω)) (modifiedSample S (ω j).1 (ω j).2)| +
          (49 : ℝ) / 100))
    rw [not_le, hemp_on ω hω]
    exact (hrhs_lt ω).trans_le (htail_on ω)
  · refine hnull_of_ae_not _ ?_
    filter_upwards [hSupp_ae] with ω hω
    rw [mem_isOspPacEvent_iff, not_and_or]
    refine Or.inl ?_
    change ¬ ((∫ z, |dotProduct (scnnRegWeight (νStar ω) (ωStar ω))
        (modifiedSample S z.1 z.2)| ∂P₀) ≤
      (400 : ℝ)⁻¹ * ∑ j : Fin 400,
        |dotProduct (scnnRegWeight (νStar ω) (ωStar ω)) (modifiedSample S (ω j).1 (ω j).2)| +
        (2 * psi1 1 1 (1 / 2) / Real.sqrt 400 +
          1 * 1 * Real.sqrt (8 * Real.log (2 / (1 / 2)) / 400)))
    rw [not_le, hemp_on ω hω, zero_add]
    have hslack_eq : 2 * psi1 1 1 (1 / 2) / Real.sqrt 400 +
        1 * 1 * Real.sqrt (8 * Real.log (2 / (1 / 2)) / 400) = ospSlack 1 1 (1 / 2) 400 := by
      rw [psi1_def, ospSlack_def]
      norm_num
    rw [hslack_eq]
    linarith [hint_on ω, hslack27]

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness for `WDR2-SCNNT` -/

/-- Non-degenerate intended-domain witness (`N = 2, P = 2, d = 2, ε = 1 / 2, δ = 1 / 2`)
jointly satisfying `ProbabilityTheory.IsIIDSample` (Assumption 1), `IsBoundedModifiedSample 2`
(Assumption 2), `IsBoundedOriginalSample 2` (Assumption 4), `‖scnnRegWeight ν ω‖_2 ≤ √3`
(Assumption 3), and exact `IsWDR2Optimal` optimality on the training sample. -/
theorem wdr2_outOfSample_intended_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) × ℝ)
      (S νStar ωStar : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      let P₀ := μ.map (Z 0)
      let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
      let y : Fin 2 → ℝ := ![1, -1]
      ProbabilityTheory.IsIIDSample Z P₀ μ ∧
      IsBoundedModifiedSample 2 S P₀ (Real.sqrt 3) ∧
      IsBoundedOriginalSample 2 P₀ (Real.sqrt 2) 1 1 ∧
      ‖WithLp.toLp 2 (scnnRegWeight νStar ωStar)‖ ≤ Real.sqrt 3 ∧
      IsWDR2Optimal X y S (1 / 2) νStar ωStar (Real.sqrt 3) 0 ∧
      (1 / 2 : ℝ) ≤ μ.real (IsOspPacEvent Z S (fun _ ↦ νStar) (fun _ ↦ ωStar) P₀
        (ospSlack (Real.sqrt 3) (Real.sqrt 3) (1 / 2) 2)) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let X : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  let y : Fin 2 → ℝ := ![1, -1]
  let S : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, -e₀]
  let νStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e₀, 0]
  let ωStar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, -e₀]
  let atom : Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ := fun k ↦ (X k, y k)
  let P₀ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) :=
    (TauCeti.Probability.empiricalFiniteMeasure atom : Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
  let Ω : Type := Fin 2 → EuclideanSpace ℝ (Fin 2) × ℝ
  let μ : Measure Ω := Measure.pi (fun _ : Fin 2 ↦ P₀)
  let Z : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2) × ℝ := fun j ω ↦ ω j
  have hP₀_eq : μ.map (Z 0) = P₀ := (measurePreserving_eval (fun _ : Fin 2 ↦ P₀) 0).map_eq
  have hZ_iid : ProbabilityTheory.IsIIDSample Z P₀ μ := isIIDSample_pi_eval P₀
  have hP₀_ae : ∀ᵐ z ∂P₀, z = atom 0 ∨ z = atom 1 := by
    have hs : MeasurableSet (Set.range atom) := (Set.finite_range atom).measurableSet
    have h0 : P₀ (Set.range atom)ᶜ = 0 := by
      dsimp only [P₀]
      rw [TauCeti.Probability.empiricalFiniteMeasure_apply hs.compl]
      simp [Set.mem_range]
    rw [ae_iff]
    convert h0 using 2
    ext z; simp [Set.mem_range, Fin.exists_fin_two, eq_comm]
  have hmod_atom : ∀ k : Fin 2, ‖modifiedSampleLp 2 S (X k) (y k)‖ = Real.sqrt 3 := fun k ↦ by
    have hsq : ‖modifiedSampleLp 2 S (X k) (y k)‖ ^ 2 = 3 := by
      rw [norm_modifiedSampleLp_two_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      fin_cases k
      · have hact0 : actBit e₀ (S 0) = 1 := actBit_of_nonneg (by simp [S, e₀])
        have hact1 : actBit e₀ (S 1) = 0 := actBit_of_neg (by simp [S, e₀])
        dsimp [X, y]; rw [hact0, hact1]; simp [e₀]; norm_num
      · have hact0 : actBit (-e₀) (S 0) = 0 := actBit_of_neg (by simp [S, e₀])
        have hact1 : actBit (-e₀) (S 1) = 1 := actBit_of_nonneg (by simp [S, e₀])
        dsimp [X, y]; rw [hact0, hact1]; simp [e₀]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hbZ : IsBoundedModifiedSample 2 S P₀ (Real.sqrt 3) := by
    rw [isBoundedModifiedSample_iff]
    refine ⟨Real.sqrt_nonneg _, ?_⟩
    filter_upwards [hP₀_ae] with z hz
    rcases hz with rfl | rfl
    · exact (hmod_atom 0).le
    · exact (hmod_atom 1).le
  have hbO : IsBoundedOriginalSample 2 P₀ (Real.sqrt 2) 1 1 := by
    rw [isBoundedOriginalSample_iff]
    refine ⟨Real.sqrt_nonneg _, zero_le_one, zero_le_one, ?_⟩
    have hx : ‖e₀‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      simp [e₀]
    have hxneg : ‖-e₀‖ = 1 := by rw [norm_neg, hx]
    have hsnoc0 : ‖WithLp.toLp 2 (Fin.snoc (WithLp.ofLp e₀) 1 : Fin 3 → ℝ)‖ = Real.sqrt 2 := by
      rw [norm_toLp_two_snoc, hx]; norm_num
    have hsnoc1 : ‖WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (-e₀)) (-1 : ℝ) : Fin 3 → ℝ)‖ =
        Real.sqrt 2 := by
      rw [norm_toLp_two_snoc, hxneg]; norm_num
    filter_upwards [hP₀_ae] with z hz
    rcases hz with rfl | rfl
    · refine ⟨hsnoc0.le, ?_, by norm_num [atom, y]⟩
      change ‖WithLp.toLp 2 (WithLp.ofLp e₀)‖ ≤ 1
      simpa only [WithLp.toLp_ofLp] using hx.le
    · refine ⟨hsnoc1.le, ?_, by norm_num [atom, y]⟩
      change ‖WithLp.toLp 2 (WithLp.ofLp (-e₀))‖ ≤ 1
      simpa only [WithLp.toLp_ofLp] using hxneg.le
  have hβ_norm : ‖WithLp.toLp 2 (scnnRegWeight νStar ωStar)‖ = Real.sqrt 3 := by
    have hsq : ‖WithLp.toLp 2 (scnnRegWeight νStar ωStar)‖ ^ 2 = 3 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, sum_modFeatureIdx]
      simp only [scnnRegWeight_last, neg_sq, one_pow, scnnRegWeight_castSucc,
        scnnFeatureWeight_inl, scnnFeatureWeight_inr, Fin.sum_univ_two, Fin.isValue]
      simp [νStar, ωStar, e₀]; norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hcone : scnnConeFeasible X S νStar ωStar := scnnConeFeasible_iff.mpr fun i ↦ by
    fin_cases i
    · exact ⟨self_mem_activationCone_actDiag X (S 0), zero_mem_activationCone _ _⟩
    · exact ⟨zero_mem_activationCone _ _, self_mem_activationCone_actDiag X (S 1)⟩
  have hres : ∀ j : Fin 2,
      dotProduct (scnnRegWeight νStar ωStar) (modifiedSample S (X j) (y j)) = 0 := fun j ↦ by
    rw [dotProduct_scnnRegWeight_modifiedSample, scnnPredict_def, Fin.sum_univ_two,
      actBit_def, actBit_def]
    fin_cases j <;>
    · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_two, X, S, y, νStar, ωStar, e₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        WithLp.ofLp_neg, Pi.neg_apply]
      norm_num
  have hfeas : WDR2Feasible X y S νStar ωStar (Real.sqrt 3) 0 := by
    rw [wdr2Feasible_iff]
    exact ⟨by rw [hβ_norm], Real.sqrt_nonneg _, fun j ↦ by simp [hres j],
      fun j ↦ by simp [hres j], hcone⟩
  have hopt : IsWDR2Optimal X y S (1 / 2) νStar ωStar (Real.sqrt 3) 0 := by
    refine isWDR2Optimal_iff.mpr ⟨hfeas, ⟨(νStar, ωStar, Real.sqrt 3, 0), hfeas, rfl⟩, ?_⟩
    rintro _ ⟨⟨ν', ω', a', c'⟩, hv', rfl⟩
    obtain ⟨_, ha', hc'⟩ := hv'.bounds
    have hha0 : 0 ≤ a' := (norm_nonneg _).trans ha'
    have hnorm_sq : ‖WithLp.toLp 2 (scnnRegWeight ν' ω')‖ ^ 2 =
        (∑ i : Fin 2, ∑ k : Fin 2, (ν' i k ^ 2 + ω' i k ^ 2)) + 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, sum_modFeatureIdx]
      simp only [scnnRegWeight_last, neg_sq, one_pow, scnnRegWeight_castSucc,
        scnnFeatureWeight_inl, scnnFeatureWeight_inr, Fin.sum_univ_two, Fin.isValue]
      ring
    have ha_sq : (∑ i : Fin 2, ∑ k : Fin 2, (ν' i k ^ 2 + ω' i k ^ 2)) + 1 ≤ a' ^ 2 := by
      calc (∑ i : Fin 2, ∑ k : Fin 2, (ν' i k ^ 2 + ω' i k ^ 2)) + 1
          = ‖WithLp.toLp 2 (scnnRegWeight ν' ω')‖ ^ 2 := hnorm_sq.symm
        _ ≤ a' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha' 2
    have hres0 : |dotProduct (scnnRegWeight ν' ω') (modifiedSample S (X 0) (y 0))| ≤ c' 0 :=
      hc' 0
    have hres1 : |dotProduct (scnnRegWeight ν' ω') (modifiedSample S (X 1) (y 1))| ≤ c' 1 :=
      hc' 1
    have hact00 : actBit (X 0) (S 0) = 1 := actBit_of_nonneg (by simp [X, S, e₀])
    have hact01 : actBit (X 0) (S 1) = 0 := actBit_of_neg (by simp [X, S, e₀])
    have hact10 : actBit (X 1) (S 0) = 0 := actBit_of_neg (by simp [X, S, e₀])
    have hact11 : actBit (X 1) (S 1) = 1 := actBit_of_nonneg (by simp [X, S, e₀])
    have hcone' := scnnConeFeasible_iff.mp (wdr2Feasible_iff.mp hv').2.2.2.2
    have hω0_nn : 0 ≤ ω' 0 0 := by
      have h := (mem_activationCone_iff.mp (hcone' 0).2) 0
      rw [actDiag_apply_same, hact00] at h
      simpa [X, e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h
    have hν1_np : ν' 1 0 ≤ 0 := by
      have h := (mem_activationCone_iff.mp (hcone' 1).1) 0
      rw [actDiag_apply_same, hact01] at h
      have h' : 0 ≤ -⟪X 0, ν' 1⟫_ℝ := by linarith
      simpa [X, e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using h'
    have hpred0 : dotProduct (scnnRegWeight ν' ω') (modifiedSample S (X 0) (y 0)) =
        (ν' 0 0 - ω' 0 0) - 1 := by
      rw [dotProduct_scnnRegWeight_modifiedSample, scnnPredict_def, Fin.sum_univ_two,
        hact00, hact01]
      simp [X, y, e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hpred1 : dotProduct (scnnRegWeight ν' ω') (modifiedSample S (X 1) (y 1)) =
        -(ν' 1 0 - ω' 1 0) + 1 := by
      rw [dotProduct_scnnRegWeight_modifiedSample, scnnPredict_def, Fin.sum_univ_two,
        hact10, hact11]
      simp [X, y, e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    let t : ℝ := ν' 0 0 - ω' 1 0
    have hc_sum_ge : 2 - t ≤ c' 0 + c' 1 := by
      have h0 : 1 - (ν' 0 0 - ω' 0 0) ≤ c' 0 := by
        rw [hpred0] at hres0; linarith [neg_le_abs ((ν' 0 0 - ω' 0 0) - 1)]
      have h1 : 1 - (ν' 1 0 - ω' 1 0) ≤ c' 1 := by
        rw [hpred1] at hres1; linarith [le_abs_self (-(ν' 1 0 - ω' 1 0) + 1)]
      dsimp [t]; linarith [hω0_nn, hν1_np]
    have ht_sq : t ^ 2 ≤ 2 * (ν' 0 0 ^ 2 + ω' 1 0 ^ 2) := by
      dsimp [t]; nlinarith [sq_nonneg (ν' 0 0 + ω' 1 0)]
    have ht_a : t ^ 2 / 2 + 1 ≤ a' ^ 2 := by
      have hsub : ν' 0 0 ^ 2 + ω' 1 0 ^ 2 ≤
          ∑ i : Fin 2, ∑ k : Fin 2, (ν' i k ^ 2 + ω' i k ^ 2) := by
        simp only [Fin.sum_univ_two, Fin.isValue]
        linarith [sq_nonneg (ω' 0 0), sq_nonneg (ν' 0 1), sq_nonneg (ω' 0 1),
          sq_nonneg (ν' 1 0), sq_nonneg (ν' 1 1), sq_nonneg (ω' 1 1)]
      linarith
    have hobj_ge : (1 / 2 : ℝ) * Real.sqrt 3 ≤ (1 / 2 : ℝ) * a' + (2 : ℝ)⁻¹ * (c' 0 + c' 1) := by
      rcases le_total 2 t with ht2 | ht2
      · have h3a : 3 ≤ a' ^ 2 := by nlinarith
        have hsqrt : Real.sqrt 3 ≤ a' := by
          calc Real.sqrt 3 ≤ Real.sqrt (a' ^ 2) := Real.sqrt_le_sqrt h3a
            _ = a' := Real.sqrt_sq hha0
        have hc_nn : 0 ≤ c' 0 + c' 1 := by
          linarith [abs_nonneg (dotProduct (scnnRegWeight ν' ω') (modifiedSample S (X 0) (y 0))),
            abs_nonneg (dotProduct (scnnRegWeight ν' ω') (modifiedSample S (X 1) (y 1))),
            hres0, hres1]
        linarith
      · have h3sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hs3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hcs_sq : ((t + 1) / Real.sqrt 3) ^ 2 ≤ a' ^ 2 := by
          have h1 : ((t + 1) / Real.sqrt 3) ^ 2 = (t + 1) ^ 2 / 3 := by
            rw [div_pow, h3sq]
          have h2 : (t + 1) ^ 2 / 3 ≤ t ^ 2 / 2 + 1 := by
            nlinarith [sq_nonneg (t - 2)]
          linarith
        have hcs : (t + 1) / Real.sqrt 3 ≤ a' := by
          rcases le_total 0 ((t + 1) / Real.sqrt 3) with hnn | hnp
          · exact nonneg_le_nonneg_of_sq_le_sq hha0 (by simpa [sq] using hcs_sq)
          · exact hnp.trans hha0
        have halg : Real.sqrt 3 ≤ (t + 1) / Real.sqrt 3 + (2 - t) := by
          rw [← mul_le_mul_iff_left₀ hs3_pos, add_mul, div_mul_cancel₀ _ hs3_pos.ne',
            show Real.sqrt 3 * Real.sqrt 3 = Real.sqrt 3 ^ 2 by ring, h3sq]
          nlinarith [mul_nonneg (sub_nonneg.mpr ht2) (sub_nonneg.mpr hs3_ge1)]
        have hsum : Real.sqrt 3 ≤ a' + (c' 0 + c' 1) := by linarith
        linarith
    simp only [wdrSlackObj_apply, Fin.sum_univ_two, Pi.zero_apply, add_zero, mul_zero,
      Fin.isValue] at hobj_ge ⊢
    exact hobj_ge
  have hpac_mod := wdr2_outOfSample_modified_pac (N := 2) (P := 2) (d := 2) zero_lt_two
    hZ_iid S hbZ (fun _ ↦ νStar) (fun _ ↦ ωStar)
    (fun _ ↦ hβ_norm.le) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hpac_orig : (1 / 2 : ℝ) ≤ μ.real (IsOspPacEvent Z S (fun _ ↦ νStar) (fun _ ↦ ωStar)
      P₀ (ospSlack (Real.sqrt 3) (Real.sqrt 3) (1 / 2) 2)) := by
    let Emod : Set Ω := {ω : Ω |
        let β := scnnRegWeight νStar ωStar
        let emp := ((2 : ℕ) : ℝ)⁻¹ *
          ∑ j : Fin 2, |dotProduct β (modifiedSample S (Z j ω).1 (Z j ω).2)|
        (∫ zHat, |dotProduct β (WithLp.ofLp zHat)| ∂modifiedSampleDist 2 S P₀) ≤
          emp + ospSlack (Real.sqrt 3) (Real.sqrt 3) (1 / 2) 2 ∧
        (∀ ζ : ℝ, ospSlack (Real.sqrt 3) (Real.sqrt 3) (1 / 2) 2 < ζ →
          (modifiedSampleDist 2 S P₀).real
            {zHat | emp + ζ ≤ |dotProduct β (WithLp.ofLp zHat)|} ≤
            (emp + ospSlack (Real.sqrt 3) (Real.sqrt 3) (1 / 2) 2) / (emp + ζ))}
    have hsub : Emod ⊆ IsOspPacEvent Z S (fun _ ↦ νStar) (fun _ ↦ ωStar) P₀
          (ospSlack (Real.sqrt 3) (Real.sqrt 3) (1 / 2) 2) := by
      intro ω hω
      rw [mem_isOspPacEvent_iff]
      dsimp only [Emod, Set.mem_ofPred_eq] at hω ⊢
      have hint_eq : (∫ zHat, |dotProduct (scnnRegWeight νStar ωStar) (WithLp.ofLp zHat)|
            ∂modifiedSampleDist 2 S P₀) =
          ∫ z, |dotProduct (scnnRegWeight νStar ωStar) (modifiedSample S z.1 z.2)| ∂P₀ :=
        integral_modifiedSampleDist_abs_dotProduct 2 S P₀ _
      have htail_eq : ∀ ζ : ℝ,
          (modifiedSampleDist 2 S P₀).real {zHat |
            ((2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2,
              |dotProduct (scnnRegWeight νStar ωStar) (modifiedSample S (Z j ω).1 (Z j ω).2)| + ζ ≤
            |dotProduct (scnnRegWeight νStar ωStar) (WithLp.ofLp zHat)|} =
          P₀.real {z |
            ((2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2,
              |dotProduct (scnnRegWeight νStar ωStar) (modifiedSample S (Z j ω).1 (Z j ω).2)| + ζ ≤
            |dotProduct (scnnRegWeight νStar ωStar) (modifiedSample S z.1 z.2)|} := fun ζ ↦ by
        have hmS := measurable_modifiedSampleLp 2 S
        have hset_mod : MeasurableSet
            {zHat : PiLp 2 (fun _ : Fin (2 * (2 * 2) + 1) ↦ ℝ) |
              ((2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2,
                |dotProduct (scnnRegWeight νStar ωStar)
                  (modifiedSample S (Z j ω).1 (Z j ω).2)| + ζ ≤
              |dotProduct (scnnRegWeight νStar ωStar) (WithLp.ofLp zHat)|} :=
          measurableSet_le measurable_const
            (continuous_abs.measurable.comp
              (Finset.measurable_sum Finset.univ fun idx _ ↦
                measurable_const.mul ((measurable_pi_apply idx).comp (WithLp.measurable_ofLp 2 _))))
        rw [Measure.real, modifiedSampleDist_def, Measure.map_apply hmS hset_mod]
        have hpre_eq : (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ modifiedSampleLp 2 S z.1 z.2) ⁻¹'
            {zHat |
              ((2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2,
                |dotProduct (scnnRegWeight νStar ωStar)
                  (modifiedSample S (Z j ω).1 (Z j ω).2)| + ζ ≤
              |dotProduct (scnnRegWeight νStar ωStar) (WithLp.ofLp zHat)|} =
            {z |
              ((2 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 2,
                |dotProduct (scnnRegWeight νStar ωStar)
                  (modifiedSample S (Z j ω).1 (Z j ω).2)| + ζ ≤
              |dotProduct (scnnRegWeight νStar ωStar) (modifiedSample S z.1 z.2)|} := by
          ext z; simp [ofLp_modifiedSampleLp]
        rw [hpre_eq, Measure.real]
      refine ⟨hint_eq ▸ hω.1, fun ζ hζ ↦ ?_⟩
      rw [← htail_eq ζ]
      exact hω.2 ζ hζ
    have hmono : μ.real Emod ≤ μ.real (IsOspPacEvent Z S (fun _ ↦ νStar) (fun _ ↦ ωStar)
        P₀ (ospSlack (Real.sqrt 3) (Real.sqrt 3) (1 / 2) 2)) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
    have hpac_eq : (1 - (1 / 2 : ℝ)) ≤ μ.real Emod := by
      dsimp only at hpac_mod
      exact hpac_mod
    linarith [hpac_eq, hmono]
  have hneg_e₀ : -e₀ = WithLp.toLp 2 ![-1, 0] := by
    ext k; fin_cases k <;> simp [e₀]
  have hX_eq : X = ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]] := by
    ext j k; fin_cases j <;> fin_cases k <;> simp [X, e₀, hneg_e₀]
  refine ⟨Ω, inferInstance, μ, inferInstance, Z, S, νStar, ωStar, ?_⟩
  change let P₀ := μ.map (Z 0); _
  dsimp only
  rw [hP₀_eq]
  exact ⟨hZ_iid, hbZ, hbO, hβ_norm.le, hX_eq ▸ hopt, hpac_orig⟩

end

end Papers.arxiv_2407_16800
