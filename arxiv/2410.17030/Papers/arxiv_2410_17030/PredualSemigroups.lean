module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkursun-Ozcan,
   Svetlana Gorokhova, "Collective order boundedness of sets of operators between ordered vector
   spaces", arXiv:2410.17030 (v4), https://arxiv.org/abs/2410.17030v4. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_17030.MeanErgodic
public import PaperLib.Analysis.VonNeumannAlgebra.PredualOrder
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Mean Ergodicity on Von Neumann Algebra Preduals

This module formalizes `Corollary 3.5` (`prop A-4 + normal`, lines 504–511 of
`arXiv:2410.17030v4`): mean ergodicity of `C₀`-semigroups, `C₀`-groups, and discrete
one-parameter semigroups and groups (`J = ℕ, ℤ, ℝ≥0, ℝ`) on the self-adjoint predual
`SelfAdjointPredual M` (`M_{*,sa}`) and the complex predual `Predual M` (`M_*`) of a concrete
von Neumann algebra `M` acting on a Hilbert space `H`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `tendsto_cesaro_selfAdjointPredual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaro_int_selfAdjointPredual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_selfAdjointPredual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_group_selfAdjointPredual_of_isCollAlmostOrderBounded`: mean ergodicity
  across `J = ℕ, ℤ, ℝ≥0, ℝ` on `SelfAdjointPredual M`, obtained by combining Akemann's weak
  compactness of order intervals with the closed generating cone of `M_{*,sa}`.
- `restrictSelfAdjointCLM`, `restrictSelfAdjointCLM_def`, `restrictSelfAdjointCLM_apply`,
  `restrictSelfAdjointRealCLM`, `restrictSelfAdjointRealCLM_def`,
  `restrictSelfAdjointRealCLM_apply`, `extendComplexFromSelfAdjoint`,
  `extendComplexFromSelfAdjoint_apply`, `extendComplexFromSelfAdjoint_coe`,
  `extendComplexFromSelfAdjoint_comp`, `extendComplexFromSelfAdjoint_restrictSelfAdjointCLM`,
  `restrictSelfAdjointSemigroup`, `restrictSelfAdjointSemigroup_apply`,
  `restrictSelfAdjointGroup`, `restrictSelfAdjointGroup_apply`: restriction of
  self-adjoint-preserving operators, `C₀`-semigroups, and `C₀`-groups on `Predual M` to
  `SelfAdjointPredual M`, and complex-linear extension back to `Predual M`.
- `tendsto_cesaro_predual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaro_int_predual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_predual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_group_predual_of_isCollAlmostOrderBounded`: mean ergodicity across
  `J = ℕ, ℤ, ℝ≥0, ℝ` for self-adjoint-preserving complex-linear operators, discrete groups,
  `C₀`-semigroups, and `C₀`-groups on `Predual M`.
- `trProjectionB2`, `trProjectionB2_apply`, `trProjectionB2_preserves_selfAdjoint`,
  `isCollAlmostOrderBounded_pow_trProjectionB2`, `mean_ergodic_trProjectionB2`: non-degenerate
  concrete instantiation of `Corollary 3.5` on
  `Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))` (`ℬ(ℂ²)`).

## Source correspondence

- `Corollary 3.5` (`prop A-4 + normal`, `arXiv:2410.17030v4`, lines 504–511):
  `tendsto_cesaro_selfAdjointPredual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaro_int_selfAdjointPredual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_selfAdjointPredual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_group_selfAdjointPredual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaro_predual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaro_int_predual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_predual_of_isCollAlmostOrderBounded`,
  `tendsto_cesaroAverage_group_predual_of_isCollAlmostOrderBounded`,
  `mean_ergodic_trProjectionB2`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology MeasureTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2410_17030

open VonNeumannAlgebra

/-! ### Part A: Mean Ergodicity on the Self-Adjoint Predual `SelfAdjointPredual M` -/

section SelfAdjointPredualMeanErgodic

/-- Discrete-time (`J = ℕ`) mean ergodicity on `SelfAdjointPredual M` whenever `{T ^ n | n : ℕ}`
is collectively almost order bounded. -/
theorem tendsto_cesaro_selfAdjointPredual_of_isCollAlmostOrderBounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    {T : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M}
    (haob : IsCollAlmostOrderBounded
      (Set.range fun n : ℕ ↦
        ((T ^ n : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
          SelfAdjointPredual M →ₗ[ℝ] SelfAdjointPredual M))) :
    ∃ P : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M,
      P.comp P = P ∧
      T.comp P = P ∧
      P.comp T = P ∧
      ∀ f : SelfAdjointPredual M,
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (T ^ j) f)
          atTop (𝓝 (P f)) :=
  tendsto_cesaro_of_isCollAlmostOrderBounded
    (isClosed_nonneg_selfAdjointPredual M)
    (isGeneratingCone_selfAdjointPredual M)
    (isCompact_toWeakSpace_Icc_selfAdjointPredual M)
    haob

/-- Discrete-time (`J = ℤ`) mean ergodicity on `SelfAdjointPredual M`: forward, backward, and
two-sided symmetric Cesàro averages converge strongly to an ergodic projection whenever
`{T k | k : ℤ}` is collectively almost order bounded. -/
theorem tendsto_cesaro_int_selfAdjointPredual_of_isCollAlmostOrderBounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    {T : ℤ → SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M} (hT0 : T 0 = 1)
    (hTadd : ∀ m n : ℤ, T (m + n) = (T m).comp (T n))
    (haob : IsCollAlmostOrderBounded
      (Set.range fun k : ℤ ↦
        ((T k : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
          SelfAdjointPredual M →ₗ[ℝ] SelfAdjointPredual M))) :
    ∃ P : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M,
      P.comp P = P ∧
      (∀ k : ℤ, (T k).comp P = P ∧ P.comp (T k) = P) ∧
      ∀ f : SelfAdjointPredual M,
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (j : ℤ) f)
          atTop (𝓝 (P f)) ∧
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (-(j : ℤ)) f)
          atTop (𝓝 (P f)) ∧
        Tendsto
          (fun n : ℕ ↦
            ((2 * (n : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j f)
          atTop (𝓝 (P f)) :=
  tendsto_cesaro_int_of_isCollAlmostOrderBounded
    (isClosed_nonneg_selfAdjointPredual M)
    (isGeneratingCone_selfAdjointPredual M)
    (isCompact_toWeakSpace_Icc_selfAdjointPredual M)
    hT0 hTadd haob

/-- Continuous-time (`J = ℝ≥0`) `C₀`-semigroup mean ergodicity on `SelfAdjointPredual M` whenever
`{S t | t : ℝ≥0}` is collectively almost order bounded. -/
theorem tendsto_cesaroAverage_selfAdjointPredual_of_isCollAlmostOrderBounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (SelfAdjointPredual M))
    (haob : IsCollAlmostOrderBounded
      (Set.range fun t : ℝ≥0 ↦
        ((S t : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
          SelfAdjointPredual M →ₗ[ℝ] SelfAdjointPredual M))) :
    ∃ P : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M,
      P.comp P = P ∧
      (∀ t : ℝ≥0, (S t).comp P = P ∧ P.comp (S t) = P) ∧
      ∀ f : SelfAdjointPredual M,
        Tendsto (fun t : ℝ ↦ S.cesaroAverage t f) atTop (𝓝 (P f)) :=
  tendsto_cesaroAverage_of_isCollAlmostOrderBounded
    (isClosed_nonneg_selfAdjointPredual M)
    (isGeneratingCone_selfAdjointPredual M)
    (isCompact_toWeakSpace_Icc_selfAdjointPredual M)
    S haob

/-- Continuous-time (`J = ℝ`) `C₀`-group mean ergodicity on `SelfAdjointPredual M`: forward,
backward, and two-sided symmetric Cesàro averages converge strongly to an ergodic projection
whenever `{U t | t : ℝ}` is collectively almost order bounded. -/
theorem tendsto_cesaroAverage_group_selfAdjointPredual_of_isCollAlmostOrderBounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (U : TauCeti.Semigroups.StronglyContinuousGroup (SelfAdjointPredual M))
    (haob : IsCollAlmostOrderBounded
      (Set.range fun t : ℝ ↦
        ((U t : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
          SelfAdjointPredual M →ₗ[ℝ] SelfAdjointPredual M))) :
    ∃ P : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M,
      P.comp P = P ∧
      (∀ t : ℝ, (U t).comp P = P ∧ P.comp (U t) = P) ∧
      ∀ f : SelfAdjointPredual M,
        Tendsto (fun t : ℝ ↦ U.toSemigroup.cesaroAverage t f) atTop (𝓝 (P f)) ∧
        Tendsto (fun t : ℝ ↦ U.reflect.toSemigroup.cesaroAverage t f) atTop (𝓝 (P f)) ∧
        Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ • ∫ s in (-t)..t, U s f) atTop (𝓝 (P f)) :=
  tendsto_cesaroAverage_group_of_isCollAlmostOrderBounded
    (isClosed_nonneg_selfAdjointPredual M)
    (isGeneratingCone_selfAdjointPredual M)
    (isCompact_toWeakSpace_Icc_selfAdjointPredual M)
    U haob

end SelfAdjointPredualMeanErgodic

/-! ### Internal Abstract Helpers for Restriction, Complexification, and Averages -/

section Helpers

private lemma abs_rePart_smul_helper {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℂ F] (re im : F → E)
    (hadd : ∀ x y : F, re (x + y) = re x + re y)
    (hofReal : ∀ (r : ℝ) (x : F), re ((r : ℂ) • x) = r • re x)
    (hI : ∀ x : F, re (Complex.I • x) = -im x)
    (c : ℂ) (f : F) :
    re (c • f) = c.re • re f - c.im • im f := by
  have hc : c • f = (c.re : ℂ) • f + (c.im : ℂ) • (Complex.I • f) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul]
  rw [hc, hadd, hofReal, hofReal, hI, smul_neg, sub_eq_add_neg]

private lemma abs_imPart_smul_helper {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℂ F] (re im : F → E)
    (hadd : ∀ x y : F, im (x + y) = im x + im y)
    (hofReal : ∀ (r : ℝ) (x : F), im ((r : ℂ) • x) = r • im x)
    (hI : ∀ x : F, im (Complex.I • x) = re x)
    (c : ℂ) (f : F) :
    im (c • f) = c.re • im f + c.im • re f := by
  have hc : c • f = (c.re : ℂ) • f + (c.im : ℂ) • (Complex.I • f) := by
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul]
  rw [hc, hadd, hofReal, hofReal, hI]

private lemma predual_rePart_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (c : ℂ) (f : Predual M) :
    Predual.rePart (c • f) = c.re • Predual.rePart f - c.im • Predual.imPart f :=
  abs_rePart_smul_helper Predual.rePart Predual.imPart Predual.rePart_add
    Predual.rePart_ofReal_smul Predual.rePart_I_smul c f

private lemma predual_imPart_smul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (c : ℂ) (f : Predual M) :
    Predual.imPart (c • f) = c.re • Predual.imPart f + c.im • Predual.rePart f :=
  abs_imPart_smul_helper Predual.rePart Predual.imPart Predual.imPart_add
    Predual.imPart_ofReal_smul Predual.imPart_I_smul c f

private lemma abs_complex_add_helper {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℂ F] (ι : E →ₗ[ℝ] F) (Q : E →ₗ[ℝ] E) (re im : F → E)
    (hre : ∀ x y : F, re (x + y) = re x + re y)
    (him : ∀ x y : F, im (x + y) = im x + im y) (f g : F) :
    ι (Q (re (f + g))) + Complex.I • ι (Q (im (f + g))) =
      (ι (Q (re f)) + Complex.I • ι (Q (im f))) +
        (ι (Q (re g)) + Complex.I • ι (Q (im g))) := by
  rw [hre, him, Q.map_add, Q.map_add, ι.map_add, ι.map_add, smul_add]
  abel

private lemma abs_complex_smul_helper {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
    (ι : E →ₗ[ℝ] F) (Q : E →ₗ[ℝ] E) (re im : F → E)
    (hre : ∀ (c : ℂ) (f : F), re (c • f) = c.re • re f - c.im • im f)
    (him : ∀ (c : ℂ) (f : F), im (c • f) = c.re • im f + c.im • re f)
    (c : ℂ) (f : F) :
    ι (Q (re (c • f))) + Complex.I • ι (Q (im (c • f))) =
      c • (ι (Q (re f)) + Complex.I • ι (Q (im f))) := by
  rw [hre c f, him c f, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
    map_sub, map_add, ι.map_smul, ι.map_smul, ι.map_smul, ι.map_smul,
    sub_eq_add_neg, smul_add, smul_comm Complex.I, smul_comm Complex.I]
  conv_rhs =>
    rw [← Complex.re_add_im c, add_smul, smul_add, smul_add, mul_smul, mul_smul,
      smul_comm Complex.I, smul_smul Complex.I Complex.I, Complex.I_mul_I]
  simp only [neg_one_smul, smul_neg, ← Complex.coe_algebraMap, algebraMap_smul]
  abel

private lemma abs_complex_coe_helper {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℂ F] (ι : E →ₗ[ℝ] F) (Q : E →ₗ[ℝ] E) (re im : F → E)
    {f : E} (hre : re (ι f) = f) (him : im (ι f) = 0) :
    ι (Q (re (ι f))) + Complex.I • ι (Q (im (ι f))) = ι (Q f) := by
  rw [hre, him, Q.map_zero, ι.map_zero, smul_zero, add_zero]

private lemma abs_complex_comp_helper {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℂ F]
    (ι : E →ₗ[ℝ] F) (re im : F → E)
    (P₁ P₂ : F →ₗ[ℂ] F) (Q₁ Q₂ : E →ₗ[ℝ] E)
    (hP₁_coe : ∀ g : E, P₁ (ι g) = ι (Q₁ g))
    (hP₂_app : ∀ f : F, P₂ f = ι (Q₂ (re f)) + Complex.I • ι (Q₂ (im f)))
    (f : F) :
    P₁ (P₂ f) = ι (Q₁ (Q₂ (re f))) + Complex.I • ι (Q₁ (Q₂ (im f))) := by
  rw [hP₂_app, P₁.map_add, P₁.map_smul, hP₁_coe, hP₁_coe]

private lemma abs_clm_eq_id_of_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ι : E →L[ℝ] F) (hinj : Function.Injective ι)
    (T_sa : E →L[ℝ] E) (T : F →L[ℝ] F)
    (hcomm : ∀ g : E, ι (T_sa g) = T (ι g))
    (hT : T = ContinuousLinearMap.id ℝ F) :
    T_sa = ContinuousLinearMap.id ℝ E :=
  ContinuousLinearMap.ext fun g ↦ hinj (by
    rw [hcomm, hT, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply])

private lemma abs_clm_eq_one_of_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ι : E →L[ℝ] F) (hinj : Function.Injective ι)
    (T_sa : E →L[ℝ] E) (T : F →L[ℂ] F)
    (hcomm : ∀ g : E, ι (T_sa g) = T (ι g))
    (hT : T = 1) :
    T_sa = 1 :=
  ContinuousLinearMap.ext fun g ↦ hinj (by
    rw [hcomm, hT, ContinuousLinearMap.one_def, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply])

private lemma abs_clm_eq_comp_of_comm {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
    (ι : E →L[ℝ] F) (hinj : Function.Injective ι)
    (T_ab T_a T_b : E →L[ℝ] E) (T12 T1 T2 : F →L[𝕜] F)
    (h12 : ∀ g : E, ι (T_ab g) = T12 (ι g))
    (h1 : ∀ g : E, ι (T_a g) = T1 (ι g))
    (h2 : ∀ g : E, ι (T_b g) = T2 (ι g))
    (hcomp : T12 = T1.comp T2) :
    T_ab = T_a.comp T_b :=
  ContinuousLinearMap.ext fun g ↦ hinj (by
    rw [h12, hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1, h2])

private lemma abs_clm_pow_coe_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ι : E →L[ℝ] F) (T_sa : E →L[ℝ] E) (T : F →L[ℂ] F)
    (hcomm : ∀ x : E, ι (T_sa x) = T (ι x)) (n : ℕ) (x : E) :
    ι ((T_sa ^ n) x) = (T ^ n) (ι x) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    simp only [ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  | succ k ih =>
    rw [pow_succ', pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hcomm, ih]

private lemma abs_finset_cesaro_split {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ι : E →L[ℝ] F) (s : Finset α) (c : ℝ)
    (A_sa : α → E →L[ℝ] E) (A : α → F →L[ℂ] F)
    (hcomm : ∀ j : α, ∀ g : E, ι (A_sa j g) = A j (ι g))
    {f : F} {g₁ g₂ : E} (hf : ι g₁ + Complex.I • ι g₂ = f) :
    ι (c • ∑ j ∈ s, A_sa j g₁) + Complex.I • ι (c • ∑ j ∈ s, A_sa j g₂) =
      c • ∑ j ∈ s, A j f := by
  rw [map_smul, map_smul, map_sum, map_sum]
  simp_rw [hcomm]
  rw [smul_comm Complex.I c, ← smul_add, Finset.smul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← map_smul, ← map_add, hf]

private lemma abs_cesaroAverage_I_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ) (x : X) :
    S.cesaroAverage t (Complex.I • x) = Complex.I • S.cesaroAverage t x := by
  rcases le_or_gt t 0 with ht | ht
  · rw [S.cesaroAverage_of_nonpos ht, S.cesaroAverage_of_nonpos ht]
  · rw [S.cesaroAverage_of_pos ht, S.cesaroAverage_of_pos ht]
    have hsmul : ∀ s : ℝ, S.realOperator s (Complex.I • x) = Complex.I • S.realOperator s x :=
      fun s ↦ hS.realOperator_map_smul s Complex.I x
    simp_rw [hsmul]
    rw [MeasureTheory.integral_smul, smul_comm]

private lemma abs_clm_cesaroAverage_comm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ι : E →L[ℝ] F)
    (S_E : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (S_F : TauCeti.Semigroups.StronglyContinuousSemigroup F)
    (hcomm : ∀ (t : ℝ≥0) (x : E), ι (S_E t x) = S_F t (ι x))
    (t : ℝ) (x : E) :
    ι (S_E.cesaroAverage t x) = S_F.cesaroAverage t (ι x) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [S_E.cesaroAverage_of_nonpos ht, S_F.cesaroAverage_of_nonpos ht]
  · rw [S_E.cesaroAverage_of_pos ht, S_F.cesaroAverage_of_pos ht, map_smul,
      ← ι.integral_comp_comm ((S_E.continuous_realOperator_apply x).integrableOn_Ioc)]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    rw [S_E.realOperator_def, S_F.realOperator_def, hcomm]

private lemma abs_semigroup_cesaroAverage_split {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (ι : E →L[ℝ] F)
    (S_E : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (S_F : TauCeti.Semigroups.StronglyContinuousSemigroup F)
    (hcomm : ∀ (s : ℝ≥0) (x : E), ι (S_E s x) = S_F s (ι x))
    (hS_cplx : S_F.IsComplexLinear)
    {f : F} {g₁ g₂ : E} (hf : ι g₁ + Complex.I • ι g₂ = f) (t : ℝ) :
    ι (S_E.cesaroAverage t g₁) + Complex.I • ι (S_E.cesaroAverage t g₂) =
      S_F.cesaroAverage t f := by
  rw [abs_clm_cesaroAverage_comm ι S_E S_F hcomm,
    abs_clm_cesaroAverage_comm ι S_E S_F hcomm,
    ← abs_cesaroAverage_I_smul S_F hS_cplx, ← S_F.cesaroAverage_add, hf]

private lemma abs_group_symm_cesaro_split {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (ι : E →L[ℝ] F)
    (U_E : TauCeti.Semigroups.StronglyContinuousGroup E)
    (U_F : TauCeti.Semigroups.StronglyContinuousGroup F)
    (hcomm : ∀ (s : ℝ) (x : E), ι (U_E s x) = U_F s (ι x))
    (hU_I : ∀ (s : ℝ) (y : F), U_F s (Complex.I • y) = Complex.I • U_F s y)
    {f : F} {g₁ g₂ : E} (hf : ι g₁ + Complex.I • ι g₂ = f) (t : ℝ) :
    ι ((2 * t)⁻¹ • ∫ s in (-t)..t, U_E s g₁) +
        Complex.I • ι ((2 * t)⁻¹ • ∫ s in (-t)..t, U_E s g₂) =
      (2 * t)⁻¹ • ∫ s in (-t)..t, U_F s f := by
  let mulI : F →L[ℝ] F :=
    (Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ U_E s g₁) volume (-t) t :=
    (U_E.continuous_orbit g₁).intervalIntegrable (-t) t
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ U_E s g₂) volume (-t) t :=
    (U_E.continuous_orbit g₂).intervalIntegrable (-t) t
  have hcomm1 := ι.intervalIntegral_comp_comm hint1
  have hcomm2 := (mulI.comp ι).intervalIntegral_comp_comm hint2
  have hint_re : IntervalIntegrable (fun s : ℝ ↦ ι (U_E s g₁)) volume (-t) t :=
    (ι.continuous.comp (U_E.continuous_orbit g₁)).intervalIntegrable (-t) t
  have hint_im : IntervalIntegrable (fun s : ℝ ↦ (mulI.comp ι) (U_E s g₂)) volume (-t) t :=
    ((mulI.comp ι).continuous.comp (U_E.continuous_orbit g₂)).intervalIntegrable (-t) t
  have hadd_int := intervalIntegral.integral_add hint_re hint_im
  have hmulI : ∀ y : F, mulI y = Complex.I • y := fun _ ↦ rfl
  have hpt : (fun s : ℝ ↦ ι (U_E s g₁) + (mulI.comp ι) (U_E s g₂)) =
      fun s : ℝ ↦ U_F s f := by
    ext s
    rw [ContinuousLinearMap.comp_apply, hmulI, hcomm, hcomm, ← hU_I, ← (U_F s).map_add, hf]
  rw [hpt] at hadd_int
  have hcomm2' : Complex.I • ι (∫ s in (-t)..t, U_E s g₂) =
      ∫ s in (-t)..t, (mulI.comp ι) (U_E s g₂) := by
    change (mulI.comp ι) (∫ s in (-t)..t, U_E s g₂) = _
    exact hcomm2.symm
  rw [map_smul, map_smul, smul_comm Complex.I (2 * t)⁻¹, ← smul_add, ← hcomm1, hcomm2',
    ← hadd_int]

private lemma abs_tendsto_add_I_smul {α E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ι : E →L[ℝ] F) {a b : α → E} {l : Filter α} {p q : E} {target : F}
    (htarget : ι p + Complex.I • ι q = target)
    (ha : Tendsto a l (𝓝 p)) (hb : Tendsto b l (𝓝 q)) :
    Tendsto (fun n ↦ ι (a n) + Complex.I • ι (b n)) l (𝓝 target) := by
  rw [← htarget]
  exact (ι.continuous.continuousAt.tendsto.comp ha).add
    ((continuous_const_smul Complex.I).continuousAt.tendsto.comp
      (ι.continuous.continuousAt.tendsto.comp hb))

private lemma abs_group_comm_left {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℂ F]
    (ι : E →ₗ[ℝ] F) (U_t : F →ₗ[ℝ] F) (U_sa_t : E →ₗ[ℝ] E) (P_sa : E →ₗ[ℝ] E)
    (hU_I : ∀ y : F, U_t (Complex.I • y) = Complex.I • U_t y)
    (hcomm : ∀ g : E, U_t (ι g) = ι (U_sa_t g))
    (hUP : ∀ g : E, U_sa_t (P_sa g) = P_sa g)
    (g₁ g₂ : E) :
    U_t (ι (P_sa g₁) + Complex.I • ι (P_sa g₂)) = ι (P_sa g₁) + Complex.I • ι (P_sa g₂) := by
  rw [U_t.map_add, hU_I, hcomm, hcomm, hUP, hUP]

private lemma abs_group_comm_right {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℂ F]
    (ι : E →ₗ[ℝ] F) (U_t : F →ₗ[ℝ] F) (U_sa_t : E →ₗ[ℝ] E)
    (P : F →ₗ[ℂ] F) (P_sa : E →ₗ[ℝ] E)
    (hU_I : ∀ y : F, U_t (Complex.I • y) = Complex.I • U_t y)
    (hcomm : ∀ g : E, U_t (ι g) = ι (U_sa_t g))
    (hP_coe : ∀ g : E, P (ι g) = ι (P_sa g))
    (hUP : ∀ g : E, P_sa (U_sa_t g) = P_sa g)
    {f : F} {g₁ g₂ : E} (hf : ι g₁ + Complex.I • ι g₂ = f) :
    P (U_t f) = ι (P_sa g₁) + Complex.I • ι (P_sa g₂) := by
  rw [← hf, U_t.map_add, hU_I, hcomm, hcomm, P.map_add, P.map_smul, hP_coe, hP_coe, hUP, hUP]

private lemma abs_int_predual_ergodic {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ι : E →L[ℝ] F) (re im : F → E)
    (hsplit : ∀ f : F, ι (re f) + Complex.I • ι (im f) = f)
    (ext : (E →L[ℝ] E) → (F →L[ℂ] F))
    (hext_app : ∀ Q f, ext Q f = ι (Q (re f)) + Complex.I • ι (Q (im f)))
    (hext_comp : ∀ Q₁ Q₂, (ext Q₁).comp (ext Q₂) = ext (Q₁.comp Q₂))
    (T : ℤ → F →L[ℂ] F) (T_sa : ℤ → E →L[ℝ] E)
    (hcomm : ∀ k : ℤ, ∀ g : E, ι (T_sa k g) = T k (ι g))
    (P_sa : E →L[ℝ] E) (hPP : P_sa.comp P_sa = P_sa)
    (hTP_sa : ∀ k : ℤ, (T_sa k).comp P_sa = P_sa ∧ P_sa.comp (T_sa k) = P_sa)
    (hconv : ∀ g : E,
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T_sa (j : ℤ) g)
        atTop (𝓝 (P_sa g)) ∧
      Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T_sa (-(j : ℤ)) g)
        atTop (𝓝 (P_sa g)) ∧
      Tendsto (fun n : ℕ ↦
          ((2 * (n : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T_sa j g)
        atTop (𝓝 (P_sa g))) :
    ∃ P : F →L[ℂ] F,
      P.comp P = P ∧
      (∀ k : ℤ, (T k).comp P = P ∧ P.comp (T k) = P) ∧
      ∀ f : F,
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (j : ℤ) f)
          atTop (𝓝 (P f)) ∧
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (-(j : ℤ)) f)
          atTop (𝓝 (P f)) ∧
        Tendsto (fun n : ℕ ↦
            ((2 * (n : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j f)
          atTop (𝓝 (P f)) := by
  have hT_eq : ∀ k : ℤ, ext (T_sa k) = T k := fun k ↦
    ContinuousLinearMap.ext fun f ↦ by
      rw [hext_app, hcomm, hcomm, ← map_smul, ← map_add, hsplit f]
  refine ⟨ext P_sa, by rw [hext_comp, hPP], fun k ↦ ?_, fun f ↦ ?_⟩
  · rw [← hT_eq k, hext_comp, hext_comp, (hTP_sa k).1, (hTP_sa k).2]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h_fwd_re, h_bwd_re, h_symm_re⟩ := hconv (re f)
    obtain ⟨h_fwd_im, h_bwd_im, h_symm_im⟩ := hconv (im f)
    have h_fwd : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (j : ℤ) f)
        atTop (𝓝 (ext P_sa f)) := by
      have hsum := abs_tendsto_add_I_smul ι (hext_app P_sa f).symm h_fwd_re h_fwd_im
      refine hsum.congr fun n ↦ ?_
      exact abs_finset_cesaro_split ι (Finset.range n) (n : ℝ)⁻¹
        (fun j : ℕ ↦ T_sa (j : ℤ)) (fun j : ℕ ↦ T (j : ℤ))
        (fun j g ↦ hcomm (j : ℤ) g) (hsplit f)
    have h_bwd : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (-(j : ℤ)) f)
        atTop (𝓝 (ext P_sa f)) := by
      have hsum := abs_tendsto_add_I_smul ι (hext_app P_sa f).symm h_bwd_re h_bwd_im
      refine hsum.congr fun n ↦ ?_
      exact abs_finset_cesaro_split ι (Finset.range n) (n : ℝ)⁻¹
        (fun j : ℕ ↦ T_sa (-(j : ℤ))) (fun j : ℕ ↦ T (-(j : ℤ)))
        (fun j g ↦ hcomm (-(j : ℤ)) g) (hsplit f)
    have h_symm : Tendsto (fun n : ℕ ↦
          ((2 * (n : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j f)
        atTop (𝓝 (ext P_sa f)) := by
      have hsum := abs_tendsto_add_I_smul ι (hext_app P_sa f).symm h_symm_re h_symm_im
      refine hsum.congr fun n ↦ ?_
      exact abs_finset_cesaro_split ι (Finset.Icc (-(n : ℤ)) (n : ℤ)) (2 * (n : ℝ) + 1)⁻¹
        T_sa T hcomm (hsplit f)
    exact ⟨h_fwd, h_bwd, h_symm⟩

private lemma abs_semigroup_predual_ergodic {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (ι : E →L[ℝ] F) (re im : F → E)
    (hsplit : ∀ f : F, ι (re f) + Complex.I • ι (im f) = f)
    (ext : (E →L[ℝ] E) → (F →L[ℂ] F))
    (hext_app : ∀ Q f, ext Q f = ι (Q (re f)) + Complex.I • ι (Q (im f)))
    (hext_comp : ∀ Q₁ Q₂, (ext Q₁).comp (ext Q₂) = ext (Q₁.comp Q₂))
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup F) (hS_cplx : S.IsComplexLinear)
    (S_sa : TauCeti.Semigroups.StronglyContinuousSemigroup E)
    (hcomm : ∀ (t : ℝ≥0) (g : E), ι (S_sa t g) = S t (ι g))
    (P_sa : E →L[ℝ] E) (hPP : P_sa.comp P_sa = P_sa)
    (hSP_sa : ∀ t : ℝ≥0, (S_sa t).comp P_sa = P_sa ∧ P_sa.comp (S_sa t) = P_sa)
    (hconv : ∀ g : E, Tendsto (fun t : ℝ ↦ S_sa.cesaroAverage t g) atTop (𝓝 (P_sa g))) :
    ∃ P : F →L[ℂ] F,
      P.comp P = P ∧
      (∀ t : ℝ≥0,
        (S.complexLinearOperator hS_cplx t).comp P = P ∧
        P.comp (S.complexLinearOperator hS_cplx t) = P) ∧
      ∀ f : F, Tendsto (fun t : ℝ ↦ S.cesaroAverage t f) atTop (𝓝 (P f)) := by
  have hS_eq : ∀ t : ℝ≥0, ext (S_sa t) = S.complexLinearOperator hS_cplx t := fun t ↦
    ContinuousLinearMap.ext fun f ↦ by
      rw [hext_app, hcomm, hcomm, ← S.complexLinearOperator_apply hS_cplx t (ι (re f)),
        ← S.complexLinearOperator_apply hS_cplx t (ι (im f)),
        ← map_smul, ← map_add, hsplit f]
  refine ⟨ext P_sa, by rw [hext_comp, hPP], fun t ↦ ?_, fun f ↦ ?_⟩
  · rw [← hS_eq t, hext_comp, hext_comp, (hSP_sa t).1, (hSP_sa t).2]
    exact ⟨rfl, rfl⟩
  · have hsum := abs_tendsto_add_I_smul ι (hext_app P_sa f).symm (hconv (re f)) (hconv (im f))
    refine hsum.congr fun t ↦ ?_
    exact abs_semigroup_cesaroAverage_split ι S_sa S hcomm hS_cplx (hsplit f) t

private lemma abs_group_predual_ergodic {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (ι : E →L[ℝ] F) (re im : F → E)
    (hsplit : ∀ f : F, ι (re f) + Complex.I • ι (im f) = f)
    (ext : (E →L[ℝ] E) → (F →L[ℂ] F))
    (hext_app : ∀ Q f, ext Q f = ι (Q (re f)) + Complex.I • ι (Q (im f)))
    (hext_coe : ∀ Q g, ext Q (ι g) = ι (Q g))
    (hext_comp : ∀ Q₁ Q₂, (ext Q₁).comp (ext Q₂) = ext (Q₁.comp Q₂))
    (U : TauCeti.Semigroups.StronglyContinuousGroup F)
    (hU_cplx : ∀ (t : ℝ) (z : ℂ) (f : F), U t (z • f) = z • U t f)
    (U_sa : TauCeti.Semigroups.StronglyContinuousGroup E)
    (hcomm : ∀ (t : ℝ) (g : E), ι (U_sa t g) = U t (ι g))
    (P_sa : E →L[ℝ] E) (hPP : P_sa.comp P_sa = P_sa)
    (hUP_sa : ∀ t : ℝ, (U_sa t).comp P_sa = P_sa ∧ P_sa.comp (U_sa t) = P_sa)
    (hconv : ∀ g : E,
      Tendsto (fun t : ℝ ↦ U_sa.toSemigroup.cesaroAverage t g) atTop (𝓝 (P_sa g)) ∧
      Tendsto (fun t : ℝ ↦ U_sa.reflect.toSemigroup.cesaroAverage t g) atTop (𝓝 (P_sa g)) ∧
      Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ • ∫ s in (-t)..t, U_sa s g) atTop (𝓝 (P_sa g))) :
    ∃ P : F →L[ℂ] F,
      P.comp P = P ∧
      (∀ t : ℝ,
        (U t).comp (P.restrictScalars ℝ) = P.restrictScalars ℝ ∧
        (P.restrictScalars ℝ).comp (U t) = P.restrictScalars ℝ) ∧
      ∀ f : F,
        Tendsto (fun t : ℝ ↦ U.toSemigroup.cesaroAverage t f) atTop (𝓝 (P f)) ∧
        Tendsto (fun t : ℝ ↦ U.reflect.toSemigroup.cesaroAverage t f) atTop (𝓝 (P f)) ∧
        Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ • ∫ s in (-t)..t, U s f) atTop (𝓝 (P f)) := by
  let P := ext P_sa
  refine ⟨P, by rw [hext_comp, hPP], fun t ↦ ?_, fun f ↦ ?_⟩
  · constructor
    · refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        hext_app P_sa f]
      exact abs_group_comm_left ι.toLinearMap (U t).toLinearMap (U_sa t).toLinearMap
        P_sa.toLinearMap (fun y ↦ hU_cplx t Complex.I y) (fun g ↦ (hcomm t g).symm)
        (fun g ↦ DFunLike.congr_fun (hUP_sa t).1 g) (re f) (im f)
    · refine ContinuousLinearMap.ext fun f ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        hext_app P_sa f]
      exact abs_group_comm_right ι.toLinearMap (U t).toLinearMap (U_sa t).toLinearMap
        P.toLinearMap P_sa.toLinearMap (fun y ↦ hU_cplx t Complex.I y)
        (fun g ↦ (hcomm t g).symm) (fun g ↦ hext_coe P_sa g)
        (fun g ↦ DFunLike.congr_fun (hUP_sa t).2 g) (hsplit f)
  · obtain ⟨h_fwd_re, h_bwd_re, h_symm_re⟩ := hconv (re f)
    obtain ⟨h_fwd_im, h_bwd_im, h_symm_im⟩ := hconv (im f)
    have hto_cplx : U.toSemigroup.IsComplexLinear :=
      (TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t z g ↦ by
        rw [U.toSemigroup_apply]; exact hU_cplx (t : ℝ) z g
    have href_cplx : U.reflect.toSemigroup.IsComplexLinear :=
      (TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t z g ↦ by
        rw [U.reflect.toSemigroup_apply, U.reflect_apply]; exact hU_cplx (-(t : ℝ)) z g
    have hto_comm : ∀ (s : ℝ≥0) (g : E), ι (U_sa.toSemigroup s g) = U.toSemigroup s (ι g) :=
      fun s g ↦ by rw [U_sa.toSemigroup_apply, U.toSemigroup_apply]; exact hcomm (s : ℝ) g
    have href_comm : ∀ (s : ℝ≥0) (g : E),
        ι (U_sa.reflect.toSemigroup s g) = U.reflect.toSemigroup s (ι g) := fun s g ↦ by
      rw [U_sa.reflect.toSemigroup_apply, U_sa.reflect_apply,
        U.reflect.toSemigroup_apply, U.reflect_apply]
      exact hcomm (-(s : ℝ)) g
    have h_fwd : Tendsto (fun t : ℝ ↦ U.toSemigroup.cesaroAverage t f) atTop (𝓝 (P f)) := by
      have hsum := abs_tendsto_add_I_smul ι (hext_app P_sa f).symm h_fwd_re h_fwd_im
      refine hsum.congr fun t ↦ ?_
      exact abs_semigroup_cesaroAverage_split ι U_sa.toSemigroup U.toSemigroup hto_comm hto_cplx
        (hsplit f) t
    have h_bwd :
        Tendsto (fun t : ℝ ↦ U.reflect.toSemigroup.cesaroAverage t f) atTop (𝓝 (P f)) := by
      have hsum := abs_tendsto_add_I_smul ι (hext_app P_sa f).symm h_bwd_re h_bwd_im
      refine hsum.congr fun t ↦ ?_
      exact abs_semigroup_cesaroAverage_split ι U_sa.reflect.toSemigroup U.reflect.toSemigroup
        href_comm href_cplx (hsplit f) t
    have h_symm : Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ • ∫ s in (-t)..t, U s f) atTop (𝓝 (P f)) := by
      have hsum := abs_tendsto_add_I_smul ι (hext_app P_sa f).symm h_symm_re h_symm_im
      refine hsum.congr fun t ↦ ?_
      exact abs_group_symm_cesaro_split ι U_sa U hcomm (fun s y ↦ hU_cplx s Complex.I y)
        (hsplit f) t
    exact ⟨h_fwd, h_bwd, h_symm⟩

end Helpers

/-! ### Part B: Restriction, Complex Extension, and Mean Ergodicity on `Predual M` -/

section ComplexPredualMaps

/-- Restrict a real-linear continuous operator on `Predual M` that preserves
`M.selfAdjointPredualSubmodule` to a real continuous linear operator on `SelfAdjointPredual M`. -/
@[nolint defsWithUnderscore]
noncomputable def restrictSelfAdjointRealCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (T : Predual M →L[ℝ] Predual M)
    (hT : ∀ f : SelfAdjointPredual M, T (f : Predual M) ∈ M.selfAdjointPredualSubmodule) :
    SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨T (f : Predual M), hT f⟩
      map_add' := fun f g ↦ SelfAdjointPredual.ext (T.map_add (f : Predual M) (g : Predual M))
      map_smul' := fun r f ↦ SelfAdjointPredual.ext (T.map_smul r (f : Predual M)) }
    ‖T‖
    fun f ↦ T.le_opNorm (f : Predual M)

theorem restrictSelfAdjointRealCLM_def
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (T : Predual M →L[ℝ] Predual M)
    (hT : ∀ f : SelfAdjointPredual M, T (f : Predual M) ∈ M.selfAdjointPredualSubmodule) :
    restrictSelfAdjointRealCLM T hT =
      LinearMap.mkContinuous
        { toFun := fun f : SelfAdjointPredual M ↦ ⟨T (f : Predual M), hT f⟩
          map_add' := fun f g ↦ SelfAdjointPredual.ext (T.map_add (f : Predual M) (g : Predual M))
          map_smul' := fun r f ↦ SelfAdjointPredual.ext (T.map_smul r (f : Predual M)) }
        ‖T‖
        fun f ↦ T.le_opNorm (f : Predual M) := (rfl)

@[simp]
theorem restrictSelfAdjointRealCLM_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (T : Predual M →L[ℝ] Predual M)
    (hT : ∀ f : SelfAdjointPredual M, T (f : Predual M) ∈ M.selfAdjointPredualSubmodule)
    (f : SelfAdjointPredual M) :
    (restrictSelfAdjointRealCLM T hT f : Predual M) = T (f : Predual M) := (rfl)

/-- Restrict a complex-linear continuous operator on `Predual M` that preserves
`M.selfAdjointPredualSubmodule` to a real continuous linear operator on `SelfAdjointPredual M`. -/
@[nolint defsWithUnderscore]
noncomputable def restrictSelfAdjointCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (T : Predual M →L[ℂ] Predual M)
    (hT : ∀ f : SelfAdjointPredual M, T (f : Predual M) ∈ M.selfAdjointPredualSubmodule) :
    SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M :=
  restrictSelfAdjointRealCLM (T.restrictScalars ℝ) hT

theorem restrictSelfAdjointCLM_def
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (T : Predual M →L[ℂ] Predual M)
    (hT : ∀ f : SelfAdjointPredual M, T (f : Predual M) ∈ M.selfAdjointPredualSubmodule) :
    restrictSelfAdjointCLM T hT = restrictSelfAdjointRealCLM (T.restrictScalars ℝ) hT := (rfl)

@[simp]
theorem restrictSelfAdjointCLM_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (T : Predual M →L[ℂ] Predual M)
    (hT : ∀ f : SelfAdjointPredual M, T (f : Predual M) ∈ M.selfAdjointPredualSubmodule)
    (f : SelfAdjointPredual M) :
    (restrictSelfAdjointCLM T hT f : Predual M) = T (f : Predual M) := (rfl)

private noncomputable def extendComplexFromSelfAdjointLin
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (Q : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
    Predual M →ₗ[ℂ] Predual M where
  toFun f := (Q (Predual.rePart f) : Predual M) + Complex.I • (Q (Predual.imPart f) : Predual M)
  map_add' f g :=
    abs_complex_add_helper (SelfAdjointPredual.toPredualCLM M).toLinearMap Q.toLinearMap
      Predual.rePart Predual.imPart Predual.rePart_add Predual.imPart_add f g
  map_smul' c f :=
    abs_complex_smul_helper (SelfAdjointPredual.toPredualCLM M).toLinearMap Q.toLinearMap
      Predual.rePart Predual.imPart predual_rePart_smul predual_imPart_smul c f

/-- Extend a bounded real-linear operator `Q` on `SelfAdjointPredual M` to a bounded
complex-linear operator on `Predual M` via the Cartesian decomposition
`f ↦ Q (rePart f) + i • Q (imPart f)`. -/
@[nolint defsWithUnderscore]
noncomputable def extendComplexFromSelfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (Q : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
    Predual M →L[ℂ] Predual M :=
  (extendComplexFromSelfAdjointLin Q).mkContinuous (2 * ‖Q‖) fun f ↦ by
    change ‖(Q (Predual.rePart f) : Predual M) +
        Complex.I • (Q (Predual.imPart f) : Predual M)‖ ≤ (2 * ‖Q‖) * ‖f‖
    have h1 : ‖(Q (Predual.rePart f) : Predual M)‖ ≤ ‖Q‖ * ‖f‖ := by
      calc ‖(Q (Predual.rePart f) : Predual M)‖ = ‖Q (Predual.rePart f)‖ := rfl
        _ ≤ ‖Q‖ * ‖Predual.rePart f‖ := Q.le_opNorm _
        _ ≤ ‖Q‖ * ‖f‖ := mul_le_mul_of_nonneg_left (Predual.norm_rePart_le f) (norm_nonneg Q)
    have h2 : ‖Complex.I • (Q (Predual.imPart f) : Predual M)‖ ≤ ‖Q‖ * ‖f‖ := by
      calc ‖Complex.I • (Q (Predual.imPart f) : Predual M)‖
          = ‖Complex.I‖ * ‖(Q (Predual.imPart f) : Predual M)‖ := norm_smul _ _
        _ = ‖Q (Predual.imPart f)‖ := by rw [Complex.norm_I, one_mul]; rfl
        _ ≤ ‖Q‖ * ‖Predual.imPart f‖ := Q.le_opNorm _
        _ ≤ ‖Q‖ * ‖f‖ := mul_le_mul_of_nonneg_left (Predual.norm_imPart_le f) (norm_nonneg Q)
    calc ‖(Q (Predual.rePart f) : Predual M) +
          Complex.I • (Q (Predual.imPart f) : Predual M)‖
        ≤ ‖(Q (Predual.rePart f) : Predual M)‖ +
            ‖Complex.I • (Q (Predual.imPart f) : Predual M)‖ := norm_add_le _ _
      _ ≤ ‖Q‖ * ‖f‖ + ‖Q‖ * ‖f‖ := add_le_add h1 h2
      _ = (2 * ‖Q‖) * ‖f‖ := by ring

@[simp]
theorem extendComplexFromSelfAdjoint_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (Q : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) (f : Predual M) :
    extendComplexFromSelfAdjoint Q f =
      (Q (Predual.rePart f) : Predual M) + Complex.I • (Q (Predual.imPart f) : Predual M) :=
  (rfl)

theorem extendComplexFromSelfAdjoint_coe
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (Q : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) (f : SelfAdjointPredual M) :
    extendComplexFromSelfAdjoint Q (f : Predual M) = (Q f : Predual M) :=
  abs_complex_coe_helper (SelfAdjointPredual.toPredualCLM M).toLinearMap Q.toLinearMap
    Predual.rePart Predual.imPart (Predual.rePart_coe f) (Predual.imPart_coe f)

theorem extendComplexFromSelfAdjoint_comp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (Q₁ Q₂ : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
    (extendComplexFromSelfAdjoint Q₁).comp (extendComplexFromSelfAdjoint Q₂) =
      extendComplexFromSelfAdjoint (Q₁.comp Q₂) :=
  ContinuousLinearMap.ext fun f ↦
    abs_complex_comp_helper (SelfAdjointPredual.toPredualCLM M).toLinearMap
      Predual.rePart Predual.imPart
      (extendComplexFromSelfAdjoint Q₁).toLinearMap (extendComplexFromSelfAdjoint Q₂).toLinearMap
      Q₁.toLinearMap Q₂.toLinearMap (fun g ↦ extendComplexFromSelfAdjoint_coe Q₁ g)
      (fun x ↦ extendComplexFromSelfAdjoint_apply Q₂ x) f

theorem extendComplexFromSelfAdjoint_restrictSelfAdjointCLM
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (T : Predual M →L[ℂ] Predual M)
    (hT : ∀ f : SelfAdjointPredual M, T (f : Predual M) ∈ M.selfAdjointPredualSubmodule) :
    extendComplexFromSelfAdjoint (restrictSelfAdjointCLM T hT) = T := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  rw [extendComplexFromSelfAdjoint_apply, restrictSelfAdjointCLM_apply,
    restrictSelfAdjointCLM_apply, ← map_smul, ← map_add, Predual.rePart_add_I_smul_imPart]

/-- Restrict a `C₀`-semigroup on `Predual M` preserving `M.selfAdjointPredualSubmodule` to a
`C₀`-semigroup on `SelfAdjointPredual M`. -/
@[nolint defsWithUnderscore]
noncomputable def restrictSelfAdjointSemigroup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Predual M))
    (hS : ∀ t : ℝ≥0, ∀ f : SelfAdjointPredual M,
      S t (f : Predual M) ∈ M.selfAdjointPredualSubmodule) :
    TauCeti.Semigroups.StronglyContinuousSemigroup (SelfAdjointPredual M) where
  toFun t := restrictSelfAdjointRealCLM (S t) (hS t)
  map_zero' :=
    abs_clm_eq_id_of_comm (SelfAdjointPredual.toPredualCLM M) SelfAdjointPredual.toPredual_injective
      (restrictSelfAdjointRealCLM (S 0) (hS 0)) (S 0)
      (fun g ↦ restrictSelfAdjointRealCLM_apply (S 0) (hS 0) g) S.map_zero
  map_add' s t :=
    abs_clm_eq_comp_of_comm (SelfAdjointPredual.toPredualCLM M)
      SelfAdjointPredual.toPredual_injective
      (restrictSelfAdjointRealCLM (S (s + t)) (hS (s + t)))
      (restrictSelfAdjointRealCLM (S s) (hS s)) (restrictSelfAdjointRealCLM (S t) (hS t))
      (S (s + t)) (S s) (S t)
      (fun g ↦ restrictSelfAdjointRealCLM_apply (S (s + t)) (hS (s + t)) g)
      (fun g ↦ restrictSelfAdjointRealCLM_apply (S s) (hS s) g)
      (fun g ↦ restrictSelfAdjointRealCLM_apply (S t) (hS t) g)
      (S.map_add s t)
  continuousAt_zero' f := by
    rw [(SelfAdjointPredual.isInducing_toPredual M).continuousAt_iff]
    exact S.continuousAt_zero (f : Predual M)

@[simp]
theorem restrictSelfAdjointSemigroup_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Predual M))
    (hS : ∀ t : ℝ≥0, ∀ f : SelfAdjointPredual M,
      S t (f : Predual M) ∈ M.selfAdjointPredualSubmodule)
    (t : ℝ≥0) (f : SelfAdjointPredual M) :
    (restrictSelfAdjointSemigroup S hS t f : Predual M) = S t (f : Predual M) := (rfl)

/-- Restrict a `C₀`-group on `Predual M` preserving `M.selfAdjointPredualSubmodule` to a
`C₀`-group on `SelfAdjointPredual M`. -/
@[nolint defsWithUnderscore]
noncomputable def restrictSelfAdjointGroup
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (U : TauCeti.Semigroups.StronglyContinuousGroup (Predual M))
    (hU : ∀ t : ℝ, ∀ f : SelfAdjointPredual M,
      U t (f : Predual M) ∈ M.selfAdjointPredualSubmodule) :
    TauCeti.Semigroups.StronglyContinuousGroup (SelfAdjointPredual M) where
  toFun t := restrictSelfAdjointRealCLM (U t) (hU t)
  map_zero' :=
    abs_clm_eq_id_of_comm (SelfAdjointPredual.toPredualCLM M) SelfAdjointPredual.toPredual_injective
      (restrictSelfAdjointRealCLM (U 0) (hU 0)) (U 0)
      (fun g ↦ restrictSelfAdjointRealCLM_apply (U 0) (hU 0) g) U.map_zero
  map_add' s t :=
    abs_clm_eq_comp_of_comm (SelfAdjointPredual.toPredualCLM M)
      SelfAdjointPredual.toPredual_injective
      (restrictSelfAdjointRealCLM (U (s + t)) (hU (s + t)))
      (restrictSelfAdjointRealCLM (U s) (hU s)) (restrictSelfAdjointRealCLM (U t) (hU t))
      (U (s + t)) (U s) (U t)
      (fun g ↦ restrictSelfAdjointRealCLM_apply (U (s + t)) (hU (s + t)) g)
      (fun g ↦ restrictSelfAdjointRealCLM_apply (U s) (hU s) g)
      (fun g ↦ restrictSelfAdjointRealCLM_apply (U t) (hU t) g)
      (U.map_add s t)
  continuousAt_zero' f := by
    rw [(SelfAdjointPredual.isInducing_toPredual M).continuousAt_iff]
    exact U.continuousAt_zero' (f : Predual M)

@[simp]
theorem restrictSelfAdjointGroup_apply
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (U : TauCeti.Semigroups.StronglyContinuousGroup (Predual M))
    (hU : ∀ t : ℝ, ∀ f : SelfAdjointPredual M,
      U t (f : Predual M) ∈ M.selfAdjointPredualSubmodule)
    (t : ℝ) (f : SelfAdjointPredual M) :
    (restrictSelfAdjointGroup U hU t f : Predual M) = U t (f : Predual M) := (rfl)

end ComplexPredualMaps

/-! ### Part B (Continued): Mean Ergodicity on `Predual M` -/

section ComplexPredualMeanErgodic

/-- Discrete-time (`J = ℕ`) mean ergodicity on `Predual M` for a self-adjoint-preserving
complex-linear operator whose restriction to `SelfAdjointPredual M` has collectively almost order
bounded powers. -/
theorem tendsto_cesaro_predual_of_isCollAlmostOrderBounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    {T : Predual M →L[ℂ] Predual M}
    (hT_sa : ∀ f : SelfAdjointPredual M, T (f : Predual M) ∈ M.selfAdjointPredualSubmodule)
    (haob : IsCollAlmostOrderBounded
      (Set.range fun n : ℕ ↦
        (((restrictSelfAdjointCLM T hT_sa) ^ n : SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
          SelfAdjointPredual M →ₗ[ℝ] SelfAdjointPredual M))) :
    ∃ P : Predual M →L[ℂ] Predual M,
      P.comp P = P ∧
      T.comp P = P ∧
      P.comp T = P ∧
      ∀ f : Predual M,
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (T ^ j) f)
          atTop (𝓝 (P f)) := by
  let T_sa := restrictSelfAdjointCLM T hT_sa
  obtain ⟨P_sa, hPP, hTP, hPT, hconv⟩ :=
    tendsto_cesaro_selfAdjointPredual_of_isCollAlmostOrderBounded haob
  let ι := SelfAdjointPredual.toPredualCLM M
  refine ⟨extendComplexFromSelfAdjoint P_sa, ?_, ?_, ?_, fun f ↦ ?_⟩
  · rw [extendComplexFromSelfAdjoint_comp, hPP]
  · rw [← extendComplexFromSelfAdjoint_restrictSelfAdjointCLM T hT_sa,
      extendComplexFromSelfAdjoint_comp, hTP]
  · rw [← extendComplexFromSelfAdjoint_restrictSelfAdjointCLM T hT_sa,
      extendComplexFromSelfAdjoint_comp, hPT]
  · have hsum := abs_tendsto_add_I_smul ι (extendComplexFromSelfAdjoint_apply P_sa f).symm
      (hconv (Predual.rePart f)) (hconv (Predual.imPart f))
    refine hsum.congr fun n ↦ ?_
    exact abs_finset_cesaro_split ι (Finset.range n) (n : ℝ)⁻¹
      (fun j ↦ T_sa ^ j) (fun j ↦ T ^ j)
      (fun j g ↦ abs_clm_pow_coe_eq ι T_sa T
        (fun x ↦ restrictSelfAdjointCLM_apply T hT_sa x) j g)
      (Predual.rePart_add_I_smul_imPart f)

/-- Discrete-time (`J = ℤ`) mean ergodicity on `Predual M`: forward, backward, and two-sided
symmetric Cesàro averages converge strongly to an ergodic projection whenever the restricted
operators on `SelfAdjointPredual M` are collectively almost order bounded. -/
theorem tendsto_cesaro_int_predual_of_isCollAlmostOrderBounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    {T : ℤ → Predual M →L[ℂ] Predual M} (hT0 : T 0 = 1)
    (hTadd : ∀ m n : ℤ, T (m + n) = (T m).comp (T n))
    (hT_sa : ∀ k : ℤ, ∀ f : SelfAdjointPredual M,
      T k (f : Predual M) ∈ M.selfAdjointPredualSubmodule)
    (haob : IsCollAlmostOrderBounded
      (Set.range fun k : ℤ ↦
        ((restrictSelfAdjointCLM (T k) (hT_sa k) :
            SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
          SelfAdjointPredual M →ₗ[ℝ] SelfAdjointPredual M))) :
    ∃ P : Predual M →L[ℂ] Predual M,
      P.comp P = P ∧
      (∀ k : ℤ, (T k).comp P = P ∧ P.comp (T k) = P) ∧
      ∀ f : Predual M,
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (j : ℤ) f)
          atTop (𝓝 (P f)) ∧
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, T (-(j : ℤ)) f)
          atTop (𝓝 (P f)) ∧
        Tendsto
          (fun n : ℕ ↦
            ((2 * (n : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.Icc (-(n : ℤ)) (n : ℤ), T j f)
          atTop (𝓝 (P f)) := by
  let T_sa : ℤ → SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M :=
    fun k ↦ restrictSelfAdjointCLM (T k) (hT_sa k)
  let ι := SelfAdjointPredual.toPredualCLM M
  have hT_sa_0 : T_sa 0 = 1 :=
    abs_clm_eq_one_of_comm ι SelfAdjointPredual.toPredual_injective (T_sa 0) (T 0)
      (fun g ↦ restrictSelfAdjointCLM_apply (T 0) (hT_sa 0) g) hT0
  have hT_sa_add : ∀ m n : ℤ, T_sa (m + n) = (T_sa m).comp (T_sa n) := fun m n ↦
    abs_clm_eq_comp_of_comm ι SelfAdjointPredual.toPredual_injective (T_sa (m + n)) (T_sa m)
      (T_sa n) (T (m + n)) (T m) (T n)
      (fun g ↦ restrictSelfAdjointCLM_apply (T (m + n)) (hT_sa (m + n)) g)
      (fun g ↦ restrictSelfAdjointCLM_apply (T m) (hT_sa m) g)
      (fun g ↦ restrictSelfAdjointCLM_apply (T n) (hT_sa n) g)
      (hTadd m n)
  obtain ⟨P_sa, hPP, hTP_sa, hconv⟩ :=
    tendsto_cesaro_int_selfAdjointPredual_of_isCollAlmostOrderBounded hT_sa_0 hT_sa_add haob
  exact abs_int_predual_ergodic ι Predual.rePart Predual.imPart Predual.rePart_add_I_smul_imPart
    extendComplexFromSelfAdjoint extendComplexFromSelfAdjoint_apply
    extendComplexFromSelfAdjoint_comp T T_sa
    (fun k g ↦ restrictSelfAdjointCLM_apply (T k) (hT_sa k) g) P_sa hPP hTP_sa hconv

/-- Continuous-time (`J = ℝ≥0`) `C₀`-semigroup mean ergodicity on `Predual M` for a
complex-linear semigroup preserving `SelfAdjointPredual M` whose restriction is collectively
almost order bounded. -/
theorem tendsto_cesaroAverage_predual_of_isCollAlmostOrderBounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup (Predual M))
    (hS_cplx : S.IsComplexLinear)
    (hS_sa : ∀ t : ℝ≥0, ∀ f : SelfAdjointPredual M,
      S t (f : Predual M) ∈ M.selfAdjointPredualSubmodule)
    (haob : IsCollAlmostOrderBounded
      (Set.range fun t : ℝ≥0 ↦
        ((restrictSelfAdjointSemigroup S hS_sa t :
            SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
          SelfAdjointPredual M →ₗ[ℝ] SelfAdjointPredual M))) :
    ∃ P : Predual M →L[ℂ] Predual M,
      P.comp P = P ∧
      (∀ t : ℝ≥0,
        (S.complexLinearOperator hS_cplx t).comp P = P ∧
        P.comp (S.complexLinearOperator hS_cplx t) = P) ∧
      ∀ f : Predual M, Tendsto (fun t : ℝ ↦ S.cesaroAverage t f) atTop (𝓝 (P f)) := by
  let S_sa := restrictSelfAdjointSemigroup S hS_sa
  obtain ⟨P_sa, hPP, hSP_sa, hconv⟩ :=
    tendsto_cesaroAverage_selfAdjointPredual_of_isCollAlmostOrderBounded S_sa haob
  exact abs_semigroup_predual_ergodic (SelfAdjointPredual.toPredualCLM M)
    Predual.rePart Predual.imPart Predual.rePart_add_I_smul_imPart
    extendComplexFromSelfAdjoint extendComplexFromSelfAdjoint_apply
    extendComplexFromSelfAdjoint_comp S hS_cplx S_sa
    (fun t g ↦ restrictSelfAdjointSemigroup_apply S hS_sa t g) P_sa hPP hSP_sa hconv

/-- Continuous-time (`J = ℝ`) `C₀`-group mean ergodicity on `Predual M` for a complex-linear
group preserving `SelfAdjointPredual M` whose restriction is collectively almost order bounded:
forward, backward, and two-sided symmetric Cesàro averages converge strongly to a complex-linear
ergodic projection. -/
theorem tendsto_cesaroAverage_group_predual_of_isCollAlmostOrderBounded
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H}
    (U : TauCeti.Semigroups.StronglyContinuousGroup (Predual M))
    (hU_cplx : ∀ t : ℝ, ∀ (z : ℂ) (f : Predual M), U t (z • f) = z • U t f)
    (hU_sa : ∀ t : ℝ, ∀ f : SelfAdjointPredual M,
      U t (f : Predual M) ∈ M.selfAdjointPredualSubmodule)
    (haob : IsCollAlmostOrderBounded
      (Set.range fun t : ℝ ↦
        ((restrictSelfAdjointGroup U hU_sa t :
            SelfAdjointPredual M →L[ℝ] SelfAdjointPredual M) :
          SelfAdjointPredual M →ₗ[ℝ] SelfAdjointPredual M))) :
    ∃ P : Predual M →L[ℂ] Predual M,
      P.comp P = P ∧
      (∀ t : ℝ,
        (U t).comp (P.restrictScalars ℝ) = P.restrictScalars ℝ ∧
        (P.restrictScalars ℝ).comp (U t) = P.restrictScalars ℝ) ∧
      ∀ f : Predual M,
        Tendsto (fun t : ℝ ↦ U.toSemigroup.cesaroAverage t f) atTop (𝓝 (P f)) ∧
        Tendsto (fun t : ℝ ↦ U.reflect.toSemigroup.cesaroAverage t f) atTop (𝓝 (P f)) ∧
        Tendsto (fun t : ℝ ↦ (2 * t)⁻¹ • ∫ s in (-t)..t, U s f) atTop (𝓝 (P f)) := by
  let U_sa := restrictSelfAdjointGroup U hU_sa
  obtain ⟨P_sa, hPP, hUP_sa, hconv⟩ :=
    tendsto_cesaroAverage_group_selfAdjointPredual_of_isCollAlmostOrderBounded U_sa haob
  exact abs_group_predual_ergodic (SelfAdjointPredual.toPredualCLM M)
    Predual.rePart Predual.imPart Predual.rePart_add_I_smul_imPart
    extendComplexFromSelfAdjoint extendComplexFromSelfAdjoint_apply
    extendComplexFromSelfAdjoint_coe extendComplexFromSelfAdjoint_comp
    U hU_cplx U_sa (fun t g ↦ restrictSelfAdjointGroup_apply U hU_sa t g)
    P_sa hPP hUP_sa hconv

end ComplexPredualMeanErgodic

/-! ### Part C: Non-Degenerate Concrete Instantiation on `ℬ(ℂ²)` -/

section ConcreteWitness

private lemma trStateTwo_toStrongDual_one :
    trStateTwo.toPredual.toStrongDual 1 = 1 := by
  have hre : (trStateTwo.toPredual.toStrongDual 1).re = 1 := by
    rw [← SelfAdjointPredual.norm_eq_re_apply_one_of_nonneg trStateTwo_nonneg, norm_trStateTwo]
  have him : (trStateTwo.toPredual.toStrongDual 1).im = 0 := by
    have hstar : star (trStateTwo.toPredual.toStrongDual 1) =
        trStateTwo.toPredual.toStrongDual 1 := by
      simpa using (trStateTwo.map_star' 1).symm
    rwa [Complex.star_def, Complex.conj_eq_iff_im] at hstar
  exact Complex.ext hre him

private lemma selfAdjointPredual_toStrongDual_one_im_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} (f : SelfAdjointPredual M) :
    (f.toPredual.toStrongDual 1).im = 0 := by
  have hstar : star (f.toPredual.toStrongDual 1) = f.toPredual.toStrongDual 1 := by
    simpa using (f.map_star' 1).symm
  rwa [Complex.star_def, Complex.conj_eq_iff_im] at hstar

/-- Rank-one trace projection `f ↦ f(1) • τ₂` on the complex predual of
`⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))`. -/
@[nolint defsWithUnderscore]
noncomputable def trProjectionB2 :
    Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →L[ℂ]
      Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (f.toStrongDual 1) • trStateTwo.toPredual
      map_add' := fun f g ↦ by simp [add_smul]
      map_smul' := fun c f ↦ by simp [smul_smul] }
    1
    fun f ↦ by
      change ‖(f.toStrongDual 1) • trStateTwo.toPredual‖ ≤ 1 * ‖f‖
      rw [one_mul, norm_smul, ← SelfAdjointPredual.norm_def, norm_trStateTwo, mul_one]
      have h1 : ‖((1 : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖ ≤ 1 := by
        change ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))‖ ≤ 1
        exact ContinuousLinearMap.norm_id_le
      calc ‖f.toStrongDual 1‖ ≤ ‖f.toStrongDual‖ * ‖(1 : (⊤ :
          VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))))‖ := f.toStrongDual.le_opNorm 1
        _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖f‖ := mul_one _

@[simp]
theorem trProjectionB2_apply
    (f : Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    trProjectionB2 f = (f.toStrongDual 1) • trStateTwo.toPredual := by
  rfl

theorem trProjectionB2_preserves_selfAdjoint
    (f : SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
    trProjectionB2 (f : Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) ∈
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).selfAdjointPredualSubmodule := by
  have him : (f.toPredual.toStrongDual 1).im = 0 := selfAdjointPredual_toStrongDual_one_im_zero f
  have hc : (f.toPredual.toStrongDual 1) = ((f.toPredual.toStrongDual 1).re : ℂ) :=
    Complex.ext rfl (by simp [him])
  have heq : trProjectionB2 (f : Predual _) =
      (((f.toPredual.toStrongDual 1).re • trStateTwo : SelfAdjointPredual _) : Predual _) := by
    rw [trProjectionB2_apply, SelfAdjointPredual.toPredual_smul, Predual.smul_real_eq_complex]
    exact congrArg (· • trStateTwo.toPredual) hc
  rw [heq]
  exact ((f.toPredual.toStrongDual 1).re • trStateTwo).mem_selfAdjointPredualSubmodule

private lemma trProjectionB2_comp_self : trProjectionB2.comp trProjectionB2 = trProjectionB2 :=
  ContinuousLinearMap.ext fun f ↦ by
    simp [trProjectionB2_apply, trStateTwo_toStrongDual_one]

theorem isCollAlmostOrderBounded_pow_trProjectionB2 :
    IsCollAlmostOrderBounded
      (Set.range fun n : ℕ ↦
        (((restrictSelfAdjointCLM trProjectionB2 trProjectionB2_preserves_selfAdjoint) ^ n :
          SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →L[ℝ]
            SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))) :
          SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₗ[ℝ]
            SelfAdjointPredual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))))) := by
  let M := (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
  let Q := restrictSelfAdjointCLM trProjectionB2 trProjectionB2_preserves_selfAdjoint
  have hQ_sq : Q.comp Q = Q := by
    refine ContinuousLinearMap.ext fun f ↦ SelfAdjointPredual.toPredual_injective ?_
    have hc := DFunLike.congr_fun trProjectionB2_comp_self (f : Predual M)
    simpa [Q] using hc
  have hQ_pow : ∀ n : ℕ, 1 ≤ n → Q ^ n = Q := fun n hn ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    clear hn
    induction m with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, pow_succ, ContinuousLinearMap.mul_def, ih, hQ_sq]
  have hQ_apply : ∀ f : SelfAdjointPredual M,
      Q f = ((f.toPredual.toStrongDual 1).re) • trStateTwo := fun f ↦ by
    apply SelfAdjointPredual.toPredual_injective
    have him : (f.toPredual.toStrongDual 1).im = 0 := selfAdjointPredual_toStrongDual_one_im_zero f
    have hc : (f.toPredual.toStrongDual 1) = ((f.toPredual.toStrongDual 1).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    rw [restrictSelfAdjointCLM_apply, trProjectionB2_apply,
      SelfAdjointPredual.toPredual_smul, Predual.smul_real_eq_complex]
    exact congrArg (· • trStateTwo.toPredual) hc
  refine IsCollOrderBounded.isCollAlmostOrderBounded fun a b ↦ ?_
  let r₁ : ℝ := (a.toPredual.toStrongDual 1).re
  let r₂ : ℝ := (b.toPredual.toStrongDual 1).re
  obtain ⟨p₁, q₁, hp₁, hq₁, ha_eq⟩ :=
    isGeneratingCone_selfAdjointPredual M (a - r₁ • trStateTwo)
  obtain ⟨p₂, q₂, hp₂, hq₂, hb_eq⟩ :=
    isGeneratingCone_selfAdjointPredual M (b - r₂ • trStateTwo)
  let lo : SelfAdjointPredual M := a - p₁
  let hi : SelfAdjointPredual M := b + q₂
  have hlo_a : lo ≤ a := sub_le_self a hp₁
  have hlo_r : lo ≤ r₁ • trStateTwo := by
    have heq : lo = r₁ • trStateTwo - q₁ := by
      calc lo = (a - r₁ • trStateTwo) + r₁ • trStateTwo - p₁ := by dsimp [lo]; abel
        _ = (p₁ - q₁) + r₁ • trStateTwo - p₁ := by rw [ha_eq]
        _ = r₁ • trStateTwo - q₁ := by abel
    rw [heq]
    exact sub_le_self _ hq₁
  have hb_hi : b ≤ hi := le_add_of_nonneg_right hq₂
  have hr_hi : r₂ • trStateTwo ≤ hi := by
    have heq : hi = r₂ • trStateTwo + p₂ := by
      calc hi = (b - r₂ • trStateTwo) + r₂ • trStateTwo + q₂ := by dsimp [hi]; abel
        _ = (p₂ - q₂) + r₂ • trStateTwo + q₂ := by rw [hb_eq]
        _ = r₂ • trStateTwo + p₂ := by abel
    rw [heq]
    exact le_add_of_nonneg_right hp₂
  refine ⟨lo, hi, ?_⟩
  rintro _ ⟨n, rfl⟩ f ⟨haf, hfb⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.id_apply]
    exact ⟨hlo_a.trans haf, hfb.trans hb_hi⟩
  · have hQn := hQ_pow n hn
    change (Q ^ n) f ∈ Set.Icc lo hi
    rw [hQn, hQ_apply f]
    have h1 : (0 : M) ≤ 1 := zero_le_one
    have hfa : r₁ ≤ (f.toPredual.toStrongDual 1).re := SelfAdjointPredual.le_iff.mp haf 1 h1
    have hfb1 : (f.toPredual.toStrongDual 1).re ≤ r₂ := SelfAdjointPredual.le_iff.mp hfb 1 h1
    have hsmul_lo : r₁ • trStateTwo ≤ (f.toPredual.toStrongDual 1).re • trStateTwo := by
      have hd : 0 ≤ ((f.toPredual.toStrongDual 1).re - r₁) • trStateTwo :=
        smul_nonneg (sub_nonneg.mpr hfa) trStateTwo_nonneg
      rw [sub_smul] at hd
      exact sub_nonneg.mp hd
    have hsmul_hi : (f.toPredual.toStrongDual 1).re • trStateTwo ≤ r₂ • trStateTwo := by
      have hd : 0 ≤ (r₂ - (f.toPredual.toStrongDual 1).re) • trStateTwo :=
        smul_nonneg (sub_nonneg.mpr hfb1) trStateTwo_nonneg
      rw [sub_smul] at hd
      exact sub_nonneg.mp hd
    exact ⟨hlo_r.trans hsmul_lo, hsmul_hi.trans hr_hi⟩

/-- Non-degenerate mean-ergodic instantiation on
`Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))` (`ℬ(ℂ²)`): the rank-one trace
projection `trProjectionB2` has collectively almost order bounded powers on `SelfAdjointPredual`,
converges in Cesàro mean to the nontrivial projection `P = trProjectionB2` (`P ≠ 0`, `P ≠ 1`),
fixes `trStateTwo`, and annihilates the off-diagonal matrix functional `e₀ ⊗ e₁`. -/
theorem mean_ergodic_trProjectionB2 :
    ∃ P : Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →L[ℂ]
        Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      P = trProjectionB2 ∧ P ≠ 0 ∧ P ≠ 1 ∧
      P.comp P = P ∧
      P trStateTwo.toPredual = trStateTwo.toPredual ∧
      (∃ g : Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))), g ≠ 0 ∧ P g = 0) ∧
      ∀ f : Predual (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
        Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (trProjectionB2 ^ j) f)
          atTop (𝓝 (P f)) := by
  let M := (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
  obtain ⟨P, hPP, hTP, hPT, hconv⟩ :=
    tendsto_cesaro_predual_of_isCollAlmostOrderBounded
      trProjectionB2_preserves_selfAdjoint isCollAlmostOrderBounded_pow_trProjectionB2
  have hP_eq : P = trProjectionB2 := ContinuousLinearMap.ext fun f ↦ by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (trProjectionB2 ^ j) f)
        atTop (𝓝 (P f)) := hconv f
    have hpow : ∀ j : ℕ, 1 ≤ j → trProjectionB2 ^ j = trProjectionB2 := fun j hj ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
      clear hj
      induction m with
      | zero => simp
      | succ k ih =>
        rw [← add_assoc, pow_succ, ContinuousLinearMap.mul_def, ih, trProjectionB2_comp_self]
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (trProjectionB2 ^ j) f)
        atTop (𝓝 (trProjectionB2 f)) := by
      have hsplit : ∀ᶠ n : ℕ in atTop,
          ((n : ℝ)⁻¹) • ∑ j ∈ Finset.range n, (trProjectionB2 ^ j) f =
            ((n : ℝ)⁻¹) • f + (1 - (n : ℝ)⁻¹) • trProjectionB2 f := by
        filter_upwards [Filter.eventually_ge_atTop 2] with n hn
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [show 2 + m = (m + 1) + 1 by omega, Finset.sum_range_succ']
        have hsum_tail : ∑ k ∈ Finset.range (m + 1), (trProjectionB2 ^ (k + 1)) f =
            ((m + 1 : ℕ) : ℝ) • trProjectionB2 f := by
          have heq : ∑ k ∈ Finset.range (m + 1), (trProjectionB2 ^ (k + 1)) f =
              ∑ _k ∈ Finset.range (m + 1), trProjectionB2 f :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hpow (k + 1) (by omega)]
          rw [heq, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ]
        rw [hsum_tail, pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
          smul_add, smul_smul, add_comm]
        congr 1
        congr 1
        have hpos : ((m + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast
        field_simp [hpos]
        ring
      have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • f + (1 - (n : ℝ)⁻¹) • trProjectionB2 f)
          atTop (𝓝 ((0 : ℝ) • f + (1 - (0 : ℝ)) • trProjectionB2 f)) := by
        have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        exact (hinv.smul_const f).add ((tendsto_const_nhds.sub hinv).smul_const (trProjectionB2 f))
      rw [zero_smul, sub_zero, one_smul, zero_add] at hlim
      exact hlim.congr' (hsplit.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique h1 h2
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let gOff : Predual M := Predual.vector M e0 e1
  have hgOff_ne0 : gOff ≠ 0 := fun hg0 ↦ by
    let E01 : M := ⟨InnerProductSpace.rankOne ℂ e1 e0, by simp [M]⟩
    have hval : gOff.toStrongDual E01 = 1 := by
      simp [gOff, Predual.vector_apply, E01, InnerProductSpace.rankOne_apply, e0, e1]
    rw [hg0, Predual.toStrongDual_zero, zero_apply] at hval
    norm_num at hval
  have hPgOff : P gOff = 0 := by
    have hg1 : gOff.toStrongDual 1 = 0 := by
      simp [gOff, e0, e1, Predual.vector_apply, EuclideanSpace.inner_single_left]
    rw [hP_eq, trProjectionB2_apply, hg1, zero_smul]
  have hPτ : trProjectionB2 trStateTwo.toPredual = trStateTwo.toPredual := by
    rw [trProjectionB2_apply, trStateTwo_toStrongDual_one, one_smul]
  have hP_ne0 : P ≠ 0 := fun h0 ↦ by
    have htr := DFunLike.congr_fun h0 trStateTwo.toPredual
    rw [hP_eq, hPτ, zero_apply] at htr
    have hnorm := congrArg norm htr
    rw [← SelfAdjointPredual.norm_def, norm_trStateTwo, norm_zero] at hnorm
    norm_num at hnorm
  have hP_ne1 : P ≠ 1 := fun h1 ↦ by
    have hg := DFunLike.congr_fun h1 gOff
    rw [hPgOff, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hg
    exact hgOff_ne0 hg.symm
  exact ⟨P, hP_eq, hP_ne0, hP_ne1, hPP, hP_eq ▸ hPτ, ⟨gOff, hgOff_ne0, hPgOff⟩, hconv⟩

end ConcreteWitness

end Papers.arxiv_2410_17030

end
