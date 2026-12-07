module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoming Li, Jian Yang, Shangsong Liang,
   Dongsheng Luo, "Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of
   Function Slices Approach", arXiv:2404.15354 (v2), https://arxiv.org/abs/2404.15354, DOI:
   https://doi.org/10.1145/3696410.3714760. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_15354.Defs

import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Polynomial

/-!
# Continuous and Discrete Least-Squares Polynomial Approximations

This module formalizes the continuous `L²([0, 2])` and discrete Frobenius least-squares polynomial
approximants `T_{0:D}(·; f)`, their approximation errors `ε`, and the one-layer spectral GNN
construction error `ξ` from Definitions 3.2 and 3.3 of Li, Yang, Liang, and Luo
(`arXiv:2404.15354v2`).

## Main declarations

* `Papers.«arxiv-2404.15354».lsePolyCont` and
  `Papers.«arxiv-2404.15354».polyApproxErrorCont`: unique degree-`≤ D` continuous `L²([0, 2])`
  least-squares polynomial approximant and squared `L²([0, 2])` error.
* `Papers.«arxiv-2404.15354».lsePolyDisc` and
  `Papers.«arxiv-2404.15354».polyApproxErrorDisc`: canonical degree-`≤ D` discrete least-squares
  polynomial approximant on spectrum `lam` and Frobenius approximation error.
* `Papers.«arxiv-2404.15354».targetLayerOutput` and
  `Papers.«arxiv-2404.15354».gnnConstructionError`: target output and Frobenius construction error
  of a one-layer linear spectral GNN convolution layer.

## Source correspondence

* Definition 3.2 (`TFGNN.tex:384-397`, `def:polynomial-approximation-error`,
  `eq:polynomial-approximation-error-continuous`, `eq:polynomial-approximation-error-discrete`):
  `lsePolyCont`, `polyApproxErrorCont`, `polyApproxErrorCont_le_of_mem_degreeLE`,
  `lsePolyDisc`, `polyApproxErrorDisc`, `polyApproxErrorDisc_le_of_mem_degreeLE`.
* Definition 3.3 (`TFGNN.tex:401-411`, `def:graph-convolution-layer-construction-error`,
  `eq:graph-convolution-layer-construction-error`): `targetLayerOutput`, `gnnConstructionError`.

## Formalization notes

None in Definitions 3.2 and 3.3. Note that `eq:polynomial-approximation-error-continuous` defines
the squared `L²([0, 2])` error whereas `eq:polynomial-approximation-error-discrete` defines the
unsquared Frobenius error `‖diag(T_{0:D}(λ; f) - f(λ))‖_F` (matching `appendix.tex:88-89`).
-/

public section

namespace Papers.arxiv_2404_15354

open MeasureTheory Polynomial Matrix
open scoped Matrix.Norms.Frobenius

/-! ### Continuous `L²([0, 2])` Least-Squares Polynomial Approximation -/

/-- Restricted Lebesgue measure on the spectral interval `[0, 2]`. -/
noncomputable abbrev spectralMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 2)

private instance instIsFiniteMeasureSpectralMeasure : IsFiniteMeasure spectralMeasure := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private theorem spectralMeasure_univ_ne_zero : spectralMeasure Set.univ ≠ 0 := by
  rw [Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

/-- Every continuous real function on `[0, 2]` belongs to `L²([0, 2], spectralMeasure)`. -/
theorem ContinuousOn.memLp_spectralMeasure {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 2)) :
    MemLp f 2 spectralMeasure := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine MeasureTheory.memLp_of_bounded (a := -|C|) (b := |C|) ?_ ?_ 2
  · rw [ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hle : |f x| ≤ |C| := (hC x hx).trans (le_abs_self C)
    exact abs_le.mp hle
  · exact hf.aestronglyMeasurable measurableSet_Icc

/-- Indicator of a measurable set preserves `MemLp · 2 spectralMeasure`. -/
theorem MemLp.indicator_spectralMeasure {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hf : MemLp f 2 spectralMeasure) :
    MemLp (S.indicator f) 2 spectralMeasure :=
  hf.indicator hS.nullMeasurableSet

/-- Polynomial evaluation belongs to `L²([0, 2])`. -/
theorem memLp_polynomial_eval_spectralMeasure (P : ℝ[X]) :
    MemLp (fun x ↦ P.eval x) 2 spectralMeasure :=
  ContinuousOn.memLp_spectralMeasure P.continuous.continuousOn

private noncomputable def polyToL2Lin (D : ℕ) :
    Polynomial.degreeLE ℝ D →ₗ[ℝ] Lp ℝ 2 spectralMeasure where
  toFun P := (memLp_polynomial_eval_spectralMeasure P.1).toLp (fun x ↦ P.1.eval x)
  map_add' P Q := by
    ext1
    refine (MemLp.coeFn_toLp _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    filter_upwards [MemLp.coeFn_toLp (memLp_polynomial_eval_spectralMeasure P.1),
      MemLp.coeFn_toLp (memLp_polynomial_eval_spectralMeasure Q.1)] with x hxP hxQ
    simp [hxP, hxQ]
  map_smul' c P := by
    ext1
    refine (MemLp.coeFn_toLp _).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [MemLp.coeFn_toLp (memLp_polynomial_eval_spectralMeasure P.1)] with x hxP
    simp [hxP]

private theorem polyToL2Lin_injective (D : ℕ) : Function.Injective (polyToL2Lin D) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨P, hP⟩ hker
  rw [LinearMap.mem_ker] at hker
  ext1
  change P = 0
  by_contra hP0
  have hae : ∀ᵐ x ∂spectralMeasure, P.eval x = 0 := by
    have hker' : (memLp_polynomial_eval_spectralMeasure P).toLp (fun x ↦ P.eval x) = 0 := hker
    filter_upwards [MemLp.coeFn_toLp (memLp_polynomial_eval_spectralMeasure P),
      Lp.coeFn_zero ℝ 2 spectralMeasure] with x hx1 hx2
    rw [← hx1, hker', hx2, Pi.zero_apply]
  have hfin : {x : ℝ | P.eval x = 0}.Finite := by
    refine (P.roots.toFinset.finite_toSet).subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx
    simp [Polynomial.mem_roots hP0, hx]
  have hnull : spectralMeasure {x : ℝ | P.eval x = 0} = 0 :=
    Measure.restrict_le_self.absolutelyContinuous (hfin.measure_zero volume)
  have huniv : spectralMeasure Set.univ = 0 := by
    have hsub : (Set.univ : Set ℝ) =ᵐ[spectralMeasure] {x : ℝ | P.eval x = 0} := by
      filter_upwards [hae] with x hx
      simp [hx]
    rw [measure_congr hsub, hnull]
  exact spectralMeasure_univ_ne_zero huniv

private instance instFiniteDimensionalDegreeLE (D : ℕ) :
    FiniteDimensional ℝ (Polynomial.degreeLE ℝ D) := by
  rw [← Polynomial.degreeLT_succ_eq_degreeLE]
  exact LinearEquiv.finiteDimensional (Polynomial.degreeLTEquiv ℝ (D + 1)).symm

/-- Finite-dimensional subspace of `L²([0, 2])` spanned by polynomials of degree at most `D`. -/
noncomputable def polyL2Subspace (D : ℕ) : Submodule ℝ (Lp ℝ 2 spectralMeasure) :=
  LinearMap.range (polyToL2Lin D)

private lemma polyL2Subspace_eq_range (D : ℕ) :
    polyL2Subspace D = LinearMap.range (polyToL2Lin D) := rfl

instance instFiniteDimensionalPolyL2Subspace (D : ℕ) :
    FiniteDimensional ℝ (polyL2Subspace D) :=
  Module.Finite.range (polyToL2Lin D)

instance instCompleteSpacePolyL2Subspace (D : ℕ) :
    CompleteSpace (polyL2Subspace D) :=
  FiniteDimensional.completeSpace ℝ (polyL2Subspace D)

private noncomputable def polyL2ProjLinear (D : ℕ) :
    Lp ℝ 2 spectralMeasure →ₗ[ℝ] Polynomial.degreeLE ℝ D :=
  (LinearEquiv.ofInjective (polyToL2Lin D) (polyToL2Lin_injective D)).symm.toLinearMap.comp <|
    (LinearEquiv.ofEq _ _ (polyL2Subspace_eq_range D)).toLinearMap.comp
      (polyL2Subspace D).orthogonalProjectionOnto.toLinearMap

private theorem polyToL2Lin_polyL2ProjLinear (D : ℕ) (u : Lp ℝ 2 spectralMeasure) :
    polyToL2Lin D (polyL2ProjLinear D u) = (polyL2Subspace D).starProjection u := by
  let w : LinearMap.range (polyToL2Lin D) :=
    LinearEquiv.ofEq _ _ (polyL2Subspace_eq_range D)
      ((polyL2Subspace D).orthogonalProjectionOnto u)
  change polyToL2Lin D
      ((LinearEquiv.ofInjective (polyToL2Lin D) (polyToL2Lin_injective D)).symm w) =
    (polyL2Subspace D).starProjection u
  rw [LinearEquiv.ofInjective_symm_apply, Submodule.starProjection_apply]
  rfl

/-- Unique degree-`≤ D` continuous least-squares (`L²([0, 2])`) polynomial approximant
`T_{0:D}(·; f)` (`def:polynomial-approximation-error`). Returns `0` outside `L²([0, 2])`. -/
noncomputable def lsePolyCont (D : ℕ) (f : ℝ → ℝ) : ℝ[X] := by
  classical
  exact if hf : MemLp f 2 spectralMeasure then (polyL2ProjLinear D (hf.toLp f)).1 else 0

/-- `lsePolyCont D f` belongs to `Polynomial.degreeLE ℝ D`. -/
theorem lsePolyCont_mem_degreeLE (D : ℕ) (f : ℝ → ℝ) :
    lsePolyCont D f ∈ Polynomial.degreeLE ℝ D := by
  classical
  unfold lsePolyCont
  split_ifs with hf
  · exact (polyL2ProjLinear D (hf.toLp f)).2
  · exact Submodule.zero_mem _

/-- Degree bound `(lsePolyCont D f).degree ≤ D`. -/
theorem degree_lsePolyCont_le (D : ℕ) (f : ℝ → ℝ) :
    (lsePolyCont D f).degree ≤ D :=
  Polynomial.mem_degreeLE.mp (lsePolyCont_mem_degreeLE D f)

/-- `L²([0, 2])` class of `lsePolyCont D f` equals the orthogonal projection of `f` onto
`polyL2Subspace D`. -/
theorem toLp_lsePolyCont_eq_starProjection (D : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 spectralMeasure) :
    (memLp_polynomial_eval_spectralMeasure (lsePolyCont D f)).toLp
        (fun x ↦ (lsePolyCont D f).eval x) =
      (polyL2Subspace D).starProjection (hf.toLp f) := by
  classical
  have hlse : lsePolyCont D f = (polyL2ProjLinear D (hf.toLp f)).1 := by
    simp [lsePolyCont, hf]
  have hmem : (⟨lsePolyCont D f, lsePolyCont_mem_degreeLE D f⟩ : Polynomial.degreeLE ℝ D) =
      polyL2ProjLinear D (hf.toLp f) := Subtype.ext hlse
  change polyToL2Lin D ⟨lsePolyCont D f, lsePolyCont_mem_degreeLE D f⟩ = _
  rw [hmem, polyToL2Lin_polyL2ProjLinear]

/-- `lsePolyCont D` depends only on the `spectralMeasure`-a.e. equivalence class of `f`. -/
theorem lsePolyCont_congr_ae (D : ℕ) {f g : ℝ → ℝ} (hfg : f =ᵐ[spectralMeasure] g) :
    lsePolyCont D f = lsePolyCont D g := by
  classical
  by_cases hf : MemLp f 2 spectralMeasure
  · have hg : MemLp g 2 spectralMeasure := hf.ae_eq hfg
    have hlp : hf.toLp f = hg.toLp g := MemLp.toLp_congr hf hg hfg
    simp [lsePolyCont, hf, hg, hlp]
  · have hg : ¬ MemLp g 2 spectralMeasure := fun hg' ↦ hf (hg'.ae_eq hfg.symm)
    simp [lsePolyCont, hf, hg]

/-- Additivity of continuous `L²([0, 2])` polynomial least-squares projection. -/
theorem lsePolyCont_add (D : ℕ) {f g : ℝ → ℝ}
    (hf : MemLp f 2 spectralMeasure) (hg : MemLp g 2 spectralMeasure) :
    lsePolyCont D (f + g) = lsePolyCont D f + lsePolyCont D g := by
  classical
  have hfg : MemLp (f + g) 2 spectralMeasure := hf.add hg
  have hlp : hfg.toLp (f + g) = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
  simp only [lsePolyCont, hf, hg, hfg, ↓reduceDIte, hlp, map_add, Submodule.coe_add]

/-- Finite sums preserve `MemLp · 2 spectralMeasure`. -/
theorem memLp_sum_spectralMeasure {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 spectralMeasure) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 spectralMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MemLp.zero
  | @insert a s has ih =>
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
          f a + (fun x ↦ ∑ i ∈ s, f i x) := by
        ext x; simp [Finset.sum_insert has]
      rw [hfun]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite-sum linearity of continuous `L²([0, 2])` polynomial least-squares projection. -/
theorem lsePolyCont_sum {ι : Type*} (D : ℕ) (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 spectralMeasure) :
    lsePolyCont D (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, lsePolyCont D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : MemLp (0 : ℝ → ℝ) 2 spectralMeasure := MemLp.zero
      have hlp0 : h0.toLp (0 : ℝ → ℝ) = 0 := MemLp.toLp_zero h0
      change lsePolyCont D (0 : ℝ → ℝ) = 0
      simp [lsePolyCont, h0, hlp0]
  | @insert a s has ih =>
      have ha : MemLp (f a) 2 spectralMeasure := hf a (Finset.mem_insert_self a s)
      have hs_fun : MemLp (fun x ↦ ∑ i ∈ s, f i x) 2 spectralMeasure :=
        memLp_sum_spectralMeasure s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) =
          f a + (fun x ↦ ∑ i ∈ s, f i x) := by
        ext x; simp [Finset.sum_insert has]
      rw [hfun, lsePolyCont_add D ha hs_fun,
        ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert has]

/-- Reproducing property of `lsePolyCont D` on polynomials of degree at most `D`. -/
theorem lsePolyCont_eval_of_mem_degreeLE {D : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ D) :
    lsePolyCont D (fun x ↦ P.eval x) = P := by
  have hf : MemLp (fun x ↦ P.eval x) 2 spectralMeasure :=
    memLp_polynomial_eval_spectralMeasure P
  have hsub : (⟨lsePolyCont D (fun x ↦ P.eval x),
      lsePolyCont_mem_degreeLE D _⟩ : Polynomial.degreeLE ℝ D) = ⟨P, hP⟩ := by
    apply polyToL2Lin_injective D
    change (memLp_polynomial_eval_spectralMeasure _).toLp _ = polyToL2Lin D ⟨P, hP⟩
    rw [toLp_lsePolyCont_eq_starProjection D hf]
    exact Submodule.starProjection_eq_self_iff.mpr ⟨⟨P, hP⟩, rfl⟩
  exact congr_arg Subtype.val hsub

/-- Continuous polynomial approximation error
`ε = ∫_{x ∈ [0, 2]} |T_{0:D}(x; f) - f(x)|^2 dx`
(`eq:polynomial-approximation-error-continuous`). -/
noncomputable def polyApproxErrorCont (D : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ x in Set.Icc (0 : ℝ) 2, |(lsePolyCont D f).eval x - f x| ^ 2

theorem polyApproxErrorCont_def (D : ℕ) (f : ℝ → ℝ) :
    polyApproxErrorCont D f =
      ∫ x in Set.Icc (0 : ℝ) 2, |(lsePolyCont D f).eval x - f x| ^ 2 := by rfl

/-- Nonnegativity of `polyApproxErrorCont D f`. -/
theorem polyApproxErrorCont_nonneg (D : ℕ) (f : ℝ → ℝ) :
    0 ≤ polyApproxErrorCont D f :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Identity expressing `polyApproxErrorCont D f` as the squared `L²([0, 2])` residual norm. -/
theorem polyApproxErrorCont_eq_norm_sq (D : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 spectralMeasure) :
    polyApproxErrorCont D f =
      ‖(memLp_polynomial_eval_spectralMeasure (lsePolyCont D f)).toLp
          (fun x ↦ (lsePolyCont D f).eval x) - hf.toLp f‖ ^ 2 := by
  have hsub : MemLp (fun x ↦ (lsePolyCont D f).eval x - f x) 2 spectralMeasure :=
    (memLp_polynomial_eval_spectralMeasure (lsePolyCont D f)).sub hf
  have hlp : hsub.toLp (fun x ↦ (lsePolyCont D f).eval x - f x) =
      (memLp_polynomial_eval_spectralMeasure (lsePolyCont D f)).toLp
        (fun x ↦ (lsePolyCont D f).eval x) - hf.toLp f :=
    MemLp.toLp_sub (memLp_polynomial_eval_spectralMeasure (lsePolyCont D f)) hf
  rw [← hlp, ← real_inner_self_eq_norm_sq (hsub.toLp _), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hsub] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]

private lemma starProjection_dist_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : Submodule ℝ E) [K.HasOrthogonalProjection]
    (u w : E) (hw : w ∈ K) :
    ‖u - K.starProjection u‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
  have hmem : K.starProjection u - w ∈ K :=
    Submodule.sub_mem K (Submodule.starProjection_apply_mem K u) hw
  have horth : inner ℝ (u - K.starProjection u) (K.starProjection u - w) = 0 :=
    Submodule.starProjection_inner_eq_zero u _ hmem
  have hsplit : u - w = (u - K.starProjection u) + (K.starProjection u - w) := by abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Least-squares optimality of `lsePolyCont D f` among all polynomials of degree at most `D`. -/
theorem polyApproxErrorCont_le_of_mem_degreeLE (D : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 spectralMeasure) {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) :
    polyApproxErrorCont D f ≤ ∫ x in Set.Icc (0 : ℝ) 2, |P.eval x - f x| ^ 2 := by
  rw [polyApproxErrorCont_eq_norm_sq D hf, toLp_lsePolyCont_eq_starProjection D hf,
    norm_sub_rev]
  have hmem : polyToL2Lin D ⟨P, hP⟩ ∈ polyL2Subspace D := ⟨⟨P, hP⟩, rfl⟩
  have hsq : ‖hf.toLp f - (polyL2Subspace D).starProjection (hf.toLp f)‖ ^ 2 ≤
      ‖hf.toLp f - polyToL2Lin D ⟨P, hP⟩‖ ^ 2 :=
    starProjection_dist_sq_le (polyL2Subspace D) (hf.toLp f) (polyToL2Lin D ⟨P, hP⟩) hmem
  refine hsq.trans_eq ?_
  rw [norm_sub_rev]
  have hsub : MemLp (fun x ↦ P.eval x - f x) 2 spectralMeasure :=
    (memLp_polynomial_eval_spectralMeasure P).sub hf
  have hlp : hsub.toLp (fun x ↦ P.eval x - f x) = polyToL2Lin D ⟨P, hP⟩ - hf.toLp f :=
    MemLp.toLp_sub (memLp_polynomial_eval_spectralMeasure P) hf
  rw [← hlp, ← real_inner_self_eq_norm_sq (hsub.toLp _), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hsub] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]

/-- Orthogonality of the continuous LSE residual to every polynomial of degree at most `D`. -/
theorem integral_sub_lsePolyCont_mul_eq_zero (D : ℕ) {f : ℝ → ℝ}
    (hf : MemLp f 2 spectralMeasure) {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) :
    ∫ x in Set.Icc (0 : ℝ) 2, (f x - (lsePolyCont D f).eval x) * P.eval x = 0 := by
  have horth : inner ℝ (hf.toLp f - (polyL2Subspace D).starProjection (hf.toLp f))
      (polyToL2Lin D ⟨P, hP⟩) = 0 :=
    Submodule.starProjection_inner_eq_zero (K := polyL2Subspace D)
      (hf.toLp f) (polyToL2Lin D ⟨P, hP⟩) ⟨⟨P, hP⟩, rfl⟩
  rw [← toLp_lsePolyCont_eq_starProjection D hf] at horth
  have hsub : MemLp (fun x ↦ f x - (lsePolyCont D f).eval x) 2 spectralMeasure :=
    hf.sub (memLp_polynomial_eval_spectralMeasure (lsePolyCont D f))
  have hlp : hsub.toLp (fun x ↦ f x - (lsePolyCont D f).eval x) =
      hf.toLp f - (memLp_polynomial_eval_spectralMeasure (lsePolyCont D f)).toLp
        (fun x ↦ (lsePolyCont D f).eval x) :=
    MemLp.toLp_sub hf (memLp_polynomial_eval_spectralMeasure (lsePolyCont D f))
  rw [← hlp, L2.inner_def] at horth
  refine (integral_congr_ae ?_).trans horth
  filter_upwards [MemLp.coeFn_toLp hsub,
    MemLp.coeFn_toLp (memLp_polynomial_eval_spectralMeasure P)] with x hx1 hx2
  change (f x - (lsePolyCont D f).eval x) * P.eval x =
    inner ℝ ((hsub.toLp _) x) ((polyToL2Lin D ⟨P, hP⟩) x)
  rw [hx1, RCLike.inner_apply, conj_trivial, mul_comm]
  congr 1
  exact hx2.symm

@[simp] theorem polyApproxErrorCont_eval_of_mem_degreeLE {D : ℕ} {P : ℝ[X]}
    (hP : P ∈ Polynomial.degreeLE ℝ D) :
    polyApproxErrorCont D (fun x ↦ P.eval x) = 0 := by
  rw [polyApproxErrorCont_def, lsePolyCont_eval_of_mem_degreeLE hP]
  simp

/-! ### Discrete Least-Squares Polynomial Approximation & GNN Layer Error -/

private noncomputable def coeffToDegreeLEEquiv (D : ℕ) :
    EuclideanSpace ℝ (Fin (D + 1)) ≃ₗ[ℝ] Polynomial.degreeLE ℝ D :=
  (WithLp.linearEquiv 2 ℝ (Fin (D + 1) → ℝ)).trans <|
    (Polynomial.degreeLTEquiv ℝ (D + 1)).symm.trans
      (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)

private noncomputable def evalPolyEuclideanLin {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (D + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun c := WithLp.toLp 2 (fun i ↦ (coeffToDegreeLEEquiv D c).1.eval (lam i))
  map_add' c₁ c₂ := by
    ext i
    simp
  map_smul' r c := by
    ext i
    simp

/-- Subspace of `EuclideanSpace ℝ (Fin n)` spanned by degree-`≤ D` polynomials
evaluated at `lam`. -/
noncomputable def polyEvalSubspace {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (evalPolyEuclideanLin D lam)

private noncomputable def kerOrthogToRangeEquiv {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) :
    (LinearMap.ker (evalPolyEuclideanLin D lam))ᗮ ≃ₗ[ℝ] polyEvalSubspace D lam :=
  LinearEquiv.ofBijective
    ((evalPolyEuclideanLin D lam).restrict (p := (LinearMap.ker (evalPolyEuclideanLin D lam))ᗮ)
      (q := polyEvalSubspace D lam) fun x _ ↦ ⟨x, rfl⟩)
    ⟨by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      ext1
      have hker : x - y ∈ LinearMap.ker (evalPolyEuclideanLin D lam) := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact congr_arg Subtype.val hxy
      have horth : x - y ∈ (LinearMap.ker (evalPolyEuclideanLin D lam))ᗮ :=
        Submodule.sub_mem _ hx hy
      have hbot : x - y ∈ LinearMap.ker (evalPolyEuclideanLin D lam) ⊓
          (LinearMap.ker (evalPolyEuclideanLin D lam))ᗮ := ⟨hker, horth⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
      exact sub_eq_zero.mp hbot,
    by
      rintro ⟨v, c, rfl⟩
      let N := LinearMap.ker (evalPolyEuclideanLin D lam)
      refine ⟨⟨Nᗮ.starProjection c, Submodule.starProjection_apply_mem _ _⟩, ?_⟩
      ext1
      change evalPolyEuclideanLin D lam (Nᗮ.starProjection c) = evalPolyEuclideanLin D lam c
      rw [Submodule.starProjection_orthogonal_val, map_sub]
      have hker : N.starProjection c ∈ N := Submodule.starProjection_apply_mem N c
      rw [LinearMap.mem_ker.mp hker, sub_zero]⟩

private noncomputable def discProjLinear {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Polynomial.degreeLE ℝ D :=
  (coeffToDegreeLEEquiv D).toLinearMap.comp <|
    ((LinearMap.ker (evalPolyEuclideanLin D lam))ᗮ.subtype).comp <|
      (kerOrthogToRangeEquiv D lam).symm.toLinearMap.comp
        (polyEvalSubspace D lam).orthogonalProjectionOnto.toLinearMap

/-- Canonical degree-`≤ D` discrete least-squares polynomial approximant `T_{0:D}(·; f)` on
eigenvalues `lam : Fin n → ℝ` (`def:polynomial-approximation-error`), obtained via minimum-norm
orthogonal projection onto `Polynomial.degreeLE ℝ D`. -/
noncomputable def lsePolyDisc {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ) : ℝ[X] :=
  (discProjLinear D lam (WithLp.toLp 2 (f ∘ lam))).1

/-- `lsePolyDisc D lam f` belongs to `Polynomial.degreeLE ℝ D`. -/
theorem lsePolyDisc_mem_degreeLE {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    lsePolyDisc D lam f ∈ Polynomial.degreeLE ℝ D :=
  (discProjLinear D lam (WithLp.toLp 2 (f ∘ lam))).2

/-- Degree bound `(lsePolyDisc D lam f).degree ≤ D`. -/
theorem degree_lsePolyDisc_le {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    (lsePolyDisc D lam f).degree ≤ D :=
  Polynomial.mem_degreeLE.mp (lsePolyDisc_mem_degreeLE D lam f)

/-- Evaluation of `lsePolyDisc D lam f` on `lam` equals the Euclidean orthogonal projection of
`f ∘ lam` onto `polyEvalSubspace D lam`. -/
theorem eval_lsePolyDisc_eq_starProjection {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    WithLp.toLp 2 (fun i ↦ (lsePolyDisc D lam f).eval (lam i)) =
      (polyEvalSubspace D lam).starProjection (WithLp.toLp 2 (f ∘ lam)) := by
  let y := WithLp.toLp 2 (f ∘ lam)
  let u := (polyEvalSubspace D lam).orthogonalProjectionOnto y
  let w := (kerOrthogToRangeEquiv D lam).symm u
  have hw : kerOrthogToRangeEquiv D lam w = u := LinearEquiv.apply_symm_apply _ u
  have hpoly : lsePolyDisc D lam f = (coeffToDegreeLEEquiv D w.1).1 := rfl
  simp only [hpoly]
  exact congr_arg Subtype.val hw

/-- `lsePolyDisc D lam` depends only on the values of `f` at the spectrum `lam`. -/
theorem lsePolyDisc_congr_on_spectrum {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) {f g : ℝ → ℝ}
    (hfg : ∀ i : Fin n, f (lam i) = g (lam i)) :
    lsePolyDisc D lam f = lsePolyDisc D lam g := by
  have hcomp : f ∘ lam = g ∘ lam := funext hfg
  simp [lsePolyDisc, hcomp]

/-- Exact linearity (`+`) of `lsePolyDisc D lam`. -/
@[simp] theorem lsePolyDisc_add {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f g : ℝ → ℝ) :
    lsePolyDisc D lam (f + g) = lsePolyDisc D lam f + lsePolyDisc D lam g := by
  have hcomp : (f + g) ∘ lam = (f ∘ lam) + (g ∘ lam) := rfl
  simp only [lsePolyDisc, hcomp, WithLp.toLp_add, map_add, Submodule.coe_add]

/-- Exact scalar linearity (`•`) of `lsePolyDisc D lam`. -/
@[simp] theorem lsePolyDisc_smul {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    lsePolyDisc D lam (c • f) = c • lsePolyDisc D lam f := by
  have hcomp : (c • f) ∘ lam = c • (f ∘ lam) := rfl
  simp only [lsePolyDisc, hcomp, WithLp.toLp_smul, map_smul, Submodule.coe_smul]

/-- Finite-sum linearity of `lsePolyDisc D lam`. -/
theorem lsePolyDisc_sum {ι : Type*} {n : ℕ} (D : ℕ) (lam : Fin n → ℝ)
    (s : Finset ι) (f : ι → ℝ → ℝ) :
    lsePolyDisc D lam (fun x ↦ ∑ k ∈ s, f k x) = ∑ k ∈ s, lsePolyDisc D lam (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : (fun _ : ℝ ↦ (0 : ℝ)) ∘ lam = 0 := rfl
      simp [lsePolyDisc, h0]
  | @insert a s has ih =>
      have hfun : (fun x ↦ ∑ k ∈ insert a s, f k x) =
          f a + (fun x ↦ ∑ k ∈ s, f k x) := by
        ext x; simp [Finset.sum_insert has]
      rw [hfun, lsePolyDisc_add, ih, Finset.sum_insert has]

/-- Frobenius norm of a real diagonal matrix equals the Euclidean `ℓ²` norm of its diagonal. -/
theorem frobenius_norm_diagonal_eq_euclidean_norm {n : ℕ} (v : Fin n → ℝ) :
    ‖Matrix.diagonal v‖ = ‖WithLp.toLp 2 v‖ := by
  have hsq : ‖Matrix.diagonal v‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [Matrix.frobenius_norm_def, EuclideanSpace.norm_sq_eq]
    have hpos : (0 : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, ‖Matrix.diagonal v i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos]
    norm_num
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ hji.symm]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Discrete polynomial approximation error
`ε = ‖diag(T_{0:D}(λ; f) - f(λ))‖_F` (`eq:polynomial-approximation-error-discrete`,
equated with `‖diag(T_{0:D}(λ; f) - f(λ))‖_F` in `appendix.tex:88-89`). -/
noncomputable def polyApproxErrorDisc {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ) : ℝ :=
  ‖Matrix.diagonal (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i))‖

theorem polyApproxErrorDisc_def {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    polyApproxErrorDisc D lam f =
      ‖Matrix.diagonal (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i))‖ := by rfl

/-- Nonnegativity of `polyApproxErrorDisc D lam f`. -/
theorem polyApproxErrorDisc_nonneg {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    0 ≤ polyApproxErrorDisc D lam f :=
  norm_nonneg _

/-- Identity expressing `polyApproxErrorDisc D lam f` as the Euclidean residual norm. -/
theorem polyApproxErrorDisc_eq_euclidean_norm {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ) :
    polyApproxErrorDisc D lam f =
      ‖WithLp.toLp 2 (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i))‖ := by
  rw [polyApproxErrorDisc_def]
  exact frobenius_norm_diagonal_eq_euclidean_norm _

/-- Least-squares Frobenius optimality of `lsePolyDisc D lam f` over `Polynomial.degreeLE ℝ D`. -/
theorem polyApproxErrorDisc_le_of_mem_degreeLE {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) :
    polyApproxErrorDisc D lam f ≤
      ‖Matrix.diagonal (fun i ↦ P.eval (lam i) - f (lam i))‖ := by
  rw [polyApproxErrorDisc_eq_euclidean_norm, frobenius_norm_diagonal_eq_euclidean_norm]
  have hsub1 : WithLp.toLp 2 (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i)) =
      (polyEvalSubspace D lam).starProjection (WithLp.toLp 2 (f ∘ lam)) -
        WithLp.toLp 2 (f ∘ lam) := by
    rw [← eval_lsePolyDisc_eq_starProjection]
    rfl
  let c : EuclideanSpace ℝ (Fin (D + 1)) := (coeffToDegreeLEEquiv D).symm ⟨P, hP⟩
  have hc : evalPolyEuclideanLin D lam c = WithLp.toLp 2 (fun i ↦ P.eval (lam i)) := by
    ext i
    simp [evalPolyEuclideanLin, c]
  have hmem : WithLp.toLp 2 (fun i ↦ P.eval (lam i)) ∈ polyEvalSubspace D lam :=
    ⟨c, hc⟩
  have hsub2 : WithLp.toLp 2 (fun i ↦ P.eval (lam i) - f (lam i)) =
      WithLp.toLp 2 (fun i ↦ P.eval (lam i)) - WithLp.toLp 2 (f ∘ lam) := rfl
  rw [hsub1, hsub2, norm_sub_rev, norm_sub_rev (WithLp.toLp 2 (fun i ↦ P.eval (lam i)))]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <|
    starProjection_dist_sq_le (polyEvalSubspace D lam) (WithLp.toLp 2 (f ∘ lam))
      (WithLp.toLp 2 (fun i ↦ P.eval (lam i))) hmem

/-- Orthogonality of the discrete LSE residual to every polynomial of degree at most `D`. -/
theorem sum_sub_lsePolyDisc_mul_eq_zero {n : ℕ} (D : ℕ) (lam : Fin n → ℝ) (f : ℝ → ℝ)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) :
    ∑ i : Fin n, (f (lam i) - (lsePolyDisc D lam f).eval (lam i)) * P.eval (lam i) = 0 := by
  let c : EuclideanSpace ℝ (Fin (D + 1)) := (coeffToDegreeLEEquiv D).symm ⟨P, hP⟩
  have hc : evalPolyEuclideanLin D lam c = WithLp.toLp 2 (fun i ↦ P.eval (lam i)) := by
    ext i
    simp [evalPolyEuclideanLin, c]
  have hmem : WithLp.toLp 2 (fun i ↦ P.eval (lam i)) ∈ polyEvalSubspace D lam := ⟨c, hc⟩
  have horth : inner ℝ
      (WithLp.toLp 2 (f ∘ lam) -
        (polyEvalSubspace D lam).starProjection (WithLp.toLp 2 (f ∘ lam)))
      (WithLp.toLp 2 (fun i ↦ P.eval (lam i))) = 0 :=
    Submodule.starProjection_inner_eq_zero (K := polyEvalSubspace D lam)
      (WithLp.toLp 2 (f ∘ lam)) (WithLp.toLp 2 (fun i ↦ P.eval (lam i))) hmem
  rw [← eval_lsePolyDisc_eq_starProjection] at horth
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at horth
  simpa [dotProduct, mul_comm] using horth

/-- Exact evaluation reproduction of `lsePolyDisc D lam` on polynomials of degree at most `D`. -/
theorem eval_lsePolyDisc_of_mem_degreeLE {n : ℕ} (D : ℕ) (lam : Fin n → ℝ)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) (i : Fin n) :
    (lsePolyDisc D lam (fun x ↦ P.eval x)).eval (lam i) = P.eval (lam i) := by
  let c : EuclideanSpace ℝ (Fin (D + 1)) := (coeffToDegreeLEEquiv D).symm ⟨P, hP⟩
  have hc : evalPolyEuclideanLin D lam c = WithLp.toLp 2 (fun j ↦ P.eval (lam j)) := by
    ext j; simp [evalPolyEuclideanLin, c]
  have hmem : WithLp.toLp 2 (fun j ↦ P.eval (lam j)) ∈ polyEvalSubspace D lam := ⟨c, hc⟩
  have heq : WithLp.toLp 2 (fun j ↦ (lsePolyDisc D lam (fun x ↦ P.eval x)).eval (lam j)) =
      WithLp.toLp 2 (fun j ↦ P.eval (lam j)) := by
    rw [eval_lsePolyDisc_eq_starProjection]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  exact congr_fun (congr_arg WithLp.ofLp heq) i

@[simp] theorem polyApproxErrorDisc_eval_of_mem_degreeLE {n : ℕ} (D : ℕ) (lam : Fin n → ℝ)
    {P : ℝ[X]} (hP : P ∈ Polynomial.degreeLE ℝ D) :
    polyApproxErrorDisc D lam (fun x ↦ P.eval x) = 0 := by
  rw [polyApproxErrorDisc_def]
  have h0 : (fun i ↦ (lsePolyDisc D lam (fun x ↦ P.eval x)).eval (lam i) - P.eval (lam i)) = 0 := by
    ext i
    simp [eval_lsePolyDisc_of_mem_degreeLE D lam hP i]
  simp [h0]

/-- Target output `Y = U diag(f(λ)) Uᵀ X W` of a one-layer linear graph convolution layer
(`def:graph-convolution-layer-construction-error`). -/
def targetLayerOutput {n m c : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ) (f : ℝ → ℝ) :
    Matrix (Fin n) (Fin c) ℝ :=
  U * Matrix.diagonal (f ∘ lam) * Uᵀ * X * W

@[simp] theorem targetLayerOutput_def {n m c : ℕ} (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ)
    (f : ℝ → ℝ) :
    targetLayerOutput U lam X W f = U * Matrix.diagonal (f ∘ lam) * Uᵀ * X * W := by rfl

/-- Construction error `ξ = ‖U diag(T_{0:D}(λ; f) - f(λ)) Uᵀ X W‖_F` of a graph convolution layer
(`eq:graph-convolution-layer-construction-error`). -/
noncomputable def gnnConstructionError {n m c : ℕ} (D : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ)
    (f : ℝ → ℝ) : ℝ :=
  ‖U * Matrix.diagonal (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i)) * Uᵀ * X * W‖

theorem gnnConstructionError_def {n m c : ℕ} (D : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ)
    (f : ℝ → ℝ) :
    gnnConstructionError D U lam X W f =
      ‖U * Matrix.diagonal (fun i ↦ (lsePolyDisc D lam f).eval (lam i) - f (lam i)) *
        Uᵀ * X * W‖ := by rfl

/-- Nonnegativity of `gnnConstructionError D U lam X W f`. -/
theorem gnnConstructionError_nonneg {n m c : ℕ} (D : ℕ) (U : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) (X : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin m) (Fin c) ℝ)
    (f : ℝ → ℝ) :
    0 ≤ gnnConstructionError D U lam X W f :=
  norm_nonneg _

end Papers.arxiv_2404_15354
