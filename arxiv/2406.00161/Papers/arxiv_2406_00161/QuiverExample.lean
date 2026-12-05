module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanpeng Gao, Shengda Liu, Yu-Zhe Liu,
   Yucheng Wang, "Normed modules and The Stieltjes integrations of functions defined on
   finite-dimensional algebras", arXiv:2406.00161v1, https://arxiv.org/abs/2406.00161.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00161.AlgebraIntegrals
public import Papers.arxiv_2406_00161.QuiverAlgebras
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Categorical, Zero-Extended, and Bochner Integrals on Quiver Algebras

This module formalizes the analytic and measure-theoretic results of Section 3.3 (`Example 3.7` /
`examp`, equations `(3.4)`–`(3.6)`, and `Remark 3.8`) of Gao, Liu, Liu, and Wang
(`arXiv:2406.00161v1`) on the 5-dimensional quiver algebras `QuiverAlgA` ($A =
\mathbb{R}\mathcal{Q}/\langle a - a^2 \rangle$) and `QuiverAlgB` ($B = \mathbb{R}\mathcal{P}$)
imported from `Papers.«arxiv-2406.00161».QuiverAlgebras`:

1. **Transformation of integration regions (`Example 3.7`, `main.tex:1176–1186`)**:
   the unit cubes $\mathbb{I}_A = [0,1]^5 \subseteq A$ (`quiverUnitBoxA`) and
   $\mathbb{I}_B = [0,1]^5 \subseteq B$ (`quiverUnitBoxB`), the ambient box
   $I = [0,1]e_1 + [0,1]e_2 + [-1,1]a + [0,1]b + [-1,1]ab \subseteq A$ (`quiverAmbientBoxI`),
   and strict injective inclusion $\varpi(\mathbb{I}_B) \subsetneq I$.
2. **Induced Lebesgue measures and $|\det \mathbf{J}| = 1$ invariance**:
   `quiverMeasureA` and `quiverMeasureB`, together with `measurePreserving_quiverAlgIsoInv`
   deduced from `det_jacobian_quiverAlgIsoInv` and
   `Real.map_linearMap_volume_pi_eq_smul_volume_pi`.
3. **Categorical and zero-extended ambient-box integrals (`examp:int 1`–`3`)**:
   `example_3_7_categorical_integrals` and `example_3_7_ambient_box_zero_extended_integrals`
   evaluating $(\mathscr{A}_A^1)\int_{\mathbb{I}_A} f\,d\mu$,
   $(\mathscr{A}_B^1)\int_{\mathbb{I}_B} (f \circ \varpi)\,d\mu$, the zero-extended integral of
   $f|_{\mathbb{I}_A}$ over $I$, and the `extendPushforward` integral of $f \circ \varpi$ over $I$
   all to $3 / 2$.
4. **Vector-valued Bochner integrals and coordinate-sum augmentations (`Remark 3.8`)**:
   parametric $[u, v]^5$ Bochner integrals in `QuiverAlgA` and `QuiverAlgB`
   (`remark_3_8_bochner_quiverAlgA_param`, `remark_3_8_bochner_quiverAlgB_param`) and the
   specialization at $(u, v) = (0, 1)$ giving
   $\frac{1}{2}e_1 + \frac{1}{2}e_2 + \frac{1}{2}b \in A$, $\frac{1}{2}\varepsilon_2 + \beta \in B$,
   and common coordinate-sum value $3 / 2$ (`remark_3_8_bochner_and_coordSum`).

All declarations are placed inside `namespace Papers.«arxiv-2406.00161»`.
-/

public section

namespace Papers.arxiv_2406_00161

open scoped CategoryTheory NNReal ENNReal MeasureTheory BigOperators Matrix
open MeasureTheory MeasureTheory.Measure Set Function NormedSpace

section RegionsAndLebesgueMeasures

/-- Parametric coordinate cube $[u, v]_A \subseteq A$ (`Example 3.7` & `Remark 3.8`). -/
def quiverBoxA (u v : ℝ) : Set QuiverAlgA :=
  {x : QuiverAlgA | x.e1 ∈ Icc u v ∧ x.e2 ∈ Icc u v ∧ x.a ∈ Icc u v ∧
    x.b ∈ Icc u v ∧ x.ab ∈ Icc u v}

/-- Parametric coordinate cube $[u, v]_B \subseteq B$ (`Example 3.7` & `Remark 3.8`). -/
def quiverBoxB (u v : ℝ) : Set QuiverAlgB :=
  {r : QuiverAlgB | r.eps1 ∈ Icc u v ∧ r.eps2 ∈ Icc u v ∧ r.eps3 ∈ Icc u v ∧
    r.alpha ∈ Icc u v ∧ r.beta ∈ Icc u v}

/-- Unit integration cube $\mathbb{I}_A = [0, 1]_A \subseteq A$ (`Example 3.7 (1)`). -/
def quiverUnitBoxA : Set QuiverAlgA := quiverBoxA 0 1

/-- Unit integration cube $\mathbb{I}_B = [0, 1]_B \subseteq B$ (`Example 3.7 (2)`). -/
def quiverUnitBoxB : Set QuiverAlgB := quiverBoxB 0 1

/-- Parametric ambient box $W_{u,v} = [u,v]e_1 + [u,v]e_2 + [-(v-u), v-u]a + [u,v]b +
[-(v-u), v-u]ab \subseteq A$ (`Remark 3.8`, `main.tex:1229`). -/
def quiverRegionW (u v : ℝ) : Set QuiverAlgA :=
  {x : QuiverAlgA | x.e1 ∈ Icc u v ∧ x.e2 ∈ Icc u v ∧ x.a ∈ Icc (-(v - u)) (v - u) ∧
    x.b ∈ Icc u v ∧ x.ab ∈ Icc (-(v - u)) (v - u)}

/-- Ambient box $I = W_{0,1} = [0,1]e_1 + [0,1]e_2 + [-1,1]a + [0,1]b + [-1,1]ab \subseteq A$
(`Example 3.7 (2)`, `main.tex:1184–1185`). -/
def quiverAmbientBoxI : Set QuiverAlgA := quiverRegionW 0 1

@[simp] theorem quiverAmbientBoxI_eq_regionW : quiverAmbientBoxI = quiverRegionW 0 1 := by rfl

/-- Scalar integrand $f : A \to \mathbb{R}$ sending $k_1 e_1 + k_2 e_2 + k_3 a + k_4 b + k_5 ab
\mapsto k_1 + k_2 + k_4$ (`Example 3.7 (1)`, `main.tex:1153`). -/
def quiverIntegrandA (x : QuiverAlgA) : ℝ := x.e1 + x.e2 + x.b

/-- Pulled-back scalar integrand $f \circ \varpi : B \to \mathbb{R}$ sending $r \mapsto r_3 + r_2
+ r_5$ (`Example 3.7 (2)`, `main.tex:1187–1188`). -/
def quiverIntegrandB (r : QuiverAlgB) : ℝ := quiverIntegrandA (quiverAlgIsoInv r)

@[simp] theorem quiverIntegrandA_apply (x : QuiverAlgA) :
    quiverIntegrandA x = x.e1 + x.e2 + x.b := by rfl

@[simp] theorem quiverIntegrandB_apply (r : QuiverAlgB) :
    quiverIntegrandB r = r.eps3 + r.eps2 + r.beta := by
  rw [quiverIntegrandB, quiverIntegrandA, quiverAlgIsoInv_apply]

/-- **Example 3.7 (Region Transformation)**: If all coordinates of `r : QuiverAlgB` lie in
$[0, 1]$, then $\varpi(r) \in I = W_{0,1}$. -/
theorem quiverAlgIsoInv_mem_cube {r : QuiverAlgB}
    (hr1 : r.eps1 ∈ Icc (0 : ℝ) 1) (hr2 : r.eps2 ∈ Icc (0 : ℝ) 1)
    (hr3 : r.eps3 ∈ Icc (0 : ℝ) 1) (hr4 : r.alpha ∈ Icc (0 : ℝ) 1)
    (hr5 : r.beta ∈ Icc (0 : ℝ) 1) :
    (quiverAlgIsoInv r).e1 ∈ Icc (0 : ℝ) 1 ∧ (quiverAlgIsoInv r).e2 ∈ Icc (0 : ℝ) 1 ∧
      (quiverAlgIsoInv r).a ∈ Icc (-1 : ℝ) 1 ∧ (quiverAlgIsoInv r).b ∈ Icc (0 : ℝ) 1 ∧
      (quiverAlgIsoInv r).ab ∈ Icc (-1 : ℝ) 1 := by
  simp only [quiverAlgIsoInv_apply]
  exact ⟨hr3, hr2, ⟨by linarith [hr1.1, hr3.2], by linarith [hr1.2, hr3.1]⟩,
    hr5, ⟨by linarith [hr4.1, hr5.2], by linarith [hr4.2, hr5.1]⟩⟩

/-- Parametric inclusion $\varpi([u, v]_B) \subseteq W_{u,v}$, specialization $\varpi(\mathbb{I}_B)
\subseteq I$, inclusion $\mathbb{I}_A \subseteq I$, and strictness $\varpi(\mathbb{I}_B) \subsetneq
I$ (`Example 3.7`, `main.tex:1180–1186`). -/
theorem quiverAlgIsoInv_mapsTo_ambientBoxI :
    (∀ u v : ℝ, MapsTo quiverAlgIsoInv (quiverBoxB u v) (quiverRegionW u v)) ∧
      MapsTo quiverAlgIsoInv quiverUnitBoxB quiverAmbientBoxI ∧
      quiverUnitBoxA ⊆ quiverAmbientBoxI ∧ Injective quiverAlgIsoInv ∧
      ∃ x ∈ quiverAmbientBoxI, x ∉ quiverAlgIsoInv '' quiverUnitBoxB := by
  have hparam : ∀ u v : ℝ, MapsTo quiverAlgIsoInv (quiverBoxB u v) (quiverRegionW u v) := by
    rintro u v r ⟨hr1, hr2, hr3, hr4, hr5⟩
    simp only [quiverRegionW, mem_ofPred_eq, quiverAlgIsoInv_apply]
    exact ⟨hr3, hr2, ⟨by linarith [hr1.1, hr3.2], by linarith [hr1.2, hr3.1]⟩,
      hr5, ⟨by linarith [hr4.1, hr5.2], by linarith [hr4.2, hr5.1]⟩⟩
  have hunit : MapsTo quiverAlgIsoInv quiverUnitBoxB quiverAmbientBoxI := by
    intro r hr; simpa [quiverUnitBoxB, quiverAmbientBoxI, sub_zero] using hparam 0 1 hr
  have hsub : quiverUnitBoxA ⊆ quiverAmbientBoxI := by
    rintro x ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, ⟨by linarith [h3.1], by linarith [h3.2]⟩, h4,
      ⟨by linarith [h5.1], by linarith [h5.2]⟩⟩
  refine ⟨hparam, hunit, hsub, quiverAlgIsoInv.injective, ⟨1, 0, 1, 0, 0⟩, ?_, ?_⟩
  · simp [quiverAmbientBoxI, quiverRegionW]
  · rintro ⟨r, ⟨hr1, _, _, _, _⟩, heq⟩
    have he1 : (quiverAlgIsoInv r).e1 = 1 := congrArg QuiverAlgA.e1 heq
    have ha : (quiverAlgIsoInv r).a = 1 := congrArg QuiverAlgA.a heq
    simp only [quiverAlgIsoInv_apply] at he1 ha
    linarith [hr1.2]

/-- Measurable equivalence `QuiverAlgA ≃ᵐ (Fin 5 → ℝ)` induced by `quiverAlgACLM`. -/
noncomputable def quiverMeasurableEquivA : QuiverAlgA ≃ᵐ (Fin 5 → ℝ) :=
  quiverAlgACLM.toHomeomorph.toMeasurableEquiv

/-- Measurable equivalence `QuiverAlgB ≃ᵐ (Fin 5 → ℝ)` induced by `quiverAlgBCLM`. -/
noncomputable def quiverMeasurableEquivB : QuiverAlgB ≃ᵐ (Fin 5 → ℝ) :=
  quiverAlgBCLM.toHomeomorph.toMeasurableEquiv

@[simp] theorem quiverMeasurableEquivA_apply (x : QuiverAlgA) :
    quiverMeasurableEquivA x = quiverAlgAEquivFun x := by
  change quiverAlgACLM x = quiverAlgAEquivFun x; exact quiverAlgACLM_apply x
@[simp] theorem quiverMeasurableEquivA_symm_apply (f : Fin 5 → ℝ) :
    quiverMeasurableEquivA.symm f = quiverAlgAEquivFun.symm f := by
  change quiverAlgACLM.symm f = quiverAlgAEquivFun.symm f; exact quiverAlgACLM_symm_apply f
@[simp] theorem quiverMeasurableEquivB_apply (r : QuiverAlgB) :
    quiverMeasurableEquivB r = quiverAlgBEquivFun r := by
  change quiverAlgBCLM r = quiverAlgBEquivFun r; exact quiverAlgBCLM_apply r
@[simp] theorem quiverMeasurableEquivB_symm_apply (f : Fin 5 → ℝ) :
    quiverMeasurableEquivB.symm f = quiverAlgBEquivFun.symm f := by
  change quiverAlgBCLM.symm f = quiverAlgBEquivFun.symm f; exact quiverAlgBCLM_symm_apply f

/-- Induced 5-dimensional Lebesgue measure on `QuiverAlgA` via `basisQuiverAlgA`. -/
noncomputable def quiverMeasureA : Measure QuiverAlgA :=
  Measure.map quiverMeasurableEquivA.symm volume

/-- Induced 5-dimensional Lebesgue measure on `QuiverAlgB` via `basisQuiverAlgB`. -/
noncomputable def quiverMeasureB : Measure QuiverAlgB :=
  Measure.map quiverMeasurableEquivB.symm volume

private theorem quiverBoxA_eq_symm_image (u v : ℝ) :
    quiverBoxA u v = quiverMeasurableEquivA.symm '' (univ.pi fun _ : Fin 5 ↦ Icc u v) := by
  ext x; constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨quiverAlgAEquivFun x, ?_, ?_⟩
    · intro i _; fin_cases i <;> simpa using ‹_›
    · rw [quiverMeasurableEquivA_symm_apply]; exact quiverAlgAEquivFun.symm_apply_apply x
  · rintro ⟨f, hf, rfl⟩
    have h := fun i : Fin 5 ↦ hf i (mem_univ i)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h 0, h 1, h 2, h 3, h 4]

private theorem quiverBoxB_eq_symm_image (u v : ℝ) :
    quiverBoxB u v = quiverMeasurableEquivB.symm '' (univ.pi fun _ : Fin 5 ↦ Icc u v) := by
  ext r; constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    refine ⟨quiverAlgBEquivFun r, ?_, ?_⟩
    · intro i _; fin_cases i <;> simpa using ‹_›
    · rw [quiverMeasurableEquivB_symm_apply]; exact quiverAlgBEquivFun.symm_apply_apply r
  · rintro ⟨f, hf, rfl⟩
    have h := fun i : Fin 5 ↦ hf i (mem_univ i)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h 0, h 1, h 2, h 3, h 4]

private theorem measurableSet_quiverBoxA (u v : ℝ) : MeasurableSet (quiverBoxA u v) := by
  rw [quiverBoxA_eq_symm_image]
  exact quiverMeasurableEquivA.symm.measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

private theorem measurableSet_quiverBoxB (u v : ℝ) : MeasurableSet (quiverBoxB u v) := by
  rw [quiverBoxB_eq_symm_image]
  exact quiverMeasurableEquivB.symm.measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)

private theorem measurableSet_quiverAmbientBoxI : MeasurableSet quiverAmbientBoxI := by
  have heq : quiverAmbientBoxI = quiverMeasurableEquivA.symm ''
      (univ.pi ![Icc (0 : ℝ) 1, Icc 0 1, Icc (-1) 1, Icc 0 1, Icc (-1) 1]) := by
    ext x; constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩
      refine ⟨quiverAlgAEquivFun x, ?_, ?_⟩
      · intro i _
        fin_cases i
        · simpa using h0
        · simpa using h1
        · simpa [sub_zero] using h2
        · simpa using h3
        · simpa [sub_zero] using h4
      · rw [quiverMeasurableEquivA_symm_apply]; exact quiverAlgAEquivFun.symm_apply_apply x
    · rintro ⟨f, hf, rfl⟩
      have h := fun i : Fin 5 ↦ hf i (mem_univ i)
      simp only [quiverAmbientBoxI, quiverRegionW, sub_zero, mem_ofPred_eq,
        quiverMeasurableEquivA_symm_apply, quiverAlgAEquivFun_symm_apply]
      exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  rw [heq]
  exact quiverMeasurableEquivA.symm.measurableEmbedding.measurableSet_image.mpr
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc)

/-- Measurable equivalence `QuiverAlgB ≃ᵐ QuiverAlgA` induced by `quiverAlgIsoInv` ($\varpi$). -/
noncomputable def quiverIsoInvMeasurableEquiv : QuiverAlgB ≃ᵐ QuiverAlgA :=
  (quiverAlgIsoInv.toLinearEquiv.toContinuousLinearEquiv).toHomeomorph.toMeasurableEquiv

@[simp] theorem quiverIsoInvMeasurableEquiv_apply (r : QuiverAlgB) :
    quiverIsoInvMeasurableEquiv r = quiverAlgIsoInv r := by rfl

/-- **Lebesgue Measure Preservation of $\varpi : B \to A$ (`Remark 3.8`, $|\det \mathbf{J}| = 1$)**:
Because $\det(\mathbf{J}) = 1$, `quiverAlgIsoInv` preserves `quiverMeasureB` and
`quiverMeasureA`. -/
theorem measurePreserving_quiverAlgIsoInv :
    MeasurePreserving quiverIsoInvMeasurableEquiv quiverMeasureB quiverMeasureA := by
  let L : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    quiverAlgAEquivFun.toLinearMap.comp
      (quiverAlgIsoInv.toLinearMap.comp quiverAlgBEquivFun.symm.toLinearMap)
  have hmat : LinearMap.toMatrix' L =
      LinearMap.toMatrix basisQuiverAlgB basisQuiverAlgA quiverAlgIsoInv.toLinearMap := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L, LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply,
        ← Module.Basis.equivFun_apply]
  have hdet : LinearMap.det L = 1 := by
    rw [← LinearMap.det_toMatrix' L, hmat, det_jacobian_quiverAlgIsoInv]
  have hmapL : Measure.map L volume = volume := by
    rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi (by rw [hdet]; exact one_ne_zero), hdet]
    simp
  refine ⟨quiverIsoInvMeasurableEquiv.measurable, ?_⟩
  rw [quiverMeasureB, Measure.map_map quiverIsoInvMeasurableEquiv.measurable
    quiverMeasurableEquivB.symm.measurable, quiverMeasureA]
  have hcomp : (quiverIsoInvMeasurableEquiv ∘ quiverMeasurableEquivB.symm :
      (Fin 5 → ℝ) → QuiverAlgA) = quiverMeasurableEquivA.symm ∘ L := by
    ext f <;> simp [L]
  rw [hcomp, ← Measure.map_map quiverMeasurableEquivA.symm.measurable
    L.continuous_of_finiteDimensional.measurable, hmapL]

end RegionsAndLebesgueMeasures

section Example37Integrals

private theorem integral_Icc_const (u v : ℝ) (huv : u ≤ v) :
    (∫ _ : ℝ in Icc u v, (1 : ℝ)) = v - u := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]

private theorem integral_Icc_id (u v : ℝ) (huv : u ≤ v) :
    (∫ t : ℝ in Icc u v, t) = (v ^ 2 - u ^ 2) / 2 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv, integral_id]

private theorem setIntegral_pi_coord (u v : ℝ) (huv : u ≤ v) (k : Fin 5) :
    (∫ x : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc u v), x k) =
      (v - u) ^ 4 * ((v ^ 2 - u ^ 2) / 2) := by
  let μI : Measure ℝ := volume.restrict (Icc u v)
  have hpi : (volume : Measure (Fin 5 → ℝ)).restrict (univ.pi fun _ : Fin 5 ↦ Icc u v) =
      Measure.pi (fun _ : Fin 5 ↦ μI) := by rw [volume_pi, Measure.restrict_pi_pi]
  have hprod : ∀ x : Fin 5 → ℝ,
      x k = ∏ i : Fin 5, (if i = k then x i else (1 : ℝ)) := fun x ↦ by
    simp [Finset.prod_ite_eq']
  rw [hpi]; simp_rw [hprod]
  rw [integral_fin_nat_prod_eq_prod (μ := fun _ : Fin 5 ↦ μI)
    (fun i (t : ℝ) ↦ if i = k then t else (1 : ℝ))]
  have hfac : ∀ i : Fin 5, (∫ t : ℝ, (if i = k then t else (1 : ℝ)) ∂μI) =
      if i = k then (v ^ 2 - u ^ 2) / 2 else v - u := by
    intro i
    by_cases hik : i = k
    · simp [hik, μI, integral_Icc_id u v huv]
    · simp [hik, μI, integral_Icc_const u v huv]
  simp_rw [hfac]
  simp [Finset.prod_ite, Finset.filter_eq', Finset.filter_ne']; ring

private theorem integrableOn_pi_coord (u v : ℝ) (k : Fin 5) :
    IntegrableOn (fun x : Fin 5 → ℝ ↦ x k) (univ.pi fun _ : Fin 5 ↦ Icc u v) volume :=
  ContinuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (continuous_apply k).continuousOn

private theorem volume_pi_Icc_ne_top (u v : ℝ) :
    volume (univ.pi fun _ : Fin 5 ↦ Icc u v) ≠ ∞ := by
  rw [volume_pi_pi]
  exact ENNReal.prod_ne_top fun _ _ ↦ Real.volume_Icc ▸ ENNReal.ofReal_ne_top

/-- **Example 3.7 (`examp:int 1` & `examp:int 2`, `main.tex:1155–1194`)**:
Exact evaluation of the categorical integrals over $\mathbb{I}_A = [0, 1]^5 \subseteq A$ and
$\mathbb{I}_B = [0, 1]^5 \subseteq B$:
$$(\mathscr{A}_A^1)\int_{\mathbb{I}_A} f \, d\mu = \frac{3}{2} =
(\mathscr{A}_B^1)\int_{\mathbb{I}_B} (f \circ \varpi) \, d\mu.$$ -/
theorem example_3_7_categorical_integrals :
    let I5 := SubdivisionMeasureSpace.lebesgue 0 (1 / 2) 1 (by norm_num) (by norm_num)
    (∀ r : QuiverAlgB, quiverIntegrandB r = r.eps3 + r.eps2 + r.beta) ∧
      ((∫ x : I5.Cube 5, quiverIntegrandA (algebraCoordPoint basisQuiverAlgA (fun i ↦ (x i : ℝ)))
        ∂(I5.cubeMeasure 5)) = 3 / 2) ∧
      ((∫ r : I5.Cube 5, quiverIntegrandB (algebraCoordPoint basisQuiverAlgB (fun i ↦ (r i : ℝ)))
        ∂(I5.cubeMeasure 5)) = 3 / 2) ∧
      (∃ (fA_Lp : Lp ℝ 1 (I5.cubeMeasure 5)) (fB_Lp : Lp ℝ 1 (I5.cubeMeasure 5)),
        (∀ᵐ x ∂(I5.cubeMeasure 5),
          fA_Lp x = quiverIntegrandA (algebraCoordPoint basisQuiverAlgA (fun i ↦ (x i : ℝ)))) ∧
        (∀ᵐ r ∂(I5.cubeMeasure 5),
          fB_Lp r = quiverIntegrandB (algebraCoordPoint basisQuiverAlgB (fun i ↦ (r i : ℝ)))) ∧
        categoricalIntegralValue I5 quiverAugA 5 fA_Lp = 3 / 2 ∧
        categoricalIntegralValue I5 quiverAugB 5 fB_Lp = 3 / 2) := by
  intro I5
  have hfA_coord : ∀ x : I5.Cube 5,
      quiverIntegrandA (algebraCoordPoint basisQuiverAlgA (fun i ↦ (x i : ℝ))) =
        (x 0 : ℝ) + ((x 1 : ℝ) + (x 3 : ℝ)) := by
    intro x; simp [algebraCoordPoint_def, Fin.sum_univ_five]; ring
  have hfB_coord : ∀ r : I5.Cube 5,
      quiverIntegrandB (algebraCoordPoint basisQuiverAlgB (fun i ↦ (r i : ℝ))) =
        (r 2 : ℝ) + ((r 1 : ℝ) + (r 4 : ℝ)) := by
    intro r; simp [algebraCoordPoint_def, Fin.sum_univ_five]; ring
  have hint : ∀ k : Fin 5,
      Integrable (fun x : I5.Cube 5 ↦ (x k : ℝ)) (I5.cubeMeasure 5) := fun k ↦
    (continuous_subtype_val.comp (continuous_apply k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hprob : IsProbabilityMeasure I5.measure := ⟨by
    change (volume.comap (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) univ = 1
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Subtype.coe_image_univ,
      Real.volume_Icc]
    norm_num⟩
  have hcoord : ∀ k : Fin 5, (∫ x : I5.Cube 5, (x k : ℝ) ∂(I5.cubeMeasure 5)) = 1 / 2 := by
    intro k
    have hmp : MeasurePreserving (fun x : I5.Cube 5 ↦ x k) (I5.cubeMeasure 5) I5.measure :=
      measurePreserving_eval (fun _ : Fin 5 ↦ I5.measure) k
    have hae : AEStronglyMeasurable (fun t : Icc I5.leftEnd I5.rightEnd ↦ (t : ℝ))
        (Measure.map (fun x : I5.Cube 5 ↦ x k) (I5.cubeMeasure 5)) := by
      rw [hmp.map_eq]; exact continuous_subtype_val.aestronglyMeasurable
    rw [← integral_map hmp.measurable.aemeasurable hae, hmp.map_eq]
    change (∫ t : Icc (0 : ℝ) 1, (t : ℝ) ∂(volume.comap Subtype.val)) = 1 / 2
    have hEmb : MeasurableEmbedding (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [← integral_map (f := fun y : ℝ ↦ y) hEmb.measurable.aemeasurable aestronglyMeasurable_id,
      hEmb.map_comap, Subtype.range_coe, integral_Icc_id 0 1 (by norm_num)]
    norm_num
  have hintA : Integrable (fun x : I5.Cube 5 ↦
      quiverIntegrandA (algebraCoordPoint basisQuiverAlgA (fun i ↦ (x i : ℝ))))
      (I5.cubeMeasure 5) :=
    ((hint 0).add ((hint 1).add (hint 3))).congr (ae_of_all _ fun x ↦ (hfA_coord x).symm)
  have hintB : Integrable (fun r : I5.Cube 5 ↦
      quiverIntegrandB (algebraCoordPoint basisQuiverAlgB (fun i ↦ (r i : ℝ))))
      (I5.cubeMeasure 5) :=
    ((hint 2).add ((hint 1).add (hint 4))).congr (ae_of_all _ fun r ↦ (hfB_coord r).symm)
  have hvalA : (∫ x : I5.Cube 5,
      quiverIntegrandA (algebraCoordPoint basisQuiverAlgA (fun i ↦ (x i : ℝ)))
        ∂(I5.cubeMeasure 5)) = 3 / 2 := by
    have h013 : (∫ x : I5.Cube 5, ((x 0 : ℝ) + ((x 1 : ℝ) + (x 3 : ℝ))) ∂(I5.cubeMeasure 5)) =
        (∫ x : I5.Cube 5, (x 0 : ℝ) ∂(I5.cubeMeasure 5)) +
          (∫ x : I5.Cube 5, ((x 1 : ℝ) + (x 3 : ℝ)) ∂(I5.cubeMeasure 5)) :=
      integral_add (hint 0) ((hint 1).add (hint 3))
    have h13 : (∫ x : I5.Cube 5, ((x 1 : ℝ) + (x 3 : ℝ)) ∂(I5.cubeMeasure 5)) =
        (∫ x : I5.Cube 5, (x 1 : ℝ) ∂(I5.cubeMeasure 5)) +
          (∫ x : I5.Cube 5, (x 3 : ℝ) ∂(I5.cubeMeasure 5)) :=
      integral_add (hint 1) (hint 3)
    rw [integral_congr_ae (ae_of_all _ hfA_coord), h013, h13, hcoord 0, hcoord 1, hcoord 3]
    norm_num
  have hvalB : (∫ r : I5.Cube 5,
      quiverIntegrandB (algebraCoordPoint basisQuiverAlgB (fun i ↦ (r i : ℝ)))
        ∂(I5.cubeMeasure 5)) = 3 / 2 := by
    have h214 : (∫ r : I5.Cube 5, ((r 2 : ℝ) + ((r 1 : ℝ) + (r 4 : ℝ))) ∂(I5.cubeMeasure 5)) =
        (∫ r : I5.Cube 5, (r 2 : ℝ) ∂(I5.cubeMeasure 5)) +
          (∫ r : I5.Cube 5, ((r 1 : ℝ) + (r 4 : ℝ)) ∂(I5.cubeMeasure 5)) :=
      integral_add (hint 2) ((hint 1).add (hint 4))
    have h14 : (∫ r : I5.Cube 5, ((r 1 : ℝ) + (r 4 : ℝ)) ∂(I5.cubeMeasure 5)) =
        (∫ r : I5.Cube 5, (r 1 : ℝ) ∂(I5.cubeMeasure 5)) +
          (∫ r : I5.Cube 5, (r 4 : ℝ) ∂(I5.cubeMeasure 5)) :=
      integral_add (hint 1) (hint 4)
    rw [integral_congr_ae (ae_of_all _ hfB_coord), h214, h14, hcoord 2, hcoord 1, hcoord 4]
    norm_num
  have hmemA := memLp_one_iff_integrable.mpr hintA
  have hmemB := memLp_one_iff_integrable.mpr hintB
  refine ⟨quiverIntegrandB_apply, hvalA, hvalB, hmemA.toLp _, hmemB.toLp _, hmemA.coeFn_toLp,
    hmemB.coeFn_toLp, ?_, ?_⟩
  · rw [categoricalIntegralValue_eq_integral, integral_congr_ae hmemA.coeFn_toLp, hvalA]
  · rw [categoricalIntegralValue_eq_integral, integral_congr_ae hmemB.coeFn_toLp, hvalB]

/-- Pushforward zero-extension of $f \circ \varpi|_{\mathbb{I}_B}$ along $\varpi|_{\mathbb{I}_B}
: \mathbb{I}_B \to A$ via `extendPushforward` (`Example 3.7`, Eq. `(3.6)`). -/
noncomputable def quiverPushforwardIntegrandB : QuiverAlgA → ℝ :=
  extendPushforward (fun r : quiverUnitBoxB ↦ quiverAlgIsoInv r.1) (fun r ↦ quiverIntegrandB r.1)

/-- **Example 3.7 (`examp:int 3`, `main.tex:1196–1211`) — Zero-Extended Integrals over Ambient
Box $I$**:
1. Extending $f|_{\mathbb{I}_A}$ by `0` outside $\mathbb{I}_A$ (`quiverUnitBoxA.indicator
   quiverIntegrandA`) and integrating over $I = W_{0,1}$ (`quiverAmbientBoxI`) yields `3 / 2`.
2. Extending $f \circ \varpi|_{\mathbb{I}_B}$ along $\varpi|_{\mathbb{I}_B} : \mathbb{I}_B \to A$
   via `extendPushforward` and integrating over $I$ (using $|\det \mathbf{J}| = 1$) yields `3 / 2`.
-/
theorem example_3_7_ambient_box_zero_extended_integrals :
    let fZeroExtA : QuiverAlgA → ℝ := quiverUnitBoxA.indicator quiverIntegrandA
    (∫ x in quiverAmbientBoxI, fZeroExtA x ∂quiverMeasureA) = 3 / 2 ∧
      (∫ x : QuiverAlgA, fZeroExtA x ∂quiverMeasureA) = 3 / 2 ∧
      (∫ x in quiverAmbientBoxI, quiverPushforwardIntegrandB x ∂quiverMeasureA) = 3 / 2 ∧
      (∫ x : QuiverAlgA, quiverPushforwardIntegrandB x ∂quiverMeasureA) = 3 / 2 := by
  intro fZeroExtA
  have hboxA : (∫ x in quiverUnitBoxA, quiverIntegrandA x ∂quiverMeasureA) = 3 / 2 := by
    rw [quiverMeasureA, setIntegral_map_equiv quiverMeasurableEquivA.symm]
    have hpre : quiverMeasurableEquivA.symm ⁻¹' quiverUnitBoxA =
        univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1) := by
      rw [quiverUnitBoxA, quiverBoxA_eq_symm_image,
        preimage_image_eq _ quiverMeasurableEquivA.symm.injective]
    rw [hpre]
    have heval : ∀ f : Fin 5 → ℝ,
        quiverIntegrandA (quiverMeasurableEquivA.symm f) = f 0 + (f 1 + f 3) := by
      intro f; simp [quiverIntegrandA]; ring
    simp_rw [heval]
    have h013 : (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1),
          (f 0 + (f 1 + f 3))) =
        (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), f 0) +
          (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), (f 1 + f 3)) :=
      integral_add (integrableOn_pi_coord 0 1 0)
        ((integrableOn_pi_coord 0 1 1).add (integrableOn_pi_coord 0 1 3))
    have h13 : (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), (f 1 + f 3)) =
        (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), f 1) +
          (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), f 3) :=
      integral_add (integrableOn_pi_coord 0 1 1) (integrableOn_pi_coord 0 1 3)
    rw [h013, h13, setIntegral_pi_coord 0 1 (by norm_num) 0,
      setIntegral_pi_coord 0 1 (by norm_num) 1, setIntegral_pi_coord 0 1 (by norm_num) 3]
    norm_num
  have hboxB : (∫ r in quiverUnitBoxB, quiverIntegrandB r ∂quiverMeasureB) = 3 / 2 := by
    rw [quiverMeasureB, setIntegral_map_equiv quiverMeasurableEquivB.symm]
    have hpre : quiverMeasurableEquivB.symm ⁻¹' quiverUnitBoxB =
        univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1) := by
      rw [quiverUnitBoxB, quiverBoxB_eq_symm_image,
        preimage_image_eq _ quiverMeasurableEquivB.symm.injective]
    rw [hpre]
    have heval : ∀ f : Fin 5 → ℝ,
        quiverIntegrandB (quiverMeasurableEquivB.symm f) = f 2 + (f 1 + f 4) := by
      intro f; simp; ring
    simp_rw [heval]
    have h214 : (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1),
          (f 2 + (f 1 + f 4))) =
        (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), f 2) +
          (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), (f 1 + f 4)) :=
      integral_add (integrableOn_pi_coord 0 1 2)
        ((integrableOn_pi_coord 0 1 1).add (integrableOn_pi_coord 0 1 4))
    have h14 : (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), (f 1 + f 4)) =
        (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), f 1) +
          (∫ f : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc (0 : ℝ) 1), f 4) :=
      integral_add (integrableOn_pi_coord 0 1 1) (integrableOn_pi_coord 0 1 4)
    rw [h214, h14, setIntegral_pi_coord 0 1 (by norm_num) 2,
      setIntegral_pi_coord 0 1 (by norm_num) 1, setIntegral_pi_coord 0 1 (by norm_num) 4]
    norm_num
  have hsubA : quiverUnitBoxA ⊆ quiverAmbientBoxI := quiverAlgIsoInv_mapsTo_ambientBoxI.2.2.1
  have hmeasUnitA : MeasurableSet quiverUnitBoxA := measurableSet_quiverBoxA 0 1
  have hmeasUnitB : MeasurableSet quiverUnitBoxB := measurableSet_quiverBoxB 0 1
  have hZeroAll : (∫ x : QuiverAlgA, fZeroExtA x ∂quiverMeasureA) = 3 / 2 := by
    rw [integral_indicator hmeasUnitA, hboxA]
  have hZeroAmb : (∫ x in quiverAmbientBoxI, fZeroExtA x ∂quiverMeasureA) = 3 / 2 := by
    rw [← integral_indicator measurableSet_quiverAmbientBoxI]
    have hind : quiverAmbientBoxI.indicator fZeroExtA = fZeroExtA := by
      ext x
      by_cases hx : x ∈ quiverUnitBoxA
      · rw [indicator_of_mem (hsubA hx)]
      · simp [fZeroExtA, hx]
    rw [hind, hZeroAll]
  let φB : quiverUnitBoxB → QuiverAlgA := fun r ↦ quiverAlgIsoInv r.1
  have hEmbφB : MeasurableEmbedding φB :=
    quiverIsoInvMeasurableEquiv.measurableEmbedding.comp
      (MeasurableEmbedding.subtype_coe hmeasUnitB)
  have hPushEqInd : quiverPushforwardIntegrandB =
      (quiverIsoInvMeasurableEquiv '' quiverUnitBoxB).indicator quiverIntegrandA := by
    ext x
    by_cases hx : x ∈ quiverIsoInvMeasurableEquiv '' quiverUnitBoxB
    · rcases hx with ⟨r, hr, rfl⟩
      have hmem : quiverIsoInvMeasurableEquiv r ∈ quiverIsoInvMeasurableEquiv '' quiverUnitBoxB :=
        ⟨r, hr, rfl⟩
      rw [indicator_of_mem hmem, quiverPushforwardIntegrandB, extendPushforward_def]
      exact (hEmbφB.injective.extend_apply (fun y : quiverUnitBoxB ↦ quiverIntegrandB y.1) 0
        ⟨r, hr⟩)
    · rw [indicator_of_notMem hx, quiverPushforwardIntegrandB, extendPushforward_def]
      have hnot : x ∉ range φB := by rintro ⟨⟨r, hr⟩, rfl⟩; exact hx ⟨r, hr, rfl⟩
      exact Function.extend_apply' (f := φB) (fun y : quiverUnitBoxB ↦ quiverIntegrandB y.1) 0 x
        hnot
  have hmeasImgB : MeasurableSet (quiverIsoInvMeasurableEquiv '' quiverUnitBoxB) :=
    quiverIsoInvMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hmeasUnitB
  have hPushAll : (∫ x : QuiverAlgA, quiverPushforwardIntegrandB x ∂quiverMeasureA) = 3 / 2 := by
    rw [hPushEqInd, integral_indicator hmeasImgB, ← measurePreserving_quiverAlgIsoInv.map_eq,
      setIntegral_map_equiv quiverIsoInvMeasurableEquiv,
      preimage_image_eq _ quiverIsoInvMeasurableEquiv.injective]
    exact hboxB
  have hsubImgB : quiverIsoInvMeasurableEquiv '' quiverUnitBoxB ⊆ quiverAmbientBoxI := by
    rintro _ ⟨r, hr, rfl⟩; exact quiverAlgIsoInv_mapsTo_ambientBoxI.2.1 hr
  have hPushAmb : (∫ x in quiverAmbientBoxI, quiverPushforwardIntegrandB x ∂quiverMeasureA) =
      3 / 2 := by
    rw [← integral_indicator measurableSet_quiverAmbientBoxI]
    have hind : quiverAmbientBoxI.indicator quiverPushforwardIntegrandB =
        quiverPushforwardIntegrandB := by
      ext x
      rw [hPushEqInd]
      by_cases hx : x ∈ quiverIsoInvMeasurableEquiv '' quiverUnitBoxB
      · rw [indicator_of_mem hx, indicator_of_mem (hsubImgB hx), indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        by_cases hI : x ∈ quiverAmbientBoxI
        · rw [indicator_of_mem hI, indicator_of_notMem hx]
        · rw [indicator_of_notMem hI]
    rw [hind, hPushAll]
  exact ⟨hZeroAmb, hZeroAll, hPushAmb, hPushAll⟩

end Example37Integrals

section Remark38BochnerIntegrals

/-- Vector-valued integrand $x \mapsto x_{e_1} e_1 + x_{e_2} e_2 + x_b b$ in `QuiverAlgA`
(`Remark 3.8`, `main.tex:1225, 1235–1242`). -/
def remark38VecIntegrandA (x : QuiverAlgA) : QuiverAlgA := ⟨x.e1, x.e2, 0, x.b, 0⟩

/-- Vector-valued exterior-form integrand in `QuiverAlgB` (`Remark 3.8`, `main.tex:1268–1276`):
$r_2 (\varepsilon_2 \cdot \varepsilon_2) + r_3 (\varepsilon_3 \cdot \beta) +
r_5 (\beta \cdot \varepsilon_2) = r_2 \varepsilon_2 + (r_3 + r_5)\beta$. -/
noncomputable def remark38VecIntegrandB (r : QuiverAlgB) : QuiverAlgB :=
  r.eps2 • (basisQuiverAlgB 1 * basisQuiverAlgB 1) +
    r.eps3 • (basisQuiverAlgB 2 * basisQuiverAlgB 4) +
    r.beta • (basisQuiverAlgB 4 * basisQuiverAlgB 1)

@[simp] theorem remark38VecIntegrandB_eq (r : QuiverAlgB) :
    remark38VecIntegrandB r = ⟨0, r.eps2, 0, 0, r.eps3 + r.beta⟩ := by
  ext <;> simp [remark38VecIntegrandB, basisQuiverAlgB_apply]

/-- **Remark 3.8 Parametric Bochner Integral in `QuiverAlgA` (`main.tex:1235–1248`, repaired)**:
For any $u \le v$, the vector-valued Bochner integral of `remark38VecIntegrandA` over $[u, v]_A$
and over the $|\det \mathbf{J}| = 1$ image $\varpi([u, v]_B) \subsetneq W_{u,v}$ equals
$(v - u)^4 \frac{v^2 - u^2}{2}(e_1 + e_2 + b) \in A$ (whereas over the full ambient box $W_{u,v}$
with $a, ab \in [-(v-u), v-u]$ the integral is $4$ times larger; see `Errata.lean`). -/
theorem remark_3_8_bochner_quiverAlgA_param {u v : ℝ} (huv : u ≤ v) :
    let c := (v - u) ^ 4 * ((v ^ 2 - u ^ 2) / 2)
    (∫ x in quiverBoxA u v, remark38VecIntegrandA x ∂quiverMeasureA) = ⟨c, c, 0, c, 0⟩ ∧
      (∫ x in quiverAlgIsoInv '' quiverBoxB u v, remark38VecIntegrandA x ∂quiverMeasureA) =
        ⟨c, c, 0, c, 0⟩ := by
  intro c
  have hfin := volume_pi_Icc_ne_top u v
  have hBoxA : (∫ x in quiverBoxA u v, remark38VecIntegrandA x ∂quiverMeasureA) =
      ⟨c, c, 0, c, 0⟩ := by
    rw [quiverMeasureA, setIntegral_map_equiv quiverMeasurableEquivA.symm]
    have hpre : quiverMeasurableEquivA.symm ⁻¹' quiverBoxA u v =
        univ.pi (fun _ : Fin 5 ↦ Icc u v) := by
      rw [quiverBoxA_eq_symm_image, preimage_image_eq _ quiverMeasurableEquivA.symm.injective]
    rw [hpre]
    apply quiverAlgACLM.injective
    rw [← ContinuousLinearEquiv.integral_comp_comm quiverAlgACLM]
    ext i
    have hcomp : ∀ f : Fin 5 → ℝ,
        quiverAlgACLM (remark38VecIntegrandA (quiverMeasurableEquivA.symm f)) =
          ![f 0, f 1, 0, f 3, 0] := by
      intro f; ext j; fin_cases j <;> simp [remark38VecIntegrandA]
    simp_rw [hcomp]
    have hint_vec : ∀ j : Fin 5,
        IntegrableOn (fun f : Fin 5 → ℝ ↦ (![f 0, f 1, 0, f 3, 0] : Fin 5 → ℝ) j)
          (univ.pi fun _ : Fin 5 ↦ Icc u v) volume := fun j ↦ by
      fin_cases j
      · exact integrableOn_pi_coord u v 0
      · exact integrableOn_pi_coord u v 1
      · exact integrableOn_const hfin
      · exact integrableOn_pi_coord u v 3
      · exact integrableOn_const hfin
    rw [eval_integral hint_vec i]
    fin_cases i
    · simpa [c] using setIntegral_pi_coord u v huv 0
    · simpa [c] using setIntegral_pi_coord u v huv 1
    · simp
    · simpa [c] using setIntegral_pi_coord u v huv 3
    · simp
  have hImgB : (∫ x in quiverAlgIsoInv '' quiverBoxB u v,
      remark38VecIntegrandA x ∂quiverMeasureA) = ⟨c, c, 0, c, 0⟩ := by
    have himg : quiverAlgIsoInv '' quiverBoxB u v =
        quiverIsoInvMeasurableEquiv '' quiverBoxB u v := rfl
    rw [himg, ← measurePreserving_quiverAlgIsoInv.map_eq,
      setIntegral_map_equiv quiverIsoInvMeasurableEquiv,
      preimage_image_eq _ quiverIsoInvMeasurableEquiv.injective,
      quiverMeasureB, setIntegral_map_equiv quiverMeasurableEquivB.symm]
    have hpre : quiverMeasurableEquivB.symm ⁻¹' quiverBoxB u v =
        univ.pi (fun _ : Fin 5 ↦ Icc u v) := by
      rw [quiverBoxB_eq_symm_image, preimage_image_eq _ quiverMeasurableEquivB.symm.injective]
    rw [hpre]
    apply quiverAlgACLM.injective
    rw [← ContinuousLinearEquiv.integral_comp_comm quiverAlgACLM]
    ext i
    have hcomp : ∀ f : Fin 5 → ℝ,
        quiverAlgACLM (remark38VecIntegrandA
          (quiverIsoInvMeasurableEquiv (quiverMeasurableEquivB.symm f))) =
          ![f 2, f 1, 0, f 4, 0] := by
      intro f; ext j; fin_cases j <;> simp [remark38VecIntegrandA]
    simp_rw [hcomp]
    have hint_vec : ∀ j : Fin 5,
        IntegrableOn (fun f : Fin 5 → ℝ ↦ (![f 2, f 1, 0, f 4, 0] : Fin 5 → ℝ) j)
          (univ.pi fun _ : Fin 5 ↦ Icc u v) volume := fun j ↦ by
      fin_cases j
      · exact integrableOn_pi_coord u v 2
      · exact integrableOn_pi_coord u v 1
      · exact integrableOn_const hfin
      · exact integrableOn_pi_coord u v 4
      · exact integrableOn_const hfin
    rw [eval_integral hint_vec i]
    fin_cases i
    · simpa [c] using setIntegral_pi_coord u v huv 2
    · simpa [c] using setIntegral_pi_coord u v huv 1
    · simp
    · simpa [c] using setIntegral_pi_coord u v huv 4
    · simp
  exact ⟨hBoxA, hImgB⟩

/-- **Remark 3.8 Parametric Bochner Integral in `QuiverAlgB` (`main.tex:1268–1277`)**:
For any $u \le v$, the vector-valued Bochner integral of `remark38VecIntegrandB` over $[u, v]_B$
equals $(v - u)^4 \frac{v^2 - u^2}{2}\varepsilon_2 + (v - u)^4 (v^2 - u^2)\beta \in B$. -/
theorem remark_3_8_bochner_quiverAlgB_param {u v : ℝ} (huv : u ≤ v) :
    (∫ r in quiverBoxB u v, remark38VecIntegrandB r ∂quiverMeasureB) =
      ⟨0, (v - u) ^ 4 * ((v ^ 2 - u ^ 2) / 2), 0, 0, (v - u) ^ 4 * (v ^ 2 - u ^ 2)⟩ := by
  rw [quiverMeasureB, setIntegral_map_equiv quiverMeasurableEquivB.symm]
  have hpre : quiverMeasurableEquivB.symm ⁻¹' quiverBoxB u v =
      univ.pi (fun _ : Fin 5 ↦ Icc u v) := by
    rw [quiverBoxB_eq_symm_image, preimage_image_eq _ quiverMeasurableEquivB.symm.injective]
  rw [hpre]
  apply quiverAlgBCLM.injective
  rw [← ContinuousLinearEquiv.integral_comp_comm quiverAlgBCLM]
  ext i
  have hcomp : ∀ f : Fin 5 → ℝ,
      quiverAlgBCLM (remark38VecIntegrandB (quiverMeasurableEquivB.symm f)) =
        ![0, f 1, 0, 0, f 2 + f 4] := by
    intro f; ext j; fin_cases j <;> simp
  simp_rw [hcomp]
  have hfin := volume_pi_Icc_ne_top u v
  have hint_vec : ∀ j : Fin 5,
      IntegrableOn (fun f : Fin 5 → ℝ ↦ (![0, f 1, 0, 0, f 2 + f 4] : Fin 5 → ℝ) j)
        (univ.pi fun _ : Fin 5 ↦ Icc u v) volume := fun j ↦ by
    fin_cases j
    · exact integrableOn_const hfin
    · exact integrableOn_pi_coord u v 1
    · exact integrableOn_const hfin
    · exact integrableOn_const hfin
    · exact (integrableOn_pi_coord u v 2).add (integrableOn_pi_coord u v 4)
  rw [eval_integral hint_vec i]
  fin_cases i
  · simp
  · simpa using setIntegral_pi_coord u v huv 1
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue, quiverAlgBCLM_apply,
      quiverAlgBEquivFun_apply]
    have hadd := integral_add (integrableOn_pi_coord u v 2) (integrableOn_pi_coord u v 4)
    change (∫ x : Fin 5 → ℝ in univ.pi (fun _ : Fin 5 ↦ Icc u v), x 2 + x 4) =
      (v - u) ^ 4 * (v ^ 2 - u ^ 2)
    rw [hadd, setIntegral_pi_coord u v huv 2, setIntegral_pi_coord u v huv 4]
    ring

/-- **Remark 3.8 Specialization at $(u, v) = (0, 1)$ & Coordinate-Sum Equality
(`main.tex:1247–1248, 1282–1289`)**:
1. $\int_{\varpi(\mathbb{I}_B)} (k_1 e_1 + k_2 e_2 + k_4 b)\,d\mu_A =
   \frac{1}{2}e_1 + \frac{1}{2}e_2 + \frac{1}{2}b \in A$;
2. $\int_{\mathbb{I}_B} (r_2\varepsilon_2 + (r_3 + r_5)\beta)\,d\mu_B =
   \frac{1}{2}\varepsilon_2 + \beta \in B$;
3. Applying $\phi$ (`quiverCoordSumA`) and $\varphi$ (`quiverCoordSumB`) yields $\frac{3}{2}$. -/
theorem remark_3_8_bochner_and_coordSum :
    let intA := ∫ x in quiverAlgIsoInv '' quiverUnitBoxB,
      remark38VecIntegrandA x ∂quiverMeasureA
    let intB := ∫ r in quiverUnitBoxB, remark38VecIntegrandB r ∂quiverMeasureB
    intA = ⟨1 / 2, 1 / 2, 0, 1 / 2, 0⟩ ∧ intB = ⟨0, 1 / 2, 0, 0, 1⟩ ∧
      quiverCoordSumA intA = 3 / 2 ∧ quiverCoordSumB intB = 3 / 2 := by
  intro intA intB
  have hA := (remark_3_8_bochner_quiverAlgA_param (u := 0) (v := 1) (by norm_num)).2
  have hB := remark_3_8_bochner_quiverAlgB_param (u := 0) (v := 1) (by norm_num)
  have hintA : intA = ⟨1 / 2, 1 / 2, 0, 1 / 2, 0⟩ := by simpa [intA, quiverUnitBoxB] using hA
  have hintB : intB = ⟨0, 1 / 2, 0, 0, 1⟩ := by simpa [intB, quiverUnitBoxB] using hB
  refine ⟨hintA, hintB, ?_, ?_⟩
  · rw [hintA]; norm_num [quiverCoordSumA_apply]
  · rw [hintB]; norm_num [quiverCoordSumB_apply]

/-- **Remark 3.8 Ambient Box Volume & Bochner Integral (`main.tex:1229–1243`, erratum analysis)**:
Because `quiverRegionW u v` has width `2 * (v - u)` along the `a` and `ab` axes, its Lebesgue
measure is `4` on `W_{0,1}` (not `1`) and the Bochner integral of `remark38VecIntegrandA` over
`quiverRegionW u v` equals `4 * c * (e₁ + e₂ + b)` where `c = (v - u)^4 * ((v^2 - u^2) / 2)`. -/
theorem remark_3_8_bochner_quiverRegionW :
    (quiverMeasureA (quiverRegionW 0 1) = 4) ∧
      (∀ u v : ℝ, u ≤ v →
        let c := (v - u) ^ 4 * ((v ^ 2 - u ^ 2) / 2)
        (∫ x in quiverRegionW u v, remark38VecIntegrandA x ∂quiverMeasureA) =
          ⟨4 * c, 4 * c, 0, 4 * c, 0⟩) := by
  have hbox_eq : ∀ u v : ℝ, quiverMeasurableEquivA.symm ⁻¹' quiverRegionW u v =
      univ.pi ![Icc u v, Icc u v, Icc (-(v - u)) (v - u), Icc u v, Icc (-(v - u)) (v - u)] := by
    intro u v
    ext f
    simp only [mem_preimage, quiverRegionW, mem_ofPred_eq, quiverMeasurableEquivA_symm_apply,
      quiverAlgAEquivFun_symm_apply, mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2, h3, h4⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · intro hf
      exact ⟨hf 0, hf 1, hf 2, hf 3, hf 4⟩
  have hvol : quiverMeasureA (quiverRegionW 0 1) = 4 := by
    rw [quiverMeasureA, ← quiverAmbientBoxI_eq_regionW,
      Measure.map_apply quiverMeasurableEquivA.symm.measurable measurableSet_quiverAmbientBoxI,
      quiverAmbientBoxI_eq_regionW, hbox_eq 0 1, volume_pi_pi]
    simp only [Fin.prod_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
      Matrix.head_cons, sub_zero, Real.volume_Icc]
    rw [show (1 - -1 : ℝ) = 2 by norm_num, ENNReal.ofReal_one, one_mul, one_mul, mul_one,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hparam : ∀ u v : ℝ, u ≤ v →
      let c := (v - u) ^ 4 * ((v ^ 2 - u ^ 2) / 2)
      (∫ x in quiverRegionW u v, remark38VecIntegrandA x ∂quiverMeasureA) =
        ⟨4 * c, 4 * c, 0, 4 * c, 0⟩ := by
    intro u v huv c
    let S : Fin 5 → Set ℝ :=
      ![Icc u v, Icc u v, Icc (-(v - u)) (v - u), Icc u v, Icc (-(v - u)) (v - u)]
    let μS : Fin 5 → Measure ℝ := fun i ↦ volume.restrict (S i)
    have hpi : (volume : Measure (Fin 5 → ℝ)).restrict (univ.pi S) = Measure.pi μS := by
      rw [volume_pi, Measure.restrict_pi_pi]
    have hfin : volume (univ.pi S) ≠ ⊤ := by
      rw [volume_pi_pi]
      exact ENNReal.prod_ne_top fun i _ ↦ by
        fin_cases i <;> exact Real.volume_Icc ▸ ENNReal.ofReal_ne_top
    have hint_coord : ∀ k : Fin 5, IntegrableOn (fun f : Fin 5 → ℝ ↦ f k) (univ.pi S) volume :=
      fun k ↦ ContinuousOn.integrableOn_compact
        (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc)
        (continuous_apply k).continuousOn
    have hval_coord : ∀ k ∈ ({(0 : Fin 5), 1, 3} : Finset (Fin 5)),
        (∫ f : Fin 5 → ℝ in univ.pi S, f k) = 4 * c := by
      intro k hk
      have hprod : ∀ f : Fin 5 → ℝ, f k = ∏ i : Fin 5, (if i = k then f i else (1 : ℝ)) :=
        fun f ↦ by simp [Finset.prod_ite_eq']
      rw [hpi]; simp_rw [hprod]
      rw [integral_fin_nat_prod_eq_prod (μ := μS) (fun i (t : ℝ) ↦ if i = k then t else 1)]
      have hneg_le : -(v - u) ≤ v - u := by linarith
      have hfac013 : ∀ i ∈ ({(0 : Fin 5), 1, 3} : Finset (Fin 5)),
          (∫ t : ℝ, (if i = k then t else 1) ∂μS i) =
            if i = k then (v ^ 2 - u ^ 2) / 2 else v - u := by
        intro i hi
        have hSi : S i = Icc u v := by fin_cases hi <;> rfl
        simp only [μS, hSi]
        split_ifs
        · exact integral_Icc_id u v huv
        · exact integral_Icc_const u v huv
      have hfac2 : (∫ t : ℝ, (if (2 : Fin 5) = k then t else 1) ∂μS 2) = 2 * (v - u) := by
        have hne : (2 : Fin 5) ≠ k := by fin_cases hk <;> decide
        have hS2 : S 2 = Icc (-(v - u)) (v - u) := rfl
        simp only [hne, ↓reduceIte, μS, hS2]
        rw [integral_Icc_const (-(v - u)) (v - u) hneg_le]; ring
      have hfac4 : (∫ t : ℝ, (if (4 : Fin 5) = k then t else 1) ∂μS 4) = 2 * (v - u) := by
        have hne : (4 : Fin 5) ≠ k := by fin_cases hk <;> decide
        have hS4 : S 4 = Icc (-(v - u)) (v - u) := rfl
        simp only [hne, ↓reduceIte, μS, hS4]
        rw [integral_Icc_const (-(v - u)) (v - u) hneg_le]; ring
      rw [Fin.prod_univ_five, hfac013 0 (by decide), hfac013 1 (by decide), hfac2,
        hfac013 3 (by decide), hfac4]
      fin_cases hk <;> simp [c] <;> ring
    rw [quiverMeasureA, setIntegral_map_equiv quiverMeasurableEquivA.symm, hbox_eq u v]
    apply quiverAlgACLM.injective
    rw [← ContinuousLinearEquiv.integral_comp_comm quiverAlgACLM]
    ext i
    have hcomp : ∀ f : Fin 5 → ℝ,
        quiverAlgACLM (remark38VecIntegrandA (quiverMeasurableEquivA.symm f)) =
          ![f 0, f 1, 0, f 3, 0] := by
      intro f; ext j; fin_cases j <;> simp [remark38VecIntegrandA]
    simp_rw [hcomp]
    have hint_vec : ∀ j : Fin 5,
        IntegrableOn (fun f : Fin 5 → ℝ ↦ (![f 0, f 1, 0, f 3, 0] : Fin 5 → ℝ) j)
          (univ.pi S) volume := fun j ↦ by
      fin_cases j
      · exact hint_coord 0
      · exact hint_coord 1
      · exact integrableOn_const hfin
      · exact hint_coord 3
      · exact integrableOn_const hfin
    rw [eval_integral hint_vec i]
    fin_cases i
    · simpa using hval_coord 0 (by decide)
    · simpa using hval_coord 1 (by decide)
    · simp
    · simpa using hval_coord 3 (by decide)
    · simp
  exact ⟨hvol, hparam⟩

end Remark38BochnerIntegrals

end Papers.arxiv_2406_00161
