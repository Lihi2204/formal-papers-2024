module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todor D. Todorov, "Non-Standard Version of
   Egorov Algebra of Generalized Functions", arXiv:2403.07206, https://arxiv.org/abs/2403.07206,
   DOI: https://doi.org/10.1007/978-3-031-48579-4-21. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07206.EgorovAlgebra
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import TauCeti.Analysis.Distribution.Regularization
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Order.Filter.FilterProduct

/-!
# Section 4, Lemma 4.1 and Theorem 4.2(i)–(ii): Non-Standard Delta-Function

This module formalizes Section 4, Lemma 4.1 and
Theorem 4.2(i)–(ii) of Todor D. Todorov,
*Non-Standard Version of Egorov Algebra of Generalized Functions* (`arXiv:2403.07206v1`).
-/

public noncomputable section

namespace Papers.arxiv_2403_07206

open TopologicalSpace Set Function Filter MeasureTheory
open scoped ContDiff Topology Distributions Convolution Papers.arxiv_2403_07206

universe u
variable {I : Type u} (U : Ultrafilter I) {d : ℕ}

/-! ### Section 4, Lemma 4.1: Non-Standard Delta-Function -/

/-- Pointwise evaluation of $\varphi \in {}^*\mathcal{D}(\Omega)$ at $\xi \in {}^*\mathbb{R}^d$. -/
@[expose] def starTestEval {Ω : Opens (EucSpace d)} (φ : StarTestFunction U Ω) (ξ : StarEuc U d) :
    StarComplex U :=
  Filter.Germ.map₂ (fun (ψ : 𝓓(Ω, ℂ)) (x : EucSpace d) ↦ (ψ x : ℂ)) φ ξ

theorem starTestEval_def {Ω : Opens (EucSpace d)} (φ : StarTestFunction U Ω) (ξ : StarEuc U d) :
    starTestEval U φ ξ =
      Filter.Germ.map₂ (fun (ψ : 𝓓(Ω, ℂ)) (x : EucSpace d) ↦ (ψ x : ℂ)) φ ξ := by rfl

@[simp] theorem starTestEval_coe {Ω : Opens (EucSpace d)} (φ : I → 𝓓(Ω, ℂ)) (x : I → EucSpace d) :
    starTestEval U (φ : StarTestFunction U Ω) (x : StarEuc U d) =
      ((fun i ↦ (φ i (x i) : ℂ)) : StarComplex U) := by rfl

@[simp] theorem starTestEval_const {Ω : Opens (EucSpace d)} (φ : 𝓓(Ω, ℂ)) (x : EucSpace d) :
    starTestEval U (φ : StarTestFunction U Ω) (x : StarEuc U d) = (φ x : StarComplex U) := by rfl

@[simp] theorem starTestEval_zero {Ω : Opens (EucSpace d)} (ξ : StarEuc U d) :
    starTestEval U (0 : StarTestFunction U Ω) ξ = 0 := by
  induction ξ using Filter.Germ.inductionOn with | h x => rfl

/-- Standard inclusion $\mathcal{D}(\Omega) \to \mathcal{E}(\Omega)$. -/
def testToSmooth (Ω : Opens (EucSpace d)) : 𝓓(Ω, ℂ) →ₗ[ℂ] SmoothMap Ω ℂ where
  toFun ψ := SmoothMap.ofContDiff (ψ : EucSpace d → ℂ) ψ.contDiff
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

@[simp] theorem testToSmooth_apply (Ω : Opens (EucSpace d)) (ψ : 𝓓(Ω, ℂ)) (x : Ω) :
    testToSmooth Ω ψ x = ψ x.1 := by rfl

theorem testToSmooth_extend (Ω : Opens (EucSpace d)) (ψ : 𝓓(Ω, ℂ)) (x : EucSpace d) :
    (testToSmooth Ω ψ).extend x = ψ x := by
  by_cases hx : x ∈ Ω
  · rw [SmoothMap.extend_apply_of_mem _ hx, testToSmooth_apply]
  · rw [SmoothMap.extend_apply_of_notMem _ hx, ψ.zero_on_compl hx, Pi.zero_apply]

/-- Non-standard inclusion ${}^*\mathcal{D}(\Omega) \to {}^*\mathcal{E}(\Omega)$. -/
def starTestToSmooth (Ω : Opens (EucSpace d)) :
    StarTestFunction U Ω →ₗ[StarComplex U] StarSmoothMap U Ω where
  toFun := Filter.Germ.map (testToSmooth Ω)
  map_add' φ₁ φ₂ := by
    induction φ₁ using Filter.Germ.inductionOn with | h φ₁ =>
    induction φ₂ using Filter.Germ.inductionOn with | h φ₂ =>
      change ((fun i ↦ testToSmooth Ω (φ₁ i + φ₂ i)) : StarSmoothMap U Ω) =
        ((fun i ↦ testToSmooth Ω (φ₁ i) + testToSmooth Ω (φ₂ i)) : StarSmoothMap U Ω)
      congr 1
  map_smul' c φ := by
    induction c using Filter.Germ.inductionOn with | h c =>
    induction φ using Filter.Germ.inductionOn with | h φ =>
      change ((fun i ↦ testToSmooth Ω (c i • φ i)) : StarSmoothMap U Ω) =
        ((fun i ↦ algebraMap ℂ (SmoothMap Ω ℂ) (c i) * testToSmooth Ω (φ i)) : StarSmoothMap U Ω)
      congr 1

@[simp] theorem starTestToSmooth_coe (Ω : Opens (EucSpace d)) (φ : I → 𝓓(Ω, ℂ)) :
    starTestToSmooth U Ω (φ : StarTestFunction U Ω) =
      ((fun i ↦ testToSmooth Ω (φ i)) : StarSmoothMap U Ω) := by rfl

theorem starSmoothEval_starTestToSmooth_eq {Ω : Opens (EucSpace d)}
    (φ : StarTestFunction U Ω) (ξ : StarEuc U d) :
    starSmoothEval U (starTestToSmooth U Ω φ) ξ = starTestEval U φ ξ := by
  induction φ using Filter.Germ.inductionOn with | h φ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    rw [starTestToSmooth_coe, starSmoothEval_coe, starTestEval_coe]
    congr 1; funext i; exact testToSmooth_extend Ω (φ i) (x i)

@[simp] theorem starSmoothEval_starTestToSmooth {Ω : Opens (EucSpace d)}
    (φ : StarTestFunction U Ω) {ξ : StarEuc U d} (_hξ : ξ ∈ starOpen U Ω) :
    starSmoothEval U (starTestToSmooth U Ω φ) ξ = starTestEval U φ ξ :=
  starSmoothEval_starTestToSmooth_eq U φ ξ

/-- Non-standard integral $\int_{{}^*\mathbb{R}^d} \Delta(\xi)\,{}^*\varphi(\xi)\,d\xi$. -/
def starTestIntegralCont (Δ : StarTestFunction U (⊤ : Opens (EucSpace d)))
    (φ : C(EucSpace d, ℂ)) : StarComplex U :=
  Filter.Germ.map (fun ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ) ↦ ∫ x, (ψ x : ℂ) * φ x) Δ

theorem starTestIntegralCont_def (Δ : StarTestFunction U (⊤ : Opens (EucSpace d)))
    (φ : C(EucSpace d, ℂ)) : starTestIntegralCont U Δ φ =
      Filter.Germ.map (fun ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ) ↦ ∫ x, (ψ x : ℂ) * φ x) Δ := by rfl

@[simp] theorem starTestIntegralCont_coe (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ))
    (φ : C(EucSpace d, ℂ)) :
    starTestIntegralCont U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) φ =
      ((fun i ↦ ∫ x, (ψ i x : ℂ) * φ x) : StarComplex U) := by rfl

/-- Non-standard integral $\int_{{}^*\mathbb{R}^d} \Delta(-\xi)\,{}^*\varphi(\xi)\,d\xi$. -/
def starTestIntegralContNeg (Δ : StarTestFunction U (⊤ : Opens (EucSpace d)))
    (φ : C(EucSpace d, ℂ)) : StarComplex U :=
  Filter.Germ.map (fun ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ) ↦ ∫ x, (ψ (-x) : ℂ) * φ x) Δ

theorem starTestIntegralContNeg_def (Δ : StarTestFunction U (⊤ : Opens (EucSpace d)))
    (φ : C(EucSpace d, ℂ)) : starTestIntegralContNeg U Δ φ =
      Filter.Germ.map (fun ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ) ↦ ∫ x, (ψ (-x) : ℂ) * φ x) Δ := by
  rfl

@[simp] theorem starTestIntegralContNeg_coe (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ))
    (φ : C(EucSpace d, ℂ)) :
    starTestIntegralContNeg U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) φ =
      ((fun i ↦ ∫ x, (ψ i (-x) : ℂ) * φ x) : StarComplex U) := by rfl

/-- Standard support radius $\sup\{\|x\| : x \in \mathbb{R}^d,\, \psi(x) \neq 0\}$. -/
@[expose] def stdSupportRadius (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) : ℝ :=
  sSup ((fun x : EucSpace d ↦ ‖x‖) '' Function.support (ψ : EucSpace d → ℂ))

theorem stdSupportRadius_def (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) : stdSupportRadius ψ =
    sSup ((fun x : EucSpace d ↦ ‖x‖) '' Function.support (ψ : EucSpace d → ℂ)) := by rfl

theorem bddAbove_image_norm_support (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    BddAbove ((fun x : EucSpace d ↦ ‖x‖) '' Function.support (ψ : EucSpace d → ℂ)) :=
  (ψ.hasCompactSupport.isCompact.image continuous_norm).bddAbove.mono
    (Set.image_mono (subset_tsupport (ψ : EucSpace d → ℂ)))

theorem norm_le_stdSupportRadius {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} {x : EucSpace d}
    (hx : ψ x ≠ 0) : ‖x‖ ≤ stdSupportRadius ψ :=
  le_csSup (bddAbove_image_norm_support ψ) ⟨x, hx, rfl⟩

theorem apply_eq_zero_of_stdSupportRadius_lt {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} {x : EucSpace d}
    (h : stdSupportRadius ψ < ‖x‖) : ψ x = 0 := by
  by_contra hx; exact h.not_ge (norm_le_stdSupportRadius hx)

theorem stdSupportRadius_nonneg (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    0 ≤ stdSupportRadius ψ := by
  by_cases hne : (Function.support (ψ : EucSpace d → ℂ)).Nonempty
  · rcases hne with ⟨x, hx⟩; exact (norm_nonneg x).trans (norm_le_stdSupportRadius hx)
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simp [stdSupportRadius, hne]

theorem stdSupportRadius_le_of_forall_eq_zero {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ x : EucSpace d, r ≤ ‖x‖ → ψ x = 0) : stdSupportRadius ψ ≤ r := by
  by_cases hne : (Function.support (ψ : EucSpace d → ℂ)).Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩; by_contra hlt; exact hx (h x (le_of_not_ge hlt))
  · rw [Set.not_nonempty_iff_eq_empty] at hne; simpa [stdSupportRadius, hne] using hr

/-- Non-standard support radius $\rho = {}^*\sup\{\|\xi\| : \Delta(\xi) \neq 0\}$ (Lemma 4.1). -/
@[expose] def deltaSupportRadius (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : StarReal U :=
  Filter.Germ.map stdSupportRadius Δ

theorem deltaSupportRadius_def (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    deltaSupportRadius U Δ = Filter.Germ.map stdSupportRadius Δ := by rfl

@[simp] theorem deltaSupportRadius_coe (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    deltaSupportRadius U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) =
      ((fun i ↦ stdSupportRadius (ψ i)) : StarReal U) := by rfl

theorem starTestEval_eq_zero_of_deltaSupportRadius_lt
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) (ξ : StarEuc U d)
    (h : deltaSupportRadius U Δ < starNorm U ξ) : starTestEval U Δ ξ = 0 := by
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  induction ξ using Filter.Germ.inductionOn with | h x =>
    rw [deltaSupportRadius_coe, starNorm_coe] at h; rw [starTestEval_coe]
    change ((fun i ↦ (ψ i (x i) : ℂ)) : StarComplex U) = ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
    exact Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_lt.mp h).mono
      fun _ hi ↦ apply_eq_zero_of_stdSupportRadius_lt hi)

/-- Lemma 4.1: Predicate characterizing a non-standard
delta-function $\Delta \in {}^*\mathcal{D}(\mathbb{R}^d)$. -/
structure IsNonstandardDelta (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : Prop where
  vanishes_of_not_infinitesimal :
    ∀ ξ : StarEuc U d, ¬ IsInfinitesimalVec U ξ → starTestEval U Δ ξ = 0
  integral_cont_eq : ∀ φ : C(EucSpace d, ℂ), starTestIntegralCont U Δ φ = (φ 0 : StarComplex U)
  integral_cont_neg_eq :
    ∀ φ : C(EucSpace d, ℂ), starTestIntegralContNeg U Δ φ = (φ 0 : StarComplex U)

private def radialBump (r₀ : ℝ) (hr₀ : 0 < r₀) (n : ℕ) : ContDiffBump (0 : EucSpace d) where
  rIn := r₀ / (2 * ((n : ℝ) + 2))
  rOut := r₀ / ((n : ℝ) + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left hr₀ (by positivity) (by linarith)

private def radialBumpTest (r₀ : ℝ) (hr₀ : 0 < r₀) (n : ℕ) : 𝓓((⊤ : Opens (EucSpace d)), ℂ) where
  toFun x := ((radialBump (d := d) r₀ hr₀ n).normed volume x : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp (radialBump (d := d) r₀ hr₀ n).contDiff_normed
  hasCompactSupport' :=
    (radialBump (d := d) r₀ hr₀ n).hasCompactSupport_normed.comp_left Complex.ofReal_zero
  tsupport_subset' := subset_univ _

@[simp] private theorem radialBumpTest_apply (r₀ : ℝ) (hr₀ : 0 < r₀) (n : ℕ) (x : EucSpace d) :
    radialBumpTest r₀ hr₀ n x = ((radialBump (d := d) r₀ hr₀ n).normed volume x : ℂ) := by rfl

private theorem radialBumpTest_neg (r₀ : ℝ) (hr₀ : 0 < r₀) (n : ℕ) (x : EucSpace d) :
    radialBumpTest r₀ hr₀ n (-x) = radialBumpTest r₀ hr₀ n x := by
  simp [(radialBump (d := d) r₀ hr₀ n).normed_neg]

private theorem radialBumpTest_eq_zero_of_le_norm {r₀ : ℝ} (hr₀ : 0 < r₀) (n : ℕ)
    {x : EucSpace d} (hx : r₀ ≤ ‖x‖) : radialBumpTest r₀ hr₀ n x = 0 := by
  have hlt : (radialBump (d := d) r₀ hr₀ n).rOut < r₀ := by
    dsimp [radialBump]; rw [div_lt_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
  have hdist : (radialBump (d := d) r₀ hr₀ n).rOut ≤ dist x 0 := by
    simpa [dist_zero_right] using hlt.le.trans hx
  rw [radialBumpTest_apply, ContDiffBump.normed_def,
    (radialBump (d := d) r₀ hr₀ n).zero_of_le_dist hdist, zero_div, Complex.ofReal_zero]

private def evenTestSubmodule (r₀ : ℝ) : Submodule ℂ 𝓓((⊤ : Opens (EucSpace d)), ℂ) where
  carrier := {ψ | (∀ x, ψ (-x) = ψ x) ∧ (∀ x, r₀ ≤ ‖x‖ → ψ x = 0)}
  add_mem' {ψ₁ ψ₂} h₁ h₂ :=
    ⟨fun x ↦ by simp [h₁.1 x, h₂.1 x], fun x hx ↦ by simp [h₁.2 x hx, h₂.2 x hx]⟩
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  smul_mem' c {ψ} h := ⟨fun x ↦ by simp [h.1 x], fun x hx ↦ by simp [h.2 x hx]⟩

private def evenTestEvalLinearMap (r₀ : ℝ) (F : Finset C(EucSpace d, ℂ)) :
    evenTestSubmodule (d := d) r₀ →ₗ[ℂ] (F → ℂ) where
  toFun ψ φ := ∫ x, (ψ.1 x : ℂ) * φ.1 x
  map_add' ψ₁ ψ₂ := by
    ext φ
    have h₁ : Integrable (fun x ↦ (ψ₁.1 x : ℂ) * φ.1 x) volume :=
      (ψ₁.1.continuous.mul φ.1.continuous).integrable_of_hasCompactSupport
        ψ₁.1.hasCompactSupport.mul_right
    have h₂ : Integrable (fun x ↦ (ψ₂.1 x : ℂ) * φ.1 x) volume :=
      (ψ₂.1.continuous.mul φ.1.continuous).integrable_of_hasCompactSupport
        ψ₂.1.hasCompactSupport.mul_right
    change (∫ x, ((ψ₁.1 x : ℂ) + (ψ₂.1 x : ℂ)) * φ.1 x) = _
    simp_rw [add_mul]; exact integral_add h₁ h₂
  map_smul' c ψ := by
    ext φ; change (∫ x, (c * (ψ.1 x : ℂ)) * φ.1 x) = c * ∫ x, (ψ.1 x : ℂ) * φ.1 x
    simp_rw [mul_assoc]; exact integral_const_mul c _

private theorem tendsto_radialBump_rOut (r₀ : ℝ) (hr₀ : 0 < r₀) :
    Tendsto (fun n : ℕ ↦ (radialBump (d := d) r₀ hr₀ n).rOut) atTop (𝓝 0) := by
  dsimp [radialBump]; simpa using tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem exists_even_testFunction_integral_eq
    {r₀ : ℝ} (hr₀ : 0 < r₀) (F : Finset C(EucSpace d, ℂ)) :
    ∃ ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ), (∀ x, ψ (-x) = ψ x) ∧
      (∀ x, r₀ ≤ ‖x‖ → ψ x = 0) ∧ (∀ φ ∈ F, (∫ x, (ψ x : ℂ) * φ x) = φ 0) := by
  let L := evenTestEvalLinearMap (d := d) r₀ F
  let u : ℕ → evenTestSubmodule (d := d) r₀ := fun n ↦
    ⟨radialBumpTest r₀ hr₀ n, radialBumpTest_neg r₀ hr₀ n,
      fun _ hx ↦ radialBumpTest_eq_zero_of_le_norm hr₀ n hx⟩
  have hu_tendsto : Tendsto (fun n ↦ L (u n)) atTop (𝓝 (fun φ : F ↦ φ.1 0)) := by
    rw [tendsto_pi_nhds]; intro φ
    let g : EucSpace d → ℂ := fun y ↦ φ.1 (-y)
    have hg : Continuous g := φ.1.continuous.comp continuous_neg
    have hconv := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (tendsto_radialBump_rOut (d := d) r₀ hr₀) hg 0
    have heq : (fun n : ℕ ↦
        ((radialBump (d := d) r₀ hr₀ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          g) 0) = fun n ↦ L (u n) φ := by
      ext n; change ((radialBump (d := d) r₀ hr₀ n).normed volume
        ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) 0 = ∫ x, (radialBumpTest r₀ hr₀ n x : ℂ) * φ.1 x
      rw [convolution_lsmul]; congr 1; ext x; simp [g, Complex.real_smul]
    rw [heq] at hconv; simpa [g] using hconv
  rcases (LinearMap.range L).isClosed_of_finiteDimensional.mem_of_tendsto hu_tendsto
      (Filter.Eventually.of_forall fun n ↦ ⟨u n, rfl⟩) with ⟨⟨ψ, hψ_even, hψ_supp⟩, hψ_eval⟩
  exact ⟨ψ, hψ_even, hψ_supp, fun φ hφ ↦ congr_fun hψ_eval ⟨φ, hφ⟩⟩

/-- Any test function with unit integral on a positive-dimensional Euclidean space has strictly
positive support radius. -/
theorem stdSupportRadius_pos_of_integral_one [NeZero d]
    {ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)} (hint : (∫ x, (ψ x : ℂ)) = 1) :
    0 < stdSupportRadius ψ := by
  have hne_zero : ∃ x₀ : EucSpace d, ψ x₀ ≠ 0 := by
    by_contra h; push Not at h; exact one_ne_zero (hint.symm.trans (by simp [h]))
  rcases hne_zero with ⟨x₀, hx₀⟩
  by_cases hx₀_norm : x₀ ≠ 0
  · exact (norm_pos_iff.mpr hx₀_norm).trans_le (norm_le_stdSupportRadius hx₀)
  · push Not at hx₀_norm; subst hx₀_norm
    rcases Metric.isOpen_iff.mp (isOpen_compl_singleton.preimage ψ.continuous) 0 hx₀ with
      ⟨ε, hε, hball⟩
    let y : EucSpace d := (ε / 2) • EuclideanSpace.single ⟨0, NeZero.pos d⟩ (1 : ℝ)
    have hy_norm : ‖y‖ = ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]; simp
    have hy_ball : y ∈ Metric.ball (0 : EucSpace d) ε := by
      rw [Metric.mem_ball, dist_zero_right, hy_norm]; exact half_lt_self hε
    exact (by rw [hy_norm]; exact half_pos hε : 0 < ‖y‖).trans_le
      (norm_le_stdSupportRadius (hball hy_ball))

/-- Lemma 4.1: For every $d \in \mathbb{N}$,
in a saturated ultrapower over $U$ there exists $\Delta \in {}^*\mathcal{D}(\mathbb{R}^d)$
satisfying `IsNonstandardDelta U Δ`. -/
theorem exists_nonstandardDelta
    (hU : U.IsSaturatedUltrapower 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    ∃ Δ : StarTestFunction U (⊤ : Opens (EucSpace d)), IsNonstandardDelta U Δ := by
  let J := {r : ℝ // 0 < r} ⊕ C(EucSpace d, ℂ)
  let A : J → Set 𝓓((⊤ : Opens (EucSpace d)), ℂ) := fun j ↦ match j with
    | Sum.inl r => {ψ | stdSupportRadius ψ ≤ r.1 ∧ ∀ x : EucSpace d, r.1 ≤ ‖x‖ → ψ x = 0}
    | Sum.inr φ => {ψ | (∫ x, (ψ x : ℂ) * φ x) = φ 0 ∧ (∫ x, (ψ (-x) : ℂ) * φ x) = φ 0}
  have hFIP : ∀ s : Finset J, (⋂ j ∈ s, A j).Nonempty := by
    classical
    intro s
    let R : Finset {r : ℝ // 0 < r} :=
      s.biUnion (fun j ↦ match j with | Sum.inl r => {r} | Sum.inr _ => ∅)
    let F₀ : Finset C(EucSpace d, ℂ) :=
      s.biUnion (fun j ↦ match j with | Sum.inl _ => ∅ | Sum.inr φ => {φ})
    let r_set : Finset {r : ℝ // 0 < r} := insert ⟨1, zero_lt_one⟩ R
    have hr_ne : r_set.Nonempty := Finset.insert_nonempty _ _
    let r₀ : ℝ := (r_set.image Subtype.val).min' (hr_ne.image _)
    have hr₀_pos : 0 < r₀ := by
      rcases Finset.mem_image.mp (Finset.min'_mem (r_set.image Subtype.val) (hr_ne.image _)) with
        ⟨r, _, hr_eq⟩
      change 0 < (r_set.image Subtype.val).min' (hr_ne.image _); rw [← hr_eq]; exact r.2
    have hr₀_le : ∀ r : {r : ℝ // 0 < r}, Sum.inl r ∈ s → r₀ ≤ r.1 := fun r hr ↦
      Finset.min'_le _ r.1 (Finset.mem_image.mpr ⟨r, Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨Sum.inl r, hr, Finset.mem_singleton_self r⟩), rfl⟩)
    rcases exists_even_testFunction_integral_eq hr₀_pos F₀ with
      ⟨ψ, hψ_even, hψ_supp, hψ_int⟩
    refine ⟨ψ, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    cases j with
    | inl r =>
      have hsupp_r : ∀ x : EucSpace d, r.1 ≤ ‖x‖ → ψ x = 0 :=
        fun x hx ↦ hψ_supp x ((hr₀_le r hj).trans hx)
      exact ⟨stdSupportRadius_le_of_forall_eq_zero r.2.le hsupp_r, hsupp_r⟩
    | inr φ =>
      have hφF : φ ∈ F₀ := Finset.mem_biUnion.mpr ⟨Sum.inr φ, hj, Finset.mem_singleton_self φ⟩
      have hint_φ : (∫ x, (ψ x : ℂ) * φ x) = φ 0 := hψ_int φ hφF
      exact ⟨hint_φ, by simpa [hψ_even] using hint_φ⟩
  rcases hU.iInter_starSet_nonempty hFIP with ⟨Δ, hΔ⟩
  refine ⟨Δ, ?_⟩
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
  have hmem : ∀ j : J, ∀ᶠ i in (U : Filter I), ψ i ∈ A j :=
    fun j ↦ (U.coe_mem_starSet ψ).mp (Set.mem_iInter.mp hΔ j)
  refine ⟨?_, ?_, ?_⟩
  · intro ξ hξ
    rw [isInfinitesimalVec_iff, U.mem_monadSet_iff] at hξ; push Not at hξ
    rcases hξ with ⟨u, hu_open, h0u, hξu⟩
    rcases Metric.isOpen_iff.mp hu_open 0 h0u with ⟨r, hr, hball⟩
    have hξ_ball : ξ ∉ U.starSet (Metric.ball (0 : EucSpace d) r) :=
      fun h ↦ hξu (U.starSet_mono hball h)
    induction ξ using Filter.Germ.inductionOn with | h x =>
      have hx_ge : ∀ᶠ i in (U : Filter I), r ≤ ‖x i‖ := by
        have hcompl : (x : StarEuc U d) ∈ U.starSet (Metric.ball (0 : EucSpace d) r)ᶜ := by
          rwa [U.starSet_compl]
        filter_upwards [(U.coe_mem_starSet x).mp hcompl] with i hi
        simpa [Metric.mem_ball, dist_zero_right] using hi
      rw [starTestEval_coe]
      change ((fun i ↦ (ψ i (x i) : ℂ)) : StarComplex U) = ((fun _ : I ↦ (0 : ℂ)) : StarComplex U)
      rw [Filter.Germ.coe_eq]
      filter_upwards [hmem (Sum.inl ⟨r, hr⟩), hx_ge] with i hi hxi; exact hi.2 (x i) hxi
  · intro φ; rw [starTestIntegralCont_coe]
    change ((fun i ↦ ∫ x, (ψ i x : ℂ) * φ x) : StarComplex U) = ((fun _ : I ↦ φ 0) : StarComplex U)
    rw [Filter.Germ.coe_eq]; filter_upwards [hmem (Sum.inr φ)] with i hi; exact hi.1
  · intro φ; rw [starTestIntegralContNeg_coe]
    change ((fun i ↦ ∫ x, (ψ i (-x) : ℂ) * φ x) : StarComplex U) =
      ((fun _ : I ↦ φ 0) : StarComplex U)
    rw [Filter.Germ.coe_eq]; filter_upwards [hmem (Sum.inr φ)] with i hi; exact hi.2

/-- Joint non-vacuity witness for Sections 4–6: for every dimension $d \in \mathbb{N}$, there
exists a saturated index ultrafilter `(I, U)` and a non-standard delta-function
$\Delta \in {}^*\mathcal{D}(\mathbb{R}^d)$ satisfying `IsNonstandardDelta U Δ`. -/
theorem exists_saturatedUltrapower_isNonstandardDelta (d : ℕ) :
    ∃ (I : Type) (U : Ultrafilter I),
      U.IsSaturatedUltrapower 𝓓((⊤ : Opens (EucSpace d)), ℂ) ∧
        ∃ Δ : StarTestFunction U (⊤ : Opens (EucSpace d)), IsNonstandardDelta U Δ :=
  ⟨Ultrafilter.SaturatedIndex 𝓓((⊤ : Opens (EucSpace d)), ℂ),
    Ultrafilter.saturatedUltrafilter 𝓓((⊤ : Opens (EucSpace d)), ℂ),
    Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter _,
    exists_nonstandardDelta _ (Ultrafilter.isSaturatedUltrapower_saturatedUltrafilter _)⟩

/-! ### Section 4, Theorem 4.2(i)–(ii): Regularization of Continuous Functions and Polynomials -/

/-- Standard convolution $(f \star \psi)(x) = \int_{\mathbb{R}^d} f(y)\,\psi(x - y)\,dy$. -/
def stdConvContinuous (f : C(EucSpace d, ℂ)) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    SmoothMap (⊤ : Opens (EucSpace d)) ℂ :=
  SmoothMap.ofContDiff
    ((f : EucSpace d → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (ψ : EucSpace d → ℂ))
    (ψ.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      f.continuous.locallyIntegrable ψ.contDiff)

@[simp] theorem stdConvContinuous_apply (f : C(EucSpace d, ℂ))
    (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ)) (x : (⊤ : Opens (EucSpace d))) :
    stdConvContinuous f ψ x = ∫ y, f y * ψ (x.1 - y) := by rfl

theorem stdConvContinuous_extend (f : C(EucSpace d, ℂ)) (ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ))
    (x : EucSpace d) : (stdConvContinuous f ψ).extend x = ∫ y, (ψ y : ℂ) * f (x - y) := by
  have hx : x ∈ (⊤ : Opens (EucSpace d)) := trivial
  rw [SmoothMap.extend_apply_of_mem _ hx, stdConvContinuous_apply]
  have hsub := integral_sub_left_eq_self (fun y : EucSpace d ↦ f y * (ψ (x - y) : ℂ)) volume x
  simpa only [sub_sub_cancel, mul_comm] using hsub.symm

/-- Non-standard convolution ${}^*f \star \Delta \in {}^*\mathcal{E}(\mathbb{R}^d)$
(Theorem 4.2(i)). -/
def starConvContinuous (f : C(EucSpace d, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    StarSmoothMap U (⊤ : Opens (EucSpace d)) :=
  Filter.Germ.map (stdConvContinuous f) Δ

theorem starConvContinuous_def (f : C(EucSpace d, ℂ))
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) :
    starConvContinuous U f Δ = Filter.Germ.map (stdConvContinuous f) Δ := by rfl

@[simp] theorem starConvContinuous_coe (f : C(EucSpace d, ℂ))
    (ψ : I → 𝓓((⊤ : Opens (EucSpace d)), ℂ)) :
    starConvContinuous U f (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) =
      ((fun i ↦ stdConvContinuous f (ψ i)) : StarSmoothMap U (⊤ : Opens (EucSpace d))) := by rfl

/-- Theorem 4.2(i): For every
$f \in \mathcal{C}(\mathbb{R}^d)$, $({}^*f \star \Delta)(x) = f(x)$ for all $x \in \mathbb{R}^d$. -/
theorem starSmoothEval_starConvContinuous_standard
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (f : C(EucSpace d, ℂ)) (x : EucSpace d) :
    starSmoothEval U (starConvContinuous U f Δ) (x : StarEuc U d) = (f x : StarComplex U) := by
  let φ : C(EucSpace d, ℂ) :=
    ⟨fun y ↦ f (x - y), f.continuous.comp (continuous_const.sub continuous_id)⟩
  have heq : starSmoothEval U (starConvContinuous U f Δ) (x : StarEuc U d) =
      starTestIntegralCont U Δ φ := by
    induction Δ using Filter.Germ.inductionOn with | h ψ =>
      have hx_coe : (x : StarEuc U d) = ((fun _ : I ↦ x) : StarEuc U d) := rfl
      rw [starConvContinuous_coe, hx_coe, starSmoothEval_coe, starTestIntegralCont_coe]
      congr 1; funext i; exact stdConvContinuous_extend f (ψ i) x
  rw [heq, hΔ.integral_cont_eq φ]; simp [φ]

/-- Non-standard convolution ${}^*P \star \Delta \in {}^*\mathcal{E}(\Omega)$ of a polynomial
$P \in \mathbb{C}[x_1,\dots,x_d]$ with $\Delta \in {}^*\mathcal{D}(\mathbb{R}^d)$
(Theorem 4.2(ii)). -/
def starConvPoly (Ω : Opens (EucSpace d)) (P : MvPolynomial (Fin d) ℂ)
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : StarSmoothMap U Ω :=
  starSmoothRestrict U (le_top : Ω ≤ ⊤)
    (starConvContinuous U ⟨polyEvalFun P, (contDiff_polyEvalFun P).continuous⟩ Δ)

theorem starConvPoly_def (Ω : Opens (EucSpace d)) (P : MvPolynomial (Fin d) ℂ)
    (Δ : StarTestFunction U (⊤ : Opens (EucSpace d))) : starConvPoly U Ω P Δ =
      starSmoothRestrict U (le_top : Ω ≤ ⊤)
        (starConvContinuous U ⟨polyEvalFun P, (contDiff_polyEvalFun P).continuous⟩ Δ) := by rfl

private theorem exists_poly_shift_decomp (P : MvPolynomial (Fin d) ℂ) :
    ∃ (n : ℕ) (g : Fin n → MvPolynomial (Fin d) ℂ) (h : Fin n → C(EucSpace d, ℂ)),
      ∀ x y : EucSpace d, polyEvalFun P (x - y) = ∑ k : Fin n, polyEvalFun (g k) x * h k y := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact ⟨1, fun _ ↦ MvPolynomial.C a, fun _ ↦ ContinuousMap.const _ 1, fun _ _ ↦ by simp⟩
  | add P Q hP hQ =>
    rcases hP with ⟨n₁, g₁, h₁, heq₁⟩; rcases hQ with ⟨n₂, g₂, h₂, heq₂⟩
    refine ⟨n₁ + n₂, Fin.addCases g₁ g₂, Fin.addCases h₁ h₂, fun x y ↦ ?_⟩
    rw [polyEvalFun_add, heq₁ x y, heq₂ x y, Fin.sum_univ_add]; simp
  | mul_X P j hP =>
    rcases hP with ⟨n, g, h, heq⟩
    let Yj_cont : C(EucSpace d, ℂ) :=
      ⟨fun y : EucSpace d ↦ -(y j : ℂ),
        (Complex.ofRealCLM.comp (EuclideanSpace.proj j : EucSpace d →L[ℝ] ℝ)).continuous.neg⟩
    refine ⟨n + n, Fin.addCases (fun k ↦ g k * MvPolynomial.X j) g,
      Fin.addCases h (fun k ↦ Yj_cont * h k), fun x y ↦ ?_⟩
    have hsub_j : ((x - y) j : ℂ) = (x j : ℂ) + Yj_cont y := by
      change ((x j - y j : ℝ) : ℂ) = (x j : ℂ) + -(y j : ℂ); push_cast; ring
    rw [polyEvalFun_mul, polyEvalFun_X, heq x y, hsub_j, mul_add,
      Finset.sum_mul, Finset.sum_mul, Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, polyEvalFun_mul, polyEvalFun_X,
      ContinuousMap.mul_apply]
    congr 1 <;> (refine Finset.sum_congr rfl fun k _ ↦ by ring)

private theorem germ_coe_finset_sum {α : Type*} [AddCommMonoid α] {κ : Type*}
    (s : Finset κ) (f : κ → I → α) :
    ((fun i ↦ ∑ k ∈ s, f k i) : Filter.Germ (U : Filter I) α) =
      ∑ k ∈ s, ((f k) : Filter.Germ (U : Filter I) α) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert k s hks ih => simp_rw [Finset.sum_insert hks]; rw [← ih]; rfl

private theorem integrable_and_integral_finset_sum {κ : Type*} (s : Finset κ)
    (f : κ → EucSpace d → ℂ) (hf : ∀ k ∈ s, Integrable (f k) volume) :
    Integrable (fun y ↦ ∑ k ∈ s, f k y) volume ∧
      (∫ y, ∑ k ∈ s, f k y) = ∑ k ∈ s, ∫ y, f k y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hks ih =>
    simp_rw [Finset.sum_insert hks]
    have hk : Integrable (f k) volume := hf k (Finset.mem_insert_self k s)
    rcases ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) with ⟨hs, hsum⟩
    exact ⟨hk.add hs, by rw [integral_add hk hs, hsum]⟩

/-- Theorem 4.2(ii): ${}^*P \star \Delta = {}^*P$ in
${}^*\mathcal{E}(\Omega)$ for all polynomials $P \in \mathbb{C}[\Omega]$. -/
theorem starConvPoly_eq_polyToSmooth {Ω : Opens (EucSpace d)}
    {Δ : StarTestFunction U (⊤ : Opens (EucSpace d))} (hΔ : IsNonstandardDelta U Δ)
    (P : MvPolynomial (Fin d) ℂ) :
    starConvPoly U Ω P Δ = (polyToSmooth Ω P : StarSmoothMap U Ω) := by
  suffices htop : starConvContinuous U ⟨polyEvalFun P, (contDiff_polyEvalFun P).continuous⟩ Δ =
      (polyToSmooth (⊤ : Opens (EucSpace d)) P : StarSmoothMap U (⊤ : Opens (EucSpace d))) by
    rw [starConvPoly_def, htop]
    change starSmoothRestrict U (le_top : Ω ≤ ⊤)
        (((fun _ : I ↦ polyToSmooth (⊤ : Opens (EucSpace d)) P) :
          StarSmoothMap U (⊤ : Opens (EucSpace d)))) =
      ((fun _ : I ↦ polyToSmooth Ω P) : StarSmoothMap U Ω)
    rw [starSmoothRestrict_coe]; congr 1; ext i x; simp [SmoothMap.restrictCLM_apply]
  rcases exists_poly_shift_decomp P with ⟨n, g, h, hdecomp⟩
  let P_cont : C(EucSpace d, ℂ) := ⟨polyEvalFun P, (contDiff_polyEvalFun P).continuous⟩
  have hstd_conv : ∀ ψ : 𝓓((⊤ : Opens (EucSpace d)), ℂ), stdConvContinuous P_cont ψ =
      ∑ k : Fin n, algebraMap ℂ (SmoothMap (⊤ : Opens (EucSpace d)) ℂ) (∫ y, (ψ y : ℂ) * h k y) *
        polyToSmooth (⊤ : Opens (EucSpace d)) (g k) := by
    intro ψ; ext x
    have h_int : ∀ k : Fin n,
        Integrable (fun y ↦ polyEvalFun (g k) x.1 * ((ψ y : ℂ) * h k y)) volume := fun k ↦
      ((ψ.continuous.mul (h k).continuous).integrable_of_hasCompactSupport
        ψ.hasCompactSupport.mul_right).const_mul _
    have h1 := stdConvContinuous_extend P_cont ψ x.1
    rw [SmoothMap.extend_apply_of_mem _ x.2] at h1; rw [h1]
    have h2 : (fun y : EucSpace d ↦ (ψ y : ℂ) * P_cont (x.1 - y)) =
        fun y ↦ ∑ k : Fin n, polyEvalFun (g k) x.1 * ((ψ y : ℂ) * h k y) := by
      ext y; change (ψ y : ℂ) * polyEvalFun P (x.1 - y) = _
      rw [hdecomp x.1 y, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h2, (integrable_and_integral_finset_sum Finset.univ _ (fun k _ ↦ h_int k)).2]
    have hsum_apply : (∑ k : Fin n,
        algebraMap ℂ (SmoothMap (⊤ : Opens (EucSpace d)) ℂ) (∫ y, (ψ y : ℂ) * h k y) *
          polyToSmooth (⊤ : Opens (EucSpace d)) (g k)) x =
        ∑ k : Fin n, (∫ y, (ψ y : ℂ) * h k y) * polyEvalFun (g k) x.1 := by
      simp [SmoothMap.algebraMap_apply]
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [integral_const_mul, mul_comm]
  have hstd_poly : polyToSmooth (⊤ : Opens (EucSpace d)) P =
      ∑ k : Fin n, algebraMap ℂ (SmoothMap (⊤ : Opens (EucSpace d)) ℂ) (h k 0) *
        polyToSmooth (⊤ : Opens (EucSpace d)) (g k) := by
    ext x; have h0 := hdecomp x.1 0; simp only [sub_zero] at h0
    rw [polyToSmooth_apply, h0]
    have hsum_apply : (∑ k : Fin n,
        algebraMap ℂ (SmoothMap (⊤ : Opens (EucSpace d)) ℂ) (h k 0) *
          polyToSmooth (⊤ : Opens (EucSpace d)) (g k)) x =
        ∑ k : Fin n, h k 0 * polyEvalFun (g k) x.1 := by simp [SmoothMap.algebraMap_apply]
    rw [hsum_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  induction Δ using Filter.Germ.inductionOn with | h ψ =>
    change starConvContinuous U P_cont (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) = _
    rw [starConvContinuous_coe]
    have h_coe_conv :
        ((fun i ↦ stdConvContinuous P_cont (ψ i)) : StarSmoothMap U (⊤ : Opens (EucSpace d))) =
        ∑ k : Fin n, algebraMap (StarComplex U) (StarSmoothMap U (⊤ : Opens (EucSpace d)))
          (starTestIntegralCont U (ψ : StarTestFunction U (⊤ : Opens (EucSpace d))) (h k)) *
          (polyToSmooth (⊤ : Opens (EucSpace d)) (g k) :
            StarSmoothMap U (⊤ : Opens (EucSpace d))) := by
      simp_rw [hstd_conv]; exact germ_coe_finset_sum U Finset.univ _
    rw [h_coe_conv]; simp_rw [hΔ.integral_cont_eq]; rw [hstd_poly]
    exact (germ_coe_finset_sum U Finset.univ _).symm


end Papers.arxiv_2403_07206
