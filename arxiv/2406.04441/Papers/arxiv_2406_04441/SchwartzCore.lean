module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2406_04441.L2Semigroup
public import TauCeti.Analysis.Semigroups.Generator.Basic
public import TauCeti.Analysis.Semigroups.Generator.ComplexLinear
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Papers.arxiv_2406_04441.ModelExamples
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Infinitesimal Generator and Schwartz Core of the $L^2$ Schrödinger Semigroup

This module formalizes the second half of Theorem 3.1 (`\label{T:sgL2}`) in Section 3
(`\label{S:sg}`) of Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups and the
Hörmander hypoellipticity condition"*, `arXiv:2406.04441v1` (2024), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Infinitesimal generator `𝓛₂` and domain `D₂`**: `IsInGeneratorDomainL2`,
  `generatorDomainL2`, and `generatorL2`, together with `isInGeneratorDomainL2_iff`,
  `mem_generatorDomainL2_iff`, `isInGeneratorDomainL2_generatorL2`, and
  `generatorL2_eq_of_isInGeneratorDomainL2`.
* **Equivalence with the `TauCeti` generator API**:
  `isComplexLinear_schrodingerC0SemigroupL2`, `mem_domain_schrodingerC0SemigroupL2_iff`,
  `generator_schrodingerC0SemigroupL2_eq`, `mem_complexDomain_schrodingerC0SemigroupL2_iff`,
  and `complexGenerator_schrodingerC0SemigroupL2_eq`.
* **Schwartz space core (`\label{T:sgL2}`)**: `schwartz_mem_generatorDomainL2`,
  `generatorL2_toLp_schwartz`, `schwartz_is_core_generatorL2`, and the Ornstein–Uhlenbeck joint
  non-vacuity witness `generatorL2_schwartz_core_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace Matrix Matrix.Norms.Operator NNReal SchwartzMap

attribute [local instance] Matrix.linftyOpTopologicalSpace

private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev SchwartzC (m : ℕ) := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)
private noncomputable abbrev L2Space (m : ℕ) :=
  Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

private noncomputable def toL2Schwartz (m : ℕ) : SchwartzC m →L[ℂ] L2Space m :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

private theorem toL2Schwartz_apply {m : ℕ} (φ : SchwartzC m) :
    toL2Schwartz m φ = φ.toLp 2 volume :=
  rfl

private theorem denseRange_toL2Schwartz (m : ℕ) : DenseRange (toL2Schwartz m) :=
  SchwartzMap.denseRange_toLpCLM (by simp : (2 : ENNReal) ≠ ⊤)

private theorem norm_cexp_neg_four_pi_sq_I_mul_real (r : ℝ) :
    ‖Complex.exp (-4 * Real.pi ^ 2 * Complex.I * (r : ℂ))‖ = 1 := by
  have heq : -4 * (Real.pi : ℂ) ^ 2 * Complex.I * (r : ℂ) =
      (((-4 * Real.pi ^ 2 * r : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [heq]; exact Complex.norm_exp_ofReal_mul_I _

private theorem opNorm_schrodingerSemigroupL2_le_on_Icc {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) {a b : ℝ} :
    ∃ M : ℝ, 0 < M ∧ ∀ s ∈ Set.Icc a b, ‖schrodingerSemigroupL2 Q B s‖ ≤ M := by
  refine ⟨max 1 (Real.exp (max (-B.trace / 2 * a) (-B.trace / 2 * b))), by positivity,
    fun s hs ↦ ?_⟩
  refine (opNorm_schrodingerSemigroupL2_le Q B s).trans
    ((Real.exp_le_exp.mpr ?_).trans (le_max_right _ _))
  by_cases hb : 0 ≤ -B.trace / 2
  · exact (mul_le_mul_of_nonneg_left hs.2 hb).trans (le_max_right _ _)
  · push Not at hb
    exact (mul_le_mul_of_nonpos_left hs.1 hb.le).trans (le_max_left _ _)

section GeneratorDefinitionAndTauCetiBridge

/-- `IsInGeneratorDomainL2 Q B f g` holds when `t⁻¹ • (𝒯(t) f - f) → g` in `L²(ℝ^m, ℂ)` as
`t → 0⁺` (`\label{T:sgL2}`). -/
def IsInGeneratorDomainL2 {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) : Prop :=
  Tendsto (fun t : ℝ ↦ t⁻¹ • (schrodingerSemigroupL2 Q B t f - f)) (𝓝[>] 0) (𝓝 g)

/-- Definitional characterization of `IsInGeneratorDomainL2`. -/
@[simp]
theorem isInGeneratorDomainL2_iff {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    IsInGeneratorDomainL2 Q B f g ↔
      Tendsto (fun t : ℝ ↦ t⁻¹ • (schrodingerSemigroupL2 Q B t f - f)) (𝓝[>] 0) (𝓝 g) := by
  exact Iff.rfl

private theorem isInGeneratorDomainL2_add {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    {f₁ f₂ g₁ g₂ : L2Space m}
    (hg₁ : IsInGeneratorDomainL2 Q B f₁ g₁) (hg₂ : IsInGeneratorDomainL2 Q B f₂ g₂) :
    IsInGeneratorDomainL2 Q B (f₁ + f₂) (g₁ + g₂) := by
  have heq :
      (fun t : ℝ ↦ t⁻¹ • (schrodingerSemigroupL2 Q B t (f₁ + f₂) - (f₁ + f₂))) =
        fun t : ℝ ↦
          t⁻¹ • (schrodingerSemigroupL2 Q B t f₁ - f₁) +
            t⁻¹ • (schrodingerSemigroupL2 Q B t f₂ - f₂) := by
    funext t; simp only [map_add, add_sub_add_comm, smul_add]
  rw [isInGeneratorDomainL2_iff, heq]
  exact hg₁.add hg₂

private theorem isInGeneratorDomainL2_smul {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (c : ℂ) {f g : L2Space m} (hg : IsInGeneratorDomainL2 Q B f g) :
    IsInGeneratorDomainL2 Q B (c • f) (c • g) := by
  have heq :
      (fun t : ℝ ↦ t⁻¹ • (schrodingerSemigroupL2 Q B t (c • f) - c • f)) =
        fun t : ℝ ↦ c • (t⁻¹ • (schrodingerSemigroupL2 Q B t f - f)) := by
    funext t; simp only [map_smul, ← smul_sub, smul_comm t⁻¹ c]
  rw [isInGeneratorDomainL2_iff, heq]
  exact hg.const_smul c

/-- Domain `D₂` of the infinitesimal generator `𝓛₂` of `{𝒯(t)}_{t ≥ 0}` in `L²(ℝ^m, ℂ)`
(`\label{T:sgL2}`). -/
def generatorDomainL2 {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) where
  carrier := {f | ∃ g, IsInGeneratorDomainL2 Q B f g}
  zero_mem' := ⟨0, by simp [IsInGeneratorDomainL2]⟩
  add_mem' := by rintro _ _ ⟨_, hg₁⟩ ⟨_, hg₂⟩; exact ⟨_, isInGeneratorDomainL2_add hg₁ hg₂⟩
  smul_mem' := by rintro c _ ⟨_, hg⟩; exact ⟨_, isInGeneratorDomainL2_smul c hg⟩

/-- Membership characterization for `generatorDomainL2`. -/
@[simp]
theorem mem_generatorDomainL2_iff {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))} :
    f ∈ generatorDomainL2 Q B ↔ ∃ g, IsInGeneratorDomainL2 Q B f g := by
  exact Iff.rfl

/-- Infinitesimal generator `𝓛₂ : D₂ →ₗ[ℂ] L²(ℝ^m, ℂ)` of `{𝒯(t)}_{t ≥ 0}` (`\label{T:sgL2}`). -/
noncomputable def generatorL2 {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ) :
    generatorDomainL2 Q B →ₗ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) where
  toFun f := Classical.choose (mem_generatorDomainL2_iff.mp f.2)
  map_add' f₁ f₂ := by
    exact tendsto_nhds_unique (Classical.choose_spec (mem_generatorDomainL2_iff.mp (f₁ + f₂).2))
      (isInGeneratorDomainL2_add (Classical.choose_spec (mem_generatorDomainL2_iff.mp f₁.2))
        (Classical.choose_spec (mem_generatorDomainL2_iff.mp f₂.2)))
  map_smul' c f := by
    exact tendsto_nhds_unique (Classical.choose_spec (mem_generatorDomainL2_iff.mp (c • f).2))
      (isInGeneratorDomainL2_smul c (Classical.choose_spec (mem_generatorDomainL2_iff.mp f.2)))

/-- Every element `f` of `generatorDomainL2 Q B` satisfies `IsInGeneratorDomainL2 Q B f (𝓛₂ f)`. -/
theorem isInGeneratorDomainL2_generatorL2 {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (f : generatorDomainL2 Q B) :
    IsInGeneratorDomainL2 Q B f (generatorL2 Q B f) := by
  simp only [generatorL2]
  exact Classical.choose_spec (mem_generatorDomainL2_iff.mp f.2)

/-- Uniqueness of the `L²` generator value from `IsInGeneratorDomainL2`. -/
theorem generatorL2_eq_of_isInGeneratorDomainL2 {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} {f : generatorDomainL2 Q B}
    {g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg : IsInGeneratorDomainL2 Q B f g) : generatorL2 Q B f = g :=
  tendsto_nhds_unique (isInGeneratorDomainL2_generatorL2 Q B f) hg

/-- The `TauCeti` C₀-semigroup `schrodingerC0SemigroupL2 Q B` is complex linear. -/
theorem isComplexLinear_schrodingerC0SemigroupL2 {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) :
    (schrodingerC0SemigroupL2 Q B).IsComplexLinear :=
  (TauCeti.Semigroups.StronglyContinuousSemigroup.isComplexLinear_iff _).mpr fun t z f ↦
    (schrodingerC0SemigroupL2_apply Q B t (z • f)).trans
      ((map_smul (schrodingerSemigroupL2 Q B (t : ℝ)) z f).trans
        (congrArg (z • ·) (schrodingerC0SemigroupL2_apply Q B t f).symm))

/-- The real `TauCeti` generator domain of `schrodingerC0SemigroupL2 Q B` coincides with
`generatorDomainL2 Q B`. -/
theorem mem_domain_schrodingerC0SemigroupL2_iff {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    f ∈ (schrodingerC0SemigroupL2 Q B).domain ↔ f ∈ generatorDomainL2 Q B := by
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.mem_domain_iff_tendsto,
    mem_generatorDomainL2_iff]
  refine exists_congr fun g ↦ tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [one_div, schrodingerC0SemigroupL2_realOperator_apply Q B ht.le f]

/-- The real `TauCeti` generator of `schrodingerC0SemigroupL2 Q B` equals the real scalar
restriction of `generatorL2 Q B`. -/
theorem generator_schrodingerC0SemigroupL2_eq {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) :
    (schrodingerC0SemigroupL2 Q B).generator =
      ({ domain := generatorDomainL2 Q B
         toFun := generatorL2 Q B } :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →ₗ.[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))).restrictScalars ℝ := by
  refine LinearPMap.ext ?_ ?_
  · ext f
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain,
      LinearPMap.mem_restrictScalars_domain ℝ]
    exact mem_domain_schrodingerC0SemigroupL2_iff Q B f
  · intro f hf hf'
    rw [LinearPMap.restrictScalars_apply]
    have hmem : f ∈ (schrodingerC0SemigroupL2 Q B).domain := by
      rwa [← TauCeti.Semigroups.StronglyContinuousSemigroup.generator_domain
        (schrodingerC0SemigroupL2 Q B)]
    refine (schrodingerC0SemigroupL2 Q B).generator_eq_of_tendsto hmem ?_
    have hlim := isInGeneratorDomainL2_generatorL2 Q B
      ⟨f, (LinearPMap.mem_restrictScalars_domain ℝ _).mp hf'⟩
    rw [isInGeneratorDomainL2_iff] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [one_div, schrodingerC0SemigroupL2_realOperator_apply Q B ht.le f]

/-- The complex `TauCeti` generator domain of `schrodingerC0SemigroupL2 Q B` coincides with
`generatorDomainL2 Q B`. -/
theorem mem_complexDomain_schrodingerC0SemigroupL2_iff {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    f ∈ (schrodingerC0SemigroupL2 Q B).complexDomain
        (isComplexLinear_schrodingerC0SemigroupL2 Q B) ↔
      f ∈ generatorDomainL2 Q B :=
  (TauCeti.Semigroups.StronglyContinuousSemigroup.mem_complexDomain_iff _ _ _).trans
    (mem_domain_schrodingerC0SemigroupL2_iff Q B f)

/-- The complex `TauCeti` generator of `schrodingerC0SemigroupL2 Q B` equals `generatorL2 Q B`
packaged as a `ℂ`-linear partial map on `generatorDomainL2 Q B`. -/
theorem complexGenerator_schrodingerC0SemigroupL2_eq {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) :
    (schrodingerC0SemigroupL2 Q B).complexGenerator
        (isComplexLinear_schrodingerC0SemigroupL2 Q B) =
      { domain := generatorDomainL2 Q B
        toFun := generatorL2 Q B } :=
  (schrodingerC0SemigroupL2 Q B).complexGenerator_eq_of_generator_eq_restrictScalars
    (isComplexLinear_schrodingerC0SemigroupL2 Q B)
    (generator_schrodingerC0SemigroupL2_eq Q B)

end GeneratorDefinitionAndTauCetiBridge

section SchwartzDomainAndAction

private noncomputable def mkRLM {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := hadd, map_smul' := hsmul }

private theorem mkRLM_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) (x : E) :
    mkRLM f hadd hsmul x = f x :=
  rfl

private noncomputable def mulVecCLM {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) : ESp m →L[ℝ] ESp m :=
  mkRLM (fun v : ESp m ↦ WithLp.toLp 2 (M.mulVec v.ofLp))
    (fun x y ↦ by ext i; exact congrFun (Matrix.mulVec_add M x.ofLp y.ofLp) i)
    (fun r x ↦ by ext i; exact congrFun (Matrix.mulVec_smul M r x.ofLp) i)

private theorem one_add_pow_mul_iteratedFDeriv_le {m : ℕ} (k d : ℕ) (Φ : SchwartzC m)
    (η : ESp m) :
    (1 + ‖η‖) ^ k * ‖iteratedFDeriv ℝ d Φ η‖ ≤
      2 ^ k * (SchwartzMap.seminorm ℝ 0 d Φ + SchwartzMap.seminorm ℝ k d Φ) := by
  have h0_nn : 0 ≤ SchwartzMap.seminorm ℝ 0 d Φ := apply_nonneg _ Φ
  have hk_nn : 0 ≤ SchwartzMap.seminorm ℝ k d Φ := apply_nonneg _ Φ
  by_cases hη : ‖η‖ ≤ 1
  · have h1 : (1 + ‖η‖) ^ k * ‖iteratedFDeriv ℝ d Φ η‖ ≤ 2 ^ k * SchwartzMap.seminorm ℝ 0 d Φ :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
        (by simpa using SchwartzMap.le_seminorm ℝ 0 d Φ η) (norm_nonneg _) (by positivity)
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) hk_nn]
  · push Not at hη
    have h1 : (1 + ‖η‖) ^ k ≤ 2 ^ k * ‖η‖ ^ k :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans_eq (mul_pow 2 ‖η‖ k)
    have h2 : ‖η‖ ^ k * ‖iteratedFDeriv ℝ d Φ η‖ ≤ SchwartzMap.seminorm ℝ k d Φ :=
      SchwartzMap.le_seminorm ℝ k d Φ η
    have h12 : (1 + ‖η‖) ^ k * ‖iteratedFDeriv ℝ d Φ η‖ ≤ 2 ^ k * SchwartzMap.seminorm ℝ k d Φ :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) h0_nn]

private theorem hasFDerivAt_quadForm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (η : ESp m) :
    HasFDerivAt (fun u : ESp m ↦ star u.ofLp ⬝ᵥ M.mulVec u.ofLp)
      (mkRLM (fun v ↦ star η.ofLp ⬝ᵥ M.mulVec v.ofLp + star v.ofLp ⬝ᵥ M.mulVec η.ofLp)
        (fun _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add]; ring)
        (fun _ _ ↦ by simp only [star_trivial, WithLp.ofLp_smul, smul_eq_mul,
          Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)) η := by
  let c : Fin m → ESp m →L[ℝ] ℝ := fun k ↦
    mkRLM (fun v ↦ v.ofLp k) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hc : ∀ k u, c k u = u.ofLp k := fun _ _ ↦ rfl
  have heq : (fun u : ESp m ↦ star u.ofLp ⬝ᵥ M.mulVec u.ofLp) =
      fun u ↦ ∑ i : Fin m, ∑ j : Fin m, M i j * (c i u * c j u) := by
    ext u
    simp only [hc, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    ((c i).hasFDerivAt.mul (c j).hasFDerivAt).const_mul (M i j)).congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply, hc,
    smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

private theorem covMatrix_symm_entry {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (s : ℝ) (i j : Fin m) :
    covMatrix Q B s i j = covMatrix Q B s j i := by
  have hH := (covMatrix_isHermitian (B := B) hQ.isHermitian s).eq
  exact congrFun (congrFun hH j) i

private theorem fderiv_fourier_schrodingerSemigroupSchwartz_drift {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (φ : SchwartzC m)
    (ξ : ESp m) (s : ℝ) :
    let η := expDriftCLE Bᵀ (-s) ξ
    let v := WithLp.toLp 2 (Bᵀ.mulVec ξ.ofLp)
    let w := WithLp.toLp 2 (Bᵀ.mulVec η.ofLp)
    fderiv ℝ (fun ζ ↦ (𝓕 (schrodingerSemigroupSchwartz Q B s φ)) ζ) ξ v =
      ((Real.exp (-s * B.trace) : ℝ) : ℂ) * schrodingerMultiplier Q B s η *
        (fderiv ℝ (fun ζ ↦ (𝓕 φ) ζ) η w +
          (-8 * Real.pi ^ 2 * Complex.I *
            ((star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp : ℝ) : ℂ)) * (𝓕 φ) η) := by
  dsimp only
  let A_s : ESp m →L[ℝ] ESp m := (expDriftCLE Bᵀ (-s)).toContinuousLinearMap
  let η : ESp m := expDriftCLE Bᵀ (-s) ξ
  let v : ESp m := WithLp.toLp 2 (Bᵀ.mulVec ξ.ofLp)
  let w : ESp m := WithLp.toLp 2 (Bᵀ.mulVec η.ofLp)
  have hAs_v : A_s v = w := by
    ext i
    simp only [A_s, v, w, η, ContinuousLinearEquiv.coe_coe, expDriftCLE_apply, WithLp.ofLp_toLp,
      Matrix.mulVec_mulVec]
    have hcomm : Commute (NormedSpace.exp ((-s) • Bᵀ)) Bᵀ :=
      ((Commute.refl Bᵀ).smul_left (-s)).exp_left
    exact congrFun (congrFun (congrArg Matrix.mulVec hcomm.eq) ξ.ofLp) i
  let g₁ : ESp m → ℂ := fun ζ ↦ (𝓕 φ) (A_s ζ)
  have hg₁ : HasFDerivAt g₁ ((fderiv ℝ (fun ζ ↦ (𝓕 φ) ζ) η).comp A_s) ξ :=
    ((𝓕 φ).hasFDerivAt η).comp ξ A_s.hasFDerivAt
  let dQ_lin : ESp m →L[ℝ] ℝ :=
    mkRLM (fun u : ESp m ↦
      star η.ofLp ⬝ᵥ (covMatrix Q B s).mulVec u.ofLp +
        star u.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp)
      (fun _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add]; ring)
      (fun _ _ ↦ by simp only [star_trivial, WithLp.ofLp_smul, smul_eq_mul,
        Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)
  let g₂ : ESp m → ℂ := fun ζ ↦ schrodingerMultiplier Q B s (A_s ζ)
  have hg₂ : HasFDerivAt g₂ ((schrodingerMultiplier Q B s η * (-4 * Real.pi ^ 2 * Complex.I)) •
      (Complex.ofRealCLM ∘L (dQ_lin.comp A_s))) ξ := by
    have hq_comp := (hasFDerivAt_quadForm (covMatrix Q B s) η).comp ξ A_s.hasFDerivAt
    have hr_comp :
        HasFDerivAt (fun ζ : ESp m ↦
            ((star (A_s ζ).ofLp ⬝ᵥ (covMatrix Q B s).mulVec (A_s ζ).ofLp : ℝ) : ℂ))
          (Complex.ofRealCLM.comp (dQ_lin.comp A_s)) ξ :=
      (Complex.ofRealCLM.hasFDerivAt (x := star η.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp)).comp
        ξ hq_comp
    refine ((hr_comp.const_mul (-4 * Real.pi ^ 2 * Complex.I)).cexp).congr_fderiv ?_
    ext u
    simp [schrodingerMultiplier_apply, η, A_s, mul_assoc]
  have hprod := (hg₁.mul hg₂).const_mul ((Real.exp (-s * B.trace) : ℝ) : ℂ)
  have hprod_eq :
      (fun ζ : ESp m ↦ ((Real.exp (-s * B.trace) : ℝ) : ℂ) * ((g₁ * g₂) ζ)) =
        fun ζ ↦ (𝓕 (schrodingerSemigroupSchwartz Q B s φ)) ζ := by
    ext ζ; rw [Pi.mul_apply, fourier_schrodingerSemigroupSchwartz]
    simp only [g₁, g₂, schrodingerMultiplier_apply, A_s, ContinuousLinearEquiv.coe_coe,
      expDriftCLE_apply, SchwartzMap.fourier_coe, mul_assoc]
  rw [hprod_eq] at hprod
  have hval := congrArg (fun L : ESp m →L[ℝ] ℂ ↦ L v) hprod.fderiv
  have hsymm : star η.ofLp ⬝ᵥ (covMatrix Q B s).mulVec w.ofLp =
      star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp := by
    have hH := (covMatrix_isHermitian (B := B) hQ.isHermitian s).eq
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    simp only [star_trivial]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH]
  simp only [dQ_lin, mkRLM_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, hAs_v, g₁, g₂, η, A_s, ContinuousLinearEquiv.coe_coe,
    smul_eq_mul, Complex.ofRealCLM_apply] at hval
  rw [hval, hsymm]; push_cast; ring

private theorem hasDerivAt_fourier_schrodingerSemigroupSchwartz {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (φ : SchwartzC m)
    (ξ : ESp m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (𝓕 (schrodingerSemigroupSchwartz Q B r φ)) ξ)
      ((𝓕 (schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B s φ))) ξ) s := by
  let A : ℝ → ESp m := fun r ↦ expDriftCLE Bᵀ (-r) ξ
  let w : ESp m := WithLp.toLp 2 (Bᵀ.mulVec (A s).ofLp)
  have hA_deriv : HasDerivAt A (-w) s := by
    refine ((hasDerivAt_expDriftCLE Bᵀ (-s) ξ).scomp s (hasDerivAt_neg s)).congr_deriv ?_
    ext i
    simp only [w, A, expDriftCLE_apply, WithLp.ofLp_toLp, WithLp.ofLp_neg, Pi.neg_apply,
      neg_one_smul, Matrix.mulVec_mulVec]
  have hF_deriv : HasDerivAt (fun r : ℝ ↦ (𝓕 φ) (A r))
      (-(fderiv ℝ (fun ζ ↦ (𝓕 φ) ζ) (A s) w)) s :=
    (((𝓕 φ).hasFDerivAt (A s)).comp_hasDerivAt s hA_deriv).congr_deriv (by simp)
  let q : ℝ → ℝ := fun r ↦ star (A r).ofLp ⬝ᵥ (covMatrix Q B r).mulVec (A r).ofLp
  have hq_deriv : HasDerivAt q
      (star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp -
        2 * (star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec (A s).ofLp)) s := by
    have hq_sum : q = fun r : ℝ ↦
        ∑ i : Fin m, ∑ j : Fin m, covMatrix Q B r i j * ((A r).ofLp i * (A r).ofLp j) := by
      ext r; simp only [q, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have h_entry_cov : ∀ i j : Fin m, HasDerivAt (fun r : ℝ ↦ covMatrix Q B r i j)
        ((NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) i j) s := fun i j ↦
      (mkRLM (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M i j)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_covMatrix Q B s)
    have h_entry_A : ∀ i : Fin m, HasDerivAt (fun r : ℝ ↦ (A r).ofLp i) (-(w.ofLp i)) s := fun i ↦
      ((mkRLM (fun u : ESp m ↦ u.ofLp i)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).hasFDerivAt.comp_hasDerivAt s hA_deriv).congr_deriv rfl
    rw [hq_sum]
    refine (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      (h_entry_cov i j).mul ((h_entry_A i).mul (h_entry_A j))).congr_deriv ?_
    have hA_inv : expDriftCLE Bᵀ s (A s) = ξ := by
      ext i; simp only [A, expDriftCLE_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      rw [← NormedSpace.exp_add_of_commute (((Commute.refl Bᵀ).smul_left s).smul_right (-s)),
        ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    have h1 : (∑ i : Fin m, ∑ j : Fin m,
          (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) i j *
            ((A s).ofLp i * (A s).ofLp j)) = star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp := by
      rw [← show star (expDriftCLE Bᵀ s (A s)).ofLp ⬝ᵥ Q.mulVec (expDriftCLE Bᵀ s (A s)).ofLp =
        star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp by rw [hA_inv]]
      have hL : (∑ i : Fin m, ∑ j : Fin m,
            (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)) i j *
              ((A s).ofLp i * (A s).ofLp j)) =
          (A s).ofLp ⬝ᵥ (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ)).mulVec
            (A s).ofLp := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hexpT : (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) :=
        (Matrix.exp_transpose (s • B)).symm.trans
          (congrArg NormedSpace.exp (Matrix.transpose_smul s B))
      rw [hL, expDriftCLE_apply, WithLp.ofLp_toLp, star_trivial, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hexpT]
    have h2 : (∑ i : Fin m, ∑ j : Fin m,
          covMatrix Q B s i j * (-(w.ofLp i) * (A s).ofLp j + (A s).ofLp i * -(w.ofLp j))) =
          -2 * (star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec (A s).ofLp) := by
      have hswap : (∑ i : Fin m, ∑ j : Fin m, covMatrix Q B s i j * ((A s).ofLp i * -(w.ofLp j))) =
          ∑ i : Fin m, ∑ j : Fin m, covMatrix Q B s i j * (-(w.ofLp i) * (A s).ofLp j) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [covMatrix_symm_entry hQ s i j]; ring
      simp only [mul_add, Finset.sum_add_distrib, hswap, star_trivial, dotProduct,
        Matrix.mulVec, Finset.mul_sum]
      rw [← two_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [Finset.sum_add_distrib, Pi.mul_apply]; rw [h1, h2]; ring
  have hm_deriv :
      HasDerivAt (fun r : ℝ ↦ Complex.exp (-4 * Real.pi ^ 2 * Complex.I * (q r : ℂ)))
        (Complex.exp (-4 * Real.pi ^ 2 * Complex.I * (q s : ℂ)) *
          (-4 * Real.pi ^ 2 * Complex.I *
            ((star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp -
              2 * (star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec (A s).ofLp) : ℝ) : ℂ))) s :=
    (((hq_deriv.ofReal_comp).const_mul (-4 * Real.pi ^ 2 * Complex.I)).cexp).congr_deriv
      (by push_cast; ring)
  have he_deriv : HasDerivAt (fun r : ℝ ↦ ((Real.exp (-r * B.trace) : ℝ) : ℂ))
      (((Real.exp (-s * B.trace) : ℝ) : ℂ) * (-(B.trace : ℂ))) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-r * B.trace))
        (Real.exp (-s * B.trace) * (-B.trace)) s :=
      (((hasDerivAt_neg s).mul_const B.trace).exp).congr_deriv (by ring)
    exact h1.ofReal_comp.congr_deriv (by push_cast; ring)
  have htot := (he_deriv.mul hF_deriv).mul hm_deriv
  have hfun_eq : (fun r : ℝ ↦ ((Real.exp (-r * B.trace) : ℝ) : ℂ) * (𝓕 φ) (A r) *
        Complex.exp (-4 * Real.pi ^ 2 * Complex.I * (q r : ℂ))) =
      fun r : ℝ ↦ (𝓕 (schrodingerSemigroupSchwartz Q B r φ)) ξ := by
    ext r; rw [fourier_schrodingerSemigroupSchwartz]
    simp only [A, q, expDriftCLE_apply, SchwartzMap.fourier_coe]
  refine (htot.congr_of_eventuallyEq (.of_forall fun r ↦ (congrFun hfun_eq r).symm)).congr_deriv ?_
  rw [fourier_schrodingerDriftOpSchwartz, fderiv_fourier_schrodingerSemigroupSchwartz_drift hQ,
    fourier_schrodingerSemigroupSchwartz]
  simp only [q, A, w, schrodingerMultiplier_apply, expDriftCLE_apply, SchwartzMap.fourier_coe,
    Pi.mul_apply]
  push_cast; ring

private theorem exists_bound_fourier_schrodingerDriftOpSchwartz {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (φ : SchwartzC m)
    {a b : ℝ} (hab : a ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Set.Icc a b, ∀ ξ : ESp m,
      ‖(𝓕 (schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B s φ))) ξ‖ ≤
        K * (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) := by
  let Φ : SchwartzC m := 𝓕 φ
  let D₀ : ℝ := 2 ^ (m + 3) * (SchwartzMap.seminorm ℝ 0 0 Φ + SchwartzMap.seminorm ℝ (m + 3) 0 Φ)
  let D₁ : ℝ := 2 ^ (m + 3) * (SchwartzMap.seminorm ℝ 0 1 Φ + SchwartzMap.seminorm ℝ (m + 3) 1 Φ)
  obtain ⟨C_pos, hC_pos, hC_pos_b⟩ := exists_opNorm_expDriftCLE_bound Bᵀ hab
  obtain ⟨C_neg, _, hC_neg_b⟩ := exists_opNorm_expDriftCLE_bound Bᵀ (neg_le_neg hab)
  let matNorm : Matrix (Fin m) (Fin m) ℝ → ℝ := fun M ↦ ∑ i : Fin m, ∑ j : Fin m, |M i j|
  have hmat_quad : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (u w : ESp m),
      |star u.ofLp ⬝ᵥ M.mulVec w.ofLp| ≤ matNorm M * ‖u‖ * ‖w‖ := by
    intro M u w
    have hcu : ∀ i : Fin m, |u.ofLp i| ≤ ‖u‖ := fun i ↦
      (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le u i)
    have hcw : ∀ j : Fin m, |w.ofLp j| ≤ ‖w‖ := fun j ↦
      (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le w j)
    rw [show star u.ofLp ⬝ᵥ M.mulVec w.ofLp =
        ∑ i : Fin m, ∑ j : Fin m, M i j * (u.ofLp i * w.ofLp j) by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
    calc |∑ i : Fin m, ∑ j : Fin m, M i j * (u.ofLp i * w.ofLp j)|
        ≤ ∑ i : Fin m, |∑ j : Fin m, M i j * (u.ofLp i * w.ofLp j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |M i j * (u.ofLp i * w.ofLp j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ∑ j : Fin m, |M i j| * (‖u‖ * ‖w‖) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hcu i) (hcw j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
      _ = matNorm M * ‖u‖ * ‖w‖ := by dsimp only [matNorm]; simp_rw [← Finset.sum_mul]; ring
  have hcov_c : Continuous (covMatrix Q B) := continuous_iff_continuousAt.mpr fun s ↦
    (hasDerivAt_covMatrix Q B s).differentiableAt.continuousAt
  have hcont_cov : Continuous (fun s : ℝ ↦ matNorm (covMatrix Q B s)) := by
    dsimp only [matNorm]; fun_prop
  obtain ⟨s₃, _, hs₃⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hcont_cov.continuousOn
  let C_Q : ℝ := max 0 (matNorm (covMatrix Q B s₃))
  have hC_Q_b : ∀ s ∈ Set.Icc a b, matNorm (covMatrix Q B s) ≤ C_Q :=
    fun s hs ↦ (hs₃ hs).trans (le_max_right _ _)
  let C_BT : ℝ := ‖mulVecCLM Bᵀ‖
  let C_exp : ℝ := Real.exp (max (|a| * |B.trace|) (|b| * |B.trace|))
  let K : ℝ := C_exp * (C_pos ^ (m + 3) * (C_neg * C_BT * D₁ +
    8 * Real.pi ^ 2 * C_Q * C_neg ^ 2 * C_BT * D₀ + (4 * Real.pi ^ 2 * matNorm Q + |B.trace|) * D₀))
  refine ⟨K, by positivity, fun s hs ξ ↦ ?_⟩
  let η : ESp m := expDriftCLE Bᵀ (-s) ξ
  let v : ESp m := WithLp.toLp 2 (Bᵀ.mulVec ξ.ofLp)
  let w : ESp m := WithLp.toLp 2 (Bᵀ.mulVec η.ofLp)
  have hξ_eq : ξ = expDriftCLE Bᵀ s η := by
    ext i; simp only [η, expDriftCLE_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl Bᵀ).smul_left s).smul_right (-s)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  have hξ_norm : ‖ξ‖ ≤ C_pos * ‖η‖ :=
    (congrArg norm hξ_eq).trans_le (((expDriftCLE Bᵀ s).toContinuousLinearMap.le_opNorm η).trans
      (mul_le_mul_of_nonneg_right (hC_pos_b s hs) (norm_nonneg _)))
  have hη_norm : ‖η‖ ≤ C_neg * ‖ξ‖ :=
    ((expDriftCLE Bᵀ (-s)).toContinuousLinearMap.le_opNorm ξ).trans
      (mul_le_mul_of_nonneg_right
        (hC_neg_b (-s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩) (norm_nonneg _))
  have hv_norm : ‖v‖ ≤ C_BT * ‖ξ‖ := (mulVecCLM Bᵀ).le_opNorm ξ
  have hw_norm : ‖w‖ ≤ C_neg * (C_BT * ‖ξ‖) := by
    have hw_eq : w = expDriftCLE Bᵀ (-s) v := by
      ext i; simp only [w, v, η, expDriftCLE_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec]
      have hcomm : Commute (NormedSpace.exp ((-s) • Bᵀ)) Bᵀ :=
        ((Commute.refl Bᵀ).smul_left (-s)).exp_left
      exact congrFun (congrFun (congrArg Matrix.mulVec hcomm.eq) ξ.ofLp).symm i
    rw [hw_eq]
    exact ((expDriftCLE Bᵀ (-s)).toContinuousLinearMap.le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hC_neg_b (-s) ⟨neg_le_neg hs.2, neg_le_neg hs.1⟩)
        (norm_nonneg _)) |>.trans (mul_le_mul_of_nonneg_left hv_norm (by positivity))
  have h1_le : 1 + ‖ξ‖ ≤ C_pos * (1 + ‖η‖) := by nlinarith [norm_nonneg ξ]
  have hΦ_d : ∀ (d : ℕ) (D : ℝ), (1 + ‖η‖) ^ (m + 3) * ‖iteratedFDeriv ℝ d Φ η‖ ≤ D →
      ‖iteratedFDeriv ℝ d Φ η‖ ≤ C_pos ^ (m + 3) * D * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ)) := by
    intro d D hD
    have hpos1 : 0 < 1 + ‖ξ‖ := by positivity
    rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc ‖iteratedFDeriv ℝ d Φ η‖ * (1 + ‖ξ‖) ^ (m + 3)
        ≤ ‖iteratedFDeriv ℝ d Φ η‖ * (C_pos * (1 + ‖η‖)) ^ (m + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos1.le h1_le _) (norm_nonneg _)
      _ = C_pos ^ (m + 3) * ((1 + ‖η‖) ^ (m + 3) * ‖iteratedFDeriv ℝ d Φ η‖) := by
          rw [mul_pow]; ring
      _ ≤ C_pos ^ (m + 3) * D := mul_le_mul_of_nonneg_left hD (by positivity)
  have hΦ₀_ξ : ‖Φ η‖ ≤ C_pos ^ (m + 3) * D₀ * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ)) := by
    simpa [norm_iteratedFDeriv_zero] using
      hΦ_d 0 D₀ (one_add_pow_mul_iteratedFDeriv_le (m + 3) 0 Φ η)
  have hΦ₁_ξ : ‖fderiv ℝ (fun ζ ↦ Φ ζ) η‖ ≤
      C_pos ^ (m + 3) * D₁ * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ)) := by
    simpa [norm_iteratedFDeriv_one] using
      hΦ_d 1 D₁ (one_add_pow_mul_iteratedFDeriv_le (m + 3) 1 Φ η)
  have hexp_s : Real.exp (-s * B.trace) ≤ C_exp := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_neg]
    have hs_abs : |s| ≤ max |a| |b| := by
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hs.1],
        by linarith [(le_abs_self b).trans (le_max_right |a| |b|), hs.2]⟩
    calc |s| * |B.trace| ≤ max |a| |b| * |B.trace| :=
          mul_le_mul_of_nonneg_right hs_abs (abs_nonneg _)
      _ = max (|a| * |B.trace|) (|b| * |B.trace|) := max_mul_of_nonneg |a| |b| (abs_nonneg _)
  rw [fourier_schrodingerDriftOpSchwartz, norm_neg]
  have hfderiv_Ts := fderiv_fourier_schrodingerSemigroupSchwartz_drift (B := B) hQ φ ξ s
  dsimp only at hfderiv_Ts
  have hmult_one : ‖schrodingerMultiplier Q B s η‖ = 1 := norm_cexp_neg_four_pi_sq_I_mul_real _
  have hpow_drop : (1 + ‖ξ‖) ^ (2 : ℕ) * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ)) =
      (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (1 + ‖ξ‖) 2, ← Real.rpow_add (by positivity : 0 < 1 + ‖ξ‖)]
    congr 1; push_cast; ring
  have hpow_mul : ∀ (A r : ℝ), 0 ≤ A → 0 ≤ r → r ≤ (1 + ‖ξ‖) ^ (2 : ℕ) →
      (A * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ))) * r ≤ A * (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) := by
    intro A r hA hr hr2
    calc (A * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ))) * r
        ≤ (A * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ))) * (1 + ‖ξ‖) ^ (2 : ℕ) := by gcongr
      _ = A * ((1 + ‖ξ‖) ^ (2 : ℕ) * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ))) := by ring
      _ = A * (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) := by rw [hpow_drop]
  have hterm1 :
      ‖fderiv ℝ (fun ζ ↦ (𝓕 (schrodingerSemigroupSchwartz Q B s φ)) ζ) ξ v‖ ≤
        C_exp * (C_pos ^ (m + 3) * (C_neg * C_BT * D₁ +
          8 * Real.pi ^ 2 * C_Q * C_neg ^ 2 * C_BT * D₀)) *
          (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) := by
    rw [hfderiv_Ts, norm_mul, norm_mul, hmult_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h_a : ‖fderiv ℝ (fun ζ ↦ Φ ζ) η w‖ ≤
        C_pos ^ (m + 3) * (C_neg * C_BT * D₁) * (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) := by
      have h1 := ((fderiv ℝ (fun ζ ↦ Φ ζ) η).le_opNorm w).trans
        (mul_le_mul hΦ₁_ξ hw_norm (norm_nonneg _) (by positivity))
      exact (h1.trans_eq (by ring)).trans (hpow_mul _ ‖ξ‖ (by positivity)
        (norm_nonneg _) (by nlinarith [norm_nonneg ξ, sq_nonneg ‖ξ‖]))
    have h_b : ‖-8 * Real.pi ^ 2 * Complex.I *
          ((star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp : ℝ) : ℂ) * Φ η‖ ≤
        C_pos ^ (m + 3) * (8 * Real.pi ^ 2 * C_Q * C_neg ^ 2 * C_BT * D₀) *
          (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) := by
      have hc8 : (-8 * Real.pi ^ 2 * Complex.I *
            ((star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp : ℝ) : ℂ)) =
          ((-8 * Real.pi ^ 2 * (star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp) : ℝ) : ℂ) *
            Complex.I := by push_cast; ring
      rw [norm_mul, hc8, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, neg_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 8 * Real.pi ^ 2)]
      have hq := (hmat_quad (covMatrix Q B s) w η).trans
        (mul_le_mul (mul_le_mul (hC_Q_b s hs) hw_norm (norm_nonneg _) (by positivity))
          hη_norm (norm_nonneg _) (by positivity))
      have hqΦ : 8 * Real.pi ^ 2 * |star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp| * ‖Φ η‖ ≤
          C_pos ^ (m + 3) * (8 * Real.pi ^ 2 * C_Q * C_neg ^ 2 * C_BT * D₀) *
            (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ)) * (‖ξ‖ * ‖ξ‖) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 8 * Real.pi ^ 2))
          hΦ₀_ξ (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact hqΦ.trans (hpow_mul _ (‖ξ‖ * ‖ξ‖) (by positivity) (by positivity)
        (by nlinarith [norm_nonneg ξ]))
    calc Real.exp (-s * B.trace) *
          ‖fderiv ℝ (fun ζ ↦ Φ ζ) η w +
            -8 * Real.pi ^ 2 * Complex.I *
              ((star w.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp : ℝ) : ℂ) * Φ η‖
        ≤ C_exp * (C_pos ^ (m + 3) * (C_neg * C_BT * D₁) * (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) +
            C_pos ^ (m + 3) * (8 * Real.pi ^ 2 * C_Q * C_neg ^ 2 * C_BT * D₀) *
              (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ))) :=
          mul_le_mul hexp_s ((norm_add_le _ _).trans (add_le_add h_a h_b))
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hterm2 :
      ‖(4 * Real.pi ^ 2 * Complex.I * ((star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp : ℝ) : ℂ) +
          (B.trace : ℂ)) * (𝓕 (schrodingerSemigroupSchwartz Q B s φ)) ξ‖ ≤
        C_exp * (C_pos ^ (m + 3) * ((4 * Real.pi ^ 2 * matNorm Q + |B.trace|) * D₀)) *
          (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ)) := by
    rw [norm_mul, fourier_schrodingerSemigroupSchwartz, norm_mul, norm_mul,
      norm_cexp_neg_four_pi_sq_I_mul_real _, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← SchwartzMap.fourier_coe]
    have hcoeff : ‖4 * Real.pi ^ 2 * Complex.I * ((star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp : ℝ) : ℂ) +
          (B.trace : ℂ)‖ ≤ (4 * Real.pi ^ 2 * matNorm Q + |B.trace|) * (1 + ‖ξ‖) ^ (2 : ℕ) := by
      have hc4 : (4 * Real.pi ^ 2 * Complex.I * ((star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp : ℝ) : ℂ)) =
          ((4 * Real.pi ^ 2 * (star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      refine (norm_add_le _ _).trans ?_
      rw [hc4, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2), Complex.norm_real,
        Real.norm_eq_abs]
      have hq := hmat_quad Q ξ ξ
      have h1 : ‖ξ‖ * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ (2 : ℕ) := by nlinarith [norm_nonneg ξ]
      have h2 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ (2 : ℕ) := by nlinarith [norm_nonneg ξ]
      have hmat_nn : 0 ≤ matNorm Q :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
      have hterm_a : 4 * Real.pi ^ 2 * |star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp| ≤
          (4 * Real.pi ^ 2 * matNorm Q) * (1 + ‖ξ‖) ^ (2 : ℕ) :=
        calc 4 * Real.pi ^ 2 * |star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp|
            ≤ 4 * Real.pi ^ 2 * (matNorm Q * (‖ξ‖ * ‖ξ‖)) :=
              mul_le_mul_of_nonneg_left (hq.trans_eq (mul_assoc _ _ _)) (by positivity)
          _ ≤ (4 * Real.pi ^ 2 * matNorm Q) * (1 + ‖ξ‖) ^ (2 : ℕ) :=
              (mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left h1 (by positivity))
      have hterm_b : |B.trace| ≤ |B.trace| * (1 + ‖ξ‖) ^ (2 : ℕ) :=
        le_mul_of_one_le_right (abs_nonneg _) h2
      linarith
    calc ‖4 * Real.pi ^ 2 * Complex.I * ((star ξ.ofLp ⬝ᵥ Q.mulVec ξ.ofLp : ℝ) : ℂ) +
            (B.trace : ℂ)‖ * (Real.exp (-s * B.trace) * ‖Φ η‖)
        ≤ ((4 * Real.pi ^ 2 * matNorm Q + |B.trace|) * (1 + ‖ξ‖) ^ (2 : ℕ)) *
            (C_exp * (C_pos ^ (m + 3) * D₀ * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ)))) := by gcongr
      _ = C_exp * (C_pos ^ (m + 3) * ((4 * Real.pi ^ 2 * matNorm Q + |B.trace|) * D₀)) *
            ((1 + ‖ξ‖) ^ (2 : ℕ) * (1 + ‖ξ‖) ^ (-((m + 3 : ℕ) : ℝ))) := by ring
      _ = _ := by rw [hpow_drop]
  exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq (by dsimp only [K]; ring)

private theorem hasDerivAt_toLp_schrodingerSemigroupSchwartz {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (t : ℝ) (φ : SchwartzC m) :
    HasDerivAt (fun s : ℝ ↦ toL2Schwartz m (schrodingerSemigroupSchwartz Q B s φ))
      (toL2Schwartz m
        (schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B t φ))) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  let Δ : ℝ → SchwartzC m := fun h ↦
    h⁻¹ • (schrodingerSemigroupSchwartz Q B (t + h) φ - schrodingerSemigroupSchwartz Q B t φ) -
      schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B t φ)
  have hnorm_eq :
      (fun h : ℝ ↦
        ‖h⁻¹ • (toL2Schwartz m (schrodingerSemigroupSchwartz Q B (t + h) φ) -
          toL2Schwartz m (schrodingerSemigroupSchwartz Q B t φ)) -
          toL2Schwartz m (schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B t φ))‖) =
        fun h : ℝ ↦ (∫ ξ : ESp m, ‖(𝓕 (Δ h)) ξ‖ ^ 2) ^ (2 : ℝ)⁻¹ := by
    ext h
    have hΔ :
        h⁻¹ • (toL2Schwartz m (schrodingerSemigroupSchwartz Q B (t + h) φ) -
          toL2Schwartz m (schrodingerSemigroupSchwartz Q B t φ)) -
          toL2Schwartz m (schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B t φ)) =
          toL2Schwartz m (Δ h) := by
      simp only [Δ, map_sub, ← IsScalarTower.algebraMap_smul ℂ h⁻¹, map_smul]
    rw [hΔ, toL2Schwartz_apply, SchwartzMap.norm_toLp' (by simp) (by simp)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← SchwartzMap.integral_norm_sq_fourier (Δ h)]
  rw [hnorm_eq]
  obtain ⟨K, _, hK_bound⟩ :=
    exists_bound_fourier_schrodingerDriftOpSchwartz hQ φ (by linarith : t - 1 ≤ t + 1)
  let w_ξ : ESp m → ℝ := fun ξ ↦ (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ))
  have hF_eval_all : ∀ (h : ℝ) (ξ : ESp m), (𝓕 (Δ h)) ξ =
      h⁻¹ • ((𝓕 (schrodingerSemigroupSchwartz Q B (t + h) φ)) ξ -
        (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ) -
        (𝓕 (schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B t φ))) ξ := by
    intro h ξ
    simp only [Δ, ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), map_sub,
      ← IsScalarTower.algebraMap_smul ℂ h⁻¹, map_smul, sub_apply, smul_apply]
  have hlim :
      Tendsto (fun h : ℝ ↦ ∫ ξ : ESp m, ‖(𝓕 (Δ h)) ξ‖ ^ 2) (𝓝[≠] 0)
        (𝓝 (∫ _ : ESp m, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ (2 * K) ^ 2 * w_ξ ξ) ?_ ?_ ?_ ?_
    · filter_upwards with h
      exact (𝓕 (Δ h)).continuous.norm.pow 2 |>.aestronglyMeasurable
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hh
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (sq_nonneg _), hF_eval_all]
      have h_mvt :
          ‖(𝓕 (schrodingerSemigroupSchwartz Q B (t + h) φ)) ξ -
            (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ‖ ≤ (K * w_ξ ξ) * |h| := by
        have hseg : segment ℝ t (t + h) ⊆ Set.Icc (t - 1) (t + 1) := by
          intro r hr; rw [segment_eq_image] at hr; obtain ⟨θ, hθ, rfl⟩ := hr
          simp only [smul_eq_mul]; constructor <;> nlinarith [hθ.1, hθ.2, hh.1, hh.2]
        have h1 := (convex_segment t (t + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s : ℝ ↦ (𝓕 (schrodingerSemigroupSchwartz Q B s φ)) ξ)
          (f' := fun s : ℝ ↦
            (𝓕 (schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B s φ))) ξ)
          (fun s _ ↦ (hasDerivAt_fourier_schrodingerSemigroupSchwartz hQ φ ξ s).hasDerivWithinAt)
          (fun s hs ↦ hK_bound s (hseg hs) ξ)
          (left_mem_segment ℝ t (t + h)) (right_mem_segment ℝ t (t + h))
        simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h1
      have h_slope :
          ‖h⁻¹ • ((𝓕 (schrodingerSemigroupSchwartz Q B (t + h) φ)) ξ -
            (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ)‖ ≤ K * w_ξ ξ := by
        by_cases hh0 : h = 0
        · subst hh0; simp only [inv_zero, zero_smul, norm_zero]; positivity
        · rw [norm_smul, Real.norm_eq_abs, abs_inv]
          calc |h|⁻¹ * ‖(𝓕 (schrodingerSemigroupSchwartz Q B (t + h) φ)) ξ -
                  (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ‖
              ≤ |h|⁻¹ * ((K * w_ξ ξ) * |h|) :=
                mul_le_mul_of_nonneg_left h_mvt (inv_nonneg.mpr (abs_nonneg h))
            _ = K * w_ξ ξ := by
                rw [mul_comm (K * w_ξ ξ) |h|, ← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh0),
                  one_mul]
      have h_tot :
          ‖h⁻¹ • ((𝓕 (schrodingerSemigroupSchwartz Q B (t + h) φ)) ξ -
            (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ) -
            (𝓕 (schrodingerDriftOpSchwartz Q B (schrodingerSemigroupSchwartz Q B t φ))) ξ‖ ≤
            2 * K * w_ξ ξ :=
        (norm_sub_le _ _).trans ((add_le_add h_slope
          (hK_bound t ⟨by linarith, by linarith⟩ ξ)).trans_eq (by ring))
      have hw_sq : (w_ξ ξ) ^ 2 ≤ w_ξ ξ := by
        dsimp only [w_ξ]; rw [sq]
        refine mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ξ]) ?_)
        have hm : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _; linarith
      calc _ ≤ (2 * K * w_ξ ξ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h_tot 2
        _ = (2 * K) ^ 2 * (w_ξ ξ) ^ 2 := by ring
        _ ≤ (2 * K) ^ 2 * w_ξ ξ := mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _)
    · exact (integrable_one_add_norm (E := ESp m) (r := (m + 1 : ℕ))
        (by simp [finrank_euclideanSpace])).const_mul ((2 * K) ^ 2)
    · filter_upwards with ξ
      simp_rw [hF_eval_all]
      have hd :=
        (hasDerivAt_fourier_schrodingerSemigroupSchwartz (B := B) hQ φ ξ t).tendsto_slope_zero
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2)
  simp only [integral_zero] at hlim
  exact (hlim.rpow_const (Or.inr (by positivity))).trans_eq (by simp)

private theorem schrodingerSemigroupL2_toLp_schwartz_sub_eq_integral {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.PosSemidef) (φ : SchwartzC m) (t : ℝ) :
    schrodingerSemigroupL2 Q B t (toL2Schwartz m φ) - toL2Schwartz m φ =
      ∫ s in (0 : ℝ)..t,
        schrodingerSemigroupL2 Q B s (toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ)) := by
  have hderiv :
      ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun r : ℝ ↦ toL2Schwartz m (schrodingerSemigroupSchwartz Q B r φ))
          (schrodingerSemigroupL2 Q B s (toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ))) s := by
    intro s _
    refine (hasDerivAt_toLp_schrodingerSemigroupSchwartz hQ s φ).congr_deriv ?_
    rw [schrodingerDriftOpSchwartz_schrodingerSemigroupSchwartz_comm hQ s φ]
    exact (schrodingerSemigroupL2_toLp_schwartz Q B s (schrodingerDriftOpSchwartz Q B φ)).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_schrodingerSemigroupL2 Q B _).intervalIntegrable 0 t)
  rw [schrodingerSemigroupSchwartz_zero] at hftc
  dsimp only [toL2Schwartz] at hftc ⊢
  rw [schrodingerSemigroupL2_toLp_schwartz]
  exact hftc.symm

private theorem isInGeneratorDomainL2_toLp_schwartz {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (φ : SchwartzC m) :
    IsInGeneratorDomainL2 Q B (toL2Schwartz m φ)
      (toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ)) := by
  rw [isInGeneratorDomainL2_iff, tendsto_iff_norm_sub_tendsto_zero]
  obtain ⟨M, hM_pos, hM_b⟩ := opNorm_schrodingerSemigroupL2_le_on_Icc Q B (a := 0) (b := 1)
  have hsub_le : ∀ (ψ : SchwartzC m) {t : ℝ}, 0 ≤ t → t ≤ 1 →
      ‖schrodingerSemigroupL2 Q B t (toL2Schwartz m ψ) - toL2Schwartz m ψ‖ ≤
        M * ‖toL2Schwartz m (schrodingerDriftOpSchwartz Q B ψ)‖ * t := by
    intro ψ t ht0 ht1
    rw [schrodingerSemigroupL2_toLp_schwartz_sub_eq_integral hQ]
    simpa [sub_zero, abs_of_nonneg ht0] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (C := M * ‖toL2Schwartz m (schrodingerDriftOpSchwartz Q B ψ)‖) fun s hs ↦
          ((schrodingerSemigroupL2 Q B s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hM_b s ⟨(Set.uIoc_of_le ht0 ▸ hs).1.le,
              (Set.uIoc_of_le ht0 ▸ hs).2.trans ht1⟩) (norm_nonneg _))
  let C : ℝ := M * ‖toL2Schwartz m (schrodingerDriftOpSchwartz Q B
    (schrodingerDriftOpSchwartz Q B φ))‖
  have hC_nn : 0 ≤ C := by positivity
  refine squeeze_zero_norm' ?_
    (((continuous_const (y := C)).mul continuous_id).tendsto' 0 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have h_id : t⁻¹ • (schrodingerSemigroupL2 Q B t (toL2Schwartz m φ) - toL2Schwartz m φ) -
      toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ) =
      t⁻¹ • ∫ s in (0 : ℝ)..t,
        (schrodingerSemigroupL2 Q B s (toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ)) -
          toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ)) := by
    rw [schrodingerSemigroupL2_toLp_schwartz_sub_eq_integral hQ,
      intervalIntegral.integral_sub
        ((continuous_schrodingerSemigroupL2 Q B _).intervalIntegrable 0 t)
        intervalIntegrable_const, intervalIntegral.integral_const, smul_sub]
    simp [sub_zero, inv_smul_smul₀ ht.1.ne']
  change ‖t⁻¹ • (schrodingerSemigroupL2 Q B t (toL2Schwartz m φ) - toL2Schwartz m φ) -
    toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ)‖ ≤ C * t
  rw [h_id, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht.1)]
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := C * t) fun s hs ↦
      (hsub_le _ (Set.uIoc_of_le ht.1.le ▸ hs).1.le
        ((Set.uIoc_of_le ht.1.le ▸ hs).2.trans ht.2)).trans
        (mul_le_mul_of_nonneg_left (Set.uIoc_of_le ht.1.le ▸ hs).2 hC_nn)
  simp only [sub_zero, abs_of_pos ht.1] at hint_norm
  calc t⁻¹ * ‖∫ s in (0 : ℝ)..t,
          (schrodingerSemigroupL2 Q B s (toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ)) -
            toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ))‖
      ≤ t⁻¹ * (C * t * t) := mul_le_mul_of_nonneg_left hint_norm (inv_nonneg.mpr ht.1.le)
    _ = C * t := by field_simp [ht.1.ne']

/-- Every Schwartz function `φ ∈ 𝓢(ℝ^m, ℂ)` belongs to the domain `D₂` of the infinitesimal
generator `𝓛₂` (`\label{T:sgL2}`). -/
theorem schwartz_mem_generatorDomainL2 {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    SchwartzMap.toLpCLM ℂ ℂ 2 volume φ ∈ generatorDomainL2 Q B :=
  mem_generatorDomainL2_iff.mpr
    ⟨toL2Schwartz m (schrodingerDriftOpSchwartz Q B φ), isInGeneratorDomainL2_toLp_schwartz hQ φ⟩

/-- On `𝓢(ℝ^m, ℂ)`, the `L²` generator `𝓛₂` coincides with the differential operator `𝓛`
(`\label{T:sgL2}`). -/
@[simp]
theorem generatorL2_toLp_schwartz {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    generatorL2 Q B ⟨φ.toLp 2 volume, schwartz_mem_generatorDomainL2 hQ φ⟩ =
      (schrodingerDriftOpSchwartz Q B φ).toLp 2 volume :=
  generatorL2_eq_of_isInGeneratorDomainL2 (isInGeneratorDomainL2_toLp_schwartz hQ φ)

/-- Variant of `generatorL2_toLp_schwartz` stated in terms of `SchwartzMap.toLpCLM`. -/
theorem generatorL2_toLpCLM_schwartz {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    generatorL2 Q B ⟨SchwartzMap.toLpCLM ℂ ℂ 2 volume φ,
        schwartz_mem_generatorDomainL2 hQ φ⟩ =
      SchwartzMap.toLpCLM ℂ ℂ 2 volume (schrodingerDriftOpSchwartz Q B φ) :=
  generatorL2_toLp_schwartz hQ φ

end SchwartzDomainAndAction

section SchwartzCoreTheorem

private noncomputable def resolventRate {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  max 0 (-B.trace / 2) + 1

private theorem resolventRate_pos {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : 0 < resolventRate B := by
  dsimp only [resolventRate]; have := le_max_left (0 : ℝ) (-B.trace / 2); linarith

private theorem neg_half_trace_sub_resolventRate_le {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    -B.trace / 2 - resolventRate B ≤ -1 := by
  dsimp only [resolventRate]; have := le_max_right (0 : ℝ) (-B.trace / 2); linarith

private theorem norm_exp_resolventRate_smul_semigroup_le {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (u : L2Space m) {t : ℝ} (ht : 0 ≤ t) :
    ‖Real.exp (-resolventRate B * t) • schrodingerSemigroupL2 Q B t u‖ ≤ ‖u‖ * Real.exp (-t) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_schrodingerSemigroupL2,
    ← mul_assoc, ← Real.exp_add, mul_comm _ ‖u‖]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hle : -resolventRate B + -B.trace / 2 ≤ -1 := by
    linarith [neg_half_trace_sub_resolventRate_le B]
  have heq : -resolventRate B * t + -B.trace / 2 * t = (-resolventRate B + -B.trace / 2) * t := by
    ring
  rw [heq]; nlinarith

private theorem schrodingerSemigroupL2_slope_right_eq {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (g : generatorDomainL2 Q B) (r s : ℝ) :
    (r - s)⁻¹ • (schrodingerSemigroupL2 Q B r g - schrodingerSemigroupL2 Q B s g) -
        schrodingerSemigroupL2 Q B s (generatorL2 Q B g) =
      schrodingerSemigroupL2 Q B s
        ((r - s)⁻¹ • (schrodingerSemigroupL2 Q B (r - s) g - g) - generatorL2 Q B g) := by
  have hsemi : schrodingerSemigroupL2 Q B r g =
      schrodingerSemigroupL2 Q B s (schrodingerSemigroupL2 Q B (r - s) g) := by
    rw [← ContinuousLinearMap.comp_apply, ← schrodingerSemigroupL2_add, add_sub_cancel]
  rw [hsemi, ← (schrodingerSemigroupL2 Q B s).map_sub,
    ← IsScalarTower.algebraMap_smul ℂ (r - s)⁻¹, ← (schrodingerSemigroupL2 Q B s).map_smul,
    IsScalarTower.algebraMap_smul ℂ (r - s)⁻¹, ← (schrodingerSemigroupL2 Q B s).map_sub]

private theorem schrodingerSemigroupL2_slope_left_eq {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (g : generatorDomainL2 Q B) (r s : ℝ) :
    (r - s)⁻¹ • (schrodingerSemigroupL2 Q B r g - schrodingerSemigroupL2 Q B s g) -
        schrodingerSemigroupL2 Q B s (generatorL2 Q B g) =
      schrodingerSemigroupL2 Q B r
          ((s - r)⁻¹ • (schrodingerSemigroupL2 Q B (s - r) g - g) - generatorL2 Q B g) +
        (schrodingerSemigroupL2 Q B r (generatorL2 Q B g) -
          schrodingerSemigroupL2 Q B s (generatorL2 Q B g)) := by
  symm
  have hsemi : schrodingerSemigroupL2 Q B r (schrodingerSemigroupL2 Q B (s - r) g) =
      schrodingerSemigroupL2 Q B s g := by
    rw [← ContinuousLinearMap.comp_apply, ← schrodingerSemigroupL2_add, add_sub_cancel]
  rw [(schrodingerSemigroupL2 Q B r).map_sub, sub_add_sub_cancel,
    ← IsScalarTower.algebraMap_smul ℂ (s - r)⁻¹, (schrodingerSemigroupL2 Q B r).map_smul,
    IsScalarTower.algebraMap_smul ℂ (s - r)⁻¹, (schrodingerSemigroupL2 Q B r).map_sub, hsemi,
    ← neg_sub r s, inv_neg, ← neg_sub (schrodingerSemigroupL2 Q B r g), neg_smul_neg]

private theorem hasDerivAt_schrodingerSemigroupL2_pos {m : ℕ}
    {Q B : Matrix (Fin m) (Fin m) ℝ} (g : generatorDomainL2 Q B) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r : ℝ ↦ schrodingerSemigroupL2 Q B r g)
      (schrodingerSemigroupL2 Q B s (generatorL2 Q B g)) s := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hg_lim := Metric.tendsto_nhdsWithin_nhds.mp
    ((isInGeneratorDomainL2_iff Q B g (generatorL2 Q B g)).mp
      (isInGeneratorDomainL2_generatorL2 Q B g))
  obtain ⟨M, hM_pos, hM_b⟩ := opNorm_schrodingerSemigroupL2_le_on_Icc Q B (a := s - 1) (b := s)
  obtain ⟨δ₁, hδ₁, hlim₁⟩ := hg_lim (ε / (‖schrodingerSemigroupL2 Q B s‖ + 1)) (by positivity)
  obtain ⟨δ₂, hδ₂, hlim₂⟩ := hg_lim (ε / (2 * M)) (by positivity)
  obtain ⟨δ₃, hδ₃, hcont₃⟩ := Metric.continuousAt_iff.mp
    ((continuous_schrodingerSemigroupL2 Q B (generatorL2 Q B g)).continuousAt (x := s))
    (ε / 2) (half_pos hε)
  refine ⟨min (min δ₁ δ₂) (min δ₃ (min 1 s)), by positivity, fun r hr_ne hr_dist ↦ ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hr_ne
  rw [Real.dist_eq] at hr_dist
  simp only [dist_eq_norm] at hlim₁ hlim₂ hcont₃
  rw [dist_eq_norm, slope_def_module]
  by_cases hrs : s < r
  · have hpos : 0 < r - s := sub_pos.mpr hrs
    have h1_dist : dist (r - s) 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hr_dist ((min_le_left _ _).trans (min_le_left _ _))
    have h1 := hlim₁ (show r - s ∈ Set.Ioi 0 from hpos) h1_dist
    rw [schrodingerSemigroupL2_slope_right_eq g r s]
    calc ‖schrodingerSemigroupL2 Q B s
            ((r - s)⁻¹ • (schrodingerSemigroupL2 Q B (r - s) g - g) - generatorL2 Q B g)‖
        ≤ (‖schrodingerSemigroupL2 Q B s‖ + 1) *
            ‖(r - s)⁻¹ • (schrodingerSemigroupL2 Q B (r - s) g - g) - generatorL2 Q B g‖ :=
          ((schrodingerSemigroupL2 Q B s).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ < (‖schrodingerSemigroupL2 Q B s‖ + 1) * (ε / (‖schrodingerSemigroupL2 Q B s‖ + 1)) :=
          mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  · push Not at hrs
    have hlt : r < s := lt_of_le_of_ne hrs hr_ne
    have hpos : 0 < s - r := sub_pos.mpr hlt
    have hd_sr : |r - s| = s - r := by rw [abs_sub_comm, abs_of_pos hpos]
    have h2_dist : dist (s - r) 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hpos, ← hd_sr]
      exact lt_of_lt_of_le hr_dist ((min_le_left _ _).trans (min_le_right _ _))
    have h2 := hlim₂ (show s - r ∈ Set.Ioi 0 from hpos) h2_dist
    have h3_dist : dist r s < δ₃ := by
      rw [Real.dist_eq]; exact lt_of_lt_of_le hr_dist ((min_le_right _ _).trans (min_le_left _ _))
    have h3 := hcont₃ h3_dist
    have hr_dist' : s - r < min (min δ₁ δ₂) (min δ₃ (min 1 s)) := by rw [← hd_sr]; exact hr_dist
    have hsr_lt_one : s - r < 1 := lt_of_lt_of_le hr_dist'
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hr_mem : r ∈ Set.Icc (s - 1) s := ⟨by linarith, hlt.le⟩
    rw [schrodingerSemigroupL2_slope_left_eq g r s]
    have hsum_eps : M * (ε / (2 * M)) + ε / 2 = ε := by field_simp [hM_pos.ne']; ring
    have h2_mul : M * ‖(s - r)⁻¹ • (schrodingerSemigroupL2 Q B (s - r) g - g) - generatorL2 Q B g‖ <
        M * (ε / (2 * M)) := mul_lt_mul_of_pos_left h2 hM_pos
    have h1_le : ‖schrodingerSemigroupL2 Q B r
          ((s - r)⁻¹ • (schrodingerSemigroupL2 Q B (s - r) (g : L2Space m) - g) -
            generatorL2 Q B g)‖ ≤
        M * ‖(s - r)⁻¹ • (schrodingerSemigroupL2 Q B (s - r) (g : L2Space m) - g) -
          generatorL2 Q B g‖ :=
      ((schrodingerSemigroupL2 Q B r).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hM_b r hr_mem) (norm_nonneg _))
    have htri := norm_add_le
      (schrodingerSemigroupL2 Q B r
        ((s - r)⁻¹ • (schrodingerSemigroupL2 Q B (s - r) (g : L2Space m) - g) -
          generatorL2 Q B g))
      (schrodingerSemigroupL2 Q B r (generatorL2 Q B g) -
        schrodingerSemigroupL2 Q B s (generatorL2 Q B g))
    linarith

private noncomputable def truncResolventL2 {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (T : ℝ) (u : L2Space m) : L2Space m :=
  ∫ t in (0 : ℝ)..T, Real.exp (-resolventRate B * t) • schrodingerSemigroupL2 Q B t u

private theorem norm_truncResolventL2_le {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    {T : ℝ} (hT : 0 ≤ T) (u : L2Space m) : ‖truncResolventL2 Q B T u‖ ≤ T * ‖u‖ := by
  have hb : ∀ t ∈ Set.uIoc (0 : ℝ) T,
      ‖Real.exp (-resolventRate B * t) • schrodingerSemigroupL2 Q B t u‖ ≤ ‖u‖ := fun t ht ↦ by
    rw [Set.uIoc_of_le hT] at ht
    exact (norm_exp_resolventRate_smul_semigroup_le Q B u ht.1.le).trans
      ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith [ht.1]))
        (norm_nonneg _)).trans_eq (mul_one _))
  dsimp only [truncResolventL2]
  simpa [sub_zero, abs_of_nonneg hT, mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T) (C := ‖u‖) hb

private theorem truncResolventL2_sub {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (T : ℝ) (u₁ u₂ : L2Space m) :
    truncResolventL2 Q B T u₁ - truncResolventL2 Q B T u₂ = truncResolventL2 Q B T (u₁ - u₂) := by
  dsimp only [truncResolventL2]
  have hi : ∀ u : L2Space m, IntervalIntegrable
      (fun t : ℝ ↦ Real.exp (-resolventRate B * t) • schrodingerSemigroupL2 Q B t u) volume 0 T :=
    fun u ↦ ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_schrodingerSemigroupL2 Q B u)).intervalIntegrable 0 T
  rw [← intervalIntegral.integral_sub (hi u₁) (hi u₂)]
  exact intervalIntegral.integral_congr fun t _ ↦ by simp only [map_sub, smul_sub]

private theorem truncResolventL2_generator_eq {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    {T : ℝ} (hT : 0 < T) (g : generatorDomainL2 Q B) :
    truncResolventL2 Q B T (resolventRate B • (g : L2Space m) - generatorL2 Q B g) =
      (g : L2Space m) - Real.exp (-resolventRate B * T) • schrodingerSemigroupL2 Q B T g := by
  let ω := resolventRate B
  let F : ℝ → L2Space m := fun t ↦ Real.exp (-ω * t) • schrodingerSemigroupL2 Q B t g
  let F' : ℝ → L2Space m := fun t ↦
    Real.exp (-ω * t) • schrodingerSemigroupL2 Q B t (generatorL2 Q B g - ω • (g : L2Space m))
  have hF_cont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_schrodingerSemigroupL2 Q B g)
  have hF'_cont : Continuous F' :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_schrodingerSemigroupL2 Q B _)
  have heq_on : ∀ a ∈ Set.Ioo (0 : ℝ) T, (∫ t in T..a, F' t) = F a - F T := fun a ha ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := T)
      (fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le ha.1 (Set.uIcc_of_le ha.2.le ▸ ht).1
        have hd_e : HasDerivAt (fun r : ℝ ↦ Real.exp (-ω * r)) (-ω * Real.exp (-ω * t)) t :=
          (((Real.hasDerivAt_exp (-ω * t)).comp t
            ((hasDerivAt_id t).const_mul (-ω))).congr_deriv (by simp; ring))
        refine (hd_e.smul (hasDerivAt_schrodingerSemigroupL2_pos g ht_pos)).congr_deriv ?_
        dsimp only [F']
        rw [map_sub, ← IsScalarTower.algebraMap_smul ℂ ω (g : L2Space m), map_smul,
          IsScalarTower.algebraMap_smul ℂ ω (schrodingerSemigroupL2 Q B t g)]
        module)
      (hF'_cont.intervalIntegrable a T)
    rw [intervalIntegral.integral_symm, hftc, neg_sub]
    rfl
  have hlim_eq := tendsto_nhds_unique
    ((intervalIntegral.continuous_primitive
        hF'_cont.intervalIntegrable T).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((hF_cont.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (by filter_upwards [Ioo_mem_nhdsGT hT] with a ha; exact (heq_on a ha).symm))
  have hint_eq : truncResolventL2 Q B T (ω • (g : L2Space m) - generatorL2 Q B g) =
      ∫ t in T..0, F' t := by
    dsimp only [truncResolventL2, F']
    rw [intervalIntegral.integral_symm 0 T, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← neg_sub (generatorL2 Q B g), map_neg, smul_neg]
  rw [hint_eq, hlim_eq]; simp [F, ω]

private theorem exists_riemannSum_approx_truncResolvent {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) {T : ℝ} (hT : 0 < T) (v₀ v₁ : L2Space m)
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧
      ‖truncResolventL2 Q B T v₀ - ∑ k ∈ Finset.range N,
        ((T / N * Real.exp (-resolventRate B * (k * T / N))) : ℂ) •
          schrodingerSemigroupL2 Q B (k * T / N) v₀‖ < η ∧
      ‖truncResolventL2 Q B T v₁ - ∑ k ∈ Finset.range N,
        ((T / N * Real.exp (-resolventRate B * (k * T / N))) : ℂ) •
          schrodingerSemigroupL2 Q B (k * T / N) v₁‖ < η := by
  let g : L2Space m → ℝ → L2Space m :=
    fun u t ↦ Real.exp (-resolventRate B * t) • schrodingerSemigroupL2 Q B t u
  have hg_cont : ∀ u : L2Space m, Continuous (g u) := fun u ↦
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_schrodingerSemigroupL2 Q B u)
  have hg_uc : ∀ w : L2Space m, ∃ δ > 0,
      ∀ x ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ Set.Icc (0 : ℝ) T,
        |x - y| < δ → ‖g w x - g w y‖ < η / (2 * T) := by
    intro w
    have huc := Metric.uniformContinuousOn_iff.mp
      ((isCompact_Icc (a := 0) (b := T)).uniformContinuousOn_of_continuous
        (hg_cont w).continuousOn) (η / (2 * T)) (by positivity)
    simp_rw [Real.dist_eq, dist_eq_norm] at huc
    exact huc
  obtain ⟨δ₀, hδ₀, huc₀⟩ := hg_uc v₀; obtain ⟨δ₁, hδ₁, huc₁⟩ := hg_uc v₁
  obtain ⟨N, hN⟩ := exists_nat_gt (T / min δ₀ δ₁)
  have hN_pos : 0 < N := by
    by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0; subst h0
    have : 0 < T / min δ₀ δ₁ := div_pos hT (lt_min hδ₀ hδ₁); linarith
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hstep_lt : T / N < min δ₀ δ₁ :=
    (div_lt_iff₀ hN_real).mpr (((div_lt_iff₀ (lt_min hδ₀ hδ₁)).mp hN).trans_eq (mul_comm _ _))
  have happrox : ∀ u : L2Space m,
      (∀ x ∈ Set.Icc (0 : ℝ) T, ∀ y ∈ Set.Icc (0 : ℝ) T, |x - y| < min δ₀ δ₁ →
        ‖g u x - g u y‖ < η / (2 * T)) →
      ‖truncResolventL2 Q B T u - ∑ k ∈ Finset.range N,
        ((T / N * Real.exp (-resolventRate B * (k * T / N))) : ℂ) •
          schrodingerSemigroupL2 Q B (k * T / N) u‖ < η := fun u huc ↦ by
    let a : ℕ → ℝ := fun k ↦ (k : ℝ) * T / N
    have hstep : ∀ k, a (k + 1) - a k = T / N := fun k ↦ by dsimp only [a]; push_cast; ring
    have ha_mono : ∀ k, a k ≤ a (k + 1) := fun k ↦ by linarith [hstep k, div_pos hT hN_real]
    have ha_mem : ∀ k ≤ N, a k ∈ Set.Icc (0 : ℝ) T := fun k hk ↦
      ⟨by dsimp only [a]; positivity, (div_le_iff₀ hN_real).mpr
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hT.le).trans_eq (mul_comm _ _))⟩
    have hsum_int :
        truncResolventL2 Q B T u = ∑ k ∈ Finset.range N, ∫ t in a k..a (k + 1), g u t := by
      rw [truncResolventL2, show (0 : ℝ) = a 0 by simp [a],
        show T = a N by dsimp only [a]; rw [mul_div_cancel_left₀ T hN_real.ne']]
      exact (intervalIntegral.sum_integral_adjacent_intervals
        (fun k _ ↦ (hg_cont u).intervalIntegrable (a k) (a (k + 1)))).symm
    have hsum_riem :
        (∑ k ∈ Finset.range N, ((T / N * Real.exp (-resolventRate B * (k * T / N))) : ℂ) •
          schrodingerSemigroupL2 Q B (k * T / N) u) =
        ∑ k ∈ Finset.range N, ∫ _ in a k..a (k + 1), g u (a k) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [intervalIntegral.integral_const, hstep k]; dsimp only [g, a]
        rw [← mul_smul,
          ← IsScalarTower.algebraMap_smul ℂ (T / N * Real.exp (-resolventRate B * (k * T / N))),
          map_mul]
        simp only [Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_natCast]
    rw [hsum_int, hsum_riem, ← Finset.sum_sub_distrib]
    calc ‖∑ k ∈ Finset.range N, ((∫ t in a k..a (k + 1), g u t) -
            ∫ _ in a k..a (k + 1), g u (a k))‖
        ≤ ∑ k ∈ Finset.range N, ‖(∫ t in a k..a (k + 1), g u t) -
            ∫ _ in a k..a (k + 1), g u (a k)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, (η / (2 * T)) * (T / N) := Finset.sum_le_sum fun k hk ↦ by
          have hkN : k < N := Finset.mem_range.mp hk
          rw [← intervalIntegral.integral_sub ((hg_cont u).intervalIntegrable _ _)
            intervalIntegrable_const, ← show |a (k + 1) - a k| = T / N by
            rw [abs_of_nonneg (sub_nonneg.mpr (ha_mono k)), hstep k]]
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [Set.uIoc_of_le (ha_mono k)] at ht
          exact (huc t ⟨(ha_mem k hkN.le).1.trans ht.1.le, ht.2.trans (ha_mem (k + 1) hkN).2⟩
            (a k) (ha_mem k hkN.le)
            (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1.le)]; linarith [hstep k, ht.2])).le
      _ = η / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
      _ < η := half_lt_self hη
  exact ⟨N, hN_pos, happrox v₀ fun x hx y hy hxy ↦ huc₀ x hx y hy (hxy.trans_le (min_le_left _ _)),
    happrox v₁ fun x hx y hy hxy ↦ huc₁ x hx y hy (hxy.trans_le (min_le_right _ _))⟩

/-- The Schwartz space `𝓢(ℝ^m, ℂ)` is dense in the generator domain `D₂` with respect to the
graph norm `‖g - f‖ + ‖𝓛₂ g - 𝓛₂ f‖` (`\label{T:sgL2}`). -/
theorem schwartz_is_core_generatorL2 {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (f : generatorDomainL2 Q B) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume φ - (f : Lp ℂ 2 volume)‖ +
        ‖generatorL2 Q B ⟨SchwartzMap.toLpCLM ℂ ℂ 2 volume φ,
            schwartz_mem_generatorDomainL2 hQ φ⟩ - generatorL2 Q B f‖ < ε := by
  let ω := resolventRate B
  have hω_pos : 0 < ω := resolventRate_pos B
  have hω_nn : 0 ≤ ω := hω_pos.le
  let u : L2Space m := ω • (f : L2Space m) - generatorL2 Q B f
  let M_f : ℝ := ‖(f : L2Space m)‖ + ‖generatorL2 Q B f‖ + ‖u‖ + 2
  have hMf_pos : 0 < M_f := by dsimp only [M_f]; positivity
  let T : ℝ := max 1 (|Real.log (ε / (6 * (1 + ω) * M_f))| + 1)
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hexp_T : Real.exp (-T) ≤ ε / (6 * (1 + ω) * M_f) := by
    rw [← Real.exp_log (by positivity : 0 < ε / (6 * (1 + ω) * M_f))]
    refine Real.exp_le_exp.mpr ?_
    have : |Real.log (ε / (6 * (1 + ω) * M_f))| + 1 ≤ T := le_max_right _ _
    linarith [neg_abs_le (Real.log (ε / (6 * (1 + ω) * M_f)))]
  let δ : ℝ := min 1 (ε / (6 * (1 + ω) * T + 6))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨ψ, hψ⟩ := (denseRange_toL2Schwartz m).exists_dist_lt u hδ_pos
  rw [dist_eq_norm, norm_sub_rev] at hψ
  let v₀ : L2Space m := toL2Schwartz m ψ
  let v₁ : L2Space m := toL2Schwartz m (schrodingerDriftOpSchwartz Q B ψ)
  obtain ⟨N, _, hN₀, hN₁⟩ :=
    exists_riemannSum_approx_truncResolvent Q B hT_pos v₀ v₁ (show 0 < ε / 6 by positivity)
  let c : ℕ → ℂ := fun k ↦ ((T / N * Real.exp (-ω * (k * T / N))) : ℂ)
  let φ : SchwartzC m := ∑ k ∈ Finset.range N, c k • schrodingerSemigroupSchwartz Q B (k * T / N) ψ
  refine ⟨φ, ?_⟩
  have hφ_toLp : toL2Schwartz m φ =
      ∑ k ∈ Finset.range N, c k • schrodingerSemigroupL2 Q B (k * T / N) v₀ := by
    dsimp only [φ, v₀, toL2Schwartz]; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [map_smul, schrodingerSemigroupL2_toLp_schwartz]
  have hφ_mem := schwartz_mem_generatorDomainL2 (B := B) hQ φ
  have hLφ_toLp : generatorL2 Q B ⟨toL2Schwartz m φ, hφ_mem⟩ =
      ∑ k ∈ Finset.range N, c k • schrodingerSemigroupL2 Q B (k * T / N) v₁ := by
    change generatorL2 Q B ⟨SchwartzMap.toLpCLM ℂ ℂ 2 volume φ, hφ_mem⟩ = _
    rw [generatorL2_toLpCLM_schwartz hQ φ]; dsimp only [φ, v₁, toL2Schwartz]; rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [map_smul, schrodingerDriftOpSchwartz_schrodingerSemigroupSchwartz_comm hQ,
        schrodingerSemigroupL2_toLp_schwartz]
  have hRT_f := truncResolventL2_generator_eq Q B hT_pos f
  have hv₀_mem := schwartz_mem_generatorDomainL2 (B := B) hQ ψ
  have hRT_ψ := truncResolventL2_generator_eq Q B hT_pos ⟨v₀, hv₀_mem⟩
  dsimp only [v₀, toL2Schwartz] at hRT_ψ
  rw [generatorL2_toLpCLM_schwartz hQ ψ] at hRT_ψ
  change truncResolventL2 Q B T (ω • v₀ - v₁) =
    v₀ - Real.exp (-ω * T) • schrodingerSemigroupL2 Q B T v₀ at hRT_ψ
  have h_err₀ : ‖truncResolventL2 Q B T v₀ - (f : L2Space m)‖ ≤
      T * δ + Real.exp (-T) * ‖(f : L2Space m)‖ := by
    rw [show truncResolventL2 Q B T v₀ - (f : L2Space m) =
        truncResolventL2 Q B T (v₀ - u) - Real.exp (-ω * T) • schrodingerSemigroupL2 Q B T f by
      rw [← truncResolventL2_sub, hRT_f]; abel]
    exact ((norm_sub_le _ _).trans (add_le_add (norm_truncResolventL2_le Q B hT_pos.le _)
      (norm_exp_resolventRate_smul_semigroup_le Q B f hT_pos.le))).trans
      (by rw [mul_comm ‖(f : L2Space m)‖]; gcongr)
  have h_err₁ : ‖truncResolventL2 Q B T v₁ - generatorL2 Q B f‖ ≤
      ω * (T * δ + Real.exp (-T) * ‖(f : L2Space m)‖) + δ + Real.exp (-T) * (‖u‖ + 1) := by
    have hsmul : truncResolventL2 Q B T (ω • v₀) = ω • truncResolventL2 Q B T v₀ := by
      dsimp only [truncResolventL2]; rw [← intervalIntegral.integral_smul]
      exact intervalIntegral.integral_congr fun t _ ↦ by
        rw [← IsScalarTower.algebraMap_smul ℂ ω v₀, map_smul,
          IsScalarTower.algebraMap_smul ℂ ω (schrodingerSemigroupL2 Q B t v₀), smul_comm]
    have hRT_v₁ : truncResolventL2 Q B T v₁ =
        ω • truncResolventL2 Q B T v₀ - v₀ +
          Real.exp (-ω * T) • schrodingerSemigroupL2 Q B T v₀ := by
      have hlin := truncResolventL2_sub Q B T (ω • v₀) v₁
      rw [hsmul] at hlin; rw [← hlin] at hRT_ψ
      calc truncResolventL2 Q B T v₁
          = ω • truncResolventL2 Q B T v₀ -
              (ω • truncResolventL2 Q B T v₀ - truncResolventL2 Q B T v₁) := by abel
        _ = ω • truncResolventL2 Q B T v₀ -
              (v₀ - Real.exp (-ω * T) • schrodingerSemigroupL2 Q B T v₀) := by rw [hRT_ψ]
        _ = ω • truncResolventL2 Q B T v₀ - v₀ +
              Real.exp (-ω * T) • schrodingerSemigroupL2 Q B T v₀ := by abel
    have hv₀_norm : ‖v₀‖ ≤ ‖u‖ + 1 := by
      linarith [norm_le_insert' v₀ u, min_le_left (1 : ℝ) (ε / (6 * (1 + ω) * T + 6))]
    rw [show truncResolventL2 Q B T v₁ - generatorL2 Q B f =
        ω • (truncResolventL2 Q B T v₀ - (f : L2Space m)) - (v₀ - u) +
          Real.exp (-ω * T) • schrodingerSemigroupL2 Q B T v₀ by
        rw [hRT_v₁]; dsimp only [u]; module]
    calc ‖ω • (truncResolventL2 Q B T v₀ - (f : L2Space m)) - (v₀ - u) +
            Real.exp (-ω * T) • schrodingerSemigroupL2 Q B T v₀‖
        ≤ ω * ‖truncResolventL2 Q B T v₀ - (f : L2Space m)‖ + δ + ‖v₀‖ * Real.exp (-T) := by
          have h1 : ‖ω • (truncResolventL2 Q B T v₀ - (f : L2Space m)) - (v₀ - u)‖ ≤
              ω * ‖truncResolventL2 Q B T v₀ - (f : L2Space m)‖ + δ := by
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (resolventRate_pos B)]; gcongr
          exact (norm_add_le _ _).trans
            (add_le_add h1 (norm_exp_resolventRate_smul_semigroup_le Q B v₀ hT_pos.le))
      _ ≤ ω * (T * δ + Real.exp (-T) * ‖(f : L2Space m)‖) + δ + Real.exp (-T) * (‖u‖ + 1) := by
          rw [mul_comm ‖v₀‖]; gcongr
  have hg₀ : ‖toL2Schwartz m φ - (f : L2Space m)‖ ≤
      ‖toL2Schwartz m φ - truncResolventL2 Q B T v₀‖ +
        ‖truncResolventL2 Q B T v₀ - (f : L2Space m)‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hg₁ : ‖generatorL2 Q B ⟨toL2Schwartz m φ, hφ_mem⟩ - generatorL2 Q B f‖ ≤
      ‖generatorL2 Q B ⟨toL2Schwartz m φ, hφ_mem⟩ - truncResolventL2 Q B T v₁‖ +
        ‖truncResolventL2 Q B T v₁ - generatorL2 Q B f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  dsimp only [c, ω] at hφ_toLp hLφ_toLp
  rw [hφ_toLp, norm_sub_rev _ (truncResolventL2 Q B T v₀)] at hg₀
  rw [hLφ_toLp, norm_sub_rev _ (truncResolventL2 Q B T v₁)] at hg₁
  have hδ_bound : ((1 + ω) * T + 1) * δ ≤ ε / 6 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have hexp_bound : (1 + ω) * M_f * Real.exp (-T) ≤ ε / 6 :=
    (mul_le_mul_of_nonneg_left hexp_T (by positivity)).trans_eq (by field_simp [hMf_pos.ne'])
  change ‖toL2Schwartz m φ - (f : L2Space m)‖ +
    ‖generatorL2 Q B ⟨toL2Schwartz m φ, hφ_mem⟩ - generatorL2 Q B f‖ < ε
  rw [hLφ_toLp, hφ_toLp]
  have hcoef_le : (1 + ω) * ‖(f : L2Space m)‖ + (‖u‖ + 1) ≤ (1 + ω) * M_f := by
    dsimp only [M_f]
    nlinarith [norm_nonneg (generatorL2 Q B f), norm_nonneg u]
  have hrest_le : (T * δ + Real.exp (-T) * ‖(f : L2Space m)‖) +
      (ω * (T * δ + Real.exp (-T) * ‖(f : L2Space m)‖) + δ + Real.exp (-T) * (‖u‖ + 1)) ≤
      ((1 + ω) * T + 1) * δ + (1 + ω) * M_f * Real.exp (-T) := by
    have h1 : (T * δ + Real.exp (-T) * ‖(f : L2Space m)‖) +
        (ω * (T * δ + Real.exp (-T) * ‖(f : L2Space m)‖) + δ + Real.exp (-T) * (‖u‖ + 1)) =
        ((1 + ω) * T + 1) * δ + ((1 + ω) * ‖(f : L2Space m)‖ + (‖u‖ + 1)) * Real.exp (-T) := by
      ring
    rw [h1]
    gcongr
  linarith

/-- **Theorem 3.1 (`\label{T:sgL2}`) — Unified $L^2(\mathbb{R}^m)$ Semigroup, Generator, and
Schwartz Core Theorem**: under the Hörmander condition, the family `𝒯(t)` defined by `\eqref{f}`
(`schrodingerSemigroup Q B t`) on `𝓢(ℝ^m, ℂ)` extends uniquely to the strongly continuous
semigroup `{schrodingerSemigroupL2 Q B t}_{t ≥ 0}` on `L²(ℝ^m, ℂ)`, whose infinitesimal generator
`𝓛₂` (`generatorL2 Q B`) with domain `D₂` (`generatorDomainL2 Q B`) contains `𝓢(ℝ^m, ℂ)` as a
core and acts on `φ ∈ 𝓢(ℝ^m, ℂ)` by `𝓛₂ φ = 𝓛 φ`. -/
theorem schrodingerSemigroup_L2_theorem {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) :
    (∀ t : ℝ, 0 ≤ t → ∀ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      schrodingerSemigroupL2 Q B t (φ.toLp 2 volume) =
        (schrodingerSemigroupSchwartz Q B t φ).toLp 2 volume ∧
      ∀ x : EuclideanSpace ℝ (Fin m),
        schrodingerSemigroupSchwartz Q B t φ x = schrodingerSemigroup Q B t ⇑φ x) ∧
    (∀ t : ℝ, 0 ≤ t →
      ∀ T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
        (∀ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
          T (φ.toLp 2 volume) = (schrodingerSemigroupSchwartz Q B t φ).toLp 2 volume) →
        T = schrodingerSemigroupL2 Q B t) ∧
    (∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      Tendsto (fun t : ℝ ↦ schrodingerSemigroupL2 Q B t f) (𝓝[≥] 0) (𝓝 f)) ∧
    (∀ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      ∃ hmem : φ.toLp 2 volume ∈ generatorDomainL2 Q B,
        generatorL2 Q B ⟨φ.toLp 2 volume, hmem⟩ =
          (schrodingerDriftOpSchwartz Q B φ).toLp 2 volume) ∧
    (∀ (f : generatorDomainL2 Q B) {ε : ℝ}, 0 < ε →
      ∃ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
        ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume φ - (f : Lp ℂ 2 volume)‖ +
          ‖generatorL2 Q B ⟨SchwartzMap.toLpCLM ℂ ℂ 2 volume φ,
              schwartz_mem_generatorDomainL2 hH.posSemidef φ⟩ -
            generatorL2 Q B f‖ < ε) := by
  refine ⟨fun t ht φ ↦ ⟨schrodingerSemigroupL2_toLp Q B t φ,
      fun x ↦ schrodingerSemigroupSchwartz_apply hH ht φ x⟩,
    fun t _ T hT ↦ schrodingerSemigroupL2_unique Q B t T (fun φ ↦ by
      simpa only [SchwartzMap.toLpCLM_apply] using hT φ),
    fun f ↦ tendsto_schrodingerSemigroupL2_nhdsGE_zero Q B f,
    fun φ ↦ ⟨by simpa only [SchwartzMap.toLpCLM_apply] using
        schwartz_mem_generatorDomainL2 hH.posSemidef φ,
      generatorL2_toLp_schwartz hH.posSemidef φ⟩,
    fun f _ hε ↦ schwartz_is_core_generatorL2 hH.posSemidef f hε⟩

/-- Joint non-vacuity witness for the `L²` generator and Schwartz core (`\label{T:sgL2}`) on the
Ornstein–Uhlenbeck model `(Q, B) = (I_m, -I_m)` with the nonzero Gaussian initial datum
`φ(x) = exp (-‖x‖²)`. -/
theorem generatorL2_schwartz_core_nonvacuous_witness (m : ℕ) :
    let Q : Matrix (Fin m) (Fin m) ℝ := 1
    let B : Matrix (Fin m) (Fin m) ℝ := -1
    let φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin m)) (b := (1 : ℂ)) (by norm_num)
    Q.PosSemidef ∧ HormanderCondition Q B ∧
      SchwartzMap.toLpCLM ℂ ℂ 2 volume φ ≠ 0 ∧
      (∃ hmem : SchwartzMap.toLpCLM ℂ ℂ 2 volume φ ∈ generatorDomainL2 Q B,
        generatorL2 Q B ⟨SchwartzMap.toLpCLM ℂ ℂ 2 volume φ, hmem⟩ =
          SchwartzMap.toLpCLM ℂ ℂ 2 volume (schrodingerDriftOpSchwartz Q B φ)) ∧
      (∀ (f : generatorDomainL2 Q B) {ε : ℝ}, 0 < ε →
        ∃ ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
          ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume ψ - (f : Lp ℂ 2 volume)‖ +
            ‖generatorL2 Q B ⟨SchwartzMap.toLpCLM ℂ ℂ 2 volume ψ,
                schwartz_mem_generatorDomainL2 Matrix.PosSemidef.one ψ⟩ -
              generatorL2 Q B f‖ < ε) := by
  intro Q B φ
  refine ⟨Matrix.PosSemidef.one, hormanderCondition_ornsteinUhlenbeck m, ?_,
    ⟨schwartz_mem_generatorDomainL2 Matrix.PosSemidef.one φ,
      generatorL2_toLpCLM_schwartz Matrix.PosSemidef.one φ⟩,
    fun f _ hε ↦ schwartz_is_core_generatorL2 Matrix.PosSemidef.one f hε⟩
  intro hzero
  have h_toLp : φ.toLp 2 (volume : Measure (ESp m)) = (0 : SchwartzC m).toLp 2 volume := by
    rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), hzero,
      ← map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 volume), SchwartzMap.toLpCLM_apply (𝕜 := ℂ)]
  have hφ_zero : φ = 0 := SchwartzMap.injective_toLp (2 : ENNReal) (volume : Measure (ESp m)) h_toLp
  have h0 : φ 0 = 0 := by rw [hφ_zero]; rfl
  simp [φ, SchwartzMap.gaussian_apply] at h0

end SchwartzCoreTheorem

end Papers.arxiv_2406_04441
