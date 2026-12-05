module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Margarita Kostré,
   "Open reaction-diffusion systems: bridging probabilistic theory and simulations across
   scales", arXiv:2404.07119 (v1), https://arxiv.org/abs/2404.07119, DOI:
   https://doi.org/10.1088/1751-8121/adc520. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2404_07119.CDME

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Multi-Species and Open-Reservoir CDME Reaction Operators and Conservation Laws

Formalizes multi-species Fock hierarchies, bimolecular conservation (`eq:CDMEbim`), single-species
open-reservoir CDME conservation and net mean particle flux (`eq:CDMEreservoir`), and two-species
open-reservoir plus cross-interface CDME conservation (`eq:CDMEresreact`) from
`CDME_opensystems.tex` (`sec:cdme_bimol`, `sec:openbnd`, `sec:reactInterface`) under standard Lean
axioms. Source discrepancies: None.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2404_07119

private noncomputable abbrev piM {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ) :
    Measure (Fin n → X) := Measure.pi fun _ ↦ μ

section MultiSpeciesFock

/-- Two-species spatial Poisson Fock density hierarchy. -/
noncomputable def twoSpeciesPoissonDensity {X : Type*} (mA mB : ℝ) (fA fB : X → ℝ) (n m : ℕ)
    (x : Fin n → X) (y : Fin m → X) : ℝ :=
  poissonFockDensity mA fA n x * poissonFockDensity mB fB m y
theorem twoSpeciesPoissonDensity_def {X : Type*} (mA mB : ℝ) (fA fB : X → ℝ) (n m : ℕ) :
    twoSpeciesPoissonDensity mA mB fA fB n m =
      fun x y ↦ poissonFockDensity mA fA n x * poissonFockDensity mB fB m y := by rfl
@[simp, grind =] theorem twoSpeciesPoissonDensity_apply {X : Type*} (mA mB : ℝ) (fA fB : X → ℝ)
    (n m : ℕ) (x : Fin n → X) (y : Fin m → X) : twoSpeciesPoissonDensity mA mB fA fB n m x y =
      poissonFockDensity mA fA n x * poissonFockDensity mB fB m y := by rfl

/-- Three-species spatial Poisson Fock density hierarchy. -/
noncomputable def threeSpeciesPoissonDensity {X : Type*} (mA mB mC : ℝ) (fA fB fC : X → ℝ)
    (n m l : ℕ) (x : Fin n → X) (y : Fin m → X) (z : Fin l → X) : ℝ :=
  poissonFockDensity mA fA n x * poissonFockDensity mB fB m y * poissonFockDensity mC fC l z
theorem threeSpeciesPoissonDensity_def {X : Type*} (mA mB mC : ℝ) (fA fB fC : X → ℝ) (n m l : ℕ) :
    threeSpeciesPoissonDensity mA mB mC fA fB fC n m l = fun x y z ↦
      poissonFockDensity mA fA n x * poissonFockDensity mB fB m y *
        poissonFockDensity mC fC l z := by rfl
@[simp, grind =] theorem threeSpeciesPoissonDensity_apply {X : Type*} (mA mB mC : ℝ)
    (fA fB fC : X → ℝ) (n m l : ℕ) (x : Fin n → X) (y : Fin m → X) (z : Fin l → X) :
    threeSpeciesPoissonDensity mA mB mC fA fB fC n m l x y z = poissonFockDensity mA fA n x *
      poissonFockDensity mB fB m y * poissonFockDensity mC fC l z := by rfl

section
variable {X : Type*} [MeasurableSpace X]

/-- Two-species Fock probability hierarchy on `(X, μ)`. -/
structure IsTwoSpeciesFockHierarchy (μ : Measure X)
    (ρ : ∀ n m : ℕ, (Fin n → X) → (Fin m → X) → ℝ) : Prop where
  /-- All densities in the hierarchy are nonnegative. -/
  nonneg : ∀ n m x y, 0 ≤ ρ n m x y
  /-- Each species-A slice is permutation-symmetric. -/
  symmA : ∀ n m y, IsSymmetricDensity (fun x ↦ ρ n m x y)
  /-- Each species-B slice is permutation-symmetric. -/
  symmB : ∀ n m x, IsSymmetricDensity (fun y ↦ ρ n m x y)
  /-- Each `(n, m)`-sector is product-integrable. -/
  integrable : ∀ n m, Integrable (fun w : (Fin n → X) × (Fin m → X) ↦ ρ n m w.1 w.2)
    ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))
  /-- Total probabilities over all `(n, m)` sectors sum to `1`. -/
  hasSum : HasSum (fun p : ℕ × ℕ ↦ ∫ x : Fin p.1 → X, ∫ y : Fin p.2 → X, ρ p.1 p.2 x y
    ∂(Measure.pi fun _ : Fin p.2 ↦ μ) ∂(Measure.pi fun _ : Fin p.1 ↦ μ)) 1

theorem isTwoSpeciesFockHierarchy_iff (μ : Measure X)
    (ρ : ∀ n m : ℕ, (Fin n → X) → (Fin m → X) → ℝ) :
    IsTwoSpeciesFockHierarchy μ ρ ↔ (∀ n m x y, 0 ≤ ρ n m x y) ∧
      (∀ n m y, IsSymmetricDensity (fun x ↦ ρ n m x y)) ∧
      (∀ n m x, IsSymmetricDensity (fun y ↦ ρ n m x y)) ∧
      (∀ n m, Integrable (fun w : (Fin n → X) × (Fin m → X) ↦ ρ n m w.1 w.2)
        ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))) ∧
      HasSum (fun p : ℕ × ℕ ↦ ∫ x : Fin p.1 → X, ∫ y : Fin p.2 → X, ρ p.1 p.2 x y
        ∂(Measure.pi fun _ : Fin p.2 ↦ μ) ∂(Measure.pi fun _ : Fin p.1 ↦ μ)) 1 := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Three-species Fock probability hierarchy on `(X, μ)`. -/
structure IsThreeSpeciesFockHierarchy (μ : Measure X)
    (ρ : ∀ n m l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) : Prop where
  /-- All densities in the hierarchy are nonnegative. -/
  nonneg : ∀ n m l x y z, 0 ≤ ρ n m l x y z
  /-- Each species-A slice is permutation-symmetric. -/
  symmA : ∀ n m l y z, IsSymmetricDensity (fun x ↦ ρ n m l x y z)
  /-- Each species-B slice is permutation-symmetric. -/
  symmB : ∀ n m l x z, IsSymmetricDensity (fun y ↦ ρ n m l x y z)
  /-- Each species-C slice is permutation-symmetric. -/
  symmC : ∀ n m l x y, IsSymmetricDensity (fun z ↦ ρ n m l x y z)
  /-- Each `(n, m, l)`-sector is product-integrable. -/
  integrable : ∀ n m l, Integrable (fun w : (Fin n → X) × ((Fin m → X) × (Fin l → X)) ↦
      ρ n m l w.1 w.2.1 w.2.2) ((Measure.pi fun _ : Fin n ↦ μ).prod
      ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin l ↦ μ)))
  /-- Total probabilities over all `(n, m, l)` sectors sum to `1`. -/
  hasSum : HasSum (fun p : ℕ × ℕ × ℕ ↦ ∫ x : Fin p.1 → X, ∫ y : Fin p.2.1 → X,
    ∫ z : Fin p.2.2 → X, ρ p.1 p.2.1 p.2.2 x y z ∂(Measure.pi fun _ : Fin p.2.2 ↦ μ)
    ∂(Measure.pi fun _ : Fin p.2.1 ↦ μ) ∂(Measure.pi fun _ : Fin p.1 ↦ μ)) 1

theorem isThreeSpeciesFockHierarchy_iff (μ : Measure X)
    (ρ : ∀ n m l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) :
    IsThreeSpeciesFockHierarchy μ ρ ↔ (∀ n m l x y z, 0 ≤ ρ n m l x y z) ∧
      (∀ n m l y z, IsSymmetricDensity (fun x ↦ ρ n m l x y z)) ∧
      (∀ n m l x z, IsSymmetricDensity (fun y ↦ ρ n m l x y z)) ∧
      (∀ n m l x y, IsSymmetricDensity (fun z ↦ ρ n m l x y z)) ∧
      (∀ n m l, Integrable (fun w : (Fin n → X) × ((Fin m → X) × (Fin l → X)) ↦
          ρ n m l w.1 w.2.1 w.2.2) ((Measure.pi fun _ : Fin n ↦ μ).prod
          ((Measure.pi fun _ : Fin m ↦ μ).prod (Measure.pi fun _ : Fin l ↦ μ)))) ∧
      HasSum (fun p : ℕ × ℕ × ℕ ↦ ∫ x : Fin p.1 → X, ∫ y : Fin p.2.1 → X, ∫ z : Fin p.2.2 → X,
        ρ p.1 p.2.1 p.2.2 x y z ∂(Measure.pi fun _ : Fin p.2.2 ↦ μ)
        ∂(Measure.pi fun _ : Fin p.2.1 ↦ μ) ∂(Measure.pi fun _ : Fin p.1 ↦ μ)) 1 := by
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

private lemma hasSum_mul_of_nonneg {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (a * b) :=
  hf.mul hg (Summable.mul_of_nonneg hf.summable hg.summable hf0 hg0)

/-- Product of two independent Fock probability hierarchies forms a two-species hierarchy. -/
theorem isTwoSpeciesFockHierarchy_prod (μ : Measure X)
    {ρA ρB : ∀ n : ℕ, (Fin n → X) → ℝ} (hA : IsFockProbabilityHierarchy μ ρA)
    (hB : IsFockProbabilityHierarchy μ ρB) :
    IsTwoSpeciesFockHierarchy μ (fun n m x y ↦ ρA n x * ρB m y) := by
  refine .mk (fun n m x y ↦ mul_nonneg (hA.nonneg n x) (hB.nonneg m y))
    (fun n m y ↦ (isSymmetricDensity_def _).mpr fun σ x ↦
      congrArg (· * ρB m y) (isSymmetricDensity_perm (hA.symm n) σ x))
    (fun n m x ↦ (isSymmetricDensity_def _).mpr fun σ y ↦
      congrArg (ρA n x * ·) (isSymmetricDensity_perm (hB.symm m) σ y))
    (fun n m ↦ (hA.integrable n).mul_prod (hB.integrable m)) ?_
  simp_rw [integral_const_mul, integral_mul_const]
  simpa using hasSum_mul_of_nonneg hA.hasSum hB.hasSum
    (fun n ↦ integral_nonneg fun x ↦ hA.nonneg n x) (fun m ↦ integral_nonneg fun y ↦ hB.nonneg m y)

/-- Product of three independent Fock probability hierarchies forms a three-species hierarchy. -/
theorem isThreeSpeciesFockHierarchy_prod (μ : Measure X)
    {ρA ρB ρC : ∀ n : ℕ, (Fin n → X) → ℝ} (hA : IsFockProbabilityHierarchy μ ρA)
    (hB : IsFockProbabilityHierarchy μ ρB) (hC : IsFockProbabilityHierarchy μ ρC) :
    IsThreeSpeciesFockHierarchy μ (fun n m l x y z ↦ ρA n x * ρB m y * ρC l z) := by
  refine .mk
    (fun n m l x y z ↦ mul_nonneg (mul_nonneg (hA.nonneg n x) (hB.nonneg m y)) (hC.nonneg l z))
    (fun n m l y z ↦ (isSymmetricDensity_def _).mpr fun σ x ↦
      congrArg (· * ρB m y * ρC l z) (isSymmetricDensity_perm (hA.symm n) σ x))
    (fun n m l x z ↦ (isSymmetricDensity_def _).mpr fun σ y ↦
      congrArg (fun t ↦ ρA n x * t * ρC l z) (isSymmetricDensity_perm (hB.symm m) σ y))
    (fun n m l x y ↦ (isSymmetricDensity_def _).mpr fun σ z ↦
      congrArg (ρA n x * ρB m y * ·) (isSymmetricDensity_perm (hC.symm l) σ z))
    (fun n m l ↦ by simpa only [mul_assoc] using
      (hA.integrable n).mul_prod ((hB.integrable m).mul_prod (hC.integrable l))) ?_
  simp_rw [mul_assoc, integral_const_mul, integral_mul_const]
  have hBC := hasSum_mul_of_nonneg hB.hasSum hC.hasSum
    (fun m ↦ integral_nonneg fun y ↦ hB.nonneg m y) (fun l ↦ integral_nonneg fun z ↦ hC.nonneg l z)
  simpa using hasSum_mul_of_nonneg hA.hasSum hBC (fun n ↦ integral_nonneg fun x ↦ hA.nonneg n x)
    (fun q ↦ mul_nonneg (integral_nonneg fun y ↦ hB.nonneg q.1 y)
      (integral_nonneg fun z ↦ hC.nonneg q.2 z))

/-- Nonnegative integrable profiles with masses `mA, mB` yield a two-species Poisson hierarchy. -/
theorem isTwoSpeciesFockHierarchy_poisson (μ : Measure X) [SigmaFinite μ] {mA mB : ℝ}
    {fA fB : X → ℝ} (hfA0 : ∀ x, 0 ≤ fA x) (hfAi : Integrable fA μ) (hfAm : ∫ x, fA x ∂μ = mA)
    (hfB0 : ∀ y, 0 ≤ fB y) (hfBi : Integrable fB μ) (hfBm : ∫ y, fB y ∂μ = mB) :
    IsTwoSpeciesFockHierarchy μ (twoSpeciesPoissonDensity mA mB fA fB) :=
  isTwoSpeciesFockHierarchy_prod μ (isFockProbabilityHierarchy_poissonFockDensity μ hfA0 hfAi hfAm)
    (isFockProbabilityHierarchy_poissonFockDensity μ hfB0 hfBi hfBm)

/-- Nonnegative integrable profiles with masses `mA, mB, mC` yield a three-species Poisson
hierarchy. -/
theorem isThreeSpeciesFockHierarchy_poisson (μ : Measure X) [SigmaFinite μ] {mA mB mC : ℝ}
    {fA fB fC : X → ℝ} (hfA0 : ∀ x, 0 ≤ fA x) (hfAi : Integrable fA μ)
    (hfAm : ∫ x, fA x ∂μ = mA) (hfB0 : ∀ y, 0 ≤ fB y) (hfBi : Integrable fB μ)
    (hfBm : ∫ y, fB y ∂μ = mB) (hfC0 : ∀ z, 0 ≤ fC z) (hfCi : Integrable fC μ)
    (hfCm : ∫ z, fC z ∂μ = mC) :
    IsThreeSpeciesFockHierarchy μ (threeSpeciesPoissonDensity mA mB mC fA fB fC) :=
  isThreeSpeciesFockHierarchy_prod μ
    (isFockProbabilityHierarchy_poissonFockDensity μ hfA0 hfAi hfAm)
    (isFockProbabilityHierarchy_poissonFockDensity μ hfB0 hfBi hfBm)
    (isFockProbabilityHierarchy_poissonFockDensity μ hfC0 hfCi hfCm)
end

/-- Concrete `[0, 1]` specialization of `isTwoSpeciesFockHierarchy_poisson`. -/
theorem isTwoSpeciesFockHierarchy_unitInterval_poisson {mA mB : ℝ} (hmA : 0 ≤ mA)
    (hmB : 0 ≤ mB) : IsTwoSpeciesFockHierarchy (volume.restrict (Set.Icc (0 : ℝ) 1))
      (twoSpeciesPoissonDensity mA mB (fun _ ↦ mA) (fun _ ↦ mB)) := by
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [hvol]⟩
  exact isTwoSpeciesFockHierarchy_poisson _ (fun _ ↦ hmA) (integrable_const mA)
    (by simp [Measure.real, hvol]) (fun _ ↦ hmB) (integrable_const mB)
    (by simp [Measure.real, hvol])

/-- Concrete `[0, 1]` specialization of `isThreeSpeciesFockHierarchy_poisson`. -/
theorem isThreeSpeciesFockHierarchy_unitInterval_poisson {mA mB mC : ℝ} (hmA : 0 ≤ mA)
    (hmB : 0 ≤ mB) (hmC : 0 ≤ mC) :
    IsThreeSpeciesFockHierarchy (volume.restrict (Set.Icc (0 : ℝ) 1))
      (threeSpeciesPoissonDensity mA mB mC (fun _ ↦ mA) (fun _ ↦ mB) (fun _ ↦ mC)) := by
  have hvol : volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp [hvol]⟩
  exact isThreeSpeciesFockHierarchy_poisson _ (fun _ ↦ hmA) (integrable_const mA)
    (by simp [Measure.real, hvol]) (fun _ ↦ hmB) (integrable_const mB)
    (by simp [Measure.real, hvol]) (fun _ ↦ hmC) (integrable_const mC)
    (by simp [Measure.real, hvol])

end MultiSpeciesFock

section Helpers

private def shiftZero (f : ℕ → ℝ) : ℕ → ℝ | 0 => 0 | k + 1 => f k
private def prodShift (f : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ | 0, _ => 0 | _, 0 => 0 | a + 1, b + 1 => f a b

private lemma hasSum_sub_eq_zero_of_injective {ι κ : Type*} {f₁ f₂ : ι → ℝ} {g : κ → ℝ}
    (e₁ e₂ : κ → ι) (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hf₁ : ∀ x ∉ Set.range e₁, f₁ x = 0) (hf₂ : ∀ x ∉ Set.range e₂, f₂ x = 0)
    (h1 : ∀ k, f₁ (e₁ k) = g k) (h2 : ∀ k, f₂ (e₂ k) = g k) (hg : Summable g) :
    HasSum (fun x ↦ f₁ x - f₂ x) 0 := by
  have hs₁ : HasSum f₁ (∑' k, g k) :=
    (he₁.hasSum_iff hf₁).mp (by simpa only [Function.comp_def, h1] using hg.hasSum)
  have hs₂ : HasSum f₂ (∑' k, g k) :=
    (he₂.hasSum_iff hf₂).mp (by simpa only [Function.comp_def, h2] using hg.hasSum)
  simpa using hs₁.sub hs₂

private lemma hasSum_sub_shiftZero {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun n ↦ f n - shiftZero f n) 0 :=
  hasSum_sub_eq_zero_of_injective id Nat.succ Function.injective_id Nat.succ_injective
    (fun _ h ↦ False.elim (h ⟨_, rfl⟩))
    (fun n h ↦ by cases n with | zero => rfl | succ k => exact False.elim (h ⟨k, rfl⟩))
    (fun _ ↦ rfl) (fun _ ↦ rfl) hf
private lemma hasSum_shiftZero {f : ℕ → ℝ} {s : ℝ} (hf : HasSum f s) : HasSum (shiftZero f) s :=
  (Nat.succ_injective.hasSum_iff fun n h ↦ by
    cases n with | zero => rfl | succ k => exact False.elim (h ⟨k, rfl⟩)).mp hf
private lemma hasSum_sub_prodShift {f : ℕ → ℕ → ℝ} (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2 - prodShift f p.1 p.2) 0 :=
  hasSum_sub_eq_zero_of_injective id (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2 + 1)) Function.injective_id
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h) (fun p h ↦ False.elim (h ⟨p, rfl⟩))
    (fun ⟨a, b⟩ h ↦ by cases a with | zero => rfl | succ a' => cases b with
      | zero => rfl | succ b' => exact False.elim (h ⟨(a', b'), rfl⟩))
    (fun _ ↦ rfl) (fun _ ↦ rfl) hf
private lemma hasSum_sub_shiftRight {f : ℕ → ℕ → ℝ} (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2 - shiftZero (f p.1) p.2) 0 :=
  hasSum_sub_eq_zero_of_injective id (fun p : ℕ × ℕ ↦ (p.1, p.2 + 1)) Function.injective_id
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h) (fun p h ↦ False.elim (h ⟨p, rfl⟩))
    (fun ⟨a, b⟩ h ↦ by
      cases b with | zero => rfl | succ b' => exact False.elim (h ⟨(a, b'), rfl⟩))
    (fun _ ↦ rfl) (fun _ ↦ rfl) hf
private lemma hasSum_sub_shiftLeft {f : ℕ → ℕ → ℝ} (hf : Summable fun p : ℕ × ℕ ↦ f p.1 p.2) :
    HasSum (fun p : ℕ × ℕ ↦ f p.1 p.2 - shiftZero (fun k ↦ f k p.2) p.1) 0 :=
  hasSum_sub_eq_zero_of_injective id (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) Function.injective_id
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simpa using h) (fun p h ↦ False.elim (h ⟨p, rfl⟩))
    (fun ⟨a, b⟩ h ↦ by
      cases a with | zero => rfl | succ a' => exact False.elim (h ⟨(a', b), rfl⟩))
    (fun _ ↦ rfl) (fun _ ↦ rfl) hf

private lemma integral_triple_prod {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μA : Measure A} {μB : Measure B} {μC : Measure C}
    [SFinite μA] [SFinite μB] [SFinite μC] {K : A × (B × C) → ℝ}
    (hK : Integrable K (μA.prod (μB.prod μC))) :
    (∫ a, ∫ b, ∫ c, K (a, (b, c)) ∂μC ∂μB ∂μA) = ∫ p, K p ∂(μA.prod (μB.prod μC)) := by
  rw [integral_prod _ hK]
  exact integral_congr_ae (hK.prod_right_ae.mono fun _ ha ↦ (integral_prod _ ha).symm)
private lemma integral_iterated_of_mp {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μA : Measure A} {μB : Measure B} {μC : Measure C} [SFinite μA]
    [SFinite μB] {e : A × B ≃ᵐ C} (hmp : MeasurePreserving e (μA.prod μB) μC) {F : C → ℝ}
    (hF : Integrable F μC) {J : A → ℝ}
    (hJ : ∀ a, Integrable (fun q : B ↦ F (e (a, q))) μB → J a = ∫ q : B, F (e (a, q)) ∂μB) :
    Integrable J μA ∧ ∫ a, J a ∂μA = ∫ c, F c ∂μC := by
  have hint : Integrable (fun p ↦ F (e p)) (μA.prod μB) := hmp.integrable_comp_of_integrable hF
  have hae : J =ᵐ[μA] fun a ↦ ∫ q : B, F (e (a, q)) ∂μB := hint.prod_right_ae.mono hJ
  exact ⟨hint.integral_prod_left.congr hae.symm,
    by rw [integral_congr_ae hae, ← integral_prod _ hint, hmp.integral_comp' F]⟩

private def swapPermEquiv (X : Type*) [MeasurableSpace X] {n : ℕ} (i j : Fin n) :
    (Fin n → X) ≃ᵐ (Fin n → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) (Equiv.swap i j)).symm
private lemma measurePreserving_swapPermEquiv {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {n : ℕ} (i j : Fin n) :
    MeasurePreserving (swapPermEquiv X i j) (piM μ n) (piM μ n) :=
  (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) (Equiv.swap i j)).symm

private lemma integrable_piPair_swap {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    (μ : Measure X) [SigmaFinite μ] (μC : Measure C) [SFinite μC] {a b : ℕ}
    {f : (Fin (a + 1) → X) → (Fin (b + 1) → X) → C → ℝ}
    (hfA : ∀ y c, IsSymmetricDensity (fun x ↦ f x y c))
    (hfB : ∀ x c, IsSymmetricDensity (fun y ↦ f x y c)) {g : X → X → C → ℝ}
    (hint : Integrable (fun w : (Fin (a + 1) → X) × ((Fin (b + 1) → X) × C) ↦
        f w.1 w.2.1 w.2.2 * g (w.1 0) (w.2.1 0) w.2.2)
      ((piM μ (a + 1)).prod ((piM μ (b + 1)).prod μC))) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    Integrable (fun w : (Fin (a + 1) → X) × ((Fin (b + 1) → X) × C) ↦
        f w.1 w.2.1 w.2.2 * g (w.1 i) (w.2.1 j) w.2.2)
      ((piM μ (a + 1)).prod ((piM μ (b + 1)).prod μC)) := by
  let e := (swapPermEquiv X 0 i).prodCongr ((swapPermEquiv X 0 j).prodCongr (.refl C))
  have hmp : MeasurePreserving e ((piM μ (a + 1)).prod ((piM μ (b + 1)).prod μC))
      ((piM μ (a + 1)).prod ((piM μ (b + 1)).prod μC)) :=
    (measurePreserving_swapPermEquiv μ 0 i).prod
      ((measurePreserving_swapPermEquiv μ 0 j).prod (.id _))
  have hpull : (fun w : (Fin (a + 1) → X) × ((Fin (b + 1) → X) × C) ↦
      f w.1 w.2.1 w.2.2 * g (w.1 i) (w.2.1 j) w.2.2) =
      fun w ↦ f (e w).1 (e w).2.1 (e w).2.2 * g ((e w).1 0) ((e w).2.1 0) (e w).2.2 := by
    ext ⟨u, v, c⟩
    change f u v c * g (u i) (v j) c = f (u ∘ Equiv.swap 0 i) (v ∘ Equiv.swap 0 j) c *
      g (u (Equiv.swap 0 i 0)) (v (Equiv.swap 0 j 0)) c
    rw [isSymmetricDensity_swap (hfA (v ∘ Equiv.swap 0 j) c) 0 i u,
      isSymmetricDensity_swap (hfB u c) 0 j v]; simp
  exact hpull ▸ hmp.integrable_comp_of_integrable hint

section
open MeasurableEquiv
private def prodSwap23 (A B C D : Type*) [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] : ((A × B) × (C × D)) ≃ᵐ ((C × A) × (D × B)) :=
  ((prodComm.trans prodAssoc).trans (prodCongr (.refl C) ((prodAssoc.symm.trans
    (prodCongr prodComm (.refl B))).trans prodAssoc))).trans prodAssoc.symm
private lemma measurePreserving_prodSwap23 {A B C D : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] (μA : Measure A)
    (μB : Measure B) (μC : Measure C) (μD : Measure D) [SFinite μA] [SFinite μB]
    [SFinite μC] [SFinite μD] : MeasurePreserving (prodSwap23 A B C D)
      ((μA.prod μB).prod (μC.prod μD)) ((μC.prod μA).prod (μD.prod μB)) :=
  (measurePreserving_prodAssoc _ _ _).symm.comp (((MeasurePreserving.id _).prod
    ((measurePreserving_prodAssoc _ _ _).comp (((Measure.measurePreserving_swap (μ := μD)
      (ν := μA)).prod (.id _)).comp (measurePreserving_prodAssoc _ _ _).symm))).comp
    ((measurePreserving_prodAssoc _ _ _).comp Measure.measurePreserving_swap))
private def insertLastPair (X : Type*) [MeasurableSpace X] (n m : ℕ) :
    ((Fin n → X) × (Fin m → X)) × (X × X) ≃ᵐ (Fin (n + 1) → X) × (Fin (m + 1) → X) :=
  (prodSwap23 (Fin n → X) (Fin m → X) X X).trans (prodCongr
    (piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) (Fin.last n)).symm
    (piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm)
private lemma measurePreserving_insertLastPair {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (n m : ℕ) : MeasurePreserving (insertLastPair X n m)
      (((piM μ n).prod (piM μ m)).prod (μ.prod μ)) ((piM μ (n + 1)).prod (piM μ (m + 1))) :=
  ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm.prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm).comp
    (measurePreserving_prodSwap23 _ _ μ μ)
end

private lemma prod_degrad_integrable_and_eq {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μA : Measure A) (μ : Measure X) [SigmaFinite μA] [SigmaFinite μ] (lam : X → ℝ)
    (f : A → ∀ m : ℕ, (Fin m → X) → ℝ) (hf : ∀ m a, IsSymmetricDensity (f a m))
    (hint : ∀ m, Integrable (fun w : A × (Fin (m + 1) → X) ↦ lam (w.2 0) * f w.1 (m + 1) w.2)
      (μA.prod (piM μ (m + 1)))) (m : ℕ) :
    Integrable (fun p : A × (Fin m → X) ↦
      degradGain μ lam (f p.1 (m + 1)) p.2 - degradLoss lam (f p.1 m) p.2) (μA.prod (piM μ m)) ∧
      (∫ p : A × (Fin m → X), (degradGain μ lam (f p.1 (m + 1)) p.2 -
        degradLoss lam (f p.1 m) p.2) ∂(μA.prod (piM μ m))) =
        (m + 1 : ℝ) * (∫ w : A × (Fin (m + 1) → X),
          lam (w.2 0) * f w.1 (m + 1) w.2 ∂(μA.prod (piM μ (m + 1)))) -
        shiftZero (fun k ↦ (k + 1 : ℝ) * ∫ w : A × (Fin (k + 1) → X),
          lam (w.2 0) * f w.1 (k + 1) w.2 ∂(μA.prod (piM μ (k + 1)))) m := by
  have hpair (k : ℕ) (j : Fin (k + 1)) :
      Integrable (fun w : A × (Fin (k + 1) → X) ↦ lam (w.2 j) * f w.1 (k + 1) w.2)
        (μA.prod (piM μ (k + 1))) ∧ (∫ w : A × (Fin (k + 1) → X), lam (w.2 j) * f w.1 (k + 1) w.2
        ∂(μA.prod (piM μ (k + 1)))) = ∫ w : A × (Fin (k + 1) → X), lam (w.2 0) * f w.1 (k + 1) w.2
        ∂(μA.prod (piM μ (k + 1))) := by
    let e := (MeasurableEquiv.refl A).prodCongr (swapPermEquiv X 0 j)
    have hmp : MeasurePreserving e (μA.prod (piM μ (k + 1))) (μA.prod (piM μ (k + 1))) :=
      (MeasurePreserving.id μA).prod (measurePreserving_swapPermEquiv μ 0 j)
    have hpull : (fun w : A × (Fin (k + 1) → X) ↦ lam (w.2 j) * f w.1 (k + 1) w.2) =
        fun w ↦ lam ((e w).2 0) * f (e w).1 (k + 1) (e w).2 := by
      ext ⟨a, y⟩; change lam (y j) * f a (k + 1) y = lam ((y ∘ Equiv.swap 0 j) 0) *
        f a (k + 1) (y ∘ Equiv.swap 0 j)
      rw [isSymmetricDensity_swap (hf (k + 1) a) 0 j y]; simp
    exact ⟨hpull ▸ hmp.integrable_comp_of_integrable (hint k),
      by rw [hpull, hmp.integral_comp' (fun w : A × (Fin (k + 1) → X) ↦
        lam (w.2 0) * f w.1 (k + 1) w.2)]⟩
  let e : (A × (Fin m → X)) × X ≃ᵐ A × (Fin (m + 1) → X) := MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl A).prodCongr (MeasurableEquiv.prodComm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm))
  have hmpe : MeasurePreserving e ((μA.prod (piM μ m)).prod μ) (μA.prod (piM μ (m + 1))) :=
    ((MeasurePreserving.id μA).prod (((measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm).comp Measure.measurePreserving_swap)).comp
      (measurePreserving_prodAssoc μA (piM μ m) μ)
  have hG := integral_iterated_of_mp hmpe (hpair m (Fin.last m)).1
    (J := fun p : A × (Fin m → X) ↦
      ∫ y', lam y' * f p.1 (m + 1) (Fin.insertNth (Fin.last m) y' p.2) ∂μ)
    fun p _ ↦ by
      simp_rw [show ∀ q : X, e (p, q) = (p.1, Fin.insertNth (Fin.last m) q p.2) from fun _ ↦ rfl,
        Fin.insertNth_apply_same]
  have hG_i : Integrable (fun p : A × (Fin m → X) ↦ degradGain μ lam (f p.1 (m + 1)) p.2)
      (μA.prod (piM μ m)) := by simp_rw [degradGain_apply]; exact hG.1.const_mul _
  have hG_e : (∫ p : A × (Fin m → X), degradGain μ lam (f p.1 (m + 1)) p.2 ∂(μA.prod (piM μ m))) =
      (m + 1 : ℝ) * ∫ w : A × (Fin (m + 1) → X), lam (w.2 0) * f w.1 (m + 1) w.2
        ∂(μA.prod (piM μ (m + 1))) := by
    simp_rw [degradGain_apply, integral_const_mul]; rw [hG.2, (hpair m (Fin.last m)).2]
  have hL : Integrable (fun p : A × (Fin m → X) ↦ degradLoss lam (f p.1 m) p.2) (μA.prod (piM μ m))
      ∧ (∫ p : A × (Fin m → X), degradLoss lam (f p.1 m) p.2 ∂(μA.prod (piM μ m))) =
      shiftZero (fun k ↦ (k + 1 : ℝ) * ∫ w : A × (Fin (k + 1) → X),
        lam (w.2 0) * f w.1 (k + 1) w.2 ∂(μA.prod (piM μ (k + 1)))) m := by
    cases m with
    | zero => simp [degradLoss_apply, shiftZero]
    | succ k =>
      simp_rw [degradLoss_apply, Finset.sum_mul]
      refine ⟨integrable_finsetSum _ fun j _ ↦ (hpair k j).1, ?_⟩
      rw [integral_finsetSum _ fun j _ ↦ (hpair k j).1]
      simp_rw [fun j ↦ (hpair k j).2]; simp [shiftZero]
  exact ⟨hG_i.sub hL.1, by rw [integral_sub hG_i hL.1, hG_e, hL.2]⟩

private lemma prod_creat_integrable_and_eq {X A : Type*} [MeasurableSpace X] [MeasurableSpace A]
    (μA : Measure A) (μ : Measure X) [SigmaFinite μA] [SigmaFinite μ] (lam : X → ℝ)
    (hlam : Integrable lam μ) (f : A → ∀ m : ℕ, (Fin m → X) → ℝ)
    (hf : ∀ m, Integrable (fun w : A × (Fin m → X) ↦ f w.1 m w.2) (μA.prod (piM μ m))) (m : ℕ) :
    Integrable (fun p : A × (Fin m → X) ↦
      creatGain lam (f p.1 (m - 1)) p.2 - creatLoss μ lam (f p.1 m) p.2) (μA.prod (piM μ m)) ∧
      (∫ p : A × (Fin m → X),
        (creatGain lam (f p.1 (m - 1)) p.2 - creatLoss μ lam (f p.1 m) p.2) ∂(μA.prod (piM μ m))) =
        shiftZero (fun k ↦ (∫ w : A × (Fin k → X), f w.1 k w.2 ∂(μA.prod (piM μ k))) *
          ∫ z, lam z ∂μ) m -
        (∫ w : A × (Fin m → X), f w.1 m w.2 ∂(μA.prod (piM μ m))) * ∫ z, lam z ∂μ := by
  have hL_i : Integrable (fun p : A × (Fin m → X) ↦ creatLoss μ lam (f p.1 m) p.2)
      (μA.prod (piM μ m)) := by simp_rw [creatLoss_apply]; exact (hf m).mul_const _
  have hL_e : (∫ p : A × (Fin m → X), creatLoss μ lam (f p.1 m) p.2 ∂(μA.prod (piM μ m))) =
      (∫ w : A × (Fin m → X), f w.1 m w.2 ∂(μA.prod (piM μ m))) * ∫ z, lam z ∂μ := by
    simp [creatLoss_apply, integral_mul_const]
  have hG : Integrable (fun p : A × (Fin m → X) ↦ creatGain lam (f p.1 (m - 1)) p.2)
      (μA.prod (piM μ m)) ∧ (∫ p : A × (Fin m → X), creatGain lam (f p.1 (m - 1)) p.2
        ∂(μA.prod (piM μ m))) = shiftZero (fun k ↦
          (∫ w : A × (Fin k → X), f w.1 k w.2 ∂(μA.prod (piM μ k))) * ∫ z, lam z ∂μ) m := by
    cases m with
    | zero => simp [creatGain_zero, shiftZero]
    | succ k =>
      have ht (j : Fin (k + 1)) : Integrable (fun p : A × (Fin (k + 1) → X) ↦
          f p.1 k (p.2 ∘ j.succAbove) * lam (p.2 j)) (μA.prod (piM μ (k + 1))) ∧
          (∫ p : A × (Fin (k + 1) → X), f p.1 k (p.2 ∘ j.succAbove) * lam (p.2 j)
            ∂(μA.prod (piM μ (k + 1)))) = (∫ w : A × (Fin k → X), f w.1 k w.2
            ∂(μA.prod (piM μ k))) * ∫ z, lam z ∂μ := by
        let e : A × (Fin (k + 1) → X) ≃ᵐ (A × (Fin k → X)) × X :=
          ((MeasurableEquiv.refl A).prodCongr ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (k + 1) ↦ X) j).trans MeasurableEquiv.prodComm)).trans
            MeasurableEquiv.prodAssoc.symm
        have hmp : MeasurePreserving e (μA.prod (piM μ (k + 1))) ((μA.prod (piM μ k)).prod μ) :=
          (measurePreserving_prodAssoc μA (piM μ k) μ).symm.comp ((MeasurePreserving.id μA).prod
            (Measure.measurePreserving_swap.comp
              (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ μ) j)))
        have hpull : (fun p : A × (Fin (k + 1) → X) ↦ f p.1 k (p.2 ∘ j.succAbove) * lam (p.2 j)) =
            fun p ↦ f (e p).1.1 k (e p).1.2 * lam (e p).2 := rfl
        refine ⟨hpull ▸ hmp.integrable_comp_of_integrable ((hf k).mul_prod hlam), ?_⟩
        rw [hpull, hmp.integral_comp' (fun q : (A × (Fin k → X)) × X ↦ f q.1.1 k q.1.2 * lam q.2)]
        exact integral_prod_mul (fun w : A × (Fin k → X) ↦ f w.1 k w.2) lam
      have hcg (p : A × (Fin (k + 1) → X)) : creatGain lam (f p.1 (k + 1 - 1)) p.2 =
          ((k + 1 : ℝ)⁻¹) * ∑ i : Fin (k + 1), f p.1 k (p.2 ∘ i.succAbove) * lam (p.2 i) :=
        creatGain_succ lam (f p.1 k) p.2
      simp_rw [hcg]
      refine ⟨(integrable_finsetSum _ fun j _ ↦ (ht j).1).const_mul _, ?_⟩
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ (ht j).1]
      simp_rw [fun j ↦ (ht j).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]; simp [shiftZero]; ring
  exact ⟨hG.1.sub hL_i, by rw [integral_sub hG.1 hL_i, hG.2, hL_e]⟩

end Helpers

section BimolConservation

variable {X : Type*} [MeasurableSpace X]

/-- Reaction operator for bimolecular synthesis `A + B → C` on sector `(n, m, l)`. -/
noncomputable def bimolReactionOp (μ : Measure X) (lamB : X → X → X → ℝ)
    (ρ : ∀ n m l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) (n m : ℕ) :
    ∀ l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ
  | 0, x, y, z => -bimolLoss μ lamB (ρ n m 0) x y z
  | k + 1, x, y, z =>
    bimolGain μ lamB (ρ (n + 1) (m + 1) k) x y z - bimolLoss μ lamB (ρ n m (k + 1)) x y z
theorem bimolReactionOp_zero_def (μ : Measure X) (lamB : X → X → X → ℝ)
    (ρ : ∀ n m l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) (n m : ℕ) :
    bimolReactionOp μ lamB ρ n m 0 = fun x y z ↦ -bimolLoss μ lamB (ρ n m 0) x y z := by rfl
@[simp, grind =] theorem bimolReactionOp_zero (μ : Measure X) (lamB : X → X → X → ℝ)
    (ρ : ∀ n m l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) (n m : ℕ)
    (x : Fin n → X) (y : Fin m → X) (z : Fin 0 → X) :
    bimolReactionOp μ lamB ρ n m 0 x y z = -bimolLoss μ lamB (ρ n m 0) x y z := by rfl
theorem bimolReactionOp_succ_def (μ : Measure X) (lamB : X → X → X → ℝ)
    (ρ : ∀ n m l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) (n m k : ℕ) :
    bimolReactionOp μ lamB ρ n m (k + 1) = fun x y z ↦
      bimolGain μ lamB (ρ (n + 1) (m + 1) k) x y z -
        bimolLoss μ lamB (ρ n m (k + 1)) x y z := by rfl
@[simp, grind =] theorem bimolReactionOp_succ (μ : Measure X) (lamB : X → X → X → ℝ)
    (ρ : ∀ n m l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) (n m k : ℕ)
    (x : Fin n → X) (y : Fin m → X) (z : Fin (k + 1) → X) :
    bimolReactionOp μ lamB ρ n m (k + 1) x y z =
      bimolGain μ lamB (ρ (n + 1) (m + 1) k) x y z -
        bimolLoss μ lamB (ρ n m (k + 1)) x y z := by rfl

private lemma integrable_bimolLoss_succ (μ : Measure X) [SigmaFinite μ] (lamB : X → X → X → ℝ)
    {a b l : ℕ} {f : (Fin (a + 1) → X) → (Fin (b + 1) → X) → (Fin l → X) → ℝ}
    (hx : ∀ y z, IsSymmetricDensity (fun x ↦ f x y z))
    (hy : ∀ x z, IsSymmetricDensity (fun y ↦ f x y z))
    (hint : Integrable (fun w : (Fin (a + 1) → X) × ((Fin (b + 1) → X) × ((Fin l → X) × X)) ↦
        f w.1 w.2.1 w.2.2.1 * lamB w.2.2.2 (w.1 0) (w.2.1 0))
      ((piM μ (a + 1)).prod ((piM μ (b + 1)).prod ((piM μ l).prod μ)))) :
    Integrable (fun p : (Fin (a + 1) → X) × ((Fin (b + 1) → X) × (Fin l → X)) ↦
        bimolLoss μ lamB f p.1 p.2.1 p.2.2)
      ((piM μ (a + 1)).prod ((piM μ (b + 1)).prod (piM μ l))) := by
  let eA : (((Fin (a + 1) → X) × ((Fin (b + 1) → X) × (Fin l → X))) × X) ≃ᵐ
      ((Fin (a + 1) → X) × ((Fin (b + 1) → X) × ((Fin l → X) × X))) :=
    MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (.refl _) MeasurableEquiv.prodAssoc)
  have hmpA : MeasurePreserving eA (((piM μ (a + 1)).prod ((piM μ (b + 1)).prod (piM μ l))).prod μ)
      ((piM μ (a + 1)).prod ((piM μ (b + 1)).prod ((piM μ l).prod μ))) :=
    ((MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _)).comp
      (measurePreserving_prodAssoc _ _ _)
  have hterm (i : Fin (a + 1)) (j : Fin (b + 1)) :=
    (integral_iterated_of_mp hmpA (integrable_piPair_swap μ ((piM μ l).prod μ)
      (f := fun x y q ↦ f x y q.1) (fun y q ↦ hx y q.1) (fun x q ↦ hy x q.1)
      (g := fun x y q ↦ lamB q.2 x y) hint i j)
      (J := fun p ↦ f p.1 p.2.1 p.2.2 * ∫ z', lamB z' (p.1 i) (p.2.1 j) ∂μ)
      fun _ _ ↦ (integral_const_mul _ _).symm).1
  simp_rw [bimolLoss_apply]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j

private lemma integrable_bimolGain (μ : Measure X) [SigmaFinite μ] (lamB : X → X → X → ℝ)
    {n m l : ℕ} {f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → (Fin l → X) → ℝ}
    (hx : ∀ y z, IsSymmetricDensity (fun x ↦ f x y z))
    (hy : ∀ x z, IsSymmetricDensity (fun y ↦ f x y z))
    (hint : Integrable (fun w : (Fin (n + 1) → X) × ((Fin (m + 1) → X) × ((Fin l → X) × X)) ↦
        f w.1 w.2.1 w.2.2.1 * lamB w.2.2.2 (w.1 0) (w.2.1 0))
      ((piM μ (n + 1)).prod ((piM μ (m + 1)).prod ((piM μ l).prod μ)))) :
    Integrable (fun p : (Fin n → X) × ((Fin m → X) × (Fin (l + 1) → X)) ↦
      bimolGain μ lamB f p.1 p.2.1 p.2.2) ((piM μ n).prod ((piM μ m).prod (piM μ (l + 1)))) := by
  have hlast := integrable_piPair_swap μ ((piM μ l).prod μ) (f := fun x y q ↦ f x y q.1)
    (fun y q ↦ hx y q.1) (fun x q ↦ hy x q.1) (g := fun x y q ↦ lamB q.2 x y)
    hint (Fin.last n) (Fin.last m)
  open MeasurableEquiv in
  have hterm (k : Fin (l + 1)) : Integrable (fun p : (Fin n → X) × ((Fin m → X) ×
      (Fin (l + 1) → X)) ↦ ∫ x', ∫ y', f (Fin.insertNth (Fin.last n) x' p.1)
        (Fin.insertNth (Fin.last m) y' p.2.1) (p.2.2 ∘ k.succAbove) * lamB (p.2.2 k) x' y' ∂μ ∂μ)
      ((piM μ n).prod ((piM μ m).prod (piM μ (l + 1)))) := by
    let eG : ((Fin n → X) × ((Fin m → X) × (Fin (l + 1) → X))) × (X × X) ≃ᵐ
        (Fin (n + 1) → X) × ((Fin (m + 1) → X) × ((Fin l → X) × X)) :=
      (((prodCongr prodAssoc.symm (.refl _)).trans (prodAssoc.trans ((prodCongr (.refl _)
        prodComm).trans prodAssoc.symm))).trans (prodCongr (insertLastPair X n m)
          ((piFinSuccAbove _ k).trans prodComm))).trans prodAssoc
    have hmpG : MeasurePreserving eG (((piM μ n).prod ((piM μ m).prod (piM μ (l + 1)))).prod
        (μ.prod μ)) ((piM μ (n + 1)).prod ((piM μ (m + 1)).prod ((piM μ l).prod μ))) :=
      (measurePreserving_prodAssoc _ _ _).comp (((measurePreserving_insertLastPair μ n m).prod
        (Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove _ k))).comp
        ((measurePreserving_prodAssoc _ _ _).symm.comp (((MeasurePreserving.id _).prod
          Measure.measurePreserving_swap).comp ((measurePreserving_prodAssoc _ _ _).comp
            ((measurePreserving_prodAssoc _ _ _).symm.prod (.id _))))))
    exact (integral_iterated_of_mp hmpG hlast fun p hp ↦ by
      rw [integral_prod _ hp]
      simp_rw [show ∀ q : X × X, eG (p, q) = (Fin.insertNth (Fin.last n) q.1 p.1,
        (Fin.insertNth (Fin.last m) q.2 p.2.1, (p.2.2 ∘ k.succAbove, p.2.2 k))) from fun _ ↦ rfl,
        Fin.insertNth_apply_same]).1
  simp_rw [bimolGain_apply]
  exact (integrable_finsetSum _ fun k _ ↦ hterm k).const_mul _

/-- Total probability conservation for `A + B → C` (`eq:CDMEbim`). -/
theorem integral_bimolReactionOp_hasSum_zero (μ : Measure X) [SigmaFinite μ]
    (lamB : X → X → X → ℝ) {ρ : ∀ n m l : ℕ, (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ}
    (hx : ∀ n m l y z, IsSymmetricDensity (fun x ↦ ρ n m l x y z))
    (hy : ∀ n m l x z, IsSymmetricDensity (fun y ↦ ρ n m l x y z))
    (hint : ∀ n m l, Integrable (fun w : (Fin (n + 1) → X) × ((Fin (m + 1) → X) ×
        ((Fin l → X) × X)) ↦ ρ (n + 1) (m + 1) l w.1 w.2.1 w.2.2.1 * lamB w.2.2.2 (w.1 0) (w.2.1 0))
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod
        ((Measure.pi fun _ : Fin (m + 1) ↦ μ).prod ((Measure.pi fun _ : Fin l ↦ μ).prod μ))))
    (hsum : Summable fun p : ℕ × ℕ × ℕ ↦
      ∫ x : Fin p.1 → X, ∫ y : Fin p.2.1 → X, ∫ z : Fin p.2.2 → X,
        bimolLoss μ lamB (ρ p.1 p.2.1 p.2.2) x y z ∂(Measure.pi fun _ : Fin p.2.2 ↦ μ)
        ∂(Measure.pi fun _ : Fin p.2.1 ↦ μ) ∂(Measure.pi fun _ : Fin p.1 ↦ μ)) :
    HasSum (fun p : ℕ × ℕ × ℕ ↦ ∫ x : Fin p.1 → X, ∫ y : Fin p.2.1 → X, ∫ z : Fin p.2.2 → X,
      bimolReactionOp μ lamB ρ p.1 p.2.1 p.2.2 x y z ∂(Measure.pi fun _ : Fin p.2.2 ↦ μ)
      ∂(Measure.pi fun _ : Fin p.2.1 ↦ μ) ∂(Measure.pi fun _ : Fin p.1 ↦ μ)) 0 := by
  let L (p : ℕ × ℕ × ℕ) : ℝ := ∫ x : Fin p.1 → X, ∫ y : Fin p.2.1 → X, ∫ z : Fin p.2.2 → X,
    bimolLoss μ lamB (ρ p.1 p.2.1 p.2.2) x y z ∂piM μ p.2.2 ∂piM μ p.2.1 ∂piM μ p.1
  let G (p : ℕ × ℕ × ℕ) : ℝ := shiftZero (fun k ↦ ∫ x : Fin p.1 → X, ∫ y : Fin p.2.1 → X,
    ∫ z : Fin (k + 1) → X, bimolGain μ lamB (ρ (p.1 + 1) (p.2.1 + 1) k) x y z
      ∂piM μ (k + 1) ∂piM μ p.2.1 ∂piM μ p.1) p.2.2
  have hL_int (n m l : ℕ) : Integrable (fun w : (Fin n → X) × ((Fin m → X) × (Fin l → X)) ↦
      bimolLoss μ lamB (ρ n m l) w.1 w.2.1 w.2.2) ((piM μ n).prod ((piM μ m).prod (piM μ l))) := by
    cases n with | zero => simp [bimolLoss_apply] | succ a =>
      cases m with | zero => simp [bimolLoss_apply] | succ b =>
        exact integrable_bimolLoss_succ μ lamB (hx (a + 1) (b + 1) l) (hy (a + 1) (b + 1) l)
          (hint a b l)
  have hR_eq (p : ℕ × ℕ × ℕ) : (∫ x : Fin p.1 → X, ∫ y : Fin p.2.1 → X, ∫ z : Fin p.2.2 → X,
      bimolReactionOp μ lamB ρ p.1 p.2.1 p.2.2 x y z ∂piM μ p.2.2 ∂piM μ p.2.1 ∂piM μ p.1) =
      G p - L p := by
    rcases p with ⟨n, m, l⟩; cases l with
    | zero => simp only [bimolReactionOp_zero, integral_neg, G, shiftZero, L]; ring
    | succ k =>
      have hG_i := integrable_bimolGain μ lamB (hx (n + 1) (m + 1) k) (hy (n + 1) (m + 1) k)
        (hint n m k)
      have hL_i := hL_int n m (k + 1)
      simp only [bimolReactionOp_succ, G, shiftZero, L]
      rw [integral_triple_prod (K := fun w ↦ bimolGain μ lamB (ρ (n + 1) (m + 1) k) w.1 w.2.1 w.2.2
        - bimolLoss μ lamB (ρ n m (k + 1)) w.1 w.2.1 w.2.2) (hG_i.sub hL_i),
        integral_sub hG_i hL_i, ← integral_triple_prod hG_i, ← integral_triple_prod hL_i]
  simp_rw [hR_eq]
  exact hasSum_sub_eq_zero_of_injective
    (g := fun p : ℕ × ℕ × ℕ ↦ L (p.1 + 1, p.2.1 + 1, p.2.2))
    (fun p : ℕ × ℕ × ℕ ↦ (p.1, p.2.1, p.2.2 + 1)) (fun p : ℕ × ℕ × ℕ ↦ (p.1 + 1, p.2.1 + 1, p.2.2))
    (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simpa using h) (fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simpa using h)
    (fun ⟨n, m, l⟩ hp ↦ by
      cases l with | zero => rfl | succ k => exact False.elim (hp ⟨(n, m, k), rfl⟩))
    (fun ⟨n, m, l⟩ hp ↦ by
      cases n with | zero => simp [L, bimolLoss_apply] | succ a =>
        cases m with | zero => simp [L, bimolLoss_apply] | succ b =>
          exact False.elim (hp ⟨(a, b, l), rfl⟩))
    (fun ⟨n, m, k⟩ ↦ by
      simpa only [G, L, shiftZero] using integral_bimolGain_eq_integral_bimolLoss
        μ (hx (n + 1) (m + 1) k) (hy (n + 1) (m + 1) k) (hint n m k))
    (fun _ ↦ rfl) (hsum.comp_injective fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by simpa using h)

end BimolConservation

section ReservoirCDME

variable {X : Type*} [MeasurableSpace X]

/-- Reaction operator for the single-species open reservoir CDME (`eq:CDMEreservoir`). -/
noncomputable def reservoirReactionOp (μ : Measure X) (lamOut lamIn : X → ℝ)
    (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) (n : ℕ) (x : Fin n → X) : ℝ :=
  (degradGain μ lamOut (ρ (n + 1)) x - degradLoss lamOut (ρ n) x) +
    (creatGain lamIn (ρ (n - 1)) x - creatLoss μ lamIn (ρ n) x)
theorem reservoirReactionOp_def (μ : Measure X) (lamOut lamIn : X → ℝ)
    (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) (n : ℕ) : reservoirReactionOp μ lamOut lamIn ρ n = fun x ↦
      (degradGain μ lamOut (ρ (n + 1)) x - degradLoss lamOut (ρ n) x) +
        (creatGain lamIn (ρ (n - 1)) x - creatLoss μ lamIn (ρ n) x) := by rfl
@[simp, grind =] theorem reservoirReactionOp_apply (μ : Measure X) (lamOut lamIn : X → ℝ)
    (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) (n : ℕ) (x : Fin n → X) :
    reservoirReactionOp μ lamOut lamIn ρ n x =
      (degradGain μ lamOut (ρ (n + 1)) x - degradLoss lamOut (ρ n) x) +
        (creatGain lamIn (ρ (n - 1)) x - creatLoss μ lamIn (ρ n) x) := by rfl

private lemma reservoir_term_integrals (μ : Measure X) [SigmaFinite μ] (lamOut lamIn : X → ℝ)
    {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hρ : IsFockProbabilityHierarchy μ ρ)
    (hlamIn : Integrable lamIn μ) (hlamOut : ∀ n : ℕ, Integrable
      (fun z : Fin (n + 1) → X ↦ lamOut (z 0) * ρ (n + 1) z) (piM μ (n + 1))) (n : ℕ) :
    (∫ x : Fin n → X, reservoirReactionOp μ lamOut lamIn ρ n x ∂(piM μ n)) =
      ((n + 1 : ℝ) * ∫ z : Fin (n + 1) → X, lamOut (z 0) * ρ (n + 1) z ∂(piM μ (n + 1)) -
        shiftZero (fun k ↦ (k + 1 : ℝ) * ∫ z : Fin (k + 1) → X,
          lamOut (z 0) * ρ (k + 1) z ∂(piM μ (k + 1))) n) +
      (shiftZero (fun k ↦ (∫ y : Fin k → X, ρ k y ∂(piM μ k)) * ∫ z, lamIn z ∂μ) n -
        (∫ y : Fin n → X, ρ n y ∂(piM μ n)) * ∫ z, lamIn z ∂μ) := by
  let μP : Measure Unit := Measure.dirac ()
  have hmp (d : ℕ) : MeasurePreserving (MeasurableEquiv.punitProd (α := Fin d → X))
      (μP.prod (piM μ d)) (piM μ d) :=
    (⟨(MeasurableEquiv.punitProd (α := Fin d → X)).symm.measurable, by
      rw [show ⇑(MeasurableEquiv.punitProd (α := Fin d → X)).symm = Prod.mk () from rfl,
        ← Measure.dirac_prod ()]⟩ :
      MeasurePreserving (MeasurableEquiv.punitProd (α := Fin d → X)).symm
        (piM μ d) (μP.prod (piM μ d))).symm
  have hOut := prod_degrad_integrable_and_eq μP μ lamOut (fun _ k ↦ ρ k) (fun k _ ↦ hρ.symm k)
    (fun k ↦ (hmp (k + 1)).integrable_comp_of_integrable (hlamOut k)) n
  have hIn := prod_creat_integrable_and_eq μP μ lamIn hlamIn (fun _ k ↦ ρ k)
    (fun k ↦ (hmp k).integrable_comp_of_integrable (hρ.integrable k)) n
  have hI1 (k : ℕ) : (∫ w : Unit × (Fin (k + 1) → X),
      lamOut (w.2 0) * ρ (k + 1) w.2 ∂(μP.prod (piM μ (k + 1)))) =
      ∫ z : Fin (k + 1) → X, lamOut (z 0) * ρ (k + 1) z ∂(piM μ (k + 1)) :=
    (hmp (k + 1)).integral_comp' (fun z : Fin (k + 1) → X ↦ lamOut (z 0) * ρ (k + 1) z)
  have hI2 (k : ℕ) : (∫ w : Unit × (Fin k → X), ρ k w.2 ∂(μP.prod (piM μ k))) =
      ∫ y : Fin k → X, ρ k y ∂(piM μ k) := (hmp k).integral_comp' (ρ k)
  rw [← (hmp n).integral_comp' (reservoirReactionOp μ lamOut lamIn ρ n),
    show (fun x : Unit × (Fin n → X) ↦
        reservoirReactionOp μ lamOut lamIn ρ n (MeasurableEquiv.punitProd x)) =
      fun x ↦ (degradGain μ lamOut (ρ (n + 1)) x.2 - degradLoss lamOut (ρ n) x.2) +
        (creatGain lamIn (ρ (n - 1)) x.2 - creatLoss μ lamIn (ρ n) x.2) from
      funext fun x ↦ reservoirReactionOp_apply μ lamOut lamIn ρ n x.2,
    integral_add hOut.1 hIn.1, hOut.2, hIn.2]
  simp_rw [hI1, hI2]

/-- Total probability conservation for the single-species open reservoir CDME
(`eq:CDMEreservoir`). -/
theorem integral_reservoirReactionOp_hasSum_zero (μ : Measure X) [SigmaFinite μ]
    (lamOut lamIn : X → ℝ) {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hρ : IsFockProbabilityHierarchy μ ρ)
    (hlamIn : Integrable lamIn μ) (hlamOut : ∀ n : ℕ, Integrable
      (fun z : Fin (n + 1) → X ↦ lamOut (z 0) * ρ (n + 1) z) (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hsum_out : Summable fun n : ℕ ↦ (n + 1 : ℝ) *
      ∫ z : Fin (n + 1) → X, lamOut (z 0) * ρ (n + 1) z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    HasSum (fun n : ℕ ↦ ∫ x : Fin n → X, reservoirReactionOp μ lamOut lamIn ρ n x
      ∂(Measure.pi fun _ : Fin n ↦ μ)) 0 := by
  simp_rw [reservoir_term_integrals μ lamOut lamIn hρ hlamIn hlamOut]
  simpa using (hasSum_sub_shiftZero hsum_out).add
    ((hasSum_sub_shiftZero (hρ.hasSum.summable.mul_right (∫ z, lamIn z ∂μ))).neg)

/-- Net mean particle flux identity for the single-species open reservoir CDME (`eq:CDMEreservoir`).
-/
theorem meanParticleFlux_reservoirReactionOp (μ : Measure X) [SigmaFinite μ]
    (lamOut lamIn : X → ℝ) {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hρ : IsFockProbabilityHierarchy μ ρ)
    (hlamIn : Integrable lamIn μ) (hlamOut : ∀ n : ℕ, Integrable
      (fun z : Fin (n + 1) → X ↦ lamOut (z 0) * ρ (n + 1) z) (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hsum_out₁ : Summable fun n : ℕ ↦ (n + 1 : ℝ) *
      ∫ z : Fin (n + 1) → X, lamOut (z 0) * ρ (n + 1) z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hsum_out₂ : Summable fun n : ℕ ↦ (n + 1 : ℝ) ^ 2 *
      ∫ z : Fin (n + 1) → X, lamOut (z 0) * ρ (n + 1) z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (hsum_n : Summable fun n : ℕ ↦ (n : ℝ) *
      ∫ x : Fin n → X, ρ n x ∂(Measure.pi fun _ : Fin n ↦ μ)) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * ∫ x : Fin n → X, reservoirReactionOp μ lamOut lamIn ρ n x
        ∂(Measure.pi fun _ : Fin n ↦ μ)) ((∫ z, lamIn z ∂μ) - ∑' n : ℕ, (n + 1 : ℝ) *
      ∫ z : Fin (n + 1) → X, lamOut (z 0) * ρ (n + 1) z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) := by
  let D : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) *
    ∫ z : Fin (k + 1) → X, lamOut (z 0) * ρ (k + 1) z ∂piM μ (k + 1)
  let B : ℕ → ℝ := fun k ↦ (k + 1 : ℝ) * D k
  let C : ℕ → ℝ := fun k ↦ (∫ y : Fin k → X, ρ k y ∂piM μ k) * ∫ z, lamIn z ∂μ
  let E : ℕ → ℝ := fun k ↦ (k : ℝ) * C k
  have hB : Summable B := by convert hsum_out₂ using 2 with k; dsimp [B, D]; ring
  have hDegrad : HasSum (fun n : ℕ ↦ (n : ℝ) * (D n - shiftZero D n)) (-(∑' n : ℕ, D n)) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) * (D n - shiftZero D n)) =
        fun n ↦ (B n - shiftZero B n) - D n from funext fun n ↦ by
      cases n with | zero => simp [B, shiftZero] | succ k => dsimp [B, shiftZero]; push_cast; ring]
    simpa using (hasSum_sub_shiftZero hB).sub hsum_out₁.hasSum
  have hC : HasSum C (∫ z, lamIn z ∂μ) := by simpa [C] using hρ.hasSum.mul_right (∫ z, lamIn z ∂μ)
  have hE : Summable E := by
    convert hsum_n.mul_right (∫ z, lamIn z ∂μ) using 2 with k; dsimp [E, C]; ring
  have hCreat : HasSum (fun n : ℕ ↦ (n : ℝ) * (shiftZero C n - C n)) (∫ z, lamIn z ∂μ) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) * (shiftZero C n - C n)) =
        fun n ↦ shiftZero C n + (shiftZero E n - E n) from funext fun n ↦ by
      cases n with | zero => simp [E, shiftZero] | succ k => dsimp [E, shiftZero]; push_cast; ring]
    simpa using (hasSum_shiftZero hC).add (hasSum_sub_shiftZero hE).neg
  simp_rw [reservoir_term_integrals μ lamOut lamIn hρ hlamIn hlamOut, mul_add]
  simpa [D, sub_eq_add_neg, add_comm] using hDegrad.add hCreat

end ReservoirCDME

section TwoSpeciesReservoirCDME

variable {X : Type*} [MeasurableSpace X]

/-- Reaction operator for the two-species open reservoir and cross-interface CDME
(`eq:CDMEresreact`). -/
noncomputable def twoSpeciesReservoirOp (μ : Measure X) (lamAB : X → X → ℝ)
    (lamOut lamIn lamHat : X → ℝ) (ρ : ∀ n m : ℕ, (Fin n → X) → (Fin m → X) → ℝ)
    (n m : ℕ) (x : Fin n → X) (y : Fin m → X) : ℝ :=
  (bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) x y - bimolAnnihLoss lamAB (ρ n m) x y) +
    ((degradGain μ lamOut (ρ n (m + 1) x) y - degradLoss lamOut (ρ n m x) y) +
      (creatGain lamIn (ρ n (m - 1) x) y - creatLoss μ lamIn (ρ n m x) y)) +
    (degradGain μ lamHat (fun x' ↦ ρ (n + 1) m x' y) x -
      degradLoss lamHat (fun x' ↦ ρ n m x' y) x)
theorem twoSpeciesReservoirOp_def (μ : Measure X) (lamAB : X → X → ℝ)
    (lamOut lamIn lamHat : X → ℝ) (ρ : ∀ n m : ℕ, (Fin n → X) → (Fin m → X) → ℝ) (n m : ℕ) :
    twoSpeciesReservoirOp μ lamAB lamOut lamIn lamHat ρ n m = fun x y ↦
      (bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) x y - bimolAnnihLoss lamAB (ρ n m) x y) +
        ((degradGain μ lamOut (ρ n (m + 1) x) y - degradLoss lamOut (ρ n m x) y) +
          (creatGain lamIn (ρ n (m - 1) x) y - creatLoss μ lamIn (ρ n m x) y)) +
        (degradGain μ lamHat (fun x' ↦ ρ (n + 1) m x' y) x -
          degradLoss lamHat (fun x' ↦ ρ n m x' y) x) := by rfl
@[simp, grind =] theorem twoSpeciesReservoirOp_apply (μ : Measure X) (lamAB : X → X → ℝ)
    (lamOut lamIn lamHat : X → ℝ) (ρ : ∀ n m : ℕ, (Fin n → X) → (Fin m → X) → ℝ)
    (n m : ℕ) (x : Fin n → X) (y : Fin m → X) :
    twoSpeciesReservoirOp μ lamAB lamOut lamIn lamHat ρ n m x y =
      (bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) x y - bimolAnnihLoss lamAB (ρ n m) x y) +
        ((degradGain μ lamOut (ρ n (m + 1) x) y - degradLoss lamOut (ρ n m x) y) +
          (creatGain lamIn (ρ n (m - 1) x) y - creatLoss μ lamIn (ρ n m x) y)) +
        (degradGain μ lamHat (fun x' ↦ ρ (n + 1) m x' y) x -
          degradLoss lamHat (fun x' ↦ ρ n m x' y) x) := by rfl

private lemma prod_bimolAnnih_integrable_and_eq (μ : Measure X) [SigmaFinite μ]
    (lamAB : X → X → ℝ) {ρ : ∀ n m : ℕ, (Fin n → X) → (Fin m → X) → ℝ}
    (hρ : IsTwoSpeciesFockHierarchy μ ρ)
    (hAB_int : ∀ n m, Integrable (fun w : (Fin (n + 1) → X) × (Fin (m + 1) → X) ↦
      ρ (n + 1) (m + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0)) ((piM μ (n + 1)).prod (piM μ (m + 1))))
    (n m : ℕ) :
    Integrable (fun p : (Fin n → X) × (Fin m → X) ↦
      bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) p.1 p.2 - bimolAnnihLoss lamAB (ρ n m) p.1 p.2)
      ((piM μ n).prod (piM μ m)) ∧
      (∫ p : (Fin n → X) × (Fin m → X), (bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) p.1 p.2 -
        bimolAnnihLoss lamAB (ρ n m) p.1 p.2) ∂((piM μ n).prod (piM μ m))) =
      (n + 1 : ℝ) * (m + 1 : ℝ) * (∫ w : (Fin (n + 1) → X) × (Fin (m + 1) → X),
        ρ (n + 1) (m + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0)
          ∂((piM μ (n + 1)).prod (piM μ (m + 1)))) -
      prodShift (fun a b ↦ (a + 1 : ℝ) * (b + 1 : ℝ) * ∫ w : (Fin (a + 1) → X) × (Fin (b + 1) → X),
        ρ (a + 1) (b + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0)
          ∂((piM μ (a + 1)).prod (piM μ (b + 1)))) n m := by
  have hpair (a b : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
      Integrable (fun w : (Fin (a + 1) → X) × (Fin (b + 1) → X) ↦
        ρ (a + 1) (b + 1) w.1 w.2 * lamAB (w.1 i) (w.2 j)) ((piM μ (a + 1)).prod (piM μ (b + 1))) ∧
      (∫ w : (Fin (a + 1) → X) × (Fin (b + 1) → X), ρ (a + 1) (b + 1) w.1 w.2 *
          lamAB (w.1 i) (w.2 j) ∂((piM μ (a + 1)).prod (piM μ (b + 1)))) =
        ∫ w : (Fin (a + 1) → X) × (Fin (b + 1) → X), ρ (a + 1) (b + 1) w.1 w.2 *
          lamAB (w.1 0) (w.2 0) ∂((piM μ (a + 1)).prod (piM μ (b + 1))) := by
    let e := (swapPermEquiv X 0 i).prodCongr (swapPermEquiv X 0 j)
    have hmp : MeasurePreserving e ((piM μ (a + 1)).prod (piM μ (b + 1)))
        ((piM μ (a + 1)).prod (piM μ (b + 1))) :=
      (measurePreserving_swapPermEquiv μ 0 i).prod (measurePreserving_swapPermEquiv μ 0 j)
    have hpull : (fun w : (Fin (a + 1) → X) × (Fin (b + 1) → X) ↦
        ρ (a + 1) (b + 1) w.1 w.2 * lamAB (w.1 i) (w.2 j)) =
        fun w ↦ ρ (a + 1) (b + 1) (e w).1 (e w).2 * lamAB ((e w).1 0) ((e w).2 0) := by
      ext ⟨u, v⟩
      change ρ (a + 1) (b + 1) u v * lamAB (u i) (v j) = ρ (a + 1) (b + 1)
        (u ∘ Equiv.swap 0 i) (v ∘ Equiv.swap 0 j) *
        lamAB (u (Equiv.swap 0 i 0)) (v (Equiv.swap 0 j 0))
      rw [isSymmetricDensity_swap (hρ.symmA (a + 1) (b + 1) (v ∘ Equiv.swap 0 j)) 0 i u,
        isSymmetricDensity_swap (hρ.symmB (a + 1) (b + 1) u) 0 j v]; simp
    exact ⟨hpull ▸ hmp.integrable_comp_of_integrable (hAB_int a b), by
      rw [hpull, hmp.integral_comp' (fun w : (Fin (a + 1) → X) × (Fin (b + 1) → X) ↦
        ρ (a + 1) (b + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0))]⟩
  have hG := integral_iterated_of_mp (measurePreserving_insertLastPair μ n m)
    (hpair n m (Fin.last n) (Fin.last m)).1
    (J := fun p : (Fin n → X) × (Fin m → X) ↦ ∫ x', ∫ y',
      ρ (n + 1) (m + 1) (Fin.insertNth (Fin.last n) x' p.1) (Fin.insertNth (Fin.last m) y' p.2) *
        lamAB x' y' ∂μ ∂μ)
    fun p hp ↦ by
      rw [integral_prod _ hp]
      simp_rw [show ∀ q : X × X, insertLastPair X n m (p, q) =
        (Fin.insertNth (Fin.last n) q.1 p.1, Fin.insertNth (Fin.last m) q.2 p.2) from fun _ ↦ rfl,
        Fin.insertNth_apply_same]
  have hG_i : Integrable (fun p : (Fin n → X) × (Fin m → X) ↦
      bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) p.1 p.2) ((piM μ n).prod (piM μ m)) := by
    simp_rw [bimolAnnihGain_apply]; exact hG.1.const_mul _
  have hG_e : (∫ p : (Fin n → X) × (Fin m → X),
      bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) p.1 p.2 ∂((piM μ n).prod (piM μ m))) =
      (n + 1 : ℝ) * (m + 1 : ℝ) * ∫ w : (Fin (n + 1) → X) × (Fin (m + 1) → X),
        ρ (n + 1) (m + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0)
          ∂((piM μ (n + 1)).prod (piM μ (m + 1))) := by
    simp_rw [bimolAnnihGain_apply, integral_const_mul]
    rw [hG.2, (hpair n m (Fin.last n) (Fin.last m)).2]
  have hL : Integrable (fun p : (Fin n → X) × (Fin m → X) ↦
      bimolAnnihLoss lamAB (ρ n m) p.1 p.2) ((piM μ n).prod (piM μ m)) ∧
      (∫ p : (Fin n → X) × (Fin m → X), bimolAnnihLoss lamAB (ρ n m) p.1 p.2
        ∂((piM μ n).prod (piM μ m))) = prodShift (fun a b ↦ (a + 1 : ℝ) * (b + 1 : ℝ) *
        ∫ w : (Fin (a + 1) → X) × (Fin (b + 1) → X), ρ (a + 1) (b + 1) w.1 w.2 *
          lamAB (w.1 0) (w.2 0) ∂((piM μ (a + 1)).prod (piM μ (b + 1)))) n m := by
    cases n with
    | zero => simp [bimolAnnihLoss_apply, prodShift]
    | succ a => cases m with
      | zero => simp [bimolAnnihLoss_apply, prodShift]
      | succ b =>
        simp_rw [bimolAnnihLoss_apply]
        have hi := integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ (hpair a b i j).1
        refine ⟨hi, ?_⟩
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hpair a b i j).1]
        simp_rw [integral_finsetSum _ fun j _ ↦ (hpair a b _ j).1, fun i j ↦ (hpair a b i j).2]
        simp [prodShift, mul_assoc]
  exact ⟨hG_i.sub hL.1, by rw [integral_sub hG_i hL.1, hG_e, hL.2]⟩

/-- Total probability conservation for the two-species open reservoir and cross-interface CDME
(`eq:CDMEresreact`). -/
theorem integral_twoSpeciesReservoirOp_hasSum_zero (μ : Measure X) [SigmaFinite μ]
    (lamAB : X → X → ℝ) (lamOut lamIn lamHat : X → ℝ)
    {ρ : ∀ n m : ℕ, (Fin n → X) → (Fin m → X) → ℝ} (hρ : IsTwoSpeciesFockHierarchy μ ρ)
    (hAB_int : ∀ n m, Integrable (fun w : (Fin (n + 1) → X) × (Fin (m + 1) → X) ↦
        ρ (n + 1) (m + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0))
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ μ)))
    (hAB_sum : Summable fun p : ℕ × ℕ ↦ (p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) *
      ∫ w : (Fin (p.1 + 1) → X) × (Fin (p.2 + 1) → X),
        ρ (p.1 + 1) (p.2 + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0)
          ∂((Measure.pi fun _ : Fin (p.1 + 1) ↦ μ).prod (Measure.pi fun _ : Fin (p.2 + 1) ↦ μ)))
    (hOut_int : ∀ n m, Integrable (fun w : (Fin n → X) × (Fin (m + 1) → X) ↦
        lamOut (w.2 0) * ρ n (m + 1) w.1 w.2)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ μ)))
    (hOut_sum : Summable fun p : ℕ × ℕ ↦ (p.2 + 1 : ℝ) *
      ∫ w : (Fin p.1 → X) × (Fin (p.2 + 1) → X), lamOut (w.2 0) * ρ p.1 (p.2 + 1) w.1 w.2
        ∂((Measure.pi fun _ : Fin p.1 ↦ μ).prod (Measure.pi fun _ : Fin (p.2 + 1) ↦ μ)))
    (hlamIn : Integrable lamIn μ)
    (hHat_int : ∀ n m, Integrable (fun w : (Fin (n + 1) → X) × (Fin m → X) ↦
        lamHat (w.1 0) * ρ (n + 1) m w.1 w.2)
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)))
    (hHat_sum : Summable fun p : ℕ × ℕ ↦ (p.1 + 1 : ℝ) *
      ∫ w : (Fin (p.1 + 1) → X) × (Fin p.2 → X), lamHat (w.1 0) * ρ (p.1 + 1) p.2 w.1 w.2
        ∂((Measure.pi fun _ : Fin (p.1 + 1) ↦ μ).prod (Measure.pi fun _ : Fin p.2 ↦ μ))) :
    HasSum (fun p : ℕ × ℕ ↦ ∫ x : Fin p.1 → X, ∫ y : Fin p.2 → X,
      twoSpeciesReservoirOp μ lamAB lamOut lamIn lamHat ρ p.1 p.2 x y
        ∂(Measure.pi fun _ : Fin p.2 ↦ μ) ∂(Measure.pi fun _ : Fin p.1 ↦ μ)) 0 := by
  let D_AB (a b : ℕ) : ℝ := (a + 1 : ℝ) * (b + 1 : ℝ) *
    ∫ w : (Fin (a + 1) → X) × (Fin (b + 1) → X),
      ρ (a + 1) (b + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0) ∂((piM μ (a + 1)).prod (piM μ (b + 1)))
  let D_out (n k : ℕ) : ℝ := (k + 1 : ℝ) *
    ∫ w : (Fin n → X) × (Fin (k + 1) → X),
      lamOut (w.2 0) * ρ n (k + 1) w.1 w.2 ∂((piM μ n).prod (piM μ (k + 1)))
  let C_in (n k : ℕ) : ℝ :=
    (∫ w : (Fin n → X) × (Fin k → X), ρ n k w.1 w.2 ∂((piM μ n).prod (piM μ k))) * ∫ z, lamIn z ∂μ
  let D_hat (k m : ℕ) : ℝ := (k + 1 : ℝ) *
    ∫ w : (Fin (k + 1) → X) × (Fin m → X),
      lamHat (w.1 0) * ρ (k + 1) m w.1 w.2 ∂((piM μ (k + 1)).prod (piM μ m))
  have hterm (n m : ℕ) : (∫ x : Fin n → X, ∫ y : Fin m → X,
      twoSpeciesReservoirOp μ lamAB lamOut lamIn lamHat ρ n m x y ∂piM μ m ∂piM μ n) =
      (D_AB n m - prodShift D_AB n m) + ((D_out n m - shiftZero (D_out n) m) +
        (shiftZero (C_in n) m - C_in n m)) + (D_hat n m - shiftZero (fun k ↦ D_hat k m) n) := by
    have hAB := prod_bimolAnnih_integrable_and_eq μ lamAB hρ hAB_int n m
    have hOut := prod_degrad_integrable_and_eq (piM μ n) μ lamOut (fun x k ↦ ρ n k x)
      (fun k x ↦ hρ.symmB n k x) (hOut_int n) m
    have hIn := prod_creat_integrable_and_eq (piM μ n) μ lamIn hlamIn (fun x k ↦ ρ n k x)
      (hρ.integrable n) m
    have hmpSwap {a b : ℕ} : MeasurePreserving (MeasurableEquiv.prodComm (α := Fin a → X)
        (β := Fin b → X)) ((piM μ a).prod (piM μ b)) ((piM μ b).prod (piM μ a)) :=
      ⟨MeasurableEquiv.prodComm.measurable, Measure.measurePreserving_swap.map_eq⟩
    have hHat_sw := prod_degrad_integrable_and_eq (piM μ m) μ lamHat (fun y k x ↦ ρ k m x y)
      (fun k y ↦ hρ.symmA k m y) (fun k ↦
        (hmpSwap (a := m) (b := k + 1)).integrable_comp_of_integrable (hHat_int k m)) n
    have hHat_i : Integrable (fun p : (Fin n → X) × (Fin m → X) ↦
        degradGain μ lamHat (fun x' ↦ ρ (n + 1) m x' p.2) p.1 -
          degradLoss lamHat (fun x' ↦ ρ n m x' p.2) p.1) ((piM μ n).prod (piM μ m)) :=
      (hmpSwap (a := n) (b := m)).integrable_comp_of_integrable hHat_sw.1
    have hHat_e : (∫ p : (Fin n → X) × (Fin m → X), (degradGain μ lamHat
        (fun x' ↦ ρ (n + 1) m x' p.2) p.1 - degradLoss lamHat (fun x' ↦ ρ n m x' p.2) p.1)
        ∂((piM μ n).prod (piM μ m))) = D_hat n m - shiftZero (fun k ↦ D_hat k m) n := by
      have hsw (k : ℕ) : (∫ w : (Fin m → X) × (Fin (k + 1) → X), lamHat (w.2 0) *
          ρ (k + 1) m w.2 w.1 ∂((piM μ m).prod (piM μ (k + 1)))) = D_hat k m / (k + 1 : ℝ) := by
        have hi : (∫ w : (Fin m → X) × (Fin (k + 1) → X), lamHat (w.2 0) * ρ (k + 1) m w.2 w.1
            ∂((piM μ m).prod (piM μ (k + 1)))) =
            ∫ w : (Fin (k + 1) → X) × (Fin m → X), lamHat (w.1 0) * ρ (k + 1) m w.1 w.2
              ∂((piM μ (k + 1)).prod (piM μ m)) :=
          (hmpSwap (a := m) (b := k + 1)).integral_comp'
            (fun w : (Fin (k + 1) → X) × (Fin m → X) ↦ lamHat (w.1 0) * ρ (k + 1) m w.1 w.2)
        rw [hi]; dsimp [D_hat]; field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]
      rw [← (hmpSwap (a := m) (b := n)).integral_comp' (fun p : (Fin n → X) × (Fin m → X) ↦
        degradGain μ lamHat (fun x' ↦ ρ (n + 1) m x' p.2) p.1 -
          degradLoss lamHat (fun x' ↦ ρ n m x' p.2) p.1)]
      refine hHat_sw.2.trans ?_
      cases n with
      | zero => simp [shiftZero, D_hat, hsw]
      | succ k => simp [shiftZero, D_hat, hsw]; field_simp [show (k + 1 : ℝ) ≠ 0 by positivity]
    have hOI : Integrable (fun p : (Fin n → X) × (Fin m → X) ↦
        (degradGain μ lamOut (ρ n (m + 1) p.1) p.2 - degradLoss lamOut (ρ n m p.1) p.2) +
          (creatGain lamIn (ρ n (m - 1) p.1) p.2 - creatLoss μ lamIn (ρ n m p.1) p.2))
        ((piM μ n).prod (piM μ m)) := hOut.1.add hIn.1
    have hABOI : Integrable (fun p : (Fin n → X) × (Fin m → X) ↦
        (bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) p.1 p.2 -
            bimolAnnihLoss lamAB (ρ n m) p.1 p.2) +
          ((degradGain μ lamOut (ρ n (m + 1) p.1) p.2 - degradLoss lamOut (ρ n m p.1) p.2) +
            (creatGain lamIn (ρ n (m - 1) p.1) p.2 - creatLoss μ lamIn (ρ n m p.1) p.2)))
        ((piM μ n).prod (piM μ m)) := hAB.1.add hOI
    have hint_all : Integrable (fun p : (Fin n → X) × (Fin m → X) ↦
        twoSpeciesReservoirOp μ lamAB lamOut lamIn lamHat ρ n m p.1 p.2)
        ((piM μ n).prod (piM μ m)) :=
      (hABOI.add hHat_i).congr (.of_forall fun p ↦
        (twoSpeciesReservoirOp_apply μ lamAB lamOut lamIn lamHat ρ n m p.1 p.2).symm)
    rw [← integral_prod _ hint_all,
      show (fun p : (Fin n → X) × (Fin m → X) ↦
          twoSpeciesReservoirOp μ lamAB lamOut lamIn lamHat ρ n m p.1 p.2) = fun p ↦
        ((bimolAnnihGain μ lamAB (ρ (n + 1) (m + 1)) p.1 p.2 -
            bimolAnnihLoss lamAB (ρ n m) p.1 p.2) +
          ((degradGain μ lamOut (ρ n (m + 1) p.1) p.2 - degradLoss lamOut (ρ n m p.1) p.2) +
            (creatGain lamIn (ρ n (m - 1) p.1) p.2 - creatLoss μ lamIn (ρ n m p.1) p.2))) +
          (degradGain μ lamHat (fun x' ↦ ρ (n + 1) m x' p.2) p.1 -
            degradLoss lamHat (fun x' ↦ ρ n m x' p.2) p.1) from
        funext fun p ↦ twoSpeciesReservoirOp_apply μ lamAB lamOut lamIn lamHat ρ n m p.1 p.2,
      integral_add hABOI hHat_i, integral_add hAB.1 hOI, integral_add hOut.1 hIn.1,
      hAB.2, hOut.2, hIn.2, hHat_e]
  have hC_sum : Summable fun p : ℕ × ℕ ↦ C_in p.1 p.2 :=
    ((by convert hρ.hasSum using 2 with p; exact integral_prod _ (hρ.integrable p.1 p.2) :
      HasSum (fun p : ℕ × ℕ ↦ ∫ w : (Fin p.1 → X) × (Fin p.2 → X), ρ p.1 p.2 w.1 w.2
        ∂((piM μ p.1).prod (piM μ p.2))) 1).summable.mul_right _)
  simp_rw [hterm]
  simpa using ((hasSum_sub_prodShift hAB_sum).add
    ((hasSum_sub_shiftRight hOut_sum).add (hasSum_sub_shiftRight hC_sum).neg)).add
    (hasSum_sub_shiftLeft hHat_sum)

/-- Joint non-vacuity witness on `[0, 1]` satisfying every hypothesis of
`integral_twoSpeciesReservoirOp_hasSum_zero` with `interfaceRate` on `[1, 2]`. -/
theorem twoSpeciesReservoirOp_unitInterval_poisson_witness
    {mA mB : ℝ} (hmA : 0 ≤ mA) (hmB : 0 ≤ mB) (kAB kOut kIn cR : ℝ) :
    let μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    let ρ := twoSpeciesPoissonDensity mA mB (fun _ : ℝ ↦ mA) (fun _ : ℝ ↦ mB)
    let lamAB : ℝ → ℝ → ℝ := fun _ _ ↦ kAB
    let lamOut : ℝ → ℝ := fun _ ↦ kOut
    let lamIn : ℝ → ℝ := fun _ ↦ kIn
    let lamHat : ℝ → ℝ := interfaceRate volume (Set.Icc (1 : ℝ) 2) cR lamAB
    IsTwoSpeciesFockHierarchy μ ρ ∧
      (∀ n m, Integrable (fun w : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
        ρ (n + 1) (m + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0))
        ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ μ))) ∧
      (Summable fun p : ℕ × ℕ ↦ (p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) *
        ∫ w : (Fin (p.1 + 1) → ℝ) × (Fin (p.2 + 1) → ℝ),
          ρ (p.1 + 1) (p.2 + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0)
            ∂((Measure.pi fun _ : Fin (p.1 + 1) ↦ μ).prod
              (Measure.pi fun _ : Fin (p.2 + 1) ↦ μ))) ∧
      (∀ n m, Integrable (fun w : (Fin n → ℝ) × (Fin (m + 1) → ℝ) ↦
        lamOut (w.2 0) * ρ n (m + 1) w.1 w.2)
        ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ μ))) ∧
      (Summable fun p : ℕ × ℕ ↦ (p.2 + 1 : ℝ) *
        ∫ w : (Fin p.1 → ℝ) × (Fin (p.2 + 1) → ℝ), lamOut (w.2 0) * ρ p.1 (p.2 + 1) w.1 w.2
          ∂((Measure.pi fun _ : Fin p.1 ↦ μ).prod (Measure.pi fun _ : Fin (p.2 + 1) ↦ μ))) ∧
      Integrable lamIn μ ∧ (∀ n m, Integrable (fun w : (Fin (n + 1) → ℝ) × (Fin m → ℝ) ↦
        lamHat (w.1 0) * ρ (n + 1) m w.1 w.2)
        ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ))) ∧
      (Summable fun p : ℕ × ℕ ↦ (p.1 + 1 : ℝ) *
        ∫ w : (Fin (p.1 + 1) → ℝ) × (Fin p.2 → ℝ), lamHat (w.1 0) * ρ (p.1 + 1) p.2 w.1 w.2
          ∂((Measure.pi fun _ : Fin (p.1 + 1) ↦ μ).prod (Measure.pi fun _ : Fin p.2 ↦ μ))) ∧
      HasSum (fun p : ℕ × ℕ ↦ ∫ x : Fin p.1 → ℝ, ∫ y : Fin p.2 → ℝ,
        twoSpeciesReservoirOp μ lamAB lamOut lamIn lamHat ρ p.1 p.2 x y
          ∂(Measure.pi fun _ : Fin p.2 ↦ μ) ∂(Measure.pi fun _ : Fin p.1 ↦ μ)) 0 := by
  dsimp only
  set μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  set ρ := twoSpeciesPoissonDensity mA mB (fun _ : ℝ ↦ mA) (fun _ : ℝ ↦ mB)
  let lamAB : ℝ → ℝ → ℝ := fun _ _ ↦ kAB
  let lamOut : ℝ → ℝ := fun _ ↦ kOut
  let lamIn : ℝ → ℝ := fun _ ↦ kIn
  let lamHat : ℝ → ℝ := interfaceRate volume (Set.Icc (1 : ℝ) 2) cR lamAB
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have hρ := isTwoSpeciesFockHierarchy_unitInterval_poisson hmA hmB
  have hlamHat : ∀ x, lamHat x = cR * kAB := fun x ↦ by
    simp [lamHat, interfaceRate_apply, lamAB, Measure.real, Real.volume_Icc]; norm_num
  have hρ_c (n m : ℕ) (x : Fin n → ℝ) (y : Fin m → ℝ) : ρ n m x y =
      (Real.exp (-mA) * (mA ^ n / (n.factorial : ℝ))) *
        (Real.exp (-mB) * (mB ^ m / (m.factorial : ℝ))) := by
    simp [ρ, twoSpeciesPoissonDensity_apply, poissonFockDensity_apply]; ring
  have hExp : Summable fun p : ℕ × ℕ ↦
      (mA ^ p.1 / (p.1.factorial : ℝ)) * (mB ^ p.2 / (p.2.factorial : ℝ)) :=
    Summable.mul_of_nonneg (Real.summable_pow_div_factorial mA) (Real.summable_pow_div_factorial mB)
      (fun n ↦ div_nonneg (pow_nonneg hmA n) (Nat.cast_nonneg _))
      (fun m ↦ div_nonneg (pow_nonneg hmB m) (Nat.cast_nonneg _))
  have hstep (m : ℝ) (n : ℕ) : (n + 1 : ℝ) * (m ^ (n + 1) / ((n + 1).factorial : ℝ)) =
      m * (m ^ n / (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
  have hAB_i (n m : ℕ) : Integrable (fun w : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) ↦
      ρ (n + 1) (m + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0))
      ((piM μ (n + 1)).prod (piM μ (m + 1))) := by simp_rw [hρ_c, lamAB]; exact integrable_const _
  have hOut_i (n m : ℕ) : Integrable (fun w : (Fin n → ℝ) × (Fin (m + 1) → ℝ) ↦
      lamOut (w.2 0) * ρ n (m + 1) w.1 w.2) ((piM μ n).prod (piM μ (m + 1))) := by
    simp_rw [hρ_c, lamOut]; exact integrable_const _
  have hHat_i (n m : ℕ) : Integrable (fun w : (Fin (n + 1) → ℝ) × (Fin m → ℝ) ↦
      lamHat (w.1 0) * ρ (n + 1) m w.1 w.2) ((piM μ (n + 1)).prod (piM μ m)) := by
    simp_rw [hρ_c, hlamHat]; exact integrable_const _
  have hAB_s : Summable fun p : ℕ × ℕ ↦ (p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) *
      ∫ w : (Fin (p.1 + 1) → ℝ) × (Fin (p.2 + 1) → ℝ),
        ρ (p.1 + 1) (p.2 + 1) w.1 w.2 * lamAB (w.1 0) (w.2 0)
          ∂((piM μ (p.1 + 1)).prod (piM μ (p.2 + 1))) := by
    convert hExp.mul_left (kAB * mA * mB * Real.exp (-mA) * Real.exp (-mB)) using 2 with p
    simp_rw [hρ_c, lamAB, integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc (p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (Real.exp (-mA) * (mA ^ (p.1 + 1) /
        ((p.1 + 1).factorial : ℝ)) * (Real.exp (-mB) * (mB ^ (p.2 + 1) /
        ((p.2 + 1).factorial : ℝ))) * kAB)
        = kAB * Real.exp (-mA) * Real.exp (-mB) * ((p.1 + 1 : ℝ) * (mA ^ (p.1 + 1) /
            ((p.1 + 1).factorial : ℝ))) * ((p.2 + 1 : ℝ) * (mB ^ (p.2 + 1) /
            ((p.2 + 1).factorial : ℝ))) := by ring
      _ = _ := by rw [hstep, hstep]; ring
  have hOut_s : Summable fun p : ℕ × ℕ ↦ (p.2 + 1 : ℝ) *
      ∫ w : (Fin p.1 → ℝ) × (Fin (p.2 + 1) → ℝ), lamOut (w.2 0) * ρ p.1 (p.2 + 1) w.1 w.2
        ∂((piM μ p.1).prod (piM μ (p.2 + 1))) := by
    convert hExp.mul_left (kOut * mB * Real.exp (-mA) * Real.exp (-mB)) using 2 with p
    simp_rw [hρ_c, lamOut, integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc (p.2 + 1 : ℝ) * (kOut * (Real.exp (-mA) * (mA ^ p.1 / (p.1.factorial : ℝ)) *
        (Real.exp (-mB) * (mB ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ)))))
        = kOut * Real.exp (-mA) * Real.exp (-mB) * (mA ^ p.1 / (p.1.factorial : ℝ)) *
            ((p.2 + 1 : ℝ) * (mB ^ (p.2 + 1) / ((p.2 + 1).factorial : ℝ))) := by ring
      _ = _ := by rw [hstep]; ring
  have hHat_s : Summable fun p : ℕ × ℕ ↦ (p.1 + 1 : ℝ) *
      ∫ w : (Fin (p.1 + 1) → ℝ) × (Fin p.2 → ℝ), lamHat (w.1 0) * ρ (p.1 + 1) p.2 w.1 w.2
        ∂((piM μ (p.1 + 1)).prod (piM μ p.2)) := by
    convert hExp.mul_left (cR * kAB * mA * Real.exp (-mA) * Real.exp (-mB)) using 2 with p
    simp_rw [hρ_c, hlamHat, integral_const, probReal_univ, smul_eq_mul, one_mul]
    calc (p.1 + 1 : ℝ) * (cR * kAB * (Real.exp (-mA) * (mA ^ (p.1 + 1) /
        ((p.1 + 1).factorial : ℝ)) * (Real.exp (-mB) * (mB ^ p.2 / (p.2.factorial : ℝ)))))
        = cR * kAB * Real.exp (-mA) * Real.exp (-mB) * ((p.1 + 1 : ℝ) * (mA ^ (p.1 + 1) /
            ((p.1 + 1).factorial : ℝ))) * (mB ^ p.2 / (p.2.factorial : ℝ)) := by ring
      _ = _ := by rw [hstep]; ring
  exact ⟨hρ, hAB_i, hAB_s, hOut_i, hOut_s, integrable_const _, hHat_i, hHat_s,
    integral_twoSpeciesReservoirOp_hasSum_zero μ lamAB lamOut lamIn lamHat hρ
      hAB_i hAB_s hOut_i hOut_s (integrable_const _) hHat_i hHat_s⟩

end TwoSpeciesReservoirCDME

end Papers.arxiv_2404_07119
