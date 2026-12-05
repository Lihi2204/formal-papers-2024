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

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Chemical Diffusion Master Equation (CDME) and Probability Conservation

Fock-space probability hierarchy, permutation symmetry, finite product-measure Fubini API, CDME
reaction operators, probability conservation laws, and a spatial Poisson non-vacuity witness under
standard Lean axioms.

## Main declarations

- `IsSymmetricDensity`, `IsFockProbabilityHierarchy`, `isFockProbabilityHierarchy_split`
- `integral_pi_perm`, `integral_pi_finSuccAbove`, `integral_pi_finSuccAbove_swap`,
  `integral_pi_insertNth_eq_zero`, `integral_pi_twoInsert`, `integral_pi_pair_eq_zero_one`
- `degradLoss`, `degradGain`, `integral_degradGain_eq_integral_degradLoss`, `creatLoss`,
  `creatGain`, `integral_creatGain_eq_integral_creatLoss`, `bimolLoss`, `bimolGain`,
  `integral_bimolGain_eq_integral_bimolLoss`, `bimolAnnihLoss`, `bimolAnnihGain`,
  `integral_bimolAnnihGain_eq_integral_bimolAnnihLoss`, `interfaceRate`, `mutAnnihLoss`,
  `mutAnnihGain`, `integral_mutAnnihGain_eq_integral_mutAnnihLoss`, `poissonFockDensity`,
  `isFockProbabilityHierarchy_poissonFockDensity`, `isFockProbabilityHierarchy_unitInterval_poisson`

## Source correspondence

From `arXiv:2404.07119v1` (`CDME_opensystems.tex`): Section
`sec:CDME` (`eq:CDMEnormalization`, `eq:CDME_degrad`, `eq:CDME_creat`, `eq:CDMEbim`,
`eq:CDME_annihilation`) and Section `sec:reactInterface` (`eq:ratefuncAtInterface`,
`eq:CDMEresreact`). Source discrepancies: None.
-/

public section

open MeasureTheory

namespace Papers.arxiv_2404_07119

section SymmetryAndFock

variable {X : Type*}

/-- A real-valued function on `n`-particle configurations `Fin n → X` is permutation-symmetric if
it is invariant under all coordinate permutations. -/
def IsSymmetricDensity {n : ℕ} (f : (Fin n → X) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → X), f (x ∘ σ) = f x
theorem isSymmetricDensity_def {n : ℕ} (f : (Fin n → X) → ℝ) :
    IsSymmetricDensity f ↔ ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → X), f (x ∘ σ) = f x := by rfl
/-- Applying an arbitrary coordinate permutation to a symmetric density preserves its value. -/
theorem isSymmetricDensity_perm {n : ℕ} {f : (Fin n → X) → ℝ} (hf : IsSymmetricDensity f)
    (σ : Equiv.Perm (Fin n)) (x : Fin n → X) : f (x ∘ σ) = f x := hf σ x
/-- Swapping two coordinates of a symmetric density preserves its value. -/
theorem isSymmetricDensity_swap {n : ℕ} {f : (Fin n → X) → ℝ} (hf : IsSymmetricDensity f)
    (i j : Fin n) (x : Fin n → X) : f (x ∘ Equiv.swap i j) = f x := hf (Equiv.swap i j) x
/-- Every function on `0`-particle configurations is permutation-symmetric. -/
theorem isSymmetricDensity_zero (f : (Fin 0 → X) → ℝ) : IsSymmetricDensity f :=
  fun σ x ↦ by rw [Subsingleton.elim (x ∘ σ) x]
/-- Every function on `1`-particle configurations is permutation-symmetric. -/
theorem isSymmetricDensity_one (f : (Fin 1 → X) → ℝ) : IsSymmetricDensity f :=
  fun _ x ↦ by rw [show x ∘ _ = x from funext fun _ ↦ congrArg x (Subsingleton.elim _ _)]

private def insertNthZeroPerm {n : ℕ} (i : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.insertNth (α := fun _ ↦ Fin (n + 1)) 0 i i.succAbove
  invFun := Fin.insertNth (α := fun _ ↦ Fin (n + 1)) i 0 Fin.succ
  left_inv k := by cases k using Fin.cases <;> simp [Fin.insertNth_zero']
  right_inv k := by cases k using Fin.succAboveCases i <;> simp [Fin.insertNth_zero']
private def liftInsertPerm {n : ℕ} (i : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := Fin.insertNth (α := fun _ ↦ Fin (n + 1)) i i (fun j ↦ i.succAbove (τ j))
  invFun := Fin.insertNth (α := fun _ ↦ Fin (n + 1)) i i (fun j ↦ i.succAbove (τ.symm j))
  left_inv k := by cases k using Fin.succAboveCases i <;> simp
  right_inv k := by cases k using Fin.succAboveCases i <;> simp
private def pairPerm {n : ℕ} (i j : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap 0 i * Equiv.swap (1 : Fin (n + 2)) ((Equiv.swap 0 i).symm j)
private lemma pairPerm_zero {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) : pairPerm i j 0 = i := by
  have h0j : (0 : Fin (n + 2)) ≠ Equiv.swap 0 i j := fun h ↦
    hij (by simpa [Equiv.swap_apply_left] using congrArg (Equiv.swap 0 i) h)
  simp [pairPerm, Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one h0j]
private lemma pairPerm_one {n : ℕ} (i j : Fin (n + 2)) : pairPerm i j 1 = j := by simp [pairPerm]

/-- Inserting `y` at any index `i` of a symmetric density agrees with inserting `y` at `0`. -/
theorem isSymmetricDensity_insertNth_eq_zero {n : ℕ} {f : (Fin (n + 1) → X) → ℝ}
    (hf : IsSymmetricDensity f) (i : Fin (n + 1)) (y : X) (x' : Fin n → X) :
    f (i.insertNth y x') = f (Fin.insertNth 0 y x') := by
  rw [← show i.insertNth y x' ∘ insertNthZeroPerm i = Fin.insertNth 0 y x' from by
    ext k; cases k using Fin.cases <;> simp [insertNthZeroPerm, Fin.insertNth_zero'], hf]
/-- Fixing one inserted coordinate of a symmetric density yields a symmetric density in `x'`. -/
theorem isSymmetricDensity_insertNth {n : ℕ} {f : (Fin (n + 1) → X) → ℝ}
    (hf : IsSymmetricDensity f) (i : Fin (n + 1)) (y : X) :
    IsSymmetricDensity (fun x' : Fin n → X ↦ f (i.insertNth y x')) := fun τ x' ↦ by
  dsimp only; rw [← show i.insertNth y x' ∘ liftInsertPerm i τ = i.insertNth y (x' ∘ τ) from by
    ext k; cases k using Fin.succAboveCases i <;> simp [liftInsertPerm], hf]

section
variable [MeasurableSpace X]

/-- A Fock-space probability hierarchy on `(X, μ)` is a family of nonnegative, symmetric,
product-integrable `n`-particle densities whose total integrals sum to `1`. -/
def IsFockProbabilityHierarchy (μ : Measure X) (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) : Prop :=
  (∀ n x, 0 ≤ ρ n x) ∧ (∀ n, IsSymmetricDensity (ρ n)) ∧
    (∀ n, Integrable (ρ n) (Measure.pi fun _ : Fin n ↦ μ)) ∧
    HasSum (fun n : ℕ ↦ ∫ x : Fin n → X, ρ n x ∂(Measure.pi fun _ : Fin n ↦ μ)) 1
theorem isFockProbabilityHierarchy_iff (μ : Measure X) (ρ : ∀ n : ℕ, (Fin n → X) → ℝ) :
    IsFockProbabilityHierarchy μ ρ ↔ (∀ n x, 0 ≤ ρ n x) ∧ (∀ n, IsSymmetricDensity (ρ n)) ∧
      (∀ n, Integrable (ρ n) (Measure.pi fun _ : Fin n ↦ μ)) ∧
      HasSum (fun n : ℕ ↦ ∫ x : Fin n → X, ρ n x ∂(Measure.pi fun _ : Fin n ↦ μ)) 1 := by rfl
/-- Integrating over the empty product `Fin 0 → X` evaluates at the unique empty tuple. -/
theorem integral_pi_finZero (μ : Measure X) (f : (Fin 0 → X) → ℝ) :
    ∫ x : Fin 0 → X, f x ∂(Measure.pi fun _ : Fin 0 ↦ μ) = f (fun i ↦ i.elim0) := by
  rw [show f = fun _ ↦ f (fun i ↦ i.elim0) from funext fun x ↦ congrArg f (Subsingleton.elim x _),
    integral_const, Measure.pi_of_empty]; simp
section
variable {μ : Measure X} {ρ : ∀ n : ℕ, (Fin n → X) → ℝ}
theorem IsFockProbabilityHierarchy.mk (h0 : ∀ n x, 0 ≤ ρ n x)
    (hs : ∀ n, IsSymmetricDensity (ρ n)) (hi : ∀ n, Integrable (ρ n) (Measure.pi fun _ : Fin n ↦ μ))
    (h1 : HasSum (fun n : ℕ ↦ ∫ x : Fin n → X, ρ n x ∂(Measure.pi fun _ : Fin n ↦ μ)) 1) :
    IsFockProbabilityHierarchy μ ρ := ⟨h0, hs, hi, h1⟩
theorem IsFockProbabilityHierarchy.nonneg (hρ : IsFockProbabilityHierarchy μ ρ)
    (n : ℕ) (x : Fin n → X) : 0 ≤ ρ n x := hρ.1 n x
theorem IsFockProbabilityHierarchy.symm (hρ : IsFockProbabilityHierarchy μ ρ) (n : ℕ) :
    IsSymmetricDensity (ρ n) := hρ.2.1 n
theorem IsFockProbabilityHierarchy.integrable (hρ : IsFockProbabilityHierarchy μ ρ) (n : ℕ) :
    Integrable (ρ n) (Measure.pi fun _ : Fin n ↦ μ) := hρ.2.2.1 n
theorem IsFockProbabilityHierarchy.hasSum (hρ : IsFockProbabilityHierarchy μ ρ) :
    HasSum (fun n : ℕ ↦ ∫ x : Fin n → X, ρ n x ∂(Measure.pi fun _ : Fin n ↦ μ)) 1 := hρ.2.2.2
/-- Splitting the vacuum term (`n = 0`) gives `ρ 0 (fun i ↦ i.elim0) + ∑' n, ∫ ρ (n + 1) = 1`. -/
theorem isFockProbabilityHierarchy_split (hρ : IsFockProbabilityHierarchy μ ρ) :
    ρ 0 (fun i ↦ i.elim0) + ∑' n : ℕ,
      ∫ x : Fin (n + 1) → X, ρ (n + 1) x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) = 1 := by
  have hs := hρ.hasSum; rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, integral_pi_finZero]
end
end

end SymmetryAndFock

section ProductFubiniAPI

private def permMeasEquiv (X : Type*) [MeasurableSpace X] {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → X) ≃ᵐ (Fin n → X) := (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ X) σ).symm
private lemma measurePreserving_permMeasEquiv {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) : MeasurePreserving (permMeasEquiv X σ)
      (Measure.pi fun _ : Fin n ↦ μ) (Measure.pi fun _ : Fin n ↦ μ) :=
  (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ).symm
private def twoInsertMeasEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    (X × X) × (Fin n → X) ≃ᵐ (Fin (n + 2) → X) :=
  (MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (.refl X)
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) 0).symm)).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) ↦ X) 0).symm
private lemma measurePreserving_twoInsert {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (n : ℕ) : MeasurePreserving (twoInsertMeasEquiv X n)
      ((μ.prod μ).prod (Measure.pi fun _ : Fin n ↦ μ)) (Measure.pi fun _ : Fin (n + 2) ↦ μ) :=
  ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) ↦ μ) 0).symm).comp
    (((MeasurePreserving.id μ).prod (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ μ) 0).symm).comp (measurePreserving_prodAssoc μ μ _))
private lemma comp_pairPerm_mul {X : Type*} {n : ℕ} {h : X → X → ℝ} {f : (Fin (n + 2) → X) → ℝ}
    (hf : IsSymmetricDensity f) {i j : Fin (n + 2)} (hij : i ≠ j) (z : Fin (n + 2) → X) :
    h ((z ∘ pairPerm i j) 0) ((z ∘ pairPerm i j) 1) * f (z ∘ pairPerm i j) =
      h (z i) (z j) * f z := by
  rw [Function.comp_apply, Function.comp_apply, pairPerm_zero hij, pairPerm_one, hf]

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Integrability against a finite product measure is invariant under permutations. -/
theorem integrable_pi_perm [SigmaFinite μ] {n : ℕ} (σ : Equiv.Perm (Fin n))
    {f : (Fin n → X) → ℝ} (hf : Integrable f (Measure.pi fun _ : Fin n ↦ μ)) :
    Integrable (fun x : Fin n → X ↦ f (x ∘ σ)) (Measure.pi fun _ : Fin n ↦ μ) :=
  (measurePreserving_permMeasEquiv μ σ).integrable_comp_of_integrable hf
/-- Integrating a function over a product measure is invariant under coordinate permutations. -/
theorem integral_pi_perm [SigmaFinite μ] {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : (Fin n → X) → ℝ) :
    ∫ x : Fin n → X, f (x ∘ σ) ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ x : Fin n → X, f x ∂(Measure.pi fun _ : Fin n ↦ μ) :=
  (measurePreserving_permMeasEquiv μ σ).integral_comp' f
/-- Integrability on `Fin (n + 1) → X` transfers equivalently along `Fin.insertNth i`. -/
theorem integrable_pi_finSuccAbove_iff [SigmaFinite μ] {n : ℕ} (i : Fin (n + 1))
    (f : (Fin (n + 1) → X) → ℝ) : Integrable f (Measure.pi fun _ : Fin (n + 1) ↦ μ) ↔
      Integrable (fun p : X × (Fin n → X) ↦ f (i.insertNth p.1 p.2))
        (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i).symm
  simpa only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply] using
    (h.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _) (g := f)).symm
/-- Integrability on `Fin (n + 1) → X` transfers to the product via `Fin.insertNth i`. -/
theorem integrable_pi_finSuccAbove [SigmaFinite μ] {n : ℕ} (i : Fin (n + 1))
    {f : (Fin (n + 1) → X) → ℝ} (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    Integrable (fun p : X × (Fin n → X) ↦ f (i.insertNth p.1 p.2))
      (μ.prod (Measure.pi fun _ : Fin n ↦ μ)) := (integrable_pi_finSuccAbove_iff μ i f).1 hf
/-- Fubini disintegration at coordinate `i` with `y` outer and the remaining `n` inner. -/
theorem integral_pi_finSuccAbove [SigmaFinite μ] {n : ℕ} (i : Fin (n + 1))
    {f : (Fin (n + 1) → X) → ℝ} (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∫ x : Fin (n + 1) → X, f x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫ y, ∫ x' : Fin n → X, f (i.insertNth y x') ∂(Measure.pi fun _ : Fin n ↦ μ) ∂μ := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i).symm).integral_comp' f,
    integral_prod _] <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, integrable_pi_finSuccAbove μ i hf]
/-- Swapped Fubini disintegration at coordinate `i` with `n` coordinates outer and `y` inner. -/
theorem integral_pi_finSuccAbove_swap [SigmaFinite μ] {n : ℕ} (i : Fin (n + 1))
    {f : (Fin (n + 1) → X) → ℝ} (hf : Integrable f (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∫ x : Fin (n + 1) → X, f x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫ x' : Fin n → X, ∫ y, f (i.insertNth y x') ∂μ ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) i).symm).integral_comp' f,
    integral_prod_symm _] <;> simp [MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, integrable_pi_finSuccAbove μ i hf]
/-- For symmetric `f`, integrating out `n` coords after `insertNth i` equals `insertNth 0`. -/
theorem integral_pi_insertNth_eq_zero {n : ℕ} {f : (Fin (n + 1) → X) → ℝ}
    (hf : IsSymmetricDensity f) (i : Fin (n + 1)) (y : X) :
    ∫ x' : Fin n → X, f (i.insertNth y x') ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ x' : Fin n → X, f (Fin.insertNth 0 y x') ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  simp_rw [isSymmetricDensity_insertNth_eq_zero hf i y]
/-- For a symmetric density `f`, `g (z i) * f z` has the same product integral for every `i`. -/
theorem integral_pi_mul_eq_zero [SigmaFinite μ] {n : ℕ} {g : X → ℝ} {f : (Fin (n + 1) → X) → ℝ}
    (hf : IsSymmetricDensity f) (i : Fin (n + 1)) :
    ∫ z : Fin (n + 1) → X, g (z i) * f z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫ z : Fin (n + 1) → X, g (z 0) * f z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  have hσ : (insertNthZeroPerm i).symm i = 0 :=
    (Equiv.symm_apply_eq _).2 (by simp [insertNthZeroPerm])
  rw [← integral_pi_perm μ (insertNthZeroPerm i).symm (fun z ↦ g (z i) * f z)]
  exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; rw [Function.comp_apply, hσ, hf])
/-- Symmetry transfers product integrability of `g (z 0) * f z` to `g (z i) * f z`. -/
theorem integrable_pi_mul_of_zero [SigmaFinite μ] {n : ℕ} {g : X → ℝ} {f : (Fin (n + 1) → X) → ℝ}
    (hf : IsSymmetricDensity f)
    (hint : Integrable (fun z ↦ g (z 0) * f z) (Measure.pi fun _ : Fin (n + 1) ↦ μ))
    (i : Fin (n + 1)) :
    Integrable (fun z ↦ g (z i) * f z) (Measure.pi fun _ : Fin (n + 1) ↦ μ) :=
  (integrable_pi_perm μ (insertNthZeroPerm i) hint).congr (.of_forall fun z ↦ by
    have hσ : insertNthZeroPerm i 0 = i := by simp [insertNthZeroPerm]
    dsimp only; rw [Function.comp_apply, hσ, hf])
/-- Two-coordinate Fubini disintegration on `Fin (n + 2) → X` with `(z₁, z₂)` inner. -/
theorem integral_pi_twoInsert [SigmaFinite μ] {n : ℕ} {f : (Fin (n + 2) → X) → ℝ}
    (hf : Integrable f (Measure.pi fun _ : Fin (n + 2) ↦ μ)) :
    ∫ z : Fin (n + 2) → X, f z ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) =
      ∫ x : Fin n → X, ∫ z₁, ∫ z₂, f (Fin.insertNth 0 z₁ (Fin.insertNth 0 z₂ x)) ∂μ ∂μ
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have hmp := measurePreserving_twoInsert μ n
  have hint : Integrable (fun p ↦ f (twoInsertMeasEquiv X n p))
      ((μ.prod μ).prod (Measure.pi fun _ : Fin n ↦ μ)) := hmp.integrable_comp_of_integrable hf
  rw [← hmp.integral_comp' f, integral_prod_symm _ hint]
  exact integral_congr_ae (hint.prod_left_ae.mono fun x hx ↦ integral_prod _ hx)
/-- For symmetric `f` and `i ≠ j`, `h (z i) (z j) * f z` integrates like `h (z 0) (z 1) * f z`. -/
theorem integral_pi_pair_eq_zero_one [SigmaFinite μ] {n : ℕ} {h : X → X → ℝ}
    {f : (Fin (n + 2) → X) → ℝ} (hf : IsSymmetricDensity f) {i j : Fin (n + 2)} (hij : i ≠ j) :
    ∫ z : Fin (n + 2) → X, h (z i) (z j) * f z ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) =
      ∫ z : Fin (n + 2) → X, h (z 0) (z 1) * f z ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) := by
  rw [← integral_pi_perm μ (pairPerm i j) (fun z ↦ h (z 0) (z 1) * f z)]
  exact integral_congr_ae (.of_forall fun z ↦ (comp_pairPerm_mul hf hij z).symm)
/-- Symmetry transfers integrability of `h (z 0) (z 1) * f z` to `h (z i) (z j) * f z`. -/
theorem integrable_pi_pair_of_zero_one [SigmaFinite μ] {n : ℕ} {h : X → X → ℝ}
    {f : (Fin (n + 2) → X) → ℝ} (hf : IsSymmetricDensity f)
    (hint : Integrable (fun z ↦ h (z 0) (z 1) * f z) (Measure.pi fun _ : Fin (n + 2) ↦ μ))
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    Integrable (fun z ↦ h (z i) (z j) * f z) (Measure.pi fun _ : Fin (n + 2) ↦ μ) :=
  (integrable_pi_perm μ (pairPerm i j) hint).congr (.of_forall fun z ↦ comp_pairPerm_mul hf hij z)
/-- Pair-symmetry disintegration of `h (z i) (z j) * f z` (`i < j`) to nested two-insert form. -/
theorem integral_pi_pair_lt_eq_twoInsert [SigmaFinite μ] {n : ℕ} {h : X → X → ℝ}
    {f : (Fin (n + 2) → X) → ℝ} (hf : IsSymmetricDensity f)
    (hint : Integrable (fun z ↦ h (z 0) (z 1) * f z) (Measure.pi fun _ : Fin (n + 2) ↦ μ))
    {i j : Fin (n + 2)} (hij : i < j) :
    ∫ z : Fin (n + 2) → X, h (z i) (z j) * f z ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) =
      ∫ x : Fin n → X, ∫ z₁, ∫ z₂, h z₁ z₂ * f (Fin.insertNth 0 z₁ (Fin.insertNth 0 z₂ x)) ∂μ ∂μ
          ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  rw [integral_pi_pair_eq_zero_one μ hf hij.ne, integral_pi_twoInsert μ hint]
  simp [Fin.insertNth_zero']
end

/-- For a symmetric kernel `h`, summing over `i ≠ j` is twice the sum over `i < j`. -/
theorem sum_fin_pair_ne_eq_two_mul_lt {X : Type*} {n : ℕ} {h : X → X → ℝ}
    (hh : ∀ a b, h a b = h b a) (x : Fin n → X) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then h (x i) (x j) else 0) =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then h (x i) (x j) else 0 := by
  simp_rw [show ∀ i j : Fin n, (if i ≠ j then h (x i) (x j) else 0) = (if i < j then h (x i) (x j)
    else 0) + (if j < i then h (x i) (x j) else 0) from fun i j ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt <;> simp [*, lt_asymm, ne_of_lt, ne_of_gt],
    Finset.sum_add_distrib, two_mul]; congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    split_ifs with hlt <;> [exact hh (x j) (x i); rfl]

end ProductFubiniAPI

section ReactionOperators

variable {X : Type*}

/-- Loss operator for unimolecular degradation `A → ∅` on the `n`-particle sector. -/
def degradLoss (lamD : X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ) (x : Fin n → X) : ℝ :=
  (∑ i : Fin n, lamD (x i)) * f x
theorem degradLoss_def (lamD : X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ) :
    degradLoss lamD f = fun x ↦ (∑ i : Fin n, lamD (x i)) * f x := by rfl
@[simp, grind =] theorem degradLoss_apply (lamD : X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ)
    (x : Fin n → X) : degradLoss lamD f x = (∑ i : Fin n, lamD (x i)) * f x := by rfl
/-- At zero particles, the degradation loss operator vanishes. -/
theorem degradLoss_zero (lamD : X → ℝ) (f : (Fin 0 → X) → ℝ) (x : Fin 0 → X) :
    degradLoss lamD f x = 0 := by simp

section
variable [MeasurableSpace X] (μ : Measure X)

/-- Gain operator for unimolecular degradation `A → ∅` entering `n` from `n + 1`. -/
noncomputable def degradGain (lamD : X → ℝ) {n : ℕ} (f : (Fin (n + 1) → X) → ℝ) (x : Fin n → X) :
    ℝ := (n + 1 : ℝ) * ∫ y, lamD y * f (Fin.insertNth (Fin.last n) y x) ∂μ
theorem degradGain_def (lamD : X → ℝ) {n : ℕ} (f : (Fin (n + 1) → X) → ℝ) : degradGain μ lamD f =
    fun x ↦ (n + 1 : ℝ) * ∫ y, lamD y * f (Fin.insertNth (Fin.last n) y x) ∂μ := by rfl
@[simp, grind =] theorem degradGain_apply (lamD : X → ℝ) {n : ℕ} (f : (Fin (n + 1) → X) → ℝ)
    (x : Fin n → X) : degradGain μ lamD f x =
      (n + 1 : ℝ) * ∫ y, lamD y * f (Fin.insertNth (Fin.last n) y x) ∂μ := by rfl
/-- For symmetric `f`, `degradGain` can equivalently insert the integrated coordinate at `0`. -/
theorem degradGain_eq_insertNth_zero (lamD : X → ℝ) {n : ℕ} {f : (Fin (n + 1) → X) → ℝ}
    (hf : IsSymmetricDensity f) (x : Fin n → X) :
    degradGain μ lamD f x = (n + 1 : ℝ) * ∫ y, lamD y * f (Fin.insertNth 0 y x) ∂μ := by
  simp only [degradGain_apply]; congr 2; ext y; rw [isSymmetricDensity_insertNth_eq_zero hf]
/-- Probability conservation for `A → ∅`: integrated gain into `n` equals loss out of `n + 1`. -/
theorem integral_degradGain_eq_integral_degradLoss [SigmaFinite μ] {lamD : X → ℝ} {n : ℕ}
    {f : (Fin (n + 1) → X) → ℝ} (hf : IsSymmetricDensity f)
    (hint : Integrable (fun z ↦ lamD (z 0) * f z) (Measure.pi fun _ : Fin (n + 1) ↦ μ)) :
    ∫ x : Fin n → X, degradGain μ lamD f x ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ z : Fin (n + 1) → X, degradLoss lamD f z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  calc ∫ x : Fin n → X, degradGain μ lamD f x ∂(Measure.pi fun _ : Fin n ↦ μ)
      = (n + 1 : ℝ) * ∫ z : Fin (n + 1) → X, lamD (z 0) * f z ∂(Measure.pi fun _ ↦ μ) := by
        simp_rw [degradGain_apply, integral_const_mul, ← integral_pi_mul_eq_zero μ hf (Fin.last n)]
        congr 1; rw [integral_pi_finSuccAbove_swap μ (Fin.last n)
          (integrable_pi_mul_of_zero μ hf hint (Fin.last n))]; simp
    _ = ∫ z : Fin (n + 1) → X, degradLoss lamD f z ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
        simp_rw [degradLoss_apply, Finset.sum_mul]
        rw [integral_finsetSum _ fun i _ ↦ integrable_pi_mul_of_zero μ hf hint i]
        simp [fun i ↦ integral_pi_mul_eq_zero μ (g := lamD) hf i]

/-- Loss operator for spontaneous creation `∅ → A` on the `n`-particle sector. -/
noncomputable def creatLoss (lamC : X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ) (x : Fin n → X) : ℝ :=
  f x * ∫ z, lamC z ∂μ
theorem creatLoss_def (lamC : X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ) :
    creatLoss μ lamC f = fun x ↦ f x * ∫ z, lamC z ∂μ := by rfl
@[simp, grind =] theorem creatLoss_apply (lamC : X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ)
    (x : Fin n → X) : creatLoss μ lamC f x = f x * ∫ z, lamC z ∂μ := by rfl
end

/-- Gain operator for spontaneous creation `∅ → A` into `n` (vanishing at `n = 0`). -/
noncomputable def creatGain (lamC : X → ℝ) :
    ∀ {n : ℕ}, ((Fin (n - 1) → X) → ℝ) → (Fin n → X) → ℝ
  | 0, _, _ => 0
  | n + 1, f, x => ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), f (x ∘ i.succAbove) * lamC (x i)
@[simp, grind =] theorem creatGain_zero (lamC : X → ℝ) (f : (Fin (0 - 1) → X) → ℝ)
    (x : Fin 0 → X) : creatGain lamC f x = 0 := by rfl
theorem creatGain_def_succ (lamC : X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ) :
    creatGain (n := n + 1) lamC f =
      fun x ↦ ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), f (x ∘ i.succAbove) * lamC (x i) := by rfl
@[simp, grind =] theorem creatGain_succ (lamC : X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ)
    (x : Fin (n + 1) → X) : creatGain (n := n + 1) lamC f x =
      ((n + 1 : ℝ)⁻¹) * ∑ i : Fin (n + 1), f (x ∘ i.succAbove) * lamC (x i) := by rfl

/-- Probability conservation for `∅ → A`: integrated gain into `n + 1` equals loss out of `n`. -/
theorem integral_creatGain_eq_integral_creatLoss [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {lamC : X → ℝ} {n : ℕ} {f : (Fin n → X) → ℝ} (hLam : Integrable lamC μ)
    (hf : Integrable f (Measure.pi fun _ : Fin n ↦ μ)) :
    ∫ x : Fin (n + 1) → X, creatGain lamC f x ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) =
      ∫ y : Fin n → X, creatLoss μ lamC f y ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  have hterm (i : Fin (n + 1)) := (integrable_pi_finSuccAbove_iff μ i
    (fun x : Fin (n + 1) → X ↦ f (x ∘ i.succAbove) * lamC (x i))).2
    ((hLam.mul_prod hf).congr (.of_forall fun p ↦ by simp [mul_comm]))
  have heval (i : Fin (n + 1)) : (∫ x : Fin (n + 1) → X,
      f (x ∘ i.succAbove) * lamC (x i) ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ)) =
      (∫ z, lamC z ∂μ) * ∫ y : Fin n → X, f y ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    rw [integral_pi_finSuccAbove μ i (hterm i)]
    simp_rw [Fin.insertNth_comp_succAbove, Fin.insertNth_apply_same, mul_comm _ (lamC _),
      integral_const_mul, integral_mul_const]
  simp_rw [creatGain_succ, integral_const_mul, creatLoss_apply, integral_mul_const]
  rw [integral_finsetSum _ fun i _ ↦ hterm i]
  simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [show (n + 1 : ℝ) ≠ 0 by positivity]; push_cast; ring

end ReactionOperators

private lemma integral_triple_prod {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] {μA : Measure A} {μB : Measure B} {μC : Measure C}
    [SFinite μA] [SFinite μB] [SFinite μC] {K : A × (B × C) → ℝ}
    (hK : Integrable K (μA.prod (μB.prod μC))) :
    (∫ a, ∫ b, ∫ c, K (a, (b, c)) ∂μC ∂μB ∂μA) = ∫ p, K p ∂(μA.prod (μB.prod μC)) := by
  rw [integral_prod _ hK]
  exact integral_congr_ae (hK.prod_right_ae.mono fun _ ha ↦ (integral_prod _ ha).symm)
private lemma integral_double_fin_sum {A : Type*} [MeasurableSpace A] {μA : Measure A}
    {a b : ℕ} {K : Fin a → Fin b → A → ℝ} {I₀ : ℝ}
    (hK : ∀ i j, Integrable (K i j) μA ∧ ∫ p, K i j p ∂μA = I₀) :
    Integrable (fun p ↦ ∑ i, ∑ j, K i j p) μA ∧
      ∫ p, (∑ i, ∑ j, K i j p) ∂μA = ((a : ℝ) * (b : ℝ)) * I₀ := by
  refine ⟨integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hK i j).1, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hK i j).1]
  simp_rw [integral_finsetSum _ fun j _ ↦ (hK _ j).1, fun i j ↦ (hK i j).2]; simp [mul_assoc]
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

section BimolAndInterface

variable {X : Type*}

section
variable [MeasurableSpace X] (μ : Measure X)

/-- Loss operator for the bimolecular reaction `A + B → C`. -/
noncomputable def bimolLoss (lamB : X → X → X → ℝ) {n m l : ℕ}
    (f : (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) (x : Fin n → X) (y : Fin m → X)
    (z : Fin l → X) : ℝ := ∑ i : Fin n, ∑ j : Fin m, f x y z * ∫ z', lamB z' (x i) (y j) ∂μ
theorem bimolLoss_def (lamB : X → X → X → ℝ) {n m l : ℕ}
    (f : (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) : bimolLoss μ lamB f =
      fun x y z ↦ ∑ i : Fin n, ∑ j : Fin m, f x y z * ∫ z', lamB z' (x i) (y j) ∂μ := by rfl
@[simp, grind =] theorem bimolLoss_apply (lamB : X → X → X → ℝ) {n m l : ℕ}
    (f : (Fin n → X) → (Fin m → X) → (Fin l → X) → ℝ) (x : Fin n → X) (y : Fin m → X)
    (z : Fin l → X) : bimolLoss μ lamB f x y z =
      ∑ i : Fin n, ∑ j : Fin m, f x y z * ∫ z', lamB z' (x i) (y j) ∂μ := by rfl

/-- Gain operator for `A + B → C` entering `(n, m, l + 1)` from `(n + 1, m + 1, l)`. -/
noncomputable def bimolGain (lamB : X → X → X → ℝ) {n m l : ℕ}
    (f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → (Fin l → X) → ℝ) (x : Fin n → X)
    (y : Fin m → X) (z : Fin (l + 1) → X) : ℝ :=
  ((n + 1 : ℝ) * (m + 1 : ℝ) / (l + 1 : ℝ)) * ∑ k : Fin (l + 1), ∫ x', ∫ y',
    f (Fin.insertNth (Fin.last n) x' x) (Fin.insertNth (Fin.last m) y' y) (z ∘ k.succAbove) *
      lamB (z k) x' y' ∂μ ∂μ
theorem bimolGain_def (lamB : X → X → X → ℝ) {n m l : ℕ}
    (f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → (Fin l → X) → ℝ) :
    bimolGain μ lamB f = fun x y z ↦ ((n + 1 : ℝ) * (m + 1 : ℝ) / (l + 1 : ℝ)) *
      ∑ k : Fin (l + 1), ∫ x', ∫ y', f (Fin.insertNth (Fin.last n) x' x)
        (Fin.insertNth (Fin.last m) y' y) (z ∘ k.succAbove) * lamB (z k) x' y' ∂μ ∂μ := by rfl
@[simp, grind =] theorem bimolGain_apply (lamB : X → X → X → ℝ) {n m l : ℕ}
    (f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → (Fin l → X) → ℝ) (x : Fin n → X)
    (y : Fin m → X) (z : Fin (l + 1) → X) :
    bimolGain μ lamB f x y z = ((n + 1 : ℝ) * (m + 1 : ℝ) / (l + 1 : ℝ)) *
      ∑ k : Fin (l + 1), ∫ x', ∫ y', f (Fin.insertNth (Fin.last n) x' x)
        (Fin.insertNth (Fin.last m) y' y) (z ∘ k.succAbove) * lamB (z k) x' y' ∂μ ∂μ := by rfl
end

section
variable [MeasurableSpace X]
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
private def insertTwoEquiv (n m : ℕ) :
    ((Fin n → X) × (Fin m → X)) × (X × X) ≃ᵐ (Fin (n + 1) → X) × (Fin (m + 1) → X) :=
  (prodSwap23 (Fin n → X) (Fin m → X) X X).trans (prodCongr
    (piFinSuccAbove (fun _ : Fin (n + 1) ↦ X) (Fin.last n)).symm
    (piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm)
private lemma measurePreserving_insertTwoEquiv (μ : Measure X) [SigmaFinite μ] (n m : ℕ) :
    MeasurePreserving (insertTwoEquiv (X := X) n m)
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin m ↦ μ)).prod (μ.prod μ))
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ μ)) :=
  ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ μ) (Fin.last n)).symm.prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm).comp
    (measurePreserving_prodSwap23 _ _ μ μ)
private lemma insertTwoEquiv_apply (n m : ℕ) (p : (Fin n → X) × (Fin m → X)) (q : X × X) :
    insertTwoEquiv (X := X) n m (p, q) =
      (Fin.insertNth (Fin.last n) q.1 p.1, Fin.insertNth (Fin.last m) q.2 p.2) := rfl
private def bimolGainEquiv (n m l : ℕ) (k : Fin (l + 1)) :
    ((Fin n → X) × ((Fin m → X) × (Fin (l + 1) → X))) × (X × X) ≃ᵐ
      (Fin (n + 1) → X) × ((Fin (m + 1) → X) × ((Fin l → X) × X)) :=
  (((prodCongr prodAssoc.symm (.refl _)).trans (prodAssoc.trans ((prodCongr (.refl _)
    prodComm).trans prodAssoc.symm))).trans (prodCongr (insertTwoEquiv n m)
      ((piFinSuccAbove _ k).trans prodComm))).trans prodAssoc
private lemma bimolGainEquiv_apply (n m l : ℕ) (k : Fin (l + 1))
    (p : (Fin n → X) × ((Fin m → X) × (Fin (l + 1) → X))) (q : X × X) :
    bimolGainEquiv (X := X) n m l k (p, q) = (Fin.insertNth (Fin.last n) q.1 p.1,
      (Fin.insertNth (Fin.last m) q.2 p.2.1, (p.2.2 ∘ k.succAbove, p.2.2 k))) := rfl
private lemma measurePreserving_bimolGainEquiv (μ : Measure X) [SigmaFinite μ]
    (n m l : ℕ) (k : Fin (l + 1)) :
    let π := fun d : ℕ ↦ Measure.pi (fun _ : Fin d ↦ μ)
    MeasurePreserving (bimolGainEquiv (X := X) n m l k)
      (((π n).prod ((π m).prod (π (l + 1)))).prod (μ.prod μ))
      ((π (n + 1)).prod ((π (m + 1)).prod ((π l).prod μ))) :=
  (measurePreserving_prodAssoc _ _ _).comp (((measurePreserving_insertTwoEquiv μ n m).prod
    ((Measure.measurePreserving_swap).comp (measurePreserving_piFinSuccAbove _ k))).comp
    ((measurePreserving_prodAssoc _ _ _).symm.comp (((MeasurePreserving.id _).prod
      Measure.measurePreserving_swap).comp ((measurePreserving_prodAssoc _ _ _).comp
        ((measurePreserving_prodAssoc _ _ _).symm.prod (.id _))))))
end

/-- Probability conservation for `A + B → C`: integrated gain equals integrated loss. -/
theorem integral_bimolGain_eq_integral_bimolLoss [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {lamB : X → X → X → ℝ} {n m l : ℕ}
    {f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → (Fin l → X) → ℝ}
    (hx : ∀ y z, IsSymmetricDensity (fun x ↦ f x y z))
    (hy : ∀ x z, IsSymmetricDensity (fun y ↦ f x y z))
    (hint : Integrable (fun w : (Fin (n + 1) → X) × ((Fin (m + 1) → X) × ((Fin l → X) × X)) ↦
        f w.1 w.2.1 w.2.2.1 * lamB w.2.2.2 (w.1 0) (w.2.1 0))
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod
        ((Measure.pi fun _ : Fin (m + 1) ↦ μ).prod ((Measure.pi fun _ : Fin l ↦ μ).prod μ)))) :
    (∫ x : Fin n → X, ∫ y : Fin m → X, ∫ z : Fin (l + 1) → X,
        bimolGain μ lamB f x y z ∂(Measure.pi fun _ : Fin (l + 1) ↦ μ)
        ∂(Measure.pi fun _ : Fin m ↦ μ) ∂(Measure.pi fun _ : Fin n ↦ μ)) =
      ∫ x : Fin (n + 1) → X, ∫ y : Fin (m + 1) → X, ∫ z : Fin l → X,
          bimolLoss μ lamB f x y z ∂(Measure.pi fun _ : Fin l ↦ μ)
          ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ) ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  let π := fun d : ℕ ↦ Measure.pi (fun _ : Fin d ↦ μ)
  let μProd := (π (n + 1)).prod ((π (m + 1)).prod ((π l).prod μ))
  let F : Fin (n + 1) → Fin (m + 1) →
      (Fin (n + 1) → X) × ((Fin (m + 1) → X) × ((Fin l → X) × X)) → ℝ :=
    fun i j w ↦ f w.1 w.2.1 w.2.2.1 * lamB w.2.2.2 (w.1 i) (w.2.1 j)
  let I₀ : ℝ := ∫ w, F 0 0 w ∂μProd
  have hF_perm : ∀ i j, Integrable (F i j) μProd ∧ ∫ w, F i j w ∂μProd = I₀ := fun i j ↦ by
    let eP := (permMeasEquiv X (insertNthZeroPerm i)).prodCongr
      ((permMeasEquiv X (insertNthZeroPerm j)).prodCongr (.refl ((Fin l → X) × X)))
    have hmp : MeasurePreserving eP μProd μProd := (measurePreserving_permMeasEquiv μ _).prod
      ((measurePreserving_permMeasEquiv μ _).prod (.id _))
    have hpull : F i j = fun w ↦ F 0 0 (eP w) := by
      ext ⟨u, v, w', z'⟩
      have h1 := hx (v ∘ insertNthZeroPerm j) w' (insertNthZeroPerm i) u
      have h2 := hy u w' (insertNthZeroPerm j) v; dsimp only at h1 h2
      change f u v w' * lamB z' (u i) (v j) = f (u ∘ insertNthZeroPerm i)
        (v ∘ insertNthZeroPerm j) w' *
        lamB z' (u (insertNthZeroPerm i 0)) (v (insertNthZeroPerm j 0))
      rw [h1, h2]; simp [insertNthZeroPerm]
    exact ⟨hpull ▸ hmp.integrable_comp_of_integrable hint, by rw [hpull, hmp.integral_comp']⟩
  let G : Fin (n + 1) → Fin (m + 1) → (Fin (n + 1) → X) × ((Fin (m + 1) → X) × (Fin l → X)) → ℝ :=
    fun i j p ↦ f p.1 p.2.1 p.2.2 * ∫ z', lamB z' (p.1 i) (p.2.1 j) ∂μ
  have hG : ∀ i j, Integrable (G i j) ((π (n + 1)).prod ((π (m + 1)).prod (π l))) ∧
      ∫ p, G i j p ∂((π (n + 1)).prod ((π (m + 1)).prod (π l))) = I₀ := fun i j ↦ by
    let eA : (((Fin (n + 1) → X) × ((Fin (m + 1) → X) × (Fin l → X))) × X) ≃ᵐ
        ((Fin (n + 1) → X) × ((Fin (m + 1) → X) × ((Fin l → X) × X))) :=
      MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (.refl _)
        MeasurableEquiv.prodAssoc)
    have hmpA : MeasurePreserving eA _ μProd :=
      ((MeasurePreserving.id _).prod (measurePreserving_prodAssoc _ _ _)).comp
        (measurePreserving_prodAssoc _ _ _)
    have hintA : Integrable (fun q ↦ F i j (eA q)) _ :=
      hmpA.integrable_comp_of_integrable (hF_perm i j).1
    rw [show G i j = fun p ↦ ∫ z', F i j (eA (p, z')) ∂μ from
      funext fun ⟨_, _, _⟩ ↦ (integral_const_mul _ _).symm]
    exact ⟨hintA.integral_prod_left,
      by rw [← integral_prod _ hintA, hmpA.integral_comp', (hF_perm i j).2]⟩
  have hloss : (∫ x, ∫ y, ∫ z, bimolLoss μ lamB f x y z ∂π l ∂π (m + 1) ∂π (n + 1)) =
      ((n + 1 : ℝ) * (m + 1 : ℝ)) * I₀ := by
    obtain ⟨hs, hi⟩ := integral_double_fin_sum hG
    simp_rw [show ∀ x y z, bimolLoss μ lamB f x y z = ∑ i, ∑ j, G i j (x, (y, z)) from
      fun _ _ _ ↦ rfl]
    rw [integral_triple_prod (K := fun p ↦ ∑ i, ∑ j, G i j p) hs]
    simpa [Nat.cast_add, Nat.cast_one] using hi
  let J : Fin (l + 1) → (Fin n → X) × ((Fin m → X) × (Fin (l + 1) → X)) → ℝ := fun k p ↦
    ∫ x', ∫ y', f (Fin.insertNth (Fin.last n) x' p.1) (Fin.insertNth (Fin.last m) y' p.2.1)
      (p.2.2 ∘ k.succAbove) * lamB (p.2.2 k) x' y' ∂μ ∂μ
  have hJ : ∀ k, Integrable (J k) ((π n).prod ((π m).prod (π (l + 1)))) ∧
      ∫ p, J k p ∂((π n).prod ((π m).prod (π (l + 1)))) = I₀ := fun k ↦ by
    have ⟨hi, heq⟩ := integral_iterated_of_mp (measurePreserving_bimolGainEquiv μ n m l k)
      (hF_perm (Fin.last n) (Fin.last m)).1 (J := J k) fun p hp ↦ by
        rw [integral_prod _ hp]; dsimp [J, F]
        simp_rw [bimolGainEquiv_apply, Fin.insertNth_apply_same]
    exact ⟨hi, heq.trans (hF_perm (Fin.last n) (Fin.last m)).2⟩
  have hgain : (∫ x, ∫ y, ∫ z, bimolGain μ lamB f x y z ∂π (l + 1) ∂π m ∂π n) =
      ((n + 1 : ℝ) * (m + 1 : ℝ)) * I₀ := by
    simp_rw [show ∀ x y z, bimolGain μ lamB f x y z =
      ((n + 1 : ℝ) * (m + 1 : ℝ) / (l + 1 : ℝ)) * ∑ k, J k (x, (y, z)) from fun _ _ _ ↦ rfl]
    rw [integral_triple_prod ((integrable_finsetSum _ fun k _ ↦ (hJ k).1).const_mul _),
      integral_const_mul, integral_finsetSum _ fun k _ ↦ (hJ k).1]
    simp_rw [fun k ↦ (hJ k).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [show (l + 1 : ℝ) ≠ 0 by positivity]; push_cast; rfl
  exact hgain.trans hloss.symm

/-- Loss operator for two-species bimolecular annihilation `A + B → ∅`. -/
def bimolAnnihLoss (lamAB : X → X → ℝ) {n m : ℕ} (f : (Fin n → X) → (Fin m → X) → ℝ)
    (x : Fin n → X) (y : Fin m → X) : ℝ := ∑ i : Fin n, ∑ j : Fin m, f x y * lamAB (x i) (y j)
theorem bimolAnnihLoss_def (lamAB : X → X → ℝ) {n m : ℕ} (f : (Fin n → X) → (Fin m → X) → ℝ) :
    bimolAnnihLoss lamAB f = fun x y ↦ ∑ i : Fin n, ∑ j : Fin m, f x y * lamAB (x i) (y j) := by
  rfl
@[simp, grind =] theorem bimolAnnihLoss_apply (lamAB : X → X → ℝ) {n m : ℕ}
    (f : (Fin n → X) → (Fin m → X) → ℝ) (x : Fin n → X) (y : Fin m → X) :
    bimolAnnihLoss lamAB f x y = ∑ i : Fin n, ∑ j : Fin m, f x y * lamAB (x i) (y j) := by rfl

section
variable [MeasurableSpace X] (μ : Measure X)

/-- Gain operator for `A + B → ∅` entering `(n, m)` from `(n + 1, m + 1)`. -/
noncomputable def bimolAnnihGain (lamAB : X → X → ℝ) {n m : ℕ}
    (f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → ℝ) (x : Fin n → X) (y : Fin m → X) : ℝ :=
  ((n + 1 : ℝ) * (m + 1 : ℝ)) * ∫ x', ∫ y',
    f (Fin.insertNth (Fin.last n) x' x) (Fin.insertNth (Fin.last m) y' y) * lamAB x' y' ∂μ ∂μ
theorem bimolAnnihGain_def (lamAB : X → X → ℝ) {n m : ℕ}
    (f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → ℝ) : bimolAnnihGain μ lamAB f = fun x y ↦
      ((n + 1 : ℝ) * (m + 1 : ℝ)) * ∫ x', ∫ y', f (Fin.insertNth (Fin.last n) x' x)
        (Fin.insertNth (Fin.last m) y' y) * lamAB x' y' ∂μ ∂μ := by rfl
@[simp, grind =] theorem bimolAnnihGain_apply (lamAB : X → X → ℝ) {n m : ℕ}
    (f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → ℝ) (x : Fin n → X) (y : Fin m → X) :
    bimolAnnihGain μ lamAB f x y = ((n + 1 : ℝ) * (m + 1 : ℝ)) * ∫ x', ∫ y',
      f (Fin.insertNth (Fin.last n) x' x) (Fin.insertNth (Fin.last m) y' y) *
        lamAB x' y' ∂μ ∂μ := by rfl

/-- Probability conservation for two-species annihilation `A + B → ∅`. -/
theorem integral_bimolAnnihGain_eq_integral_bimolAnnihLoss [SigmaFinite μ] {lamAB : X → X → ℝ}
    {n m : ℕ} {f : (Fin (n + 1) → X) → (Fin (m + 1) → X) → ℝ}
    (hx : ∀ y, IsSymmetricDensity (fun x ↦ f x y))
    (hy : ∀ x, IsSymmetricDensity (fun y ↦ f x y))
    (hint : Integrable (fun w : (Fin (n + 1) → X) × (Fin (m + 1) → X) ↦
        f w.1 w.2 * lamAB (w.1 0) (w.2 0))
      ((Measure.pi fun _ : Fin (n + 1) ↦ μ).prod (Measure.pi fun _ : Fin (m + 1) ↦ μ))) :
    (∫ x : Fin n → X, ∫ y : Fin m → X,
        bimolAnnihGain μ lamAB f x y ∂(Measure.pi fun _ : Fin m ↦ μ)
      ∂(Measure.pi fun _ : Fin n ↦ μ)) =
      ∫ x : Fin (n + 1) → X, ∫ y : Fin (m + 1) → X,
          bimolAnnihLoss lamAB f x y ∂(Measure.pi fun _ : Fin (m + 1) ↦ μ)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ μ) := by
  let π := fun d : ℕ ↦ Measure.pi (fun _ : Fin d ↦ μ)
  let F : Fin (n + 1) → Fin (m + 1) → (Fin (n + 1) → X) × (Fin (m + 1) → X) → ℝ :=
    fun i j w ↦ f w.1 w.2 * lamAB (w.1 i) (w.2 j)
  let I₀ : ℝ := ∫ w, F 0 0 w ∂((π (n + 1)).prod (π (m + 1)))
  have hF_perm : ∀ i j, Integrable (F i j) ((π (n + 1)).prod (π (m + 1))) ∧
      ∫ w, F i j w ∂((π (n + 1)).prod (π (m + 1))) = I₀ := fun i j ↦ by
    let eP := (permMeasEquiv X (insertNthZeroPerm i)).prodCongr
      (permMeasEquiv X (insertNthZeroPerm j))
    have hmp : MeasurePreserving eP _ _ :=
      (measurePreserving_permMeasEquiv μ _).prod (measurePreserving_permMeasEquiv μ _)
    have hpull : F i j = fun w ↦ F 0 0 (eP w) := by
      ext ⟨u, v⟩
      have h1 := hx (v ∘ insertNthZeroPerm j) (insertNthZeroPerm i) u
      have h2 := hy u (insertNthZeroPerm j) v; dsimp only at h1 h2
      change f u v * lamAB (u i) (v j) = f (u ∘ insertNthZeroPerm i) (v ∘ insertNthZeroPerm j) *
        lamAB (u (insertNthZeroPerm i 0)) (v (insertNthZeroPerm j 0))
      rw [h1, h2]; simp [insertNthZeroPerm]
    exact ⟨hpull ▸ hmp.integrable_comp_of_integrable hint, by rw [hpull, hmp.integral_comp']⟩
  have hloss : (∫ x, ∫ y, bimolAnnihLoss lamAB f x y ∂π (m + 1) ∂π (n + 1)) =
      ((n + 1 : ℝ) * (m + 1 : ℝ)) * I₀ := by
    obtain ⟨hsum, hinteg⟩ := integral_double_fin_sum hF_perm
    simp_rw [show ∀ x y, bimolAnnihLoss lamAB f x y = ∑ i, ∑ j, F i j (x, y) from fun _ _ ↦ rfl]
    rw [← integral_prod _ hsum]; simpa [Nat.cast_add, Nat.cast_one] using hinteg
  let J : (Fin n → X) × (Fin m → X) → ℝ := fun p ↦
    ∫ x', ∫ y', f (Fin.insertNth (Fin.last n) x' p.1) (Fin.insertNth (Fin.last m) y' p.2) *
      lamAB x' y' ∂μ ∂μ
  have ⟨hi, heq⟩ := integral_iterated_of_mp (measurePreserving_insertTwoEquiv μ n m)
    (hF_perm (Fin.last n) (Fin.last m)).1 (J := J) fun p hp ↦ by
      rw [integral_prod _ hp]; dsimp [J, F]
      simp_rw [insertTwoEquiv_apply, Fin.insertNth_apply_same]
  have hgain : (∫ x, ∫ y, bimolAnnihGain μ lamAB f x y ∂π m ∂π n) =
      ((n + 1 : ℝ) * (m + 1 : ℝ)) * I₀ := by
    simp_rw [show ∀ x y, bimolAnnihGain μ lamAB f x y = ((n + 1 : ℝ) * (m + 1 : ℝ)) * J (x, y)
      from fun _ _ ↦ rfl, integral_const_mul]
    rw [← integral_prod _ hi, heq, (hF_perm (Fin.last n) (Fin.last m)).2]
  exact hgain.trans hloss.symm

/-- Induced unimolecular degradation rate at reservoir `Rset` with concentration `cR`. -/
noncomputable def interfaceRate (Rset : Set X) (cR : ℝ) (lamB : X → X → ℝ) (x : X) : ℝ :=
  cR * ∫ y in Rset, lamB x y ∂μ
theorem interfaceRate_def (Rset : Set X) (cR : ℝ) (lamB : X → X → ℝ) :
    interfaceRate μ Rset cR lamB = fun x ↦ cR * ∫ y in Rset, lamB x y ∂μ := by rfl
@[simp, grind =] theorem interfaceRate_apply (Rset : Set X) (cR : ℝ) (lamB : X → X → ℝ) (x : X) :
    interfaceRate μ Rset cR lamB x = cR * ∫ y in Rset, lamB x y ∂μ := by rfl
/-- Nonnegativity of `interfaceRate` for `cR ≥ 0`, measurable `Rset`, and `lamB ≥ 0`. -/
theorem interfaceRate_nonneg {Rset : Set X} (hR : MeasurableSet Rset) {cR : ℝ} (hcR : 0 ≤ cR)
    {lamB : X → X → ℝ} {x : X} (hnonneg : ∀ y ∈ Rset, 0 ≤ lamB x y) :
    0 ≤ interfaceRate μ Rset cR lamB x := mul_nonneg hcR (setIntegral_nonneg hR hnonneg)
/-- Scaling the reservoir concentration scales `interfaceRate` linearly. -/
theorem interfaceRate_smul (Rset : Set X) (a cR : ℝ) (lamB : X → X → ℝ) (x : X) :
    interfaceRate μ Rset (a * cR) lamB x = a * interfaceRate μ Rset cR lamB x := by simp [mul_assoc]
/-- Additivity of `interfaceRate` in the bimolecular rate kernel on `Rset`. -/
theorem interfaceRate_add (Rset : Set X) (cR : ℝ) {lam₁ lam₂ : X → X → ℝ} {x : X}
    (h1 : IntegrableOn (lam₁ x) Rset μ) (h2 : IntegrableOn (lam₂ x) Rset μ) :
    interfaceRate μ Rset cR (fun a b ↦ lam₁ a b + lam₂ a b) x =
      interfaceRate μ Rset cR lam₁ x + interfaceRate μ Rset cR lam₂ x := by
  simp only [interfaceRate_apply]; rw [integral_add h1 h2, mul_add]
/-- Scaling the bimolecular kernel scales `interfaceRate` homogeneously. -/
theorem interfaceRate_const_mul (Rset : Set X) (cR c : ℝ) (lamB : X → X → ℝ) (x : X) :
    interfaceRate μ Rset cR (fun a b ↦ c * lamB a b) x = c * interfaceRate μ Rset cR lamB x := by
  simp only [interfaceRate_apply, integral_const_mul]; ring
end

/-- Loss operator for single-species mutual annihilation `A + A → ∅`. -/
def mutAnnihLoss (lamA : X → X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ) (x : Fin n → X) : ℝ :=
  f x * ∑ i : Fin n, ∑ j : Fin n, if i < j then lamA (x i) (x j) else 0
theorem mutAnnihLoss_def (lamA : X → X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ) : mutAnnihLoss lamA f =
    fun x ↦ f x * ∑ i : Fin n, ∑ j : Fin n, if i < j then lamA (x i) (x j) else 0 := by rfl
@[simp, grind =] theorem mutAnnihLoss_apply (lamA : X → X → ℝ) {n : ℕ} (f : (Fin n → X) → ℝ)
    (x : Fin n → X) : mutAnnihLoss lamA f x =
      f x * ∑ i : Fin n, ∑ j : Fin n, if i < j then lamA (x i) (x j) else 0 := by rfl
/-- At zero particles, the mutual-annihilation loss operator vanishes. -/
theorem mutAnnihLoss_zero (lamA : X → X → ℝ) (f : (Fin 0 → X) → ℝ) (x : Fin 0 → X) :
    mutAnnihLoss lamA f x = 0 := by simp
/-- At one particle, the mutual-annihilation loss operator vanishes. -/
theorem mutAnnihLoss_one (lamA : X → X → ℝ) (f : (Fin 1 → X) → ℝ) (x : Fin 1 → X) :
    mutAnnihLoss lamA f x = 0 := by simp

/-- Gain operator for mutual annihilation `A + A → ∅` entering `n` from `n + 2`. -/
noncomputable def mutAnnihGain [MeasurableSpace X] (μ : Measure X) (lamA : X → X → ℝ) {n : ℕ}
    (f : (Fin (n + 2) → X) → ℝ) (x : Fin n → X) : ℝ := ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) *
  ∫ z₁, ∫ z₂, lamA z₁ z₂ * f (Fin.insertNth 0 z₁ (Fin.insertNth 0 z₂ x)) ∂μ ∂μ
theorem mutAnnihGain_def [MeasurableSpace X] (μ : Measure X) (lamA : X → X → ℝ) {n : ℕ}
    (f : (Fin (n + 2) → X) → ℝ) : mutAnnihGain μ lamA f = fun x ↦ ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) *
      ∫ z₁, ∫ z₂, lamA z₁ z₂ * f (Fin.insertNth 0 z₁ (Fin.insertNth 0 z₂ x)) ∂μ ∂μ := by rfl
@[simp, grind =] theorem mutAnnihGain_apply [MeasurableSpace X] (μ : Measure X) (lamA : X → X → ℝ)
    {n : ℕ} (f : (Fin (n + 2) → X) → ℝ) (x : Fin n → X) :
    mutAnnihGain μ lamA f x = ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) *
      ∫ z₁, ∫ z₂, lamA z₁ z₂ * f (Fin.insertNth 0 z₁ (Fin.insertNth 0 z₂ x)) ∂μ ∂μ := by rfl

private lemma sum_fin_lt_const : ∀ (n : ℕ) (c : ℝ),
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), if i < j then c else 0) =
      ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) * c
  | 0, c => by simp [Fin.sum_univ_two]
  | n + 1, c => by
    rw [Fin.sum_univ_succ]; simp [Fin.sum_univ_succ (n := n + 2), Fin.succ_pos,
      Fin.succ_lt_succ_iff, sum_fin_lt_const n c]; ring

/-- Conservation for `A + A → ∅`: integrated gain into `n` equals loss out of `n + 2`. -/
theorem integral_mutAnnihGain_eq_integral_mutAnnihLoss [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {lamA : X → X → ℝ} {n : ℕ} {f : (Fin (n + 2) → X) → ℝ}
    (hf : IsSymmetricDensity f)
    (hint : Integrable (fun z ↦ lamA (z 0) (z 1) * f z) (Measure.pi fun _ : Fin (n + 2) ↦ μ)) :
    ∫ x : Fin n → X, mutAnnihGain μ lamA f x ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ∫ z : Fin (n + 2) → X, mutAnnihLoss lamA f z ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) := by
  let I₀ := ∫ z : Fin (n + 2) → X, lamA (z 0) (z 1) * f z ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ)
  have hgain : ∫ x : Fin n → X, mutAnnihGain μ lamA f x ∂(Measure.pi fun _ : Fin n ↦ μ) =
      ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) * I₀ := by
    simp_rw [mutAnnihGain_apply, integral_const_mul]; congr 1
    have h2 := (integral_pi_twoInsert μ hint).symm
    simp only [Fin.insertNth_zero', Fin.cons_one] at h2 ⊢; exact h2
  have hterm (i j : Fin (n + 2)) : Integrable (fun z ↦ if i < j then lamA (z i) (z j) * f z else 0)
      (Measure.pi fun _ : Fin (n + 2) ↦ μ) := by
    by_cases hij : i < j <;>
      [simpa [hij] using integrable_pi_pair_of_zero_one μ hf hint hij.ne; simp [hij]]
  have heval (i j : Fin (n + 2)) : (∫ z : Fin (n + 2) → X, (if i < j then lamA (z i) (z j) * f z
      else 0) ∂(Measure.pi fun _ ↦ μ)) = if i < j then I₀ else 0 := by
    by_cases hij : i < j <;>
      [simpa [hij] using integral_pi_pair_eq_zero_one μ hf hij.ne; simp [hij]]
  have hloss : ∫ z : Fin (n + 2) → X, mutAnnihLoss lamA f z ∂(Measure.pi fun _ : Fin (n + 2) ↦ μ) =
      ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) * I₀ := by
    rw [show (fun z : Fin (n + 2) → X ↦ mutAnnihLoss lamA f z) = fun z ↦ ∑ i : Fin (n + 2),
      ∑ j : Fin (n + 2), if i < j then lamA (z i) (z j) * f z else 0 from funext fun z ↦ by
        simp only [mutAnnihLoss_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring,
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hterm i j]
    simp_rw [integral_finsetSum _ fun j _ ↦ hterm _ j, heval]; exact sum_fin_lt_const n I₀
  exact hgain.trans hloss.symm

end BimolAndInterface

section NonVacuityWitness

/-- Spatial Poisson Fock density hierarchy with mean particle number `m` and profile `f`. -/
noncomputable def poissonFockDensity {X : Type*} (m : ℝ) (f : X → ℝ) (n : ℕ)
    (x : Fin n → X) : ℝ := Real.exp (-m) / (Nat.factorial n : ℝ) * ∏ i : Fin n, f (x i)
theorem poissonFockDensity_def {X : Type*} (m : ℝ) (f : X → ℝ) (n : ℕ) : poissonFockDensity m f n =
    fun x ↦ Real.exp (-m) / (Nat.factorial n : ℝ) * ∏ i : Fin n, f (x i) := by rfl
@[simp, grind =] theorem poissonFockDensity_apply {X : Type*} (m : ℝ) (f : X → ℝ) (n : ℕ)
    (x : Fin n → X) : poissonFockDensity m f n x =
      Real.exp (-m) / (Nat.factorial n : ℝ) * ∏ i : Fin n, f (x i) := by rfl

/-- Any nonnegative integrable profile `f` with integral `m` gives a Fock hierarchy. -/
theorem isFockProbabilityHierarchy_poissonFockDensity {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] {m : ℝ} {f : X → ℝ} (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f μ) (hf_mass : ∫ x, f x ∂μ = m) :
    IsFockProbabilityHierarchy μ (poissonFockDensity m f) := by
  refine IsFockProbabilityHierarchy.mk (fun n x ↦ mul_nonneg (div_nonneg (Real.exp_pos _).le
    (Nat.cast_nonneg _)) (Finset.prod_nonneg fun i _ ↦ hf_nonneg (x i))) (fun n σ x ↦ ?_)
    (fun n ↦ (Integrable.fin_nat_prod (fun _ : Fin n ↦ hf_int)).const_mul _) ?_
  · simp only [poissonFockDensity_apply]; congr 1; exact Equiv.prod_comp σ (fun i ↦ f (x i))
  · rw [show (fun n : ℕ ↦ ∫ x : Fin n → X, poissonFockDensity m f n x ∂(Measure.pi fun _ ↦ μ)) =
        fun n : ℕ ↦ Real.exp (-m) * (m ^ n / (Nat.factorial n : ℝ)) from funext fun n ↦ by
          simp only [poissonFockDensity_apply, integral_const_mul]
          rw [integral_fintype_prod_eq_pow, Fintype.card_fin, hf_mass]; ring]
    have hexp : HasSum (fun n : ℕ ↦ m ^ n / (Nat.factorial n : ℝ)) (Real.exp m) := by
      rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp m
    simpa [← Real.exp_add] using hexp.mul_left (Real.exp (-m))

/-- Concrete non-vacuity witness: spatial Poisson hierarchy on `(0, 1)` with `m > 0`. -/
theorem isFockProbabilityHierarchy_unitInterval_poisson {m : ℝ} (hm : 0 < m) :
    IsFockProbabilityHierarchy (volume.restrict (Set.Ioo (0 : ℝ) 1))
      (poissonFockDensity m (fun _ ↦ m)) := by
  have hvol : volume (Set.Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_Ioo]
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp [hvol]⟩
  exact isFockProbabilityHierarchy_poissonFockDensity _ (fun _ ↦ hm.le) (integrable_const m)
    (by simp [Measure.real, hvol])

end NonVacuityWitness

end Papers.arxiv_2404_07119
