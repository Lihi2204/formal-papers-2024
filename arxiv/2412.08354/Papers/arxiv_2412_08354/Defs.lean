module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quy Thuong Lê, Hoang Long Nguyen, "The
   Igusa local zeta function of certain Thom-Sebastiani type functions", arXiv:2412.08354v1,
   https://arxiv.org/abs/2412.08354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Tropical.NewtonPolytope
public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.MeasureTheory.Group.LocalFieldScaling
public import TauCeti.NumberTheory.LocalField.NormalizedValuation
public import TauCeti.NumberTheory.LocalField.Uniformizer

import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions for Igusa Local Zeta Functions of Thom--Sebastiani Sums

This module defines the canonical objects used throughout the formalization of
Quy Thuong Lê and Hoang Long Nguyen, *The Igusa local zeta function of certain Thom-Sebastiani
type functions* (`arXiv:2412.08354`):

1. Product normalized Haar measure `localSpaceHaar` on `ι → K`, the Igusa local zeta integrals
   `igusaZeta`, `igusaZetaSet`, and `igusaZetaRegion` (`Z(f; s)`, `Z_D(f; s)`, `Z_A(f; s)`), and
   the Thom--Sebastiani sum `thomSebastiani` (`f ⊕ g`).
2. Stationary-phase objects (Section 2): reduction modulo `π`, singular/smooth/critical loci,
   residue-field liftings `R`, `singularLiftSet` (`S(f, D)`), `nuCount`, `sigmaCount`,
   dilated polynomials `stepPoly` / `iterPoly`, valuation exponents `stepExp` / `iterExpSum`,
   iterated singular sets `iterSingularSet` (`I_k`), singularity indices `singIndex` (`L(f, P)`),
   `critIndex` (`ℓ(f, P)`), `supSingIndex` (`C(f, D)`), `supCritIndex` (`c(f, D)`), and
   `maxIterDepth` (`m(f, D)`).
3. Newton polyhedron objects (Section 3.1) and pole-exponent polynomials `poleExponent` /
   `poleFactor` (Section 4.1): `newtonPolyhedron` (`Γ_f`), `supportMin` (`m_f`),
   `firstMeetLocus` (`F_f`), `IsProperFace`, `IsFace`, `IsFacet`, `faceCone` (`Δ_{f,τ}`),
   `closedFaceCone`, `IsPrimitiveNatVec`, `facetNormalSet` (`𝒟_f`), `facePoly` (`f_τ`),
   `IsNewtonNonCritical`, `strictPosCone`, `IsSimplicialCone`, `IsRationalSimplicialCone`,
   `IsSimpleCone`, and `natCone`.

## Main declarations

* `Papers.arxiv_2412_08354.localSpaceHaar`, `igusaZeta`, `igusaZetaSet`, `igusaZetaRegion`,
  `thomSebastiani`
* `Papers.arxiv_2412_08354.reducePoly`, `preimageResidue`, `IsCriticalPoint`,
  `IsSingularPoint`, `IsSmoothPoint`, `IsResidueLift`, `singularLiftSet`, `nuCount`,
  `sigmaCount`, `affineShift`, `stepExp`, `stepPoly`, `iterPoly`, `iterExpSum`, `iterPoint`,
  `iterSingularSet`, `singIndex`, `critIndex`, `supSingIndex`, `supCritIndex`, `maxIterDepth`
* `Papers.arxiv_2412_08354.newtonPolyhedron`, `supportMin`, `supportMinNat`, `firstMeetLocus`,
  `IsProperFace`, `IsFace`, `IsFacet`, `faceCone`, `closedFaceCone`, `IsPrimitiveNatVec`,
  `facetNormalSet`, `facePoly`, `IsNewtonNonCritical`, `strictPosCone`, `natCone`,
  `poleExponent`, `qPowPoleExponent`, `poleFactor`

## Source correspondence

* `main.tex` (`arXiv:2412.08354`):
  - Section 1 (L83--91): `localSpaceHaar`, `igusaZeta`, `thomSebastiani`.
  - Section 2.1--2.2 (L157--231): `reducePoly`, `preimageResidue`, `IsResidueLift`,
    `singularLiftSet`, `nuCount`, `sigmaCount`, `stepExp`, `stepPoly`, `iterPoly`,
    `iterExpSum`, `iterSingularSet`, `singIndex`, `critIndex`, `supSingIndex`, `supCritIndex`,
    `maxIterDepth`.
  - Section 3.1 (L314--367): `newtonPolyhedron`, `supportMin`, `firstMeetLocus`, `IsProperFace`,
    `IsFace`, `IsFacet`, `faceCone`, `closedFaceCone`, `IsPrimitiveNatVec`, `facetNormalSet`,
    `facePoly`, `strictPosCone`, `IsSimplicialCone`, `IsRationalSimplicialCone`, `IsSimpleCone`,
    `IsNewtonNonCritical`.
  - Section 4.1 (L446--472): `valuationRegion`, `igusaZetaRegion`, `natCone`, `poleExponent`,
    `qPowPoleExponent`, `poleFactor`.

## Formalization Notes

None in the definitions (see `README.md#formalization-notes` for statement discrepancies
in downstream lemmas and corollaries).
-/

public section

open Filter MeasureTheory Measure Set ValuativeRel
open scoped ENNReal Polynomial

namespace Papers.arxiv_2412_08354

/-! ### Haar Measure, Igusa Local Zeta Function, and Thom--Sebastiani Sums -/

section EvalIntDefs

variable {K : Type*} [Field K] [ValuativeRel K]

/-- Evaluation of an `𝒪[K]`-polynomial at a point `x : ι → K`. -/
noncomputable def evalInt {ι : Type*}
    (f : MvPolynomial ι 𝒪[K]) (x : ι → K) : K :=
  MvPolynomial.aeval x (f.map (algebraMap 𝒪[K] K))

/-- Defining formula for `evalInt`. -/
theorem evalInt_def {ι : Type*}
    (f : MvPolynomial ι 𝒪[K]) (x : ι → K) :
    evalInt f x = MvPolynomial.aeval x (f.map (algebraMap 𝒪[K] K)) := by rfl

@[simp]
theorem evalInt_zero {ι : Type*} (x : ι → K) :
    evalInt (0 : MvPolynomial ι 𝒪[K]) x = 0 := by
  simp [evalInt]

@[simp]
theorem evalInt_add {ι : Type*}
    (f g : MvPolynomial ι 𝒪[K]) (x : ι → K) :
    evalInt (f + g) x = evalInt f x + evalInt g x := by
  simp [evalInt]

@[simp]
theorem evalInt_mul {ι : Type*}
    (f g : MvPolynomial ι 𝒪[K]) (x : ι → K) :
    evalInt (f * g) x = evalInt f x * evalInt g x := by
  simp [evalInt]

@[simp]
theorem evalInt_C {ι : Type*}
    (c : 𝒪[K]) (x : ι → K) :
    evalInt (MvPolynomial.C c) x = (c : K) := by
  simp [evalInt]
  rfl

@[simp]
theorem evalInt_X {ι : Type*}
    (i : ι) (x : ι → K) :
    evalInt (MvPolynomial.X i : MvPolynomial ι 𝒪[K]) x = x i := by
  simp [evalInt]

/-- Evaluating an `𝒪[K]`-polynomial at an integral point agrees with coercing its `𝒪[K]`-value. -/
theorem evalInt_coe {ι : Type*}
    (f : MvPolynomial ι 𝒪[K]) (x : ι → 𝒪[K]) :
    evalInt f (fun i ↦ (x i : K)) = ((MvPolynomial.aeval x f : 𝒪[K]) : K) := by
  rw [evalInt_def, MvPolynomial.aeval_map_algebraMap]
  change MvPolynomial.eval₂ (algebraMap 𝒪[K] K) (fun i ↦ algebraMap 𝒪[K] K (x i)) f =
    algebraMap 𝒪[K] K (MvPolynomial.eval x f)
  exact (MvPolynomial.hom_eval₂ f (RingHom.id 𝒪[K]) (algebraMap 𝒪[K] K) x).symm

end EvalIntDefs

section LocalFieldZeta

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The canonical product additive Haar measure on `ι → K`, normalized so that `𝒪[K]^ι` has
measure `1`. -/
noncomputable def localSpaceHaar [MeasurableSpace K] [BorelSpace K]
    (ι : Type*) [Fintype ι] : Measure (ι → K) :=
  Measure.pi (fun _ : ι ↦ TauCeti.localAddHaar K)

/-- Defining formula for `localSpaceHaar`. -/
theorem localSpaceHaar_def [MeasurableSpace K] [BorelSpace K] (ι : Type*) [Fintype ι] :
    localSpaceHaar K ι = Measure.pi (fun _ : ι ↦ TauCeti.localAddHaar K) := by rfl

/-- The normalized product Haar measure gives mass `1` to `𝒪[K]^ι`. -/
@[simp]
theorem localSpaceHaar_integerBox [MeasurableSpace K] [BorelSpace K] (ι : Type*) [Fintype ι] :
    localSpaceHaar K ι (TauCeti.integerBox K ι) = 1 := by
  rw [localSpaceHaar_def, TauCeti.integerBox_def, Measure.pi_pi]
  simp [TauCeti.localAddHaar_integer]

/-- The Igusa integrand `|f(x)|_K^s : ℂ` for a polynomial `f : MvPolynomial ι 𝒪[K]`. -/
noncomputable def igusaIntegrand {ι : Type*}
    (f : MvPolynomial ι 𝒪[K]) (s : ℂ) (x : ι → K) : ℂ :=
  ((TauCeti.normalizedAbsoluteValue K (evalInt f x) : ℝ) : ℂ) ^ s

/-- Defining formula for `igusaIntegrand`. -/
theorem igusaIntegrand_def {ι : Type*} (f : MvPolynomial ι 𝒪[K]) (s : ℂ) (x : ι → K) :
    igusaIntegrand K f s x = ((TauCeti.normalizedAbsoluteValue K (evalInt f x) : ℝ) : ℂ) ^ s := by
  rfl

/-- The Igusa local zeta integral `∫_{D} |f(x)|_K^s |dx|` over a subset `D ⊆ K^ι`. -/
noncomputable def igusaZetaSet [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (D : Set (ι → K)) (f : MvPolynomial ι 𝒪[K]) (s : ℂ) : ℂ :=
  ∫ x in D, igusaIntegrand K f s x ∂(localSpaceHaar K ι)

/-- Defining formula for `igusaZetaSet`. -/
theorem igusaZetaSet_def [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (D : Set (ι → K)) (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    igusaZetaSet K D f s = ∫ x in D, igusaIntegrand K f s x ∂(localSpaceHaar K ι) := by rfl

/-- The Igusa local zeta function `Z(f; s) = ∫_{𝒪[K]^ι} |f(x)|_K^s |dx|`. -/
noncomputable def igusaZeta [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) (s : ℂ) : ℂ :=
  igusaZetaSet K (TauCeti.integerBox K ι) f s

/-- Defining formula for `igusaZeta`. -/
theorem igusaZeta_def [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    igusaZeta K f s = igusaZetaSet K (TauCeti.integerBox K ι) f s := by rfl

/-- The valuation region `E_A = {x ∈ 𝒪[K]^ι | (v(x_i))_i ∈ A}` for `A ⊆ ℝ^ι`. -/
def valuationRegion {ι : Type*} (A : Set (ι → ℝ)) : Set (ι → K) :=
  {x : ι → K | ∃ k : ι → ℕ, (fun i ↦ (k i : ℝ)) ∈ A ∧
    ∀ i, x i ∈ TauCeti.valuationSphere K (k i : ℤ)}

/-- Defining formula for `valuationRegion`. -/
theorem valuationRegion_def {ι : Type*} (A : Set (ι → ℝ)) :
    valuationRegion K A = {x : ι → K | ∃ k : ι → ℕ, (fun i ↦ (k i : ℝ)) ∈ A ∧
      ∀ i, x i ∈ TauCeti.valuationSphere K (k i : ℤ)} := by rfl

/-- Membership characterization for `valuationRegion`. -/
@[simp]
theorem mem_valuationRegion_iff {ι : Type*} {A : Set (ι → ℝ)} {x : ι → K} :
    x ∈ valuationRegion K A ↔ ∃ k : ι → ℕ, (fun i ↦ (k i : ℝ)) ∈ A ∧
      ∀ i, x i ∈ TauCeti.valuationSphere K (k i : ℤ) := by rfl

/-- The regional Igusa local zeta integral `Z_A(f; s) = ∫_{E_A} |f(x)|_K^s |dx|`. -/
noncomputable def igusaZetaRegion [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (A : Set (ι → ℝ)) (f : MvPolynomial ι 𝒪[K]) (s : ℂ) : ℂ :=
  igusaZetaSet K (valuationRegion K A) f s

/-- Defining formula for `igusaZetaRegion`. -/
theorem igusaZetaRegion_def [MeasurableSpace K] [BorelSpace K] {ι : Type*} [Fintype ι]
    (A : Set (ι → ℝ)) (f : MvPolynomial ι 𝒪[K]) (s : ℂ) :
    igusaZetaRegion K A f s = igusaZetaSet K (valuationRegion K A) f s := by rfl

end LocalFieldZeta

section ThomSebastianiDefs

/-- The Thom--Sebastiani sum `(f ⊕ g)(x, y) = f(x) + g(y)` in separated variables `ι ⊕ κ`. -/
noncomputable def thomSebastiani {R : Type*} [CommSemiring R] {ι κ : Type*}
    (f : MvPolynomial ι R) (g : MvPolynomial κ R) : MvPolynomial (ι ⊕ κ) R :=
  MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g

/-- Defining formula for `thomSebastiani`. -/
theorem thomSebastiani_def {R : Type*} [CommSemiring R] {ι κ : Type*}
    (f : MvPolynomial ι R) (g : MvPolynomial κ R) :
    thomSebastiani f g = MvPolynomial.rename Sum.inl f + MvPolynomial.rename Sum.inr g := by rfl

/-- Evaluation of a Thom--Sebastiani sum at a separated point `Sum.elim x y`. -/
@[simp]
theorem evalInt_thomSebastiani {K : Type*} [Field K] [ValuativeRel K] {ι κ : Type*}
    (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K]) (x : ι → K) (y : κ → K) :
    evalInt (thomSebastiani f g) (Sum.elim x y) = evalInt f x + evalInt g y := by
  rw [thomSebastiani_def, evalInt_add, evalInt_def, evalInt_def, evalInt_def, evalInt_def,
    MvPolynomial.map_rename, MvPolynomial.map_rename, MvPolynomial.aeval_rename,
    MvPolynomial.aeval_rename]
  rfl

/-- Partial derivative of `f ⊕ g` along a left variable `Sum.inl i`. -/
@[simp]
theorem pderiv_inl_thomSebastiani {R : Type*} [CommRing R] {ι κ : Type*}
    (f : MvPolynomial ι R) (g : MvPolynomial κ R) (i : ι) :
    MvPolynomial.pderiv (Sum.inl i) (thomSebastiani f g) =
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i f) := by
  rw [thomSebastiani_def, map_add]
  have h1 : MvPolynomial.pderiv (Sum.inl i : ι ⊕ κ)
      (MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) f) =
      MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) (MvPolynomial.pderiv i f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp =>
      by_cases hji : j = i
      · subst hji; simp [hp]
      · simp [hp, hji]
  have h2 : MvPolynomial.pderiv (Sum.inl i : ι ⊕ κ)
      (MvPolynomial.rename (Sum.inr : κ → ι ⊕ κ) g) = 0 := by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  rw [h1, h2, add_zero]

/-- Partial derivative of `f ⊕ g` along a right variable `Sum.inr j`. -/
@[simp]
theorem pderiv_inr_thomSebastiani {R : Type*} [CommRing R] {ι κ : Type*}
    (f : MvPolynomial ι R) (g : MvPolynomial κ R) (j : κ) :
    MvPolynomial.pderiv (Sum.inr j) (thomSebastiani f g) =
      MvPolynomial.rename Sum.inr (MvPolynomial.pderiv j g) := by
  rw [thomSebastiani_def, map_add]
  have h1 : MvPolynomial.pderiv (Sum.inr j : ι ⊕ κ)
      (MvPolynomial.rename (Sum.inl : ι → ι ⊕ κ) f) = 0 := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  have h2 : MvPolynomial.pderiv (Sum.inr j : ι ⊕ κ)
      (MvPolynomial.rename (Sum.inr : κ → ι ⊕ κ) g) =
      MvPolynomial.rename (Sum.inr : κ → ι ⊕ κ) (MvPolynomial.pderiv j g) := by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p k hp =>
      by_cases hkj : k = j
      · subst hkj; simp [hp]
      · simp [hp, hkj]
  rw [h1, h2, zero_add]

end ThomSebastianiDefs

/-! ### Stationary Phase Formula Setup (Section 2) -/

section StationaryPhaseExplicitK

variable (K : Type*) [Field K] [ValuativeRel K]

/-- The preimage `D ⊆ 𝒪[K]^ι ⊆ K^ι` of a residue subset `Dbar ⊆ 𝓀[K]^ι` under coordinatewise
reduction modulo `π`. -/
def preimageResidue {ι : Type*} (Dbar : Set (ι → 𝓀[K])) : Set (ι → K) :=
  {x : ι → K | ∃ y : ι → 𝒪[K], (fun i ↦ (y i : K)) = x ∧
    (fun i ↦ IsLocalRing.residue 𝒪[K] (y i)) ∈ Dbar}

/-- Defining formula for `preimageResidue`. -/
theorem preimageResidue_def {ι : Type*} (Dbar : Set (ι → 𝓀[K])) :
    preimageResidue K Dbar = {x : ι → K | ∃ y : ι → 𝒪[K], (fun i ↦ (y i : K)) = x ∧
      (fun i ↦ IsLocalRing.residue 𝒪[K] (y i)) ∈ Dbar} := by rfl

/-- The integral version of `preimageResidue` as a subset of `𝒪[K]^ι`. -/
def preimageResidueInt {ι : Type*} (Dbar : Set (ι → 𝓀[K])) : Set (ι → 𝒪[K]) :=
  {y : ι → 𝒪[K] | (fun i ↦ IsLocalRing.residue 𝒪[K] (y i)) ∈ Dbar}

/-- Defining formula for `preimageResidueInt`. -/
theorem preimageResidueInt_def {ι : Type*} (Dbar : Set (ι → 𝓀[K])) :
    preimageResidueInt K Dbar =
      {y : ι → 𝒪[K] | (fun i ↦ IsLocalRing.residue 𝒪[K] (y i)) ∈ Dbar} := by rfl

/-- A subset `R ⊆ 𝒪[K]` is a lifting (system of representatives) of `𝓀[K]` if the residue map
maps `R` bijectively onto `𝓀[K]`. -/
def IsResidueLift (R : Set 𝒪[K]) : Prop :=
  Set.BijOn (IsLocalRing.residue 𝒪[K]) R Set.univ

/-- Defining formula for `IsResidueLift`. -/
theorem isResidueLift_def (R : Set 𝒪[K]) :
    IsResidueLift K R = Set.BijOn (IsLocalRing.residue 𝒪[K]) R Set.univ := by rfl

end StationaryPhaseExplicitK

section StationaryPhaseDefs

variable {K : Type*} [Field K] [ValuativeRel K]

/-- Reduction of an `𝒪[K]`-polynomial modulo the maximal ideal to `𝓀[K][x]`. -/
noncomputable def reducePoly {ι : Type*} (f : MvPolynomial ι 𝒪[K]) : MvPolynomial ι 𝓀[K] :=
  f.map (IsLocalRing.residue 𝒪[K])

/-- Defining formula for `reducePoly`. -/
theorem reducePoly_def {ι : Type*} (f : MvPolynomial ι 𝒪[K]) :
    reducePoly f = f.map (IsLocalRing.residue 𝒪[K]) := by rfl

@[simp]
theorem reducePoly_add {ι : Type*} (f g : MvPolynomial ι 𝒪[K]) :
    reducePoly (f + g) = reducePoly f + reducePoly g := by
  simp [reducePoly]

@[simp]
theorem reducePoly_mul {ι : Type*} (f g : MvPolynomial ι 𝒪[K]) :
    reducePoly (f * g) = reducePoly f * reducePoly g := by
  simp [reducePoly]

/-- `P` is a critical point of `f` if all partial derivatives of `f` vanish at `P`. -/
def IsCriticalPoint {R : Type*} [CommRing R] {ι : Type*}
    (f : MvPolynomial ι R) (P : ι → R) : Prop :=
  ∀ i : ι, MvPolynomial.aeval P (MvPolynomial.pderiv i f) = 0

/-- Defining formula for `IsCriticalPoint`. -/
theorem isCriticalPoint_def {R : Type*} [CommRing R] {ι : Type*}
    (f : MvPolynomial ι R) (P : ι → R) :
    IsCriticalPoint f P = ∀ i : ι, MvPolynomial.aeval P (MvPolynomial.pderiv i f) = 0 := by rfl

/-- `P` is a singular point of `f` if `f(P) = 0` and `P` is a critical point of `f`. -/
def IsSingularPoint {R : Type*} [CommRing R] {ι : Type*}
    (f : MvPolynomial ι R) (P : ι → R) : Prop :=
  MvPolynomial.aeval P f = 0 ∧ IsCriticalPoint f P

/-- Defining formula for `IsSingularPoint`. -/
theorem isSingularPoint_def {R : Type*} [CommRing R] {ι : Type*}
    (f : MvPolynomial ι R) (P : ι → R) :
    IsSingularPoint f P = (MvPolynomial.aeval P f = 0 ∧ IsCriticalPoint f P) := by rfl

/-- `P` is a smooth point of `f` if `f(P) = 0` and `P` is not a critical point of `f`. -/
def IsSmoothPoint {R : Type*} [CommRing R] {ι : Type*}
    (f : MvPolynomial ι R) (P : ι → R) : Prop :=
  MvPolynomial.aeval P f = 0 ∧ ¬ IsCriticalPoint f P

/-- Defining formula for `IsSmoothPoint`. -/
theorem isSmoothPoint_def {R : Type*} [CommRing R] {ι : Type*}
    (f : MvPolynomial ι R) (P : ι → R) :
    IsSmoothPoint f P = (MvPolynomial.aeval P f = 0 ∧ ¬ IsCriticalPoint f P) := by rfl

/-- The set `S(f, D)` of lifted points `P ∈ R^ι` whose reduction is a singular point of `f̄` in
`Dbar`. -/
def singularLiftSet {ι : Type*} (R : Set 𝒪[K]) (f : MvPolynomial ι 𝒪[K])
    (Dbar : Set (ι → 𝓀[K])) : Set (ι → 𝒪[K]) :=
  {P : ι → 𝒪[K] | (∀ i, P i ∈ R) ∧ (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) ∈ Dbar ∧
    IsSingularPoint (reducePoly f) (fun i ↦ IsLocalRing.residue 𝒪[K] (P i))}

/-- Defining formula for `singularLiftSet`. -/
theorem singularLiftSet_def {ι : Type*} (R : Set 𝒪[K]) (f : MvPolynomial ι 𝒪[K])
    (Dbar : Set (ι → 𝓀[K])) :
    singularLiftSet R f Dbar =
      {P : ι → 𝒪[K] | (∀ i, P i ∈ R) ∧ (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) ∈ Dbar ∧
        IsSingularPoint (reducePoly f) (fun i ↦ IsLocalRing.residue 𝒪[K] (P i))} := by rfl

end StationaryPhaseDefs

section StationaryPhaseCounts

variable (K : Type*) [Field K] [ValuativeRel K]

/-- The normalized count `ν(f̄, D) = q^{-n} #{P̄ ∈ Dbar | f̄(P̄) ≠ 0}`. -/
noncomputable def nuCount {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) : ℚ :=
  ((Nat.card 𝓀[K] : ℚ) ^ Fintype.card ι)⁻¹ *
    (Set.ncard {Pbar ∈ Dbar | MvPolynomial.aeval Pbar (reducePoly f) ≠ 0} : ℚ)

/-- Defining formula for `nuCount`. -/
theorem nuCount_def {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) :
    nuCount K f Dbar = ((Nat.card 𝓀[K] : ℚ) ^ Fintype.card ι)⁻¹ *
      (Set.ncard {Pbar ∈ Dbar | MvPolynomial.aeval Pbar (reducePoly f) ≠ 0} : ℚ) := by rfl

/-- The normalized count `σ(f̄, D) = q^{-n} #{P̄ ∈ Dbar | P̄ smooth point of f̄}`. -/
noncomputable def sigmaCount {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) : ℚ :=
  ((Nat.card 𝓀[K] : ℚ) ^ Fintype.card ι)⁻¹ *
    (Set.ncard {Pbar ∈ Dbar | IsSmoothPoint (reducePoly f) Pbar} : ℚ)

/-- Defining formula for `sigmaCount`. -/
theorem sigmaCount_def {ι : Type*} [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) :
    sigmaCount K f Dbar = ((Nat.card 𝓀[K] : ℚ) ^ Fintype.card ι)⁻¹ *
      (Set.ncard {Pbar ∈ Dbar | IsSmoothPoint (reducePoly f) Pbar} : ℚ) := by rfl

end StationaryPhaseCounts

section StationaryPhaseIter

variable {K : Type*} [Field K] [ValuativeRel K]

/-- The shifted and dilated polynomial `x ↦ f(P + π x)` in `𝒪[K][x]`. -/
noncomputable def affineShift {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (P : ι → R) (f : MvPolynomial ι R) : MvPolynomial ι R :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.C (P i) + MvPolynomial.C π * MvPolynomial.X i) f

/-- Defining formula for `affineShift`. -/
theorem affineShift_def {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (P : ι → R) (f : MvPolynomial ι R) :
    affineShift π P f =
      MvPolynomial.aeval
        (fun i ↦ MvPolynomial.C (P i) + MvPolynomial.C π * MvPolynomial.X i) f := by rfl

/-- Minimum `π`-adic valuation of the coefficients of `f ∈ 𝒪[K][x]` (equals `⊤` iff `f = 0`). -/
noncomputable def minCoeffVal [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (f : MvPolynomial ι 𝒪[K]) : ℕ∞ :=
  f.support.inf (fun ω ↦ IsDiscreteValuationRing.addVal 𝒪[K] (f.coeff ω))

/-- Defining formula for `minCoeffVal`. -/
theorem minCoeffVal_def [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (f : MvPolynomial ι 𝒪[K]) :
    minCoeffVal f =
      f.support.inf (fun ω ↦ IsDiscreteValuationRing.addVal 𝒪[K] (f.coeff ω)) := by rfl

/-- Exact division of a polynomial `f ∈ 𝒪[K][x]` by `π^e` coefficientwise (returning `0` on
coefficients not divisible by `π^e`). -/
noncomputable def divPowUniformizer {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (e : ℕ) (f : MvPolynomial ι R) : MvPolynomial ι R := by
  classical
  exact ∑ ω ∈ f.support,
    MvPolynomial.monomial ω (if h : π ^ e ∣ f.coeff ω then h.choose else 0)

/-- Defining formula for `divPowUniformizer`. -/
theorem divPowUniformizer_def {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (e : ℕ) (f : MvPolynomial ι R) :
    divPowUniformizer π e f =
      by
        classical
        exact ∑ ω ∈ f.support,
          MvPolynomial.monomial ω (if h : π ^ e ∣ f.coeff ω then h.choose else 0) := by rfl

/-- The exponent `e_P(f)` = smallest valuation of the coefficients of `f(P + π x)`. -/
noncomputable def stepExp [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) : ℕ :=
  (minCoeffVal (affineShift π P f)).toNat

/-- Defining formula for `stepExp`. -/
theorem stepExp_def [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) :
    stepExp π f P = (minCoeffVal (affineShift π P f)).toNat := by rfl

/-- The one-step dilated polynomial `f_P(x) = π^{-e_P(f)} f(P + π x)`. -/
noncomputable def stepPoly [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) : MvPolynomial ι 𝒪[K] :=
  divPowUniformizer π (stepExp π f P) (affineShift π P f)

/-- Defining formula for `stepPoly`. -/
theorem stepPoly_def [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) :
    stepPoly π f P = divPowUniformizer π (stepExp π f P) (affineShift π P f) := by rfl

/-- The iterated dilated polynomial `f_{P_1, ..., P_k}` along a list `Ps = [P_1, ..., P_k]`. -/
noncomputable def iterPoly [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) : List (ι → 𝒪[K]) → MvPolynomial ι 𝒪[K]
  | [] => f
  | P :: Ps => iterPoly π (stepPoly π f P) Ps

@[simp]
theorem iterPoly_nil [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) :
    iterPoly π f [] = f := by rfl

@[simp]
theorem iterPoly_cons [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) (Ps : List (ι → 𝒪[K])) :
    iterPoly π f (P :: Ps) = iterPoly π (stepPoly π f P) Ps := by rfl

/-- Appending one point to `iterPoly` applies one further `stepPoly`. -/
theorem iterPoly_append_singleton [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (Ps : List (ι → 𝒪[K])) (P : ι → 𝒪[K]) :
    iterPoly π f (Ps ++ [P]) = stepPoly π (iterPoly π f Ps) P := by
  induction Ps generalizing f with
  | nil => simp
  | cons Q Qs ih => exact ih (stepPoly π f Q)

/-- The accumulated exponent `E_{P_1, ..., P_k}(f) = ∑_{i=1}^k e_{P_1, ..., P_i}(f)`. -/
noncomputable def iterExpSum [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) : List (ι → 𝒪[K]) → ℕ
  | [] => 0
  | P :: Ps => stepExp π f P + iterExpSum π (stepPoly π f P) Ps

@[simp]
theorem iterExpSum_nil [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) :
    iterExpSum π f [] = 0 := by rfl

@[simp]
theorem iterExpSum_cons [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) (Ps : List (ι → 𝒪[K])) :
    iterExpSum π f (P :: Ps) = stepExp π f P + iterExpSum π (stepPoly π f P) Ps := by rfl

/-- Appending one point to `iterExpSum` adds the next `stepExp`. -/
theorem iterExpSum_append_singleton [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (Ps : List (ι → 𝒪[K])) (P : ι → 𝒪[K]) :
    iterExpSum π f (Ps ++ [P]) = iterExpSum π f Ps + stepExp π (iterPoly π f Ps) P := by
  induction Ps generalizing f with
  | nil => simp
  | cons Q Qs ih =>
    simp [iterExpSum_cons, ih (stepPoly π f Q), Nat.add_assoc]

/-- The `π`-adic partial sum `P_1 + π P_2 + ... + π^{k-1} P_k` associated to `[P_1, ..., P_k]`. -/
def iterPoint {R : Type*} [CommRing R] {ι : Type*} (π : R) : List (ι → R) → (ι → R)
  | [] => 0
  | P :: Ps => P + π • iterPoint π Ps

@[simp]
theorem iterPoint_nil {R : Type*} [CommRing R] {ι : Type*} (π : R) :
    iterPoint π ([] : List (ι → R)) = 0 := by rfl

@[simp]
theorem iterPoint_cons {R : Type*} [CommRing R] {ι : Type*} (π : R)
    (P : ι → R) (Ps : List (ι → R)) :
    iterPoint π (P :: Ps) = P + π • iterPoint π Ps := by rfl

/-- Appending one point to `iterPoint` adds `π^{Ps.length} • P`. -/
theorem iterPoint_append_singleton {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (Ps : List (ι → R)) (P : ι → R) :
    iterPoint π (Ps ++ [P]) = iterPoint π Ps + π ^ Ps.length • P := by
  induction Ps with
  | nil => simp
  | cons Q Qs ih =>
    simp only [List.cons_append, iterPoint_cons, ih, smul_add, List.length_cons, pow_succ',
      mul_smul]
    abel

/-- The iterated singular index set `I_k(f, D)` as a set of length-`k` lists in `(ι → 𝒪[K])`,
with `I_0 = {[]}`, `I_1 = {[P] | P ∈ S(f, D)}`, and
`I_{k+1} = {Ps ++ [P] | Ps ∈ I_k, P ∈ S(f_{Ps}, 𝒪^n)}`. -/
def iterSingularSet [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (R : Set 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) :
    ℕ → Set (List (ι → 𝒪[K]))
  | 0 => {[]}
  | 1 => (fun P ↦ [P]) '' singularLiftSet R f Dbar
  | k + 2 => {Qs | ∃ Ps ∈ iterSingularSet π R f Dbar (k + 1),
      ∃ P ∈ singularLiftSet R (iterPoly π f Ps) Set.univ, Qs = Ps ++ [P]}

@[simp]
theorem iterSingularSet_zero [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (R : Set 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) :
    iterSingularSet π R f Dbar 0 = {[]} := by rfl

@[simp]
theorem iterSingularSet_one [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (R : Set 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) :
    iterSingularSet π R f Dbar 1 = (fun P ↦ [P]) '' singularLiftSet R f Dbar := by rfl

theorem iterSingularSet_succ_succ [TopologicalSpace K] [IsNonarchimedeanLocalField K] {ι : Type*}
    (π : 𝒪[K]) (R : Set 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (Dbar : Set (ι → 𝓀[K])) (k : ℕ) :
    iterSingularSet π R f Dbar (k + 2) =
      {Qs | ∃ Ps ∈ iterSingularSet π R f Dbar (k + 1),
        ∃ P ∈ singularLiftSet R (iterPoly π f Ps) Set.univ, Qs = Ps ++ [P]} := by rfl

/-- Every list in `iterSingularSet π R f Dbar k` has length `k`. -/
theorem length_eq_of_mem_iterSingularSet [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} {π : 𝒪[K]} {R : Set 𝒪[K]} {f : MvPolynomial ι 𝒪[K]} {Dbar : Set (ι → 𝓀[K])}
    {k : ℕ} {Ps : List (ι → 𝒪[K])} (h : Ps ∈ iterSingularSet π R f Dbar k) :
    Ps.length = k := by
  induction k generalizing Ps with
  | zero =>
    rw [iterSingularSet_zero, Set.mem_singleton_iff] at h
    simp [h]
  | succ k ih =>
    cases k with
    | zero =>
      rw [iterSingularSet_one] at h
      rcases h with ⟨P, _, rfl⟩
      rfl
    | succ m =>
      rw [iterSingularSet_succ_succ] at h
      rcases h with ⟨Qs, hQs, P, _, rfl⟩
      simp [ih hQs]

/-- Zuniga-Galindo's singularity index `L(f, P) = min(v(f(P)), min_i v(∂_i f(P)))`. -/
noncomputable def singIndex [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) : ℕ∞ :=
  min (IsDiscreteValuationRing.addVal 𝒪[K] (MvPolynomial.aeval P f))
    (Finset.univ.inf fun i : ι ↦
      IsDiscreteValuationRing.addVal 𝒪[K] (MvPolynomial.aeval P (MvPolynomial.pderiv i f)))

/-- Defining formula for `singIndex`. -/
theorem singIndex_def [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) :
    singIndex f P = min (IsDiscreteValuationRing.addVal 𝒪[K] (MvPolynomial.aeval P f))
      (Finset.univ.inf fun i : ι ↦
        IsDiscreteValuationRing.addVal 𝒪[K] (MvPolynomial.aeval P (MvPolynomial.pderiv i f))) := by
  rfl

/-- Zuniga-Galindo's criticality index `ℓ(f, P) = min_i v(∂_i f(P))`. -/
noncomputable def critIndex [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) : ℕ∞ :=
  Finset.univ.inf fun i : ι ↦
    IsDiscreteValuationRing.addVal 𝒪[K] (MvPolynomial.aeval P (MvPolynomial.pderiv i f))

/-- Defining formula for `critIndex`. -/
theorem critIndex_def [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) :
    critIndex f P = Finset.univ.inf fun i : ι ↦
      IsDiscreteValuationRing.addVal 𝒪[K] (MvPolynomial.aeval P (MvPolynomial.pderiv i f)) := by
  rfl

/-- `L(f, P) ≤ ℓ(f, P)` always holds. -/
theorem singIndex_le_critIndex [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (P : ι → 𝒪[K]) :
    singIndex f P ≤ critIndex f P := by
  rw [singIndex_def, critIndex_def]
  exact min_le_right _ _

/-- The supremum singularity index `C(f, D) = sup_{P ∈ D} L(f, P)` in `ℕ∞`. -/
noncomputable def supSingIndex [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (D : Set (ι → 𝒪[K])) : ℕ∞ :=
  ⨆ P ∈ D, singIndex f P

/-- Defining formula for `supSingIndex`. -/
theorem supSingIndex_def [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (D : Set (ι → 𝒪[K])) :
    supSingIndex f D = ⨆ P ∈ D, singIndex f P := by rfl

/-- The supremum criticality index `c(f, D) = sup_{P ∈ D} ℓ(f, P)` in `ℕ∞`. -/
noncomputable def supCritIndex [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (D : Set (ι → 𝒪[K])) : ℕ∞ :=
  ⨆ P ∈ D, critIndex f P

/-- Defining formula for `supCritIndex`. -/
theorem supCritIndex_def [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (D : Set (ι → 𝒪[K])) :
    supCritIndex f D = ⨆ P ∈ D, critIndex f P := by rfl

/-- `C(f, D) ≤ c(f, D)` always holds. -/
theorem supSingIndex_le_supCritIndex [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} [Fintype ι] (f : MvPolynomial ι 𝒪[K]) (D : Set (ι → 𝒪[K])) :
    supSingIndex f D ≤ supCritIndex f D := by
  rw [supSingIndex_def, supCritIndex_def]
  exact iSup₂_mono fun P _ ↦ singIndex_le_critIndex f P

/-- The maximum stationary-phase depth `m(f, D) = max {k ≥ 1 | I_k(f, D) ≠ ∅}` (and `0` when
`I_1(f, D) = ∅`). -/
noncomputable def maxIterDepth [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} (π : 𝒪[K]) (R : Set 𝒪[K]) (f : MvPolynomial ι 𝒪[K])
    (Dbar : Set (ι → 𝓀[K])) : ℕ :=
  sSup {k : ℕ | 1 ≤ k ∧ (iterSingularSet π R f Dbar k).Nonempty}

/-- Defining formula for `maxIterDepth`. -/
theorem maxIterDepth_def [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {ι : Type*} (π : 𝒪[K]) (R : Set 𝒪[K]) (f : MvPolynomial ι 𝒪[K])
    (Dbar : Set (ι → 𝓀[K])) :
    maxIterDepth π R f Dbar =
      sSup {k : ℕ | 1 ≤ k ∧ (iterSingularSet π R f Dbar k).Nonempty} := by rfl

end StationaryPhaseIter

/-! ### Newton Polyhedron, Cones, and Pole Exponents (Sections 3.1 & 4.1) -/

section NewtonPolyhedronDefs

variable {ι κ R : Type*}

/-- The nonnegative orthant `(ℝ⁺)^ι ⊆ ℝ^ι`. -/
def nonnegOrthant (ι : Type*) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∀ i, 0 ≤ x i}

/-- Defining formula for `nonnegOrthant`. -/
theorem nonnegOrthant_def (ι : Type*) :
    nonnegOrthant ι = {x : ι → ℝ | ∀ i, 0 ≤ x i} := by rfl

@[simp]
theorem mem_nonnegOrthant_iff {x : ι → ℝ} : x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i := by rfl

/-- The Newton polyhedron `Γ_f = conv(⋃_{ω ∈ supp(f)} (ω + (ℝ⁺)^ι))` of a multivariate
polynomial `f`. -/
def newtonPolyhedron [CommSemiring R] (f : MvPolynomial ι R) : Set (ι → ℝ) :=
  convexHull ℝ (⋃ ω ∈ f.support, (fun y ↦ MvPolynomial.exponentCast ω + y) '' nonnegOrthant ι)

/-- Defining formula for `newtonPolyhedron`. -/
theorem newtonPolyhedron_def [CommSemiring R] (f : MvPolynomial ι R) :
    newtonPolyhedron f =
      convexHull ℝ
        (⋃ ω ∈ f.support, (fun y ↦ MvPolynomial.exponentCast ω + y) '' nonnegOrthant ι) := by
  rfl

/-- The support function `m_f(a) = inf_{x ∈ Γ_f} (a · x)` of `Γ_f`. -/
noncomputable def supportMin [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (a : ι → ℝ) : ℝ :=
  sInf ((fun x ↦ dotProduct a x) '' newtonPolyhedron f)

/-- Defining formula for `supportMin`. -/
theorem supportMin_def [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (a : ι → ℝ) :
    supportMin f a = sInf ((fun x ↦ dotProduct a x) '' newtonPolyhedron f) := by rfl

/-- The integer support minimum `m_f(a) = min_{ω ∈ supp(f)} (a · ω) ∈ ℕ` for `a : ι → ℕ`
(defaulting to `0` when `f = 0`). -/
noncomputable def supportMinNat [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (a : ι → ℕ) : ℕ :=
  if h : f.support.Nonempty then f.support.inf' h (fun ω ↦ ∑ i : ι, a i * ω i) else 0

/-- Defining formula for `supportMinNat`. -/
theorem supportMinNat_def [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (a : ι → ℕ) :
    supportMinNat f a =
      if h : f.support.Nonempty then f.support.inf' h (fun ω ↦ ∑ i : ι, a i * ω i) else 0 := by
  rfl

/-- The first meet locus `F_f(a) = {x ∈ Γ_f | a · x = m_f(a)}` of a weight vector `a`. -/
def firstMeetLocus [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (a : ι → ℝ) : Set (ι → ℝ) :=
  {x ∈ newtonPolyhedron f | dotProduct a x = supportMin f a}

/-- Defining formula for `firstMeetLocus`. -/
theorem firstMeetLocus_def [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (a : ι → ℝ) :
    firstMeetLocus f a = {x ∈ newtonPolyhedron f | dotProduct a x = supportMin f a} := by rfl

/-- A proper face of `Γ_f` is a nonempty intersection of `Γ_f` with a supporting hyperplane. -/
def IsProperFace [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) : Prop :=
  τ.Nonempty ∧ ∃ (a : ι → ℝ) (c : ℝ), a ≠ 0 ∧
    (∀ x ∈ newtonPolyhedron f, c ≤ dotProduct a x) ∧
    τ = {x ∈ newtonPolyhedron f | dotProduct a x = c}

/-- Defining formula for `IsProperFace`. -/
theorem isProperFace_def [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) :
    IsProperFace f τ = (τ.Nonempty ∧ ∃ (a : ι → ℝ) (c : ℝ), a ≠ 0 ∧
      (∀ x ∈ newtonPolyhedron f, c ≤ dotProduct a x) ∧
      τ = {x ∈ newtonPolyhedron f | dotProduct a x = c}) := by rfl

/-- A face of `Γ_f` is either a proper face of `Γ_f` or `Γ_f` itself. -/
def IsFace [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) : Prop :=
  IsProperFace f τ ∨ τ = newtonPolyhedron f

/-- Defining formula for `IsFace`. -/
theorem isFace_def [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) :
    IsFace f τ = (IsProperFace f τ ∨ τ = newtonPolyhedron f) := by rfl

/-- A facet of `Γ_f` is a proper face of codimension `1`. -/
def IsFacet [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (γ : Set (ι → ℝ)) : Prop :=
  IsProperFace f γ ∧ Module.finrank ℝ (vectorSpan ℝ γ) + 1 = Fintype.card ι

/-- Defining formula for `IsFacet`. -/
theorem isFacet_def [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (γ : Set (ι → ℝ)) :
    IsFacet f γ = (IsProperFace f γ ∧
      Module.finrank ℝ (vectorSpan ℝ γ) + 1 = Fintype.card ι) := by rfl

/-- The cone `Δ_{f,τ} = {a ∈ (ℝ⁺)^ι | F_f(a) = τ}` associated to a face `τ` of `Γ_f`. -/
def faceCone [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {a ∈ nonnegOrthant ι | firstMeetLocus f a = τ}

/-- Defining formula for `faceCone`. -/
theorem faceCone_def [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) :
    faceCone f τ = {a ∈ nonnegOrthant ι | firstMeetLocus f a = τ} := by rfl

/-- The closed cone `Δ̄_{f,τ} = {a ∈ (ℝ⁺)^ι | τ ⊆ F_f(a)}` associated to a face `τ` of `Γ_f`. -/
def closedFaceCone [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) : Set (ι → ℝ) :=
  {a ∈ nonnegOrthant ι | τ ⊆ firstMeetLocus f a}

/-- Defining formula for `closedFaceCone`. -/
theorem closedFaceCone_def [Fintype ι] [CommSemiring R]
    (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) :
    closedFaceCone f τ = {a ∈ nonnegOrthant ι | τ ⊆ firstMeetLocus f a} := by rfl

/-- A vector `a ∈ ℕ^ι` is primitive if the greatest common divisor of its components is `1`. -/
def IsPrimitiveNatVec [Fintype ι] (a : ι → ℕ) : Prop :=
  Finset.univ.gcd a = 1

/-- Defining formula for `IsPrimitiveNatVec`. -/
theorem isPrimitiveNatVec_def [Fintype ι] (a : ι → ℕ) :
    IsPrimitiveNatVec a = (Finset.univ.gcd a = 1) := by rfl

/-- The set `𝒟_f` of primitive vectors in `ℕ^ι` perpendicular to the facets of `Γ_f`. -/
def facetNormalSet [Fintype ι] [CommSemiring R] (f : MvPolynomial ι R) : Set (ι → ℕ) :=
  {a : ι → ℕ | IsPrimitiveNatVec a ∧ IsFacet f (firstMeetLocus f (fun i ↦ (a i : ℝ)))}

/-- Defining formula for `facetNormalSet`. -/
theorem facetNormalSet_def [Fintype ι] [CommSemiring R] (f : MvPolynomial ι R) :
    facetNormalSet f =
      {a : ι → ℕ | IsPrimitiveNatVec a ∧ IsFacet f (firstMeetLocus f (fun i ↦ (a i : ℝ)))} := by
  rfl

/-- The face polynomial `f_τ(x) = ∑_{ω ∈ supp(f), ω ∈ τ} a_ω x^ω`. -/
noncomputable def facePoly [CommSemiring R] (f : MvPolynomial ι R)
    (τ : Set (ι → ℝ)) : MvPolynomial ι R := by
  classical
  exact ∑ ω ∈ f.support.filter (fun ω ↦ MvPolynomial.exponentCast ω ∈ τ),
    MvPolynomial.monomial ω (f.coeff ω)

/-- Defining formula for `facePoly`. -/
theorem facePoly_def [CommSemiring R] (f : MvPolynomial ι R) (τ : Set (ι → ℝ)) :
    facePoly f τ =
      by
        classical
        exact ∑ ω ∈ f.support.filter (fun ω ↦ MvPolynomial.exponentCast ω ∈ τ),
          MvPolynomial.monomial ω (f.coeff ω) := by rfl

/-- A polynomial `f ∈ 𝒪[K][x]` is Newton non-critical if for every face `τ` of `Γ_f`, the face
polynomial `f_τ` has no critical points in `(Kˣ)^ι`. -/
def IsNewtonNonCritical (K : Type*) [Field K] [ValuativeRel K] [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) : Prop :=
  ∀ τ : Set (ι → ℝ), IsFace f τ →
    ∀ x : ι → Kˣ, ¬ IsCriticalPoint ((facePoly f τ).map (algebraMap 𝒪[K] K)) (fun i ↦ (x i : K))

/-- Defining formula for `IsNewtonNonCritical`. -/
theorem isNewtonNonCritical_def (K : Type*) [Field K] [ValuativeRel K] [Fintype ι]
    (f : MvPolynomial ι 𝒪[K]) :
    IsNewtonNonCritical K f =
      ∀ τ : Set (ι → ℝ), IsFace f τ →
        ∀ x : ι → Kˣ,
          ¬ IsCriticalPoint ((facePoly f τ).map (algebraMap 𝒪[K] K)) (fun i ↦ (x i : K)) := by rfl

/-- The strictly positively spanned cone `{∑_i λ_i a_i | λ_i > 0}` generated by `a : α → ι → ℝ`. -/
def strictPosCone {α : Type*} [Fintype α] (a : α → ι → ℝ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∃ c : α → ℝ, (∀ i, 0 < c i) ∧ x = ∑ i, c i • a i}

/-- Defining formula for `strictPosCone`. -/
theorem strictPosCone_def {α : Type*} [Fintype α] (a : α → ι → ℝ) :
    strictPosCone a = {x : ι → ℝ | ∃ c : α → ℝ, (∀ i, 0 < c i) ∧ x = ∑ i, c i • a i} := by rfl

/-- A cone `Δ ⊆ ℝ^ι` is simplicial if it is strictly positively spanned by `ℝ`-linearly
independent vectors. -/
def IsSimplicialCone (Δ : Set (ι → ℝ)) : Prop :=
  ∃ (e : ℕ) (a : Fin e → ι → ℝ), LinearIndependent ℝ a ∧ Δ = strictPosCone a

/-- A cone `Δ ⊆ ℝ^ι` is rational simplicial if it is strictly positively spanned by
`ℝ`-linearly independent integer vectors. -/
def IsRationalSimplicialCone (Δ : Set (ι → ℝ)) : Prop :=
  ∃ (e : ℕ) (a : Fin e → ι → ℤ),
    LinearIndependent ℝ (fun k i ↦ (a k i : ℝ)) ∧
    Δ = strictPosCone (fun k i ↦ (a k i : ℝ))

/-- A cone `Δ ⊆ ℝ^ι` is simple if it is strictly positively spanned by integer vectors that extend
to a `ℤ`-basis of `ℤ^ι`. -/
def IsSimpleCone (Δ : Set (ι → ℝ)) : Prop :=
  ∃ (e : ℕ) (a : Fin e → ι → ℤ) (b : Module.Basis ι ℤ (ι → ℤ)) (inj : Fin e ↪ ι),
    (∀ k, a k = b (inj k)) ∧ Δ = strictPosCone (fun k i ↦ (a k i : ℝ))

/-- The nonnegative integer monoid cone `⨁_{i} ℕ a_i` embedded in `ℝ^ι`. -/
def natCone {α : Type*} [Fintype α] (a : α → ι → ℕ) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∃ k : α → ℕ, x = fun r ↦ ((∑ i, k i * a i r : ℕ) : ℝ)}

/-- Defining formula for `natCone`. -/
theorem natCone_def {α : Type*} [Fintype α] (a : α → ι → ℕ) :
    natCone a = {x : ι → ℝ | ∃ k : α → ℕ, x = fun r ↦ ((∑ i, k i * a i r : ℕ) : ℝ)} := by rfl

/-- The coordinate sum `|a| = ∑_i a_i` of a vector `a : ι → ℕ`. -/
def vecWeight [Fintype ι] (a : ι → ℕ) : ℕ :=
  ∑ i : ι, a i

/-- Defining formula for `vecWeight`. -/
theorem vecWeight_def [Fintype ι] (a : ι → ℕ) :
    vecWeight a = ∑ i : ι, a i := by rfl

/-- The degree-1 affine-linear exponent `c_{a,b}(s)` in `WithBot ℂ` (returning `⊥ = -∞` when
`m_f(a) = 0` or `m_g(b) = 0`, and `-l s - e |b| - e' |a|` otherwise). -/
noncomputable def poleExponent [Fintype ι] [Fintype κ] [CommSemiring R]
    (f : MvPolynomial ι R) (g : MvPolynomial κ R)
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ) : WithBot ℂ :=
  let mf := supportMinNat f a
  let mg := supportMinNat g b
  if mf = 0 ∨ mg = 0 then ⊥
  else ↑(-((Nat.lcm mf mg : ℂ) * s) -
    ((mf / Nat.gcd mf mg * vecWeight b : ℕ) : ℂ) -
    ((mg / Nat.gcd mf mg * vecWeight a : ℕ) : ℂ))

/-- Defining formula for `poleExponent`. -/
theorem poleExponent_def [Fintype ι] [Fintype κ] [CommSemiring R]
    (f : MvPolynomial ι R) (g : MvPolynomial κ R)
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ) :
    poleExponent f g a b s =
      let mf := supportMinNat f a
      let mg := supportMinNat g b
      if mf = 0 ∨ mg = 0 then ⊥
      else ↑(-((Nat.lcm mf mg : ℂ) * s) -
        ((mf / Nat.gcd mf mg * vecWeight b : ℕ) : ℂ) -
        ((mg / Nat.gcd mf mg * vecWeight a : ℕ) : ℂ)) := by rfl

/-- The exponential `q^{c_{a,b}(s)} : ℂ` (equal to `0` when `c_{a,b}(s) = -∞`). -/
noncomputable def qPowPoleExponent (K : Type*) [Field K] [ValuativeRel K]
    [Fintype ι] [Fintype κ] (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ) : ℂ :=
  match poleExponent f g a b s with
  | ⊥ => 0
  | (z : ℂ) => (Nat.card 𝓀[K] : ℂ) ^ z

/-- Defining formula for `qPowPoleExponent`. -/
theorem qPowPoleExponent_def (K : Type*) [Field K] [ValuativeRel K]
    [Fintype ι] [Fintype κ] (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ) :
    qPowPoleExponent K f g a b s =
      match poleExponent f g a b s with
      | ⊥ => 0
      | (z : ℂ) => (Nat.card 𝓀[K] : ℂ) ^ z := by rfl

/-- The denominator factor `1 - q^{c_{a,b}(s)}` (equal to `1` when `m_f(a) = 0` or `m_g(b) = 0`). -/
noncomputable def poleFactor (K : Type*) [Field K] [ValuativeRel K]
    [Fintype ι] [Fintype κ] (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ) : ℂ :=
  1 - qPowPoleExponent K f g a b s

/-- Defining formula for `poleFactor`. -/
theorem poleFactor_def (K : Type*) [Field K] [ValuativeRel K]
    [Fintype ι] [Fintype κ] (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ) :
    poleFactor K f g a b s = 1 - qPowPoleExponent K f g a b s := by rfl

/-- When `m_f(a) = 0` or `m_g(b) = 0`, `poleFactor` equals `1`. -/
theorem poleFactor_eq_one_of_zero (K : Type*) [Field K] [ValuativeRel K]
    [Fintype ι] [Fintype κ] (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ)
    (h : supportMinNat f a = 0 ∨ supportMinNat g b = 0) :
    poleFactor K f g a b s = 1 := by
  simp [poleFactor, qPowPoleExponent, poleExponent, h]

/-- When `m_f(a) > 0` and `m_g(b) > 0`, `poleFactor` equals `1 - q^{-l s - e |b| - e' |a|}`. -/
theorem poleFactor_of_pos (K : Type*) [Field K] [ValuativeRel K]
    [Fintype ι] [Fintype κ] (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ)
    (hf : 0 < supportMinNat f a) (hg : 0 < supportMinNat g b) :
    poleFactor K f g a b s =
      1 - (Nat.card 𝓀[K] : ℂ) ^
        (-((Nat.lcm (supportMinNat f a) (supportMinNat g b) : ℂ) * s) -
          ((supportMinNat f a / Nat.gcd (supportMinNat f a) (supportMinNat g b) *
            vecWeight b : ℕ) : ℂ) -
          ((supportMinNat g b / Nat.gcd (supportMinNat f a) (supportMinNat g b) *
            vecWeight a : ℕ) : ℂ)) := by
  have hne : ¬ (supportMinNat f a = 0 ∨ supportMinNat g b = 0) := by
    push Not; exact ⟨hf.ne', hg.ne'⟩
  simp [poleFactor, qPowPoleExponent, poleExponent, hne]

/-- The product valuation region `A × B` embedded in `ι ⊕ κ → ℝ`. -/
def prodRegion {ι κ : Type*} (A : Set (ι → ℝ)) (B : Set (κ → ℝ)) : Set (ι ⊕ κ → ℝ) :=
  {z : ι ⊕ κ → ℝ | (z ∘ Sum.inl) ∈ A ∧ (z ∘ Sum.inr) ∈ B}

/-- Defining formula for `prodRegion`. -/
theorem prodRegion_def {ι κ : Type*} (A : Set (ι → ℝ)) (B : Set (κ → ℝ)) :
    prodRegion A B = {z : ι ⊕ κ → ℝ | (z ∘ Sum.inl) ∈ A ∧ (z ∘ Sum.inr) ∈ B} := by rfl

@[simp]
theorem mem_prodRegion_iff {ι κ : Type*} {A : Set (ι → ℝ)} {B : Set (κ → ℝ)}
    {z : ι ⊕ κ → ℝ} :
    z ∈ prodRegion A B ↔ (z ∘ Sum.inl) ∈ A ∧ (z ∘ Sum.inr) ∈ B := by rfl

/-- Diagonal monomial scaling `x ↦ f(π^{a_1} x_1, ..., π^{a_n} x_n)` in `R[x]`. -/
noncomputable def monomialScale {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (a : ι → ℕ) (f : MvPolynomial ι R) : MvPolynomial ι R :=
  MvPolynomial.aeval (fun i ↦ MvPolynomial.C (π ^ a i) * MvPolynomial.X i) f

/-- Defining formula for `monomialScale`. -/
theorem monomialScale_def {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (a : ι → ℕ) (f : MvPolynomial ι R) :
    monomialScale π a f =
      MvPolynomial.aeval (fun i ↦ MvPolynomial.C (π ^ a i) * MvPolynomial.X i) f := by rfl

@[simp]
theorem monomialScale_zero {R : Type*} [CommRing R] {ι : Type*} (π : R) (a : ι → ℕ) :
    monomialScale π a (0 : MvPolynomial ι R) = 0 := by
  simp [monomialScale]

@[simp]
theorem monomialScale_add {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (a : ι → ℕ) (f g : MvPolynomial ι R) :
    monomialScale π a (f + g) = monomialScale π a f + monomialScale π a g := by
  simp [monomialScale]

@[simp]
theorem monomialScale_mul {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (a : ι → ℕ) (f g : MvPolynomial ι R) :
    monomialScale π a (f * g) = monomialScale π a f * monomialScale π a g := by
  simp [monomialScale]

@[simp]
theorem monomialScale_C {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (a : ι → ℕ) (c : R) :
    monomialScale π a (MvPolynomial.C c : MvPolynomial ι R) = MvPolynomial.C c := by
  simp [monomialScale]

@[simp]
theorem monomialScale_X {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (a : ι → ℕ) (i : ι) :
    monomialScale π a (MvPolynomial.X i : MvPolynomial ι R) =
      MvPolynomial.C (π ^ a i) * MvPolynomial.X i := by
  simp [monomialScale]

/-- Coefficient formula for `monomialScale`: the `ω`-coefficient is scaled by
`π^{∑ i, a i * ω i}`. -/
theorem coeff_monomialScale {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (π : R) (a : ι → ℕ) (f : MvPolynomial ι R) (ω : ι →₀ ℕ) :
    (monomialScale π a f).coeff ω = π ^ (∑ i : ι, a i * ω i) * f.coeff ω := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [monomialScale_def, MvPolynomial.aeval_monomial]
    have hprod :
        d.prod (fun i k ↦ (MvPolynomial.C (π ^ a i) * MvPolynomial.X i : MvPolynomial ι R) ^ k) =
        MvPolynomial.C (π ^ (∑ i : ι, a i * d i)) * MvPolynomial.monomial d 1 := by
      rw [Finsupp.prod]
      have h1 : ∏ i ∈ d.support,
          (MvPolynomial.C (π ^ a i) * MvPolynomial.X i : MvPolynomial ι R) ^ d i =
          (∏ i ∈ d.support, MvPolynomial.C (π ^ (a i * d i))) *
            (∏ i ∈ d.support, (MvPolynomial.X i : MvPolynomial ι R) ^ d i) := by
        calc ∏ i ∈ d.support,
              (MvPolynomial.C (π ^ a i) * MvPolynomial.X i : MvPolynomial ι R) ^ d i
            = ∏ i ∈ d.support, (MvPolynomial.C (π ^ (a i * d i)) *
                (MvPolynomial.X i : MvPolynomial ι R) ^ d i) := by
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              rw [mul_pow, ← map_pow, ← pow_mul]
          _ = (∏ i ∈ d.support, MvPolynomial.C (π ^ (a i * d i))) *
                (∏ i ∈ d.support, (MvPolynomial.X i : MvPolynomial ι R) ^ d i) :=
              Finset.prod_mul_distrib
      rw [h1, ← map_prod, Finset.prod_pow_eq_pow_sum]
      have hsum : ∑ i ∈ d.support, a i * d i = ∑ i : ι, a i * d i := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [Finsupp.notMem_support_iff.mp hi, mul_zero]
      rw [hsum, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    rw [hprod, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hd : d = ω
    · subst hd; simp [mul_comm]
    · simp [hd]
  | add p q hp hq =>
    rw [monomialScale_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, mul_add]

/-- Composition of two diagonal monomial scalings adds their exponent vectors. -/
theorem monomialScale_monomialScale {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (a b : ι → ℕ) (f : MvPolynomial ι R) :
    monomialScale π b (monomialScale π a f) = monomialScale π (a + b) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [monomialScale_mul, monomialScale_X, monomialScale_C, hp, Pi.add_apply, pow_add,
      map_mul]
    ring

/-- Evaluation of `monomialScale π a f` at `x` equals evaluation of `f` at `(π^{a i} x_i)`. -/
theorem evalInt_monomialScale {K : Type*} [Field K] [ValuativeRel K] {ι : Type*}
    (π : 𝒪[K]) (a : ι → ℕ) (f : MvPolynomial ι 𝒪[K]) (x : ι → K) :
    evalInt (monomialScale π a f) x = evalInt f (fun i ↦ (π : K) ^ a i * x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [monomialScale_mul, monomialScale_X, evalInt_mul, evalInt_C,
      evalInt_X, hp, Subring.coe_pow]

/-- Evaluation of `affineShift π P f` at `x` equals evaluation of `f` at `P + π x`. -/
theorem evalInt_affineShift {K : Type*} [Field K] [ValuativeRel K] {ι : Type*}
    (π : 𝒪[K]) (P : ι → 𝒪[K]) (f : MvPolynomial ι 𝒪[K]) (x : ι → K) :
    evalInt (affineShift π P f) x = evalInt f (fun i ↦ (P i : K) + (π : K) * x i) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [affineShift_def]
  | add p q hp hq =>
    rw [affineShift_def, map_add, evalInt_add, ← affineShift_def, ← affineShift_def, hp, hq,
      evalInt_add]
  | mul_X p i hp =>
    rw [affineShift_def, map_mul, ← affineShift_def, MvPolynomial.aeval_X, evalInt_mul,
      evalInt_add, evalInt_mul, evalInt_C, evalInt_C, evalInt_X, hp, evalInt_mul, evalInt_X]

/-- Evaluation of `affineShift π P f` in `𝒪[K]` equals `f(P + π x)`. -/
theorem aeval_affineShift {R : Type*} [CommRing R] {ι : Type*}
    (π : R) (P x : ι → R) (f : MvPolynomial ι R) :
    MvPolynomial.aeval x (affineShift π P f) = MvPolynomial.aeval (P + π • x) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [affineShift_def]
  | add p q hp hq =>
    rw [affineShift_def, map_add, map_add, ← affineShift_def, ← affineShift_def, hp, hq, map_add]
  | mul_X p i hp =>
    rw [affineShift_def, map_mul, map_mul, ← affineShift_def, hp, MvPolynomial.aeval_X, map_add,
      map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.aeval_X]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Membership characterization for `preimageResidue`. -/
@[simp]
theorem mem_preimageResidue_iff {K : Type*} [Field K] [ValuativeRel K] {ι : Type*}
    {Dbar : Set (ι → 𝓀[K])} {x : ι → K} :
    x ∈ preimageResidue K Dbar ↔ ∃ y : ι → 𝒪[K], (fun i ↦ (y i : K)) = x ∧
      (fun i ↦ IsLocalRing.residue 𝒪[K] (y i)) ∈ Dbar := by rfl

/-- Membership characterization for `preimageResidueInt`. -/
@[simp]
theorem mem_preimageResidueInt_iff {K : Type*} [Field K] [ValuativeRel K] {ι : Type*}
    {Dbar : Set (ι → 𝓀[K])} {y : ι → 𝒪[K]} :
    y ∈ preimageResidueInt K Dbar ↔ (fun i ↦ IsLocalRing.residue 𝒪[K] (y i)) ∈ Dbar := by rfl

/-- Membership characterization for `singularLiftSet`. -/
@[simp]
theorem mem_singularLiftSet_iff {K : Type*} [Field K] [ValuativeRel K] {ι : Type*}
    {R : Set 𝒪[K]} {f : MvPolynomial ι 𝒪[K]} {Dbar : Set (ι → 𝓀[K])} {P : ι → 𝒪[K]} :
    P ∈ singularLiftSet R f Dbar ↔
      (∀ i, P i ∈ R) ∧ (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) ∈ Dbar ∧
      IsSingularPoint (reducePoly f) (fun i ↦ IsLocalRing.residue 𝒪[K] (P i)) := by rfl

/-- Membership characterization for `firstMeetLocus`. -/
@[simp]
theorem mem_firstMeetLocus_iff [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} {a x : ι → ℝ} :
    x ∈ firstMeetLocus f a ↔ x ∈ newtonPolyhedron f ∧ dotProduct a x = supportMin f a := by rfl

/-- Membership characterization for `faceCone`. -/
@[simp]
theorem mem_faceCone_iff [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} {τ : Set (ι → ℝ)} {a : ι → ℝ} :
    a ∈ faceCone f τ ↔ a ∈ nonnegOrthant ι ∧ firstMeetLocus f a = τ := by rfl

/-- Membership characterization for `closedFaceCone`. -/
@[simp]
theorem mem_closedFaceCone_iff [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} {τ : Set (ι → ℝ)} {a : ι → ℝ} :
    a ∈ closedFaceCone f τ ↔ a ∈ nonnegOrthant ι ∧ τ ⊆ firstMeetLocus f a := by rfl

/-- Membership characterization for `facetNormalSet`. -/
@[simp]
theorem mem_facetNormalSet_iff [Fintype ι] [CommSemiring R]
    {f : MvPolynomial ι R} {a : ι → ℕ} :
    a ∈ facetNormalSet f ↔
      IsPrimitiveNatVec a ∧ IsFacet f (firstMeetLocus f (fun i ↦ (a i : ℝ))) := by rfl

/-- Membership characterization for `strictPosCone`. -/
@[simp]
theorem mem_strictPosCone_iff {α : Type*} [Fintype α] {a : α → ι → ℝ} {x : ι → ℝ} :
    x ∈ strictPosCone a ↔ ∃ c : α → ℝ, (∀ i, 0 < c i) ∧ x = ∑ i, c i • a i := by rfl

/-- Membership characterization for `natCone`. -/
@[simp]
theorem mem_natCone_iff {α : Type*} [Fintype α] {a : α → ι → ℕ} {x : ι → ℝ} :
    x ∈ natCone a ↔ ∃ k : α → ℕ, x = fun r ↦ ((∑ i, k i * a i r : ℕ) : ℝ) := by rfl

/-- Defining formula for `IsSimplicialCone`. -/
theorem isSimplicialCone_def (Δ : Set (ι → ℝ)) :
    IsSimplicialCone Δ =
      ∃ (e : ℕ) (a : Fin e → ι → ℝ), LinearIndependent ℝ a ∧ Δ = strictPosCone a := by rfl

/-- Defining formula for `IsRationalSimplicialCone`. -/
theorem isRationalSimplicialCone_def (Δ : Set (ι → ℝ)) :
    IsRationalSimplicialCone Δ =
      ∃ (e : ℕ) (a : Fin e → ι → ℤ),
        LinearIndependent ℝ (fun k i ↦ (a k i : ℝ)) ∧
        Δ = strictPosCone (fun k i ↦ (a k i : ℝ)) := by rfl

/-- Defining formula for `IsSimpleCone`. -/
theorem isSimpleCone_def (Δ : Set (ι → ℝ)) :
    IsSimpleCone Δ =
      ∃ (e : ℕ) (a : Fin e → ι → ℤ) (b : Module.Basis ι ℤ (ι → ℤ)) (inj : Fin e ↪ ι),
        (∀ k, a k = b (inj k)) ∧ Δ = strictPosCone (fun k i ↦ (a k i : ℝ)) := by rfl

/-- Coefficient formula for `facePoly`. -/
theorem coeff_facePoly [CommSemiring R] (f : MvPolynomial ι R) (τ : Set (ι → ℝ))
    (ω : ι →₀ ℕ) :
    (facePoly f τ).coeff ω = by
      classical
      exact if MvPolynomial.exponentCast ω ∈ τ then f.coeff ω else 0 := by
  classical
  rw [facePoly_def, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hτ : MvPolynomial.exponentCast ω ∈ τ
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hτ h)]
    by_cases hω : ω ∈ f.support
    · rw [Finset.sum_eq_single ω]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot
        exfalso
        exact hnot (Finset.mem_filter.mpr ⟨hω, hτ⟩)
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hω).symm
      · intro b hb
        have hb' : b ∈ f.support := (Finset.mem_filter.mp hb).1
        have hne : b ≠ ω := fun h ↦ hω (h ▸ hb')
        simp [hne]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hτ)]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbτ : MvPolynomial.exponentCast b ∈ τ := (Finset.mem_filter.mp hb).2
    have hne : b ≠ ω := fun h ↦ hτ (h ▸ hbτ)
    simp [hne]

/-- `qPowPoleExponent` equals `0` when `m_f(a) = 0` or `m_g(b) = 0`. -/
theorem qPowPoleExponent_eq_zero_of_zero (K : Type*) [Field K] [ValuativeRel K]
    [Fintype ι] [Fintype κ] (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ)
    (h : supportMinNat f a = 0 ∨ supportMinNat g b = 0) :
    qPowPoleExponent K f g a b s = 0 := by
  simp [qPowPoleExponent, poleExponent, h]

/-- `qPowPoleExponent` when `m_f(a) > 0` and `m_g(b) > 0`. -/
theorem qPowPoleExponent_of_pos (K : Type*) [Field K] [ValuativeRel K]
    [Fintype ι] [Fintype κ] (f : MvPolynomial ι 𝒪[K]) (g : MvPolynomial κ 𝒪[K])
    (a : ι → ℕ) (b : κ → ℕ) (s : ℂ)
    (hf : 0 < supportMinNat f a) (hg : 0 < supportMinNat g b) :
    qPowPoleExponent K f g a b s =
      (Nat.card 𝓀[K] : ℂ) ^
        (-((Nat.lcm (supportMinNat f a) (supportMinNat g b) : ℂ) * s) -
          ((supportMinNat f a / Nat.gcd (supportMinNat f a) (supportMinNat g b) *
            vecWeight b : ℕ) : ℂ) -
          ((supportMinNat g b / Nat.gcd (supportMinNat f a) (supportMinNat g b) *
            vecWeight a : ℕ) : ℂ)) := by
  have hne : ¬ (supportMinNat f a = 0 ∨ supportMinNat g b = 0) := by
    push Not; exact ⟨hf.ne', hg.ne'⟩
  simp [qPowPoleExponent, poleExponent, hne]

end NewtonPolyhedronDefs

end Papers.arxiv_2412_08354
