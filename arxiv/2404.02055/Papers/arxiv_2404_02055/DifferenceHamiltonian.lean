module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhonglun Cao, "On Hamiltonian Structures of
   Partial Difference Equations", arXiv:2404.02055 (v1), https://arxiv.org/abs/2404.02055.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.RingTheory.Poisson.Basic.Subalgebra
public import PaperLib.RingTheory.Poisson.Ideals.Basic
public import PaperLib.RingTheory.Poisson.Polynomial.Biderivation
public import Papers.arxiv_2404_02055.ShiftOperators

import Mathlib.Tactic.Ring

/-!
# Hamiltonian Structures of Partial Difference Equations

This module formalizes translation-invariant Poisson brackets, Hamiltonian structures
(`Definition 2.1`, `\label{definition}`), bihamiltonian structures (`Definition 2.2`),
tri-Hamiltonian pencils, generator criteria on $J_Z$, and log-canonical Poisson brackets on
polynomial rings of discrete variables, reusing `LinearMap.IsPoissonBracket`,
`LinearMap.IsPoissonIdeal`, and `MvPolynomial.polyBiderivation`, following Section 2 and
Subsection 3.2 of Zhonglun Cao, *On Hamiltonian Structures of Partial Difference Equations*
(`arXiv:2404.02055v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.02055».IsTranslationInvariantBracket`,
  `Papers.«arxiv-2404.02055».IsTranslationInvariantBracket2D`: translation invariance of
  $K$-bilinear brackets on `MvPolynomial (α × (Fin d → ℤ)) K` and `MvPolynomial (ℤ × ℤ) K`.
* `Papers.«arxiv-2404.02055».IsHamiltonianStructure`,
  `Papers.«arxiv-2404.02055».isHamiltonianStructure_iff_generators`,
  `Papers.«arxiv-2404.02055».IsHamiltonianStructure2D`,
  `Papers.«arxiv-2404.02055».isHamiltonianStructure2D_iff_generators`: Hamiltonian structures
  for discrete difference systems and their reduction to generator brackets `{Z_r, X_x} ∈ J_Z`.
* `Papers.«arxiv-2404.02055».IsBihamiltonianStructure`,
  `Papers.«arxiv-2404.02055».IsBihamiltonianStructure2D`,
  `Papers.«arxiv-2404.02055».IsTrihamiltonianStructure2D`: bihamiltonian and tri-Hamiltonian
  pencils.
* `Papers.«arxiv-2404.02055».logCanonicalBracket`,
  `Papers.«arxiv-2404.02055».isPoissonBracket_logCanonicalBracket`,
  `Papers.«arxiv-2404.02055».isTranslationInvariantBracket2D_logCanonicalBracket`: log-canonical
  Poisson brackets on `MvPolynomial σ K`, Jacobi identity from skew-symmetry, linear-combination
  closure, and 2D translation invariance.

## Source correspondence

* Translation-invariant Poisson brackets (`\label{traninvariant}`):
  `IsTranslationInvariantBracket`, `IsTranslationInvariantBracket2D`.
* Definition 2.1 (`\label{definition}`): `IsHamiltonianStructure`, `IsHamiltonianStructure2D`,
  `isHamiltonianStructure_iff_generators`, `isHamiltonianStructure2D_iff_generators`.
* Definition 2.2: `IsBihamiltonianStructure`, `IsBihamiltonianStructure2D`,
  `isBihamiltonianStructure_of_hamiltonian`, `isBihamiltonianStructure2D_of_hamiltonian`,
  `IsTrihamiltonianStructure2D`, `isTrihamiltonianStructure2D_of_hamiltonian`.
* Log-canonical Poisson brackets (`\label{equ:poisson1}`): `logCanonicalBracket`,
  `isPoissonBracket_logCanonicalBracket`, `isBihamiltonianStructure2D_logCanonical`,
  `isTrihamiltonianStructure2D_logCanonical`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2404_02055

section TranslationInvariantBrackets

/-- A `K`-bilinear bracket on `MvPolynomial (α × (Fin d → ℤ)) K` is translation-invariant if
$\{\Lambda_i^p(f), \Lambda_i^p(g)\} = \Lambda_i^p(\{f, g\})$ for all $i$ and $p$. -/
def IsTranslationInvariantBracket (K : Type*) [CommRing K] {α : Type*} {d : ℕ}
    (B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K) : Prop :=
  ∀ (i : Fin d) (p : ℤ) (f g : MvPolynomial (α × (Fin d → ℤ)) K),
    B (shiftAlgEquiv K i p f) (shiftAlgEquiv K i p g) = shiftAlgEquiv K i p (B f g)

theorem isTranslationInvariantBracket_def (K : Type*) [CommRing K] {α : Type*} {d : ℕ}
    (B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K) :
    IsTranslationInvariantBracket K B =
      ∀ (i : Fin d) (p : ℤ) (f g : MvPolynomial (α × (Fin d → ℤ)) K),
        B (shiftAlgEquiv K i p f) (shiftAlgEquiv K i p g) = shiftAlgEquiv K i p (B f g) := by rfl

@[simp]
theorem isTranslationInvariantBracket_iff (K : Type*) [CommRing K] {α : Type*} {d : ℕ}
    (B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K) :
    IsTranslationInvariantBracket K B ↔
      ∀ (i : Fin d) (p : ℤ) (f g : MvPolynomial (α × (Fin d → ℤ)) K),
        B (shiftAlgEquiv K i p f) (shiftAlgEquiv K i p g) = shiftAlgEquiv K i p (B f g) :=
  Iff.rfl

/-- A translation-invariant bracket commutes with arbitrary lattice translations $\Lambda^v$. -/
theorem IsTranslationInvariantBracket.lattice {K : Type*} [CommRing K] {α : Type*} {d : ℕ}
    {B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K}
    (hT : IsTranslationInvariantBracket K B) (v : Fin d → ℤ)
    (f g : MvPolynomial (α × (Fin d → ℤ)) K) :
    B (shiftLatticeAlgEquiv K v f) (shiftLatticeAlgEquiv K v g) =
      shiftLatticeAlgEquiv K v (B f g) := by
  rw [shiftLatticeAlgEquiv_eq_fold, shiftLatticeAlgEquiv_eq_fold, shiftLatticeAlgEquiv_eq_fold]
  have hfold : ∀ (l : List (Fin d)) (u w : MvPolynomial (α × (Fin d → ℤ)) K),
      B (l.foldr (fun i acc ↦ shiftAlgEquiv K i (v i) acc) u)
        (l.foldr (fun i acc ↦ shiftAlgEquiv K i (v i) acc) w) =
        l.foldr (fun i acc ↦ shiftAlgEquiv K i (v i) acc) (B u w) := by
    intro l
    induction l with
    | nil => intro u w; rfl
    | cons i l ih =>
      intro u w
      simp only [List.foldr_cons, hT i (v i), ih]
  exact hfold (List.finRange d) f g

/-- Translation invariance for a `K`-bilinear bracket on `MvPolynomial (ℤ × ℤ) K`. -/
def IsTranslationInvariantBracket2D (K : Type*) [CommRing K]
    (B : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) :
    Prop :=
  ∀ (dl dn : ℤ) (f g : MvPolynomial (ℤ × ℤ) K),
    B (shift2DAlgEquiv K dl dn f) (shift2DAlgEquiv K dl dn g) = shift2DAlgEquiv K dl dn (B f g)

theorem isTranslationInvariantBracket2D_def (K : Type*) [CommRing K]
    (B : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) :
    IsTranslationInvariantBracket2D K B =
      ∀ (dl dn : ℤ) (f g : MvPolynomial (ℤ × ℤ) K),
        B (shift2DAlgEquiv K dl dn f) (shift2DAlgEquiv K dl dn g) =
          shift2DAlgEquiv K dl dn (B f g) := by rfl

@[simp]
theorem isTranslationInvariantBracket2D_iff (K : Type*) [CommRing K]
    (B : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) :
    IsTranslationInvariantBracket2D K B ↔
      ∀ (dl dn : ℤ) (f g : MvPolynomial (ℤ × ℤ) K),
        B (shift2DAlgEquiv K dl dn f) (shift2DAlgEquiv K dl dn g) =
          shift2DAlgEquiv K dl dn (B f g) :=
  Iff.rfl

end TranslationInvariantBrackets

section HamiltonianStructures

/-- Definition 2.1 (`\label{definition}`): `B` is a Hamiltonian structure of the discrete system
`Z` if `B` is a translation-invariant Poisson bracket and `diffEqIdeal K Z` is a Poisson ideal
of `B`, i.e. $\{J_Z, \mathcal{R}\} \subseteq J_Z$. -/
def IsHamiltonianStructure (K : Type*) [CommRing K] {α ι : Type*} {d : ℕ}
    (Z : ι → MvPolynomial (α × (Fin d → ℤ)) K)
    (B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K) : Prop :=
  B.IsPoissonBracket ∧ IsTranslationInvariantBracket K B ∧ B.IsPoissonIdeal (diffEqIdeal K Z)

theorem isHamiltonianStructure_def (K : Type*) [CommRing K] {α ι : Type*} {d : ℕ}
    (Z : ι → MvPolynomial (α × (Fin d → ℤ)) K)
    (B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K) :
    IsHamiltonianStructure K Z B =
      (B.IsPoissonBracket ∧ IsTranslationInvariantBracket K B ∧
        B.IsPoissonIdeal (diffEqIdeal K Z)) := by rfl

private theorem bracket_shift_generator_X_mem {K : Type*} [CommRing K] {α ι : Type*} {d : ℕ}
    (Z : ι → MvPolynomial (α × (Fin d → ℤ)) K)
    {B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K}
    (hB : B.IsPoissonBracket) (hT : IsTranslationInvariantBracket K B)
    (hgen : ∀ (r : ι) (x : α × (Fin d → ℤ)),
      B (Z r) (MvPolynomial.X x) ∈ diffEqIdeal K Z)
    (r : ι) (v : Fin d → ℤ) (x : α × (Fin d → ℤ)) :
    B (MvPolynomial.X x) (shiftLatticeAlgEquiv K v (Z r)) ∈ diffEqIdeal K Z := by
  have hx : MvPolynomial.X x =
      shiftLatticeAlgEquiv K v (MvPolynomial.X ((shiftLattice v).symm x)) := by simp
  rw [hx, hT.lattice v, hB.skew, map_neg]
  exact (diffEqIdeal K Z).neg_mem
    ((isTranslationInvariantIdeal_diffEqIdeal K Z).mem_shiftLattice v
      (hgen r ((shiftLattice v).symm x)))

private theorem bracket_mem_of_forall_X {K : Type*} [CommRing K] {α ι : Type*} {d : ℕ}
    (Z : ι → MvPolynomial (α × (Fin d → ℤ)) K)
    {B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K}
    (hB : B.IsPoissonBracket) {g : MvPolynomial (α × (Fin d → ℤ)) K}
    (hgX : ∀ x : α × (Fin d → ℤ), B (MvPolynomial.X x) g ∈ diffEqIdeal K Z)
    (f : MvPolynomial (α × (Fin d → ℤ)) K) :
    B f g ∈ diffEqIdeal K Z := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, hB.apply_algebraMap_left]
    exact (diffEqIdeal K Z).zero_mem
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply]
    exact (diffEqIdeal K Z).add_mem ih₁ ih₂
  | mul_X p x ih =>
    rw [hB.leibniz_left]
    exact (diffEqIdeal K Z).add_mem
      ((diffEqIdeal K Z).mul_mem_left p (hgX x))
      ((diffEqIdeal K Z).mul_mem_right (MvPolynomial.X x) ih)

/-- Generator criterion: a translation-invariant Poisson bracket `B` is a Hamiltonian structure
of `Z` if and only if `{Z_r, X_x} ∈ J_Z` for every equation `Z_r` and variable `X_x`. -/
theorem isHamiltonianStructure_iff_generators {K : Type*} [CommRing K] {α ι : Type*} {d : ℕ}
    (Z : ι → MvPolynomial (α × (Fin d → ℤ)) K)
    {B : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K}
    (hB : B.IsPoissonBracket) (hT : IsTranslationInvariantBracket K B) :
    IsHamiltonianStructure K Z B ↔
      ∀ (r : ι) (x : α × (Fin d → ℤ)), B (Z r) (MvPolynomial.X x) ∈ diffEqIdeal K Z := by
  refine ⟨fun hH r x ↦ ?_, fun hgen ↦ ⟨hB, hT, ?_⟩⟩
  · rw [hB.skew]
    exact (diffEqIdeal K Z).neg_mem
      (LinearMap.isPoissonIdeal_iff B (diffEqIdeal K Z) |>.mp hH.2.2
        (MvPolynomial.X x) (Z r) (mem_diffEqIdeal_self K Z r))
  · rw [diffEqIdeal_def, hB.isPoissonIdeal_span_iff]
    rintro f _ ⟨r, v, rfl⟩
    rw [← diffEqIdeal_def]
    exact bracket_mem_of_forall_X Z hB (bracket_shift_generator_X_mem Z hB hT hgen r v) f

/-- Two-dimensional Hamiltonian structure on `MvPolynomial (ℤ × ℤ) K`. -/
def IsHamiltonianStructure2D (K : Type*) [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    (B : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) :
    Prop :=
  B.IsPoissonBracket ∧ IsTranslationInvariantBracket2D K B ∧ B.IsPoissonIdeal (diffEqIdeal2D K Z)

theorem isHamiltonianStructure2D_def (K : Type*) [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    (B : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) :
    IsHamiltonianStructure2D K Z B =
      (B.IsPoissonBracket ∧ IsTranslationInvariantBracket2D K B ∧
        B.IsPoissonIdeal (diffEqIdeal2D K Z)) := by rfl

private theorem bracket2D_shift_generator_X_mem {K : Type*} [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    {B : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K}
    (hB : B.IsPoissonBracket) (hT : IsTranslationInvariantBracket2D K B)
    (hgen : ∀ (r : ι) (x : ℤ × ℤ), B (Z r) (MvPolynomial.X x) ∈ diffEqIdeal2D K Z)
    (r : ι) (dl dn : ℤ) (x : ℤ × ℤ) :
    B (MvPolynomial.X x) (shift2DAlgEquiv K dl dn (Z r)) ∈ diffEqIdeal2D K Z := by
  have hx : MvPolynomial.X x =
      shift2DAlgEquiv K dl dn (MvPolynomial.X ((shiftCoord2D dl dn).symm x)) := by
    rw [shiftCoord2D_symm, shiftCoord2D_apply, shift2DAlgEquiv_X]
    have h1 : x.1 + -dl + dl = x.1 := by ring
    have h2 : x.2 + -dn + dn = x.2 := by ring
    rw [h1, h2]
  rw [hx, hT dl dn, hB.skew, map_neg]
  exact (diffEqIdeal2D K Z).neg_mem
    ((isTranslationInvariantIdeal2D_diffEqIdeal2D K Z).mem_shift dl dn
      (hgen r ((shiftCoord2D dl dn).symm x)))

private theorem bracket2D_mem_of_forall_X {K : Type*} [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    {B : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K}
    (hB : B.IsPoissonBracket) {g : MvPolynomial (ℤ × ℤ) K}
    (hgX : ∀ x : ℤ × ℤ, B (MvPolynomial.X x) g ∈ diffEqIdeal2D K Z)
    (f : MvPolynomial (ℤ × ℤ) K) :
    B f g ∈ diffEqIdeal2D K Z := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, hB.apply_algebraMap_left]
    exact (diffEqIdeal2D K Z).zero_mem
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, LinearMap.add_apply]
    exact (diffEqIdeal2D K Z).add_mem ih₁ ih₂
  | mul_X p x ih =>
    rw [hB.leibniz_left]
    exact (diffEqIdeal2D K Z).add_mem
      ((diffEqIdeal2D K Z).mul_mem_left p (hgX x))
      ((diffEqIdeal2D K Z).mul_mem_right (MvPolynomial.X x) ih)

/-- Two-dimensional generator criterion: a translation-invariant Poisson bracket `B` on
`MvPolynomial (ℤ × ℤ) K` is a Hamiltonian structure of `Z` if and only if
`{Z_r, X_x} ∈ J_Z` for all `r` and `x`. -/
theorem isHamiltonianStructure2D_iff_generators {K : Type*} [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    {B : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K}
    (hB : B.IsPoissonBracket) (hT : IsTranslationInvariantBracket2D K B) :
    IsHamiltonianStructure2D K Z B ↔
      ∀ (r : ι) (x : ℤ × ℤ), B (Z r) (MvPolynomial.X x) ∈ diffEqIdeal2D K Z := by
  refine ⟨fun hH r x ↦ ?_, fun hgen ↦ ⟨hB, hT, ?_⟩⟩
  · rw [hB.skew]
    exact (diffEqIdeal2D K Z).neg_mem
      (LinearMap.isPoissonIdeal_iff B (diffEqIdeal2D K Z) |>.mp hH.2.2
        (MvPolynomial.X x) (Z r) (mem_diffEqIdeal2D_self K Z r))
  · rw [diffEqIdeal2D_def, hB.isPoissonIdeal_span_iff]
    rintro f _ ⟨r, dl, dn, rfl⟩
    rw [← diffEqIdeal2D_def]
    exact bracket2D_mem_of_forall_X Z hB (bracket2D_shift_generator_X_mem Z hB hT hgen r dl dn) f

/-- Definition 2.2: `(B₁, B₂)` is a bihamiltonian structure of the discrete system `Z` if every
pencil `B₂ - c • B₁` (`c ∈ K`) is a Hamiltonian structure of `Z`. -/
def IsBihamiltonianStructure (K : Type*) [CommRing K] {α ι : Type*} {d : ℕ}
    (Z : ι → MvPolynomial (α × (Fin d → ℤ)) K)
    (B₁ B₂ : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K) : Prop :=
  ∀ c : K, IsHamiltonianStructure K Z (B₂ - c • B₁)

theorem isBihamiltonianStructure_def (K : Type*) [CommRing K] {α ι : Type*} {d : ℕ}
    (Z : ι → MvPolynomial (α × (Fin d → ℤ)) K)
    (B₁ B₂ : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K) :
    IsBihamiltonianStructure K Z B₁ B₂ =
      ∀ c : K, IsHamiltonianStructure K Z (B₂ - c • B₁) := by rfl

theorem isBihamiltonianStructure_of_hamiltonian {K : Type*} [CommRing K] {α ι : Type*} {d : ℕ}
    {Z : ι → MvPolynomial (α × (Fin d → ℤ)) K}
    {B₁ B₂ : MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K]
      MvPolynomial (α × (Fin d → ℤ)) K →ₗ[K] MvPolynomial (α × (Fin d → ℤ)) K}
    (h₁ : IsHamiltonianStructure K Z B₁) (h₂ : IsHamiltonianStructure K Z B₂)
    (hcomp : ∀ c : K, (B₂ - c • B₁).IsPoissonBracket) :
    IsBihamiltonianStructure K Z B₁ B₂ := by
  intro c
  refine ⟨hcomp c, fun i p f g ↦ ?_, (LinearMap.isPoissonIdeal_iff _ _).mpr fun f g hg ↦ ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      h₁.2.1 i p f g, h₂.2.1 i p f g]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, MvPolynomial.smul_eq_C_mul]
    exact (diffEqIdeal K Z).sub_mem
      ((LinearMap.isPoissonIdeal_iff _ _).mp h₂.2.2 f g hg)
      ((diffEqIdeal K Z).mul_mem_left (MvPolynomial.C c)
        ((LinearMap.isPoissonIdeal_iff _ _).mp h₁.2.2 f g hg))

/-- Two-dimensional bihamiltonian structure on `MvPolynomial (ℤ × ℤ) K`. -/
def IsBihamiltonianStructure2D (K : Type*) [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    (B₁ B₂ : MvPolynomial (ℤ × ℤ) K →ₗ[K]
      MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) : Prop :=
  ∀ c : K, IsHamiltonianStructure2D K Z (B₂ - c • B₁)

theorem isBihamiltonianStructure2D_def (K : Type*) [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    (B₁ B₂ : MvPolynomial (ℤ × ℤ) K →ₗ[K]
      MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) :
    IsBihamiltonianStructure2D K Z B₁ B₂ =
      ∀ c : K, IsHamiltonianStructure2D K Z (B₂ - c • B₁) := by rfl

theorem isBihamiltonianStructure2D_of_hamiltonian {K : Type*} [CommRing K] {ι : Type*}
    {Z : ι → MvPolynomial (ℤ × ℤ) K}
    {B₁ B₂ : MvPolynomial (ℤ × ℤ) K →ₗ[K]
      MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K}
    (h₁ : IsHamiltonianStructure2D K Z B₁) (h₂ : IsHamiltonianStructure2D K Z B₂)
    (hcomp : ∀ c : K, (B₂ - c • B₁).IsPoissonBracket) :
    IsBihamiltonianStructure2D K Z B₁ B₂ := by
  intro c
  refine ⟨hcomp c, fun dl dn f g ↦ ?_, (LinearMap.isPoissonIdeal_iff _ _).mpr fun f g hg ↦ ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
      h₁.2.1 dl dn f g, h₂.2.1 dl dn f g]
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, MvPolynomial.smul_eq_C_mul]
    exact (diffEqIdeal2D K Z).sub_mem
      ((LinearMap.isPoissonIdeal_iff _ _).mp h₂.2.2 f g hg)
      ((diffEqIdeal2D K Z).mul_mem_left (MvPolynomial.C c)
        ((LinearMap.isPoissonIdeal_iff _ _).mp h₁.2.2 f g hg))

/-- Three-bracket tri-Hamiltonian structure on `MvPolynomial (ℤ × ℤ) K`: every linear
combination `c₁ • B₁ + c₂ • B₂ + c₃ • B₃` is a Hamiltonian structure of `Z`. -/
def IsTrihamiltonianStructure2D (K : Type*) [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    (B₁ B₂ B₃ : MvPolynomial (ℤ × ℤ) K →ₗ[K]
      MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) : Prop :=
  ∀ c₁ c₂ c₃ : K, IsHamiltonianStructure2D K Z (c₁ • B₁ + c₂ • B₂ + c₃ • B₃)

theorem isTrihamiltonianStructure2D_def (K : Type*) [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K)
    (B₁ B₂ B₃ : MvPolynomial (ℤ × ℤ) K →ₗ[K]
      MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K) :
    IsTrihamiltonianStructure2D K Z B₁ B₂ B₃ =
      ∀ c₁ c₂ c₃ : K, IsHamiltonianStructure2D K Z (c₁ • B₁ + c₂ • B₂ + c₃ • B₃) := by rfl

theorem isTrihamiltonianStructure2D_of_hamiltonian {K : Type*} [CommRing K] {ι : Type*}
    {Z : ι → MvPolynomial (ℤ × ℤ) K}
    {B₁ B₂ B₃ : MvPolynomial (ℤ × ℤ) K →ₗ[K]
      MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K}
    (h₁ : IsHamiltonianStructure2D K Z B₁) (h₂ : IsHamiltonianStructure2D K Z B₂)
    (h₃ : IsHamiltonianStructure2D K Z B₃)
    (hcomp : ∀ c₁ c₂ c₃ : K, (c₁ • B₁ + c₂ • B₂ + c₃ • B₃).IsPoissonBracket) :
    IsTrihamiltonianStructure2D K Z B₁ B₂ B₃ := by
  intro c₁ c₂ c₃
  refine ⟨hcomp c₁ c₂ c₃, fun dl dn f g ↦ ?_,
    (LinearMap.isPoissonIdeal_iff _ _).mpr fun f g hg ↦ ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      h₁.2.1 dl dn f g, h₂.2.1 dl dn f g, h₃.2.1 dl dn f g]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, MvPolynomial.smul_eq_C_mul]
    exact (diffEqIdeal2D K Z).add_mem
      ((diffEqIdeal2D K Z).add_mem
        ((diffEqIdeal2D K Z).mul_mem_left (MvPolynomial.C c₁)
          ((LinearMap.isPoissonIdeal_iff _ _).mp h₁.2.2 f g hg))
        ((diffEqIdeal2D K Z).mul_mem_left (MvPolynomial.C c₂)
          ((LinearMap.isPoissonIdeal_iff _ _).mp h₂.2.2 f g hg)))
      ((diffEqIdeal2D K Z).mul_mem_left (MvPolynomial.C c₃)
        ((LinearMap.isPoissonIdeal_iff _ _).mp h₃.2.2 f g hg))

/-- Non-vacuity check: the zero bracket is a Hamiltonian structure for any system `Z`. -/
theorem isHamiltonianStructure_zero (K : Type*) [CommRing K] {α ι : Type*} {d : ℕ}
    (Z : ι → MvPolynomial (α × (Fin d → ℤ)) K) :
    IsHamiltonianStructure K Z 0 :=
  ⟨LinearMap.isPoissonBracket_zero, fun _ _ _ _ ↦ (map_zero _).symm,
    (LinearMap.isPoissonIdeal_iff _ _).mpr fun _ _ _ ↦ (diffEqIdeal K Z).zero_mem⟩

/-- Non-vacuity check: the zero bracket is a 2D Hamiltonian structure for any system `Z`. -/
theorem isHamiltonianStructure2D_zero (K : Type*) [CommRing K] {ι : Type*}
    (Z : ι → MvPolynomial (ℤ × ℤ) K) :
    IsHamiltonianStructure2D K Z 0 :=
  ⟨LinearMap.isPoissonBracket_zero, fun _ _ _ _ ↦ (map_zero _).symm,
    (LinearMap.isPoissonIdeal_iff _ _).mpr fun _ _ _ ↦ (diffEqIdeal2D K Z).zero_mem⟩

end HamiltonianStructures

section LogCanonicalBrackets

/-- The log-canonical polynomial biderivation on `MvPolynomial σ K` determined by a scalar matrix
`p : σ → σ → K`, sending `(X i, X j)` to `C (p i j) * X i * X j`. -/
noncomputable def logCanonicalBracket (K σ : Type*) [CommRing K] (p : σ → σ → K) :
    MvPolynomial σ K →ₗ[K] MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
  MvPolynomial.polyBiderivation
    fun i j ↦ MvPolynomial.C (p i j) * MvPolynomial.X i * MvPolynomial.X j

theorem logCanonicalBracket_def (K σ : Type*) [CommRing K] (p : σ → σ → K) :
    logCanonicalBracket K σ p =
      MvPolynomial.polyBiderivation fun i j ↦
        MvPolynomial.C (p i j) * MvPolynomial.X i * MvPolynomial.X j := by rfl

@[simp]
theorem logCanonicalBracket_X_X {K σ : Type*} [CommRing K] (p : σ → σ → K) (i j : σ) :
    logCanonicalBracket K σ p (MvPolynomial.X i) (MvPolynomial.X j) =
      MvPolynomial.C (p i j) * MvPolynomial.X i * MvPolynomial.X j := by
  rw [logCanonicalBracket_def, MvPolynomial.polyBiderivation_X_X]

theorem logCanonicalBracket_mul_left {K σ : Type*} [CommRing K] (p : σ → σ → K)
    (f₁ f₂ g : MvPolynomial σ K) :
    logCanonicalBracket K σ p (f₁ * f₂) g =
      logCanonicalBracket K σ p f₁ g * f₂ + f₁ * logCanonicalBracket K σ p f₂ g := by
  rw [logCanonicalBracket_def, MvPolynomial.polyBiderivation_mul_left]

theorem logCanonicalBracket_mul_right {K σ : Type*} [CommRing K] (p : σ → σ → K)
    (f g₁ g₂ : MvPolynomial σ K) :
    logCanonicalBracket K σ p f (g₁ * g₂) =
      logCanonicalBracket K σ p f g₁ * g₂ + g₁ * logCanonicalBracket K σ p f g₂ := by
  rw [logCanonicalBracket_def, MvPolynomial.polyBiderivation_mul_right]

/-- Every alternating (`p i i = 0`) and skew-symmetric (`p i j = -p j i`) scalar matrix defines
a Poisson bracket `logCanonicalBracket K σ p` on `MvPolynomial σ K` (`\label{equ:poisson1}`). -/
theorem isPoissonBracket_logCanonicalBracket {K σ : Type*} [CommRing K] (p : σ → σ → K)
    (hdiag : ∀ i : σ, p i i = 0) (hskew : ∀ i j : σ, p i j = -p j i) :
    (logCanonicalBracket K σ p).IsPoissonBracket := by
  rw [logCanonicalBracket_def, MvPolynomial.isPoissonBracket_polyBiderivation_iff]
  refine ⟨fun i ↦ by simp [hdiag i], fun i j ↦ ?_, fun i j k ↦ ?_⟩
  · rw [hskew i j, map_neg]
    ring
  · have hterm : ∀ a b c : σ,
        MvPolynomial.polyBiderivation
            (fun u v ↦ MvPolynomial.C (p u v) * MvPolynomial.X u * MvPolynomial.X v)
            (MvPolynomial.X a)
            (MvPolynomial.C (p b c) * MvPolynomial.X b * MvPolynomial.X c) =
          MvPolynomial.C (p b c * (p a b + p a c)) *
            MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c := by
      intro a b c
      rw [mul_assoc (MvPolynomial.C (p b c)), MvPolynomial.polyBiderivation_mul_right,
        MvPolynomial.polyBiderivation_C_right, zero_mul, zero_add,
        MvPolynomial.polyBiderivation_mul_right, MvPolynomial.polyBiderivation_X_X,
        MvPolynomial.polyBiderivation_X_X]
      simp only [map_add, map_mul]
      ring
    rw [hterm i j k, hterm j k i, hterm k i j]
    have hcoeff :
        p j k * (p i j + p i k) + p k i * (p j k + p j i) + p i j * (p k i + p k j) = 0 := by
      rw [hskew j i, hskew k i, hskew k j]
      ring
    have hsum :
        MvPolynomial.C (p j k * (p i j + p i k)) *
            MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k +
          MvPolynomial.C (p k i * (p j k + p j i)) *
            MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X i +
          MvPolynomial.C (p i j * (p k i + p k j)) *
            MvPolynomial.X k * MvPolynomial.X i * MvPolynomial.X j =
          MvPolynomial.C (p j k * (p i j + p i k) + p k i * (p j k + p j i) +
            p i j * (p k i + p k j)) *
            (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k) := by
      simp only [map_add]
      ring
    rw [hsum, hcoeff, map_zero, zero_mul]

/-- Linear combinations of log-canonical brackets are log-canonical. -/
theorem logCanonicalBracket_sub_smul {K σ : Type*} [CommRing K] (c : K) (p₁ p₂ : σ → σ → K) :
    logCanonicalBracket K σ p₂ - c • logCanonicalBracket K σ p₁ =
      logCanonicalBracket K σ (fun i j ↦ p₂ i j - c * p₁ i j) := by
  rw [logCanonicalBracket_def K σ (fun i j ↦ p₂ i j - c * p₁ i j)]
  refine (MvPolynomial.eq_polyBiderivation_of_biderivation
    (B := logCanonicalBracket K σ p₂ - c • logCanonicalBracket K σ p₁)
    (fun i j ↦ MvPolynomial.C (p₂ i j - c * p₁ i j) * MvPolynomial.X i * MvPolynomial.X j)
    (fun f₁ f₂ g ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, logCanonicalBracket_mul_left,
        smul_add, MvPolynomial.smul_eq_C_mul]
      ring)
    (fun f g₁ g₂ ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, logCanonicalBracket_mul_right,
        smul_add, MvPolynomial.smul_eq_C_mul]
      ring)
    (fun i j ↦ by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, logCanonicalBracket_X_X,
        MvPolynomial.smul_eq_C_mul, map_sub, map_mul]
      ring))

theorem logCanonicalBracket_linear_comb3 {K σ : Type*} [CommRing K] (c₁ c₂ c₃ : K)
    (p₁ p₂ p₃ : σ → σ → K) :
    c₁ • logCanonicalBracket K σ p₁ + c₂ • logCanonicalBracket K σ p₂ +
        c₃ • logCanonicalBracket K σ p₃ =
      logCanonicalBracket K σ (fun i j ↦ c₁ * p₁ i j + c₂ * p₂ i j + c₃ * p₃ i j) := by
  rw [logCanonicalBracket_def K σ (fun i j ↦ c₁ * p₁ i j + c₂ * p₂ i j + c₃ * p₃ i j)]
  refine (MvPolynomial.eq_polyBiderivation_of_biderivation
    (B := c₁ • logCanonicalBracket K σ p₁ + c₂ • logCanonicalBracket K σ p₂ +
      c₃ • logCanonicalBracket K σ p₃)
    (fun i j ↦ MvPolynomial.C (c₁ * p₁ i j + c₂ * p₂ i j + c₃ * p₃ i j) *
      MvPolynomial.X i * MvPolynomial.X j)
    (fun f₁ f₂ g ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, logCanonicalBracket_mul_left,
        smul_add, MvPolynomial.smul_eq_C_mul]
      ring)
    (fun f g₁ g₂ ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, logCanonicalBracket_mul_right,
        smul_add, MvPolynomial.smul_eq_C_mul]
      ring)
    (fun i j ↦ by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, logCanonicalBracket_X_X,
        MvPolynomial.smul_eq_C_mul, map_add, map_mul]
      ring))

/-- Compatibility of `logCanonicalBracket` with lattice-shift automorphisms on `ℤ × ℤ` whenever
`p` is translation-invariant. -/
theorem isTranslationInvariantBracket2D_logCanonicalBracket {K : Type*} [CommRing K]
    (p : (ℤ × ℤ) → (ℤ × ℤ) → K)
    (hp : ∀ dl dn u v, p (u.1 + dl, u.2 + dn) (v.1 + dl, v.2 + dn) = p u v) :
    IsTranslationInvariantBracket2D K (logCanonicalBracket K (ℤ × ℤ) p) := by
  intro dl dn
  let e := shift2DAlgEquiv K dl dn
  let B' : MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K →ₗ[K] MvPolynomial (ℤ × ℤ) K :=
    { toFun := fun f ↦
        { toFun := fun g ↦ e.symm (logCanonicalBracket K (ℤ × ℤ) p (e f) (e g))
          map_add' := fun g₁ g₂ ↦ by simp only [map_add]
          map_smul' := fun c g ↦ by simp only [map_smul, RingHom.id_apply] }
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun g ↦ by simp only [map_add, LinearMap.add_apply]; rfl
      map_smul' := fun c f ↦ LinearMap.ext fun g ↦ by
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply]; rfl }
  have hB' : B' = logCanonicalBracket K (ℤ × ℤ) p := by
    rw [logCanonicalBracket_def]
    refine MvPolynomial.eq_polyBiderivation_of_biderivation (B := B')
      (fun u v ↦ MvPolynomial.C (p u v) * MvPolynomial.X u * MvPolynomial.X v) ?_ ?_ ?_
    · intro f₁ f₂ g
      simp only [B', LinearMap.coe_mk, AddHom.coe_mk, map_mul, logCanonicalBracket_mul_left,
        map_add, AlgEquiv.symm_apply_apply]
    · intro f g₁ g₂
      simp only [B', LinearMap.coe_mk, AddHom.coe_mk, map_mul, logCanonicalBracket_mul_right,
        map_add, AlgEquiv.symm_apply_apply]
    · rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
      change (shift2DAlgEquiv K dl dn).symm
          (logCanonicalBracket K (ℤ × ℤ) p
            (shift2DAlgEquiv K dl dn (MvPolynomial.X (u₁, u₂)))
            (shift2DAlgEquiv K dl dn (MvPolynomial.X (v₁, v₂)))) = _
      rw [shift2DAlgEquiv_X, shift2DAlgEquiv_X, logCanonicalBracket_X_X, shift2DAlgEquiv_symm,
        map_mul, map_mul, shift2DAlgEquiv_C, shift2DAlgEquiv_X, shift2DAlgEquiv_X,
        hp dl dn (u₁, u₂) (v₁, v₂)]
      have h1 : u₁ + dl + -dl = u₁ := by ring
      have h2 : u₂ + dn + -dn = u₂ := by ring
      have h3 : v₁ + dl + -dl = v₁ := by ring
      have h4 : v₂ + dn + -dn = v₂ := by ring
      rw [h1, h2, h3, h4]
  intro f g
  have hfg := LinearMap.congr_fun (LinearMap.congr_fun hB' f) g
  have heq : e (B' f g) = e (logCanonicalBracket K (ℤ × ℤ) p f g) := congrArg e hfg
  simpa only [B', LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply] using heq

theorem isBihamiltonianStructure2D_logCanonical {K : Type*} [CommRing K] {ι : Type*}
    {Z : ι → MvPolynomial (ℤ × ℤ) K} {p₁ p₂ : (ℤ × ℤ) → (ℤ × ℤ) → K}
    (hdiag₁ : ∀ u, p₁ u u = 0) (hskew₁ : ∀ u v, p₁ u v = -p₁ v u)
    (hdiag₂ : ∀ u, p₂ u u = 0) (hskew₂ : ∀ u v, p₂ u v = -p₂ v u)
    (h₁ : IsHamiltonianStructure2D K Z (logCanonicalBracket K (ℤ × ℤ) p₁))
    (h₂ : IsHamiltonianStructure2D K Z (logCanonicalBracket K (ℤ × ℤ) p₂)) :
    IsBihamiltonianStructure2D K Z
      (logCanonicalBracket K (ℤ × ℤ) p₁) (logCanonicalBracket K (ℤ × ℤ) p₂) := by
  refine isBihamiltonianStructure2D_of_hamiltonian h₁ h₂ fun c ↦ ?_
  rw [logCanonicalBracket_sub_smul]
  exact isPoissonBracket_logCanonicalBracket _
    (fun u ↦ by simp [hdiag₁ u, hdiag₂ u])
    (fun u v ↦ by rw [hskew₁ u v, hskew₂ u v]; ring)

theorem isTrihamiltonianStructure2D_logCanonical {K : Type*} [CommRing K] {ι : Type*}
    {Z : ι → MvPolynomial (ℤ × ℤ) K} {p₁ p₂ p₃ : (ℤ × ℤ) → (ℤ × ℤ) → K}
    (hdiag₁ : ∀ u, p₁ u u = 0) (hskew₁ : ∀ u v, p₁ u v = -p₁ v u)
    (hdiag₂ : ∀ u, p₂ u u = 0) (hskew₂ : ∀ u v, p₂ u v = -p₂ v u)
    (hdiag₃ : ∀ u, p₃ u u = 0) (hskew₃ : ∀ u v, p₃ u v = -p₃ v u)
    (h₁ : IsHamiltonianStructure2D K Z (logCanonicalBracket K (ℤ × ℤ) p₁))
    (h₂ : IsHamiltonianStructure2D K Z (logCanonicalBracket K (ℤ × ℤ) p₂))
    (h₃ : IsHamiltonianStructure2D K Z (logCanonicalBracket K (ℤ × ℤ) p₃)) :
    IsTrihamiltonianStructure2D K Z
      (logCanonicalBracket K (ℤ × ℤ) p₁) (logCanonicalBracket K (ℤ × ℤ) p₂)
      (logCanonicalBracket K (ℤ × ℤ) p₃) := by
  refine isTrihamiltonianStructure2D_of_hamiltonian h₁ h₂ h₃ fun c₁ c₂ c₃ ↦ ?_
  rw [logCanonicalBracket_linear_comb3]
  exact isPoissonBracket_logCanonicalBracket _
    (fun u ↦ by simp [hdiag₁ u, hdiag₂ u, hdiag₃ u])
    (fun u v ↦ by rw [hskew₁ u v, hskew₂ u v, hskew₃ u v]; ring)

end LogCanonicalBrackets

end Papers.arxiv_2404_02055
