module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shilei Fan, Mamateli Kadir, Peishan Li,
   "The structure of tiles in $\mathbb{Z}_{p^n}\times \mathbb{Z}_q$ and $\mathbb{Z}_{p^n}\times
   \mathbb{Z}_p$", arXiv:2411.02696, https://arxiv.org/abs/2411.02696v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Combinatorics.IntegerTiling.ArrayCoord
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Complement

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Core Definitions for Tiles in $\mathbb{Z}_{p^n} \times \mathbb{Z}_q$ and
  $\mathbb{Z}_{p^n} \times \mathbb{Z}_p$

This module sets up the shared canonical definitions and `@[simp]`/`_def`/`_iff` APIs for
formalizing Fan–Kadir–Li (2024), arXiv:2411.02696v1:
* `Papers.arxiv_2411_02696.fugledeConjecture`: background reference to Fuglede's conjecture.
* `Papers.arxiv_2411_02696.IsTilingPair`: tiling pairs in finite abelian groups via
  `AddSubgroup.IsComplement`.
* `Papers.arxiv_2411_02696.fourierTransform`, `indicatorFourier`, `fourierZeroSet`: finite
  abelian group Fourier transform and its zero set $\mathcal{Z}_A$.
* `Papers.arxiv_2411_02696.rootRelationModule`: the $\mathbb{Z}$-module $\mathcal{M}_m$ of
  vanishing integer linear combinations of $m$-th roots of unity.
* `Papers.arxiv_2411_02696.levelModSet`, `descendantCount`, `IsPHomogeneousWith`,
  `IsPHomogeneous`, `toDigitSeq`, `ofDigitSeq`: finite $p$-homogeneous trees $\mathcal{T}_C$ and
  $p$-homogeneous subsets of $\mathbb{Z}/p^n\mathbb{Z}$.
* `Papers.arxiv_2411_02696.prodChar`, `prodZeroSet`, `cyclicBranchSet`, `prodBranchSet`,
  `prodSlice`: explicit product characters, zero sets, branch-level index sets
  $\mathcal{I}_\Omega$, and slices $\Omega_j$.
* `Papers.arxiv_2411_02696.zpInnerProd`, `zpPlane`, `zpUnitSmul`, `zpSim`, `gammaOmega`,
  `tiltedMultiset`, `tiltedSet`, `congrSliceLiteral`, `congrSlice`: inner product, planes
  $H(\mathbf{d}, t)$, minimal off-branch index $\gamma_\Omega$, tilted set $\widetilde{\Omega}$,
  and congruent slices $\Omega_{x,y}$ (both literal and repaired modulus) in
  $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2411_02696

open scoped BigOperators

section Background

/-- Fuglede's spectral-set conjecture in $\mathbb{R}^d$, reusing
`MeasureTheory.FugledeConjecture` from `PaperLib`. -/
def fugledeConjecture (d : ℕ) : Prop :=
  MeasureTheory.FugledeConjecture d

theorem fugledeConjecture_def (d : ℕ) :
    fugledeConjecture d = MeasureTheory.FugledeConjecture d := by
  rfl

@[simp]
theorem fugledeConjecture_iff (d : ℕ) :
    fugledeConjecture d ↔ MeasureTheory.FugledeConjecture d := by
  rfl

end Background

section TilingAndFourier

/-- A pair $(\Omega, T)$ of finite subsets of an additive abelian group $G$ is a tiling pair if
addition maps $\Omega \times T$ bijectively onto $G$, modeled canonically via
`AddSubgroup.IsComplement`. -/
def IsTilingPair {G : Type*} [AddCommGroup G] (Ω T : Finset G) : Prop :=
  AddSubgroup.IsComplement (Ω : Set G) (T : Set G)

theorem isTilingPair_def {G : Type*} [AddCommGroup G] (Ω T : Finset G) :
    IsTilingPair Ω T = AddSubgroup.IsComplement (Ω : Set G) (T : Set G) := by
  rfl

@[simp]
theorem isTilingPair_iff {G : Type*} [AddCommGroup G] {Ω T : Finset G} :
    IsTilingPair Ω T ↔ AddSubgroup.IsComplement (Ω : Set G) (T : Set G) := by
  rfl

/-- Equivalence between `IsTilingPair` on `ZMod M` and `ZMod.IsTiling`. -/
theorem isTilingPair_zmod_iff {M : ℕ} {A B : Finset (ZMod M)} :
    IsTilingPair A B ↔ ZMod.IsTiling A B := by
  rfl

/-- Unnormalized Fourier transform $\widehat{f}(\chi) = \sum_{x \in G} f(x)\chi(x)$ on a finite
abelian group $G$. -/
noncomputable def fourierTransform {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) : ℂ :=
  ∑ x : G, f x * χ x

theorem fourierTransform_def {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierTransform f χ = ∑ x : G, f x * χ x := by
  rfl

@[simp]
theorem fourierTransform_apply {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierTransform f χ = ∑ x : G, f x * χ x := by
  rfl

/-- Fourier transform of the indicator function $1_A$:
$\widehat{1_A}(\chi) = \sum_{x \in A} \chi(x)$. -/
noncomputable def indicatorFourier {G : Type*} [AddCommGroup G]
    (A : Finset G) (χ : AddChar G ℂ) : ℂ :=
  ∑ x ∈ A, χ x

theorem indicatorFourier_def {G : Type*} [AddCommGroup G]
    (A : Finset G) (χ : AddChar G ℂ) :
    indicatorFourier A χ = ∑ x ∈ A, χ x := by
  rfl

@[simp]
theorem indicatorFourier_apply {G : Type*} [AddCommGroup G]
    (A : Finset G) (χ : AddChar G ℂ) :
    indicatorFourier A χ = ∑ x ∈ A, χ x := by
  rfl

/-- `indicatorFourier A χ` equals `fourierTransform` of the indicator function of `A`. -/
theorem indicatorFourier_eq_fourierTransform {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) (χ : AddChar G ℂ) :
    indicatorFourier A χ = fourierTransform (fun x ↦ if x ∈ A then (1 : ℂ) else 0) χ := by
  simp [ite_mul, Finset.sum_ite_mem]

/-- Zero set $\mathcal{Z}_A = \{\chi \in \widehat{G} : \widehat{1_A}(\chi) = 0\}$ of the Fourier
transform of $1_A$. -/
def fourierZeroSet {G : Type*} [AddCommGroup G] (A : Finset G) :
    Set (AddChar G ℂ) :=
  {χ : AddChar G ℂ | indicatorFourier A χ = 0}

theorem fourierZeroSet_def {G : Type*} [AddCommGroup G] (A : Finset G) :
    fourierZeroSet A = {χ : AddChar G ℂ | indicatorFourier A χ = 0} := by
  rfl

@[simp]
theorem mem_fourierZeroSet_iff {G : Type*} [AddCommGroup G]
    {A : Finset G} {χ : AddChar G ℂ} :
    χ ∈ fourierZeroSet A ↔ indicatorFourier A χ = 0 := by
  rfl

end TilingAndFourier

section RootModule

/-- The canonical primitive $m$-th root of unity $\omega_m = e^{2\pi i / m}$. -/
noncomputable def primRootExp (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / m)

theorem primRootExp_def (m : ℕ) :
    primRootExp m = Complex.exp (2 * Real.pi * Complex.I / m) := by
  rfl

/-- The $\mathbb{Z}$-submodule $\mathcal{M}_m \subseteq \mathbb{Z}^m$ consisting of all integer
relations $\sum_{j=0}^{m-1} a_j \omega_m^j = 0$. -/
noncomputable def rootRelationModule (m : ℕ) : Submodule ℤ (Fin m → ℤ) where
  carrier := {a : Fin m → ℤ | ∑ j : Fin m, (a j : ℂ) * primRootExp m ^ (j : ℕ) = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Int.cast_mul, mul_assoc,
      ← Finset.mul_sum]
    rw [ha, mul_zero]

theorem rootRelationModule_def (m : ℕ) :
    (rootRelationModule m : Set (Fin m → ℤ)) =
      {a : Fin m → ℤ | ∑ j : Fin m, (a j : ℂ) * primRootExp m ^ (j : ℕ) = 0} := by
  rfl

@[simp]
theorem mem_rootRelationModule_iff {m : ℕ} {a : Fin m → ℤ} :
    a ∈ rootRelationModule m ↔ ∑ j : Fin m, (a j : ℂ) * primRootExp m ^ (j : ℕ) = 0 := by
  rfl

end RootModule

section PHomogeneous

/-- Level-$\gamma$ projection $C_{\bmod p^\gamma} \subseteq \mathbb{Z}/p^\gamma\mathbb{Z}$ of
a subset $C \subseteq \mathbb{Z}/p^n\mathbb{Z}$. -/
def levelModSet (p n : ℕ) (C : Finset (ZMod (p ^ n))) (γ : ℕ) : Finset (ZMod (p ^ γ)) :=
  C.image fun c : ZMod (p ^ n) ↦ (c.val : ZMod (p ^ γ))

theorem levelModSet_def (p n : ℕ) (C : Finset (ZMod (p ^ n))) (γ : ℕ) :
    levelModSet p n C γ = C.image fun c : ZMod (p ^ n) ↦ (c.val : ZMod (p ^ γ)) := by
  rfl

@[simp]
theorem mem_levelModSet_iff {p n γ : ℕ} {C : Finset (ZMod (p ^ n))} {u : ZMod (p ^ γ)} :
    u ∈ levelModSet p n C γ ↔ ∃ c ∈ C, (c.val : ZMod (p ^ γ)) = u := by
  simp [levelModSet_def]

/-- Integer-representative level-$\gamma$ set
$C_{\bmod p^\gamma} = \{x \in \{0,\dots,p^\gamma-1\} :
\exists y \in C,\, x \equiv y \pmod{p^\gamma}\}$. -/
def levelModNatSet (p n : ℕ) (C : Finset (ZMod (p ^ n))) (γ : ℕ) : Finset ℕ :=
  C.image fun c : ZMod (p ^ n) ↦ c.val % p ^ γ

theorem levelModNatSet_def (p n : ℕ) (C : Finset (ZMod (p ^ n))) (γ : ℕ) :
    levelModNatSet p n C γ = C.image fun c : ZMod (p ^ n) ↦ c.val % p ^ γ := by
  rfl

@[simp]
theorem mem_levelModNatSet_iff {p n γ : ℕ} {C : Finset (ZMod (p ^ n))} {x : ℕ} :
    x ∈ levelModNatSet p n C γ ↔ ∃ c ∈ C, c.val % p ^ γ = x := by
  simp [levelModNatSet_def]

/-- Number of descendants in `levelModSet p n C (i + 1)` above a vertex `u ∈ levelModSet p n C i`.
-/
def descendantCount (p n i : ℕ) (C : Finset (ZMod (p ^ n))) (u : ZMod (p ^ i)) : ℕ :=
  ((levelModSet p n C (i + 1)).filter fun v ↦ (v.val : ZMod (p ^ i)) = u).card

theorem descendantCount_def (p n i : ℕ) (C : Finset (ZMod (p ^ n))) (u : ZMod (p ^ i)) :
    descendantCount p n i C u =
      ((levelModSet p n C (i + 1)).filter fun v ↦ (v.val : ZMod (p ^ i)) = u).card := by
  rfl

/-- Tree edge relation in $\mathcal{T}_C$ between level `γ` and level `γ + 1`. -/
def IsTreeEdge (p n γ : ℕ) (C : Finset (ZMod (p ^ n)))
    (u : ZMod (p ^ γ)) (v : ZMod (p ^ (γ + 1))) : Prop :=
  u ∈ levelModSet p n C γ ∧ v ∈ levelModSet p n C (γ + 1) ∧ (v.val : ZMod (p ^ γ)) = u

theorem isTreeEdge_def (p n γ : ℕ) (C : Finset (ZMod (p ^ n)))
    (u : ZMod (p ^ γ)) (v : ZMod (p ^ (γ + 1))) :
    IsTreeEdge p n γ C u v =
      (u ∈ levelModSet p n C γ ∧ v ∈ levelModSet p n C (γ + 1) ∧ (v.val : ZMod (p ^ γ)) = u) := by
  rfl

@[simp]
theorem isTreeEdge_iff {p n γ : ℕ} {C : Finset (ZMod (p ^ n))}
    {u : ZMod (p ^ γ)} {v : ZMod (p ^ (γ + 1))} :
    IsTreeEdge p n γ C u v ↔
      u ∈ levelModSet p n C γ ∧ v ∈ levelModSet p n C (γ + 1) ∧ (v.val : ZMod (p ^ γ)) = u := by
  rfl

/-- `C ⊆ ZMod (p ^ n)` is $p$-homogeneous of $\mathcal{T}_I$-form with branched level set
`I ⊆ {0, ..., n - 1}` when `C` is nonempty, `I ⊆ Finset.range n`, every vertex at level `i ∈ I`
has `p` descendants, and every vertex at level `i ∉ I` has `1` descendant. -/
def IsPHomogeneousWith (p n : ℕ) (C : Finset (ZMod (p ^ n))) (I : Finset ℕ) : Prop :=
  C.Nonempty ∧ I ⊆ Finset.range n ∧
    ∀ i ∈ Finset.range n, ∀ u ∈ levelModSet p n C i,
      descendantCount p n i C u = if i ∈ I then p else 1

theorem isPHomogeneousWith_def (p n : ℕ) (C : Finset (ZMod (p ^ n))) (I : Finset ℕ) :
    IsPHomogeneousWith p n C I =
      (C.Nonempty ∧ I ⊆ Finset.range n ∧
        ∀ i ∈ Finset.range n, ∀ u ∈ levelModSet p n C i,
          descendantCount p n i C u = if i ∈ I then p else 1) := by
  rfl

@[simp]
theorem isPHomogeneousWith_iff {p n : ℕ} {C : Finset (ZMod (p ^ n))} {I : Finset ℕ} :
    IsPHomogeneousWith p n C I ↔
      C.Nonempty ∧ I ⊆ Finset.range n ∧
        ∀ i ∈ Finset.range n, ∀ u ∈ levelModSet p n C i,
          descendantCount p n i C u = if i ∈ I then p else 1 := by
  rfl

/-- `C ⊆ ZMod (p ^ n)` is $p$-homogeneous if its tree $\mathcal{T}_C$ is of $\mathcal{T}_I$-form
for some branched level set `I`. -/
def IsPHomogeneous (p n : ℕ) (C : Finset (ZMod (p ^ n))) : Prop :=
  ∃ I : Finset ℕ, IsPHomogeneousWith p n C I

theorem isPHomogeneous_def (p n : ℕ) (C : Finset (ZMod (p ^ n))) :
    IsPHomogeneous p n C = ∃ I : Finset ℕ, IsPHomogeneousWith p n C I := by
  rfl

@[simp]
theorem isPHomogeneous_iff {p n : ℕ} {C : Finset (ZMod (p ^ n))} :
    IsPHomogeneous p n C ↔ ∃ I : Finset ℕ, IsPHomogeneousWith p n C I := by
  rfl

/-- Base-$p$ digit extraction map
$\mathbb{Z}/p^n\mathbb{Z} \to (\mathrm{Fin}\ n \to \mathrm{Fin}\ p)$
via `c.val / p ^ i % p`. -/
def toDigitSeq (p n : ℕ) [NeZero p] (c : ZMod (p ^ n)) : Fin n → Fin p :=
  fun i ↦ ⟨(c.val / p ^ (i : ℕ)) % p, Nat.mod_lt _ (NeZero.pos p)⟩

/-- Reconstruction map $(\mathrm{Fin}\ n \to \mathrm{Fin}\ p) \to \mathbb{Z}/p^n\mathbb{Z}$ via
$\sum_{i=0}^{n-1} t_i p^i$. -/
def ofDigitSeq (p n : ℕ) (t : Fin n → Fin p) : ZMod (p ^ n) :=
  ((∑ i : Fin n, (t i : ℕ) * p ^ (i : ℕ) : ℕ) : ZMod (p ^ n))

theorem toDigitSeq_apply {p n : ℕ} [NeZero p] (c : ZMod (p ^ n)) (i : Fin n) :
    (toDigitSeq p n c i : ℕ) = (c.val / p ^ (i : ℕ)) % p := by
  rfl

theorem ofDigitSeq_apply (p n : ℕ) (t : Fin n → Fin p) :
    ofDigitSeq p n t = ((∑ i : Fin n, (t i : ℕ) * p ^ (i : ℕ) : ℕ) : ZMod (p ^ n)) := by
  rfl

end PHomogeneous

section ProductFourierAndSlices

/-- Additive character on `ZMod M₁ × ZMod M₂` corresponding to `(g₁, g₂)`:
$\chi_{(g_1, g_2)}(x_1, x_2) = \chi_{g_1}(x_1) \chi_{g_2}(x_2)$. -/
noncomputable def prodChar (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (g : ZMod M₁ × ZMod M₂) :
    AddChar (ZMod M₁ × ZMod M₂) ℂ where
  toFun x := AddChar.zmodAddEquiv g.1 x.1 * AddChar.zmodAddEquiv g.2 x.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring

@[simp]
theorem prodChar_apply (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (g x : ZMod M₁ × ZMod M₂) :
    prodChar M₁ M₂ g x =
      AddChar.zmodAddEquiv g.1 x.1 * AddChar.zmodAddEquiv g.2 x.2 := by
  rfl

@[simp]
theorem prodChar_zero (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    prodChar M₁ M₂ 0 = 1 := by
  ext x
  simp only [prodChar_apply, Prod.fst_zero, Prod.snd_zero, map_zero, AddChar.zero_apply,
    one_mul, one_apply]

/-- `prodChar M₁ M₂` bundled as an additive homomorphism. -/
private noncomputable def prodCharHom (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    (ZMod M₁ × ZMod M₂) →+ AddChar (ZMod M₁ × ZMod M₂) ℂ where
  toFun := prodChar M₁ M₂
  map_zero' := prodChar_zero M₁ M₂
  map_add' g₁ g₂ := by
    ext x
    simp only [prodChar_apply, Prod.fst_add, Prod.snd_add, map_add, AddChar.add_apply]
    ring

/-- `prodChar M₁ M₂` as an additive equivalence from `ZMod M₁ × ZMod M₂` to
`AddChar (ZMod M₁ × ZMod M₂) ℂ`. -/
noncomputable def prodCharAddEquiv (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    ZMod M₁ × ZMod M₂ ≃+ AddChar (ZMod M₁ × ZMod M₂) ℂ :=
  AddEquiv.ofBijective (prodCharHom M₁ M₂)
    (by
      rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq, Fintype.card_prod]
      refine ⟨fun g₁ g₂ h ↦ ?_, rfl⟩
      have h1 : AddChar.zmodAddEquiv g₁.1 = AddChar.zmodAddEquiv g₂.1 := by
        ext x₁
        have h0 := DFunLike.congr_fun h (x₁, 0)
        simpa [prodCharHom, prodChar_apply, map_zero, mul_one] using h0
      have h2 : AddChar.zmodAddEquiv g₁.2 = AddChar.zmodAddEquiv g₂.2 := by
        ext x₂
        have h0 := DFunLike.congr_fun h (0, x₂)
        simpa [prodCharHom, prodChar_apply, map_zero, one_mul] using h0
      exact Prod.ext (AddChar.zmodAddEquiv.injective h1) (AddChar.zmodAddEquiv.injective h2))

@[simp]
theorem prodCharAddEquiv_apply (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] (g : ZMod M₁ × ZMod M₂) :
    prodCharAddEquiv M₁ M₂ g = prodChar M₁ M₂ g := by
  rfl

/-- Fourier zero set $\mathcal{Z}_A \subseteq \mathbb{Z}/M\mathbb{Z}$ using the canonical
character identification `AddChar.zmodAddEquiv`. -/
noncomputable def zmodZeroSet {M : ℕ} [NeZero M] (A : Finset (ZMod M)) : Finset (ZMod M) :=
  @Finset.filter _ (fun g ↦ indicatorFourier A (AddChar.zmodAddEquiv g) = 0)
    (Classical.decPred _) Finset.univ

theorem zmodZeroSet_def {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    zmodZeroSet A = @Finset.filter _ (fun g ↦ indicatorFourier A (AddChar.zmodAddEquiv g) = 0)
      (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_zmodZeroSet_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {g : ZMod M} :
    g ∈ zmodZeroSet A ↔ indicatorFourier A (AddChar.zmodAddEquiv g) = 0 := by
  rw [zmodZeroSet_def, @Finset.mem_filter]
  simp

/-- Fourier zero set
$\mathcal{Z}_A \subseteq \mathbb{Z}/M_1\mathbb{Z} \times \mathbb{Z}/M_2\mathbb{Z}$
via `prodChar M₁ M₂`. -/
noncomputable def prodZeroSet {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (A : Finset (ZMod M₁ × ZMod M₂)) : Finset (ZMod M₁ × ZMod M₂) :=
  @Finset.filter _ (fun g ↦ indicatorFourier A (prodChar M₁ M₂ g) = 0)
    (Classical.decPred _) Finset.univ

theorem prodZeroSet_def {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    (A : Finset (ZMod M₁ × ZMod M₂)) :
    prodZeroSet A = @Finset.filter _ (fun g ↦ indicatorFourier A (prodChar M₁ M₂ g) = 0)
      (Classical.decPred _) Finset.univ := by
  rfl

@[simp]
theorem mem_prodZeroSet_iff {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂]
    {A : Finset (ZMod M₁ × ZMod M₂)} {g : ZMod M₁ × ZMod M₂} :
    g ∈ prodZeroSet A ↔ indicatorFourier A (prodChar M₁ M₂ g) = 0 := by
  rw [prodZeroSet_def, @Finset.mem_filter]
  simp

/-- Cyclic branch index set $\mathcal{I}_A = \{0 \le a \le n-1 : p^a q \in \mathcal{Z}_A\}$ for
$A \subseteq \mathbb{Z}/(p^n q)\mathbb{Z}$. -/
noncomputable def cyclicBranchSet (p n q : ℕ) [NeZero (p ^ n * q)]
    (A : Finset (ZMod (p ^ n * q))) : Finset ℕ :=
  @Finset.filter _ (fun a ↦ ((p ^ a * q : ℕ) : ZMod (p ^ n * q)) ∈ zmodZeroSet A)
    (Classical.decPred _) (Finset.range n)

theorem cyclicBranchSet_def (p n q : ℕ) [NeZero (p ^ n * q)]
    (A : Finset (ZMod (p ^ n * q))) :
    cyclicBranchSet p n q A =
      @Finset.filter _ (fun a ↦ ((p ^ a * q : ℕ) : ZMod (p ^ n * q)) ∈ zmodZeroSet A)
        (Classical.decPred _) (Finset.range n) := by
  rfl

@[simp]
theorem mem_cyclicBranchSet_iff {p n q : ℕ} [NeZero (p ^ n * q)]
    {A : Finset (ZMod (p ^ n * q))} {a : ℕ} :
    a ∈ cyclicBranchSet p n q A ↔
      a < n ∧ ((p ^ a * q : ℕ) : ZMod (p ^ n * q)) ∈ zmodZeroSet A := by
  rw [cyclicBranchSet_def, @Finset.mem_filter, Finset.mem_range]

/-- Product branch index set
$\mathcal{I}_\Omega = \{i \in \{0, \dots, n-1\} : (p^i, 0) \in \mathcal{Z}_\Omega\}$
for $\Omega \subseteq \mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/M_2\mathbb{Z}$. -/
noncomputable def prodBranchSet (p n M₂ : ℕ) [NeZero (p ^ n)] [NeZero M₂]
    (Ω : Finset (ZMod (p ^ n) × ZMod M₂)) : Finset ℕ :=
  @Finset.filter _ (fun i ↦ (((p ^ i : ℕ) : ZMod (p ^ n)), (0 : ZMod M₂)) ∈ prodZeroSet Ω)
    (Classical.decPred _) (Finset.range n)

theorem prodBranchSet_def (p n M₂ : ℕ) [NeZero (p ^ n)] [NeZero M₂]
    (Ω : Finset (ZMod (p ^ n) × ZMod M₂)) :
    prodBranchSet p n M₂ Ω =
      @Finset.filter _ (fun i ↦ (((p ^ i : ℕ) : ZMod (p ^ n)), (0 : ZMod M₂)) ∈ prodZeroSet Ω)
        (Classical.decPred _) (Finset.range n) := by
  rfl

@[simp]
theorem mem_prodBranchSet_iff {p n M₂ : ℕ} [NeZero (p ^ n)] [NeZero M₂]
    {Ω : Finset (ZMod (p ^ n) × ZMod M₂)} {i : ℕ} :
    i ∈ prodBranchSet p n M₂ Ω ↔
      i < n ∧ (((p ^ i : ℕ) : ZMod (p ^ n)), (0 : ZMod M₂)) ∈ prodZeroSet Ω := by
  rw [prodBranchSet_def, @Finset.mem_filter, Finset.mem_range]

/-- Horizontal slice $A_s = \{h \in H : (h, s) \in A\}$ of $A \subseteq H \times S$. -/
def prodSlice {H S : Type*} [DecidableEq H] [DecidableEq S]
    (A : Finset (H × S)) (s : S) : Finset H :=
  (A.filter fun x ↦ x.2 = s).image Prod.fst

theorem prodSlice_def {H S : Type*} [DecidableEq H] [DecidableEq S]
    (A : Finset (H × S)) (s : S) :
    prodSlice A s = (A.filter fun x ↦ x.2 = s).image Prod.fst := by
  rfl

@[simp]
theorem mem_prodSlice_iff {H S : Type*} [DecidableEq H] [DecidableEq S]
    {A : Finset (H × S)} {s : S} {h : H} :
    h ∈ prodSlice A s ↔ (h, s) ∈ A := by
  simp [prodSlice_def]

end ProductFourierAndSlices

section ZpnZpGeometry

/-- Inner product $\langle \mathbf{x}, \mathbf{y} \rangle = x_1 y_1 + p^{n-1} x_2 y_2 \in
\mathbb{Z}/p^n\mathbb{Z}$ on $\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$. -/
def zpInnerProd (p n : ℕ) (x y : ZMod (p ^ n) × ZMod p) : ZMod (p ^ n) :=
  x.1 * y.1 + ((p ^ (n - 1) * x.2.val * y.2.val : ℕ) : ZMod (p ^ n))

theorem zpInnerProd_def (p n : ℕ) (x y : ZMod (p ^ n) × ZMod p) :
    zpInnerProd p n x y =
      x.1 * y.1 + ((p ^ (n - 1) * x.2.val * y.2.val : ℕ) : ZMod (p ^ n)) := by
  rfl

@[simp]
theorem zpInnerProd_apply (p n : ℕ) (x y : ZMod (p ^ n) × ZMod p) :
    zpInnerProd p n x y =
      x.1 * y.1 + ((p ^ (n - 1) * x.2.val * y.2.val : ℕ) : ZMod (p ^ n)) := by
  rfl

/-- Plane $H(\mathbf{d}, t) = \{\mathbf{x} \in \mathbb{Z}/p^n\mathbb{Z} \times
\mathbb{Z}/p\mathbb{Z} : \langle \mathbf{x}, \mathbf{d} \rangle = t\}$. -/
def zpPlane (p n : ℕ) [NeZero (p ^ n)] [NeZero p]
    (d : ZMod (p ^ n) × ZMod p) (t : ZMod (p ^ n)) :
    Finset (ZMod (p ^ n) × ZMod p) :=
  Finset.univ.filter fun x ↦ zpInnerProd p n x d = t

theorem zpPlane_def (p n : ℕ) [NeZero (p ^ n)] [NeZero p]
    (d : ZMod (p ^ n) × ZMod p) (t : ZMod (p ^ n)) :
    zpPlane p n d t = Finset.univ.filter fun x ↦ zpInnerProd p n x d = t := by
  rfl

@[simp]
theorem mem_zpPlane_iff {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    {d x : ZMod (p ^ n) × ZMod p} {t : ZMod (p ^ n)} :
    x ∈ zpPlane p n d t ↔ zpInnerProd p n x d = t := by
  simp [zpPlane_def]

/-- Scalar product $r \mathbf{d} = (r d_1 \bmod p^n, r d_2 \bmod p)$ for
$r \in (\mathbb{Z}/p^n\mathbb{Z})^\times$. -/
def zpUnitSmul (p n : ℕ) (r : (ZMod (p ^ n))ˣ) (d : ZMod (p ^ n) × ZMod p) :
    ZMod (p ^ n) × ZMod p :=
  ((r : ZMod (p ^ n)) * d.1, ((r : ZMod (p ^ n)).val : ZMod p) * d.2)

theorem zpUnitSmul_def (p n : ℕ) (r : (ZMod (p ^ n))ˣ) (d : ZMod (p ^ n) × ZMod p) :
    zpUnitSmul p n r d =
      ((r : ZMod (p ^ n)) * d.1, ((r : ZMod (p ^ n)).val : ZMod p) * d.2) := by
  rfl

@[simp]
theorem zpUnitSmul_apply (p n : ℕ) (r : (ZMod (p ^ n))ˣ) (d : ZMod (p ^ n) × ZMod p) :
    zpUnitSmul p n r d =
      ((r : ZMod (p ^ n)) * d.1, ((r : ZMod (p ^ n)).val : ZMod p) * d.2) := by
  rfl

/-- Unit-scaling equivalence relation $\mathbf{u} \sim \mathbf{v}$ on
$\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$: there exists
$r \in (\mathbb{Z}/p^n\mathbb{Z})^\times$ with $\mathbf{u} = r \mathbf{v}$. -/
def zpSim (p n : ℕ) (u v : ZMod (p ^ n) × ZMod p) : Prop :=
  ∃ r : (ZMod (p ^ n))ˣ, u = zpUnitSmul p n r v

theorem zpSim_def (p n : ℕ) (u v : ZMod (p ^ n) × ZMod p) :
    zpSim p n u v = ∃ r : (ZMod (p ^ n))ˣ, u = zpUnitSmul p n r v := by
  rfl

@[simp]
theorem zpSim_iff {p n : ℕ} {u v : ZMod (p ^ n) × ZMod p} :
    zpSim p n u v ↔ ∃ r : (ZMod (p ^ n))ˣ, u = zpUnitSmul p n r v := by
  rfl

/-- Auxiliary finite candidate set for $\gamma_\Omega$:
$\{j \in \{0, \dots, n\} \setminus \mathcal{I}_\Omega : \exists b \in \mathbb{Z}_p^*,\,
(p^j, b) \in \mathcal{Z}_\Omega\}$. -/
noncomputable def gammaCandidates (p n : ℕ) [NeZero (p ^ n)] [NeZero p]
    (Ω : Finset (ZMod (p ^ n) × ZMod p)) : Finset ℕ :=
  @Finset.filter _
    (fun j ↦ j ∉ prodBranchSet p n p Ω ∧
      ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω)
    (Classical.decPred _) (Finset.range (n + 1))

theorem gammaCandidates_def (p n : ℕ) [NeZero (p ^ n)] [NeZero p]
    (Ω : Finset (ZMod (p ^ n) × ZMod p)) :
    gammaCandidates p n Ω =
      @Finset.filter _
        (fun j ↦ j ∉ prodBranchSet p n p Ω ∧
          ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω)
        (Classical.decPred _) (Finset.range (n + 1)) := by
  rfl

@[simp]
theorem mem_gammaCandidates_iff {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    {Ω : Finset (ZMod (p ^ n) × ZMod p)} {j : ℕ} :
    j ∈ gammaCandidates p n Ω ↔
      j ≤ n ∧ j ∉ prodBranchSet p n p Ω ∧
        ∃ b : ZMod p, b ≠ 0 ∧ (((p ^ j : ℕ) : ZMod (p ^ n)), b) ∈ prodZeroSet Ω := by
  rw [gammaCandidates_def, @Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

/-- Minimal off-branch index
$\gamma_\Omega = \min \{j \in \{0, \dots, n\} \setminus \mathcal{I}_\Omega :
\exists b \in \mathbb{Z}_p^*,\, (p^j, b) \in \mathcal{Z}_\Omega\}$
(defaulting to `n` when the candidate set is empty). -/
noncomputable def gammaOmega (p n : ℕ) [NeZero (p ^ n)] [NeZero p]
    (Ω : Finset (ZMod (p ^ n) × ZMod p)) : ℕ :=
  if h : (gammaCandidates p n Ω).Nonempty then (gammaCandidates p n Ω).min' h else n

theorem gammaOmega_def (p n : ℕ) [NeZero (p ^ n)] [NeZero p]
    (Ω : Finset (ZMod (p ^ n) × ZMod p)) :
    gammaOmega p n Ω =
      if h : (gammaCandidates p n Ω).Nonempty then (gammaCandidates p n Ω).min' h else n := by
  rfl

/-- If `gammaCandidates p n Ω` is nonempty, `gammaOmega p n Ω` is its minimum element. -/
theorem gammaOmega_mem {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    {Ω : Finset (ZMod (p ^ n) × ZMod p)} (h : (gammaCandidates p n Ω).Nonempty) :
    gammaOmega p n Ω ∈ gammaCandidates p n Ω := by
  rw [gammaOmega_def]
  split_ifs
  exact Finset.min'_mem _ h

/-- Minimality of `gammaOmega`: every `j ∈ gammaCandidates p n Ω` satisfies `gammaOmega p n Ω ≤ j`.
-/
theorem gammaOmega_le {p n : ℕ} [NeZero (p ^ n)] [NeZero p]
    {Ω : Finset (ZMod (p ^ n) × ZMod p)} {j : ℕ} (hj : j ∈ gammaCandidates p n Ω) :
    gammaOmega p n Ω ≤ j := by
  have hne : (gammaCandidates p n Ω).Nonempty := ⟨j, hj⟩
  rw [gammaOmega_def]
  split_ifs
  exact Finset.min'_le _ _ hj

/-- For any $\Omega \subseteq \mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p\mathbb{Z}$,
`gammaOmega p n Ω ≤ n`. -/
theorem gammaOmega_le_self (p n : ℕ) [NeZero (p ^ n)] [NeZero p]
    (Ω : Finset (ZMod (p ^ n) × ZMod p)) :
    gammaOmega p n Ω ≤ n := by
  rw [gammaOmega_def]
  split_ifs with h
  · exact (mem_gammaCandidates_iff.mp (Finset.min'_mem _ h)).1
  · exact le_rfl

/-- Tilting projection $(x, y) \mapsto x + \alpha y p^{n - j_0 - 1}$ in $\mathbb{Z}/p^n\mathbb{Z}$.
-/
def tiltMap (p n j₀ : ℕ) (α : ZMod p) (z : ZMod (p ^ n) × ZMod p) : ZMod (p ^ n) :=
  z.1 +
    (α.val : ZMod (p ^ n)) * (z.2.val : ZMod (p ^ n)) *
      ((p ^ (n - j₀ - 1) : ℕ) : ZMod (p ^ n))

theorem tiltMap_def (p n j₀ : ℕ) (α : ZMod p) (z : ZMod (p ^ n) × ZMod p) :
    tiltMap p n j₀ α z =
      z.1 + (α.val : ZMod (p ^ n)) * (z.2.val : ZMod (p ^ n)) *
        ((p ^ (n - j₀ - 1) : ℕ) : ZMod (p ^ n)) := by
  rfl

@[simp]
theorem tiltMap_apply (p n j₀ : ℕ) (α : ZMod p) (z : ZMod (p ^ n) × ZMod p) :
    tiltMap p n j₀ α z =
      z.1 + (α.val : ZMod (p ^ n)) * (z.2.val : ZMod (p ^ n)) *
        ((p ^ (n - j₀ - 1) : ℕ) : ZMod (p ^ n)) := by
  rfl

/-- The tilted multiset $\widetilde{\Omega} = \{x + \alpha y p^{n - j_0 - 1} : (x, y) \in \Omega\}$
in $\mathbb{Z}/p^n\mathbb{Z}$. -/
def tiltedMultiset (p n j₀ : ℕ) (α : ZMod p) (Ω : Finset (ZMod (p ^ n) × ZMod p)) :
    Multiset (ZMod (p ^ n)) :=
  Ω.val.map (tiltMap p n j₀ α)

theorem tiltedMultiset_def (p n j₀ : ℕ) (α : ZMod p) (Ω : Finset (ZMod (p ^ n) × ZMod p)) :
    tiltedMultiset p n j₀ α Ω = Ω.val.map (tiltMap p n j₀ α) := by
  rfl

/-- Underlying finite set $\widetilde{\Omega} = \{x + \alpha y p^{n - j_0 - 1} : (x, y) \in \Omega\}
\subseteq \mathbb{Z}/p^n\mathbb{Z}$. -/
def tiltedSet (p n j₀ : ℕ) (α : ZMod p) (Ω : Finset (ZMod (p ^ n) × ZMod p)) :
    Finset (ZMod (p ^ n)) :=
  Ω.image (tiltMap p n j₀ α)

theorem tiltedSet_def (p n j₀ : ℕ) (α : ZMod p) (Ω : Finset (ZMod (p ^ n) × ZMod p)) :
    tiltedSet p n j₀ α Ω = Ω.image (tiltMap p n j₀ α) := by
  rfl

@[simp]
theorem mem_tiltedSet_iff {p n j₀ : ℕ} {α : ZMod p}
    {Ω : Finset (ZMod (p ^ n) × ZMod p)} {z : ZMod (p ^ n)} :
    z ∈ tiltedSet p n j₀ α Ω ↔ ∃ x y, (x, y) ∈ Ω ∧ tiltMap p n j₀ α (x, y) = z := by
  simp [tiltedSet_def, Prod.exists]

/-- Literal congruent slice
$\Omega_{x,y}^{\mathrm{lit}} = \{x' \in \mathbb{Z}/p^n\mathbb{Z} : (x', y) \in \Omega \text{ and }
x' \equiv x \pmod{p^{n - j_0 - 1}}\}$ as printed in Lemma `\label{lem4.9}` and
Theorem `\label{main2}`(3). -/
def congrSliceLiteral (p n j₀ : ℕ) (Ω : Finset (ZMod (p ^ n) × ZMod p))
    (x : ZMod (p ^ n)) (y : ZMod p) : Finset (ZMod (p ^ n)) :=
  (prodSlice Ω y).filter fun x' ↦ x'.val % p ^ (n - j₀ - 1) = x.val % p ^ (n - j₀ - 1)

theorem congrSliceLiteral_def (p n j₀ : ℕ) (Ω : Finset (ZMod (p ^ n) × ZMod p))
    (x : ZMod (p ^ n)) (y : ZMod p) :
    congrSliceLiteral p n j₀ Ω x y =
      (prodSlice Ω y).filter fun x' ↦
        x'.val % p ^ (n - j₀ - 1) = x.val % p ^ (n - j₀ - 1) := by
  rfl

@[simp]
theorem mem_congrSliceLiteral_iff {p n j₀ : ℕ} {Ω : Finset (ZMod (p ^ n) × ZMod p)}
    {x x' : ZMod (p ^ n)} {y : ZMod p} :
    x' ∈ congrSliceLiteral p n j₀ Ω x y ↔
      (x', y) ∈ Ω ∧ x'.val % p ^ (n - j₀ - 1) = x.val % p ^ (n - j₀ - 1) := by
  simp [congrSliceLiteral_def]

/-- Repaired congruent slice
$\Omega_{x,y} = \{x' \in \mathbb{Z}/p^n\mathbb{Z} : (x', y) \in \Omega \text{ and }
x' \equiv x \pmod{p^{n - j_0}}\}$ using the sharp modulus $p^{n - j_0}$ matching hyperplane
$H((p^{\gamma_\Omega}, \alpha), k)$. -/
def congrSlice (p n j₀ : ℕ) (Ω : Finset (ZMod (p ^ n) × ZMod p))
    (x : ZMod (p ^ n)) (y : ZMod p) : Finset (ZMod (p ^ n)) :=
  (prodSlice Ω y).filter fun x' ↦ x'.val % p ^ (n - j₀) = x.val % p ^ (n - j₀)

theorem congrSlice_def (p n j₀ : ℕ) (Ω : Finset (ZMod (p ^ n) × ZMod p))
    (x : ZMod (p ^ n)) (y : ZMod p) :
    congrSlice p n j₀ Ω x y =
      (prodSlice Ω y).filter fun x' ↦ x'.val % p ^ (n - j₀) = x.val % p ^ (n - j₀) := by
  rfl

@[simp]
theorem mem_congrSlice_iff {p n j₀ : ℕ} {Ω : Finset (ZMod (p ^ n) × ZMod p)}
    {x x' : ZMod (p ^ n)} {y : ZMod p} :
    x' ∈ congrSlice p n j₀ Ω x y ↔
      (x', y) ∈ Ω ∧ x'.val % p ^ (n - j₀) = x.val % p ^ (n - j₀) := by
  simp [congrSlice_def]

end ZpnZpGeometry

end Papers.arxiv_2411_02696
