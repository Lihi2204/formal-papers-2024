module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.CompletePick
public import PaperLib.Analysis.ReproducingKernel.Holomorphic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Core Definitions for Complete Pick Pairs and Shimorin's Factorization

This module provides the shared paper-specific definitions and basic projection/unfolding APIs for
McCullough and Tsikalas, *"The complete Pick property for pairs of kernels and Shimorin's
factorization"* (`arXiv:2405.16319`), stated on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`Matrix.PosSemidef`, `RKHS.IsCompletePickPair`, `RKHS.IsCompletePickKernel`,
`RKHS.schurKernel`, `RKHS.matrixMultiplierDefect`, `Complex.IsHolomorphicKernelOn`,
`Complex.diagSeriesKernel`, and `Complex.diagConvDomain`):

1. **Shimorin and strong Shimorin certificates**: `IsStrongShimorinCertificate`,
`HasStrongShimorinCertificate`,
   `IsShimorinCertificate`, and `HasShimorinCertificate`.
2. **Multi-index helpers, finite order boxes, and co-invariant sets**:
   `multiLen`, `multiBox`, `multiBoxPos`, `multiBoxProper`, and `IsCoinvariant`.
3. **Sub-unit diagonal domains and diagonal holomorphic kernels** (Eq. (1.4) (serexp)):
`diagUnitDomain`, `IsDiagHolomorphicKernelOn`,
   and `IsNormalizedDiagHolomorphicKernelOn`.
4. **Complete Carathéodory interpolation**:
   `caratheodoryBlockMatrix`, `IsCompleteCaratheodoryPair`, and `HasMatrixCompleteCaratheodory`.
5. **Formal Shimorin certificates and the master certificate** (Eq. (5.4) (lfact),
Eq. (5.5) (kfact), Eq. (5.9) (def:mtb)): `IsFormalShimorinCertificate`,
   `HasFormalShimorinCertificate`, `masterCertCoeff`, and `masterCertKernel`.
6. **Bergman kernel and regular holomorphic kernels**:
   `bergmanKernel` and `IsRegularHolomorphicKernelOn`.

## Main declarations

* `Papers.arxiv_2405_16319.IsStrongShimorinCertificate`,
  `Papers.arxiv_2405_16319.HasStrongShimorinCertificate`,
  `Papers.arxiv_2405_16319.IsShimorinCertificate`,
  `Papers.arxiv_2405_16319.HasShimorinCertificate`.
* `Papers.arxiv_2405_16319.multiLen`, `Papers.arxiv_2405_16319.multiBox`,
  `Papers.arxiv_2405_16319.multiBoxPos`, `Papers.arxiv_2405_16319.multiBoxProper`,
  `Papers.arxiv_2405_16319.IsCoinvariant`.
* `Papers.arxiv_2405_16319.diagUnitDomain`,
  `Papers.arxiv_2405_16319.IsDiagHolomorphicKernelOn`,
  `Papers.arxiv_2405_16319.IsNormalizedDiagHolomorphicKernelOn`.
* `Papers.arxiv_2405_16319.caratheodoryBlockMatrix`,
  `Papers.arxiv_2405_16319.IsCompleteCaratheodoryPair`,
  `Papers.arxiv_2405_16319.HasMatrixCompleteCaratheodory`.
* `Papers.arxiv_2405_16319.IsFormalShimorinCertificate`,
  `Papers.arxiv_2405_16319.HasFormalShimorinCertificate`,
  `Papers.arxiv_2405_16319.masterCertCoeff`,
  `Papers.arxiv_2405_16319.masterCertKernel`.
* `Papers.arxiv_2405_16319.bergmanKernel`,
  `Papers.arxiv_2405_16319.IsRegularHolomorphicKernelOn`.

## Source correspondence

Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Definition 1.2 (strcertdef), Definition 6.1 (updatestrcertdef): `IsStrongShimorinCertificate`,
  `HasStrongShimorinCertificate`.
* Definition 3.1 (mostgeneral): `IsShimorinCertificate`, `HasShimorinCertificate`.
* Eq. (1.4) (serexp): `IsDiagHolomorphicKernelOn`, `IsNormalizedDiagHolomorphicKernelOn`.
* Definition 1.5 (mastercert), Eq. (5.9) (def:mtb): `masterCertCoeff`,
  `masterCertKernel`, `diagUnitDomain`.
* Definition 2.13 (coinvdef): `IsCoinvariant`.
* Definition 2.14 (CCdef), Eq. (2.4) (data1): `caratheodoryBlockMatrix`,
  `IsCompleteCaratheodoryPair`.
* Proposition 2.15 (d:ccp): `HasMatrixCompleteCaratheodory`.
* Eq. (5.4) (lfact), Eq. (5.5) (kfact): `IsFormalShimorinCertificate`,
  `HasFormalShimorinCertificate`.
* Definition 8.6 (regdef): `IsRegularHolomorphicKernelOn`.

## Formalization Notes

* In Definition 2.14 (CCdef) (line 723), the text literally writes "positivity of the block
  upper-triangular matrix $C$"; as stated in the Introduction (line 328) and Proposition 2.15
  (d:ccp) (line 744),
  the intended condition is contractivity `‖C‖ ≤ 1`, formalized in `IsCompleteCaratheodoryPair`.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_16319

open Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Strong Shimorin Certificates and Shimorin Certificates -/

section Certificates

variable {X : Type*}

/-- A scalar kernel `s : X → X → ℂ` is a *strong Shimorin certificate* for a pair of scalar kernels
`(k, ℓ)` on `X` if `s` is a complete Pick kernel and there exist positive-semidefinite kernels
`h, g : X → X → ℂ` such that `k = (1 - h) * s` and `ℓ = s * g` entrywise on `X`. -/
def IsStrongShimorinCertificate (k ℓ s : X → X → ℂ) : Prop :=
  IsCompletePickKernel s ∧
    (∃ h : X → X → ℂ, Matrix.PosSemidef h ∧ ∀ z w, k z w = (1 - h z w) * s z w) ∧
    (∃ g : X → X → ℂ, Matrix.PosSemidef g ∧ ∀ z w, ℓ z w = s z w * g z w)

theorem isStrongShimorinCertificate_def (k ℓ s : X → X → ℂ) :
    IsStrongShimorinCertificate k ℓ s =
      (IsCompletePickKernel s ∧
        (∃ h : X → X → ℂ, Matrix.PosSemidef h ∧ ∀ z w, k z w = (1 - h z w) * s z w) ∧
        (∃ g : X → X → ℂ, Matrix.PosSemidef g ∧ ∀ z w, ℓ z w = s z w * g z w)) := by rfl

@[grind =]
theorem isStrongShimorinCertificate_iff {k ℓ s : X → X → ℂ} :
    IsStrongShimorinCertificate k ℓ s ↔
      IsCompletePickKernel s ∧
        (∃ h : X → X → ℂ, Matrix.PosSemidef h ∧ ∀ z w, k z w = (1 - h z w) * s z w) ∧
        (∃ g : X → X → ℂ, Matrix.PosSemidef g ∧ ∀ z w, ℓ z w = s z w * g z w) := by rfl

/-- A pair of scalar kernels `(k, ℓ)` on `X` *has a strong Shimorin certificate* if there exists a
strong Shimorin certificate `s` for `(k, ℓ)`. -/
def HasStrongShimorinCertificate (k ℓ : X → X → ℂ) : Prop :=
  ∃ s : X → X → ℂ, IsStrongShimorinCertificate k ℓ s

theorem hasStrongShimorinCertificate_def (k ℓ : X → X → ℂ) :
    HasStrongShimorinCertificate k ℓ = ∃ s : X → X → ℂ, IsStrongShimorinCertificate k ℓ s := by rfl

@[grind =]
theorem hasStrongShimorinCertificate_iff {k ℓ : X → X → ℂ} :
    HasStrongShimorinCertificate k ℓ ↔ ∃ s : X → X → ℂ, IsStrongShimorinCertificate k ℓ s := by
  rfl

/-- A family of scalar kernels `p : X → X → X → ℂ` is a *Shimorin certificate* for `(k, ℓ)` if for
every `z : X`, `p z` is positive semidefinite and satisfies the two Schur-kernel inequalities
`schurKernel ℓ z - p z * ℓ ⪰ 0` and `p z * k - schurKernel k z ⪰ 0`. -/
def IsShimorinCertificate (k ℓ : X → X → ℂ) (p : X → X → X → ℂ) : Prop :=
  ∀ z : X, Matrix.PosSemidef (p z) ∧
    Matrix.PosSemidef (fun w v ↦ schurKernel ℓ z w v - p z w v * ℓ w v) ∧
    Matrix.PosSemidef (fun w v ↦ p z w v * k w v - schurKernel k z w v)

theorem isShimorinCertificate_def (k ℓ : X → X → ℂ) (p : X → X → X → ℂ) :
    IsShimorinCertificate k ℓ p =
      (∀ z : X, Matrix.PosSemidef (p z) ∧
        Matrix.PosSemidef (fun w v ↦ schurKernel ℓ z w v - p z w v * ℓ w v) ∧
        Matrix.PosSemidef (fun w v ↦ p z w v * k w v - schurKernel k z w v)) := by rfl

@[grind =]
theorem isShimorinCertificate_iff {k ℓ : X → X → ℂ} {p : X → X → X → ℂ} :
    IsShimorinCertificate k ℓ p ↔
      ∀ z : X, Matrix.PosSemidef (p z) ∧
        Matrix.PosSemidef (fun w v ↦ schurKernel ℓ z w v - p z w v * ℓ w v) ∧
        Matrix.PosSemidef (fun w v ↦ p z w v * k w v - schurKernel k z w v) := by rfl

/-- A pair of scalar kernels `(k, ℓ)` on `X` *has a Shimorin certificate* if there exists a family
`p : X → X → X → ℂ` satisfying `IsShimorinCertificate k ℓ p`. -/
def HasShimorinCertificate (k ℓ : X → X → ℂ) : Prop :=
  ∃ p : X → X → X → ℂ, IsShimorinCertificate k ℓ p

theorem hasShimorinCertificate_def (k ℓ : X → X → ℂ) :
    HasShimorinCertificate k ℓ = ∃ p : X → X → X → ℂ, IsShimorinCertificate k ℓ p := by rfl

@[grind =]
theorem hasShimorinCertificate_iff {k ℓ : X → X → ℂ} :
    HasShimorinCertificate k ℓ ↔ ∃ p : X → X → X → ℂ, IsShimorinCertificate k ℓ p := by rfl

end Certificates

/-! ### 2. Multi-Index Helpers, Finite Order Boxes, and Co-Invariant Sets -/

section MultiIndex

variable {g : ℕ}

/-- The length `|a| = ∑ j, a j` of a multi-index `a : Fin g → ℕ`. -/
def multiLen (a : Fin g → ℕ) : ℕ := ∑ j : Fin g, a j

theorem multiLen_def (a : Fin g → ℕ) : multiLen a = ∑ j : Fin g, a j := by rfl

@[simp]
theorem multiLen_zero : multiLen (0 : Fin g → ℕ) = 0 := by simp [multiLen]

@[simp]
theorem multiLen_eq_zero_iff {a : Fin g → ℕ} : multiLen a = 0 ↔ a = 0 := by
  simp [multiLen, Finset.sum_eq_zero_iff, funext_iff]

@[simp]
theorem multiLen_add (a b : Fin g → ℕ) : multiLen (a + b) = multiLen a + multiLen b := by
  simp [multiLen, Finset.sum_add_distrib]

@[simp]
theorem multiLen_single (j : Fin g) (n : ℕ) : multiLen (Pi.single j n) = n := by
  simp [multiLen]

/-- Length of a componentwise difference `b - a` when `a ≤ b`. -/
theorem multiLen_sub {a b : Fin g → ℕ} (h : a ≤ b) :
    multiLen (b - a) = multiLen b - multiLen a := by
  have := congrArg multiLen (show b - a + a = b from funext fun j ↦ Nat.sub_add_cancel (h j))
  rw [multiLen_add] at this; omega

/-- Each coordinate of a multi-index is bounded above by its length `multiLen`. -/
theorem apply_le_multiLen (a : Fin g → ℕ) (j : Fin g) : a j ≤ multiLen a :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Monotonicity of `multiLen` with respect to the componentwise order. -/
theorem multiLen_mono {a b : Fin g → ℕ} (h : a ≤ b) : multiLen a ≤ multiLen b :=
  Finset.sum_le_sum fun j _ ↦ h j

/-- Strict monotonicity of `multiLen` with respect to the strict componentwise order. -/
theorem multiLen_lt_of_lt {a b : Fin g → ℕ} (h : a < b) : multiLen a < multiLen b := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have ⟨j, hj⟩ : ∃ j : Fin g, a j < b j := by
    by_contra hall; push Not at hall
    exact hne (funext fun j ↦ le_antisymm (hle j) (hall j))
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨j, Finset.mem_univ j, hj⟩

/-- The finite box `{u : Fin g → ℕ | u ≤ a}` of multi-indices componentwise bounded by `a`. -/
def multiBox (a : Fin g → ℕ) : Finset (Fin g → ℕ) :=
  Fintype.piFinset fun j : Fin g ↦ Finset.Iic (a j)

theorem multiBox_def (a : Fin g → ℕ) :
    multiBox a = Fintype.piFinset fun j : Fin g ↦ Finset.Iic (a j) := by rfl

@[simp]
theorem mem_multiBox_iff {a u : Fin g → ℕ} : u ∈ multiBox a ↔ u ≤ a := by
  simp [multiBox, Fintype.mem_piFinset, Pi.le_def]

/-- The finite set `{u : Fin g → ℕ | u ≤ a ∧ u ≠ 0}` of nonzero multi-indices bounded by `a`. -/
def multiBoxPos (a : Fin g → ℕ) : Finset (Fin g → ℕ) :=
  (multiBox a).erase 0

theorem multiBoxPos_def (a : Fin g → ℕ) : multiBoxPos a = (multiBox a).erase 0 := by rfl

@[simp]
theorem mem_multiBoxPos_iff {a u : Fin g → ℕ} : u ∈ multiBoxPos a ↔ u ≤ a ∧ u ≠ 0 := by
  rw [multiBoxPos, Finset.mem_erase, mem_multiBox_iff, and_comm]

/-- The finite set `{w : Fin g → ℕ | w ≤ b ∧ w ≠ 0 ∧ w ≠ b}` of proper nonzero sub-multi-indices
of `b`. -/
def multiBoxProper (b : Fin g → ℕ) : Finset (Fin g → ℕ) :=
  ((multiBox b).erase 0).erase b

theorem multiBoxProper_def (b : Fin g → ℕ) :
    multiBoxProper b = ((multiBox b).erase 0).erase b := by rfl

@[simp]
theorem mem_multiBoxProper_iff {b w : Fin g → ℕ} :
    w ∈ multiBoxProper b ↔ w ≤ b ∧ w ≠ 0 ∧ w ≠ b := by
  rw [multiBoxProper, Finset.mem_erase, Finset.mem_erase, mem_multiBox_iff]
  tauto

/-- A subset `F ⊆ (Fin g → ℕ)` is *co-invariant* if it is nonempty and downward-closed under the
componentwise order on `Fin g → ℕ`. -/
def IsCoinvariant (F : Set (Fin g → ℕ)) : Prop :=
  F.Nonempty ∧ ∀ b ∈ F, ∀ a : Fin g → ℕ, a ≤ b → a ∈ F

theorem isCoinvariant_def (F : Set (Fin g → ℕ)) :
    IsCoinvariant F = (F.Nonempty ∧ ∀ b ∈ F, ∀ a : Fin g → ℕ, a ≤ b → a ∈ F) := by rfl

theorem isCoinvariant_iff {F : Set (Fin g → ℕ)} :
    IsCoinvariant F ↔ F.Nonempty ∧ ∀ b ∈ F, ∀ a : Fin g → ℕ, a ≤ b → a ∈ F := by rfl

/-- Every co-invariant set contains `0`. -/
theorem zero_mem_of_isCoinvariant {F : Set (Fin g → ℕ)} (hF : IsCoinvariant F) :
    (0 : Fin g → ℕ) ∈ F := by
  obtain ⟨b, hb⟩ := hF.1; exact hF.2 b hb 0 fun _ ↦ Nat.zero_le _

/-- A co-invariant set is closed under componentwise subtraction `b - a`. -/
theorem IsCoinvariant.sub_mem {F : Set (Fin g → ℕ)} (hF : IsCoinvariant F)
    {b : Fin g → ℕ} (hb : b ∈ F) (a : Fin g → ℕ) : b - a ∈ F :=
  hF.2 b hb (b - a) fun j ↦ Nat.sub_le (b j) (a j)

end MultiIndex

/-! ### 3. Sub-Unit Diagonal Domains and Diagonal Holomorphic Kernels -/

section DiagHolomorphic

variable {g : ℕ}

/-- The *sub-unit diagonal domain*
`Ω_c^1 = {x ∈ Complex.diagConvDomain c | ∑'_{a ≠ 0} c a * ∏ j, ‖x j‖ ^ (2 * a j) < 1}`. -/
def diagUnitDomain (c : (Fin g → ℕ) → ℝ) : Set (Fin g → ℂ) :=
  {x ∈ Complex.diagConvDomain c |
    ∑' a : Fin g → ℕ, (if a = 0 then 0 else c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j)) < 1}

theorem diagUnitDomain_def (c : (Fin g → ℕ) → ℝ) :
    diagUnitDomain c = {x ∈ Complex.diagConvDomain c |
      ∑' a : Fin g → ℕ, (if a = 0 then 0 else c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j)) < 1} := by
  rfl

@[simp, grind =]
theorem mem_diagUnitDomain_iff {c : (Fin g → ℕ) → ℝ} {x : Fin g → ℂ} :
    x ∈ diagUnitDomain c ↔ x ∈ Complex.diagConvDomain c ∧
      ∑' a : Fin g → ℕ, (if a = 0 then 0 else c a * ∏ j : Fin g, ‖x j‖ ^ (2 * a j)) < 1 := by
  rfl

/-- Inclusion of the sub-unit diagonal domain into the diagonal convergence domain. -/
theorem diagUnitDomain_subset_diagConvDomain (c : (Fin g → ℕ) → ℝ) :
    diagUnitDomain c ⊆ Complex.diagConvDomain c := fun _ hx ↦ hx.1

/-- A kernel `k` on a domain `Ω ⊆ Fin g → ℂ` containing `0` is a *diagonal holomorphic kernel*
with positive coefficients `kc : (Fin g → ℕ) → ℝ` if `Ω` is open and preconnected with `0 ∈ Ω`,
`k` is a holomorphic kernel on `Ω`, `0 < kc a` for all `a`, and the diagonal power series
`∑_a kc_a z^a conj(w)^a` converges to `k z w` for all `z, w ∈ Ω`. -/
def IsDiagHolomorphicKernelOn (Ω : Set (Fin g → ℂ))
    (k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (kc : (Fin g → ℕ) → ℝ) : Prop :=
  IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : Fin g → ℂ) ∈ Ω ∧ Complex.IsHolomorphicKernelOn Ω k ∧
    (∀ a, 0 < kc a) ∧
    ∀ z ∈ Ω, ∀ w ∈ Ω,
      HasSum (fun a : Fin g → ℕ ↦ (kc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j)
        (k z w)

theorem isDiagHolomorphicKernelOn_def (Ω : Set (Fin g → ℂ))
    (k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (kc : (Fin g → ℕ) → ℝ) :
    IsDiagHolomorphicKernelOn Ω k kc =
      (IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : Fin g → ℂ) ∈ Ω ∧ Complex.IsHolomorphicKernelOn Ω k ∧
        (∀ a, 0 < kc a) ∧
        ∀ z ∈ Ω, ∀ w ∈ Ω,
          HasSum (fun a : Fin g → ℕ ↦ (kc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j)
            (k z w)) := by rfl

theorem isDiagHolomorphicKernelOn_iff {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ} :
    IsDiagHolomorphicKernelOn Ω k kc ↔
      IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : Fin g → ℂ) ∈ Ω ∧ Complex.IsHolomorphicKernelOn Ω k ∧
        (∀ a, 0 < kc a) ∧
        ∀ z ∈ Ω, ∀ w ∈ Ω,
          HasSum (fun a : Fin g → ℕ ↦ (kc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j)
            (k z w) := by rfl

/-- The domain of a diagonal holomorphic kernel is open. -/
theorem IsDiagHolomorphicKernelOn.isOpen {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) : IsOpen Ω := hk.1

/-- The domain of a diagonal holomorphic kernel is preconnected. -/
theorem IsDiagHolomorphicKernelOn.isPreconnected {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) : IsPreconnected Ω := hk.2.1

/-- The origin belongs to the domain of a diagonal holomorphic kernel. -/
theorem IsDiagHolomorphicKernelOn.zero_mem {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) : (0 : Fin g → ℂ) ∈ Ω := hk.2.2.1

/-- Every diagonal holomorphic kernel on `Ω` is a holomorphic kernel on `Ω`. -/
theorem IsDiagHolomorphicKernelOn.isHolomorphicKernelOn {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) : Complex.IsHolomorphicKernelOn Ω k := hk.2.2.2.1

/-- Every coefficient of a diagonal holomorphic kernel is strictly positive. -/
theorem IsDiagHolomorphicKernelOn.coeff_pos {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (a : Fin g → ℕ) : 0 < kc a := hk.2.2.2.2.1 a

/-- Pointwise series convergence of a diagonal holomorphic kernel on `Ω × Ω`. -/
theorem IsDiagHolomorphicKernelOn.hasSum {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) {z w : Fin g → ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    HasSum (fun a : Fin g → ℕ ↦ (kc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j)
      (k z w) :=
  hk.2.2.2.2.2 z hz w hw

/-- A diagonal holomorphic kernel agrees with `Complex.diagSeriesKernel kc` on `Ω × Ω`. -/
theorem IsDiagHolomorphicKernelOn.eq_diagSeriesKernel {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) {z w : Fin g → ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    k z w = Complex.diagSeriesKernel kc z w := by
  rw [Complex.diagSeriesKernel_def]
  exact (hk.hasSum hz hw).tsum_eq.symm

/-- The domain of a diagonal holomorphic kernel is contained in `Complex.diagConvDomain kc`. -/
theorem IsDiagHolomorphicKernelOn.subset_diagConvDomain {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) : Ω ⊆ Complex.diagConvDomain kc := by
  intro x hx
  rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hk.isOpen x hx
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  have hsum_re : HasSum (fun a : Fin g → ℕ ↦
      ((kc a : ℂ) * ∏ j : Fin g, (y j * starRingEnd ℂ (y j)) ^ a j).re) (k y y).re :=
    Complex.reCLM.hasSum (hk.hasSum (hball hy) (hball hy))
  refine hsum_re.summable.congr fun a ↦ ?_
  have hprod : (∏ j : Fin g, (y j * starRingEnd ℂ (y j)) ^ a j) =
      ((∏ j : Fin g, ‖y j‖ ^ (2 * a j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
    push_cast; rfl
  rw [hprod, ← Complex.ofReal_mul, Complex.ofReal_re, abs_of_pos (hk.coeff_pos a)]

/-- Equivalence between `IsDiagHolomorphicKernelOn` and representation via
`Complex.diagConvDomain` and `Complex.diagSeriesKernel`. -/
theorem isDiagHolomorphicKernelOn_iff_diagConvDomain {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ} :
    IsDiagHolomorphicKernelOn Ω k kc ↔
      IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : Fin g → ℂ) ∈ Ω ∧ (∀ a, 0 < kc a) ∧
        Ω ⊆ Complex.diagConvDomain kc ∧
        ∀ z ∈ Ω, ∀ w ∈ Ω, k z w = Complex.diagSeriesKernel kc z w := by
  constructor
  · intro hk
    exact ⟨hk.isOpen, hk.isPreconnected, hk.zero_mem, hk.coeff_pos, hk.subset_diagConvDomain,
      fun z hz w hw ↦ hk.eq_diagSeriesKernel hz hw⟩
  · rintro ⟨hopen, hconn, h0, hpos, hsub, heq⟩
    have hdiag := (Complex.isHolomorphicKernelOn_diagSeriesKernel (fun a ↦ (hpos a).le)).mono hsub
    have hholo : Complex.IsHolomorphicKernelOn Ω k := by
      rw [Complex.isHolomorphicKernelOn_def] at hdiag ⊢
      refine ⟨(show (fun x y : Ω ↦ k x.1 y.1) = fun x y : Ω ↦ Complex.diagSeriesKernel kc x.1 y.1
          by ext x y; exact heq x.1 x.2 y.1 y.2) ▸ hdiag.1, hdiag.2.congr ?_⟩
      rintro ⟨z, w⟩ ⟨hz, ⟨u, hu, rfl⟩⟩
      simpa only [star_star] using heq z hz u hu
    refine ⟨hopen, hconn, h0, hholo, hpos, fun z hz w hw ↦ ?_⟩
    rw [heq z hz w hw, Complex.diagSeriesKernel_def]
    exact (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (hsub hz) (hsub hw)).hasSum

/-- A *normalized diagonal holomorphic kernel* on `Ω` is a diagonal holomorphic kernel with
constant coefficient `kc 0 = 1`. -/
def IsNormalizedDiagHolomorphicKernelOn (Ω : Set (Fin g → ℂ))
    (k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (kc : (Fin g → ℕ) → ℝ) : Prop :=
  IsDiagHolomorphicKernelOn Ω k kc ∧ kc 0 = 1

theorem isNormalizedDiagHolomorphicKernelOn_def (Ω : Set (Fin g → ℂ))
    (k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (kc : (Fin g → ℕ) → ℝ) :
    IsNormalizedDiagHolomorphicKernelOn Ω k kc = (IsDiagHolomorphicKernelOn Ω k kc ∧ kc 0 = 1) := by
  rfl

theorem isNormalizedDiagHolomorphicKernelOn_iff {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ} :
    IsNormalizedDiagHolomorphicKernelOn Ω k kc ↔ IsDiagHolomorphicKernelOn Ω k kc ∧ kc 0 = 1 := by
  rfl

/-- A normalized diagonal holomorphic kernel is a diagonal holomorphic kernel. -/
theorem IsNormalizedDiagHolomorphicKernelOn.isDiagHolomorphicKernelOn {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) : IsDiagHolomorphicKernelOn Ω k kc := hk.1

/-- The constant coefficient of a normalized diagonal holomorphic kernel is `1`. -/
theorem IsNormalizedDiagHolomorphicKernelOn.coeff_zero {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) : kc 0 = 1 := hk.2

end DiagHolomorphic

/-! ### 4. Complete Carathéodory Interpolation -/

section CaratheodoryPairs

variable {g : ℕ}

/-- The block upper-triangular Carathéodory matrix `C` indexed by `F × Fin J`, with `(a, b)` block
`√(kc a / ℓc b) • c (b - a)` when `a ≤ b` and `0` otherwise. -/
def caratheodoryBlockMatrix (kc ℓc : (Fin g → ℕ) → ℝ) {F : Finset (Fin g → ℕ)} {J : ℕ}
    (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) : Matrix (F × Fin J) (F × Fin J) ℂ :=
  Matrix.of fun ai bj ↦
    if ai.1.1 ≤ bj.1.1 then
      ((Real.sqrt (kc ai.1.1 / ℓc bj.1.1) : ℝ) : ℂ) * c (bj.1.1 - ai.1.1) ai.2 bj.2
    else 0

theorem caratheodoryBlockMatrix_def (kc ℓc : (Fin g → ℕ) → ℝ) {F : Finset (Fin g → ℕ)} {J : ℕ}
    (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) :
    caratheodoryBlockMatrix kc ℓc (F := F) c = Matrix.of fun ai bj ↦
      if ai.1.1 ≤ bj.1.1 then
        ((Real.sqrt (kc ai.1.1 / ℓc bj.1.1) : ℝ) : ℂ) * c (bj.1.1 - ai.1.1) ai.2 bj.2
      else 0 := by rfl

@[simp]
theorem caratheodoryBlockMatrix_apply (kc ℓc : (Fin g → ℕ) → ℝ) {F : Finset (Fin g → ℕ)} {J : ℕ}
    (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) (a b : F) (i j : Fin J) :
    caratheodoryBlockMatrix kc ℓc (F := F) c (a, i) (b, j) =
      if a.1 ≤ b.1 then ((Real.sqrt (kc a.1 / ℓc b.1) : ℝ) : ℂ) * c (b.1 - a.1) i j else 0 := by
  rfl

/-- A pair `(k, ℓ)` of diagonal holomorphic kernels on `Ω` with coefficients `kc, ℓc` is a
*complete Carathéodory pair* if for every `J ≥ 1`, every finite co-invariant set `F`, and every
`c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ`, contractivity of `caratheodoryBlockMatrix kc ℓc c`
is equivalent to the existence of a coefficient extension `cExt` agreeing with `c` on `F` whose
power series `Φ(z) = ∑' a, z^a • (cExt a)ᴴ` converges on `Ω` and defines a contractive `J × J`
matrix multiplier from `H_k ⊗ ℂ^J` to `H_ℓ ⊗ ℂ^J`. -/
def IsCompleteCaratheodoryPair {Ω : Set (Fin g → ℂ)}
    (k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (kc ℓc : (Fin g → ℕ) → ℝ) : Prop :=
  ∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
    ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
      ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ↔
        ∃ cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ,
          (∀ a ∈ F, cExt a = c a) ∧
          (∀ z ∈ Ω, Summable fun a : Fin g → ℕ ↦ (∏ j : Fin g, z j ^ a j) • (cExt a)ᴴ) ∧
          (matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
            (fun z ↦ ∑' a : Fin g → ℕ, (∏ j : Fin g, z.1 j ^ a j) • (cExt a)ᴴ)).PosSemidef

theorem isCompleteCaratheodoryPair_def {Ω : Set (Fin g → ℂ)}
    (k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) (kc ℓc : (Fin g → ℕ) → ℝ) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc =
      (∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
        ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
          ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ↔
            ∃ cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ,
              (∀ a ∈ F, cExt a = c a) ∧
              (∀ z ∈ Ω, Summable fun a : Fin g → ℕ ↦ (∏ j : Fin g, z j ^ a j) • (cExt a)ᴴ) ∧
              (matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
                (fun z ↦ ∑' a : Fin g → ℕ,
                  (∏ j : Fin g, z.1 j ^ a j) • (cExt a)ᴴ)).PosSemidef) := by rfl

theorem isCompleteCaratheodoryPair_iff {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ} :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc ↔
      ∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
        ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
          ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 ↔
            ∃ cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ,
              (∀ a ∈ F, cExt a = c a) ∧
              (∀ z ∈ Ω, Summable fun a : Fin g → ℕ ↦ (∏ j : Fin g, z j ^ a j) • (cExt a)ᴴ) ∧
              (matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
                (fun z ↦ ∑' a : Fin g → ℕ,
                  (∏ j : Fin g, z.1 j ^ a j) • (cExt a)ᴴ)).PosSemidef := by rfl

/-- Coefficient sequences `(kc, ℓc)` satisfy the *matrix complete Carathéodory property* if for
every `J ≥ 1`, every finite co-invariant `F`, and every `c` whose Carathéodory block matrix on `F`
is a contraction, there exists an extension `cExt` agreeing with `c` on `F` whose Carathéodory
block matrix is a contraction on every finite set `G : Finset (Fin g → ℕ)`. -/
def HasMatrixCompleteCaratheodory (kc ℓc : (Fin g → ℕ) → ℝ) : Prop :=
  ∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
    ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
      ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
      ∃ cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ,
        (∀ a ∈ F, cExt a = c a) ∧
        ∀ (G : Finset (Fin g → ℕ)),
          ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin.toContinuousLinearMap‖ ≤ 1

theorem hasMatrixCompleteCaratheodory_def (kc ℓc : (Fin g → ℕ) → ℝ) :
    HasMatrixCompleteCaratheodory kc ℓc =
      (∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
        ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
          ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
          ∃ cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ,
            (∀ a ∈ F, cExt a = c a) ∧
            ∀ (G : Finset (Fin g → ℕ)),
              ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin.toContinuousLinearMap‖ ≤
                1) := by rfl

theorem hasMatrixCompleteCaratheodory_iff {kc ℓc : (Fin g → ℕ) → ℝ} :
    HasMatrixCompleteCaratheodory kc ℓc ↔
      ∀ (J : ℕ), 1 ≤ J → ∀ (F : Finset (Fin g → ℕ)), IsCoinvariant (F : Set (Fin g → ℕ)) →
        ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
          ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
          ∃ cExt : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ,
            (∀ a ∈ F, cExt a = c a) ∧
            ∀ (G : Finset (Fin g → ℕ)),
              ‖(caratheodoryBlockMatrix kc ℓc (F := G) cExt).toEuclideanLin.toContinuousLinearMap‖ ≤
                1 := by rfl

end CaratheodoryPairs

/-! ### 5. Formal Shimorin Certificates and the Master Certificate -/

section FormalAndMasterCertificates

variable {g : ℕ}

/-- A coefficient family `tc : (Fin g → ℕ) → ℝ` is a *formal Shimorin certificate* for `(kc, ℓc)` if
`tc 0 = 0`, `0 ≤ tc a` for all `a`, and there exist nonnegative coefficient families `gc, hc`
realizing the formal power-series identities `ℓ(1 - t) = g` and `1 - k(1 - t) = h`. -/
def IsFormalShimorinCertificate (kc ℓc tc : (Fin g → ℕ) → ℝ) : Prop :=
  tc 0 = 0 ∧ (∀ a, 0 ≤ tc a) ∧
    ∃ gc hc : (Fin g → ℕ) → ℝ,
      (∀ a, 0 ≤ gc a) ∧ (∀ a, 0 ≤ hc a) ∧
      gc 0 = ℓc 0 ∧ hc 0 = 1 - kc 0 ∧
      (∀ a, a ≠ 0 → ℓc a = gc a + ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u)) ∧
      (∀ a, a ≠ 0 → kc a + hc a = ∑ u ∈ multiBoxPos a, tc u * kc (a - u))

theorem isFormalShimorinCertificate_def (kc ℓc tc : (Fin g → ℕ) → ℝ) :
    IsFormalShimorinCertificate kc ℓc tc =
      (tc 0 = 0 ∧ (∀ a, 0 ≤ tc a) ∧
        ∃ gc hc : (Fin g → ℕ) → ℝ,
          (∀ a, 0 ≤ gc a) ∧ (∀ a, 0 ≤ hc a) ∧
          gc 0 = ℓc 0 ∧ hc 0 = 1 - kc 0 ∧
          (∀ a, a ≠ 0 → ℓc a = gc a + ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u)) ∧
          (∀ a, a ≠ 0 → kc a + hc a = ∑ u ∈ multiBoxPos a, tc u * kc (a - u))) := by rfl

theorem isFormalShimorinCertificate_iff {kc ℓc tc : (Fin g → ℕ) → ℝ} :
    IsFormalShimorinCertificate kc ℓc tc ↔
      tc 0 = 0 ∧ (∀ a, 0 ≤ tc a) ∧
        ∃ gc hc : (Fin g → ℕ) → ℝ,
          (∀ a, 0 ≤ gc a) ∧ (∀ a, 0 ≤ hc a) ∧
          gc 0 = ℓc 0 ∧ hc 0 = 1 - kc 0 ∧
          (∀ a, a ≠ 0 → ℓc a = gc a + ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u)) ∧
          (∀ a, a ≠ 0 → kc a + hc a = ∑ u ∈ multiBoxPos a, tc u * kc (a - u)) := by rfl

/-- Elimination of `gc` and `hc`: `tc` is a formal Shimorin certificate for `(kc, ℓc)` if and only
if `tc 0 = 0`, `0 ≤ tc a`, `0 ≤ ℓc 0`, `kc 0 ≤ 1`, and for all `a ≠ 0`,
`∑_{0 < u ≤ a} tc u * ℓc (a - u) ≤ ℓc a` and `kc a ≤ ∑_{0 < u ≤ a} tc u * kc (a - u)`. -/
theorem isFormalShimorinCertificate_iff_le {kc ℓc tc : (Fin g → ℕ) → ℝ} :
    IsFormalShimorinCertificate kc ℓc tc ↔
      tc 0 = 0 ∧ (∀ a, 0 ≤ tc a) ∧ 0 ≤ ℓc 0 ∧ kc 0 ≤ 1 ∧
        (∀ a, a ≠ 0 → ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u) ≤ ℓc a) ∧
        (∀ a, a ≠ 0 → kc a ≤ ∑ u ∈ multiBoxPos a, tc u * kc (a - u)) := by
  classical
  constructor
  · rintro ⟨ht0, htnn, gc, hc, hgnn, hhnn, hg0, hh0, hℓ, hk⟩
    refine ⟨ht0, htnn, hg0 ▸ hgnn 0, by linarith [hhnn 0], fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · linarith [hℓ a ha, hgnn a]
    · linarith [hk a ha, hhnn a]
  · rintro ⟨ht0, htnn, hℓ0, hk0, hℓ, hk⟩
    refine ⟨ht0, htnn,
      fun a ↦ if a = 0 then ℓc 0 else ℓc a - ∑ u ∈ multiBoxPos a, tc u * ℓc (a - u),
      fun a ↦ if a = 0 then 1 - kc 0 else (∑ u ∈ multiBoxPos a, tc u * kc (a - u)) - kc a,
      fun a ↦ ?_, fun a ↦ ?_, by simp, by simp,
      fun a ha ↦ by simp [ha], fun a ha ↦ by simp [ha]⟩
    · dsimp only; split_ifs with ha
      · exact hℓ0
      · linarith [hℓ a ha]
    · dsimp only; split_ifs with ha
      · linarith
      · linarith [hk a ha]

/-- A coefficient pair `(kc, ℓc)` *has a formal Shimorin certificate* if there exists `tc`
satisfying `IsFormalShimorinCertificate kc ℓc tc`. -/
def HasFormalShimorinCertificate (kc ℓc : (Fin g → ℕ) → ℝ) : Prop :=
  ∃ tc : (Fin g → ℕ) → ℝ, IsFormalShimorinCertificate kc ℓc tc

theorem hasFormalShimorinCertificate_def (kc ℓc : (Fin g → ℕ) → ℝ) :
    HasFormalShimorinCertificate kc ℓc =
      ∃ tc : (Fin g → ℕ) → ℝ, IsFormalShimorinCertificate kc ℓc tc := by rfl

theorem hasFormalShimorinCertificate_iff {kc ℓc : (Fin g → ℕ) → ℝ} :
    HasFormalShimorinCertificate kc ℓc ↔
      ∃ tc : (Fin g → ℕ) → ℝ, IsFormalShimorinCertificate kc ℓc tc := by rfl

/-- The coefficients `ϑ_b` of the *master certificate* associated with `kc : (Fin g → ℕ) → ℝ`,
defined recursively by `ϑ_0 = 0`, `ϑ_b = kc b` when `|b| = 1`, and
`ϑ_b = max 0 (kc b - ∑_{w+u=b, w≠0, u≠0} ϑ_w * kc_u)` for `|b| > 1`. -/
def masterCertCoeff (kc : (Fin g → ℕ) → ℝ) (b : Fin g → ℕ) : ℝ :=
  if b = 0 then 0
  else if multiLen b = 1 then kc b
  else max 0 (kc b - ∑ w ∈ (multiBox b).attach,
    if hw : w.1 ≠ 0 ∧ w.1 ≠ b then
      have : multiLen w.1 < multiLen b :=
        multiLen_lt_of_lt (lt_of_le_of_ne (mem_multiBox_iff.mp w.2) hw.2)
      masterCertCoeff kc w.1 * kc (b - w.1)
    else 0)
termination_by multiLen b

@[simp]
theorem masterCertCoeff_zero (kc : (Fin g → ℕ) → ℝ) : masterCertCoeff kc 0 = 0 := by
  rw [masterCertCoeff]; simp

/-- For every multi-index `b` of length `1`, `masterCertCoeff kc b = kc b`. -/
theorem masterCertCoeff_of_multiLen_eq_one (kc : (Fin g → ℕ) → ℝ) {b : Fin g → ℕ}
    (hb : multiLen b = 1) : masterCertCoeff kc b = kc b := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  rw [masterCertCoeff]; simp [hb0, hb]

@[simp]
theorem masterCertCoeff_single (kc : (Fin g → ℕ) → ℝ) (j : Fin g) :
    masterCertCoeff kc (Pi.single j 1) = kc (Pi.single j 1) :=
  masterCertCoeff_of_multiLen_eq_one kc (multiLen_single j 1)

/-- Recursive formula for `masterCertCoeff kc b` when `1 < multiLen b`. -/
theorem masterCertCoeff_of_one_lt_multiLen (kc : (Fin g → ℕ) → ℝ) {b : Fin g → ℕ}
    (hb : 1 < multiLen b) :
    masterCertCoeff kc b =
      max 0 (kc b - ∑ w ∈ multiBoxProper b, masterCertCoeff kc w * kc (b - w)) := by
  classical
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hb1 : multiLen b ≠ 1 := by omega
  rw [masterCertCoeff]
  simp only [hb0, hb1, ↓reduceIte]
  congr 2
  have hdite :
      (∑ x ∈ (multiBox b).attach,
        if h : x.1 ≠ 0 ∧ x.1 ≠ b then masterCertCoeff kc x.1 * kc (b - x.1) else 0) =
      ∑ x ∈ (multiBox b).attach,
        if x.1 ≠ 0 ∧ x.1 ≠ b then masterCertCoeff kc x.1 * kc (b - x.1) else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> rfl
  rw [hdite, Finset.sum_attach (s := multiBox b)
    (f := fun w ↦ if w ≠ 0 ∧ w ≠ b then masterCertCoeff kc w * kc (b - w) else 0)]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext w; simp

/-- Uniform formula for `masterCertCoeff kc b` for all `b ≠ 0` whenever `0 ≤ kc b`. -/
theorem masterCertCoeff_ne_zero_of_nonneg (kc : (Fin g → ℕ) → ℝ) {b : Fin g → ℕ}
    (hk : 0 ≤ kc b) (hb : b ≠ 0) :
    masterCertCoeff kc b =
      max 0 (kc b - ∑ w ∈ multiBoxProper b, masterCertCoeff kc w * kc (b - w)) := by
  have hpos : 0 < multiLen b := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp hb)
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hpos) with hgt | heq
  · exact masterCertCoeff_of_one_lt_multiLen kc hgt
  · rw [masterCertCoeff_of_multiLen_eq_one kc heq.symm]
    have hemp : multiBoxProper b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_multiBoxProper_iff] at hw
      have hwpos : 0 < multiLen w := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp hw.2.1)
      have hlt : multiLen w < multiLen b := multiLen_lt_of_lt (lt_of_le_of_ne hw.1 hw.2.2)
      omega
    rw [hemp, Finset.sum_empty, sub_zero, max_eq_right hk]

/-- The master certificate kernel `s(z, w) = (1 - ϑ(z conj w))⁻¹` associated with `kc`. -/
def masterCertKernel (kc : (Fin g → ℕ) → ℝ) (z w : Fin g → ℂ) : ℂ :=
  (1 - Complex.diagSeriesKernel (masterCertCoeff kc) z w)⁻¹

theorem masterCertKernel_def (kc : (Fin g → ℕ) → ℝ) (z w : Fin g → ℂ) :
    masterCertKernel kc z w = (1 - Complex.diagSeriesKernel (masterCertCoeff kc) z w)⁻¹ := by rfl

@[simp]
theorem masterCertKernel_apply (kc : (Fin g → ℕ) → ℝ) (z w : Fin g → ℂ) :
    masterCertKernel kc z w = (1 - Complex.diagSeriesKernel (masterCertCoeff kc) z w)⁻¹ := by rfl

end FormalAndMasterCertificates

/-! ### 6. Bergman Kernel and Regular Holomorphic Kernels -/

section BergmanAndRegular

/-- The Bergman kernel `𝔟(z, w) = ((1 - z * conj w) ^ 2)⁻¹` on `ℂ`. -/
def bergmanKernel (z w : ℂ) : ℂ := ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹

theorem bergmanKernel_def (z w : ℂ) :
    bergmanKernel z w = ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by rfl

@[simp, grind =]
theorem bergmanKernel_apply (z w : ℂ) :
    bergmanKernel z w = ((1 - z * starRingEnd ℂ w) ^ 2)⁻¹ := by rfl

/-- A scalar kernel `ℓ : ℂ → ℂ → ℂ` with double power-series coefficients `ℓc : ℕ → ℕ → ℂ` is a
*regular holomorphic kernel* on `Metric.ball (0 : ℂ) r` if `0 < r`, `ℓ` is positive semidefinite on
`Metric.ball (0 : ℂ) r`, `ℓ(z, w) = ∑_{i,j} ℓc i j * z^i * conj(w^j)` on
`Metric.ball (0 : ℂ) r × Metric.ball (0 : ℂ) r`, every finite collection of kernel columns at
distinct points sufficiently close to `0` is linearly independent, and all principal determinants of
`ℓc` are nonzero. -/
def IsRegularHolomorphicKernelOn (r : ℝ) (ℓ : ℂ → ℂ → ℂ) (ℓc : ℕ → ℕ → ℂ) : Prop :=
  0 < r ∧
    Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) ∧
    (∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
      HasSum (fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (ℓ z w)) ∧
    (∃ δ > 0, δ ≤ r ∧ ∀ (n : ℕ) (z : Fin n → ℂ), Function.Injective z →
      (∀ i, z i ∈ ball (0 : ℂ) δ) →
      LinearIndependent ℂ (fun i : Fin n ↦ fun w : ball (0 : ℂ) r ↦ ℓ w.1 (z i))) ∧
    (∀ (m : ℕ) (s : Fin (m + 1) → ℕ), Function.Injective s →
      (Matrix.of fun i j : Fin (m + 1) ↦ ℓc (s i) (s j)).det ≠ 0)

theorem isRegularHolomorphicKernelOn_def (r : ℝ) (ℓ : ℂ → ℂ → ℂ) (ℓc : ℕ → ℕ → ℂ) :
    IsRegularHolomorphicKernelOn r ℓ ℓc =
      (0 < r ∧
        Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) ∧
        (∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
          HasSum (fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (ℓ z w)) ∧
        (∃ δ > 0, δ ≤ r ∧ ∀ (n : ℕ) (z : Fin n → ℂ), Function.Injective z →
          (∀ i, z i ∈ ball (0 : ℂ) δ) →
          LinearIndependent ℂ (fun i : Fin n ↦ fun w : ball (0 : ℂ) r ↦ ℓ w.1 (z i))) ∧
        (∀ (m : ℕ) (s : Fin (m + 1) → ℕ), Function.Injective s →
          (Matrix.of fun i j : Fin (m + 1) ↦ ℓc (s i) (s j)).det ≠ 0)) := by rfl

theorem isRegularHolomorphicKernelOn_iff {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ} :
    IsRegularHolomorphicKernelOn r ℓ ℓc ↔
      0 < r ∧
        Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) ∧
        (∀ z ∈ ball (0 : ℂ) r, ∀ w ∈ ball (0 : ℂ) r,
          HasSum (fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (ℓ z w)) ∧
        (∃ δ > 0, δ ≤ r ∧ ∀ (n : ℕ) (z : Fin n → ℂ), Function.Injective z →
          (∀ i, z i ∈ ball (0 : ℂ) δ) →
          LinearIndependent ℂ (fun i : Fin n ↦ fun w : ball (0 : ℂ) r ↦ ℓ w.1 (z i))) ∧
        (∀ (m : ℕ) (s : Fin (m + 1) → ℕ), Function.Injective s →
          (Matrix.of fun i j : Fin (m + 1) ↦ ℓc (s i) (s j)).det ≠ 0) := by rfl

/-- A regular holomorphic kernel on `ball (0 : ℂ) r` has positive radius `0 < r`. -/
theorem IsRegularHolomorphicKernelOn.radius_pos {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) : 0 < r := hℓ.1

/-- A regular holomorphic kernel on `ball (0 : ℂ) r` is positive semidefinite on `ball 0 r`. -/
theorem IsRegularHolomorphicKernelOn.posSemidef {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) :
    Matrix.PosSemidef (fun z w : ball (0 : ℂ) r ↦ ℓ z.1 w.1) := hℓ.2.1

/-- Power-series convergence for a regular holomorphic kernel on `ball (0 : ℂ) r`. -/
theorem IsRegularHolomorphicKernelOn.hasSum {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) r) (hw : w ∈ ball (0 : ℂ) r) :
    HasSum (fun p : ℕ × ℕ ↦ ℓc p.1 p.2 * z ^ p.1 * starRingEnd ℂ (w ^ p.2)) (ℓ z w) :=
  hℓ.2.2.1 z hz w hw

/-- Local linear independence of kernel columns for a regular holomorphic kernel. -/
theorem IsRegularHolomorphicKernelOn.exists_ball_linearIndependent {r : ℝ} {ℓ : ℂ → ℂ → ℂ}
    {ℓc : ℕ → ℕ → ℂ} (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) :
    ∃ δ > 0, δ ≤ r ∧ ∀ (n : ℕ) (z : Fin n → ℂ), Function.Injective z →
      (∀ i, z i ∈ ball (0 : ℂ) δ) →
      LinearIndependent ℂ (fun i : Fin n ↦ fun w : ball (0 : ℂ) r ↦ ℓ w.1 (z i)) :=
  hℓ.2.2.2.1

/-- Nonvanishing of every principal minor of the coefficient matrix of a regular holomorphic
kernel. -/
theorem IsRegularHolomorphicKernelOn.principal_det_ne_zero {r : ℝ} {ℓ : ℂ → ℂ → ℂ}
    {ℓc : ℕ → ℕ → ℂ} (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) {m : ℕ}
    {s : Fin (m + 1) → ℕ} (hs : Function.Injective s) :
    (Matrix.of fun i j : Fin (m + 1) ↦ ℓc (s i) (s j)).det ≠ 0 :=
  hℓ.2.2.2.2 m s hs

/-- Nonvanishing of all leading principal minors of the coefficient matrix of a regular holomorphic
kernel. -/
theorem IsRegularHolomorphicKernelOn.coeff_det_ne_zero {r : ℝ} {ℓ : ℂ → ℂ → ℂ} {ℓc : ℕ → ℕ → ℂ}
    (hℓ : IsRegularHolomorphicKernelOn r ℓ ℓc) (n : ℕ) :
    (Matrix.of fun i j : Fin (n + 1) ↦ ℓc i.1 j.1).det ≠ 0 :=
  hℓ.principal_det_ne_zero Fin.val_injective

end BergmanAndRegular

end Papers.arxiv_2405_16319
