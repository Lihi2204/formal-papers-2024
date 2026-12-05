module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Buchała, "Unitarily equivalent
   bilateral weighted shifts with operator weights", arXiv:2402.08770,
   https://arxiv.org/abs/2402.08770, DOI: https://doi.org/10.7494/OpMath.2024.44.5.651. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Complex.Order
public import TauCeti.Analysis.InnerProductSpace.Modulus
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
public import TauCeti.Analysis.InnerProductSpace.HilbertSum
public import TauCeti.Analysis.Normed.Lp.MapCLM
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Fuglede
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Preliminaries on Bilateral Weighted Shifts with Operator Weights

This module develops the foundational Hilbert-space and operator-theoretic infrastructure for
bilateral weighted shifts with bounded operator weights on `ℓ²(ℤ, H)` over `ℂ`.

## Main declarations

* `l2Z`: the Hilbert sum `ℓ²(ℤ, H) = lp (fun _ : ℤ ↦ H) 2`.
* `IsStrictPositiveOp`: strictly positive bounded operators `∀ h ≠ 0, 0 < ⟪T h, h⟫_ℂ`, together
  with self-adjointness, `T.IsPositive`, `T.modulus = T`, injectivity, and quasi-invertibility.
* `IsQuasiInvertible`: operators with trivial kernel and trivial adjoint kernel (equivalently
  injective with dense range), closure under composition, adjoints, moduli, and unitarity of
  the polar factor.
* `IsUnitarilyEquivalent`: unitary equivalence `∃ U ∈ unitary, U ∘L S = T ∘L U`, invariance under
  adjoints and moduli.
* `IsDoublyCommuting`: doubly commuting families (`A B = B A` and `A† B = B A†`), relation to
  commuting normal operators via Fuglede's theorem, and factorization `(A ∘L B).modulus =
  A.modulus ∘L B.modulus`.
* `coordProjZ`, `coordSingleZ`, `matrixEntry`: infinite operator matrices `[T_{i,j}]_{i,j ∈ ℤ}` on
  `l2Z H`, adjoints, strong matrix multiplication, and extensionality.
* `IsUniformlyBounded`, `diagOp`: diagonal operators `D[(A_i)_{i ∈ ℤ}]` on `l2Z H`.
* `bilateralShift`, `unweightedShift`, `unweightedShiftUnit`, `IsDiagonalForm`: bilateral weighted
  shifts with operator weights, the unitary unweighted bilateral shift `F`, and operators of
  diagonal form `F^k D[(A_i)_{i ∈ ℤ}]`.

## Source correspondence

Formalizes Section 2 (`preliminaries.tex`, up to the definition of diagonal form) together with
supporting algebraic/modulus lemmas used in Section 3 (`unitary_equivalence.tex`) of
`arXiv:2402.08770`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_08770

open scoped InnerProduct InnerProductSpace ENNReal ComplexOrder lp
open ContinuousLinearMap

/-! ### The Hilbert sum `ℓ²(ℤ, H)` -/

/-- The Hilbert direct sum `ℓ²(ℤ, H)` of countably many copies of `H` indexed by `ℤ`. -/
abbrev l2Z (H : Type*) [NormedAddCommGroup H] :=
  lp (fun _ : ℤ ↦ H) 2

/-! ### Strictly positive operators -/

section StrictPositive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator `T : H →L[ℂ] H` is strictly positive if `0 < ⟪T h, h⟫_ℂ` in the complex partial
order for every nonzero `h : H`. -/
def IsStrictPositiveOp (T : H →L[ℂ] H) : Prop :=
  ∀ h : H, h ≠ 0 → (0 : ℂ) < ⟪T h, h⟫_ℂ

/-- Definitional unfolding of `IsStrictPositiveOp`. -/
theorem isStrictPositiveOp_def {T : H →L[ℂ] H} :
    IsStrictPositiveOp T ↔ ∀ h : H, h ≠ 0 → (0 : ℂ) < ⟪T h, h⟫_ℂ :=
  Iff.rfl

/-- Characterization of `IsStrictPositiveOp` in terms of real and imaginary parts of the
quadratic form `⟪T h, h⟫_ℂ`. -/
theorem isStrictPositiveOp_iff {T : H →L[ℂ] H} :
    IsStrictPositiveOp T ↔ ∀ h : H, h ≠ 0 → 0 < (⟪T h, h⟫_ℂ).re ∧ (⟪T h, h⟫_ℂ).im = 0 := by
  refine forall₂_congr fun h _ ↦ ?_
  rw [Complex.pos_iff, eq_comm]

/-- A strictly positive operator is positive in the Loewner / Mathlib sense. -/
theorem IsStrictPositiveOp.isPositive {T : H →L[ℂ] H} (hT : IsStrictPositiveOp T) :
    T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  by_cases hx : x = 0
  · subst hx
    simp
  · obtain ⟨hre, him⟩ := (isStrictPositiveOp_iff.1 hT) x hx
    exact ⟨Complex.ext rfl (by simpa using him.symm), hre.le⟩

/-- A strictly positive operator on a complex Hilbert space is self-adjoint. -/
theorem IsStrictPositiveOp.isSelfAdjoint [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsStrictPositiveOp T) : IsSelfAdjoint T :=
  hT.isPositive.isSelfAdjoint

/-- A strictly positive operator equals its own modulus. -/
theorem IsStrictPositiveOp.modulus_eq [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsStrictPositiveOp T) : T.modulus = T :=
  hT.isPositive.modulus_eq

/-- A strictly positive operator is injective. -/
theorem IsStrictPositiveOp.injective {T : H →L[ℂ] H} (hT : IsStrictPositiveOp T) :
    Function.Injective T := by
  rw [injective_iff_map_eq_zero]
  intro h hh
  by_contra h0
  have hpos := hT h h0
  rw [hh, inner_zero_left] at hpos
  exact lt_irrefl (0 : ℂ) hpos

end StrictPositive

/-! ### Quasi-invertible operators -/

section QuasiInvertible

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator `T : H →L[ℂ] H` is quasi-invertible if both `T` and `T†` have trivial kernel. -/
def IsQuasiInvertible (T : H →L[ℂ] H) : Prop :=
  T.ker = ⊥ ∧ (T†).ker = ⊥

/-- Definitional unfolding of `IsQuasiInvertible`. -/
theorem isQuasiInvertible_def {T : H →L[ℂ] H} :
    IsQuasiInvertible T ↔ T.ker = ⊥ ∧ (T†).ker = ⊥ :=
  Iff.rfl

/-- Characterization of `IsQuasiInvertible` in terms of kernels. -/
theorem isQuasiInvertible_iff {T : H →L[ℂ] H} :
    IsQuasiInvertible T ↔ T.ker = ⊥ ∧ (T†).ker = ⊥ :=
  Iff.rfl

/-- An operator is quasi-invertible iff both it and its adjoint are injective. -/
theorem isQuasiInvertible_iff_injective {T : H →L[ℂ] H} :
    IsQuasiInvertible T ↔ Function.Injective T ∧ Function.Injective (T†) := by
  simp only [isQuasiInvertible_def, LinearMap.ker_eq_bot, coe_coe]

/-- An operator is quasi-invertible iff it is injective and has dense range. -/
theorem isQuasiInvertible_iff_injective_and_denseRange {T : H →L[ℂ] H} :
    IsQuasiInvertible T ↔ Function.Injective T ∧ DenseRange T := by
  rw [isQuasiInvertible_def, LinearMap.ker_eq_bot, coe_coe, ← orthogonal_range,
    ← Submodule.topologicalClosure_eq_top_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [denseRange_iff_closure_range, SetLike.ext'_iff, Submodule.topologicalClosure_coe,
    Submodule.top_coe, LinearMap.coe_range, coe_coe]

/-- A quasi-invertible operator is injective. -/
theorem IsQuasiInvertible.injective {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) :
    Function.Injective T :=
  (isQuasiInvertible_iff_injective.1 hT).1

/-- The adjoint of a quasi-invertible operator is injective. -/
theorem IsQuasiInvertible.injective_adjoint {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) :
    Function.Injective (T†) :=
  (isQuasiInvertible_iff_injective.1 hT).2

/-- A quasi-invertible operator has dense range. -/
theorem IsQuasiInvertible.denseRange {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) :
    DenseRange T :=
  (isQuasiInvertible_iff_injective_and_denseRange.1 hT).2

/-- The adjoint of a quasi-invertible operator is quasi-invertible. -/
theorem IsQuasiInvertible.adjoint {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) :
    IsQuasiInvertible (T†) :=
  ⟨hT.2, by simpa only [adjoint_adjoint] using hT.1⟩

/-- The adjoint of a quasi-invertible operator has dense range. -/
theorem IsQuasiInvertible.denseRange_adjoint {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) :
    DenseRange (T†) :=
  hT.adjoint.denseRange

/-- The identity operator is quasi-invertible. -/
theorem isQuasiInvertible_id : IsQuasiInvertible (ContinuousLinearMap.id ℂ H) :=
  isQuasiInvertible_iff_injective.2
    ⟨fun _ _ h ↦ h, by rw [adjoint_id]; exact fun _ _ h ↦ h⟩

/-- The composition of two quasi-invertible operators is quasi-invertible. -/
theorem IsQuasiInvertible.comp {T S : H →L[ℂ] H}
    (hT : IsQuasiInvertible T) (hS : IsQuasiInvertible S) :
    IsQuasiInvertible (T ∘L S) := by
  rw [isQuasiInvertible_iff_injective, adjoint_comp]
  exact ⟨hT.injective.comp hS.injective, hS.injective_adjoint.comp hT.injective_adjoint⟩

/-- The modulus of a quasi-invertible operator is quasi-invertible. -/
theorem IsQuasiInvertible.modulus {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) :
    IsQuasiInvertible T.modulus :=
  ⟨by rw [ker_modulus, hT.1], by rw [adjoint_modulus, ker_modulus, hT.1]⟩

/-- The modulus of a quasi-invertible operator has dense range. -/
theorem IsQuasiInvertible.denseRange_modulus {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) :
    DenseRange T.modulus :=
  hT.modulus.denseRange

/-- Right-cancellation on the range of a quasi-invertible operator. -/
theorem IsQuasiInvertible.eq_of_comp_eq {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    [T2Space K] {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) {A B : H →L[ℂ] K}
    (h : A ∘L T = B ∘L T) : A = B :=
  DFunLike.coe_injective
    (hT.denseRange.equalizer A.continuous B.continuous (funext fun y ↦ congr($h y)))

/-- Right-cancellation on the range of the modulus of a quasi-invertible operator. -/
theorem IsQuasiInvertible.eq_of_comp_modulus_eq {K : Type*} [NormedAddCommGroup K]
    [NormedSpace ℂ K] [T2Space K] {T : H →L[ℂ] H} (hT : IsQuasiInvertible T)
    {A B : H →L[ℂ] K} (h : A ∘L T.modulus = B ∘L T.modulus) : A = B :=
  hT.modulus.eq_of_comp_eq h

/-- Left-cancellation by a quasi-invertible operator. -/
theorem IsQuasiInvertible.eq_of_eq_comp {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) {A B : K →L[ℂ] H}
    (h : T ∘L A = T ∘L B) : A = B := by
  ext x
  exact hT.injective (congr($h x))

/-- The polar factor of a quasi-invertible operator is unitary. -/
theorem IsQuasiInvertible.polarFactor_mem_unitary {T : H →L[ℂ] H} (hT : IsQuasiInvertible T) :
    T.polarFactor ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def,
    T.adjoint_polarFactor_comp_polarFactor, T.polarFactor_comp_adjoint_polarFactor]
  have h1 : T.kerᗮ = ⊤ := by rw [hT.1, Submodule.bot_orthogonal_eq_top]
  have h2 : T.range.topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, orthogonal_range, hT.2]
  refine ⟨ext fun x ↦ ?_, ext fun x ↦ ?_⟩
  · rw [one_apply_eq_self, Submodule.starProjection_eq_self_iff, h1]
    trivial
  · rw [one_apply_eq_self, Submodule.starProjection_eq_self_iff, h2]
    trivial

/-- Every unitary operator is quasi-invertible. -/
theorem mem_unitary_isQuasiInvertible {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    IsQuasiInvertible U := by
  rw [Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def] at hU
  rw [isQuasiInvertible_iff_injective]
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
  · have h1 := congr($(hU.1) x)
    have h2 := congr($(hU.1) y)
    simp only [comp_apply, one_apply_eq_self] at h1 h2
    rw [← h1, ← h2, hxy]
  · have h1 := congr($(hU.2) x)
    have h2 := congr($(hU.2) y)
    simp only [comp_apply, one_apply_eq_self] at h1 h2
    rw [← h1, ← h2, hxy]

/-- A strictly positive operator is quasi-invertible. -/
theorem IsStrictPositiveOp.isQuasiInvertible {T : H →L[ℂ] H} (hT : IsStrictPositiveOp T) :
    IsQuasiInvertible T := by
  have hker : T.ker = ⊥ := LinearMap.ker_eq_bot.2 hT.injective
  refine ⟨hker, ?_⟩
  rw [hT.isSelfAdjoint.adjoint_eq]
  exact hker

end QuasiInvertible

/-! ### Unitary equivalence -/

section UnitaryEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Two operators `T, S : H →L[ℂ] H` are unitarily equivalent if `U ∘L S = T ∘L U` for some
unitary operator `U`. -/
def IsUnitarilyEquivalent (T S : H →L[ℂ] H) : Prop :=
  ∃ U ∈ unitary (H →L[ℂ] H), U ∘L S = T ∘L U

/-- Definitional unfolding of `IsUnitarilyEquivalent`. -/
theorem isUnitarilyEquivalent_def {T S : H →L[ℂ] H} :
    IsUnitarilyEquivalent T S ↔ ∃ U ∈ unitary (H →L[ℂ] H), U ∘L S = T ∘L U :=
  Iff.rfl

/-- Characterization of unitary equivalence. -/
theorem isUnitarilyEquivalent_iff {T S : H →L[ℂ] H} :
    IsUnitarilyEquivalent T S ↔ ∃ U ∈ unitary (H →L[ℂ] H), U ∘L S = T ∘L U :=
  Iff.rfl

/-- Unitary equivalence is reflexive. -/
theorem IsUnitarilyEquivalent.refl (T : H →L[ℂ] H) : IsUnitarilyEquivalent T T :=
  ⟨1, one_mem _, by rw [one_def, id_comp, comp_id]⟩

/-- Unitary equivalence is symmetric. -/
theorem IsUnitarilyEquivalent.symm {T S : H →L[ℂ] H} (h : IsUnitarilyEquivalent T S) :
    IsUnitarilyEquivalent S T := by
  obtain ⟨U, hU, hUST⟩ := h
  refine ⟨U†, ?_, ?_⟩
  · simpa only [← star_eq_adjoint] using Unitary.star_mem hU
  · have hU' := Unitary.mem_iff.1 hU
    simp only [star_eq_adjoint, mul_def, one_def] at hU'
    calc U† ∘L T = U† ∘L T ∘L (U ∘L U†) := by rw [hU'.2, comp_id]
      _ = U† ∘L (T ∘L U) ∘L U† := by simp only [comp_assoc]
      _ = U† ∘L (U ∘L S) ∘L U† := by rw [hUST]
      _ = (U† ∘L U) ∘L S ∘L U† := by simp only [comp_assoc]
      _ = S ∘L U† := by rw [hU'.1, id_comp]

/-- Unitary equivalence is transitive. -/
theorem IsUnitarilyEquivalent.trans {T S R : H →L[ℂ] H}
    (hTS : IsUnitarilyEquivalent T S) (hSR : IsUnitarilyEquivalent S R) :
    IsUnitarilyEquivalent T R := by
  obtain ⟨U, hU, hUST⟩ := hTS
  obtain ⟨V, hV, hVRS⟩ := hSR
  refine ⟨U ∘L V, (unitary (H →L[ℂ] H)).mul_mem hU hV, ?_⟩
  calc (U ∘L V) ∘L R = U ∘L (V ∘L R) := comp_assoc _ _ _
    _ = U ∘L (S ∘L V) := by rw [hVRS]
    _ = (U ∘L S) ∘L V := (comp_assoc _ _ _).symm
    _ = (T ∘L U) ∘L V := by rw [hUST]
    _ = T ∘L (U ∘L V) := comp_assoc _ _ _

/-- If a unitary operator intertwines `S` and `T` (`U ∘L S = T ∘L U`), then it also intertwines
`S†` and `T†` (`U ∘L S† = T† ∘L U`). -/
theorem comp_adjoint_eq_adjoint_comp_of_mem_unitary {U T S : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (h : U ∘L S = T ∘L U) :
    U ∘L S† = T† ∘L U := by
  have hadj := congrArg ContinuousLinearMap.adjoint h
  rw [adjoint_comp, adjoint_comp] at hadj
  have hU' := Unitary.mem_iff.1 hU
  simp only [star_eq_adjoint, mul_def, one_def] at hU'
  calc U ∘L S† = U ∘L ((S† ∘L U†) ∘L U) := by
        rw [comp_assoc (S†) (U†) U, hU'.1, comp_id]
    _ = U ∘L ((U† ∘L T†) ∘L U) := by rw [hadj]
    _ = (U ∘L U†) ∘L T† ∘L U := by simp only [comp_assoc]
    _ = T† ∘L U := by rw [hU'.2, id_comp]

/-- If `T` and `S` are unitarily equivalent, then so are `T†` and `S†` (via the same unitary). -/
theorem IsUnitarilyEquivalent.adjoint {T S : H →L[ℂ] H} (h : IsUnitarilyEquivalent T S) :
    IsUnitarilyEquivalent (T†) (S†) := by
  obtain ⟨U, hU, hUST⟩ := h
  exact ⟨U, hU, comp_adjoint_eq_adjoint_comp_of_mem_unitary hU hUST⟩

/-- If a unitary operator intertwines `S` and `T`, then it also intertwines `S.modulus` and
`T.modulus`. -/
theorem comp_modulus_eq_modulus_comp_of_mem_unitary {U T S : H →L[ℂ] H}
    (hU : U ∈ unitary (H →L[ℂ] H)) (h : U ∘L S = T ∘L U) :
    U ∘L S.modulus = T.modulus ∘L U := by
  let e : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨U, hU⟩
  have he : (e : H →L[ℂ] H) = U := rfl
  have he_symm : (e.symm : H →L[ℂ] H) = U† := by
    rw [← LinearIsometryEquiv.adjoint_eq_symm, he]
  have hU' := Unitary.mem_iff.1 hU
  simp only [star_eq_adjoint, mul_def, one_def] at hU'
  have hT : T = (e : H →L[ℂ] H) ∘L S ∘L (e.symm : H →L[ℂ] H) := by
    rw [he, he_symm, ← comp_assoc, h, comp_assoc, hU'.2, comp_id]
  have hmod := ContinuousLinearMap.modulus_conj e e S
  rw [← hT, he, he_symm] at hmod
  calc U ∘L S.modulus = U ∘L S.modulus ∘L (U† ∘L U) := by rw [hU'.1, comp_id]
    _ = (U ∘L S.modulus ∘L U†) ∘L U := by simp only [comp_assoc]
    _ = T.modulus ∘L U := by rw [← hmod]

/-- If `T` and `S` are unitarily equivalent, then so are their moduli. -/
theorem IsUnitarilyEquivalent.modulus {T S : H →L[ℂ] H} (h : IsUnitarilyEquivalent T S) :
    IsUnitarilyEquivalent T.modulus S.modulus := by
  obtain ⟨U, hU, hUST⟩ := h
  exact ⟨U, hU, comp_modulus_eq_modulus_comp_of_mem_unitary hU hUST⟩

end UnitaryEquivalence

/-! ### Doubly commuting families and modulus factorization -/

section DoublyCommuting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family `F : ι → H →L[ℂ] H` is doubly commuting if every pair `(F i, F j)` commutes and
`((F i)†, F j)` commutes. -/
def IsDoublyCommuting {ι : Type*} (F : ι → H →L[ℂ] H) : Prop :=
  ∀ i j, Commute (F i) (F j) ∧ Commute ((F i)†) (F j)

/-- Definitional unfolding of `IsDoublyCommuting`. -/
theorem isDoublyCommuting_def {ι : Type*} {F : ι → H →L[ℂ] H} :
    IsDoublyCommuting F ↔ ∀ i j, Commute (F i) (F j) ∧ Commute ((F i)†) (F j) :=
  Iff.rfl

/-- Characterization of a doubly commuting family. -/
theorem isDoublyCommuting_iff {ι : Type*} {F : ι → H →L[ℂ] H} :
    IsDoublyCommuting F ↔ ∀ i j, Commute (F i) (F j) ∧ Commute ((F i)†) (F j) :=
  Iff.rfl

/-- In a doubly commuting family, every pair of operators commutes. -/
theorem IsDoublyCommuting.commute {ι : Type*} {F : ι → H →L[ℂ] H}
    (hF : IsDoublyCommuting F) (i j : ι) : Commute (F i) (F j) :=
  (hF i j).1

/-- In a doubly commuting family, the adjoint of any member commutes with any member. -/
theorem IsDoublyCommuting.commute_adjoint {ι : Type*} {F : ι → H →L[ℂ] H}
    (hF : IsDoublyCommuting F) (i j : ι) : Commute ((F i)†) (F j) :=
  (hF i j).2

/-- The family of adjoints of a doubly commuting family is doubly commuting. -/
theorem IsDoublyCommuting.adjoint {ι : Type*} {F : ι → H →L[ℂ] H}
    (hF : IsDoublyCommuting F) : IsDoublyCommuting (fun i ↦ (F i)†) := fun i j ↦ by
  refine ⟨?_, ?_⟩
  · simpa only [← star_eq_adjoint] using (hF i j).1.star_star
  · rw [adjoint_adjoint]
    exact (hF j i).2.symm

/-- A pairwise commuting family of normal operators is doubly commuting, by the
Fuglede–Putnam–Rosenblum theorem. -/
theorem isDoublyCommuting_of_pairwise_commute_isStarNormal {ι : Type*} {F : ι → H →L[ℂ] H}
    (hn : ∀ i, IsStarNormal (F i)) (hc : ∀ i j, Commute (F i) (F j)) :
    IsDoublyCommuting F := fun i j ↦ by
  refine ⟨hc i j, ?_⟩
  have h1 : SemiconjBy (F j) (F i) (F i) := (hc j i).semiconjBy
  have h2 : SemiconjBy (F j) (star (F i)) (star (F i)) := h1.star_right (hn i) (hn i)
  rw [← star_eq_adjoint]
  exact h2.symm

private theorem commute_adjoint_right_of_commute_adjoint_left {A B : H →L[ℂ] H}
    (hAB' : Commute (A†) B) : Commute (B†) A := by
  have h := congrArg ContinuousLinearMap.adjoint hAB'.eq
  rw [mul_def, mul_def, adjoint_comp, adjoint_comp, adjoint_adjoint] at h
  rw [Commute, SemiconjBy, mul_def, mul_def]
  exact h

/-- If `A` and `B` doubly commute (`Commute A B` and `Commute (A†) B`), then their moduli
`A.modulus` and `B.modulus` commute. -/
theorem commute_modulus_of_commute {A B : H →L[ℂ] H}
    (hAB : Commute A B) (hAB' : Commute (A†) B) :
    Commute A.modulus B.modulus := by
  have hB : Commute B (A† ∘L A) := by
    rw [← mul_def]
    exact hAB'.symm.mul_right hAB.symm
  have hB' : Commute (B†) A := commute_adjoint_right_of_commute_adjoint_left hAB'
  have hB_adj : Commute (B†) (A†) := by
    simpa only [← star_eq_adjoint] using hAB.symm.star_star
  have hBstar : Commute (B†) (A† ∘L A) := by
    rw [← mul_def]
    exact hB_adj.mul_right hB'
  have hBmod : Commute B A.modulus := ContinuousLinearMap.commute_modulus_of_commute hB
  have hBstarmod : Commute (B†) A.modulus := ContinuousLinearMap.commute_modulus_of_commute hBstar
  have hmodB : Commute A.modulus (B† ∘L B) := by
    rw [← mul_def]
    exact hBstarmod.symm.mul_right hBmod.symm
  exact ContinuousLinearMap.commute_modulus_of_commute hmodB

/-- If `A` and `B` doubly commute (`Commute A B` and `Commute (A†) B`), then
`(A ∘L B).modulus = A.modulus ∘L B.modulus`. -/
theorem modulus_comp_of_commute {A B : H →L[ℂ] H}
    (hAB : Commute A B) (hAB' : Commute (A†) B) :
    (A ∘L B).modulus = A.modulus ∘L B.modulus := by
  have hcomm : Commute A.modulus B.modulus := commute_modulus_of_commute hAB hAB'
  have hpos : (A.modulus ∘L B.modulus).IsPositive := by
    rw [← nonneg_iff_isPositive, ← mul_def]
    exact hcomm.mul_nonneg A.modulus_nonneg B.modulus_nonneg
  have hB' : Commute (B†) A := commute_adjoint_right_of_commute_adjoint_left hAB'
  have hBstar : Commute (B†) (A† * A) := by
    have hB_adj : Commute (B†) (A†) := by
      simpa only [← star_eq_adjoint] using hAB.symm.star_star
    exact hB_adj.mul_right hB'
  refine (eq_modulus_iff.2 ⟨hpos, ?_⟩).symm
  simp only [← mul_def]
  calc (A.modulus * B.modulus) * (A.modulus * B.modulus)
      = A.modulus * (B.modulus * A.modulus) * B.modulus := by simp only [mul_assoc]
    _ = A.modulus * (A.modulus * B.modulus) * B.modulus := by rw [hcomm.symm.eq]
    _ = (A.modulus * A.modulus) * (B.modulus * B.modulus) := by simp only [mul_assoc]
    _ = (A† * A) * (B† * B) := by
        simp only [mul_def, modulus_comp_modulus]
    _ = ((A† * A) * B†) * B := by simp only [mul_assoc]
    _ = (B† * (A† * A)) * B := by rw [hBstar.symm.eq]
    _ = (A ∘L B)† * (A ∘L B) := by
        rw [adjoint_comp, mul_def, mul_def, mul_def, mul_def]
        simp only [comp_assoc]

/-- The moduli of a doubly commuting family form a doubly commuting family. -/
theorem IsDoublyCommuting.modulus {ι : Type*} {F : ι → H →L[ℂ] H}
    (hF : IsDoublyCommuting F) : IsDoublyCommuting (fun i ↦ (F i).modulus) := fun i j ↦ by
  have hc := commute_modulus_of_commute (hF i j).1 (hF i j).2
  refine ⟨hc, ?_⟩
  rw [adjoint_modulus]
  exact hc

end DoublyCommuting

/-! ### Matrix representation on `l2Z H` -/

section MatrixRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Coordinate projection `l2Z H →L[ℂ] H` onto the `i`-th slot. -/
noncomputable def coordProjZ (i : ℤ) : l2Z H →L[ℂ] H :=
  lp.evalCLM ℂ (fun _ : ℤ ↦ H) 2 i

/-- Coordinate inclusion `H →L[ℂ] l2Z H` into the `j`-th slot (`x ↦ x^(j)`). -/
noncomputable def coordSingleZ (j : ℤ) : H →L[ℂ] l2Z H :=
  lp.singleContinuousLinearMap ℂ (fun _ : ℤ ↦ H) 2 j

/-- The `(i, j)` operator matrix entry `T_{i,j} = P_i ∘ T ∘ ι_j : H →L[ℂ] H` of an operator
`T : l2Z H →L[ℂ] l2Z H`. -/
noncomputable def matrixEntry (T : l2Z H →L[ℂ] l2Z H) (i j : ℤ) : H →L[ℂ] H :=
  coordProjZ i ∘L T ∘L coordSingleZ j

/-- Evaluation of the coordinate projection `coordProjZ`. -/
@[simp]
theorem coordProjZ_apply (i : ℤ) (x : l2Z H) : coordProjZ i x = x i :=
  rfl

/-- Evaluation of the coordinate inclusion `coordSingleZ`. -/
@[simp]
theorem coordSingleZ_apply (j : ℤ) (x : H) : coordSingleZ j x = lp.single 2 j x :=
  rfl

/-- Evaluation of a matrix entry `matrixEntry T i j`. -/
@[simp]
theorem matrixEntry_apply (T : l2Z H →L[ℂ] l2Z H) (i j : ℤ) (x : H) :
    matrixEntry T i j x = T (lp.single 2 j x) i :=
  rfl

/-- Norm bound on the coordinate projection `coordProjZ i`. -/
theorem norm_coordProjZ_le (i : ℤ) : ‖(coordProjZ i : l2Z H →L[ℂ] H)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa only [coordProjZ_apply, one_mul] using lp.norm_apply_le_norm (by simp) x i

/-- The coordinate inclusion `coordSingleZ j` is an isometry. -/
theorem isometry_coordSingleZ (j : ℤ) : Isometry (coordSingleZ j : H →L[ℂ] l2Z H) :=
  lp.isometry_single (E := fun _ : ℤ ↦ H) (p := 2) j

/-- Norm bound on `coordSingleZ j`. -/
theorem norm_coordSingleZ_le (j : ℤ) : ‖(coordSingleZ j : H →L[ℂ] l2Z H)‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  simpa only [coordSingleZ_apply, one_mul] using
    (lp.norm_single (E := fun _ : ℤ ↦ H) (p := 2) (by norm_num) j x).le

/-- Every matrix entry `matrixEntry T i j` has norm at most `‖T‖`. -/
theorem norm_matrixEntry_le (T : l2Z H →L[ℂ] l2Z H) (i j : ℤ) :
    ‖matrixEntry T i j‖ ≤ ‖T‖ := by
  calc ‖coordProjZ i ∘L T ∘L coordSingleZ j‖
      ≤ ‖(coordProjZ i : l2Z H →L[ℂ] H)‖ * ‖T ∘L coordSingleZ j‖ := opNorm_comp_le _ _
    _ ≤ 1 * (‖T‖ * ‖(coordSingleZ j : H →L[ℂ] l2Z H)‖) := by
        gcongr
        · exact norm_coordProjZ_le i
        · exact opNorm_comp_le _ _
    _ ≤ 1 * (‖T‖ * 1) := by gcongr; exact norm_coordSingleZ_le j
    _ = ‖T‖ := by ring

/-- Matrix entries of the zero operator vanish. -/
@[simp]
theorem matrixEntry_zero (i j : ℤ) :
    matrixEntry (0 : l2Z H →L[ℂ] l2Z H) i j = 0 := by
  ext x; simp

/-- Matrix entries of the identity operator are Kronecker deltas. -/
@[simp]
theorem matrixEntry_id (i j : ℤ) :
    matrixEntry (ContinuousLinearMap.id ℂ (l2Z H)) i j =
      if i = j then ContinuousLinearMap.id ℂ H else 0 := by
  ext x
  split_ifs with h
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Matrix entries are additive. -/
@[simp]
theorem matrixEntry_add (T S : l2Z H →L[ℂ] l2Z H) (i j : ℤ) :
    matrixEntry (T + S) i j = matrixEntry T i j + matrixEntry S i j := by
  ext x; simp

/-- Matrix entries respect subtraction. -/
@[simp]
theorem matrixEntry_sub (T S : l2Z H →L[ℂ] l2Z H) (i j : ℤ) :
    matrixEntry (T - S) i j = matrixEntry T i j - matrixEntry S i j := by
  ext x; simp

/-- Matrix entries respect negation. -/
@[simp]
theorem matrixEntry_neg (T : l2Z H →L[ℂ] l2Z H) (i j : ℤ) :
    matrixEntry (-T) i j = -matrixEntry T i j := by
  ext x; simp

/-- Matrix entries respect scalar multiplication. -/
@[simp]
theorem matrixEntry_smul (c : ℂ) (T : l2Z H →L[ℂ] l2Z H) (i j : ℤ) :
    matrixEntry (c • T) i j = c • matrixEntry T i j := by
  ext x; simp

/-- Inner product with a single-coordinate vector recovers the matrix entry inner product. -/
theorem inner_single_matrixEntry (T : l2Z H →L[ℂ] l2Z H) (i j : ℤ) (y x : H) :
    ⟪lp.single 2 i y, T (lp.single 2 j x)⟫_ℂ = ⟪y, matrixEntry T i j x⟫_ℂ := by
  rw [lp.inner_single_left, matrixEntry_apply]

/-- Series expansion of `T (lp.single 2 j x)` in terms of the matrix entries `matrixEntry T i j x`.
-/
theorem hasSum_coordSingleZ_matrixEntry (T : l2Z H →L[ℂ] l2Z H) (j : ℤ) (x : H) :
    HasSum (fun i : ℤ ↦ lp.single 2 i (matrixEntry T i j x)) (T (lp.single 2 j x)) := by
  simpa only [matrixEntry_apply] using lp.hasSum_single ENNReal.ofNat_ne_top (T (lp.single 2 j x))

/-- Expansion of `T y` as the unconditional sum of `T (lp.single 2 j (y j))`. -/
theorem hasSum_apply_single (T : l2Z H →L[ℂ] l2Z H) (y : l2Z H) :
    HasSum (fun j : ℤ ↦ T (lp.single 2 j (y j))) (T y) :=
  (lp.hasSum_single ENNReal.ofNat_ne_top y).map T T.continuous

/-- Coordinatewise matrix-vector multiplication formula `(T y) i = ∑' j, T_{i,j} (y j)`. -/
theorem hasSum_matrixEntry_apply (T : l2Z H →L[ℂ] l2Z H) (y : l2Z H) (i : ℤ) :
    HasSum (fun j : ℤ ↦ matrixEntry T i j (y j)) ((T y) i) :=
  (hasSum_apply_single T y).map (coordProjZ i) (coordProjZ i).continuous

/-- Matrix multiplication formula (strong/pointwise sum):
`(T ∘L S)_{i,j} x = ∑' k, T_{i,k} (S_{k,j} x)`. -/
theorem hasSum_matrixEntry_comp (T S : l2Z H →L[ℂ] l2Z H) (i j : ℤ) (x : H) :
    HasSum (fun k : ℤ ↦ matrixEntry T i k (matrixEntry S k j x))
      (matrixEntry (T ∘L S) i j x) :=
  (hasSum_coordSingleZ_matrixEntry S j x).map (coordProjZ i ∘L T)
    (coordProjZ i ∘L T).continuous

/-- Matrix multiplication formula in `tsum` form. -/
theorem tsum_matrixEntry_comp (T S : l2Z H →L[ℂ] l2Z H) (i j : ℤ) (x : H) :
    matrixEntry (T ∘L S) i j x = ∑' k : ℤ, matrixEntry T i k (matrixEntry S k j x) :=
  (hasSum_matrixEntry_comp T S i j x).tsum_eq.symm

/-- When at most one intermediate index `k₀` has nonzero product `T_{i,k} ∘L S_{k,j}`, the
`(i, j)` matrix entry of `T ∘L S` equals `T_{i,k₀} ∘L S_{k₀,j}`. -/
theorem matrixEntry_comp_eq_of_ne_zero {T S : l2Z H →L[ℂ] l2Z H} {i j k₀ : ℤ}
    (h : ∀ k : ℤ, k ≠ k₀ → matrixEntry T i k ∘L matrixEntry S k j = 0) :
    matrixEntry (T ∘L S) i j = matrixEntry T i k₀ ∘L matrixEntry S k₀ j := by
  ext x
  rw [tsum_matrixEntry_comp, comp_apply]
  refine tsum_eq_single k₀ fun k hk ↦ ?_
  exact congr($(h k hk) x)

/-- Two operators on `l2Z H` are equal iff all their matrix entries agree. -/
theorem ext_matrixEntry {T S : l2Z H →L[ℂ] l2Z H}
    (h : ∀ i j : ℤ, matrixEntry T i j = matrixEntry S i j) : T = S := by
  refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun j ↦ ?_
  ext x i
  exact congr($(h i j) x)

/-- Squared `ℓ²` norm of `T (lp.single 2 j x)` as the sum of squared norms of column `j` entries. -/
theorem norm_sq_apply_eq_tsum_matrixEntry (T : l2Z H →L[ℂ] l2Z H) (j : ℤ) (x : H) :
    ‖T (lp.single 2 j x)‖ ^ 2 = ∑' i : ℤ, ‖matrixEntry T i j x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) (T (lp.single 2 j x))
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, matrixEntry_apply] using h

section Adjoint

variable [CompleteSpace H]

/-- The adjoint of `coordSingleZ j` is `coordProjZ j`. -/
@[simp]
theorem adjoint_coordSingleZ (j : ℤ) :
    (coordSingleZ (H := H) j)† = coordProjZ j := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  simp [lp.inner_single_right]

/-- The adjoint of `coordProjZ i` is `coordSingleZ i`. -/
@[simp]
theorem adjoint_coordProjZ (i : ℤ) :
    (coordProjZ (H := H) i)† = coordSingleZ i := by
  rw [← adjoint_coordSingleZ i, adjoint_adjoint]

/-- Adjoint of an operator matrix: `(T†)_{i,j} = (T_{j,i})†`. -/
@[simp]
theorem matrixEntry_adjoint (T : l2Z H →L[ℂ] l2Z H) (i j : ℤ) :
    matrixEntry (T†) i j = (matrixEntry T j i)† := by
  rw [matrixEntry, matrixEntry, adjoint_comp, adjoint_comp, adjoint_coordProjZ,
    adjoint_coordSingleZ, comp_assoc]

end Adjoint

end MatrixRepresentation

/-! ### Uniformly bounded families and diagonal operators -/

section DiagonalOperators

variable {H : Type*} [NormedAddCommGroup H]

/-- A family of operators `A : ι → H →L[ℂ] H` is uniformly bounded if `‖A i‖` is bounded above. -/
def IsUniformlyBounded [NormedSpace ℂ H] {ι : Type*} (A : ι → H →L[ℂ] H) : Prop :=
  BddAbove (Set.range fun i ↦ ‖A i‖)

section Basic

variable [NormedSpace ℂ H]

/-- Definitional unfolding of `IsUniformlyBounded`. -/
theorem isUniformlyBounded_def {ι : Type*} {A : ι → H →L[ℂ] H} :
    IsUniformlyBounded A ↔ BddAbove (Set.range fun i ↦ ‖A i‖) :=
  Iff.rfl

/-- A family of operators is uniformly bounded iff there is a nonnegative constant `C` bounding all
`‖A i‖`. -/
theorem isUniformlyBounded_iff {ι : Type*} {A : ι → H →L[ℂ] H} :
    IsUniformlyBounded A ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖A i‖ ≤ C := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨max C 0, le_max_right _ _, fun i ↦ ?_⟩,
    fun ⟨C, _, hC⟩ ↦ ⟨C, ?_⟩⟩
  · exact (hC ⟨i, rfl⟩).trans (le_max_left _ _)
  · rintro _ ⟨i, rfl⟩
    exact hC i

/-- Extract a nonnegative uniform bound from `IsUniformlyBounded A`. -/
theorem IsUniformlyBounded.exists_nonneg_bound {ι : Type*} {A : ι → H →L[ℂ] H}
    (hA : IsUniformlyBounded A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖A i‖ ≤ C :=
  isUniformlyBounded_iff.1 hA

/-- Constant operator families are uniformly bounded. -/
theorem IsUniformlyBounded.const (ι : Type*) (T : H →L[ℂ] H) :
    IsUniformlyBounded (fun _ : ι ↦ T) :=
  isUniformlyBounded_iff.2 ⟨‖T‖, norm_nonneg T, fun _ ↦ le_rfl⟩

/-- Pointwise composition of uniformly bounded families is uniformly bounded. -/
theorem IsUniformlyBounded.comp {ι : Type*} {A B : ι → H →L[ℂ] H}
    (hA : IsUniformlyBounded A) (hB : IsUniformlyBounded B) :
    IsUniformlyBounded (fun i ↦ A i ∘L B i) := by
  obtain ⟨CA, hCA0, hCA⟩ := hA.exists_nonneg_bound
  obtain ⟨CB, hCB0, hCB⟩ := hB.exists_nonneg_bound
  refine isUniformlyBounded_iff.2 ⟨CA * CB, mul_nonneg hCA0 hCB0, fun i ↦ ?_⟩
  exact (opNorm_comp_le _ _).trans (mul_le_mul (hCA i) (hCB i) (norm_nonneg _) hCA0)

/-- Pointwise sum of uniformly bounded families is uniformly bounded. -/
theorem IsUniformlyBounded.add {ι : Type*} {A B : ι → H →L[ℂ] H}
    (hA : IsUniformlyBounded A) (hB : IsUniformlyBounded B) :
    IsUniformlyBounded (fun i ↦ A i + B i) := by
  obtain ⟨CA, hCA0, hCA⟩ := hA.exists_nonneg_bound
  obtain ⟨CB, hCB0, hCB⟩ := hB.exists_nonneg_bound
  refine isUniformlyBounded_iff.2 ⟨CA + CB, add_nonneg hCA0 hCB0, fun i ↦ ?_⟩
  exact (norm_add_le _ _).trans (add_le_add (hCA i) (hCB i))

/-- Reindexing a uniformly bounded family along any map preserves uniform boundedness. -/
theorem IsUniformlyBounded.comp_index {ι κ : Type*} {A : ι → H →L[ℂ] H}
    (hA : IsUniformlyBounded A) (f : κ → ι) : IsUniformlyBounded (fun k ↦ A (f k)) := by
  obtain ⟨C, hC0, hC⟩ := hA.exists_nonneg_bound
  exact isUniformlyBounded_iff.2 ⟨C, hC0, fun k ↦ hC (f k)⟩

/-- Index shift of a uniformly bounded `ℤ`-indexed family is uniformly bounded. -/
theorem IsUniformlyBounded.shift {A : ℤ → H →L[ℂ] H} (hA : IsUniformlyBounded A) (k : ℤ) :
    IsUniformlyBounded (fun i ↦ A (i + k)) :=
  hA.comp_index (· + k)

end Basic

section Hilbert

variable [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Pointwise adjoints of a uniformly bounded family are uniformly bounded. -/
theorem IsUniformlyBounded.adjoint {ι : Type*} {A : ι → H →L[ℂ] H}
    (hA : IsUniformlyBounded A) : IsUniformlyBounded (fun i ↦ (A i)†) := by
  obtain ⟨C, hC0, hC⟩ := hA.exists_nonneg_bound
  refine isUniformlyBounded_iff.2 ⟨C, hC0, fun i ↦ ?_⟩
  rw [LinearIsometryEquiv.norm_map]
  exact hC i

/-- Pointwise moduli of a uniformly bounded family are uniformly bounded. -/
theorem IsUniformlyBounded.modulus {ι : Type*} {A : ι → H →L[ℂ] H}
    (hA : IsUniformlyBounded A) : IsUniformlyBounded (fun i ↦ (A i).modulus) := by
  obtain ⟨C, hC0, hC⟩ := hA.exists_nonneg_bound
  refine isUniformlyBounded_iff.2 ⟨C, hC0, fun i ↦ ?_⟩
  rw [norm_modulus]
  exact hC i

end Hilbert

variable [InnerProductSpace ℂ H]

/-- The diagonal operator `D[(A_i)_{i ∈ ℤ}]` on `l2Z H` associated with a uniformly bounded
sequence `(A_i)_{i ∈ ℤ}` of bounded operators on `H`. -/
noncomputable def diagOp (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) :
    l2Z H →L[ℂ] l2Z H :=
  lp.mapCLM 2 A (Real.iSup_nonneg fun i ↦ norm_nonneg (A i)) fun i ↦ le_ciSup hA i

/-- Coordinatewise action of a diagonal operator. -/
@[simp]
theorem diagOp_apply (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) (x : l2Z H) (i : ℤ) :
    diagOp A hA x i = A i (x i) :=
  rfl

/-- Action of a diagonal operator on a single-coordinate vector. -/
@[simp]
theorem diagOp_single (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) (j : ℤ) (x : H) :
    diagOp A hA (lp.single 2 j x) = lp.single 2 j (A j x) :=
  lp.mapCLM_single A _ _ j x

/-- Matrix entries of a diagonal operator. -/
@[simp]
theorem matrixEntry_diagOp (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) (i j : ℤ) :
    matrixEntry (diagOp A hA) i j = if i = j then A i else 0 := by
  ext x
  simp only [matrixEntry_apply, diagOp_single]
  split_ifs with h
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Congruence for `diagOp` when weight sequences agree. -/
theorem diagOp_congr {A B : ℤ → H →L[ℂ] H} (h : A = B)
    (hA : IsUniformlyBounded A) (hB : IsUniformlyBounded B) :
    diagOp A hA = diagOp B hB :=
  lp.mapCLM_congr h _ _ _ _

/-- Injectivity of `diagOp` in the weight sequence. -/
theorem diagOp_inj {A B : ℤ → H →L[ℂ] H}
    (hA : IsUniformlyBounded A) (hB : IsUniformlyBounded B) :
    diagOp A hA = diagOp B hB ↔ A = B :=
  lp.mapCLM_inj _ _ _ _

/-- Operator norm of a diagonal operator as the supremum of the norms of its entries. -/
theorem norm_diagOp (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) :
    ‖diagOp A hA‖ = ⨆ i, ‖A i‖ :=
  lp.norm_mapCLM A _ _

/-- Composition of diagonal operators is the diagonal operator of the compositions. -/
theorem diagOp_comp (A B : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A)
    (hB : IsUniformlyBounded B) :
    diagOp A hA ∘L diagOp B hB = diagOp (fun i ↦ A i ∘L B i) (hA.comp hB) :=
  (lp.mapCLM_comp A B _ _ _ _ _ _).symm

/-- The diagonal operator with identity weights is the identity on `l2Z H`. -/
@[simp]
theorem diagOp_id :
    diagOp (fun _ : ℤ ↦ ContinuousLinearMap.id ℂ H) (IsUniformlyBounded.const ℤ _) =
      ContinuousLinearMap.id ℂ (l2Z H) :=
  lp.mapCLM_id _ _

/-- The diagonal operator with unit weights is `1` on `l2Z H`. -/
@[simp]
theorem diagOp_one :
    diagOp (fun _ : ℤ ↦ (1 : H →L[ℂ] H)) (IsUniformlyBounded.const ℤ _) = 1 :=
  diagOp_id

section HilbertDiag

variable [CompleteSpace H]

/-- Adjoint of a diagonal operator is the diagonal operator of the adjoints. -/
@[simp]
theorem diagOp_adjoint (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) :
    (diagOp A hA)† = diagOp (fun i ↦ (A i)†) hA.adjoint :=
  lp.adjoint_mapCLM A _ _ _ _

/-- Modulus of a diagonal operator is the diagonal operator of the moduli. -/
@[simp]
theorem diagOp_modulus (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) :
    (diagOp A hA).modulus = diagOp (fun i ↦ (A i).modulus) hA.modulus := by
  refine (eq_modulus_iff.2 ⟨?_, ?_⟩).symm
  · rw [ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have hs : HasSum (fun i : ℤ ↦ ⟪(A i).modulus (x i), x i⟫_ℂ)
        ⟪diagOp (fun i ↦ (A i).modulus) hA.modulus x, x⟫_ℂ := by
      simpa only [diagOp_apply] using
        lp.hasSum_inner (diagOp (fun i ↦ (A i).modulus) hA.modulus x) x
    have hre : HasSum (fun i : ℤ ↦ (⟪(A i).modulus (x i), x i⟫_ℂ).re)
        (⟪diagOp (fun i ↦ (A i).modulus) hA.modulus x, x⟫_ℂ).re :=
      hs.map Complex.reCLM Complex.reCLM.continuous
    have him : HasSum (fun i : ℤ ↦ (⟪(A i).modulus (x i), x i⟫_ℂ).im)
        (⟪diagOp (fun i ↦ (A i).modulus) hA.modulus x, x⟫_ℂ).im :=
      hs.map Complex.imCLM Complex.imCLM.continuous
    have him0 : ∀ i : ℤ, (⟪(A i).modulus (x i), x i⟫_ℂ).im = 0 := fun i ↦ by
      have hp := (ContinuousLinearMap.isPositive_iff_complex _).1 (A i).isPositive_modulus (x i)
      rw [← hp.1, Complex.ofReal_im]
    have hre0 : ∀ i : ℤ, 0 ≤ (⟪(A i).modulus (x i), x i⟫_ℂ).re := fun i ↦
      ((ContinuousLinearMap.isPositive_iff_complex _).1 (A i).isPositive_modulus (x i)).2
    have him_eq : (⟪diagOp (fun i ↦ (A i).modulus) hA.modulus x, x⟫_ℂ).im = 0 := by
      have him' : HasSum (fun _ : ℤ ↦ (0 : ℝ))
          (⟪diagOp (fun i ↦ (A i).modulus) hA.modulus x, x⟫_ℂ).im := by
        simpa only [him0] using him
      exact him'.unique hasSum_zero
    refine ⟨Complex.ext rfl (by simpa using him_eq.symm), ?_⟩
    simpa [← hre.tsum_eq] using tsum_nonneg hre0
  · rw [diagOp_comp, diagOp_adjoint, diagOp_comp]
    exact diagOp_congr (funext fun i ↦ (A i).modulus_comp_modulus) _ _

/-- A diagonal operator `diagOp A hA` is unitary iff every diagonal entry `A i` is unitary. -/
theorem diagOp_mem_unitary_iff (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) :
    diagOp A hA ∈ unitary (l2Z H →L[ℂ] l2Z H) ↔ ∀ i : ℤ, A i ∈ unitary (H →L[ℂ] H) := by
  simp only [Unitary.mem_iff, star_eq_adjoint, mul_def, diagOp_adjoint, diagOp_comp, ← diagOp_one,
    diagOp_inj, funext_iff, forall_and]

end HilbertDiag

end DiagonalOperators

/-! ### Bilateral weighted shifts and diagonal form -/

section BilateralShift

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Shifting indices by `i ↦ i - 1` and applying `S i` maps `l2Z H` into `l2Z H`. -/
theorem memℓp_bilateralShift (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (x : l2Z H) : Memℓp (fun i : ℤ ↦ S i (x (i - 1))) 2 := by
  set K := ⨆ i, ‖S i‖
  have hK : ∀ i, ‖S i‖ ≤ K := fun i ↦ le_ciSup hS i
  have hx : Summable (fun i : ℤ ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x).summable (by norm_num)
  have hxshift : Summable (fun i : ℤ ↦ ‖x (i - 1)‖ ^ (2 : ℝ≥0∞).toReal) := by
    simpa [Function.comp_def] using (Equiv.subRight (1 : ℤ)).summable_iff.2 hx
  refine memℓp_gen (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun i ↦ ?_)
    (hxshift.mul_left (K ^ 2)))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hxshift ⊢
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((le_opNorm (S i) (x (i - 1))).trans (mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _))) 2

/-- The bilateral weighted shift `S` on `l2Z H` with weights `(S_i)_{i ∈ ℤ}`, acting by
`(S x)_i = S_i (x_{i - 1})`. -/
noncomputable def bilateralShift (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    l2Z H →L[ℂ] l2Z H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ S i (x (i - 1)), memℓp_bilateralShift S hS x⟩
      map_add' := fun x y ↦ by
        ext i
        change S i ((x + y) (i - 1)) = S i (x (i - 1)) + S i (y (i - 1))
        simp
      map_smul' := fun c x ↦ by
        ext i
        change S i ((c • x) (i - 1)) = c • S i (x (i - 1))
        simp }
    (⨆ i, ‖S i‖)
    (fun x ↦ by
      set K := ⨆ i, ‖S i‖
      have hK0 : 0 ≤ K := Real.iSup_nonneg fun i ↦ norm_nonneg (S i)
      have hK : ∀ i, ‖S i‖ ≤ K := fun i ↦ le_ciSup hS i
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg x))
        two_ne_zero).1 ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hy : ‖(⟨fun i ↦ S i (x (i - 1)), memℓp_bilateralShift S hS x⟩ : l2Z H)‖ ^ 2 =
          ∑' i : ℤ, ‖S i (x (i - 1))‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal)
          (⟨fun i ↦ S i (x (i - 1)), memℓp_bilateralShift S hS x⟩ : l2Z H)
      have hx : ‖x‖ ^ 2 = ∑' i : ℤ, ‖x i‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) x
      have hsum_x : Summable (fun i : ℤ ↦ ‖x (i - 1)‖ ^ 2) := by
        simpa [Function.comp_def] using (Equiv.subRight (1 : ℤ)).summable_iff.2
          ((lp.memℓp x).summable (by norm_num))
      have hsum_y : Summable (fun i : ℤ ↦ ‖S i (x (i - 1))‖ ^ 2) := by
        simpa using (memℓp_bilateralShift S hS x).summable (by norm_num)
      rw [hy, mul_pow, hx]
      calc ∑' i : ℤ, ‖S i (x (i - 1))‖ ^ 2
          ≤ ∑' i : ℤ, K ^ 2 * ‖x (i - 1)‖ ^ 2 := by
            refine hsum_y.tsum_le_tsum (fun i ↦ ?_) (hsum_x.mul_left (K ^ 2))
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((le_opNorm (S i) _).trans (mul_le_mul_of_nonneg_right (hK i) (norm_nonneg _))) 2
        _ = K ^ 2 * ∑' i : ℤ, ‖x (i - 1)‖ ^ 2 := tsum_mul_left
        _ = K ^ 2 * ∑' i : ℤ, ‖x i‖ ^ 2 := by
            congr 1
            exact (Equiv.subRight (1 : ℤ)).tsum_eq fun i ↦ ‖x i‖ ^ 2)

/-- Coordinatewise action of a bilateral weighted shift. -/
@[simp]
theorem bilateralShift_apply (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (x : l2Z H) (i : ℤ) :
    bilateralShift S hS x i = S i (x (i - 1)) :=
  rfl

/-- Action of a bilateral weighted shift on a single-coordinate vector. -/
@[simp]
theorem bilateralShift_single (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (j : ℤ) (x : H) :
    bilateralShift S hS (lp.single 2 j x) = lp.single 2 (j + 1) (S (j + 1) x) := by
  ext i
  rw [bilateralShift_apply]
  rcases eq_or_ne i (j + 1) with rfl | h
  · simp
  · have h' : i - 1 ≠ j := fun h0 ↦ h (by omega)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- Matrix entries of a bilateral weighted shift. -/
@[simp]
theorem matrixEntry_bilateralShift (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (i j : ℤ) :
    matrixEntry (bilateralShift S hS) i j = if i = j + 1 then S i else 0 := by
  ext x
  simp only [matrixEntry_apply, bilateralShift_single]
  split_ifs with h
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- Congruence for `bilateralShift` when weight sequences agree. -/
theorem bilateralShift_congr {S T : ℤ → H →L[ℂ] H} (h : S = T)
    (hS : IsUniformlyBounded S) (hT : IsUniformlyBounded T) :
    bilateralShift S hS = bilateralShift T hT := by
  subst h
  rfl

end BilateralShift

section UnweightedShift

/-- The unweighted bilateral shift `F` on `l2Z H`, sending `(x_i)` to `(x_{i - 1})`. -/
noncomputable def unweightedShift (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    l2Z H →L[ℂ] l2Z H :=
  bilateralShift (fun _ ↦ ContinuousLinearMap.id ℂ H) (IsUniformlyBounded.const ℤ _)

/-- Coordinatewise action of the unweighted bilateral shift `F`. -/
@[simp]
theorem unweightedShift_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : l2Z H) (i : ℤ) :
    unweightedShift H x i = x (i - 1) :=
  rfl

/-- Action of the unweighted bilateral shift `F` on a single-coordinate vector. -/
@[simp]
theorem unweightedShift_single {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (j : ℤ) (x : H) :
    unweightedShift H (lp.single 2 j x) = lp.single 2 (j + 1) x := by
  simp [unweightedShift]

/-- Factorization `S = F ∘L diagOp (fun i ↦ S (i + 1)) _` of a bilateral weighted shift. -/
theorem bilateralShift_eq_unweightedShift_comp_diagOp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    bilateralShift S hS = unweightedShift H ∘L diagOp (fun i ↦ S (i + 1)) (hS.shift 1) := by
  ext x i
  simp [sub_add_cancel]

private theorem memℓp_backwardShift {H : Type*} [NormedAddCommGroup H] (x : l2Z H) :
    Memℓp (fun i : ℤ ↦ x (i + 1)) 2 := by
  have hx : Summable (fun i : ℤ ↦ ‖x i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (lp.memℓp x).summable (by norm_num)
  refine memℓp_gen ?_
  simpa [Function.comp_def] using (Equiv.addRight (1 : ℤ)).summable_iff.2 hx

private noncomputable def backwardShift (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] : l2Z H →L[ℂ] l2Z H :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun i ↦ x (i + 1), memℓp_backwardShift x⟩
      map_add' := fun x y ↦ by
        ext i
        change (x + y) (i + 1) = x (i + 1) + y (i + 1)
        simp
      map_smul' := fun c x ↦ by
        ext i
        change (c • x) (i + 1) = c • x (i + 1)
        simp }
    1
    (fun x ↦ by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hy : ‖(⟨fun i ↦ x (i + 1), memℓp_backwardShift x⟩ : l2Z H)‖ ^ 2 =
          ∑' i : ℤ, ‖x (i + 1)‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal)
          (⟨fun i ↦ x (i + 1), memℓp_backwardShift x⟩ : l2Z H)
      have hx : ‖x‖ ^ 2 = ∑' i : ℤ, ‖x i‖ ^ 2 := by
        simpa using lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) x
      rw [one_mul, hy, hx]
      exact ((Equiv.addRight (1 : ℤ)).tsum_eq fun i ↦ ‖x i‖ ^ 2).le)

private theorem adjoint_unweightedShift_eq_backwardShift {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    (unweightedShift H)† = backwardShift H := by
  refine ((ContinuousLinearMap.eq_adjoint_iff (backwardShift H) (unweightedShift H)).2
    fun x y ↦ ?_).symm
  simp only [lp.inner_eq_tsum]
  change ∑' i : ℤ, ⟪x (i + 1), y i⟫_ℂ = ∑' i : ℤ, ⟪x i, y (i - 1)⟫_ℂ
  refine ((Equiv.subRight (1 : ℤ)).tsum_eq (fun i ↦ ⟪x (i + 1), y i⟫_ℂ)).symm.trans ?_
  refine tsum_congr fun i ↦ ?_
  simp [sub_add_cancel]

/-- Coordinatewise action of `(unweightedShift H)†`. -/
@[simp]
theorem adjoint_unweightedShift_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : l2Z H) (i : ℤ) :
    (((unweightedShift H)†) x) i = x (i + 1) := by
  rw [adjoint_unweightedShift_eq_backwardShift]
  rfl

/-- The unweighted bilateral shift `F` is a unitary operator on `l2Z H`. -/
theorem unweightedShift_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    unweightedShift H ∈ unitary (l2Z H →L[ℂ] l2Z H) := by
  rw [Unitary.mem_iff, star_eq_adjoint, mul_def, mul_def, one_def]
  constructor
  · ext x i; simp
  · ext x i; simp

/-- The unweighted bilateral shift `F` bundled as a unit in `(l2Z H →L[ℂ] l2Z H)ˣ`. -/
noncomputable def unweightedShiftUnit (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : (l2Z H →L[ℂ] l2Z H)ˣ :=
  (Unitary.toUnits ⟨unweightedShift H, unweightedShift_mem_unitary⟩ : (l2Z H →L[ℂ] l2Z H)ˣ)

end UnweightedShift

section ShiftHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Underlying operator of `unweightedShiftUnit H`. -/
@[simp]
theorem unweightedShiftUnit_val :
    ((unweightedShiftUnit H : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) =
      unweightedShift H :=
  rfl

/-- Underlying operator of `(unweightedShiftUnit H)⁻¹`. -/
@[simp]
theorem unweightedShiftUnit_inv_val :
    (((unweightedShiftUnit H)⁻¹ : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) =
      (unweightedShift H)† := by
  change (star (⟨unweightedShift H, unweightedShift_mem_unitary⟩ :
    unitary (l2Z H →L[ℂ] l2Z H))).val = (unweightedShift H)†
  rw [Unitary.coe_star, star_eq_adjoint]

/-- Every integer power `F^k` of the unweighted shift is unitary. -/
theorem unweightedShiftUnit_zpow_mem_unitary (k : ℤ) :
    ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∈
      unitary (l2Z H →L[ℂ] l2Z H) := by
  let u : unitary (l2Z H →L[ℂ] l2Z H) := ⟨unweightedShift H, unweightedShift_mem_unitary⟩
  have h : ((u ^ k : unitary (l2Z H →L[ℂ] l2Z H)) : l2Z H →L[ℂ] l2Z H) =
      ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) := by
    induction k using Int.induction_on with
    | zero => simp [one_def]
    | succ k ih =>
      rw [zpow_add_one, zpow_add_one, Units.val_mul, Submonoid.coe_mul, ih, mul_def]
      rfl
    | pred k ih =>
      rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Submonoid.coe_mul, ih, mul_def]
      rfl
  rw [← h]
  exact (u ^ k).2

/-- Action of integer powers `F^k` on sequences: `(F^k x)_i = x_{i - k}`. -/
@[simp]
theorem unweightedShift_zpow_apply (k : ℤ) (x : l2Z H) (i : ℤ) :
    ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) x i =
      x (i - k) := by
  induction k using Int.induction_on generalizing x i with
  | zero => simp [one_def]
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, mul_def, comp_apply, ih, unweightedShiftUnit_val,
      unweightedShift_apply]
    exact congrArg (x : ℤ → H) (by ring)
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, mul_def, comp_apply, ih, unweightedShiftUnit_inv_val,
      adjoint_unweightedShift_apply]
    exact congrArg (x : ℤ → H) (by ring)

/-- Action of `F^k` on a single-coordinate vector `lp.single 2 j x`. -/
@[simp]
theorem unweightedShift_zpow_single (k j : ℤ) (x : H) :
    ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H)
      (lp.single 2 j x) = lp.single 2 (j + k) x := by
  ext i
  rw [unweightedShift_zpow_apply]
  rcases eq_or_ne i (j + k) with rfl | h
  · simp
  · have h' : i - k ≠ j := fun h0 ↦ h (by omega)
    simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h']

/-- Matrix entry of `F^k`. -/
@[simp]
theorem matrixEntry_unweightedShift_zpow (k i j : ℤ) :
    matrixEntry ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) i j =
      if i - j = k then ContinuousLinearMap.id ℂ H else 0 := by
  ext x
  simp only [matrixEntry_apply, unweightedShift_zpow_single]
  split_ifs with h
  · have hij : i = j + k := by omega
    subst hij; simp
  · have hij : i ≠ j + k := fun h0 ↦ h (by omega)
    simp [Pi.single_eq_of_ne hij]

/-- Positive powers of `unweightedShiftUnit H` coincide with powers of `unweightedShift H`. -/
theorem unweightedShiftUnit_zpow_natCast (n : ℕ) :
    ((unweightedShiftUnit H ^ (n : ℤ) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) =
      unweightedShift H ^ n := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, unweightedShiftUnit_val]

/-- Negative powers of `unweightedShiftUnit H` coincide with powers of `(unweightedShift H)†`. -/
theorem unweightedShiftUnit_zpow_neg_natCast (n : ℕ) :
    ((unweightedShiftUnit H ^ (-(n : ℤ)) : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) =
      (unweightedShift H)† ^ n := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, unweightedShiftUnit_inv_val]

/-- Adjoint of a bilateral weighted shift: `(S† x)_i = (S_{i + 1})† (x_{i + 1})`. -/
@[simp]
theorem bilateralShift_adjoint_apply (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S)
    (x : l2Z H) (i : ℤ) :
    (((bilateralShift S hS)†) x) i = ((S (i + 1))†) (x (i + 1)) := by
  rw [bilateralShift_eq_unweightedShift_comp_diagOp, adjoint_comp, diagOp_adjoint,
    comp_apply, diagOp_apply, adjoint_unweightedShift_apply]

/-- Matrix entries of `F^k ∘L D[(A_i)_{i ∈ ℤ}]`. -/
theorem matrixEntry_unweightedShift_zpow_comp_diagOp (k : ℤ) (A : ℤ → H →L[ℂ] H)
    (hA : IsUniformlyBounded A) (i j : ℤ) :
    matrixEntry
        (((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
          diagOp A hA) i j =
      if i - j = k then A j else 0 := by
  ext x
  simp only [matrixEntry_apply, comp_apply, diagOp_single, unweightedShift_zpow_single]
  split_ifs with h
  · have hij : i = j + k := by omega
    subst hij; simp
  · have hij : i ≠ j + k := fun h0 ↦ h (by omega)
    simp [Pi.single_eq_of_ne hij]

/-- An operator `T : l2Z H →L[ℂ] l2Z H` is of diagonal form if `T = F^k D[(A_i)_{i ∈ ℤ}]` for
some `k : ℤ` and some uniformly bounded sequence `(A_i)_{i ∈ ℤ}`. -/
def IsDiagonalForm (T : l2Z H →L[ℂ] l2Z H) : Prop :=
  ∃ (k : ℤ) (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A),
    T = ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
      diagOp A hA

/-- Definitional unfolding of `IsDiagonalForm`. -/
theorem isDiagonalForm_def {T : l2Z H →L[ℂ] l2Z H} :
    IsDiagonalForm T ↔
      ∃ (k : ℤ) (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A),
        T = ((unweightedShiftUnit H ^ k : (l2Z H →L[ℂ] l2Z H)ˣ) : l2Z H →L[ℂ] l2Z H) ∘L
          diagOp A hA :=
  Iff.rfl

/-- Matrix-entry characterization of `IsDiagonalForm`: an operator is of diagonal form iff all
its matrix entries vanish outside a single diagonal `i - j = k`. -/
theorem isDiagonalForm_iff {T : l2Z H →L[ℂ] l2Z H} :
    IsDiagonalForm T ↔ ∃ k : ℤ, ∀ i j : ℤ, i - j ≠ k → matrixEntry T i j = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, A, hA, rfl⟩
    refine ⟨k, fun i j hij ↦ ?_⟩
    simp [matrixEntry_unweightedShift_zpow_comp_diagOp, hij]
  · rintro ⟨k, hT⟩
    let A : ℤ → H →L[ℂ] H := fun j ↦ matrixEntry T (j + k) j
    have hA : IsUniformlyBounded A :=
      isUniformlyBounded_iff.2 ⟨‖T‖, norm_nonneg T, fun j ↦ norm_matrixEntry_le T (j + k) j⟩
    refine ⟨k, A, hA, ext_matrixEntry fun i j ↦ ?_⟩
    rw [matrixEntry_unweightedShift_zpow_comp_diagOp]
    split_ifs with hij
    · have hik : i = j + k := by omega
      subst hik
      rfl
    · exact hT i j hij

/-- Every diagonal operator `diagOp A hA` is of diagonal form (with `k = 0`). -/
theorem isDiagonalForm_diagOp (A : ℤ → H →L[ℂ] H) (hA : IsUniformlyBounded A) :
    IsDiagonalForm (diagOp A hA) :=
  ⟨0, A, hA, by simp [one_def]⟩

/-- Every bilateral weighted shift is of diagonal form (with `k = 1`). -/
theorem isDiagonalForm_bilateralShift (S : ℤ → H →L[ℂ] H) (hS : IsUniformlyBounded S) :
    IsDiagonalForm (bilateralShift S hS) :=
  ⟨1, fun i ↦ S (i + 1), hS.shift 1, by
    simpa [zpow_one, unweightedShiftUnit_val] using
      bilateralShift_eq_unweightedShift_comp_diagOp S hS⟩

end ShiftHilbert

end Papers.arxiv_2402_08770
