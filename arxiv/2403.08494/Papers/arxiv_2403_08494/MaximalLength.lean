module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio J. Calderón Martín and José M. Sánchez Delgado, "On the Structure of Graded Lie
Superalgebras", arXiv:2403.08494 (v1, 2024-03-13; DOI 10.1142/S0217732312501428),
https://arxiv.org/abs/2403.08494. Original paper copyright (c) 2012/2024 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2403.08494/README.md. -/

public import Papers.arxiv_2403_08494.Connections
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Lattice

/-!
# Maximal Length, Support Multiplicativity, and Homogeneous Dimensions

This module formalizes the maximal-length and support-multiplicativity preliminaries in Section 3
of Antonio J. Calderón Martín and José M. Sánchez Delgado, *On the Structure of Graded Lie
Superalgebras* (`arXiv:2403.08494v1`, `main.tex`), proving the
vanishing of graded ideals contained in `𝔏 1`, the dimension dichotomy on parity supports, the
maximal-length ideal decomposition, and uniformity of homogeneous dimensions along connected
supports.

## Main declarations

- `Papers.arxiv_2403_08494.eq_bot_of_isGradedIdeal_le_one` (`\label{lema4}`).
- `Papers.arxiv_2403_08494.IsMaximalLength`,
  `Papers.arxiv_2403_08494.IsSupportMultiplicative`: maximal length (with `Module.Finite`
  guarding `Module.finrank ≤ 1`) and `Σ_G`-multiplicativity.
- `Papers.arxiv_2403_08494.finrank_piece_eq_one_or_two` (`\label{dimen1o2}`),
  `Papers.arxiv_2403_08494.idealParitySupport`,
  `Papers.arxiv_2403_08494.eq_one_sup_idealParitySupport` (`\label{max}`).
- `Papers.arxiv_2403_08494.bracketSubmodule_piece_eq_of_mul_mem`,
  `Papers.arxiv_2403_08494.forall_finrank_eq_one_or_forall_eq_two` (`\label{dimensiones}`).

## Source correspondence

- `main.tex`, Section 3 (lines 622–765):
  `\label{lema4}`, `\label{dimen1o2}`, `\label{max}`, `\label{dimensiones}`.
-/

@[expose] public section

namespace Papers.arxiv_2403_08494

open Superalgebra

/-! ### Vanishing of graded ideals inside `𝔏 1` (`\label{lema4}`) -/

section Lema4

variable {R L G : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [CommGroup G] [DecidableEq G]
variable (ℒ : ZMod 2 → Submodule R L) (𝔏 : G → Submodule R L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] [DirectSum.Decomposition 𝔏]

/-- If `centerSubmodule ℒ = ⊥` and `𝔏 1 = ∑_{g ∈ Σ_G} [𝔏 g, 𝔏 g⁻¹]`, any graded ideal `I ≤ 𝔏 1`
vanishes (`\label{lema4}`). -/
theorem eq_bot_of_isGradedIdeal_le_one [IsGroupGraded ℒ 𝔏]
    (hZ : LieSuperalgebra.centerSubmodule ℒ = ⊥)
    (hone : 𝔏 1 = supportOneSubmodule ℒ 𝔏)
    {I : Submodule R L} (hI : IsGradedIdeal ℒ 𝔏 I) (hIle : I ≤ 𝔏 1) :
    I = ⊥ := by
  have hIg : ∀ g : G, g ≠ 1 → bracketSubmodule ℒ I (𝔏 g) = ⊥ := fun g hg1 ↦ by
    rw [eq_bot_iff, bracketSubmodule_le_iff]
    intro x hx y hy
    have hmem1 : LieSuperalgebra.bracket ℒ x y ∈ 𝔏 1 := hIle (hI.bracket_mem_right hx y)
    have hmemg : LieSuperalgebra.bracket ℒ x y ∈ 𝔏 g := by
      simpa only [one_mul] using IsGroupGraded.bracket_mem (hIle hx) hy
    exact (Submodule.mem_bot R).mpr (eq_zero_of_mem_of_mem_ne 𝔏 hg1.symm hmem1 hmemg)
  have hI1 : bracketSubmodule ℒ I (𝔏 1) = ⊥ := by
    rw [eq_bot_iff, hone, supportOneSubmodule_def, bracketSubmodule_iSup_right]
    refine iSup_le fun g ↦ ?_
    rw [bracketSubmodule_iSup_right]
    refine iSup_le fun hg ↦ ?_
    refine (bracketSubmodule_jacobi_le ℒ hI.isGradedSubmodule (IsGroupGraded.graded_piece g)
      (𝔏 g⁻¹)).trans (sup_le ?_ ?_)
    · rw [hIg g hg.1, bracketSubmodule_bot_left]
    · rw [hIg g⁻¹ (inv_ne_one.mpr hg.1), bracketSubmodule_bot_right]
  rw [Submodule.eq_bot_iff]
  intro x hxI
  have hxZ : x ∈ LieSuperalgebra.centerSubmodule ℒ := by
    rw [LieSuperalgebra.mem_centerSubmodule_iff]
    intro y
    have hker : (⨆ g : G, 𝔏 g) ≤ LinearMap.ker (LieSuperalgebra.bracket ℒ x) := by
      refine iSup_le fun g z hz ↦ ?_
      change LieSuperalgebra.bracket ℒ x z = 0
      by_cases hg1 : g = 1
      · subst hg1
        exact (Submodule.mem_bot R).mp (hI1 ▸ bracket_mem_bracketSubmodule ℒ hxI hz)
      · exact (Submodule.mem_bot R).mp (hIg g hg1 ▸ bracket_mem_bracketSubmodule ℒ hxI hz)
    have htop := DirectSum.IsInternal.submodule_iSup_eq_top (DirectSum.Decomposition.isInternal 𝔏)
    exact hker (htop ▸ trivial)
  exact (Submodule.mem_bot R).mp (hZ ▸ hxZ)

end Lema4

/-! ### Maximal length, support multiplicativity, and homogeneous dimensions -/

section MaximalLengthDefs

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)

/-- A group-graded Lie superalgebra `(ℒ, 𝔏)` over a field `K` is of maximal length if for every
`g ∈ Σ_G` and `i : ZMod 2`, `𝔏 g ⊓ ℒ i` is finite-dimensional of dimension at most `1`. -/
class IsMaximalLength : Prop where
  /-- Each parity component `𝔏 g ⊓ ℒ i` (`g ∈ Σ_G`) is finite-dimensional over `K`. -/
  finite_piece : ∀ ⦃g : G⦄, g ∈ support 𝔏 → ∀ i : ZMod 2, Module.Finite K ↥(𝔏 g ⊓ ℒ i)
  /-- Each parity component `𝔏 g ⊓ ℒ i` (`g ∈ Σ_G`) has `K`-dimension at most `1`. -/
  finrank_piece_le_one :
    ∀ ⦃g : G⦄, g ∈ support 𝔏 → ∀ i : ZMod 2, Module.finrank K ↥(𝔏 g ⊓ ℒ i) ≤ 1

theorem isMaximalLength_def :
    IsMaximalLength ℒ 𝔏 =
      ((∀ ⦃g : G⦄, g ∈ support 𝔏 → ∀ i : ZMod 2, Module.Finite K ↥(𝔏 g ⊓ ℒ i)) ∧
        ∀ ⦃g : G⦄, g ∈ support 𝔏 → ∀ i : ZMod 2, Module.finrank K ↥(𝔏 g ⊓ ℒ i) ≤ 1) := by
  ext
  exact ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

@[simp, grind =]
theorem isMaximalLength_iff :
    IsMaximalLength ℒ 𝔏 ↔
      (∀ g ∈ support 𝔏, ∀ i : ZMod 2, Module.Finite K ↥(𝔏 g ⊓ ℒ i)) ∧
        ∀ g ∈ support 𝔏, ∀ i : ZMod 2, Module.finrank K ↥(𝔏 g ⊓ ℒ i) ≤ 1 :=
  ⟨fun h ↦ ⟨fun _ hg i ↦ h.1 hg i, fun _ hg i ↦ h.2 hg i⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨fun _ hg i ↦ h₁ _ hg i, fun _ hg i ↦ h₂ _ hg i⟩⟩

end MaximalLengthDefs

section SupportMultiplicativeDefs

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

/-- A group-graded Lie superalgebra `(ℒ, 𝔏)` is `Σ_G`-multiplicative if whenever `g ∈ Σ_G^{\bar i}`,
`g' ∈ Σ_G^{\bar j}`, and `g * g' ∈ Σ_G`, the bracket `[𝔏 g ⊓ ℒ i, 𝔏 g' ⊓ ℒ j]` is nonzero. -/
class IsSupportMultiplicative : Prop where
  /-- Nonvanishing of `[𝔏 g ⊓ ℒ i, 𝔏 g' ⊓ ℒ j]` when `g * g' ∈ Σ_G`. -/
  bracket_ne_bot :
    ∀ ⦃i j : ZMod 2⦄ ⦃g g' : G⦄,
      g ∈ paritySupport ℒ 𝔏 i → g' ∈ paritySupport ℒ 𝔏 j → g * g' ∈ support 𝔏 →
        bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g' ⊓ ℒ j) ≠ ⊥

theorem isSupportMultiplicative_def :
    IsSupportMultiplicative ℒ 𝔏 =
      (∀ ⦃i j : ZMod 2⦄ ⦃g g' : G⦄,
        g ∈ paritySupport ℒ 𝔏 i → g' ∈ paritySupport ℒ 𝔏 j → g * g' ∈ support 𝔏 →
          bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g' ⊓ ℒ j) ≠ ⊥) := by
  ext
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

@[simp, grind =]
theorem isSupportMultiplicative_iff :
    IsSupportMultiplicative ℒ 𝔏 ↔
      ∀ (i j : ZMod 2) (g g' : G),
        g ∈ paritySupport ℒ 𝔏 i → g' ∈ paritySupport ℒ 𝔏 j → g * g' ∈ support 𝔏 →
          bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 g' ⊓ ℒ j) ≠ ⊥ :=
  ⟨fun h _ _ _ _ hg hg' hmul ↦ h.1 hg hg' hmul,
    fun h ↦ ⟨fun _ _ _ _ hg hg' hmul ↦ h _ _ _ _ hg hg' hmul⟩⟩

end SupportMultiplicativeDefs

section EqPieceLemmas

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable {ℒ : ZMod 2 → Submodule K L} {𝔏 : G → Submodule K L}
variable [IsMaximalLength ℒ 𝔏]

/-- Under `IsMaximalLength`, any nonzero submodule `M ≤ 𝔏 g ⊓ ℒ i` (`g ∈ Σ_G`) equals
`𝔏 g ⊓ ℒ i`. -/
theorem eq_piece_of_ne_bot_of_le {g : G} (hg : g ∈ support 𝔏) {i : ZMod 2}
    {M : Submodule K L} (hne : M ≠ ⊥) (hle : M ≤ 𝔏 g ⊓ ℒ i) :
    M = 𝔏 g ⊓ ℒ i := by
  have _ : Module.Finite K ↥(𝔏 g ⊓ ℒ i) := IsMaximalLength.finite_piece (ℒ := ℒ) hg i
  have hrank : Module.finrank K ↥(𝔏 g ⊓ ℒ i) ≤ 1 :=
    IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg i
  obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let M' : Submodule K ↥(𝔏 g ⊓ ℒ i) := M.comap (𝔏 g ⊓ ℒ i).subtype
  have _ : Nontrivial ↥M' :=
    ⟨⟨⟨⟨x, hle hxM⟩, hxM⟩, 0, fun h ↦ hx0 (congrArg Subtype.val (congrArg Subtype.val h))⟩⟩
  have hpos : 0 < Module.finrank K ↥M' := Module.finrank_pos
  have hM'le : Module.finrank K ↥M' ≤ Module.finrank K ↥(𝔏 g ⊓ ℒ i) :=
    Submodule.finrank_le M'
  have hM'eq_rank : Module.finrank K ↥M' = Module.finrank K ↥(𝔏 g ⊓ ℒ i) := by omega
  have hM'top : M' = ⊤ := Submodule.eq_top_of_finrank_eq hM'eq_rank
  refine le_antisymm hle fun y hy ↦ ?_
  have hy' : (⟨y, hy⟩ : ↥(𝔏 g ⊓ ℒ i)) ∈ M' := hM'top ▸ trivial
  exact hy'

/-- Under `IsMaximalLength`, `g ∈ paritySupport ℒ 𝔏 i` (`g ∈ Σ_G`) iff
`Module.finrank K ↥(𝔏 g ⊓ ℒ i) = 1`. -/
theorem mem_paritySupport_iff_finrank_eq_one {g : G} (hg : g ∈ support 𝔏) (i : ZMod 2) :
    g ∈ paritySupport ℒ 𝔏 i ↔ Module.finrank K ↥(𝔏 g ⊓ ℒ i) = 1 := by
  have _ : Module.Finite K ↥(𝔏 g ⊓ ℒ i) := IsMaximalLength.finite_piece (ℒ := ℒ) hg i
  have hle : Module.finrank K ↥(𝔏 g ⊓ ℒ i) ≤ 1 :=
    IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg i
  rw [mem_paritySupport_iff]
  constructor
  · rintro ⟨_, hne⟩
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have _ : Nontrivial ↥(𝔏 g ⊓ ℒ i) := ⟨⟨⟨x, hx⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩
    have hpos : 0 < Module.finrank K ↥(𝔏 g ⊓ ℒ i) := Module.finrank_pos
    omega
  · intro h1
    refine ⟨hg.1, fun hbot ↦ ?_⟩
    rw [hbot, finrank_bot] at h1
    omega

end EqPieceLemmas

section MaximalLengthLemmas

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable {ℒ : ZMod 2 → Submodule K L} {𝔏 : G → Submodule K L}
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable [IsGroupGraded ℒ 𝔏] [IsMaximalLength ℒ 𝔏]

/-- Under `IsMaximalLength`, `𝔏 g` is finite-dimensional over `K` for every `g ∈ Σ_G`, with
`finrank K ↥(𝔏 g) = finrank K ↥(𝔏 g ⊓ ℒ 0) + finrank K ↥(𝔏 g ⊓ ℒ 1)`. -/
theorem finite_and_finrank_piece_eq_add {g : G} (hg : g ∈ support 𝔏) :
    Module.Finite K ↥(𝔏 g) ∧
      Module.finrank K ↥(𝔏 g) =
        Module.finrank K ↥(𝔏 g ⊓ ℒ 0) + Module.finrank K ↥(𝔏 g ⊓ ℒ 1) := by
  have _ : Module.Finite K ↥(𝔏 g ⊓ ℒ 0) := IsMaximalLength.finite_piece (ℒ := ℒ) hg 0
  have _ : Module.Finite K ↥(𝔏 g ⊓ ℒ 1) := IsMaximalLength.finite_piece (ℒ := ℒ) hg 1
  have hsup : 𝔏 g = (𝔏 g ⊓ ℒ 0) ⊔ (𝔏 g ⊓ ℒ 1) :=
    (IsGroupGraded.piece_zero_sup_one (ℒ := ℒ) (𝔏 := 𝔏) g).symm
  have hfin : Module.Finite K ↥(𝔏 g) := by
    have hiSup : (𝔏 g ⊓ ℒ 0) ⊔ (𝔏 g ⊓ ℒ 1) = ⨆ i : ZMod 2, 𝔏 g ⊓ ℒ i := by
      refine le_antisymm (sup_le (le_iSup (fun i : ZMod 2 ↦ 𝔏 g ⊓ ℒ i) 0)
        (le_iSup (fun i : ZMod 2 ↦ 𝔏 g ⊓ ℒ i) 1)) (iSup_le fun i ↦ ?_)
      rcases eq_zero_or_eq_one i with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    have _ : ∀ i : ZMod 2, Module.Finite K ↥(𝔏 g ⊓ ℒ i) :=
      fun i ↦ IsMaximalLength.finite_piece (ℒ := ℒ) hg i
    rw [hsup, hiSup]
    infer_instance
  have hrank : Module.finrank K ↥(𝔏 g) =
      Module.finrank K ↥(𝔏 g ⊓ ℒ 0) + Module.finrank K ↥(𝔏 g ⊓ ℒ 1) := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (𝔏 g ⊓ ℒ 0) (𝔏 g ⊓ ℒ 1)
    have hinf : (𝔏 g ⊓ ℒ 0) ⊓ (𝔏 g ⊓ ℒ 1) = ⊥ :=
      (IsGroupGraded.piece_disjoint ℒ 𝔏 g).eq_bot
    rw [← hsup, hinf, finrank_bot, add_zero] at hadd
    exact hadd
  exact ⟨hfin, hrank⟩

/-- Dimension dichotomy (`\label{dimen1o2}`): for `g ∈ Σ_G` under symmetric support and maximal
length, either `g ∉ Σ_G^0 ∩ Σ_G^1` and `dim 𝔏 g = dim 𝔏 g⁻¹ = 1`, or `g ∈ Σ_G^0 ∩ Σ_G^1` and
`dim 𝔏 g = dim 𝔏 g⁻¹ = 2`. -/
theorem finrank_piece_eq_one_or_two [IsSymmetricSupport ℒ 𝔏] {g : G} (hg : g ∈ support 𝔏) :
    (g ∉ paritySupport ℒ 𝔏 0 ∩ paritySupport ℒ 𝔏 1 ∧
        Module.finrank K ↥(𝔏 g) = 1 ∧ Module.finrank K ↥(𝔏 g⁻¹) = 1) ∨
      (g ∈ paritySupport ℒ 𝔏 0 ∩ paritySupport ℒ 𝔏 1 ∧
        Module.finrank K ↥(𝔏 g) = 2 ∧ Module.finrank K ↥(𝔏 g⁻¹) = 2) := by
  have hgi : g⁻¹ ∈ support 𝔏 := IsSymmetricSupport.inv_mem_support ℒ hg
  have hfg := (finite_and_finrank_piece_eq_add (ℒ := ℒ) hg).2
  have hfgi := (finite_and_finrank_piece_eq_add (ℒ := ℒ) hgi).2
  have hle0 := IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 0
  have hle1 := IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hg 1
  have hlei0 := IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hgi 0
  have hlei1 := IsMaximalLength.finrank_piece_le_one (ℒ := ℒ) hgi 1
  by_cases hboth : g ∈ paritySupport ℒ 𝔏 0 ∩ paritySupport ℒ 𝔏 1
  · right
    have hr0 : Module.finrank K ↥(𝔏 g ⊓ ℒ 0) = 1 :=
      (mem_paritySupport_iff_finrank_eq_one hg 0).mp hboth.1
    have hr1 : Module.finrank K ↥(𝔏 g ⊓ ℒ 1) = 1 :=
      (mem_paritySupport_iff_finrank_eq_one hg 1).mp hboth.2
    have hri0 : Module.finrank K ↥(𝔏 g⁻¹ ⊓ ℒ 0) = 1 :=
      (mem_paritySupport_iff_finrank_eq_one hgi 0).mp
        (IsSymmetricSupport.inv_mem_paritySupport hboth.1)
    have hri1 : Module.finrank K ↥(𝔏 g⁻¹ ⊓ ℒ 1) = 1 :=
      (mem_paritySupport_iff_finrank_eq_one hgi 1).mp
        (IsSymmetricSupport.inv_mem_paritySupport hboth.2)
    exact ⟨hboth, by omega, by omega⟩
  · left
    rcases exists_mem_paritySupport_of_mem_support (ℒ := ℒ) hg with ⟨i, hi⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · have hnot1 : g ∉ paritySupport ℒ 𝔏 1 := fun h1 ↦ hboth ⟨hi, h1⟩
      have hnoti1 : g⁻¹ ∉ paritySupport ℒ 𝔏 1 := fun hi1 ↦
        hnot1 (by simpa using IsSymmetricSupport.inv_mem_paritySupport hi1)
      have hr0 : Module.finrank K ↥(𝔏 g ⊓ ℒ 0) = 1 :=
        (mem_paritySupport_iff_finrank_eq_one hg 0).mp hi
      have hr1 : Module.finrank K ↥(𝔏 g ⊓ ℒ 1) ≠ 1 :=
        fun h ↦ hnot1 ((mem_paritySupport_iff_finrank_eq_one hg 1).mpr h)
      have hri0 : Module.finrank K ↥(𝔏 g⁻¹ ⊓ ℒ 0) = 1 :=
        (mem_paritySupport_iff_finrank_eq_one hgi 0).mp
          (IsSymmetricSupport.inv_mem_paritySupport hi)
      have hri1 : Module.finrank K ↥(𝔏 g⁻¹ ⊓ ℒ 1) ≠ 1 :=
        fun h ↦ hnoti1 ((mem_paritySupport_iff_finrank_eq_one hgi 1).mpr h)
      exact ⟨hboth, by omega, by omega⟩
    · have hnot0 : g ∉ paritySupport ℒ 𝔏 0 := fun h0 ↦ hboth ⟨h0, hi⟩
      have hnoti0 : g⁻¹ ∉ paritySupport ℒ 𝔏 0 := fun hi0 ↦
        hnot0 (by simpa using IsSymmetricSupport.inv_mem_paritySupport hi0)
      have hr1 : Module.finrank K ↥(𝔏 g ⊓ ℒ 1) = 1 :=
        (mem_paritySupport_iff_finrank_eq_one hg 1).mp hi
      have hr0 : Module.finrank K ↥(𝔏 g ⊓ ℒ 0) ≠ 1 :=
        fun h ↦ hnot0 ((mem_paritySupport_iff_finrank_eq_one hg 0).mpr h)
      have hri1 : Module.finrank K ↥(𝔏 g⁻¹ ⊓ ℒ 1) = 1 :=
        (mem_paritySupport_iff_finrank_eq_one hgi 1).mp
          (IsSymmetricSupport.inv_mem_paritySupport hi)
      have hri0 : Module.finrank K ↥(𝔏 g⁻¹ ⊓ ℒ 0) ≠ 1 :=
        fun h ↦ hnoti0 ((mem_paritySupport_iff_finrank_eq_one hgi 0).mpr h)
      exact ⟨hboth, by omega, by omega⟩

end MaximalLengthLemmas

section IdealParitySupportDefs

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable (ℒ : ZMod 2 → Submodule K L) (𝔏 : G → Submodule K L)

/-- The parity-`i` ideal support `Σ_I^{\bar i} = {h ∈ Σ_G^{\bar i} | I ⊓ (𝔏 h ⊓ ℒ i) ≠ ⊥}`. -/
def idealParitySupport (I : Submodule K L) (i : ZMod 2) : Set G :=
  {h ∈ paritySupport ℒ 𝔏 i | I ⊓ (𝔏 h ⊓ ℒ i) ≠ ⊥}

theorem idealParitySupport_def (I : Submodule K L) (i : ZMod 2) :
    idealParitySupport ℒ 𝔏 I i = {h ∈ paritySupport ℒ 𝔏 i | I ⊓ (𝔏 h ⊓ ℒ i) ≠ ⊥} := rfl

@[simp, grind =]
theorem mem_idealParitySupport_iff {I : Submodule K L} {i : ZMod 2} {h : G} :
    h ∈ idealParitySupport ℒ 𝔏 I i ↔ h ∈ paritySupport ℒ 𝔏 i ∧ I ⊓ (𝔏 h ⊓ ℒ i) ≠ ⊥ := Iff.rfl

end IdealParitySupportDefs

section MaximalLengthPropagation

variable {K L G : Type*} [Field K] [AddCommGroup L] [Module K L]
variable [CommGroup G]
variable {ℒ : ZMod 2 → Submodule K L} {𝔏 : G → Submodule K L}
variable [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
variable [IsGroupGraded ℒ 𝔏] [IsMaximalLength ℒ 𝔏]

/-- Maximal-length graded ideal decomposition (`\label{max}`): any graded ideal `I` satisfies
`I = ((I ⊓ 𝔏 1 ⊓ ℒ 0) ⊔ ⨆ g ∈ Σ_I^0, 𝔏 g ⊓ ℒ 0) ⊔ ((I ⊓ 𝔏 1 ⊓ ℒ 1) ⊔ ⨆ g ∈ Σ_I^1, 𝔏 g ⊓ ℒ 1)`. -/
theorem eq_one_sup_idealParitySupport [DecidableEq G] [DirectSum.Decomposition 𝔏]
    {I : Submodule K L} (hI : IsGradedIdeal ℒ 𝔏 I) :
    I =
      ((I ⊓ 𝔏 1 ⊓ ℒ 0) ⊔ ⨆ g ∈ idealParitySupport ℒ 𝔏 I 0, 𝔏 g ⊓ ℒ 0) ⊔
        ((I ⊓ 𝔏 1 ⊓ ℒ 1) ⊔ ⨆ g ∈ idealParitySupport ℒ 𝔏 I 1, 𝔏 g ⊓ ℒ 1) := by
  have hcell : ∀ (g : G) (i : ZMod 2), g ≠ 1 →
      I ⊓ 𝔏 g ⊓ ℒ i ≤ ⨆ h ∈ idealParitySupport ℒ 𝔏 I i, 𝔏 h ⊓ ℒ i := by
    intro g i hg1
    by_cases hbot : I ⊓ (𝔏 g ⊓ ℒ i) = ⊥
    · have hassoc : I ⊓ 𝔏 g ⊓ ℒ i = I ⊓ (𝔏 g ⊓ ℒ i) := inf_assoc _ _ _
      rw [hassoc, hbot]; exact bot_le
    · have hpg : g ∈ paritySupport ℒ 𝔏 i :=
        ⟨hg1, fun hb ↦ hbot (by rw [hb, inf_bot_eq])⟩
      have hmem : g ∈ idealParitySupport ℒ 𝔏 I i := ⟨hpg, hbot⟩
      have hsup : g ∈ support 𝔏 := paritySupport_subset_support ℒ 𝔏 i hpg
      have heq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hsup hbot inf_le_right
      exact (inf_assoc I (𝔏 g) (ℒ i)).le.trans (heq.le.trans (le_iSup₂_of_le g hmem le_rfl))
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hI.eq_iSup_pieces]
    refine iSup_le fun g ↦ ?_
    by_cases hg1 : g = 1
    · subst hg1
      exact sup_le (le_sup_of_le_left le_sup_left) (le_sup_of_le_right le_sup_left)
    · exact sup_le
        ((hcell g 0 hg1).trans (le_sup_of_le_left le_sup_right))
        ((hcell g 1 hg1).trans (le_sup_of_le_right le_sup_right))
  · have hsub : ∀ i : ZMod 2, (⨆ g ∈ idealParitySupport ℒ 𝔏 I i, 𝔏 g ⊓ ℒ i) ≤ I := by
      intro i
      refine iSup₂_le fun g ⟨hpg, hne⟩ ↦ ?_
      have hsup : g ∈ support 𝔏 := paritySupport_subset_support ℒ 𝔏 i hpg
      have heq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hsup hne inf_le_right
      exact heq.symm.le.trans inf_le_left
    exact sup_le
      (sup_le (inf_le_left.trans inf_le_left) (hsub 0))
      (sup_le (inf_le_left.trans inf_le_left) (hsub 1))

/-! ### Propagation along `Σ_G`-connections and dimension uniformity (`\label{dimensiones}`) -/

/-- Single step of `Σ_G`-multiplicativity and maximal length: if `g ∈ Σ_G^{\bar i}`,
`h ∈ Σ_G^{\bar j}`, and `g * h ∈ Σ_G`, then `[𝔏 g ⊓ ℒ i, 𝔏 h ⊓ ℒ j] = 𝔏 (g * h) ⊓ ℒ (i + j)`
and `g * h ∈ Σ_G^{\bar{i + j}}`. -/
theorem bracketSubmodule_piece_eq_of_mul_mem [IsSupportMultiplicative ℒ 𝔏]
    {i j : ZMod 2} {g h : G} (hg : g ∈ paritySupport ℒ 𝔏 i) (hh : h ∈ paritySupport ℒ 𝔏 j)
    (hmul : g * h ∈ support 𝔏) :
    bracketSubmodule ℒ (𝔏 g ⊓ ℒ i) (𝔏 h ⊓ ℒ j) = 𝔏 (g * h) ⊓ ℒ (i + j) ∧
      g * h ∈ paritySupport ℒ 𝔏 (i + j) := by
  have hne := IsSupportMultiplicative.bracket_ne_bot hg hh hmul
  have hle := bracketSubmodule_piece_le ℒ 𝔏 g h i j
  have heq := eq_piece_of_ne_bot_of_le (ℒ := ℒ) hmul hne hle
  exact ⟨heq, hmul.1, fun hb ↦ hne (heq.trans hb)⟩

/-- Dual-parity propagation along a single `Σ_G`-connection `gs` starting at `g`: if
`g ∈ Σ_G^0 ∩ Σ_G^1`, then `gs.prod ∈ Σ_G^0 ∩ Σ_G^1`. -/
private lemma propagate_both_parities [IsSupportMultiplicative ℒ 𝔏]
    {g g' : G} {gs : List G} (hconn : IsConnectionSeq (support 𝔏) g g' gs)
    (hg0 : g ∈ paritySupport ℒ 𝔏 0) (hg1 : g ∈ paritySupport ℒ 𝔏 1)
    (hprod_sup : gs.prod ∈ support 𝔏) :
    gs.prod ∈ paritySupport ℒ 𝔏 0 ∩ paritySupport ℒ 𝔏 1 := by
  rcases hconn with ⟨hne, hmem, hhead, hpref, _⟩
  cases gs with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : a = g := by simpa using hhead
    subst ha
    have ht_mem : ∀ x ∈ t, x ∈ support 𝔏 := fun x hx ↦ hmem x (List.mem_cons_of_mem a hx)
    have ht_pref : ∀ k : ℕ, 1 ≤ k → k ≤ t.length →
        ((a :: t).take (k + 1)).prod ∈ support 𝔏 := by
      intro k hk1 hklen
      by_cases hkeq : k = t.length
      · subst hkeq
        simpa [List.take_length] using hprod_sup
      · exact hpref (k + 1) (by omega) (by simp only [List.length_cons]; omega)
    have hshared : ∀ (s : List G) (x₀ : G),
        (∀ x ∈ s, x ∈ support 𝔏) →
        (∀ k : ℕ, 1 ≤ k → k ≤ s.length → ((x₀ :: s).take (k + 1)).prod ∈ support 𝔏) →
        ∃ p : ZMod 2, ∀ i₀ : ZMod 2, x₀ ∈ paritySupport ℒ 𝔏 i₀ →
          (x₀ :: s).prod ∈ paritySupport ℒ 𝔏 (i₀ + p) := by
      intro s
      induction s with
      | nil =>
        intro x₀ _ _
        exact ⟨0, fun i₀ hx₀ ↦ by simpa using hx₀⟩
      | cons b u ih =>
        intro x₀ hsm hsp
        obtain ⟨jb, hjb⟩ := exists_mem_paritySupport_of_mem_support (ℒ := ℒ)
          (hsm b List.mem_cons_self)
        have hmul_sup : x₀ * b ∈ support 𝔏 := by
          simpa using hsp 1 le_rfl (by simp)
        have hu_mem : ∀ x ∈ u, x ∈ support 𝔏 := fun x hx ↦ hsm x (List.mem_cons_of_mem b hx)
        have hu_pref : ∀ k : ℕ, 1 ≤ k → k ≤ u.length →
            ((x₀ * b :: u).take (k + 1)).prod ∈ support 𝔏 := by
          intro k hk1 hklen
          have h2 := hsp (k + 1) (by omega) (by simp only [List.length_cons]; omega)
          simpa [List.take_succ_cons, List.prod_cons, mul_assoc] using h2
        obtain ⟨p', hp'⟩ := ih (x₀ * b) hu_mem hu_pref
        refine ⟨jb + p', fun i₀ hx₀ ↦ ?_⟩
        have hstep := (bracketSubmodule_piece_eq_of_mul_mem hx₀ hjb hmul_sup).2
        have hend := hp' (i₀ + jb) hstep
        simpa [List.prod_cons, mul_assoc, add_assoc] using hend
    obtain ⟨p, hp⟩ := hshared t a ht_mem ht_pref
    have hp0 := hp 0 hg0
    have hp1 := hp 1 hg1
    rw [zero_add] at hp0
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [add_zero] at hp1
      exact ⟨hp0, hp1⟩
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11] at hp1
      exact ⟨hp1, hp0⟩

/-- Uniformity of homogeneous dimensions on a connected support (`\label{dimensiones}`): if
`(L, ℒ, 𝔏)` has symmetric connected support, maximal length, and `Σ_G`-multiplicativity, then
either `dim 𝔏 g = 1` for all `g ∈ Σ_G` or `dim 𝔏 g = 2` for all `g ∈ Σ_G`. -/
theorem forall_finrank_eq_one_or_forall_eq_two [IsSymmetricSupport ℒ 𝔏]
    [IsSupportMultiplicative ℒ 𝔏]
    (hconn : ∀ g ∈ support 𝔏, ∀ g' ∈ support 𝔏, IsConnected (support 𝔏) g g') :
    (∀ g ∈ support 𝔏, Module.finrank K ↥(𝔏 g) = 1) ∨
      (∀ g ∈ support 𝔏, Module.finrank K ↥(𝔏 g) = 2) := by
  by_cases hex2 : ∃ g ∈ support 𝔏, Module.finrank K ↥(𝔏 g) = 2
  · right
    rcases hex2 with ⟨g, hg, hdim2⟩
    have hg_both : g ∈ paritySupport ℒ 𝔏 0 ∩ paritySupport ℒ 𝔏 1 := by
      rcases finrank_piece_eq_one_or_two (ℒ := ℒ) hg with ⟨_, h1, _⟩ | ⟨hboth, _, _⟩
      · omega
      · exact hboth
    intro g' hg'
    obtain ⟨_, _, gs, hgs⟩ := hconn g hg g' hg'
    have hprod_sup : gs.prod ∈ support 𝔏 := by
      rcases hgs.2.2.2.2 with hp | hp
      · exact hp ▸ hg'
      · exact hp ▸ IsSymmetricSupport.inv_mem_support ℒ hg'
    have hprod_both := propagate_both_parities hgs hg_both.1 hg_both.2 hprod_sup
    rcases hgs.2.2.2.2 with hp | hp
    · rw [hp] at hprod_both
      rcases finrank_piece_eq_one_or_two (ℒ := ℒ) hg' with ⟨hnot, _, _⟩ | ⟨_, h2, _⟩
      · exact absurd hprod_both hnot
      · exact h2
    · rw [hp] at hprod_both
      have hg'both : g' ∈ paritySupport ℒ 𝔏 0 ∩ paritySupport ℒ 𝔏 1 :=
        ⟨by simpa using IsSymmetricSupport.inv_mem_paritySupport hprod_both.1,
          by simpa using IsSymmetricSupport.inv_mem_paritySupport hprod_both.2⟩
      rcases finrank_piece_eq_one_or_two (ℒ := ℒ) hg' with ⟨hnot, _, _⟩ | ⟨_, h2, _⟩
      · exact absurd hg'both hnot
      · exact h2
  · left
    push Not at hex2
    intro g hg
    rcases finrank_piece_eq_one_or_two (ℒ := ℒ) hg with ⟨_, h1, _⟩ | ⟨_, h2, _⟩
    · exact h1
    · exact absurd h2 (hex2 g hg)

end MaximalLengthPropagation

end Papers.arxiv_2403_08494
