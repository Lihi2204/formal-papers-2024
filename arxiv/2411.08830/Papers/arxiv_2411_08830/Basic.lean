module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Homogeneous quadratic
   Lie super algebras", arXiv:2411.08830, https://arxiv.org/abs/2411.08830. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Superalgebra.SemiAlternative.Cocycle
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas

import PaperLib.LinearAlgebra.Graded.Splitting

/-!
# Basic Definitions for Homogeneous Quadratic Lie Superalgebras

Formalizes Section 1 of *Homogeneous quadratic Lie super algebras* (`arXiv:2411.08830v1`) on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Graded submodules, dimension formulas, and graded complement existence (`exists_graded_compl`).
- Graded ideals and simplicity (`IsLieSuperIdeal`, `IsSimpleLieSuperalgebra`,
  `exists_proper_nonzero_isLieSuperIdeal`, `exists_minimal_isLieSuperIdeal`) for a
  `LieSuperalgebra R ℒ`.
- Super-symmetric, invariant, and parity-`δ` homogeneous bilinear forms (`IsSuperSymmForm`,
  `IsInvariantForm`, `IsHomogeneousForm`, `IsInvariantMetric`) on `LinearMap.BilinForm R L`.
- Graded orthogonality (`B.orthogonal` preserving graded submodules and ideals, symmetry of
  orthogonality on graded submodules, double-orthogonal involution, nondegenerate restriction, and
  centralizer inclusion `orthogonal_le_centralizerSubmodule`).
- The graded dual `dualGrading`, `flatMapHom` ($B^\flat$), skew-symmetric graded endomorphisms
  $\mathfrak{o}(B)$ (`IsBilinSkewSuper`, `skewEndSubmodule`, `skewEndTotalSubmodule`), and the
  coadjoint representation `coadjointRep` ($\mathrm{ad}^*$) with its `B^♭`-intertwining law
  `flatMapHom_comp_bracket`.

## Main declarations

- `Papers.arxiv_2411_08830.exists_graded_compl`,
  `Papers.arxiv_2411_08830.finrank_piece_zero_add_one`.
- `Papers.arxiv_2411_08830.IsLieSuperIdeal`,
  `Papers.arxiv_2411_08830.IsSimpleLieSuperalgebra`,
  `Papers.arxiv_2411_08830.exists_minimal_isLieSuperIdeal`.
- `Papers.arxiv_2411_08830.IsSuperSymmForm`,
  `Papers.arxiv_2411_08830.IsInvariantForm`,
  `Papers.arxiv_2411_08830.IsHomogeneousForm`,
  `Papers.arxiv_2411_08830.IsInvariantMetric`.
- `Papers.arxiv_2411_08830.dualGrading`,
  `Papers.arxiv_2411_08830.flatMapHom`,
  `Papers.arxiv_2411_08830.IsBilinSkewSuper`,
  `Papers.arxiv_2411_08830.coadjointRep`,
  `Papers.arxiv_2411_08830.flatMapHom_comp_bracket`.

## Source correspondence

- `main.tex` (`arXiv:2411.08830v1`, §1, lines 214–318).
-/

public section

namespace Papers.arxiv_2411_08830

open Superalgebra LieSuperalgebra TauCeti.LinearMap

private lemma zmod2_ne_add_one (i : ZMod 2) : i ≠ i + 1 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma zmod2_add_self (i : ZMod 2) : i + i = 0 := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> decide

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_linearMap_apply {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommGroup N] [Module R N] (u : ℤˣ) (f : M →ₗ[R] N) (x : M) :
    (u • f) x = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma smul_units_mem {R L : Type*} [Ring R] [AddCommGroup L] [Module R L]
    {S : Submodule R L} (u : ℤˣ) {a : L} (ha : a ∈ S) : u • a ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using ha
  · simpa using neg_mem ha

/-! ### Graded submodules, dimension identities, and graded complements -/

section GradedSubmodules

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

theorem isGradedSubmodule_bot : IsGradedSubmodule ℳ (⊥ : Submodule R M) := fun _ _ hx ↦ by
  rw [Submodule.mem_bot] at hx; simp [hx]

theorem isGradedSubmodule_top : IsGradedSubmodule ℳ (⊤ : Submodule R M) := fun _ _ _ ↦ trivial

private lemma isGradedSubmodule_iff_directSum_isHomogeneous (W : Submodule R M) :
    IsGradedSubmodule ℳ W ↔ DirectSum.SetLike.IsHomogeneous ℳ W := by
  simp [isGradedSubmodule_iff, DirectSum.SetLike.IsHomogeneous, proj_apply]

variable {ℳ}

theorem IsGradedSubmodule.inf {U V : Submodule R M} (hU : IsGradedSubmodule ℳ U)
    (hV : IsGradedSubmodule ℳ V) : IsGradedSubmodule ℳ (U ⊓ V) := fun i x hx ↦
  ⟨hU i x hx.1, hV i x hx.2⟩

theorem IsGradedSubmodule.sup {U V : Submodule R M} (hU : IsGradedSubmodule ℳ U)
    (hV : IsGradedSubmodule ℳ V) : IsGradedSubmodule ℳ (U ⊔ V) := fun i z hz ↦ by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
  rw [map_add]
  exact Submodule.add_mem_sup (hU i a ha) (hV i b hb)

end GradedSubmodules

section GradedField

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
variable (ℳ : ZMod 2 → Submodule F M) [DirectSum.Decomposition ℳ]

/-- Over a field `F`, every graded submodule of a superspace `(M, ℳ)` admits a graded
direct-sum complement. -/
theorem exists_graded_compl {W : Submodule F M} (hW : IsGradedSubmodule ℳ W) :
    ∃ U : Submodule F M, IsCompl W U ∧ IsGradedSubmodule ℳ U := by
  obtain ⟨U, hcompl, hU⟩ := Submodule.exists_isCompl_isHomogeneous_of_projective ℳ W
    ((isGradedSubmodule_iff_directSum_isHomogeneous ℳ W).mp hW)
  exact ⟨U, hcompl, (isGradedSubmodule_iff_directSum_isHomogeneous ℳ U).mpr hU⟩

/-- The dimension of a finite-dimensional superspace equals the sum of the dimensions of its even
and odd pieces. -/
theorem finrank_piece_zero_add_one [FiniteDimensional F M] :
    Module.finrank F ↥(ℳ 0) + Module.finrank F ↥(ℳ 1) = Module.finrank F M := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (ℳ 0) (ℳ 1)
  rw [Superalgebra.sup_eq_top ℳ, Superalgebra.inf_eq_bot ℳ, finrank_top,
    finrank_bot, add_zero] at h
  exact h.symm

/-- For a graded submodule `S` of a finite-dimensional superspace, `finrank S` equals the sum of
the dimensions of its even and odd pieces. -/
theorem finrank_subGrading_zero_add_one [FiniteDimensional F M]
    {S : Submodule F M} (hS : IsGradedSubmodule ℳ S) :
    Module.finrank F ↥(subGrading ℳ S 0) + Module.finrank F ↥(subGrading ℳ S 1) =
      Module.finrank F ↥S := by
  let _ := decompositionSubGrading ℳ hS
  exact finrank_piece_zero_add_one (subGrading ℳ S)

end GradedField

/-! ### Graded ideals and simplicity of Lie superalgebras -/

section GradedIdeals

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A graded ideal of a Lie superalgebra `(L, ℒ)` is a graded submodule `I` closed under left
superbracketing `[L, I] ⊆ I`. -/
@[nolint defsWithUnderscore] def IsLieSuperIdeal (I : Submodule R L) : Prop :=
  IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ y ∈ I, bracket ℒ x y ∈ I

theorem isLieSuperIdeal_def (I : Submodule R L) :
    IsLieSuperIdeal ℒ I = (IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ y ∈ I, bracket ℒ x y ∈ I) := by
  rfl

@[simp, grind =] theorem isLieSuperIdeal_iff {I : Submodule R L} :
    IsLieSuperIdeal ℒ I ↔ IsGradedSubmodule ℒ I ∧ ∀ x : L, ∀ y ∈ I, bracket ℒ x y ∈ I := by
  rfl

theorem isLieSuperIdeal_bot : IsLieSuperIdeal ℒ (⊥ : Submodule R L) :=
  ⟨isGradedSubmodule_bot ℒ, fun x y hy ↦ by rw [Submodule.mem_bot] at hy; simp [hy]⟩

theorem isLieSuperIdeal_top : IsLieSuperIdeal ℒ (⊤ : Submodule R L) :=
  ⟨isGradedSubmodule_top ℒ, fun _ _ _ ↦ trivial⟩

variable {ℒ}

theorem IsLieSuperIdeal.isGradedSubmodule {I : Submodule R L} (hI : IsLieSuperIdeal ℒ I) :
    IsGradedSubmodule ℒ I := hI.1

theorem IsLieSuperIdeal.bracket_mem_right {I : Submodule R L} (hI : IsLieSuperIdeal ℒ I)
    (x : L) {y : L} (hy : y ∈ I) : bracket ℒ x y ∈ I := hI.2 x y hy

theorem IsLieSuperIdeal.bracket_mem_left {I : Submodule R L} (hI : IsLieSuperIdeal ℒ I)
    {x : L} (hx : x ∈ I) (y : L) : bracket ℒ x y ∈ I := by
  have hhom : ∀ {i j : ZMod 2} {a b : L}, a ∈ ℒ i → a ∈ I → b ∈ ℒ j →
      bracket ℒ a b ∈ I := fun {i j a b} ha haI hb ↦ by
    rw [bracket_skew ha hb]
    exact neg_mem (smul_units_mem (koszulSign i j) (hI.2 b a haI))
  have hRight : ∀ {i : ZMod 2} {a : L}, a ∈ ℒ i → a ∈ I → bracket ℒ a y ∈ I := by
    intro i a ha haI
    rw [← proj_zero_add_proj_one ℒ y, map_add]
    exact add_mem (hhom ha haI (proj_mem ℒ 0 y)) (hhom ha haI (proj_mem ℒ 1 y))
  rw [← proj_zero_add_proj_one ℒ x, map_add, LinearMap.add_apply]
  exact add_mem
    (hRight (proj_mem ℒ 0 x) (hI.1 0 x hx))
    (hRight (proj_mem ℒ 1 x) (hI.1 1 x hx))

theorem IsLieSuperIdeal.inf {I J : Submodule R L} (hI : IsLieSuperIdeal ℒ I)
    (hJ : IsLieSuperIdeal ℒ J) : IsLieSuperIdeal ℒ (I ⊓ J) :=
  ⟨IsGradedSubmodule.inf hI.isGradedSubmodule hJ.isGradedSubmodule,
   fun x y hy ↦ ⟨hI.2 x y hy.1, hJ.2 x y hy.2⟩⟩

theorem IsLieSuperIdeal.sup {I J : Submodule R L} (hI : IsLieSuperIdeal ℒ I)
    (hJ : IsLieSuperIdeal ℒ J) : IsLieSuperIdeal ℒ (I ⊔ J) :=
  ⟨IsGradedSubmodule.sup hI.isGradedSubmodule hJ.isGradedSubmodule, fun x z hz ↦ by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem_sup (hI.2 x a ha) (hJ.2 x b hb)⟩

variable (ℒ)

/-- A Lie superalgebra `(L, ℒ)` is simple if its superbracket is nonzero and its only graded
ideals are `⊥` and `⊤`. -/
@[nolint defsWithUnderscore] def IsSimpleLieSuperalgebra : Prop :=
  (∃ x y : L, bracket ℒ x y ≠ 0) ∧ ∀ I : Submodule R L, IsLieSuperIdeal ℒ I → I = ⊥ ∨ I = ⊤

theorem isSimpleLieSuperalgebra_def :
    IsSimpleLieSuperalgebra ℒ =
      ((∃ x y : L, bracket ℒ x y ≠ 0) ∧
        ∀ I : Submodule R L, IsLieSuperIdeal ℒ I → I = ⊥ ∨ I = ⊤) := by
  rfl

@[simp, grind =] theorem isSimpleLieSuperalgebra_iff :
    IsSimpleLieSuperalgebra ℒ ↔
      (∃ x y : L, bracket ℒ x y ≠ 0) ∧
        ∀ I : Submodule R L, IsLieSuperIdeal ℒ I → I = ⊥ ∨ I = ⊤ := by
  rfl

/-- A Lie superalgebra `(L, ℒ)` is abelian if every superbracket vanishes identically. -/
@[nolint defsWithUnderscore] def IsAbelianLieSuperalgebra : Prop := ∀ x y : L, bracket ℒ x y = 0

theorem isAbelianLieSuperalgebra_def :
    IsAbelianLieSuperalgebra ℒ = (∀ x y : L, bracket ℒ x y = 0) := by
  rfl

@[simp, grind =] theorem isAbelianLieSuperalgebra_iff :
    IsAbelianLieSuperalgebra ℒ ↔ ∀ x y : L, bracket ℒ x y = 0 := by
  rfl

theorem isAbelianLieSuperalgebra_iff_isAbelianSubalgebra_top :
    IsAbelianLieSuperalgebra ℒ ↔ IsAbelianSubalgebra ℒ (⊤ : Submodule R L) :=
  ⟨fun h x _ y _ ↦ h x y, fun h x y ↦ h x trivial y trivial⟩

end GradedIdeals

section MinimalIdeal

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]
variable (ℒ : ZMod 2 → Submodule F L) [DirectSum.Decomposition ℒ] [LieSuperalgebra F ℒ]

/-- Every non-simple Lie superalgebra of dimension `> 1` over a field `F` contains a proper
nonzero graded ideal. -/
theorem exists_proper_nonzero_isLieSuperIdeal
    (hdim : 1 < Module.finrank F L) (hns : ¬ IsSimpleLieSuperalgebra ℒ) :
    ∃ I : Submodule F L, IsLieSuperIdeal ℒ I ∧ I ≠ ⊥ ∧ I ≠ ⊤ := by
  by_cases hab : ∃ x y : L, bracket ℒ x y ≠ 0
  · rw [isSimpleLieSuperalgebra_iff] at hns
    push Not at hns
    obtain ⟨I, hI, hbot, htop⟩ := hns hab
    exact ⟨I, hI, hbot, htop⟩
  · push Not at hab
    have hline : ∃ p : ZMod 2, ∃ v : L, v ∈ ℒ p ∧ v ≠ 0 := by
      by_cases h0 : ℒ 0 = ⊥
      · have h1 : ℒ 1 ≠ ⊥ := by
          intro h1
          have htop : (⊤ : Submodule F L) = ⊥ := by
            rw [← Superalgebra.sup_eq_top ℒ, h0, h1, bot_sup_eq]
          have hzero : Module.finrank F L = 0 := by
            rw [← finrank_top F L, htop, finrank_bot]
          omega
        obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h1
        exact ⟨1, v, hv, hv0⟩
      · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
        exact ⟨0, v, hv, hv0⟩
    obtain ⟨p, v, hv, hv0⟩ := hline
    refine ⟨F ∙ v, ⟨fun i x hx ↦ ?_, fun x y _ ↦ ?_⟩, ?_, ?_⟩
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      by_cases hip : i = p
      · subst hip
        rw [map_smul, proj_of_mem_same ℒ hv]
        exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
      · rw [map_smul, proj_of_mem_ne ℒ hv (Ne.symm hip), smul_zero]; exact zero_mem _
    · rw [hab x y]; exact zero_mem _
    · simpa [Submodule.span_singleton_eq_bot] using hv0
    · intro htop
      have hfr : Module.finrank F (F ∙ v) ≤ 1 := finrank_span_singleton hv0 |>.le
      rw [htop, finrank_top] at hfr
      omega

/-- Every finite-dimensional non-simple Lie superalgebra of dimension `> 1` contains a minimal
nonzero graded ideal (which is strictly smaller than `L`). -/
theorem exists_minimal_isLieSuperIdeal [FiniteDimensional F L]
    (hdim : 1 < Module.finrank F L) (hns : ¬ IsSimpleLieSuperalgebra ℒ) :
    ∃ I : Submodule F L, IsLieSuperIdeal ℒ I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
      ∀ I' ≤ I, IsLieSuperIdeal ℒ I' → I' ≠ ⊥ → I' = I := by
  obtain ⟨J, hJ, hJbot, hJtop⟩ := exists_proper_nonzero_isLieSuperIdeal ℒ hdim hns
  let S : Set ℕ :=
    {n | ∃ I : Submodule F L, IsLieSuperIdeal ℒ I ∧ I ≠ ⊥ ∧ Module.finrank F I = n}
  have hS : S.Nonempty := ⟨Module.finrank F J, J, hJ, hJbot, rfl⟩
  let m := sInf S
  obtain ⟨I, hI, hIbot, hIm⟩ : ∃ I : Submodule F L,
      IsLieSuperIdeal ℒ I ∧ I ≠ ⊥ ∧ Module.finrank F I = m := Nat.sInf_mem hS
  have hm_le : m ≤ Module.finrank F J := Nat.sInf_le ⟨J, hJ, hJbot, rfl⟩
  have hJlt : Module.finrank F J < Module.finrank F L := Submodule.finrank_lt hJtop
  have hItop : I ≠ ⊤ := by
    intro htop
    have : Module.finrank F I = Module.finrank F L := by rw [htop, finrank_top]
    omega
  refine ⟨I, hI, hIbot, hItop, fun I' hI'le hI' hI'bot ↦ ?_⟩
  have hle : m ≤ Module.finrank F I' := Nat.sInf_le ⟨I', hI', hI'bot, rfl⟩
  exact Submodule.eq_of_le_of_finrank_le hI'le (by omega)

end MinimalIdeal

/-! ### Super-symmetric, invariant, and homogeneous bilinear forms -/

section BilinForms

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- A bilinear form `B` on `(M, ℳ)` is *super-symmetric* if `B x y = (-1)^(i*j) • B y x` for
`x ∈ ℳ i` and `y ∈ ℳ j`. -/
@[nolint defsWithUnderscore] def IsSuperSymmForm (B : LinearMap.BilinForm R M) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → B x y = koszulSign i j • B y x

theorem isSuperSymmForm_def (B : LinearMap.BilinForm R M) :
    IsSuperSymmForm ℳ B =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → B x y = koszulSign i j • B y x) := by
  rfl

@[simp, grind =] theorem isSuperSymmForm_iff {B : LinearMap.BilinForm R M} :
    IsSuperSymmForm ℳ B ↔
      ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → B x y = koszulSign i j • B y x :=
  ⟨fun h _ _ _ _ hx hy ↦ h hx hy, fun h _ _ _ _ hx hy ↦ h _ _ _ _ hx hy⟩

/-- A bilinear form `B` on `(M, ℳ)` is *homogeneous of degree `δ`* if `B (ℳ i) (ℳ j) = {0}`
whenever `i + j ≠ δ`. -/
@[nolint defsWithUnderscore]
def IsHomogeneousForm (δ : ZMod 2) (B : LinearMap.BilinForm R M) : Prop :=
  ∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → i + j ≠ δ → B x y = 0

theorem isHomogeneousForm_def (δ : ZMod 2) (B : LinearMap.BilinForm R M) :
    IsHomogeneousForm ℳ δ B =
      (∀ ⦃i j : ZMod 2⦄ ⦃x y : M⦄, x ∈ ℳ i → y ∈ ℳ j → i + j ≠ δ → B x y = 0) := by
  rfl

@[simp, grind =] theorem isHomogeneousForm_iff {δ : ZMod 2} {B : LinearMap.BilinForm R M} :
    IsHomogeneousForm ℳ δ B ↔
      ∀ (i j : ZMod 2) (x y : M), x ∈ ℳ i → y ∈ ℳ j → i + j ≠ δ → B x y = 0 :=
  ⟨fun h _ _ _ _ hx hy hne ↦ h hx hy hne, fun h _ _ _ _ hx hy hne ↦ h _ _ _ _ hx hy hne⟩

theorem isHomogeneousForm_zero_iff {B : LinearMap.BilinForm R M} :
    IsHomogeneousForm ℳ 0 B ↔
      (∀ x ∈ ℳ 0, ∀ y ∈ ℳ 1, B x y = 0) ∧ (∀ x ∈ ℳ 1, ∀ y ∈ ℳ 0, B x y = 0) := by
  rw [isHomogeneousForm_iff]
  refine ⟨fun h ↦ ⟨fun x hx y hy ↦ h 0 1 x y hx hy (by decide),
      fun x hx y hy ↦ h 1 0 x y hx hy (by decide)⟩, fun ⟨h01, h10⟩ i j x y hx hy hij ↦ ?_⟩
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · exact absurd rfl hij
  · exact h01 x hx y hy
  · exact h10 x hx y hy
  · exact absurd (by decide) hij

theorem isHomogeneousForm_one_iff {B : LinearMap.BilinForm R M} :
    IsHomogeneousForm ℳ 1 B ↔ ∀ (η : ZMod 2), ∀ x ∈ ℳ η, ∀ y ∈ ℳ η, B x y = 0 := by
  rw [isHomogeneousForm_iff]
  refine ⟨fun h η x hx y hy ↦ h η η x y hx hy ?_, fun h i j x y hx hy hij ↦ ?_⟩
  · rcases eq_zero_or_eq_one η with rfl | rfl <;> decide
  · rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · exact h 0 x hx y hy
    · exact absurd rfl hij
    · exact absurd (by decide) hij
    · exact h 1 x hx y hy

variable {ℳ}

theorem IsSuperSymmForm.swap {B : LinearMap.BilinForm R M} (hB : IsSuperSymmForm ℳ B)
    {i j : ZMod 2} {x y : M} (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) :
    B x y = koszulSign i j • B y x := hB hx hy

theorem IsHomogeneousForm.apply_eq_zero {δ : ZMod 2} {B : LinearMap.BilinForm R M}
    (hB : IsHomogeneousForm ℳ δ B) {i j : ZMod 2} {x y : M}
    (hx : x ∈ ℳ i) (hy : y ∈ ℳ j) (hij : i + j ≠ δ) : B x y = 0 := hB hx hy hij

theorem IsSuperSymmForm.restrict {B : LinearMap.BilinForm R M} (hB : IsSuperSymmForm ℳ B)
    {S : Submodule R M} : IsSuperSymmForm (subGrading ℳ S) (B.restrict S) :=
  fun _ _ _ _ hx hy ↦ hB hx hy

theorem IsHomogeneousForm.restrict {δ : ZMod 2} {B : LinearMap.BilinForm R M}
    (hB : IsHomogeneousForm ℳ δ B) {S : Submodule R M} :
    IsHomogeneousForm (subGrading ℳ S) δ (B.restrict S) :=
  fun _ _ _ _ hx hy hij ↦ hB hx hy hij

theorem IsSuperSymmForm.isSymm_restrict_zero {B : LinearMap.BilinForm R M}
    (hB : IsSuperSymmForm ℳ B) : (B.restrict (ℳ 0)).IsSymm where
  eq x y := by simpa using hB x.2 y.2

theorem IsSuperSymmForm.isSkewSymm_restrict_one {B : LinearMap.BilinForm R M}
    (hB : IsSuperSymmForm ℳ B) :
    ∀ x y : ↥(ℳ 1), (B.restrict (ℳ 1)) x y = -(B.restrict (ℳ 1)) y x :=
  fun x y ↦ by simpa using hB x.2 y.2

end BilinForms

section BilinFormsCongr

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N] {ℳ : ZMod 2 → Submodule R M} {𝒩 : ZMod 2 → Submodule R N}

theorem IsSuperSymmForm.congr {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e)
    {B : LinearMap.BilinForm R M} (hB : IsSuperSymmForm ℳ B) :
    IsSuperSymmForm 𝒩 (B.congr e) := fun _ _ _ _ hx hy ↦
  hB ((he.symm_map_mem_iff _ _).mpr hx) ((he.symm_map_mem_iff _ _).mpr hy)

theorem IsHomogeneousForm.congr {e : M ≃ₗ[R] N} (he : IsEvenLinearEquiv ℳ 𝒩 e)
    {δ : ZMod 2} {B : LinearMap.BilinForm R M} (hB : IsHomogeneousForm ℳ δ B) :
    IsHomogeneousForm 𝒩 δ (B.congr e) := fun _ _ _ _ hx hy hij ↦
  hB ((he.symm_map_mem_iff _ _).mpr hx) ((he.symm_map_mem_iff _ _).mpr hy) hij

end BilinFormsCongr

section LieBilinForms

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A bilinear form `B` on a Lie superalgebra `(L, ℒ)` is *invariant* if
`B [x, y] z = B x [y, z]` for all `x, y, z : L`. -/
@[nolint defsWithUnderscore] def IsInvariantForm (B : LinearMap.BilinForm R L) : Prop :=
  ∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z)

theorem isInvariantForm_def (B : LinearMap.BilinForm R L) :
    IsInvariantForm ℒ B = (∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z)) := by
  rfl

@[simp, grind =] theorem isInvariantForm_iff {B : LinearMap.BilinForm R L} :
    IsInvariantForm ℒ B ↔ ∀ x y z : L, B (bracket ℒ x y) z = B x (bracket ℒ y z) := by
  rfl

/-- An *invariant metric of degree `δ`* on a Lie superalgebra `(L, ℒ)` is a nondegenerate,
invariant, super-symmetric, parity-`δ` homogeneous bilinear form. -/
@[nolint defsWithUnderscore]
def IsInvariantMetric (δ : ZMod 2) (B : LinearMap.BilinForm R L) : Prop :=
  B.Nondegenerate ∧ IsInvariantForm ℒ B ∧ IsSuperSymmForm ℒ B ∧ IsHomogeneousForm ℒ δ B

theorem isInvariantMetric_def (δ : ZMod 2) (B : LinearMap.BilinForm R L) :
    IsInvariantMetric ℒ δ B =
      (B.Nondegenerate ∧ IsInvariantForm ℒ B ∧ IsSuperSymmForm ℒ B ∧ IsHomogeneousForm ℒ δ B) := by
  rfl

@[simp, grind =] theorem isInvariantMetric_iff {δ : ZMod 2} {B : LinearMap.BilinForm R L} :
    IsInvariantMetric ℒ δ B ↔
      B.Nondegenerate ∧ IsInvariantForm ℒ B ∧ IsSuperSymmForm ℒ B ∧ IsHomogeneousForm ℒ δ B := by
  rfl

variable {ℒ}

theorem IsInvariantMetric.nondegenerate {δ : ZMod 2} {B : LinearMap.BilinForm R L}
    (hB : IsInvariantMetric ℒ δ B) : B.Nondegenerate := hB.1

theorem IsInvariantMetric.invariant {δ : ZMod 2} {B : LinearMap.BilinForm R L}
    (hB : IsInvariantMetric ℒ δ B) : IsInvariantForm ℒ B := hB.2.1

theorem IsInvariantMetric.superSymm {δ : ZMod 2} {B : LinearMap.BilinForm R L}
    (hB : IsInvariantMetric ℒ δ B) : IsSuperSymmForm ℒ B := hB.2.2.1

theorem IsInvariantMetric.homogeneous {δ : ZMod 2} {B : LinearMap.BilinForm R L}
    (hB : IsInvariantMetric ℒ δ B) : IsHomogeneousForm ℒ δ B := hB.2.2.2

theorem IsInvariantForm.bracket_right_neg {B : LinearMap.BilinForm R L}
    (hinv : IsInvariantForm ℒ B) {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (z : L) :
    B (bracket ℒ x y) z = -(koszulSign i j • B y (bracket ℒ x z)) := by
  rw [bracket_skew hx hy, map_neg, LinearMap.neg_apply, map_units_smul,
    units_smul_linearMap_apply, hinv y x z]

theorem IsInvariantForm.bracket_swap_superSymm {B : LinearMap.BilinForm R L}
    (hinv : IsInvariantForm ℒ B) (hsym : IsSuperSymmForm ℒ B)
    {i j k : ZMod 2} {x y z : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hz : z ∈ ℒ k) :
    B (bracket ℒ x y) z = koszulSign i (j + k) • B (bracket ℒ y z) x := by
  rw [hinv x y z, hsym hx (bracket_mem_grading hy hz)]

end LieBilinForms

/-! ### Graded orthogonality -/

section GradedOrthogonality

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ]

/-- For a homogeneous bilinear form `B` of degree `δ`, the orthogonal complement `B.orthogonal W`
of any graded submodule `W` is again a graded submodule. -/
theorem isGradedSubmodule_orthogonal {δ : ZMod 2} {B : LinearMap.BilinForm R M}
    (hB : IsHomogeneousForm ℳ δ B) {W : Submodule R M} (hW : IsGradedSubmodule ℳ W) :
    IsGradedSubmodule ℳ (B.orthogonal W) := by
  intro i x hx y hy
  rw [← proj_zero_add_proj_one ℳ y, map_add, LinearMap.add_apply]
  have hterm : ∀ j : ZMod 2, B (proj ℳ j y) (proj ℳ i x) = 0 := fun j ↦ by
    by_cases hji : j + i = δ
    · have hyj : proj ℳ j y ∈ W := hW j y hy
      have hfull := hx (proj ℳ j y) hyj
      rw [← proj_zero_add_proj_one ℳ x, map_add] at hfull
      rcases eq_zero_or_eq_one i with rfl | rfl
      · have hne : j + 1 ≠ δ := fun h ↦ by
          rw [← hji] at h
          rcases eq_zero_or_eq_one j with rfl | rfl <;> revert h <;> decide
        rw [hB (proj_mem ℳ j y) (proj_mem ℳ 1 x) hne, add_zero] at hfull
        exact hfull
      · have hne : j + 0 ≠ δ := fun h ↦ by
          rw [← hji] at h
          rcases eq_zero_or_eq_one j with rfl | rfl <;> revert h <;> decide
        rw [hB (proj_mem ℳ j y) (proj_mem ℳ 0 x) hne, zero_add] at hfull
        exact hfull
    · exact hB (proj_mem ℳ j y) (proj_mem ℳ i x) hji
  rw [hterm 0, hterm 1, add_zero]

/-- On a graded submodule `W`, left-orthogonality and right-orthogonality coincide whenever `B` is
super-symmetric and homogeneous of degree `δ`. -/
theorem mem_orthogonal_iff_forall_left_of_isGraded {δ : ZMod 2} {B : LinearMap.BilinForm R M}
    (hsym : IsSuperSymmForm ℳ B) (hhom : IsHomogeneousForm ℳ δ B)
    {W : Submodule R M} (hW : IsGradedSubmodule ℳ W) {x : M} :
    x ∈ B.orthogonal W ↔ ∀ y ∈ W, B x y = 0 := by
  have hpiece : ∀ {i j : ZMod 2} {a b : M}, a ∈ ℳ i → b ∈ ℳ j →
      (B a b = 0 ↔ B b a = 0) := fun ha hb ↦ by
    constructor <;> intro h
    · rw [hsym hb ha, h, smul_zero]
    · rw [hsym ha hb, h, smul_zero]
  have expand_right : ∀ a b : M, B a b =
      B (proj ℳ 0 a) (proj ℳ (0 + δ) b) + B (proj ℳ 1 a) (proj ℳ (1 + δ) b) := fun a b ↦ by
    conv_lhs => rw [← proj_zero_add_proj_one ℳ a, ← proj_zero_add_proj_one ℳ b]
    simp only [map_add, LinearMap.add_apply]
    rcases eq_zero_or_eq_one δ with rfl | rfl
    · have h01 := hhom (proj_mem ℳ 0 a) (proj_mem ℳ 1 b) (by decide)
      have h10 := hhom (proj_mem ℳ 1 a) (proj_mem ℳ 0 b) (by decide)
      rw [h01, h10]; simp
    · have h00 := hhom (proj_mem ℳ 0 a) (proj_mem ℳ 0 b) (by decide)
      have h11 := hhom (proj_mem ℳ 1 a) (proj_mem ℳ 1 b) (by decide)
      have h11e : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h00, h11, zero_add, h11e, add_zero, zero_add, add_comm]
  have expand_left : ∀ a b : M, B b a =
      B (proj ℳ (0 + δ) b) (proj ℳ 0 a) + B (proj ℳ (1 + δ) b) (proj ℳ 1 a) := fun a b ↦ by
    conv_lhs => rw [← proj_zero_add_proj_one ℳ a, ← proj_zero_add_proj_one ℳ b]
    simp only [map_add, LinearMap.add_apply]
    rcases eq_zero_or_eq_one δ with rfl | rfl
    · have h01 := hhom (proj_mem ℳ 0 b) (proj_mem ℳ 1 a) (by decide)
      have h10 := hhom (proj_mem ℳ 1 b) (proj_mem ℳ 0 a) (by decide)
      rw [h01, h10]; simp
    · have h00 := hhom (proj_mem ℳ 0 b) (proj_mem ℳ 0 a) (by decide)
      have h11 := hhom (proj_mem ℳ 1 b) (proj_mem ℳ 1 a) (by decide)
      have h11e : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h00, h11, h11e, add_zero, zero_add, zero_add, add_comm]
  constructor
  · intro hx y hy
    rw [expand_left y x]
    have h0 : B (proj ℳ 0 y) (proj ℳ (0 + δ) x) = 0 := by
      have hmem := hx (proj ℳ 0 y) (hW 0 y hy)
      rw [expand_right (proj ℳ 0 y) x] at hmem
      have h1z : proj ℳ 1 (proj ℳ 0 y) = 0 := proj_proj_of_ne ℳ (by decide) y
      rw [h1z, map_zero, LinearMap.zero_apply, add_zero, proj_proj_self] at hmem
      exact hmem
    have h1 : B (proj ℳ 1 y) (proj ℳ (1 + δ) x) = 0 := by
      have hmem := hx (proj ℳ 1 y) (hW 1 y hy)
      rw [expand_right (proj ℳ 1 y) x] at hmem
      have h0z : proj ℳ 0 (proj ℳ 1 y) = 0 := proj_proj_of_ne ℳ (by decide) y
      rw [h0z, map_zero, LinearMap.zero_apply, zero_add, proj_proj_self] at hmem
      exact hmem
    rw [(hpiece (proj_mem ℳ 0 y) (proj_mem ℳ (0 + δ) x)).mp h0,
      (hpiece (proj_mem ℳ 1 y) (proj_mem ℳ (1 + δ) x)).mp h1, add_zero]
  · intro hx y hy
    rw [expand_right y x]
    have h0 : B (proj ℳ (0 + δ) x) (proj ℳ 0 y) = 0 := by
      have hmem := hx (proj ℳ 0 y) (hW 0 y hy)
      rw [expand_left (proj ℳ 0 y) x] at hmem
      have h1z : proj ℳ 1 (proj ℳ 0 y) = 0 := proj_proj_of_ne ℳ (by decide) y
      rw [h1z, map_zero, add_zero, proj_proj_self] at hmem
      exact hmem
    have h1 : B (proj ℳ (1 + δ) x) (proj ℳ 1 y) = 0 := by
      have hmem := hx (proj ℳ 1 y) (hW 1 y hy)
      rw [expand_left (proj ℳ 1 y) x] at hmem
      have h0z : proj ℳ 0 (proj ℳ 1 y) = 0 := proj_proj_of_ne ℳ (by decide) y
      rw [h0z, map_zero, zero_add, proj_proj_self] at hmem
      exact hmem
    rw [(hpiece (proj_mem ℳ 0 y) (proj_mem ℳ (0 + δ) x)).mpr h0,
      (hpiece (proj_mem ℳ 1 y) (proj_mem ℳ (1 + δ) x)).mpr h1, add_zero]

theorem le_orthogonal_orthogonal_of_isGraded {δ : ZMod 2} {B : LinearMap.BilinForm R M}
    (hsym : IsSuperSymmForm ℳ B) (hhom : IsHomogeneousForm ℳ δ B)
    {W : Submodule R M} (hW : IsGradedSubmodule ℳ W) :
    W ≤ B.orthogonal (B.orthogonal W) := by
  intro w hw _ hz
  exact (mem_orthogonal_iff_forall_left_of_isGraded ℳ hsym hhom hW).mp hz w hw

theorem le_orthogonal_iff_symm_of_isGraded {δ : ZMod 2} {B : LinearMap.BilinForm R M}
    (hsym : IsSuperSymmForm ℳ B) (hhom : IsHomogeneousForm ℳ δ B)
    {U V : Submodule R M} (hU : IsGradedSubmodule ℳ U) (hV : IsGradedSubmodule ℳ V) :
    U ≤ B.orthogonal V ↔ V ≤ B.orthogonal U := by
  constructor <;> intro h x hx y hy
  · exact (mem_orthogonal_iff_forall_left_of_isGraded ℳ hsym hhom hV).mp (h hy) x hx
  · exact (mem_orthogonal_iff_forall_left_of_isGraded ℳ hsym hhom hU).mp (h hy) x hx

theorem orthogonal_sup (B : LinearMap.BilinForm R M) (U V : Submodule R M) :
    B.orthogonal (U ⊔ V) = B.orthogonal U ⊓ B.orthogonal V := by
  ext x; simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
  exact ⟨fun h ↦ ⟨fun u hu ↦ h u (Submodule.mem_sup_left hu),
      fun v hv ↦ h v (Submodule.mem_sup_right hv)⟩,
    fun ⟨hU, hV⟩ w hw ↦ by
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add, LinearMap.add_apply, hU u hu, hV v hv, add_zero]⟩

theorem separating_zero_piece_of_even {B : LinearMap.BilinForm R M}
    (hnd : B.Nondegenerate) (hhom : IsHomogeneousForm ℳ 0 B) {p : ZMod 2} :
    (B.restrict (ℳ p)).Nondegenerate := by
  have hsepL : (B.restrict (ℳ p)).SeparatingLeft := fun ⟨x, hx⟩ h0 ↦ Subtype.ext <| by
    refine hnd.1 x fun y ↦ ?_
    rw [← proj_zero_add_proj_one ℳ y, map_add]
    have hp : B x (proj ℳ p y) = 0 := h0 ⟨proj ℳ p y, proj_mem ℳ p y⟩
    have hq : B x (proj ℳ (p + 1) y) = 0 :=
      hhom hx (proj_mem ℳ (p + 1) y) (by rcases eq_zero_or_eq_one p with rfl | rfl <;> decide)
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [zero_add] at hq; rw [hp, hq, add_zero]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11] at hq; rw [hq, hp, add_zero]
  have hsepR : (B.restrict (ℳ p)).SeparatingRight := fun ⟨y, hy⟩ h0 ↦ Subtype.ext <| by
    refine hnd.2 y fun x ↦ ?_
    rw [← proj_zero_add_proj_one ℳ x, map_add, LinearMap.add_apply]
    have hp : B (proj ℳ p x) y = 0 := h0 ⟨proj ℳ p x, proj_mem ℳ p x⟩
    have hq : B (proj ℳ (p + 1) x) y = 0 :=
      hhom (proj_mem ℳ (p + 1) x) hy (by rcases eq_zero_or_eq_one p with rfl | rfl <;> decide)
    rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [zero_add] at hq; rw [hp, hq, add_zero]
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11] at hq; rw [hq, hp, add_zero]
  exact ⟨hsepL, hsepR⟩

theorem separating_odd_pieces {B : LinearMap.BilinForm R M}
    (hnd : B.Nondegenerate) (hhom : IsHomogeneousForm ℳ 1 B) {p : ZMod 2}
    {x : M} (hx : x ∈ ℳ p) (h0 : ∀ y ∈ ℳ (p + 1), B x y = 0) : x = 0 := by
  refine hnd.1 x fun y ↦ ?_
  rw [← proj_zero_add_proj_one ℳ y, map_add]
  have hp : B x (proj ℳ p y) = 0 :=
    hhom hx (proj_mem ℳ p y) (by rcases eq_zero_or_eq_one p with rfl | rfl <;> decide)
  have hq : B x (proj ℳ (p + 1) y) = 0 := h0 _ (proj_mem ℳ (p + 1) y)
  rcases eq_zero_or_eq_one p with rfl | rfl
  · rw [zero_add] at hq; rw [hp, hq, zero_add]
  · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h11] at hq; rw [hq, hp, add_zero]

theorem nondegenerate_restrict_iff_disjoint_orthogonal_of_isGraded {δ : ZMod 2}
    {B : LinearMap.BilinForm R M} (hsym : IsSuperSymmForm ℳ B) (hhom : IsHomogeneousForm ℳ δ B)
    {W : Submodule R M} (hW : IsGradedSubmodule ℳ W) :
    (B.restrict W).Nondegenerate ↔ Disjoint W (B.orthogonal W) := by
  constructor
  · intro hW_nd
    rw [Submodule.disjoint_def]
    intro x hxW hxorth
    have hL := (mem_orthogonal_iff_forall_left_of_isGraded ℳ hsym hhom hW).mp hxorth
    exact Subtype.ext_iff.mp (hW_nd.1 ⟨x, hxW⟩ fun ⟨w, hw⟩ ↦ hL w hw)
  · intro hdisj
    have hL : (B.restrict W).SeparatingLeft := fun ⟨x, hxW⟩ hx ↦ Subtype.ext <| by
      have horth : x ∈ B.orthogonal W :=
        (mem_orthogonal_iff_forall_left_of_isGraded ℳ hsym hhom hW).mpr
          fun y hyW ↦ hx ⟨y, hyW⟩
      exact Submodule.disjoint_def.mp hdisj x hxW horth
    have hR : (B.restrict W).SeparatingRight := fun ⟨x, hxW⟩ hx ↦ Subtype.ext <|
      Submodule.disjoint_def.mp hdisj x hxW fun y hyW ↦ hx ⟨y, hyW⟩
    exact ⟨hL, hR⟩

end GradedOrthogonality

section GradedOrthogonalityField

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
variable (ℳ : ZMod 2 → Submodule F M) [DirectSum.Decomposition ℳ]
variable [FiniteDimensional F M]

theorem orthogonal_orthogonal_of_isGraded {δ : ZMod 2} {B : LinearMap.BilinForm F M}
    (hnd : B.Nondegenerate) (hsym : IsSuperSymmForm ℳ B) (hhom : IsHomogeneousForm ℳ δ B)
    {W : Submodule F M} (hW : IsGradedSubmodule ℳ W) :
    B.orthogonal (B.orthogonal W) = W := by
  refine (Submodule.eq_of_le_of_finrank_le
    (le_orthogonal_orthogonal_of_isGraded ℳ hsym hhom hW) ?_).symm
  simp only [LinearMap.BilinForm.finrank_orthogonal hnd]
  have hle : Module.finrank F W ≤ Module.finrank F M := Submodule.finrank_le W
  omega

theorem isCompl_orthogonal_iff_disjoint_of_isGraded {B : LinearMap.BilinForm F M}
    (hnd : B.Nondegenerate) {W : Submodule F M} :
    IsCompl W (B.orthogonal W) ↔ Disjoint W (B.orthogonal W) := by
  refine ⟨IsCompl.disjoint, fun h ↦ ⟨h, ?_⟩⟩
  rw [codisjoint_iff]
  apply Submodule.eq_top_of_finrank_eq
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W (B.orthogonal W)
  rw [h.eq_bot, finrank_bot, add_zero, LinearMap.BilinForm.finrank_orthogonal hnd] at hsum
  have hle : Module.finrank F W ≤ Module.finrank F M := Submodule.finrank_le W
  omega

theorem isCompl_orthogonal_of_restrict_nondegenerate_of_isGraded {δ : ZMod 2}
    {B : LinearMap.BilinForm F M} (hnd : B.Nondegenerate) (hsym : IsSuperSymmForm ℳ B)
    (hhom : IsHomogeneousForm ℳ δ B) {W : Submodule F M} (hW : IsGradedSubmodule ℳ W)
    (hW_nd : (B.restrict W).Nondegenerate) : IsCompl W (B.orthogonal W) :=
  (isCompl_orthogonal_iff_disjoint_of_isGraded hnd).mpr
    ((nondegenerate_restrict_iff_disjoint_orthogonal_of_isGraded ℳ hsym hhom hW).mp hW_nd)

end GradedOrthogonalityField

section IdealOrthogonality

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

theorem isLieSuperIdeal_orthogonal {δ : ZMod 2} {B : LinearMap.BilinForm R L}
    (hinv : IsInvariantForm ℒ B) (hhom : IsHomogeneousForm ℒ δ B)
    {I : Submodule R L} (hI : IsLieSuperIdeal ℒ I) :
    IsLieSuperIdeal ℒ (B.orthogonal I) := by
  refine ⟨isGradedSubmodule_orthogonal ℒ hhom hI.1, fun x y hy z hz ↦ ?_⟩
  rw [← hinv z x y]
  exact hy _ (hI.bracket_mem_left hz x)

/-- For a nondegenerate, invariant, super-symmetric, parity-`δ` homogeneous bilinear form `B`,
the orthogonal complement `B.orthogonal I` of any graded ideal `I` centralizes `I`. -/
theorem orthogonal_le_centralizerSubmodule {δ : ZMod 2} {B : LinearMap.BilinForm R L}
    (hnd : B.Nondegenerate) (hinv : IsInvariantForm ℒ B) (hsym : IsSuperSymmForm ℒ B)
    (hhom : IsHomogeneousForm ℒ δ B) {I : Submodule R L} (hI : IsLieSuperIdeal ℒ I) :
    B.orthogonal I ≤ centralizerSubmodule ℒ (I : Set L) := by
  intro x hx y hy
  refine hnd.1 (bracket ℒ x y) fun z ↦ ?_
  rw [hinv x y z]
  exact (mem_orthogonal_iff_forall_left_of_isGraded ℒ hsym hhom hI.1).mp hx _
    (hI.bracket_mem_left hy z)

variable {ℒ}

theorem IsInvariantMetric.isLieSuperIdeal_orthogonal {δ : ZMod 2} {B : LinearMap.BilinForm R L}
    (hB : IsInvariantMetric ℒ δ B) {I : Submodule R L} (hI : IsLieSuperIdeal ℒ I) :
    IsLieSuperIdeal ℒ (B.orthogonal I) :=
  Papers.arxiv_2411_08830.isLieSuperIdeal_orthogonal ℒ hB.invariant hB.homogeneous hI

theorem IsInvariantMetric.orthogonal_le_centralizerSubmodule {δ : ZMod 2}
    {B : LinearMap.BilinForm R L} (hB : IsInvariantMetric ℒ δ B)
    {I : Submodule R L} (hI : IsLieSuperIdeal ℒ I) :
    B.orthogonal I ≤ centralizerSubmodule ℒ (I : Set L) :=
  Papers.arxiv_2411_08830.orthogonal_le_centralizerSubmodule ℒ hB.nondegenerate hB.invariant
    hB.superSymm hB.homogeneous hI

/-- Any isotropic graded ideal `I ≤ B.orthogonal I` with respect to an invariant metric is
abelian. -/
theorem isAbelianSubalgebra_of_le_orthogonal {δ : ZMod 2} {B : LinearMap.BilinForm R L}
    (hB : IsInvariantMetric ℒ δ B) {I : Submodule R L} (hI : IsLieSuperIdeal ℒ I)
    (hle : I ≤ B.orthogonal I) : IsAbelianSubalgebra ℒ I :=
  (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mpr
    (hle.trans (hB.orthogonal_le_centralizerSubmodule hI))

end IdealOrthogonality

/-! ### Graded dual, $B^\flat$, and skew-symmetric endomorphisms $\mathfrak{o}(B)$ -/

section DualAndFlat

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

/-- The canonical `ZMod 2`-grading on `Module.Dual R M := M →ₗ[R] R` where `(M^*)_d` consists of
linear functionals vanishing on `ℳ (d + 1)`. -/
@[expose, nolint defsWithUnderscore] def dualGrading (ℳ : ZMod 2 → Submodule R M) :
    ZMod 2 → Submodule R (Module.Dual R M) :=
  homogeneousSubmodule (R := R) (S := R) ℳ (purelyEvenGrading R R)

theorem dualGrading_def (ℳ : ZMod 2 → Submodule R M) :
    dualGrading ℳ = homogeneousSubmodule (R := R) (S := R) ℳ (purelyEvenGrading R R) := by
  rfl

@[simp, grind =] theorem mem_dualGrading_iff {ℳ : ZMod 2 → Submodule R M} {d : ZMod 2}
    {f : Module.Dual R M} : f ∈ dualGrading ℳ d ↔ ∀ x ∈ ℳ (d + 1), f x = 0 := by
  rw [dualGrading_def, mem_homogeneousSubmodule, isHomogeneous_def]
  constructor
  · intro h x hx
    have hf := h (d + 1) x hx
    have hid : (d + 1) + d = 1 := by rcases eq_zero_or_eq_one d with rfl | rfl <;> decide
    rw [hid] at hf
    exact (mem_purelyEvenGrading_one_iff R R).mp hf
  · intro h p x hx
    rcases eq_zero_or_eq_one d with rfl | rfl <;> rcases eq_zero_or_eq_one p with rfl | rfl
    · rw [zero_add]; exact mem_purelyEvenGrading_zero R R (f x)
    · rw [add_zero, mem_purelyEvenGrading_one_iff]; exact h x (by simpa using hx)
    · rw [zero_add, mem_purelyEvenGrading_one_iff]
      exact h x (by simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hx)
    · rw [zmod2_add_self]; exact mem_purelyEvenGrading_zero R R (f x)

theorem mem_dualGrading_iff_of_ne {ℳ : ZMod 2 → Submodule R M} {d : ZMod 2}
    {f : Module.Dual R M} :
    f ∈ dualGrading ℳ d ↔ ∀ ⦃i : ZMod 2⦄, i ≠ d → ∀ x ∈ ℳ i, f x = 0 := by
  rw [mem_dualGrading_iff]
  refine ⟨fun h i hi x hx ↦ h x ?_, fun h x hx ↦ h (zmod2_ne_add_one d).symm x hx⟩
  rcases eq_zero_or_eq_one d with rfl | rfl <;> rcases eq_zero_or_eq_one i with rfl | rfl
  · exact absurd rfl hi
  · simpa using hx
  · simpa [show (1 : ZMod 2) + 1 = 0 by decide] using hx
  · exact absurd rfl hi

/-- Canonical direct-sum decomposition of `Module.Dual R M` into even and odd functionals. -/
@[nolint defsWithUnderscore] instance instDecompositionDualGrading (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] : DirectSum.Decomposition (dualGrading ℳ) :=
  instDecompositionHomogeneousSubmodule ℳ (purelyEvenGrading R R)

@[simp, grind =] theorem proj_dualGrading_apply (ℳ : ZMod 2 → Submodule R M)
    [DirectSum.Decomposition ℳ] (d : ZMod 2) (f : Module.Dual R M) (x : M) :
    proj (dualGrading ℳ) d f x = f (proj ℳ d x) := by
  have h0 : f.comp (proj ℳ 0) ∈ dualGrading ℳ 0 := by
    rw [mem_dualGrading_iff]; intro y hy
    rw [zero_add] at hy
    rw [LinearMap.comp_apply, proj_of_mem_ne ℳ hy (by decide), map_zero]
  have h1 : f.comp (proj ℳ 1) ∈ dualGrading ℳ 1 := by
    rw [mem_dualGrading_iff]; intro y hy
    rw [show (1 : ZMod 2) + 1 = 0 by decide] at hy
    rw [LinearMap.comp_apply, proj_of_mem_ne ℳ hy (by decide), map_zero]
  have hf : f.comp (proj ℳ 0) + f.comp (proj ℳ 1) = f := by
    ext y; simp only [LinearMap.add_apply, LinearMap.comp_apply, ← map_add, proj_zero_add_proj_one]
  conv_lhs => rw [← hf]
  rw [map_add, LinearMap.add_apply]
  rcases eq_zero_or_eq_one d with rfl | rfl
  · rw [proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), LinearMap.zero_apply, add_zero]
    rfl
  · rw [proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, LinearMap.zero_apply, zero_add]
    rfl

/-- The canonical map `B^♭ : M →ₗ[R] Module.Dual R M` sending `x` to `B x ·`. -/
@[nolint defsWithUnderscore]
def flatMapHom (B : LinearMap.BilinForm R M) : M →ₗ[R] Module.Dual R M := B

theorem flatMapHom_def (B : LinearMap.BilinForm R M) : flatMapHom B = B := by rfl

@[simp, grind =] theorem flatMapHom_apply (B : LinearMap.BilinForm R M) (x y : M) :
    flatMapHom B x y = B x y := by rfl

/-- For a parity-`δ` homogeneous bilinear form `B`, `B^♭` is homogeneous of degree `δ` from
`(M, ℳ)` to `(M^*, dualGrading ℳ)`, i.e. `|B^♭(x)| = |x| + δ`. -/
theorem isHomogeneous_flatMapHom {ℳ : ZMod 2 → Submodule R M} {δ : ZMod 2}
    {B : LinearMap.BilinForm R M} (hhom : IsHomogeneousForm ℳ δ B) :
    IsHomogeneous (flatMapHom B) ℳ (dualGrading ℳ) δ := by
  rw [isHomogeneous_def]
  intro i x hx
  rw [mem_dualGrading_iff]
  intro y hy
  rw [flatMapHom_apply]
  refine hhom hx hy ?_
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one δ with rfl | rfl <;> decide

end DualAndFlat

section DualAndFlatGroup

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem flatMapHom_injective {B : LinearMap.BilinForm R M} (hnd : B.Nondegenerate) :
    Function.Injective (flatMapHom B) := by
  intro x y h
  rw [← sub_eq_zero]
  refine hnd.1 (x - y) fun z ↦ ?_
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, ← flatMapHom_apply B x z,
    ← flatMapHom_apply B y z, h]

end DualAndFlatGroup

section DualAndFlatField

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- Over a finite-dimensional vector space, a nondegenerate bilinear form `B` induces an
`F`-linear isomorphism `B^♭ : M ≃ₗ[F] Module.Dual F M`. -/
@[nolint defsWithUnderscore]
noncomputable def flatMapEquiv (B : LinearMap.BilinForm F M) (hnd : B.Nondegenerate) :
    M ≃ₗ[F] Module.Dual F M := B.toDual hnd

@[simp, grind =] theorem flatMapEquiv_apply (B : LinearMap.BilinForm F M) (hnd : B.Nondegenerate)
    (x : M) : flatMapEquiv B hnd x = flatMapHom B x := by rfl

theorem flatMapEquiv_toLinearMap (B : LinearMap.BilinForm F M) (hnd : B.Nondegenerate) :
    (flatMapEquiv B hnd : M →ₗ[F] Module.Dual F M) = flatMapHom B := by rfl

theorem flatMapHom_bijective (B : LinearMap.BilinForm F M) (hnd : B.Nondegenerate) :
    Function.Bijective (flatMapHom B) := by
  rw [← flatMapEquiv_toLinearMap B hnd]
  exact (flatMapEquiv B hnd).bijective

end DualAndFlatField

section SkewEndomorphisms

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M)

/-- A homogeneous endomorphism `D : M →ₗ[R] M` of degree `d` is *super skew-symmetric with
respect to `B`* if `B (D x) y = -((-1)^(|x|*d) • B x (D y))` for `x ∈ ℳ i` and `y : M`. -/
@[nolint defsWithUnderscore]
def IsBilinSkewSuper (B : LinearMap.BilinForm R M) (d : ZMod 2) (D : M →ₗ[R] M) : Prop :=
  IsHomogeneous D ℳ ℳ d ∧
    ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → ∀ y : M, B (D x) y = -(koszulSign i d • B x (D y))

theorem isBilinSkewSuper_def (B : LinearMap.BilinForm R M) (d : ZMod 2) (D : M →ₗ[R] M) :
    IsBilinSkewSuper ℳ B d D =
      (IsHomogeneous D ℳ ℳ d ∧
        ∀ ⦃i : ZMod 2⦄ ⦃x : M⦄, x ∈ ℳ i → ∀ y : M, B (D x) y = -(koszulSign i d • B x (D y))) := by
  rfl

@[simp, grind =] theorem isBilinSkewSuper_iff {B : LinearMap.BilinForm R M} {d : ZMod 2}
    {D : M →ₗ[R] M} :
    IsBilinSkewSuper ℳ B d D ↔
      IsHomogeneous D ℳ ℳ d ∧
        ∀ (i : ZMod 2) (x : M), x ∈ ℳ i → ∀ y : M, B (D x) y = -(koszulSign i d • B x (D y)) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ hx y ↦ h2 hx y⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ _ hx y ↦ h2 _ _ hx y⟩⟩

theorem isBilinSkewSuper_zero (B : LinearMap.BilinForm R M) (d : ZMod 2) :
    IsBilinSkewSuper ℳ B d (0 : M →ₗ[R] M) :=
  ⟨isHomogeneous_zero ℳ ℳ d, fun _ _ _ _ ↦ by simp⟩

variable {ℳ}

theorem IsBilinSkewSuper.isHomogeneous {B : LinearMap.BilinForm R M} {d : ZMod 2}
    {D : M →ₗ[R] M} (hD : IsBilinSkewSuper ℳ B d D) : IsHomogeneous D ℳ ℳ d := hD.1

theorem IsBilinSkewSuper.map_mem {B : LinearMap.BilinForm R M} {d i : ZMod 2}
    {D : M →ₗ[R] M} (hD : IsBilinSkewSuper ℳ B d D) {x : M} (hx : x ∈ ℳ i) :
    D x ∈ ℳ (i + d) := hD.1.map_mem hx

theorem IsBilinSkewSuper.skew_apply {B : LinearMap.BilinForm R M} {d i : ZMod 2}
    {D : M →ₗ[R] M} (hD : IsBilinSkewSuper ℳ B d D) {x : M} (hx : x ∈ ℳ i) (y : M) :
    B (D x) y = -(koszulSign i d • B x (D y)) := hD.2 hx y

theorem IsBilinSkewSuper.add {B : LinearMap.BilinForm R M} {d : ZMod 2} {D₁ D₂ : M →ₗ[R] M}
    (h₁ : IsBilinSkewSuper ℳ B d D₁) (h₂ : IsBilinSkewSuper ℳ B d D₂) :
    IsBilinSkewSuper ℳ B d (D₁ + D₂) := by
  refine ⟨h₁.1.add h₂.1, fun i x hx y ↦ ?_⟩
  simp only [LinearMap.add_apply, map_add, h₁.2 hx y, h₂.2 hx y, smul_add, neg_add]

theorem IsBilinSkewSuper.neg {B : LinearMap.BilinForm R M} {d : ZMod 2} {D : M →ₗ[R] M}
    (h : IsBilinSkewSuper ℳ B d D) : IsBilinSkewSuper ℳ B d (-D) := by
  refine ⟨h.1.neg, fun i x hx y ↦ ?_⟩
  simp only [LinearMap.neg_apply, map_neg, h.2 hx y, smul_neg, neg_neg]

theorem IsBilinSkewSuper.sub {B : LinearMap.BilinForm R M} {d : ZMod 2} {D₁ D₂ : M →ₗ[R] M}
    (h₁ : IsBilinSkewSuper ℳ B d D₁) (h₂ : IsBilinSkewSuper ℳ B d D₂) :
    IsBilinSkewSuper ℳ B d (D₁ - D₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsBilinSkewSuper.smul {B : LinearMap.BilinForm R M} {d : ZMod 2} {D : M →ₗ[R] M}
    (h : IsBilinSkewSuper ℳ B d D) (r : R) : IsBilinSkewSuper ℳ B d (r • D) := by
  refine ⟨h.1.smul r, fun i x hx y ↦ ?_⟩
  simp only [LinearMap.smul_apply, map_smul, h.2 hx y, smul_neg, neg_inj]
  rcases Int.units_eq_one_or (koszulSign i d) with hu | hu <;> simp [hu]

theorem IsBilinSkewSuper.supercommutator {B : LinearMap.BilinForm R M} {d₁ d₂ : ZMod 2}
    {D₁ D₂ : M →ₗ[R] M} (h₁ : IsBilinSkewSuper ℳ B d₁ D₁) (h₂ : IsBilinSkewSuper ℳ B d₂ D₂) :
    IsBilinSkewSuper ℳ B (d₁ + d₂) (Superalgebra.supercommutator d₁ d₂ D₁ D₂) := by
  refine ⟨isHomogeneous_supercommutator h₁.1 h₂.1, fun i x hx y ↦ ?_⟩
  simp only [supercommutator_linearMap_apply, map_sub, LinearMap.sub_apply]
  have h12 : B (D₁ (D₂ x)) y =
      (koszulSign (i + d₂) d₁ * koszulSign i d₂) • B x (D₂ (D₁ y)) := by
    rw [h₁.skew_apply (h₂.map_mem hx) y, h₂.skew_apply hx (D₁ y), smul_neg, neg_neg, smul_smul]
  have h21 : B (koszulSign d₁ d₂ • D₂ (D₁ x)) y =
      (koszulSign d₁ d₂ * koszulSign (i + d₁) d₂ * koszulSign i d₁) • B x (D₁ (D₂ y)) := by
    rw [map_units_smul, units_smul_linearMap_apply, h₂.skew_apply (h₁.map_mem hx) y,
      h₁.skew_apply hx (D₂ y)]
    simp only [smul_neg, neg_neg, smul_smul, mul_assoc]
  rw [h12, h21, map_units_smul (B x) (koszulSign d₁ d₂) (D₂ (D₁ y))]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one d₁ with rfl | rfl <;>
    rcases eq_zero_or_eq_one d₂ with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide] <;> ring

variable (ℳ)

/-- The `R`-submodule of parity-`d` `B`-skew-symmetric endomorphisms of `(M, ℳ)`. -/
@[nolint defsWithUnderscore]
def skewEndSubmodule (B : LinearMap.BilinForm R M) (d : ZMod 2) : Submodule R (M →ₗ[R] M) where
  carrier := {D | IsBilinSkewSuper ℳ B d D}
  zero_mem' := isBilinSkewSuper_zero ℳ B d
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' r _ h := h.smul r

@[simp, grind =] theorem mem_skewEndSubmodule_iff {B : LinearMap.BilinForm R M} {d : ZMod 2}
    {D : M →ₗ[R] M} : D ∈ skewEndSubmodule ℳ B d ↔ IsBilinSkewSuper ℳ B d D := Iff.rfl

/-- The super-space `o(B) = o(B)_0 ⊔ o(B)_1` generated by `B`-skew-symmetric endomorphisms. -/
@[nolint defsWithUnderscore]
def skewEndTotalSubmodule (B : LinearMap.BilinForm R M) : Submodule R (M →ₗ[R] M) :=
  skewEndSubmodule ℳ B 0 ⊔ skewEndSubmodule ℳ B 1

theorem skewEndTotalSubmodule_def (B : LinearMap.BilinForm R M) :
    skewEndTotalSubmodule ℳ B = skewEndSubmodule ℳ B 0 ⊔ skewEndSubmodule ℳ B 1 := by
  rfl

theorem isBilinSkewSuper_bracket_of_invariant {L : Type*} [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    {B : LinearMap.BilinForm R L} (hinv : IsInvariantForm ℒ B) {d : ZMod 2} {x : L}
    (hx : x ∈ ℒ d) : IsBilinSkewSuper ℒ B d (bracket ℒ x) := by
  refine ⟨isHomogeneous_def.mpr fun p y hy ↦ ?_, fun i y hy z ↦ ?_⟩
  · rw [add_comm p d]; exact bracket_mem_grading hx hy
  · rw [hinv.bracket_right_neg hx hy z, koszulSign_comm d i]

end SkewEndomorphisms

/-! ### Coadjoint representation $\mathrm{ad}^\ast$ and $B^\flat$-intertwining -/

section CoadjointRepresentation

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The coadjoint representation `ad^* : L →ₗ[R] Dual R L →ₗ[R] Dual R L` of a Lie superalgebra
`(L, ℒ)`, defined on homogeneous elements by `ad^*(x)(θ) = -(-1)^(|x||θ|) • θ ∘ ad(x)`. -/
@[nolint defsWithUnderscore] def coadjointRep : L →ₗ[R] Module.Dual R L →ₗ[R] Module.Dual R L :=
  LinearMap.mk₂ R
    (fun x θ ↦
      -(θ.comp (bracket ℒ (proj ℒ 0 x)) +
        (parityInvolution (dualGrading ℒ) θ).comp (bracket ℒ (proj ℒ 1 x))))
    (fun x₁ x₂ θ ↦ by
      ext y
      simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
      ring)
    (fun r x θ ↦ by
      ext y
      simp only [map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x θ₁ θ₂ ↦ by
      ext y
      simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
      ring)
    (fun r x θ ↦ by
      ext y
      simp only [map_smul, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, smul_eq_mul]
      ring)

theorem coadjointRep_def :
    coadjointRep ℒ =
      LinearMap.mk₂ R
        (fun x θ ↦
          -(θ.comp (bracket ℒ (proj ℒ 0 x)) +
            (parityInvolution (dualGrading ℒ) θ).comp (bracket ℒ (proj ℒ 1 x))))
        (fun _ _ _ ↦ by
          ext _; simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
          ring)
        (fun _ _ _ ↦ by
          ext _; simp only [map_smul, LinearMap.neg_apply, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
          ring)
        (fun _ _ _ ↦ by
          ext _; simp only [map_add, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply]
          ring)
        (fun _ _ _ ↦ by
          ext _; simp only [map_smul, LinearMap.neg_apply, LinearMap.add_apply,
            LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
          ring) := by
  rfl

@[simp, grind =] theorem coadjointRep_apply (x : L) (θ : Module.Dual R L) (y : L) :
    coadjointRep ℒ x θ y =
      -(θ (bracket ℒ (proj ℒ 0 x) y) +
        parityInvolution (dualGrading ℒ) θ (bracket ℒ (proj ℒ 1 x) y)) := by
  rfl

theorem coadjointRep_apply_of_mem {i j : ZMod 2} {x : L} {θ : Module.Dual R L}
    (hx : x ∈ ℒ i) (hθ : θ ∈ dualGrading ℒ j) (y : L) :
    coadjointRep ℒ x θ y = -(koszulSign i j • θ (bracket ℒ x y)) := by
  rw [coadjointRep_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [proj_of_mem_same ℒ hx, proj_of_mem_ne ℒ hx (by decide), map_zero, LinearMap.zero_apply,
      map_zero, add_zero, koszulSign_zero_left, one_smul]
  · rw [proj_of_mem_ne ℒ hx (by decide), proj_of_mem_same ℒ hx, map_zero, LinearMap.zero_apply,
      map_zero, zero_add]
    rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [parityInvolution_of_mem_zero (dualGrading ℒ) hθ, koszulSign_zero_right, one_smul]
    · rw [parityInvolution_of_mem_one (dualGrading ℒ) hθ, LinearMap.neg_apply, koszulSign_one_one,
        Units.neg_smul, one_smul]

theorem isHomogeneous_coadjointRep {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    IsHomogeneous (coadjointRep ℒ x) (dualGrading ℒ) (dualGrading ℒ) i := by
  rw [isHomogeneous_def]
  intro j θ hθ
  rw [mem_dualGrading_iff]
  intro y hy
  rw [coadjointRep_apply_of_mem ℒ hx hθ y]
  have hmem : bracket ℒ x y ∈ ℒ (j + 1) := by
    have hbr := bracket_mem_grading hx hy
    have hidx : i + (j + i + 1) = j + 1 := by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
        decide
    rwa [hidx] at hbr
  have h0 : θ (bracket ℒ x y) = 0 := (mem_dualGrading_iff.mp hθ) (bracket ℒ x y) hmem
  rw [h0, smul_zero, neg_zero]

theorem coadjointRep_bracket {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    coadjointRep ℒ (bracket ℒ x y) =
      supercommutator i j (coadjointRep ℒ x) (coadjointRep ℒ y) := by
  refine linearMap_ext_of_mem (dualGrading ℒ) fun k θ hθ ↦ LinearMap.ext fun z ↦ ?_
  have hyθ : coadjointRep ℒ y θ ∈ dualGrading ℒ (k + j) :=
    (isHomogeneous_coadjointRep ℒ hy).map_mem hθ
  have hxθ : coadjointRep ℒ x θ ∈ dualGrading ℒ (k + i) :=
    (isHomogeneous_coadjointRep ℒ hx).map_mem hθ
  rw [supercommutator_linearMap_apply, LinearMap.sub_apply, units_smul_linearMap_apply,
    coadjointRep_apply_of_mem ℒ (bracket_mem_grading hx hy) hθ z,
    coadjointRep_apply_of_mem ℒ hx hyθ z, coadjointRep_apply_of_mem ℒ hy hθ,
    coadjointRep_apply_of_mem ℒ hy hxθ z, coadjointRep_apply_of_mem ℒ hx hθ,
    bracket_bracket_left ℒ z hx hy, map_sub]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide] <;> ring

/-- For an invariant, super-symmetric, parity-`δ` homogeneous bilinear form `B`,
`B^♭ ∘ ad(x) = (-1)^(|x|δ) • ad*(x) ∘ B^♭` for every homogeneous `x ∈ ℒ i`. -/
theorem flatMapHom_comp_bracket {δ i : ZMod 2} {B : LinearMap.BilinForm R L}
    (hinv : IsInvariantForm ℒ B) (hhom : IsHomogeneousForm ℒ δ B)
    {x : L} (hx : x ∈ ℒ i) :
    (flatMapHom B).comp (bracket ℒ x) =
      koszulSign i δ • ((coadjointRep ℒ x).comp (flatMapHom B)) := by
  refine linearMap_ext_of_mem ℒ fun k y hy ↦ LinearMap.ext fun z ↦ ?_
  have hflat : flatMapHom B y ∈ dualGrading ℒ (k + δ) :=
    (isHomogeneous_flatMapHom hhom).map_mem hy
  rw [LinearMap.comp_apply, flatMapHom_apply, hinv.bracket_right_neg hx hy z,
    units_smul_linearMap_apply, LinearMap.comp_apply, units_smul_linearMap_apply,
    coadjointRep_apply_of_mem ℒ hx hflat z, flatMapHom_apply]
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one δ with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;>
    simp [neg_neg, show (1 : ZMod 2) + 1 = 0 by decide]

end CoadjointRepresentation

end Papers.arxiv_2411_08830
