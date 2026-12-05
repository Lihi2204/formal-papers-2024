module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Eimear Byrne, Andrew
   Fulcher, "The Free Product of $q$-Matroids", arXiv:2412.13025,
   https://arxiv.org/abs/2412.13025, DOI: https://doi.org/10.37236/13647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Basic
public import PaperLib.Combinatorics.QMatroid.CyclicFlat
public import PaperLib.Combinatorics.QMatroid.DirectSum
public import PaperLib.Combinatorics.QMatroid.Duality
public import PaperLib.Combinatorics.QMatroid.Irreducible
public import PaperLib.Combinatorics.QMatroid.PartialSpread

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Core Definitions for the Free Product of $q$-Matroids

This module defines the basic objects and constructions from Sections 2–4 of
Alfarano, Byrne, and Fulcher (*The Free Product of $q$-Matroids*, `arXiv:2412.13025`)
on top of the canonical `QMatroid` carrier in `PaperLib.Combinatorics.QMatroid`.

## Main declarations

- `IsLoop`, `IsColoop`, `IsLoopless`, `IsColoopless`: loops, coloops, and equivalences with
  `M.closure ⊥ = ⊥` and `M.cyc ⊤ = ⊤`.
- `rankLack`, `nullity`: rank-lack $\lambda(A) = r(E) - r(A)$ and nullity $\nu(B) = \dim B - r(B)$.
- `maxSubspaces`, `SatisfiesIndepAxioms`, `SatisfiesCyclicFlatAxioms`: independence axioms
  (I1)–(I4'') and cyclic flat axioms (Z0)–(Z3).
- `minor`: interval minor $M[A, B]$ on $B / A$.
- `fstInfInl`, `sndProj`, `freeProductIndepSet`, `freeProduct`: the free product
  $M_1 \square M_2$ on $E_1 \times E_2$ with its rank formula, independence characterization,
  restriction/contraction projections, and extreme-case rank evaluations.
- `IsWeakMap`, `IsWeakIso`, `WeakLe`: weak maps, weak isomorphisms, and weak ordering $\preceq$.
- `IsUniform`, `IsFreeSeparator`, `freeSeparators`, `IsFreeReducible`, `IsFreeIrreducible`,
  `IsDisconnected`, `IsPinchpoint`, `dLattice`: objects for unique factorization.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

open scoped Pointwise

section BasicDefs

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A one-dimensional subspace `x` of `E` is a loop of `M` if `M.rk x = 0`. -/
def IsLoop (M : QMatroid F E) (x : Submodule F E) : Prop :=
  Module.finrank F x = 1 ∧ M.rk x = 0

/-- A codimension-one subspace `H` of `E` is a coloop of `M` if `M.rk H < M.rank`. -/
def IsColoop (M : QMatroid F E) (H : Submodule F E) : Prop :=
  Module.finrank F H + 1 = Module.finrank F E ∧ M.rk H < M.rank

/-- A $q$-matroid `M` is loopless if it has no loops. -/
def IsLoopless (M : QMatroid F E) : Prop :=
  ∀ x : Submodule F E, ¬ IsLoop M x

/-- A $q$-matroid `M` is coloopless if it has no coloops. -/
def IsColoopless (M : QMatroid F E) : Prop :=
  ∀ H : Submodule F E, ¬ IsColoop M H

theorem isLoop_def (M : QMatroid F E) (x : Submodule F E) :
    IsLoop M x ↔ Module.finrank F x = 1 ∧ M.rk x = 0 := by rfl

theorem isColoop_def (M : QMatroid F E) (H : Submodule F E) :
    IsColoop M H ↔ Module.finrank F H + 1 = Module.finrank F E ∧ M.rk H < M.rank := by rfl

theorem isLoopless_def (M : QMatroid F E) :
    IsLoopless M ↔ ∀ x : Submodule F E, ¬ IsLoop M x := by rfl

theorem isColoopless_def (M : QMatroid F E) :
    IsColoopless M ↔ ∀ H : Submodule F E, ¬ IsColoop M H := by rfl

theorem isLoopless_iff_closure_bot (M : QMatroid F E) :
    IsLoopless M ↔ M.closure ⊥ = ⊥ := by
  rw [QMatroid.closure_bot_eq_bot_iff, isLoopless_def]
  constructor
  · intro h V hV
    have hle : M.rk V ≤ 1 := hV ▸ M.rk_le_finrank V
    have hne : M.rk V ≠ 0 := fun h0 ↦ h V ⟨hV, h0⟩
    omega
  · intro h x ⟨hx1, hx0⟩
    have := h x hx1
    omega

theorem isColoopless_iff_cyc_top (M : QMatroid F E) :
    IsColoopless M ↔ M.cyc ⊤ = ⊤ := by
  rw [QMatroid.cyc_top_eq_top_iff, isColoopless_def]
  constructor
  · intro h V hV
    have hle : M.rk V ≤ M.rank := M.rk_le_rank V
    have hnot : ¬ M.rk V < M.rank := fun hlt ↦ h V ⟨hV, hlt⟩
    omega
  · intro h H ⟨hH1, hHlt⟩
    have := h H hH1
    omega

theorem isLoopless_iff_isCyclicFlat_bot (M : QMatroid F E) :
    IsLoopless M ↔ M.IsCyclicFlat ⊥ := by
  rw [isLoopless_iff_closure_bot, QMatroid.isCyclicFlat_def]
  exact ⟨fun h ↦ ⟨by rw [← h]; exact M.isFlat_closure ⊥, QMatroid.isOpen_bot M⟩,
    fun ⟨hf, _⟩ ↦ (M.isFlat_iff_closure_eq ⊥).mp hf⟩

theorem isColoopless_iff_isCyclicFlat_top {F' E' : Type*} [Field F'] [AddCommGroup E']
    [Module F' E'] [FiniteDimensional F' E'] (M : QMatroid F' E') :
    IsColoopless M ↔ M.IsCyclicFlat ⊤ := by
  rw [isColoopless_iff_cyc_top, QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic,
    QMatroid.isCyclic_def]
  exact ⟨fun h ↦ ⟨QMatroid.isFlat_top M, h⟩, fun ⟨_, hc⟩ ↦ hc⟩

/-- The rank-lack function $\lambda_M(A) = r_M(E) - r_M(A)$ (Notation 3.1). -/
def rankLack (M : QMatroid F E) (A : Submodule F E) : ℕ :=
  M.rank - M.rk A

/-- The nullity function $\nu_M(B) = \dim(B) - r_M(B)$ (Notation 3.1). -/
def nullity (M : QMatroid F E) (B : Submodule F E) : ℕ :=
  Module.finrank F B - M.rk B

theorem rankLack_def (M : QMatroid F E) (A : Submodule F E) :
    rankLack M A = M.rank - M.rk A := by rfl

@[simp]
theorem rankLack_apply (M : QMatroid F E) (A : Submodule F E) :
    rankLack M A = M.rank - M.rk A := by rfl

theorem nullity_def (M : QMatroid F E) (B : Submodule F E) :
    nullity M B = Module.finrank F B - M.rk B := by rfl

@[simp]
theorem nullity_apply (M : QMatroid F E) (B : Submodule F E) :
    nullity M B = Module.finrank F B - M.rk B := by rfl

theorem rankLack_add_rk (M : QMatroid F E) (A : Submodule F E) :
    rankLack M A + M.rk A = M.rank :=
  Nat.sub_add_cancel (M.rk_le_rank A)

theorem nullity_add_rk (M : QMatroid F E) (B : Submodule F E) :
    nullity M B + M.rk B = Module.finrank F B :=
  Nat.sub_add_cancel (M.rk_le_finrank B)

theorem rankLack_anti (M : QMatroid F E) : Antitone (rankLack M) := fun _ _ h ↦
  Nat.sub_le_sub_left (M.rk_mono h) M.rank

theorem nullity_mono (M : QMatroid F E) : Monotone (nullity M) := by
  intro A B hAB
  have h1 := M.rk_sub_le_rk_sup_add_finrank hAB
  have h2 := M.rk_le_finrank A
  have h3 := M.rk_le_finrank B
  simp only [nullity_apply]
  omega

theorem nullity_eq_zero_iff_isIndep (M : QMatroid F E) (B : Submodule F E) :
    nullity M B = 0 ↔ M.IsIndep B := by
  rw [nullity_apply, QMatroid.isIndep_def]
  have h := M.rk_le_finrank B
  omega

theorem rankLack_top (M : QMatroid F E) : rankLack M ⊤ = 0 := by
  simp [rankLack_apply, QMatroid.rk_top]

theorem rankLack_bot (M : QMatroid F E) : rankLack M ⊥ = M.rank := by
  simp [rankLack_apply, QMatroid.rk_bot]

theorem nullity_bot (M : QMatroid F E) : nullity M ⊥ = 0 := by
  simp [nullity_apply, QMatroid.rk_bot]

/-- Maximal subspaces of `X` belonging to a collection `𝒜` of subspaces of `E`. -/
def maxSubspaces (X : Submodule F E) (𝒜 : Set (Submodule F E)) : Set (Submodule F E) :=
  {A ∈ 𝒜 | A ≤ X ∧ ∀ B ∈ 𝒜, B ≤ X → Module.finrank F B ≤ Module.finrank F A}

omit [FiniteDimensional F E] in
theorem mem_maxSubspaces_iff {X : Submodule F E} {𝒜 : Set (Submodule F E)} {A : Submodule F E} :
    A ∈ maxSubspaces X 𝒜 ↔
      A ∈ 𝒜 ∧ A ≤ X ∧ ∀ B ∈ 𝒜, B ≤ X → Module.finrank F B ≤ Module.finrank F A := by rfl

/-- Independence axioms (I1)–(I4'') for a collection of subspaces of `E` (Definition 2.6). -/
def SatisfiesIndepAxioms (ℐ : Set (Submodule F E)) : Prop :=
  ℐ.Nonempty ∧
  (∀ I J : Submodule F E, J ∈ ℐ → I ≤ J → I ∈ ℐ) ∧
  (∀ I J : Submodule F E, I ∈ ℐ → J ∈ ℐ → Module.finrank F I < Module.finrank F J →
    ∃ x : Submodule F E, Module.finrank F x = 1 ∧ x ≤ J ∧ ¬ x ≤ I ∧ I ⊔ x ∈ ℐ) ∧
  (∀ A I x : Submodule F E, I ∈ maxSubspaces A ℐ → Module.finrank F x = 1 →
    ∃ J ∈ maxSubspaces (A ⊔ x) ℐ, J ≤ I ⊔ x)

omit [FiniteDimensional F E] in
theorem satisfiesIndepAxioms_def (ℐ : Set (Submodule F E)) :
    SatisfiesIndepAxioms ℐ ↔
      ℐ.Nonempty ∧
      (∀ I J : Submodule F E, J ∈ ℐ → I ≤ J → I ∈ ℐ) ∧
      (∀ I J : Submodule F E, I ∈ ℐ → J ∈ ℐ → Module.finrank F I < Module.finrank F J →
        ∃ x : Submodule F E, Module.finrank F x = 1 ∧ x ≤ J ∧ ¬ x ≤ I ∧ I ⊔ x ∈ ℐ) ∧
      (∀ A I x : Submodule F E, I ∈ maxSubspaces A ℐ → Module.finrank F x = 1 →
        ∃ J ∈ maxSubspaces (A ⊔ x) ℐ, J ≤ I ⊔ x) := by rfl

/-- `z` is the join of `a` and `b` within a family `𝒵` of subspaces. -/
def IsJoinIn (𝒵 : Set (Submodule F E)) (a b z : Submodule F E) : Prop :=
  z ∈ 𝒵 ∧ a ≤ z ∧ b ≤ z ∧ ∀ w ∈ 𝒵, a ≤ w → b ≤ w → z ≤ w

/-- `z` is the meet of `a` and `b` within a family `𝒵` of subspaces. -/
def IsMeetIn (𝒵 : Set (Submodule F E)) (a b z : Submodule F E) : Prop :=
  z ∈ 𝒵 ∧ z ≤ a ∧ z ≤ b ∧ ∀ w ∈ 𝒵, w ≤ a → w ≤ b → w ≤ z

omit [FiniteDimensional F E] in
theorem isJoinIn_def (𝒵 : Set (Submodule F E)) (a b z : Submodule F E) :
    IsJoinIn 𝒵 a b z ↔ z ∈ 𝒵 ∧ a ≤ z ∧ b ≤ z ∧ ∀ w ∈ 𝒵, a ≤ w → b ≤ w → z ≤ w := by rfl

omit [FiniteDimensional F E] in
theorem isMeetIn_def (𝒵 : Set (Submodule F E)) (a b z : Submodule F E) :
    IsMeetIn 𝒵 a b z ↔ z ∈ 𝒵 ∧ z ≤ a ∧ z ≤ b ∧ ∀ w ∈ 𝒵, w ≤ a → w ≤ b → w ≤ z := by rfl

/-- Cyclic flat axioms (Z0)–(Z3) for a collection `𝒵` of subspaces and a map `f : 𝒵 → ℕ`
(Definition 2.7). -/
def SatisfiesCyclicFlatAxioms (𝒵 : Set (Submodule F E)) (f : Submodule F E → ℕ) : Prop :=
  (∃ z₀ ∈ 𝒵, (∀ z ∈ 𝒵, z₀ ≤ z) ∧ f z₀ = 0) ∧
  (∀ a ∈ 𝒵, ∀ b ∈ 𝒵, (∃ zSup, IsJoinIn 𝒵 a b zSup) ∧ (∃ zInf, IsMeetIn 𝒵 a b zInf)) ∧
  (∀ G ∈ 𝒵, ∀ F₀ ∈ 𝒵, G < F₀ →
    f G < f F₀ ∧ f F₀ + Module.finrank F G < f G + Module.finrank F F₀) ∧
  (∀ F₀ ∈ 𝒵, ∀ G ∈ 𝒵, ∀ zSup zInf, IsJoinIn 𝒵 F₀ G zSup → IsMeetIn 𝒵 F₀ G zInf →
    f zSup + f zInf + Module.finrank F ↥((F₀ ⊓ G).map zInf.mkQ) ≤ f F₀ + f G)

omit [FiniteDimensional F E] in
theorem satisfiesCyclicFlatAxioms_def (𝒵 : Set (Submodule F E)) (f : Submodule F E → ℕ) :
    SatisfiesCyclicFlatAxioms 𝒵 f ↔
      (∃ z₀ ∈ 𝒵, (∀ z ∈ 𝒵, z₀ ≤ z) ∧ f z₀ = 0) ∧
      (∀ a ∈ 𝒵, ∀ b ∈ 𝒵, (∃ zSup, IsJoinIn 𝒵 a b zSup) ∧ (∃ zInf, IsMeetIn 𝒵 a b zInf)) ∧
      (∀ G ∈ 𝒵, ∀ F₀ ∈ 𝒵, G < F₀ →
        f G < f F₀ ∧ f F₀ + Module.finrank F G < f G + Module.finrank F F₀) ∧
      (∀ F₀ ∈ 𝒵, ∀ G ∈ 𝒵, ∀ zSup zInf, IsJoinIn 𝒵 F₀ G zSup → IsMeetIn 𝒵 F₀ G zInf →
        f zSup + f zInf + Module.finrank F ↥((F₀ ⊓ G).map zInf.mkQ) ≤ f F₀ + f G) := by rfl

/-- The interval minor $M[A, B]$ of a $q$-matroid `M`, defined on the quotient `B ⧸ (A ∩ B)`
(Definition 2.10). When `A ≤ B`, its rank function on `[A, B]` is `X ↦ M.rk X - M.rk A`. -/
def minor (M : QMatroid F E) (A B : Submodule F E) :
    QMatroid F (B ⧸ A.comap B.subtype) :=
  (M.restrict B).contract (A.comap B.subtype)

theorem minor_def (M : QMatroid F E) (A B : Submodule F E) :
    minor M A B = (M.restrict B).contract (A.comap B.subtype) := by rfl

@[simp]
theorem minor_rk_apply (M : QMatroid F E) (A B : Submodule F E)
    (U : Submodule F (B ⧸ A.comap B.subtype)) :
    (minor M A B).rk U =
      M.rk ((U.comap (A.comap B.subtype).mkQ).map B.subtype) - M.rk (A ⊓ B) := by
  rw [minor_def, QMatroid.contract_rk_apply, QMatroid.restrict_rk_apply, QMatroid.restrict_rk_apply]
  congr 2
  ext x
  simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨hxy ▸ hy, hxy ▸ y.2⟩, fun ⟨hxA, hxB⟩ ↦ ⟨⟨x, hxB⟩, hxA, rfl⟩⟩

theorem minor_rk_of_le (M : QMatroid F E) {A B X : Submodule F E}
    (hAX : A ≤ X) (hXB : X ≤ B) :
    (minor M A B).rk ((X.comap B.subtype).map (A.comap B.subtype).mkQ) =
      M.rk X - M.rk A := by
  have hAB : A ≤ B := hAX.trans hXB
  rw [minor_rk_apply, inf_eq_left.mpr hAB]
  have hcomap : ((X.comap B.subtype).map (A.comap B.subtype).mkQ).comap
      (A.comap B.subtype).mkQ = X.comap B.subtype := by
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr (Submodule.comap_mono hAX)]
  rw [hcomap, Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hXB]

theorem minor_rank (M : QMatroid F E) {A B : Submodule F E} (hAB : A ≤ B) :
    (minor M A B).rank = M.rk B - M.rk A := by
  rw [QMatroid.rank_def, minor_rk_apply, inf_eq_left.mpr hAB, Submodule.comap_top,
    Submodule.map_top, Submodule.range_subtype]

/-- The uniform-matroid predicate: `M` is equal to `QMatroid.uniform F E k` for some `k ≤ dim E`. -/
def IsUniform (M : QMatroid F E) : Prop :=
  ∃ k : ℕ, k ≤ Module.finrank F E ∧ M = QMatroid.uniform F E k

theorem isUniform_def (M : QMatroid F E) :
    IsUniform M ↔ ∃ k : ℕ, k ≤ Module.finrank F E ∧ M = QMatroid.uniform F E k := by rfl

theorem isUniform_iff_eq_uniform_rank (M : QMatroid F E) :
    IsUniform M ↔ M = QMatroid.uniform F E M.rank := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hrk : (QMatroid.uniform F E k).rank = k := by
      rw [QMatroid.rank_def, QMatroid.uniform_rk_apply, finrank_top]
      exact Nat.min_eq_left hk
    rw [hrk]
  · intro h
    exact ⟨M.rank, M.rank_le_finrank, h⟩

/-- A subspace `A` is a free separator of `M` if every cyclic flat of `M` is comparable to `A`. -/
def IsFreeSeparator (M : QMatroid F E) (A : Submodule F E) : Prop :=
  ∀ Z : Submodule F E, M.IsCyclicFlat Z → Z ≤ A ∨ A ≤ Z

/-- The set $\mathcal{F}(M)$ of free separators of `M`. -/
def freeSeparators (M : QMatroid F E) : Set (Submodule F E) :=
  {A | IsFreeSeparator M A}

theorem isFreeSeparator_def (M : QMatroid F E) (A : Submodule F E) :
    IsFreeSeparator M A ↔ ∀ Z : Submodule F E, M.IsCyclicFlat Z → Z ≤ A ∨ A ≤ Z := by rfl

@[simp]
theorem mem_freeSeparators_iff (M : QMatroid F E) (A : Submodule F E) :
    A ∈ freeSeparators M ↔ IsFreeSeparator M A := by rfl

theorem isFreeSeparator_bot (M : QMatroid F E) : IsFreeSeparator M ⊥ :=
  fun _ _ ↦ Or.inr bot_le

theorem isFreeSeparator_top (M : QMatroid F E) : IsFreeSeparator M ⊤ :=
  fun _ _ ↦ Or.inl le_top

/-- An element `x` of a poset subset `P` is a pinchpoint if every element of `P` is comparable to
`x` (Definition 4.23). -/
def IsPinchpoint {α : Type*} [PartialOrder α] (P : Set α) (x : α) : Prop :=
  x ∈ P ∧ ∀ y ∈ P, y ≤ x ∨ x ≤ y

theorem isPinchpoint_def {α : Type*} [PartialOrder α] (P : Set α) (x : α) :
    IsPinchpoint P x ↔ x ∈ P ∧ ∀ y ∈ P, y ≤ x ∨ x ≤ y := by rfl

/-- The family $\mathcal{D}(M)$ of all intersections and all sums of collections of cyclic flats
of `M` (Definition 4.24). -/
def dLattice (M : QMatroid F E) : Set (Submodule F E) :=
  {X | ∃ S : Set (Submodule F E), (∀ Z ∈ S, M.IsCyclicFlat Z) ∧ X = sInf S} ∪
  {X | ∃ S : Set (Submodule F E), (∀ Z ∈ S, M.IsCyclicFlat Z) ∧ X = sSup S}

theorem mem_dLattice_iff (M : QMatroid F E) (X : Submodule F E) :
    X ∈ dLattice M ↔
      (∃ S : Set (Submodule F E), (∀ Z ∈ S, M.IsCyclicFlat Z) ∧ X = sInf S) ∨
      (∃ S : Set (Submodule F E), (∀ Z ∈ S, M.IsCyclicFlat Z) ∧ X = sSup S) := by rfl

theorem bot_mem_dLattice (M : QMatroid F E) : ⊥ ∈ dLattice M :=
  Or.inr ⟨∅, fun _ h ↦ False.elim h, sSup_empty.symm⟩

theorem top_mem_dLattice (M : QMatroid F E) : ⊤ ∈ dLattice M :=
  Or.inl ⟨∅, fun _ h ↦ False.elim h, sInf_empty.symm⟩

theorem isCyclicFlat_mem_dLattice {M : QMatroid F E} {Z : Submodule F E}
    (hZ : M.IsCyclicFlat Z) : Z ∈ dLattice M :=
  Or.inl ⟨{Z}, fun _ h ↦ by rwa [Set.mem_singleton_iff.mp h], sInf_singleton.symm⟩

/-- A $q$-matroid `M` is disconnected if it is reducible with respect to the direct sum. -/
def IsDisconnected (M : QMatroid F E) : Prop :=
  M.IsReducible

theorem isDisconnected_def (M : QMatroid F E) : IsDisconnected M ↔ M.IsReducible := by rfl

end BasicDefs

section WeakOrderDefs

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- A function `τ : Submodule F E₁ → Submodule F E₂` is a weak map from `M₁` to `M₂` if
`M₂.rk (τ X) ≤ M₁.rk X` for every subspace `X` of `E₁` (Definition 4.8). -/
def IsWeakMap (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (τ : Submodule F E₁ → Submodule F E₂) : Prop :=
  ∀ X : Submodule F E₁, M₂.rk (τ X) ≤ M₁.rk X

/-- A lattice isomorphism `τ` is a weak isomorphism from `M₁` to `M₂` if it is a weak map. -/
def IsWeakIso (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (τ : Submodule F E₁ ≃o Submodule F E₂) : Prop :=
  IsWeakMap M₁ M₂ τ

/-- Weak ordering: `WeakLe M₂ M₁` ($M_2 \preceq M_1$) holds if there exists a weak isomorphism
from `M₁` to `M₂` (Definition 4.9). -/
def WeakLe (M₂ : QMatroid F E₂) (M₁ : QMatroid F E₁) : Prop :=
  ∃ τ : Submodule F E₁ ≃o Submodule F E₂, IsWeakIso M₁ M₂ τ

theorem isWeakMap_def (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (τ : Submodule F E₁ → Submodule F E₂) :
    IsWeakMap M₁ M₂ τ ↔ ∀ X : Submodule F E₁, M₂.rk (τ X) ≤ M₁.rk X := by rfl

theorem isWeakIso_def (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (τ : Submodule F E₁ ≃o Submodule F E₂) :
    IsWeakIso M₁ M₂ τ ↔ ∀ X : Submodule F E₁, M₂.rk (τ X) ≤ M₁.rk X := by rfl

theorem weakLe_def (M₂ : QMatroid F E₂) (M₁ : QMatroid F E₁) :
    WeakLe M₂ M₁ ↔ ∃ τ : Submodule F E₁ ≃o Submodule F E₂, IsWeakIso M₁ M₂ τ := by rfl

end WeakOrderDefs

section FreeProductDef

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- The projection $\pi_1(X \cap \iota_1(E_1)) \le E_1$ of a subspace $X \le E_1 \times E_2$. -/
def fstInfInl (X : Submodule F (E₁ × E₂)) : Submodule F E₁ :=
  (X ⊓ LinearMap.range (LinearMap.inl F E₁ E₂)).map (LinearMap.fst F E₁ E₂)

/-- The projection $\pi_2(X) \le E_2$ of a subspace $X \le E_1 \times E_2$. -/
def sndProj (X : Submodule F (E₁ × E₂)) : Submodule F E₂ :=
  X.map (LinearMap.snd F E₁ E₂)

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem fstInfInl_def (X : Submodule F (E₁ × E₂)) :
    fstInfInl X = (X ⊓ LinearMap.range (LinearMap.inl F E₁ E₂)).map (LinearMap.fst F E₁ E₂) := by
  rfl

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem sndProj_def (X : Submodule F (E₁ × E₂)) :
    sndProj X = X.map (LinearMap.snd F E₁ E₂) := by rfl

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem fstInfInl_eq_comap_inl (X : Submodule F (E₁ × E₂)) :
    fstInfInl X = X.comap (LinearMap.inl F E₁ E₂) := by
  ext x
  simp only [fstInfInl_def, Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range,
    Submodule.mem_comap, LinearMap.inl_apply, LinearMap.fst_apply]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ⟨y, hy⟩⟩, rfl⟩
    simp only [Prod.mk.injEq] at hy
    rw [← hy.2] at hab
    exact hab
  · intro hx
    exact ⟨(x, 0), ⟨hx, ⟨x, rfl⟩⟩, rfl⟩

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem mem_fstInfInl_iff (X : Submodule F (E₁ × E₂)) (x : E₁) :
    x ∈ fstInfInl X ↔ (x, (0 : E₂)) ∈ X := by
  rw [fstInfInl_eq_comap_inl, Submodule.mem_comap, LinearMap.inl_apply]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem mem_sndProj_iff (X : Submodule F (E₁ × E₂)) (y : E₂) :
    y ∈ sndProj X ↔ ∃ x : E₁, (x, y) ∈ X := by
  simp [sndProj_def]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem fstInfInl_bot : fstInfInl (⊥ : Submodule F (E₁ × E₂)) = ⊥ := by
  ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem sndProj_bot : sndProj (⊥ : Submodule F (E₁ × E₂)) = ⊥ := by
  ext y; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem fstInfInl_top : fstInfInl (⊤ : Submodule F (E₁ × E₂)) = ⊤ := by
  ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem sndProj_top : sndProj (⊤ : Submodule F (E₁ × E₂)) = ⊤ := by
  ext y; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem fstInfInl_prod (A : Submodule F E₁) (B : Submodule F E₂) :
    fstInfInl (A.prod B) = A := by
  ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
@[simp]
theorem sndProj_prod (A : Submodule F E₁) (B : Submodule F E₂) :
    sndProj (A.prod B) = B := by
  ext y
  simp only [mem_sndProj_iff, Submodule.mem_prod]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨0, A.zero_mem, hy⟩⟩

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem fstInfInl_mono : Monotone (fstInfInl (F := F) (E₁ := E₁) (E₂ := E₂)) := by
  intro A B hAB x hx
  rw [mem_fstInfInl_iff] at hx ⊢
  exact hAB hx

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem sndProj_mono : Monotone (sndProj (F := F) (E₁ := E₁) (E₂ := E₂)) := by
  intro A B hAB
  exact Submodule.map_mono hAB

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem fstInfInl_inf (A B : Submodule F (E₁ × E₂)) :
    fstInfInl (A ⊓ B) = fstInfInl A ⊓ fstInfInl B := by
  ext x; simp

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem sndProj_sup (A B : Submodule F (E₁ × E₂)) :
    sndProj (A ⊔ B) = sndProj A ⊔ sndProj B := by
  simp [sndProj_def, Submodule.map_sup]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem sndProj_inf_le (A B : Submodule F (E₁ × E₂)) :
    sndProj (A ⊓ B) ≤ sndProj A ⊓ sndProj B :=
  le_inf (sndProj_mono inf_le_left) (sndProj_mono inf_le_right)

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
theorem finrank_fstInfInl_eq_inf_range_inl (X : Submodule F (E₁ × E₂)) :
    Module.finrank F (fstInfInl X) =
      Module.finrank F ↥(X ⊓ LinearMap.range (LinearMap.inl F E₁ E₂)) := by
  let e : fstInfInl X ≃ₗ[F] ↥(X ⊓ LinearMap.range (LinearMap.inl F E₁ E₂)) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨(x, 0), (mem_fstInfInl_iff X x).mp hx, ⟨x, rfl⟩⟩
      invFun := fun p ↦
        ⟨p.1.1, by
          rcases p.2.2 with ⟨a, ha⟩
          have ha2 : (p.1 : E₁ × E₂).2 = 0 := (congrArg Prod.snd ha).symm
          rw [mem_fstInfInl_iff]
          have hmem : (p.1.1, p.1.2) ∈ X := p.2.1
          rwa [ha2] at hmem⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨x, y⟩, hxy, ⟨a, ha⟩⟩
        simp only [LinearMap.inl_apply, Prod.mk.injEq] at ha
        ext
        · rfl
        · exact ha.2 }
  exact e.finrank_eq

/-- Lemma 3.2 (`lem:rank_nullity`): For any subspace `X` of `E₁ × E₂`,
`dim X = dim (X ∩ ι₁(E₁)) + dim (π₂(X))`. -/
theorem finrank_eq_finrank_fstInfInl_add_finrank_sndProj (X : Submodule F (E₁ × E₂)) :
    Module.finrank F X = Module.finrank F (fstInfInl X) + Module.finrank F (sndProj X) := by
  let φ : X →ₗ[F] E₂ := (LinearMap.snd F E₁ E₂).comp X.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range φ = sndProj X := by
    ext y
    simp only [φ, LinearMap.mem_range, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.snd_apply, mem_sndProj_iff, Subtype.exists]
    exact ⟨fun ⟨x, hmem, hy⟩ ↦ ⟨x.1, hy ▸ hmem⟩, fun ⟨a, ha⟩ ↦ ⟨(a, y), ha, rfl⟩⟩
  have hker : Module.finrank F (LinearMap.ker φ) = Module.finrank F (fstInfInl X) := by
    let e : LinearMap.ker φ ≃ₗ[F] fstInfInl X :=
      { toFun := fun ⟨⟨⟨x, y⟩, hxy⟩, hker⟩ ↦
          ⟨x, by
            have hy0 : y = 0 := by simpa [φ] using hker
            rw [mem_fstInfInl_iff]; rwa [← hy0]⟩
        invFun := fun ⟨x, hx⟩ ↦
          ⟨⟨(x, 0), (mem_fstInfInl_iff X x).mp hx⟩, by simp [φ]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun ⟨⟨⟨x, y⟩, hxy⟩, hker⟩ ↦ by
          have hy0 : y = 0 := by simpa [φ] using hker
          ext
          · rfl
          · exact hy0.symm
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  rw [hrange, hker] at hrn
  omega

/-- The candidate independent spaces of the free product `M₁ □ M₂` (equation (3)). -/
def freeProductIndepSet (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    Set (Submodule F (E₁ × E₂)) :=
  {I | M₁.IsIndep (fstInfInl I) ∧ nullity M₂ (sndProj I) ≤ rankLack M₁ (fstInfInl I)}

theorem mem_freeProductIndepSet_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (I : Submodule F (E₁ × E₂)) :
    I ∈ freeProductIndepSet M₁ M₂ ↔
      M₁.IsIndep (fstInfInl I) ∧ nullity M₂ (sndProj I) ≤ rankLack M₁ (fstInfInl I) := by rfl

private def fpTermA (M₁ : QMatroid F E₁) (X : Submodule F (E₁ × E₂)) : ℕ :=
  M₁.rk (fstInfInl X) + Module.finrank F (sndProj X)

private def fpTermB (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (X : Submodule F (E₁ × E₂)) : ℕ :=
  M₁.rank + M₂.rk (sndProj X)

private theorem fpTermA_submodular (M₁ : QMatroid F E₁) (X Y : Submodule F (E₁ × E₂)) :
    fpTermA M₁ (X ⊔ Y) + fpTermA M₁ (X ⊓ Y) ≤ fpTermA M₁ X + fpTermA M₁ Y := by
  simp only [fpTermA]
  have hXY_dim := Submodule.finrank_sup_add_finrank_inf_eq X Y
  have hsup := finrank_eq_finrank_fstInfInl_add_finrank_sndProj (X ⊔ Y)
  have hinf := finrank_eq_finrank_fstInfInl_add_finrank_sndProj (X ⊓ Y)
  have hX := finrank_eq_finrank_fstInfInl_add_finrank_sndProj X
  have hY := finrank_eq_finrank_fstInfInl_add_finrank_sndProj Y
  have hf_dim := Submodule.finrank_sup_add_finrank_inf_eq (fstInfInl X) (fstInfInl Y)
  have hle : fstInfInl X ⊔ fstInfInl Y ≤ fstInfInl (X ⊔ Y) :=
    sup_le (fstInfInl_mono le_sup_left) (fstInfInl_mono le_sup_right)
  have hrk_gap := M₁.rk_sub_le_rk_sup_add_finrank hle
  have hrk_sub := M₁.rk_submodular (fstInfInl X) (fstInfInl Y)
  rw [fstInfInl_inf] at hinf ⊢
  omega

private theorem fpTermB_submodular (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (X Y : Submodule F (E₁ × E₂)) :
    fpTermB M₁ M₂ (X ⊔ Y) + fpTermB M₁ M₂ (X ⊓ Y) ≤ fpTermB M₁ M₂ X + fpTermB M₁ M₂ Y := by
  simp only [fpTermB]
  rw [sndProj_sup]
  have h1 := M₂.rk_mono (sndProj_inf_le X Y)
  have h2 := M₂.rk_submodular (sndProj X) (sndProj Y)
  omega

private theorem fpTermB_sup_add_fpTermA_inf (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (X Y : Submodule F (E₁ × E₂)) :
    fpTermB M₁ M₂ (X ⊔ Y) + fpTermA M₁ (X ⊓ Y) ≤ fpTermA M₁ X + fpTermB M₁ M₂ Y := by
  simp only [fpTermA, fpTermB]
  rw [sndProj_sup]
  have h1 : M₁.rk (fstInfInl (X ⊓ Y)) ≤ M₁.rk (fstInfInl X) :=
    M₁.rk_mono (fstInfInl_mono inf_le_left)
  have h2 : M₂.rk (sndProj X ⊔ sndProj Y) + Module.finrank F (sndProj Y) ≤
      M₂.rk (sndProj Y) + Module.finrank F ↥(sndProj X ⊔ sndProj Y) :=
    M₂.rk_sub_le_rk_sup_add_finrank le_sup_right
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (sndProj X) (sndProj Y)
  have h4 : Module.finrank F (sndProj (X ⊓ Y)) ≤ Module.finrank F ↥(sndProj X ⊓ sndProj Y) :=
    Submodule.finrank_mono (sndProj_inf_le X Y)
  omega

/-- The free product $M_1 \square M_2$ of two $q$-matroids on $E_1$ and $E_2$ (Section 3). -/
def freeProduct (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) : QMatroid F (E₁ × E₂) where
  rk X := min (fpTermA M₁ X) (fpTermB M₁ M₂ X)
  rk_le_finrank X := by
    calc min (fpTermA M₁ X) (fpTermB M₁ M₂ X)
        ≤ fpTermA M₁ X := min_le_left _ _
      _ ≤ Module.finrank F (fstInfInl X) + Module.finrank F (sndProj X) :=
          Nat.add_le_add_right (M₁.rk_le_finrank _) _
      _ = Module.finrank F X := (finrank_eq_finrank_fstInfInl_add_finrank_sndProj X).symm
  rk_mono X Y hXY := by
    refine le_min ?_ ?_
    · exact le_trans (min_le_left _ _)
        (Nat.add_le_add (M₁.rk_mono (fstInfInl_mono hXY))
          (Submodule.finrank_mono (sndProj_mono hXY)))
    · exact le_trans (min_le_right _ _)
        (Nat.add_le_add_left (M₂.rk_mono (sndProj_mono hXY)) _)
  rk_submodular X Y := by
    rcases le_total (fpTermA M₁ X) (fpTermB M₁ M₂ X) with hX | hX <;>
    rcases le_total (fpTermA M₁ Y) (fpTermB M₁ M₂ Y) with hY | hY
    · rw [min_eq_left hX, min_eq_left hY]
      exact le_trans (Nat.add_le_add (min_le_left _ _) (min_le_left _ _))
        (fpTermA_submodular M₁ X Y)
    · rw [min_eq_left hX, min_eq_right hY]
      exact le_trans (Nat.add_le_add (min_le_right _ _) (min_le_left _ _))
        (fpTermB_sup_add_fpTermA_inf M₁ M₂ X Y)
    · rw [min_eq_right hX, min_eq_left hY]
      have hcomm := fpTermB_sup_add_fpTermA_inf M₁ M₂ Y X
      rw [sup_comm, inf_comm] at hcomm
      have hstep : min (fpTermA M₁ (X ⊔ Y)) (fpTermB M₁ M₂ (X ⊔ Y)) +
          min (fpTermA M₁ (X ⊓ Y)) (fpTermB M₁ M₂ (X ⊓ Y)) ≤
          fpTermB M₁ M₂ (X ⊔ Y) + fpTermA M₁ (X ⊓ Y) :=
        Nat.add_le_add (min_le_right _ _) (min_le_left _ _)
      omega
    · rw [min_eq_right hX, min_eq_right hY]
      exact le_trans (Nat.add_le_add (min_le_right _ _) (min_le_right _ _))
        (fpTermB_submodular M₁ M₂ X Y)

theorem freeProduct_rk_eq_min (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (X : Submodule F (E₁ × E₂)) :
    (freeProduct M₁ M₂).rk X =
      min (M₁.rk (fstInfInl X) + Module.finrank F (sndProj X))
          (M₁.rank + M₂.rk (sndProj X)) := by rfl

@[simp]
theorem freeProduct_rk_apply (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (X : Submodule F (E₁ × E₂)) :
    (freeProduct M₁ M₂).rk X =
      M₁.rk (fstInfInl X) + M₂.rk (sndProj X) +
        min (rankLack M₁ (fstInfInl X)) (nullity M₂ (sndProj X)) := by
  rw [freeProduct_rk_eq_min]
  have h1 := rankLack_add_rk M₁ (fstInfInl X)
  have h2 := nullity_add_rk M₂ (sndProj X)
  omega

@[simp]
theorem freeProduct_rank (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    (freeProduct M₁ M₂).rank = M₁.rank + M₂.rank := by
  rw [QMatroid.rank_def, freeProduct_rk_apply, fstInfInl_top, sndProj_top,
    QMatroid.rk_top, QMatroid.rk_top, rankLack_top, Nat.zero_min, add_zero]

/-- Lemma 3.7 (`lem:ext_cases_rank`), part 1: $r(\overline{X} \oplus 0) = r_1(\overline{X})$. -/
theorem freeProduct_rk_prod_bot (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (A : Submodule F E₁) :
    (freeProduct M₁ M₂).rk (A.prod ⊥) = M₁.rk A := by
  simp [freeProduct_rk_apply, QMatroid.rk_bot]

/-- Lemma 3.7 (`lem:ext_cases_rank`), part 2:
$r(E_1 \oplus \overline{X}) = r_1(E_1) + r_2(\overline{X})$. -/
theorem freeProduct_rk_top_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B : Submodule F E₂) :
    (freeProduct M₁ M₂).rk ((⊤ : Submodule F E₁).prod B) = M₁.rank + M₂.rk B := by
  simp [freeProduct_rk_apply, QMatroid.rk_top]

/-- The independent spaces of `freeProduct M₁ M₂` are precisely `freeProductIndepSet M₁ M₂`. -/
theorem freeProduct_isIndep_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (I : Submodule F (E₁ × E₂)) :
    (freeProduct M₁ M₂).IsIndep I ↔ I ∈ freeProductIndepSet M₁ M₂ := by
  rw [QMatroid.isIndep_def, freeProduct_rk_eq_min, mem_freeProductIndepSet_iff,
    QMatroid.isIndep_def, rankLack_apply, nullity_apply]
  have hdim := finrank_eq_finrank_fstInfInl_add_finrank_sndProj I
  have h1 := M₁.rk_le_finrank (fstInfInl I)
  have h2 := M₁.rk_le_rank (fstInfInl I)
  have h3 := M₂.rk_le_finrank (sndProj I)
  omega

/-- Restriction of `M₁ □ M₂` to `E₁ × 0` is isomorphic to `M₁`. -/
def freeProductRestrictInlEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((freeProduct M₁ M₂).restrict (LinearMap.range (LinearMap.inl F E₁ E₂))).Equiv M₁ where
  toLinearEquiv := (LinearEquiv.ofInjective (LinearMap.inl F E₁ E₂)
    LinearMap.inl_injective).symm
  map_rk' V := by
    rw [QMatroid.restrict_rk_apply]
    let e := LinearEquiv.ofInjective (LinearMap.inl F E₁ E₂) LinearMap.inl_injective
    have hmap : V.map (LinearMap.range (LinearMap.inl F E₁ E₂)).subtype =
        (V.map e.symm.toLinearMap).prod ⊥ := by
      ext ⟨x, y⟩
      simp only [Submodule.mem_map, Submodule.subtype_apply, Submodule.mem_prod,
        Submodule.mem_bot, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨⟨⟨u, v⟩, ⟨c, hc⟩⟩, hmem, hxy⟩
        simp only [LinearMap.inl_apply, Prod.mk.injEq] at hc
        cases hxy
        refine ⟨⟨⟨(x, y), ⟨c, by simp [hc.1, hc.2]⟩⟩, hmem, ?_⟩, hc.2.symm⟩
        have hsub : (⟨(x, y), ⟨c, by simp [hc.1, hc.2]⟩⟩ :
            LinearMap.range (LinearMap.inl F E₁ E₂)) = e c := by
          ext <;> simp [e, hc.1, hc.2]
        rw [hsub, LinearEquiv.symm_apply_apply, hc.1]
      · rintro ⟨⟨⟨⟨u, v⟩, ⟨c, hc⟩⟩, hmem, hux⟩, rfl⟩
        have hsub : (⟨(u, v), ⟨c, hc⟩⟩ : LinearMap.range (LinearMap.inl F E₁ E₂)) = e c := by
          ext <;> simp [e, hc]
        rw [hsub, LinearEquiv.symm_apply_apply] at hux
        subst hux
        exact ⟨⟨(u, v), ⟨c, hc⟩⟩, hmem, by simpa [LinearMap.inl_apply] using hc.symm⟩
    rw [hmap, freeProduct_rk_prod_bot]

/-- Contraction of `M₁ □ M₂` by `E₁ × 0` is isomorphic to `M₂`. -/
def freeProductContractInlEquiv (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    ((freeProduct M₁ M₂).contract (LinearMap.range (LinearMap.inl F E₁ E₂))).Equiv M₂ := by
  let f : ((E₁ × E₂) ⧸ LinearMap.range (LinearMap.inl F E₁ E₂)) →ₗ[F] E₂ :=
    (LinearMap.range (LinearMap.inl F E₁ E₂)).liftQ (LinearMap.snd F E₁ E₂) (by
      rintro x ⟨a, rfl⟩
      simp)
  have hf_bij : Function.Bijective f :=
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, eq_bot_iff]
      rintro q ⟨⟨x, y⟩, hker, rfl⟩
      change y = 0 at hker
      subst hker
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩,
     fun y ↦ ⟨Submodule.Quotient.mk (0, y), rfl⟩⟩
  refine
    { toLinearEquiv := LinearEquiv.ofBijective f hf_bij
      map_rk' := fun U ↦ ?_ }
  rw [QMatroid.contract_rk_apply]
  have hrange_eq : LinearMap.range (LinearMap.inl F E₁ E₂) =
      (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) := by
    ext ⟨x, y⟩
    simp only [LinearMap.mem_range, LinearMap.inl_apply, Prod.mk.injEq,
      Submodule.mem_prod, Submodule.mem_top, true_and, Submodule.mem_bot]
    exact ⟨fun ⟨a, _, hy⟩ ↦ hy.symm, fun hy ↦ ⟨x, rfl, hy.symm⟩⟩
  have hcomap : U.comap (LinearMap.range (LinearMap.inl F E₁ E₂)).mkQ =
      (⊤ : Submodule F E₁).prod (U.map f) := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_comap, Submodule.mkQ_apply, Submodule.mem_prod,
      Submodule.mem_top, true_and, Submodule.mem_map]
    constructor
    · intro hx
      exact ⟨Submodule.Quotient.mk (x, y), hx, rfl⟩
    · rintro ⟨q, hq, hqy⟩
      rcases Submodule.Quotient.mk_surjective _ q with ⟨⟨a, b⟩, rfl⟩
      change b = y at hqy
      subst hqy
      have hdiff : Submodule.Quotient.mk (p := LinearMap.range (LinearMap.inl F E₁ E₂)) (x, b) =
          Submodule.Quotient.mk (a, b) := by
        rw [Submodule.Quotient.eq]
        exact ⟨x - a, by simp⟩
      rwa [hdiff]
  have hrk_range : (freeProduct M₁ M₂).rk (LinearMap.range (LinearMap.inl F E₁ E₂)) = M₁.rank := by
    rw [hrange_eq, freeProduct_rk_prod_bot, QMatroid.rk_top]
  have hcoe : (LinearEquiv.ofBijective f hf_bij : _ →ₗ[F] E₂) = f := rfl
  rw [hcoe, hcomap, hrk_range, freeProduct_rk_top_prod]
  exact (Nat.add_sub_cancel_left _ _).symm

end FreeProductDef

section IrreducibilityDefs

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A $q$-matroid `M` on `E` is reducible with respect to the free product if there exists a
proper nonzero subspace `A` of `E` such that `M ≅ (M | A) □ (M / A)` (equivalently, `M` is
isomorphic to `M₁ □ M₂` for two nontrivial $q$-matroids). -/
def IsFreeReducible (M : QMatroid F E) : Prop :=
  ∃ A : Submodule F E, A ≠ ⊥ ∧ A ≠ ⊤ ∧ M.IsEquiv (freeProduct (M.restrict A) (M.contract A))

/-- A $q$-matroid `M` on `E` is irreducible with respect to the free product if `E` is nontrivial
and `M` cannot be written as the free product of two nontrivial $q$-matroids (Definition 4.16). -/
def IsFreeIrreducible (M : QMatroid F E) : Prop :=
  Nontrivial E ∧ ¬ IsFreeReducible M

theorem isFreeReducible_def (M : QMatroid F E) :
    IsFreeReducible M ↔
      ∃ A : Submodule F E, A ≠ ⊥ ∧ A ≠ ⊤ ∧
        M.IsEquiv (freeProduct (M.restrict A) (M.contract A)) := by rfl

theorem isFreeIrreducible_def (M : QMatroid F E) :
    IsFreeIrreducible M ↔ Nontrivial E ∧ ¬ IsFreeReducible M := by rfl

end IrreducibilityDefs

end

end

end Papers.arxiv_2412_13025
