module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali,
   "On the isomorphism problem for power semigroups", arXiv:2402.11475 (2024-02-18),
   https://arxiv.org/abs/2402.11475.
   Original paper copyright (c) 2024 Salvatore Tringali, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2402_11475.DownwardComplete
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.Algebra.Regular.Basic

/-!
# Cancellative Elements in Downward Complete Power Semigroups

This module characterizes left-regular, right-regular, and regular (i.e. cancellative) elements
in downward complete subsemigroups of `PowerSemigroup S` (and `AddPowerSemigroup S`), and provides
the non-commutative counterexample over `FreeSemigroup V` together with a commutative
non-cancellative sanity check on $(\mathbb{N}, \cdot)$.

## Main declarations

- `isLeftRegular_powerSingleton`, `isRightRegular_powerSingleton`, `isRegular_powerSingleton`
  (and additive counterparts): singletons of left-, right-, or two-sided regular elements are
  regular in `PowerSemigroup S`.
- `isLeftRegular_subsemigroup_singleton`, `isRightRegular_subsemigroup_singleton`,
  `isRegular_subsemigroup_singleton` (and additive counterparts): subsemigroup counterparts for
  any `P : Subsemigroup (PowerSemigroup S)` containing `PowerSemigroup.singleton u`.
- `isLeftRegular_powerSingleton_iff`, `isRightRegular_powerSingleton_iff`,
  `isRegular_powerSingleton_iff` (and additive counterparts): characterization of regularity of
  singletons in `PowerSemigroup S`.
- `isLeftRegular_singleton_mem_iff`, `isRightRegular_singleton_mem_iff`,
  `isRegular_singleton_mem_iff` (and additive counterparts): characterization of regularity of
  singletons inside a downward complete subsemigroup `P`.
- `isLeftRegular_iff_exists_singleton_of_isDownwardComplete`,
  `isRightRegular_iff_exists_singleton_of_isDownwardComplete`,
  `isRegular_iff_exists_singleton_of_isDownwardComplete`,
  `isRegular_iff_exists_singleton_of_isCancelMul`, `isRegular_iff_exists_singleton` (and additive
  counterparts): over a commutative semigroup `S`, the regular elements of any downward complete
  subsemigroup `P` of `PowerSemigroup S` are precisely the singletons `{u}` with `IsRegular u`.
- `freeSemigroup_isCancelMul`, `freeAddSemigroup_isCancelAdd`, and scoped instances
  `instFreeSemigroupIsCancelMul`, `instFreeAddSemigroupIsCancelAdd`: cancellativity of free
  semigroups and free additive semigroups.
- `freeSemigroupPowerOfSet`, `freeSemigroupPowerOfSet_def`, `coe_freeSemigroupPowerOfSet`,
  `mem_freeSemigroupPowerOfSet`, `isRegular_freeSemigroupPowerOfSet`,
  `exists_not_singleton_isRegular_freeSemigroup_of_nontrivial`,
  `exists_not_singleton_isRegular_freeSemigroup_bool` (and additive counterparts): non-empty
  subsets of generators embedded into `PowerSemigroup (FreeSemigroup V)` are regular, yielding
  non-singleton regular elements whenever `V` is nontrivial (illustrated concretely on `Bool`).
- `nat_regular_examples`: non-cancellative commutative sanity check on `(ℕ, *)`.

## Source correspondence

- Specification file: `tringali.tex` (`arXiv:2402.11475`):
  - Remark 1 (`\label{rem:singletons}`, lines 153–155):
    `isLeftRegular_powerSingleton`, `isRightRegular_powerSingleton`, `isRegular_powerSingleton`,
    `isLeftRegular_subsemigroup_singleton`, `isRightRegular_subsemigroup_singleton`,
    `isRegular_subsemigroup_singleton`.
  - Proposition 1 (`\label{prop:01}`, lines 159–182):
    `isRegular_singleton_mem_iff`, `isLeftRegular_iff_exists_singleton_of_isDownwardComplete`,
    `isRightRegular_iff_exists_singleton_of_isDownwardComplete`,
    `isRegular_iff_exists_singleton_of_isDownwardComplete`,
    `isRegular_iff_exists_singleton_of_isCancelMul`, `isRegular_iff_exists_singleton`.
  - Example 2 (lines 186–193): `freeSemigroup_isCancelMul`, `instFreeSemigroupIsCancelMul`,
    `freeSemigroupPowerOfSet`, `isRegular_freeSemigroupPowerOfSet`,
    `exists_not_singleton_isRegular_freeSemigroup_of_nontrivial`,
    `exists_not_singleton_isRegular_freeSemigroup_bool`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_11475

section Singletons

/-- If $u$ is left-regular in $S$, then the singleton $\{u\}$ is left-regular in
`PowerSemigroup S`. -/
@[to_additive isAddLeftRegular_addPowerSingleton
/-- If $u$ is add-left-regular in $S$, then the singleton $\{u\}$ is add-left-regular in
`AddPowerSemigroup S`. -/]
theorem isLeftRegular_powerSingleton {S : Type*} [Mul S] {u : S} (hu : IsLeftRegular u) :
    IsLeftRegular (PowerSemigroup.singleton u) := by
  intro X Y hXY
  have hsub : ∀ {A B : PowerSemigroup S},
      PowerSemigroup.singleton u * A ≤ PowerSemigroup.singleton u * B → A ≤ B := by
    intro A B hAB a haA
    have hmem : u * a ∈ PowerSemigroup.singleton u * B :=
      hAB (PowerSemigroup.mem_mul.mpr ⟨u, PowerSemigroup.mem_singleton_iff.mpr rfl, a, haA, rfl⟩)
    obtain ⟨u', hu', b, hbB, hub⟩ := PowerSemigroup.mem_mul.mp hmem
    rw [PowerSemigroup.mem_singleton_iff] at hu'
    subst hu'
    exact hu hub ▸ hbB
  exact le_antisymm (hsub hXY.le) (hsub hXY.symm.le)

/-- If $u$ is left-regular in $S$ and $\{u\}$ belongs to a `Subsemigroup` $P$ of
`PowerSemigroup S`, then $\{u\}$ is left-regular in $P$. -/
@[to_additive isAddLeftRegular_addSubsemigroup_singleton
/-- If $u$ is add-left-regular in $S$ and $\{u\}$ belongs to an `AddSubsemigroup` $P$ of
`AddPowerSemigroup S`, then $\{u\}$ is add-left-regular in $P$. -/]
theorem isLeftRegular_subsemigroup_singleton {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} {u : S} (hu : IsLeftRegular u)
    (huP : PowerSemigroup.singleton u ∈ P) :
    IsLeftRegular (⟨PowerSemigroup.singleton u, huP⟩ : P) :=
  fun _ _ hXY ↦ Subtype.ext (isLeftRegular_powerSingleton hu (congr_arg Subtype.val hXY))

/-- If $u$ is right-regular in $S$, then the singleton $\{u\}$ is right-regular in
`PowerSemigroup S`. -/
@[to_additive isAddRightRegular_addPowerSingleton
/-- If $u$ is add-right-regular in $S$, then the singleton $\{u\}$ is add-right-regular in
`AddPowerSemigroup S`. -/]
theorem isRightRegular_powerSingleton {S : Type*} [Mul S] {u : S} (hu : IsRightRegular u) :
    IsRightRegular (PowerSemigroup.singleton u) := by
  intro X Y hXY
  have hsub : ∀ {A B : PowerSemigroup S},
      A * PowerSemigroup.singleton u ≤ B * PowerSemigroup.singleton u → A ≤ B := by
    intro A B hAB a haA
    have hmem : a * u ∈ B * PowerSemigroup.singleton u :=
      hAB (PowerSemigroup.mem_mul.mpr ⟨a, haA, u, PowerSemigroup.mem_singleton_iff.mpr rfl, rfl⟩)
    obtain ⟨b, hbB, u', hu', hbu⟩ := PowerSemigroup.mem_mul.mp hmem
    rw [PowerSemigroup.mem_singleton_iff] at hu'
    subst hu'
    exact hu hbu ▸ hbB
  exact le_antisymm (hsub hXY.le) (hsub hXY.symm.le)

/-- If $u$ is right-regular in $S$ and $\{u\}$ belongs to a `Subsemigroup` $P$ of
`PowerSemigroup S`, then $\{u\}$ is right-regular in $P$. -/
@[to_additive isAddRightRegular_addSubsemigroup_singleton
/-- If $u$ is add-right-regular in $S$ and $\{u\}$ belongs to an `AddSubsemigroup` $P$ of
`AddPowerSemigroup S`, then $\{u\}$ is add-right-regular in $P$. -/]
theorem isRightRegular_subsemigroup_singleton {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} {u : S} (hu : IsRightRegular u)
    (huP : PowerSemigroup.singleton u ∈ P) :
    IsRightRegular (⟨PowerSemigroup.singleton u, huP⟩ : P) :=
  fun _ _ hXY ↦ Subtype.ext (isRightRegular_powerSingleton hu (congr_arg Subtype.val hXY))

/-- If $u$ is regular in $S$, then the singleton $\{u\}$ is regular in `PowerSemigroup S`. -/
@[to_additive isAddRegular_addPowerSingleton
/-- If $u$ is add-regular in $S$, then the singleton $\{u\}$ is add-regular in
`AddPowerSemigroup S`. -/]
theorem isRegular_powerSingleton {S : Type*} [Mul S] {u : S} (hu : IsRegular u) :
    IsRegular (PowerSemigroup.singleton u) :=
  ⟨isLeftRegular_powerSingleton hu.left, isRightRegular_powerSingleton hu.right⟩

/-- If $u$ is regular in $S$ and $\{u\}$ belongs to a `Subsemigroup` $P$ of
`PowerSemigroup S`, then $\{u\}$ is regular in $P$. -/
@[to_additive isAddRegular_addSubsemigroup_singleton
/-- If $u$ is add-regular in $S$ and $\{u\}$ belongs to an `AddSubsemigroup` $P$ of
`AddPowerSemigroup S`, then $\{u\}$ is add-regular in $P$. -/]
theorem isRegular_subsemigroup_singleton {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} {u : S} (hu : IsRegular u)
    (huP : PowerSemigroup.singleton u ∈ P) :
    IsRegular (⟨PowerSemigroup.singleton u, huP⟩ : P) :=
  ⟨isLeftRegular_subsemigroup_singleton hu.left huP,
   isRightRegular_subsemigroup_singleton hu.right huP⟩

/-- A singleton $\{u\}$ is left-regular in `PowerSemigroup S` if and only if $u$ is left-regular
in $S$. -/
@[to_additive isAddLeftRegular_addPowerSingleton_iff
/-- A singleton $\{u\}$ is add-left-regular in `AddPowerSemigroup S` if and only if $u$ is
add-left-regular in $S$. -/]
theorem isLeftRegular_powerSingleton_iff {S : Type*} [Mul S] {u : S} :
    IsLeftRegular (PowerSemigroup.singleton u) ↔ IsLeftRegular u := by
  refine ⟨fun h x y hxy ↦ ?_, isLeftRegular_powerSingleton⟩
  have heq :
      PowerSemigroup.singleton u * PowerSemigroup.singleton x =
        PowerSemigroup.singleton u * PowerSemigroup.singleton y := by
    rw [PowerSemigroup.singleton_mul_singleton, PowerSemigroup.singleton_mul_singleton]
    exact congr_arg PowerSemigroup.singleton hxy
  exact PowerSemigroup.singleton_inj.mp (h heq)

/-- A singleton $\{u\}$ is right-regular in `PowerSemigroup S` if and only if $u$ is right-regular
in $S$. -/
@[to_additive isAddRightRegular_addPowerSingleton_iff
/-- A singleton $\{u\}$ is add-right-regular in `AddPowerSemigroup S` if and only if $u$ is
add-right-regular in $S$. -/]
theorem isRightRegular_powerSingleton_iff {S : Type*} [Mul S] {u : S} :
    IsRightRegular (PowerSemigroup.singleton u) ↔ IsRightRegular u := by
  refine ⟨fun h x y hxy ↦ ?_, isRightRegular_powerSingleton⟩
  have heq :
      PowerSemigroup.singleton x * PowerSemigroup.singleton u =
        PowerSemigroup.singleton y * PowerSemigroup.singleton u := by
    rw [PowerSemigroup.singleton_mul_singleton, PowerSemigroup.singleton_mul_singleton]
    exact congr_arg PowerSemigroup.singleton hxy
  exact PowerSemigroup.singleton_inj.mp (h heq)

/-- A singleton $\{u\}$ is regular in `PowerSemigroup S` if and only if $u$ is regular in $S$. -/
@[to_additive isAddRegular_addPowerSingleton_iff
/-- A singleton $\{u\}$ is add-regular in `AddPowerSemigroup S` if and only if $u$ is add-regular
in $S$. -/]
theorem isRegular_powerSingleton_iff {S : Type*} [Mul S] {u : S} :
    IsRegular (PowerSemigroup.singleton u) ↔ IsRegular u := by
  simp only [isRegular_iff, isLeftRegular_powerSingleton_iff, isRightRegular_powerSingleton_iff]

end Singletons

section CommutativeCharacterization

/-- In a downward complete `Subsemigroup` $P$ of `PowerSemigroup S`, a singleton $\{u\}$ is
left-regular in $P$ if and only if $u$ is left-regular in $S$. -/
@[to_additive
/-- In a downward complete `AddSubsemigroup` $P$ of `AddPowerSemigroup S`, a singleton $\{u\}$ is
add-left-regular in $P$ if and only if $u$ is add-left-regular in $S$. -/]
theorem isLeftRegular_singleton_mem_iff {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (u : S) :
    IsLeftRegular (⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ : P) ↔ IsLeftRegular u := by
  refine ⟨fun h x y hxy ↦ ?_, fun hu ↦ isLeftRegular_subsemigroup_singleton hu _⟩
  have heq :
      (⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ : P) *
          ⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ =
        ⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ *
          ⟨PowerSemigroup.singleton y, hP.singleton_mem y⟩ := by
    apply Subtype.ext
    change PowerSemigroup.singleton u * PowerSemigroup.singleton x =
      PowerSemigroup.singleton u * PowerSemigroup.singleton y
    rw [PowerSemigroup.singleton_mul_singleton, PowerSemigroup.singleton_mul_singleton]
    exact congr_arg PowerSemigroup.singleton hxy
  exact PowerSemigroup.singleton_inj.mp (congr_arg Subtype.val (h heq))

/-- In a downward complete `Subsemigroup` $P$ of `PowerSemigroup S`, a singleton $\{u\}$ is
right-regular in $P$ if and only if $u$ is right-regular in $S$. -/
@[to_additive
/-- In a downward complete `AddSubsemigroup` $P$ of `AddPowerSemigroup S`, a singleton $\{u\}$ is
add-right-regular in $P$ if and only if $u$ is add-right-regular in $S$. -/]
theorem isRightRegular_singleton_mem_iff {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (u : S) :
    IsRightRegular (⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ : P) ↔
      IsRightRegular u := by
  refine ⟨fun h x y hxy ↦ ?_, fun hu ↦ isRightRegular_subsemigroup_singleton hu _⟩
  have heq :
      (⟨PowerSemigroup.singleton x, hP.singleton_mem x⟩ : P) *
          ⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ =
        ⟨PowerSemigroup.singleton y, hP.singleton_mem y⟩ *
          ⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ := by
    apply Subtype.ext
    change PowerSemigroup.singleton x * PowerSemigroup.singleton u =
      PowerSemigroup.singleton y * PowerSemigroup.singleton u
    rw [PowerSemigroup.singleton_mul_singleton, PowerSemigroup.singleton_mul_singleton]
    exact congr_arg PowerSemigroup.singleton hxy
  exact PowerSemigroup.singleton_inj.mp (congr_arg Subtype.val (h heq))

/-- In a downward complete `Subsemigroup` $P$ of `PowerSemigroup S`, a singleton $\{u\}$ is
regular in $P$ if and only if $u$ is regular in $S$. -/
@[to_additive
/-- In a downward complete `AddSubsemigroup` $P$ of `AddPowerSemigroup S`, a singleton $\{u\}$ is
add-regular in $P$ if and only if $u$ is add-regular in $S$. -/]
theorem isRegular_singleton_mem_iff {S : Type*} [Mul S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (u : S) :
    IsRegular (⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ : P) ↔ IsRegular u :=
  ⟨fun h ↦ ⟨(isLeftRegular_singleton_mem_iff hP u).mp h.left,
      (isRightRegular_singleton_mem_iff hP u).mp h.right⟩,
    fun h ↦ ⟨(isLeftRegular_singleton_mem_iff hP u).mpr h.left,
      (isRightRegular_singleton_mem_iff hP u).mpr h.right⟩⟩

@[to_additive exists_pair_ne_mem_of_forall_ne_addSingleton]
private lemma exists_pair_ne_mem_of_forall_ne_singleton {S : Type*} (A : PowerSemigroup S)
    (hA : ∀ u : S, A ≠ PowerSemigroup.singleton u) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b := by
  obtain ⟨a, haA⟩ := A.coe_nonempty
  by_contra h
  push Not at h
  apply hA a
  ext x
  exact ⟨fun hxA ↦ PowerSemigroup.mem_singleton_iff.mpr (h x hxA a haA),
    fun hxa ↦ PowerSemigroup.mem_singleton_iff.mp hxa ▸ haA⟩

@[to_additive]
private lemma not_isLeftRegular_of_exists_pair_ne {S : Type*} [CommSemigroup S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (A : P)
    (hpair : ∃ a ∈ (A : PowerSemigroup S), ∃ b ∈ (A : PowerSemigroup S), a ≠ b) :
    ¬ IsLeftRegular A := by
  intro hreg
  by_cases hcase :
      ∃ a ∈ (A : PowerSemigroup S), ∃ b ∈ (A : PowerSemigroup S), a ≠ b ∧ a * a = a * b
  · obtain ⟨a, haA, b, hbA, hab, haab⟩ := hcase
    let B₀ : PowerSemigroup S :=
      ⟨((A : PowerSemigroup S) : Set S) \ {a},
        ⟨b, hbA, fun h ↦ hab (Set.mem_singleton_iff.mp h).symm⟩⟩
    have hBA : B₀ ≤ (A : PowerSemigroup S) := fun _ hx ↦ hx.1
    have hBP : B₀ ∈ P := hP.mem_of_le A.2 hBA
    let B : P := ⟨B₀, hBP⟩
    have hne : A ≠ B := by
      intro hAB
      have hval : (A : PowerSemigroup S) = B₀ := congr_arg Subtype.val hAB
      have haB : a ∈ B₀ := hval ▸ haA
      exact haB.2 (Set.mem_singleton a)
    have hmul : A * A = A * B := by
      apply Subtype.ext
      apply le_antisymm
      · intro z hz
        obtain ⟨x, hxA, y, hyA, rfl⟩ := PowerSemigroup.mem_mul.mp hz
        by_cases hya : y = a
        · by_cases hxa : x = a
          · refine PowerSemigroup.mem_mul.mpr ⟨a, haA, b,
              ⟨hbA, fun h ↦ hab (Set.mem_singleton_iff.mp h).symm⟩, ?_⟩
            rw [hxa, hya, haab]
          · refine PowerSemigroup.mem_mul.mpr
              ⟨a, haA, x, ⟨hxA, fun h ↦ hxa (Set.mem_singleton_iff.mp h)⟩, ?_⟩
            rw [hya, mul_comm]
        · exact PowerSemigroup.mem_mul.mpr
            ⟨x, hxA, y, ⟨hyA, fun h ↦ hya (Set.mem_singleton_iff.mp h)⟩, rfl⟩
      · intro z hz
        obtain ⟨x, hxA, y, hyB, rfl⟩ := PowerSemigroup.mem_mul.mp hz
        exact PowerSemigroup.mem_mul.mpr ⟨x, hxA, y, hBA hyB, rfl⟩
    exact hne (hreg hmul)
  · obtain ⟨a, haA, b, hbA, hab⟩ := hpair
    have hbb_ne : b * b ≠ a * b := by
      intro hbb
      apply hcase
      exact ⟨b, hbA, a, haA, hab.symm, hbb.trans (mul_comm a b)⟩
    let A₀ : PowerSemigroup S := (A : PowerSemigroup S)
    let B₀ : PowerSemigroup S :=
      ⟨((A₀ * A₀ : PowerSemigroup S) : Set S) \ {a * b},
        ⟨b * b, PowerSemigroup.mem_mul.mpr ⟨b, hbA, b, hbA, rfl⟩,
          fun h ↦ hbb_ne (Set.mem_singleton_iff.mp h)⟩⟩
    have hBAA : B₀ ≤ A₀ * A₀ := fun _ hx ↦ hx.1
    have hAAP : A₀ * A₀ ∈ P := P.mul_mem A.2 A.2
    have hBP : B₀ ∈ P := hP.mem_of_le hAAP hBAA
    let B : P := ⟨B₀, hBP⟩
    have hne : A * A ≠ B := by
      intro hAAB
      have hval : A₀ * A₀ = B₀ := congr_arg Subtype.val hAAB
      have habB : a * b ∈ B₀ := hval ▸ PowerSemigroup.mem_mul.mpr ⟨a, haA, b, hbA, rfl⟩
      exact habB.2 (Set.mem_singleton (a * b))
    have hmul : A * (A * A) = A * B := by
      apply Subtype.ext
      apply le_antisymm
      · intro z hz
        obtain ⟨x, hxA, w, hwAA, rfl⟩ := PowerSemigroup.mem_mul.mp hz
        obtain ⟨y, hyA, t, htA, rfl⟩ := PowerSemigroup.mem_mul.mp hwAA
        by_cases hyt : y * t = a * b
        · rw [hyt]
          by_cases hxa : x * a = a * b
          · refine PowerSemigroup.mem_mul.mpr ⟨a, haA, b * b,
              ⟨PowerSemigroup.mem_mul.mpr ⟨b, hbA, b, hbA, rfl⟩,
                fun h ↦ hbb_ne (Set.mem_singleton_iff.mp h)⟩, ?_⟩
            exact (mul_assoc a b b).symm.trans
              ((congr_arg (· * b) hxa.symm).trans (mul_assoc x a b))
          · refine PowerSemigroup.mem_mul.mpr ⟨b, hbA, x * a,
              ⟨PowerSemigroup.mem_mul.mpr ⟨x, hxA, a, haA, rfl⟩,
                fun h ↦ hxa (Set.mem_singleton_iff.mp h)⟩, ?_⟩
            rw [mul_comm b (x * a), mul_assoc]
        · exact PowerSemigroup.mem_mul.mpr ⟨x, hxA, y * t,
            ⟨PowerSemigroup.mem_mul.mpr ⟨y, hyA, t, htA, rfl⟩,
              fun h ↦ hyt (Set.mem_singleton_iff.mp h)⟩, rfl⟩
      · intro z hz
        obtain ⟨x, hxA, w, hwB, rfl⟩ := PowerSemigroup.mem_mul.mp hz
        exact PowerSemigroup.mem_mul.mpr ⟨x, hxA, w, hBAA hwB, rfl⟩
    exact hne (hreg hmul)

/-- In a downward complete `Subsemigroup` $P$ of `PowerSemigroup S` over a commutative semigroup
$S$, an element $A \in P$ is left-regular if and only if $A = \{u\}$ for some left-regular
$u \in S$. -/
@[to_additive isAddLeftRegular_iff_exists_singleton_of_isAddDownwardComplete
/-- In a downward complete `AddSubsemigroup` $P$ of `AddPowerSemigroup S` over a commutative
additive semigroup $S$, an element $A \in P$ is add-left-regular if and only if $A = \{u\}$ for
some add-left-regular $u \in S$. -/]
theorem isLeftRegular_iff_exists_singleton_of_isDownwardComplete {S : Type*} [CommSemigroup S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (A : P) :
    IsLeftRegular A ↔
      ∃ u : S, IsLeftRegular u ∧ (A : PowerSemigroup S) = PowerSemigroup.singleton u := by
  constructor
  · intro hA
    by_contra hnot
    push Not at hnot
    have hne : ∀ u : S, (A : PowerSemigroup S) ≠ PowerSemigroup.singleton u := by
      intro u hu
      apply hnot u _ hu
      have hsing :
          (⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ : P) = A := Subtype.ext hu.symm
      rw [← isLeftRegular_singleton_mem_iff hP u, hsing]
      exact hA
    exact not_isLeftRegular_of_exists_pair_ne hP A
      (exists_pair_ne_mem_of_forall_ne_singleton (A : PowerSemigroup S) hne) hA
  · rintro ⟨u, hu, huA⟩
    have hsing :
        (⟨PowerSemigroup.singleton u, hP.singleton_mem u⟩ : P) = A := Subtype.ext huA.symm
    rw [← hsing, isLeftRegular_singleton_mem_iff hP u]
    exact hu

/-- In a downward complete `Subsemigroup` $P$ of `PowerSemigroup S` over a commutative semigroup
$S$, an element $A \in P$ is right-regular if and only if $A = \{u\}$ for some right-regular
$u \in S$. -/
@[to_additive isAddRightRegular_iff_exists_singleton_of_isAddDownwardComplete
/-- In a downward complete `AddSubsemigroup` $P$ of `AddPowerSemigroup S` over a commutative
additive semigroup $S$, an element $A \in P$ is add-right-regular if and only if $A = \{u\}$ for
some add-right-regular $u \in S$. -/]
theorem isRightRegular_iff_exists_singleton_of_isDownwardComplete {S : Type*} [CommSemigroup S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (A : P) :
    IsRightRegular A ↔
      ∃ u : S, IsRightRegular u ∧ (A : PowerSemigroup S) = PowerSemigroup.singleton u := by
  simp only [isRightRegular_iff_isRegular, ← isLeftRegular_iff_isRegular]
  exact isLeftRegular_iff_exists_singleton_of_isDownwardComplete hP A

/-- In a downward complete `Subsemigroup` $P$ of `PowerSemigroup S` over a commutative semigroup
$S$, an element $A \in P$ is regular if and only if $A = \{u\}$ for some regular $u \in S$. -/
@[to_additive isAddRegular_iff_exists_singleton_of_isAddDownwardComplete
/-- In a downward complete `AddSubsemigroup` $P$ of `AddPowerSemigroup S` over a commutative
additive semigroup $S$, an element $A \in P$ is add-regular if and only if $A = \{u\}$ for some
add-regular $u \in S$. -/]
theorem isRegular_iff_exists_singleton_of_isDownwardComplete {S : Type*} [CommSemigroup S]
    {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (A : P) :
    IsRegular A ↔
      ∃ u : S, IsRegular u ∧ (A : PowerSemigroup S) = PowerSemigroup.singleton u := by
  simp only [← isLeftRegular_iff_isRegular]
  exact isLeftRegular_iff_exists_singleton_of_isDownwardComplete hP A

/-- In a downward complete `Subsemigroup` $P$ of `PowerSemigroup S` over a cancellative
commutative semigroup $S$, an element $A \in P$ is regular if and only if it is a singleton
$\{u\}$. -/
@[to_additive
/-- In a downward complete `AddSubsemigroup` $P$ of `AddPowerSemigroup S` over a cancellative
commutative additive semigroup $S$, an element $A \in P$ is add-regular if and only if it is a
singleton $\{u\}$. -/]
theorem isRegular_iff_exists_singleton_of_isCancelMul {S : Type*} [CommSemigroup S]
    [IsCancelMul S] {P : Subsemigroup (PowerSemigroup S)} (hP : IsDownwardComplete P) (A : P) :
    IsRegular A ↔ ∃ u : S, (A : PowerSemigroup S) = PowerSemigroup.singleton u := by
  simp [isRegular_iff_exists_singleton_of_isDownwardComplete hP, IsRegular.all]

/-- In `PowerSemigroup S` over a commutative semigroup $S$, an element $A$ is regular if and only
if $A = \{u\}$ for some regular element $u \in S$. -/
@[to_additive
/-- In `AddPowerSemigroup S` over a commutative additive semigroup $S$, an element $A$ is
add-regular if and only if $A = \{u\}$ for some add-regular element $u \in S$. -/]
theorem isRegular_iff_exists_singleton {S : Type*} [CommSemigroup S] (A : PowerSemigroup S) :
    IsRegular A ↔ ∃ u : S, IsRegular u ∧ A = PowerSemigroup.singleton u := by
  have htop :
      IsRegular (⟨A, Subsemigroup.mem_top A⟩ : (⊤ : Subsemigroup (PowerSemigroup S))) ↔
        IsRegular A := by
    constructor
    · intro h
      refine ⟨fun X Y hXY ↦ ?_, fun X Y hXY ↦ ?_⟩
      · have heq :
            (⟨A, Subsemigroup.mem_top A⟩ : (⊤ : Subsemigroup (PowerSemigroup S))) *
                ⟨X, Subsemigroup.mem_top X⟩ =
              ⟨A, Subsemigroup.mem_top A⟩ * ⟨Y, Subsemigroup.mem_top Y⟩ :=
          Subtype.ext hXY
        exact congr_arg Subtype.val (h.left heq)
      · have heq :
            (⟨X, Subsemigroup.mem_top X⟩ : (⊤ : Subsemigroup (PowerSemigroup S))) *
                ⟨A, Subsemigroup.mem_top A⟩ =
              ⟨Y, Subsemigroup.mem_top Y⟩ * ⟨A, Subsemigroup.mem_top A⟩ :=
          Subtype.ext hXY
        exact congr_arg Subtype.val (h.right heq)
    · intro h
      exact ⟨fun _ _ hXY ↦ Subtype.ext (h.left (congr_arg Subtype.val hXY)),
        fun _ _ hXY ↦ Subtype.ext (h.right (congr_arg Subtype.val hXY))⟩
  exact htop.symm.trans
    (isRegular_iff_exists_singleton_of_isDownwardComplete isDownwardComplete_top
      ⟨A, Subsemigroup.mem_top A⟩)

end CommutativeCharacterization

section FreeSemigroupCounterexample

/-- The free semigroup over any alphabet $V$ is cancellative. -/
@[to_additive
/-- The free additive semigroup over any alphabet $V$ is additively cancellative. -/]
theorem freeSemigroup_isCancelMul {V : Type*} : IsCancelMul (FreeSemigroup V) :=
  FreeSemigroup.toFreeMonoid_injective.isCancelMul
    FreeSemigroup.toFreeMonoid (map_mul FreeSemigroup.toFreeMonoid)

/-- Scoped cancellativity instance on `FreeSemigroup V`. -/
@[to_additive
/-- Scoped additive cancellativity instance on `FreeAddSemigroup V`. -/]
scoped instance instFreeSemigroupIsCancelMul {V : Type*} : IsCancelMul (FreeSemigroup V) :=
  freeSemigroup_isCancelMul

/-- Embedding a non-empty subset $X \subseteq V$ as the subset
$\{ \mathrm{of}\; x \mid x \in X \}$ in `PowerSemigroup (FreeSemigroup V)`. -/
@[to_additive
/-- Embedding a non-empty subset $X \subseteq V$ as the subset
$\{ \mathrm{of}\; x \mid x \in X \}$ in `AddPowerSemigroup (FreeAddSemigroup V)`. -/]
def freeSemigroupPowerOfSet {V : Type*} (X : PowerSemigroup V) :
    PowerSemigroup (FreeSemigroup V) :=
  ⟨FreeSemigroup.of '' (X : Set V), X.coe_nonempty.image _⟩

/-- Definitional unfolding of `freeSemigroupPowerOfSet`. -/
@[to_additive
/-- Definitional unfolding of `freeAddSemigroupPowerOfSet`. -/]
lemma freeSemigroupPowerOfSet_def {V : Type*} (X : PowerSemigroup V) :
    freeSemigroupPowerOfSet X = ⟨FreeSemigroup.of '' (X : Set V), X.coe_nonempty.image _⟩ := by
  rfl

/-- The underlying set of `freeSemigroupPowerOfSet X` is `FreeSemigroup.of '' (X : Set V)`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `freeAddSemigroupPowerOfSet X` is
`FreeAddSemigroup.of '' (X : Set V)`. -/]
lemma coe_freeSemigroupPowerOfSet {V : Type*} (X : PowerSemigroup V) :
    (freeSemigroupPowerOfSet X : Set (FreeSemigroup V)) = FreeSemigroup.of '' (X : Set V) := by
  rfl

/-- Membership in `freeSemigroupPowerOfSet X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `freeAddSemigroupPowerOfSet X`. -/]
lemma mem_freeSemigroupPowerOfSet {V : Type*} {X : PowerSemigroup V} {w : FreeSemigroup V} :
    w ∈ freeSemigroupPowerOfSet X ↔ ∃ x ∈ X, FreeSemigroup.of x = w := by
  exact Set.mem_image _ _ _

/-- Every non-empty subset of the generators $V$, embedded into `PowerSemigroup (FreeSemigroup V)`
via `freeSemigroupPowerOfSet`, is regular. -/
@[to_additive
/-- Every non-empty subset of the generators $V$, embedded into
`AddPowerSemigroup (FreeAddSemigroup V)` via `freeAddSemigroupPowerOfSet`, is add-regular. -/]
theorem isRegular_freeSemigroupPowerOfSet {V : Type*} (X : PowerSemigroup V) :
    IsRegular (freeSemigroupPowerOfSet X) := by
  refine ⟨fun Y₁ Y₂ hY ↦ ?_, fun Y₁ Y₂ hY ↦ ?_⟩
  · have hsub : ∀ {A B : PowerSemigroup (FreeSemigroup V)},
        freeSemigroupPowerOfSet X * A ≤ freeSemigroupPowerOfSet X * B → A ≤ B := by
      intro A B hAB y hyA
      obtain ⟨x, hxX⟩ := X.coe_nonempty
      have hmem : FreeSemigroup.of x * y ∈ freeSemigroupPowerOfSet X * B :=
        hAB (PowerSemigroup.mem_mul.mpr
          ⟨FreeSemigroup.of x, mem_freeSemigroupPowerOfSet.mpr ⟨x, hxX, rfl⟩, y, hyA, rfl⟩)
      obtain ⟨w, hw, y', hy'B, hwy'⟩ := PowerSemigroup.mem_mul.mp hmem
      obtain ⟨x', _, rfl⟩ := mem_freeSemigroupPowerOfSet.mp hw
      have hx : x' = x := by
        simpa [FreeSemigroup.head_mul, FreeSemigroup.of_head] using
          congr_arg FreeSemigroup.head hwy'
      subst hx
      exact mul_left_cancel hwy' ▸ hy'B
    exact le_antisymm (hsub hY.le) (hsub hY.symm.le)
  · have hsub : ∀ {A B : PowerSemigroup (FreeSemigroup V)},
        A * freeSemigroupPowerOfSet X ≤ B * freeSemigroupPowerOfSet X → A ≤ B := by
      intro A B hAB y hyA
      obtain ⟨x, hxX⟩ := X.coe_nonempty
      have hmem : y * FreeSemigroup.of x ∈ B * freeSemigroupPowerOfSet X :=
        hAB (PowerSemigroup.mem_mul.mpr
          ⟨y, hyA, FreeSemigroup.of x, mem_freeSemigroupPowerOfSet.mpr ⟨x, hxX, rfl⟩, rfl⟩)
      obtain ⟨y', hy'B, w, hw, hy'w⟩ := PowerSemigroup.mem_mul.mp hmem
      obtain ⟨x', _, rfl⟩ := mem_freeSemigroupPowerOfSet.mp hw
      have htail : y'.tail ++ [x'] = y.tail ++ [x] := by
        simpa [FreeSemigroup.tail_mul, FreeSemigroup.of_head, FreeSemigroup.of_tail] using
          congr_arg FreeSemigroup.tail hy'w
      have hlast :
          (y'.tail ++ [x']).getLast
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) =
            (y.tail ++ [x]).getLast
              (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) := by
        simp only [htail]
      have hx : x' = x := by simpa [List.getLast_append_singleton] using hlast
      subst hx
      exact mul_right_cancel hy'w ▸ hy'B
    exact le_antisymm (hsub hY.le) (hsub hY.symm.le)

/-- Over any nontrivial alphabet $V$, `PowerSemigroup (FreeSemigroup V)` admits a regular element
that is not a singleton. -/
@[to_additive
/-- Over any nontrivial alphabet $V$, `AddPowerSemigroup (FreeAddSemigroup V)` admits an
add-regular element that is not a singleton. -/]
theorem exists_not_singleton_isRegular_freeSemigroup_of_nontrivial {V : Type*} [Nontrivial V] :
    ∃ A : PowerSemigroup (FreeSemigroup V),
      IsRegular A ∧ ∀ w : FreeSemigroup V, A ≠ PowerSemigroup.singleton w := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  refine ⟨freeSemigroupPowerOfSet ⟨{a, b}, Set.insert_nonempty a _⟩,
    isRegular_freeSemigroupPowerOfSet _, fun w hw ↦ ?_⟩
  have ha : FreeSemigroup.of a ∈ PowerSemigroup.singleton w :=
    hw ▸ mem_freeSemigroupPowerOfSet.mpr ⟨a, Set.mem_insert a _, rfl⟩
  have hb : FreeSemigroup.of b ∈ PowerSemigroup.singleton w :=
    hw ▸ mem_freeSemigroupPowerOfSet.mpr
      ⟨b, Set.mem_insert_of_mem a (Set.mem_singleton b), rfl⟩
  have heq : FreeSemigroup.of a = FreeSemigroup.of b :=
    (PowerSemigroup.mem_singleton_iff.mp ha).trans (PowerSemigroup.mem_singleton_iff.mp hb).symm
  exact hab (by simpa [FreeSemigroup.of_head] using congr_arg FreeSemigroup.head heq)

/-- Concrete witness on `Bool`: `{FreeSemigroup.of true, FreeSemigroup.of false}` in
`PowerSemigroup (FreeSemigroup Bool)` is regular and is not a singleton. -/
theorem exists_not_singleton_isRegular_freeSemigroup_bool :
    ∃ A : PowerSemigroup (FreeSemigroup Bool),
      (A : Set (FreeSemigroup Bool)) = {FreeSemigroup.of true, FreeSemigroup.of false} ∧
        IsRegular A ∧ ∀ w : FreeSemigroup Bool, A ≠ PowerSemigroup.singleton w := by
  let X : PowerSemigroup Bool := ⟨{true, false}, Set.insert_nonempty true {false}⟩
  refine ⟨freeSemigroupPowerOfSet X, ?_, isRegular_freeSemigroupPowerOfSet X, fun w hw ↦ ?_⟩
  · rw [coe_freeSemigroupPowerOfSet]
    exact Set.image_pair FreeSemigroup.of true false
  · have htrue : FreeSemigroup.of true ∈ PowerSemigroup.singleton w :=
      hw ▸ mem_freeSemigroupPowerOfSet.mpr ⟨true, Set.mem_insert true {false}, rfl⟩
    have hfalse : FreeSemigroup.of false ∈ PowerSemigroup.singleton w :=
      hw ▸ mem_freeSemigroupPowerOfSet.mpr
        ⟨false, Set.mem_insert_of_mem true (Set.mem_singleton false), rfl⟩
    have heq : FreeSemigroup.of true = FreeSemigroup.of false :=
      (PowerSemigroup.mem_singleton_iff.mp htrue).trans
        (PowerSemigroup.mem_singleton_iff.mp hfalse).symm
    have hbf : true = false := by
      simpa [FreeSemigroup.of_head] using congr_arg FreeSemigroup.head heq
    exact Bool.noConfusion hbf

end FreeSemigroupCounterexample

section NatSanityChecks

/-- Non-cancellative commutative sanity check on $(\mathbb{N}, \cdot)$: $0$ is not regular,
$\{0\}$ is not regular in `PowerSemigroup ℕ`, $\{2\}$ is regular in `PowerSemigroup ℕ`, and
$\{1, 2\}$ is not regular in `PowerSemigroup ℕ`. -/
theorem nat_regular_examples :
    ¬ IsRegular (0 : ℕ) ∧
      ¬ IsRegular (PowerSemigroup.singleton (0 : ℕ)) ∧
      IsRegular (PowerSemigroup.singleton (2 : ℕ)) ∧
      ∃ A : PowerSemigroup ℕ, (A : Set ℕ) = {1, 2} ∧ ¬ IsRegular A := by
  have h0 : ¬ IsRegular (0 : ℕ) :=
    fun h ↦ Nat.zero_ne_one (h.left (show (0 : ℕ) * 0 = 0 * 1 from rfl))
  have hs0 : ¬ IsRegular (PowerSemigroup.singleton (0 : ℕ)) :=
    fun h ↦ h0 (isRegular_powerSingleton_iff.mp h)
  have h2 : IsRegular (2 : ℕ) :=
    (Commute.isRegular_iff fun _ ↦ Commute.all _ _).mpr fun a b hab ↦
      Nat.mul_left_cancel (Nat.succ_pos 1) hab
  have hs2 : IsRegular (PowerSemigroup.singleton (2 : ℕ)) := isRegular_powerSingleton h2
  have h12 : ∃ A : PowerSemigroup ℕ, (A : Set ℕ) = {1, 2} ∧ ¬ IsRegular A := by
    let A : PowerSemigroup ℕ := ⟨{1, 2}, Set.insert_nonempty 1 {2}⟩
    refine ⟨A, rfl, fun h ↦ ?_⟩
    obtain ⟨u, _, hu⟩ := (isRegular_iff_exists_singleton A).mp h
    have h1 : (1 : ℕ) ∈ PowerSemigroup.singleton u := by
      rw [← hu]
      exact Set.mem_insert 1 {2}
    have h2' : (2 : ℕ) ∈ PowerSemigroup.singleton u := by
      rw [← hu]
      exact Set.mem_insert_of_mem 1 (Set.mem_singleton 2)
    rw [PowerSemigroup.mem_singleton_iff] at h1 h2'
    omega
  exact ⟨h0, hs0, hs2, h12⟩

end NatSanityChecks

end Papers.arxiv_2402_11475
