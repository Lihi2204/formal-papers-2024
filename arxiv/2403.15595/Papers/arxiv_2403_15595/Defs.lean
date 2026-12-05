module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Connected.BoundaryBumping
public import PaperLib.Topology.Dimension.InductiveDimension
public import PaperLib.Topology.Hyperspace.FiniteSubset

/-!
# Connectivity Degrees, Hyperspaces of Non-Cut Sets, and Continuum Predicates

Foundational definitions and basic membership/unfolding API for `arXiv:2403.15595v1`
(Mauricio Chacón-Tirado and César Piceno, "Connectivity degrees of complements of closed sets
in continua").

## Main declarations

- **Hyperspaces**: `meagerCompacts` ($M(X)$), `compactsLeComponents` ($C_n(X)$),
  `subcontinuaHyperspace` ($C(X)$), `zeroDimCompacts` ($D_0(X)$), `finiteSubsetsHyperspace`
  ($F_n(X)$), `singletonsHyperspace` ($F_1(X)$), `homeomorphSingletonsHyperspace`, and basic
  inclusions `subcontinuaHyperspace_eq_compactsLeComponents_one`,
  `finiteSubsetsHyperspace_subset_compactsLeComponents`.
- **Connectivity degrees**: `IsDegQ1`–`IsDegQ7`, `IsDegQo`, and `isDegQ5_iff_fin`.
- **Non-$n$-cut hyperspaces & $CC_{2^X}$**: `NonCutFamily`, `nonCutHyperspace`,
  `ccHyperspace`, `nwcHyperspace`, `nbHyperspace`, `nboHyperspace`, `nbStarHyperspace`,
  `shoreHyperspace`, `nscHyperspace`, `ncHyperspace`, `ccClosedHyperspace`.
- **Continuum predicates**: `IsAposyndeticAtWith`, `IsAposyndeticWith`, `IsAposyndeticAt`,
  `IsAposyndetic`, `IsMutuallyAposyndetic`, `IsSemiLocallyConnectedAt`, `IsLocallyConnectedAt`,
  `IsDecomposableSpace`, `IsIndecomposableSpace`, `IsIrreducibleAbout`,
  `IsIrreducibleBetween`, `IsIrreducibleContinuum`, `IsContinuumwiseConnected`, and
  `IsP1Point`–`IsP5Point`.

## Source correspondence

- `arXiv:2403.15595v1`: `\label{definitions}`,
  hyperspaces `I.`–`VIII.`,
  and Section `\label{xhn(x)}` continuum predicates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

/-! ### Part 1: Hyperspaces Inside `NonemptyCompacts X` -/

section HyperspaceDefs
variable (X : Type*) [TopologicalSpace X]

/-- The hyperspace $M(X)$ of nonempty compact subsets of $X$ with empty interior. -/
def meagerCompacts : Set (NonemptyCompacts X) := {A | interior (A : Set X) = ∅}

lemma meagerCompacts_def :
    meagerCompacts X = {A : NonemptyCompacts X | interior (A : Set X) = ∅} := by rfl

/-- The $n$-fold hyperspace $C_n(X)$ of nonempty compacts with at most $n$ components. -/
def compactsLeComponents (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | ENat.card (ConnectedComponents (A : Set X)) ≤ n}

lemma compactsLeComponents_def (n : ℕ) : compactsLeComponents X n =
    {A : NonemptyCompacts X | ENat.card (ConnectedComponents (A : Set X)) ≤ n} := by rfl

/-- The hyperspace $C(X)$ of subcontinua (nonempty compact connected subsets) of $X$. -/
def subcontinuaHyperspace : Set (NonemptyCompacts X) := {A | IsConnected (A : Set X)}

lemma subcontinuaHyperspace_def :
    subcontinuaHyperspace X = {A : NonemptyCompacts X | IsConnected (A : Set X)} := by rfl

/-- The hyperspace $D_0(X)$ of nonempty zero-dimensional compact subsets of $X$. -/
def zeroDimCompacts : Set (NonemptyCompacts X) :=
  {A | HasSmallInductiveDimensionLE (A : Set X) 0}

lemma zeroDimCompacts_def :
    zeroDimCompacts X = {A : NonemptyCompacts X | HasSmallInductiveDimensionLE (A : Set X) 0} := by
  rfl

/-- The $n$-th symmetric product $F_n(X)$ of nonempty finite subsets of $X$ of size at most $n$. -/
def finiteSubsetsHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | (A : Set X).Finite ∧ (A : Set X).ncard ≤ n}

lemma finiteSubsetsHyperspace_def (n : ℕ) : finiteSubsetsHyperspace X n =
    {A : NonemptyCompacts X | (A : Set X).Finite ∧ (A : Set X).ncard ≤ n} := by rfl

/-- The hyperspace $F_1(X)$ of singletons inside `NonemptyCompacts X`. -/
def singletonsHyperspace : Set (NonemptyCompacts X) := finiteSubsetsHyperspace X 1

lemma singletonsHyperspace_def : singletonsHyperspace X = finiteSubsetsHyperspace X 1 := by rfl
end HyperspaceDefs

section HyperspaceAPI
variable {X : Type*} [TopologicalSpace X] {m n : ℕ}

@[simp, grind =] lemma mem_meagerCompacts_iff {A : NonemptyCompacts X} :
    A ∈ meagerCompacts X ↔ interior (A : Set X) = ∅ := by
  rw [meagerCompacts_def]; rfl

@[simp, grind =] lemma mem_compactsLeComponents_iff {A : NonemptyCompacts X} :
    A ∈ compactsLeComponents X n ↔ ENat.card (ConnectedComponents (A : Set X)) ≤ n := by
  rw [compactsLeComponents_def]; rfl

@[simp, grind =] lemma mem_subcontinuaHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ subcontinuaHyperspace X ↔ IsConnected (A : Set X) := by
  rw [subcontinuaHyperspace_def]; rfl

@[simp, grind =] lemma mem_zeroDimCompacts_iff {A : NonemptyCompacts X} :
    A ∈ zeroDimCompacts X ↔ HasSmallInductiveDimensionLE (A : Set X) 0 := by
  rw [zeroDimCompacts_def]; rfl

@[simp, grind =] lemma mem_finiteSubsetsHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ finiteSubsetsHyperspace X n ↔ (A : Set X).Finite ∧ (A : Set X).ncard ≤ n := by
  rw [finiteSubsetsHyperspace_def]; rfl

/-- The hyperspace $C_n(X)$ is monotone in $n$. -/
lemma compactsLeComponents_mono (hmn : m ≤ n) :
    compactsLeComponents X m ⊆ compactsLeComponents X n :=
  fun _ hA ↦ (mem_compactsLeComponents_iff.mp hA).trans (Nat.cast_le.mpr hmn)

/-- No nonempty compact set has $0$ connected components, so $C_0(X) = \emptyset$. -/
@[simp, grind =] lemma compactsLeComponents_zero : compactsLeComponents X 0 = ∅ := by
  ext A; simp only [mem_compactsLeComponents_iff, Nat.cast_zero, nonpos_iff_eq_zero,
    mem_empty_iff_false, iff_false]
  exact ((ENat.card_pos_iff_nonempty _).mpr
    (ConnectedComponents.nonempty_iff_nonempty.mpr A.nonempty.to_subtype)).ne'

/-- Membership in `subcontinuaHyperspace X` is equivalent to `IsContinuum` on the carrier. -/
lemma mem_subcontinuaHyperspace_iff_isContinuum {A : NonemptyCompacts X} :
    A ∈ subcontinuaHyperspace X ↔ IsContinuum (A : Set X) :=
  ⟨fun h ↦ ⟨A.nonempty, A.isCompact, mem_subcontinuaHyperspace_iff.mp h⟩,
    fun h ↦ mem_subcontinuaHyperspace_iff.mpr h.isConnected⟩

/-- The hyperspace of subcontinua $C(X)$ coincides with $C_1(X)$. -/
theorem subcontinuaHyperspace_eq_compactsLeComponents_one :
    subcontinuaHyperspace X = compactsLeComponents X 1 := by
  ext A; rw [mem_subcontinuaHyperspace_iff, mem_compactsLeComponents_iff, Nat.cast_one,
    enatCard_connectedComponents_le_one_iff_isPreconnected]
  exact ⟨fun h ↦ h.isPreconnected, fun h ↦ ⟨A.nonempty, h⟩⟩

/-- Membership in `zeroDimCompacts X` is equivalent to `ZeroDimensionalSpace` on the carrier. -/
lemma mem_zeroDimCompacts_iff_zeroDimensionalSpace {A : NonemptyCompacts X} :
    A ∈ zeroDimCompacts X ↔ ZeroDimensionalSpace (A : Set X) := by
  rw [mem_zeroDimCompacts_iff, zeroDimensionalSpace_def']

/-- Membership in `zeroDimCompacts X` is equivalent to `smallInductiveDimension = 0`. -/
lemma mem_zeroDimCompacts_iff_smallInductiveDimension_eq_zero {A : NonemptyCompacts X} :
    A ∈ zeroDimCompacts X ↔ smallInductiveDimension (A : Set X) = 0 := by
  have : Nonempty (A : Set X) := A.nonempty.to_subtype
  rw [mem_zeroDimCompacts_iff]
  exact ⟨fun h ↦ smallInductiveDimension_eq 0 (zeroDimensionalSpace_def'.mpr h)
    (hasSmallInductiveDimensionLT_zero_iff.not.mpr (not_isEmpty_of_nonempty _)),
    fun h ↦ smallInductiveDimension_le_iff.mp h.le⟩

/-- In a Hausdorff space $X$, `zeroDimCompacts X` consists of totally disconnected compacts. -/
theorem mem_zeroDimCompacts_iff_totallyDisconnectedSpace [T2Space X] {A : NonemptyCompacts X} :
    A ∈ zeroDimCompacts X ↔ TotallyDisconnectedSpace (A : Set X) := by
  have : CompactSpace (A : Set X) := isCompact_iff_compactSpace.mp A.isCompact
  rw [mem_zeroDimCompacts_iff_zeroDimensionalSpace]
  exact zeroDimensionalSpace_iff_totallyDisconnectedSpace

/-- `finiteSubsetsHyperspace X n` coincides with `NonemptyCompacts.finiteStratum X n`. -/
lemma finiteSubsetsHyperspace_eq_finiteStratum :
    finiteSubsetsHyperspace X n = NonemptyCompacts.finiteStratum X n := by
  ext A; rw [mem_finiteSubsetsHyperspace_iff, NonemptyCompacts.mem_finiteStratum_iff]

/-- The hyperspace $F_n(X)$ is monotone in $n$. -/
lemma finiteSubsetsHyperspace_mono (hmn : m ≤ n) :
    finiteSubsetsHyperspace X m ⊆ finiteSubsetsHyperspace X n :=
  fun _ hA ↦ let h := mem_finiteSubsetsHyperspace_iff.mp hA
    mem_finiteSubsetsHyperspace_iff.mpr ⟨h.1, h.2.trans hmn⟩

/-- Every nonempty set has at least one element, so $F_0(X) = \emptyset$. -/
@[simp, grind =] lemma finiteSubsetsHyperspace_zero : finiteSubsetsHyperspace X 0 = ∅ := by
  ext A
  simp only [mem_finiteSubsetsHyperspace_iff, Nat.le_zero, mem_empty_iff_false, iff_false, not_and]
  exact fun hfin h0 ↦ ((Set.ncard_pos hfin).mpr A.nonempty).ne' h0

/-- Inclusion $F_n(X) \subseteq C_n(X)$ for every $n \in \mathbb{N}$. -/
theorem finiteSubsetsHyperspace_subset_compactsLeComponents :
    finiteSubsetsHyperspace X n ⊆ compactsLeComponents X n := fun A hA ↦ by
  obtain ⟨hfin, hcard⟩ := mem_finiteSubsetsHyperspace_iff.mp hA
  rw [mem_compactsLeComponents_iff]
  calc ENat.card (ConnectedComponents (A : Set X))
      ≤ ENat.card (A : Set X) := ENat.card_le_card_of_injective
        (Function.injective_surjInv ConnectedComponents.surjective_coe)
    _ = (A : Set X).encard := ENat.card_coe_set_eq _
    _ = ((A : Set X).ncard : ℕ∞) := hfin.cast_ncard_eq.symm
    _ ≤ n := Nat.cast_le.mpr hcard

@[simp, grind =] lemma mem_singletonsHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ singletonsHyperspace X ↔ ∃ x : X, A = {x} := by
  rw [singletonsHyperspace_def, mem_finiteSubsetsHyperspace_iff]
  refine ⟨fun ⟨hfin, hle⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ ⟨finite_singleton x, (ncard_singleton x).le⟩⟩
  obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (le_antisymm hle ((Set.ncard_pos hfin).mpr A.nonempty))
  exact ⟨x, SetLike.coe_injective hx⟩

/-- $F_1(X)$ equals the range of the singleton embedding into `NonemptyCompacts X`. -/
lemma singletonsHyperspace_eq_range_singleton :
    singletonsHyperspace X = Set.range (fun x : X ↦ ({x} : NonemptyCompacts X)) := by
  ext A; simp [eq_comm]

variable (X) in
/-- The singleton embedding induces a homeomorphism $X \simeq_t F_1(X)$. -/
noncomputable def homeomorphSingletonsHyperspace : X ≃ₜ singletonsHyperspace X :=
  (NonemptyCompacts.isEmbedding_singleton.toHomeomorph).trans
    (Homeomorph.setCongr singletonsHyperspace_eq_range_singleton.symm)

@[simp, grind =] lemma homeomorphSingletonsHyperspace_apply (x : X) :
    (homeomorphSingletonsHyperspace X x : NonemptyCompacts X) = {x} := by rfl

@[simp, grind =] lemma homeomorphSingletonsHyperspace_symm_singleton (x : X) :
    (homeomorphSingletonsHyperspace X).symm ⟨{x}, mem_singletonsHyperspace_iff.mpr ⟨x, rfl⟩⟩ = x :=
  (homeomorphSingletonsHyperspace X).symm_apply_apply x

lemma homeomorphSingletonsHyperspace_symm_apply
    (A : singletonsHyperspace X) (x : X) (hx : (A : NonemptyCompacts X) = {x}) :
    (homeomorphSingletonsHyperspace X).symm A = x := by
  have hA : A = ⟨{x}, mem_singletonsHyperspace_iff.mpr ⟨x, rfl⟩⟩ := Subtype.ext hx
  rw [hA, homeomorphSingletonsHyperspace_symm_singleton]
end HyperspaceAPI

/-! ### Part 2: Connectivity Degrees `IsDegQ1`–`IsDegQ7` and `IsDegQo` -/

section ConnectivityDegreeDefs
variable (Y : Type*) [TopologicalSpace Y] (n : ℕ)

/-- Degree $n$-$Q1$: some finite $B$ ($1 \le |B| \le n$) meets a continuum around every $x \in Y$
with $x$ in its interior. -/
def IsDegQ1 : Prop := ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  ∀ x : Y, ∃ D : Set Y, IsContinuum D ∧ x ∈ interior D ∧ (B ∩ D).Nonempty

lemma isDegQ1_def : IsDegQ1 Y n = (∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  ∀ x : Y, ∃ D : Set Y, IsContinuum D ∧ x ∈ interior D ∧ (B ∩ D).Nonempty) := by rfl

/-- Degree $n$-$Q2$: some finite $B$ ($1 \le |B| \le n$) meets a continuum containing every
$x \in Y$. -/
def IsDegQ2 : Prop := ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  ∀ x : Y, ∃ D : Set Y, IsContinuum D ∧ x ∈ D ∧ (B ∩ D).Nonempty

lemma isDegQ2_def : IsDegQ2 Y n = (∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  ∀ x : Y, ∃ D : Set Y, IsContinuum D ∧ x ∈ D ∧ (B ∩ D).Nonempty) := by rfl

/-- Degree $n$-$Q3$: $Y$ is nonempty and each $x \in Y$ lies in a finite $B$ ($|B| \le n$) joined
to every nonempty open $U$ by a continuum. -/
def IsDegQ3 : Prop := Nonempty Y ∧ ∀ x : Y, ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  x ∈ B ∧ ∀ U : Set Y, IsOpen U → U.Nonempty →
    ∃ D : Set Y, IsContinuum D ∧ (B ∩ D).Nonempty ∧ (D ∩ U).Nonempty

lemma isDegQ3_def : IsDegQ3 Y n = (Nonempty Y ∧ ∀ x : Y, ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧
  B.ncard ≤ n ∧ x ∈ B ∧ ∀ U : Set Y, IsOpen U → U.Nonempty →
    ∃ D : Set Y, IsContinuum D ∧ (B ∩ D).Nonempty ∧ (D ∩ U).Nonempty) := by rfl

/-- Degree $n$-$Qo$: some finite $B$ ($1 \le |B| \le n$) and every nonempty open $U$ both meet
the interior of some continuum $D \subseteq Y$. -/
def IsDegQo : Prop := ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  ∀ U : Set Y, IsOpen U → U.Nonempty →
    ∃ D : Set Y, IsContinuum D ∧ (B ∩ interior D).Nonempty ∧ (interior D ∩ U).Nonempty

lemma isDegQo_def : IsDegQo Y n = (∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  ∀ U : Set Y, IsOpen U → U.Nonempty →
    ∃ D : Set Y, IsContinuum D ∧ (B ∩ interior D).Nonempty ∧ (interior D ∩ U).Nonempty) := by rfl

/-- Degree $n$-$Q4$: some finite $B$ ($1 \le |B| \le n$) is joined to every nonempty open $U$ by a
continuum $D \subseteq Y$. -/
def IsDegQ4 : Prop := ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  ∀ U : Set Y, IsOpen U → U.Nonempty →
    ∃ D : Set Y, IsContinuum D ∧ (B ∩ D).Nonempty ∧ (D ∩ U).Nonempty

lemma isDegQ4_def : IsDegQ4 Y n = (∃ B : Set Y, B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧
  ∀ U : Set Y, IsOpen U → U.Nonempty →
    ∃ D : Set Y, IsContinuum D ∧ (B ∩ D).Nonempty ∧ (D ∩ U).Nonempty) := by rfl

/-- Degree $n$-$Q5$: $Y$ is nonempty and every finite family of nonempty open sets is met by a
nonempty compact $D$ with at most $n$ components. -/
def IsDegQ5 : Prop := Nonempty Y ∧ ∀ 𝒰 : Set (Set Y), 𝒰.Finite →
  (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧
    ENat.card (ConnectedComponents D) ≤ n ∧ ∀ U ∈ 𝒰, (D ∩ U).Nonempty

lemma isDegQ5_def : IsDegQ5 Y n = (Nonempty Y ∧ ∀ 𝒰 : Set (Set Y), 𝒰.Finite →
  (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧
    ENat.card (ConnectedComponents D) ≤ n ∧ ∀ U ∈ 𝒰, (D ∩ U).Nonempty) := by rfl

/-- Degree $n$-$Q6$: $Y$ is nonempty and every $n + 1$ nonempty open sets are met by a nonempty
compact $D$ with at most $n$ components. -/
def IsDegQ6 : Prop := Nonempty Y ∧ ∀ U : Fin (n + 1) → Set Y,
  (∀ i, IsOpen (U i) ∧ (U i).Nonempty) → ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧
    ENat.card (ConnectedComponents D) ≤ n ∧ ∀ i, (D ∩ U i).Nonempty

lemma isDegQ6_def : IsDegQ6 Y n = (Nonempty Y ∧ ∀ U : Fin (n + 1) → Set Y,
  (∀ i, IsOpen (U i) ∧ (U i).Nonempty) → ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧
    ENat.card (ConnectedComponents D) ≤ n ∧ ∀ i, (D ∩ U i).Nonempty) := by rfl

/-- Degree $n$-$Q7$: $Y$ is nonempty and has at most $n$ connected components. -/
def IsDegQ7 : Prop := Nonempty Y ∧ ENat.card (ConnectedComponents Y) ≤ n

lemma isDegQ7_def : IsDegQ7 Y n = (Nonempty Y ∧ ENat.card (ConnectedComponents Y) ≤ n) := by rfl
end ConnectivityDegreeDefs

section ConnectivityDegreeAPI
variable {Y : Type*} [TopologicalSpace Y] {n : ℕ}

@[simp, grind =] lemma isDegQ1_iff : IsDegQ1 Y n ↔ ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧
    B.ncard ≤ n ∧ ∀ x : Y, ∃ D : Set Y, IsContinuum D ∧ x ∈ interior D ∧ (B ∩ D).Nonempty := by
  rw [isDegQ1_def]

@[simp, grind =] lemma isDegQ2_iff : IsDegQ2 Y n ↔ ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧
    B.ncard ≤ n ∧ ∀ x : Y, ∃ D : Set Y, IsContinuum D ∧ x ∈ D ∧ (B ∩ D).Nonempty := by
  rw [isDegQ2_def]

@[simp, grind =] lemma isDegQ3_iff : IsDegQ3 Y n ↔ Nonempty Y ∧ ∀ x : Y, ∃ B : Set Y,
    B.Nonempty ∧ B.Finite ∧ B.ncard ≤ n ∧ x ∈ B ∧ ∀ U : Set Y, IsOpen U → U.Nonempty →
      ∃ D : Set Y, IsContinuum D ∧ (B ∩ D).Nonempty ∧ (D ∩ U).Nonempty := by
  rw [isDegQ3_def]

@[simp, grind =] lemma isDegQo_iff : IsDegQo Y n ↔ ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧
    B.ncard ≤ n ∧ ∀ U : Set Y, IsOpen U → U.Nonempty →
      ∃ D : Set Y, IsContinuum D ∧ (B ∩ interior D).Nonempty ∧ (interior D ∩ U).Nonempty := by
  rw [isDegQo_def]

@[simp, grind =] lemma isDegQ4_iff : IsDegQ4 Y n ↔ ∃ B : Set Y, B.Nonempty ∧ B.Finite ∧
    B.ncard ≤ n ∧ ∀ U : Set Y, IsOpen U → U.Nonempty →
      ∃ D : Set Y, IsContinuum D ∧ (B ∩ D).Nonempty ∧ (D ∩ U).Nonempty := by
  rw [isDegQ4_def]

@[simp, grind =] lemma isDegQ5_iff : IsDegQ5 Y n ↔ Nonempty Y ∧ ∀ 𝒰 : Set (Set Y), 𝒰.Finite →
    (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧
      ENat.card (ConnectedComponents D) ≤ n ∧ ∀ U ∈ 𝒰, (D ∩ U).Nonempty := by
  rw [isDegQ5_def]

@[simp, grind =] lemma isDegQ6_iff : IsDegQ6 Y n ↔ Nonempty Y ∧ ∀ U : Fin (n + 1) → Set Y,
    (∀ i, IsOpen (U i) ∧ (U i).Nonempty) → ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧
      ENat.card (ConnectedComponents D) ≤ n ∧ ∀ i, (D ∩ U i).Nonempty := by
  rw [isDegQ6_def]

@[simp, grind =] lemma isDegQ7_iff :
    IsDegQ7 Y n ↔ Nonempty Y ∧ ENat.card (ConnectedComponents Y) ≤ n := by
  rw [isDegQ7_def]

/-- `Fin`-indexed characterization of `IsDegQ5`. -/
theorem isDegQ5_iff_fin : IsDegQ5 Y n ↔ Nonempty Y ∧ ∀ {k : ℕ} (U : Fin k → Set Y),
    (∀ i, IsOpen (U i) ∧ (U i).Nonempty) → ∃ D : Set Y, D.Nonempty ∧ IsCompact D ∧
      ENat.card (ConnectedComponents D) ≤ n ∧ ∀ i, (D ∩ U i).Nonempty := by
  rw [isDegQ5_iff]
  refine and_congr_right fun _ ↦ ⟨fun h k U hU ↦ ?_, fun h 𝒰 h𝒰_fin h𝒰_open ↦ ?_⟩
  · obtain ⟨D, h1, h2, h3, h4⟩ := h (range U) (finite_range U) (by rintro _ ⟨i, rfl⟩; exact hU i)
    exact ⟨D, h1, h2, h3, fun i ↦ h4 (U i) (mem_range_self i)⟩
  · obtain ⟨k, f, -, rfl⟩ := h𝒰_fin.fin_param
    obtain ⟨D, h1, h2, h3, h4⟩ := h f fun i ↦ h𝒰_open (f i) (mem_range_self i)
    exact ⟨D, h1, h2, h3, by rintro _ ⟨i, rfl⟩; exact h4 i⟩
end ConnectivityDegreeAPI

/-! ### Part 3: Hyperspaces of Non-Cut Sets of Degree $n$ and $CC_{2^X}$ -/

section NonCutHyperspaceDefs
variable (X : Type*) [TopologicalSpace X]

/-- Enumeration of the eight non-cut hyperspace families $H_n(X)$. -/
inductive NonCutFamily : Type
  | cc | nwc | nb | nbo | nbStar | shore | nsc | nc
  deriving DecidableEq, Repr

/-- Hyperspace $CC_n(X)$: $A \in 2^X$ with $A = X$ or $X \setminus A$ being $n$-$Q1$. -/
def ccHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | (A : Set X) = univ ∨ IsDegQ1 ↥(A : Set X)ᶜ n}

lemma ccHyperspace_def (n : ℕ) : ccHyperspace X n =
    {A : NonemptyCompacts X | (A : Set X) = univ ∨ IsDegQ1 ↥(A : Set X)ᶜ n} := by rfl

/-- Hyperspace $NWC_n(X)$: $A \in 2^X$ with $A = X$ or $X \setminus A$ being $n$-$Q2$. -/
def nwcHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | (A : Set X) = univ ∨ IsDegQ2 ↥(A : Set X)ᶜ n}

lemma nwcHyperspace_def (n : ℕ) : nwcHyperspace X n =
    {A : NonemptyCompacts X | (A : Set X) = univ ∨ IsDegQ2 ↥(A : Set X)ᶜ n} := by rfl

/-- Hyperspace $NB_n(X)$: $A \in 2^X$ with $A = X$ or $X \setminus A$ being $n$-$Q3$. -/
def nbHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | (A : Set X) = univ ∨ IsDegQ3 ↥(A : Set X)ᶜ n}

lemma nbHyperspace_def (n : ℕ) : nbHyperspace X n =
    {A : NonemptyCompacts X | (A : Set X) = univ ∨ IsDegQ3 ↥(A : Set X)ᶜ n} := by rfl

/-- Hyperspace $NBO_n(X)$: $A \in 2^X$ with $A = X$ or $X \setminus A$ being $n$-$Qo$. -/
def nboHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | (A : Set X) = univ ∨ IsDegQo ↥(A : Set X)ᶜ n}

lemma nboHyperspace_def (n : ℕ) : nboHyperspace X n =
    {A : NonemptyCompacts X | (A : Set X) = univ ∨ IsDegQo ↥(A : Set X)ᶜ n} := by rfl

/-- Hyperspace $NB_n^*(X)$: $A \in 2^X$ with $A = X$ or $X \setminus A$ being $n$-$Q4$. -/
def nbStarHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | (A : Set X) = univ ∨ IsDegQ4 ↥(A : Set X)ᶜ n}

lemma nbStarHyperspace_def (n : ℕ) : nbStarHyperspace X n =
    {A : NonemptyCompacts X | (A : Set X) = univ ∨ IsDegQ4 ↥(A : Set X)ᶜ n} := by rfl

/-- Hyperspace $S_n(X)$: $A \in 2^X$ with $A = X$ or $X \setminus A$ being $n$-$Q5$. -/
def shoreHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | (A : Set X) = univ ∨ IsDegQ5 ↥(A : Set X)ᶜ n}

lemma shoreHyperspace_def (n : ℕ) : shoreHyperspace X n =
    {A : NonemptyCompacts X | (A : Set X) = univ ∨ IsDegQ5 ↥(A : Set X)ᶜ n} := by rfl

/-- Hyperspace $NSC_n(X)$: $A \in 2^X$ with $A = X$ or $X \setminus A$ being $n$-$Q6$. -/
def nscHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | (A : Set X) = univ ∨ IsDegQ6 ↥(A : Set X)ᶜ n}

lemma nscHyperspace_def (n : ℕ) : nscHyperspace X n =
    {A : NonemptyCompacts X | (A : Set X) = univ ∨ IsDegQ6 ↥(A : Set X)ᶜ n} := by rfl

/-- Hyperspace $NC_n(X)$: $A \in 2^X$ whose complement has at most $n$ connected components. -/
def ncHyperspace (n : ℕ) : Set (NonemptyCompacts X) :=
  {A | ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ n}

lemma ncHyperspace_def (n : ℕ) : ncHyperspace X n =
    {A : NonemptyCompacts X | ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ n} := by rfl

/-- Generic selector returning one of the eight hyperspaces $H_n(X)$ of non-$n$-cut sets. -/
def nonCutHyperspace (H : NonCutFamily) (n : ℕ) : Set (NonemptyCompacts X) :=
  match H with
  | .cc => ccHyperspace X n
  | .nwc => nwcHyperspace X n
  | .nb => nbHyperspace X n
  | .nbo => nboHyperspace X n
  | .nbStar => nbStarHyperspace X n
  | .shore => shoreHyperspace X n
  | .nsc => nscHyperspace X n
  | .nc => ncHyperspace X n

/-- Hyperspace $CC_{2^X}$ of sets colocally connected of degree closed. -/
def ccClosedHyperspace : Set (NonemptyCompacts X) :=
  {A | (A : Set X) = univ ∨ ∃ B : NonemptyCompacts X, Disjoint (B : Set X) (A : Set X) ∧
      ∀ y ∈ (A : Set X)ᶜ, ∃ D : Set X,
        IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ y ∈ interior D ∧ (D ∩ (B : Set X)).Nonempty}

lemma ccClosedHyperspace_def : ccClosedHyperspace X =
    {A : NonemptyCompacts X | (A : Set X) = univ ∨
      ∃ B : NonemptyCompacts X, Disjoint (B : Set X) (A : Set X) ∧
        ∀ y ∈ (A : Set X)ᶜ, ∃ D : Set X,
          IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ y ∈ interior D ∧ (D ∩ (B : Set X)).Nonempty} := by
  rfl
end NonCutHyperspaceDefs

section NonCutHyperspaceAPI
variable {X : Type*} [TopologicalSpace X] {n : ℕ}

@[simp, grind =] lemma mem_ccHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ ccHyperspace X n ↔ (A : Set X) = univ ∨ IsDegQ1 ↥(A : Set X)ᶜ n := by
  rw [ccHyperspace_def]; rfl

@[simp, grind =] lemma mem_nwcHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ nwcHyperspace X n ↔ (A : Set X) = univ ∨ IsDegQ2 ↥(A : Set X)ᶜ n := by
  rw [nwcHyperspace_def]; rfl

@[simp, grind =] lemma mem_nbHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ nbHyperspace X n ↔ (A : Set X) = univ ∨ IsDegQ3 ↥(A : Set X)ᶜ n := by
  rw [nbHyperspace_def]; rfl

@[simp, grind =] lemma mem_nboHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ nboHyperspace X n ↔ (A : Set X) = univ ∨ IsDegQo ↥(A : Set X)ᶜ n := by
  rw [nboHyperspace_def]; rfl

@[simp, grind =] lemma mem_nbStarHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ nbStarHyperspace X n ↔ (A : Set X) = univ ∨ IsDegQ4 ↥(A : Set X)ᶜ n := by
  rw [nbStarHyperspace_def]; rfl

@[simp, grind =] lemma mem_shoreHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ shoreHyperspace X n ↔ (A : Set X) = univ ∨ IsDegQ5 ↥(A : Set X)ᶜ n := by
  rw [shoreHyperspace_def]; rfl

@[simp, grind =] lemma mem_nscHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ nscHyperspace X n ↔ (A : Set X) = univ ∨ IsDegQ6 ↥(A : Set X)ᶜ n := by
  rw [nscHyperspace_def]; rfl

@[simp, grind =] lemma mem_ncHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ ncHyperspace X n ↔ ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) ≤ n := by
  rw [ncHyperspace_def]; rfl

@[simp] lemma nonCutHyperspace_cc : nonCutHyperspace X .cc n = ccHyperspace X n := by rfl
@[simp] lemma nonCutHyperspace_nwc : nonCutHyperspace X .nwc n = nwcHyperspace X n := by rfl
@[simp] lemma nonCutHyperspace_nb : nonCutHyperspace X .nb n = nbHyperspace X n := by rfl
@[simp] lemma nonCutHyperspace_nbo : nonCutHyperspace X .nbo n = nboHyperspace X n := by rfl
@[simp] lemma nonCutHyperspace_nbStar :
    nonCutHyperspace X .nbStar n = nbStarHyperspace X n := by rfl
@[simp] lemma nonCutHyperspace_shore : nonCutHyperspace X .shore n = shoreHyperspace X n := by rfl
@[simp] lemma nonCutHyperspace_nsc : nonCutHyperspace X .nsc n = nscHyperspace X n := by rfl
@[simp] lemma nonCutHyperspace_nc : nonCutHyperspace X .nc n = ncHyperspace X n := by rfl

@[simp, grind =] lemma mem_ccClosedHyperspace_iff {A : NonemptyCompacts X} :
    A ∈ ccClosedHyperspace X ↔ (A : Set X) = univ ∨
      ∃ B : NonemptyCompacts X, Disjoint (B : Set X) (A : Set X) ∧
        ∀ y ∈ (A : Set X)ᶜ, ∃ D : Set X,
          IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ y ∈ interior D ∧ (D ∩ (B : Set X)).Nonempty := by
  rw [ccClosedHyperspace_def]; rfl

/-- Reformulation of `ncHyperspace X n` matching $A = X$ or $X \setminus A$ is $n$-$Q7$. -/
theorem mem_ncHyperspace_iff_or_isDegQ7 {A : NonemptyCompacts X} :
    A ∈ ncHyperspace X n ↔ (A : Set X) = univ ∨ IsDegQ7 ↥(A : Set X)ᶜ n := by
  by_cases hA : (A : Set X) = univ
  · have : IsEmpty ↥(A : Set X)ᶜ := by rw [hA, compl_univ]; infer_instance
    have h0 : ENat.card (ConnectedComponents ↥(A : Set X)ᶜ) = 0 :=
      (ENat.card_eq_zero_iff_empty _).mpr (ConnectedComponents.isEmpty_iff_isEmpty.mpr ‹_›)
    simp [hA, h0]
  · have hne : Nonempty ↥(A : Set X)ᶜ := (nonempty_compl.mpr hA).to_subtype; simp [hA, hne]

section TopMembership
variable [CompactSpace X] [Nonempty X]
lemma top_mem_ccHyperspace : (⊤ : NonemptyCompacts X) ∈ ccHyperspace X n :=
  mem_ccHyperspace_iff.mpr (Or.inl NonemptyCompacts.coe_top)
lemma top_mem_nwcHyperspace : (⊤ : NonemptyCompacts X) ∈ nwcHyperspace X n :=
  mem_nwcHyperspace_iff.mpr (Or.inl NonemptyCompacts.coe_top)
lemma top_mem_nbHyperspace : (⊤ : NonemptyCompacts X) ∈ nbHyperspace X n :=
  mem_nbHyperspace_iff.mpr (Or.inl NonemptyCompacts.coe_top)
lemma top_mem_nboHyperspace : (⊤ : NonemptyCompacts X) ∈ nboHyperspace X n :=
  mem_nboHyperspace_iff.mpr (Or.inl NonemptyCompacts.coe_top)
lemma top_mem_nbStarHyperspace : (⊤ : NonemptyCompacts X) ∈ nbStarHyperspace X n :=
  mem_nbStarHyperspace_iff.mpr (Or.inl NonemptyCompacts.coe_top)
lemma top_mem_shoreHyperspace : (⊤ : NonemptyCompacts X) ∈ shoreHyperspace X n :=
  mem_shoreHyperspace_iff.mpr (Or.inl NonemptyCompacts.coe_top)
lemma top_mem_nscHyperspace : (⊤ : NonemptyCompacts X) ∈ nscHyperspace X n :=
  mem_nscHyperspace_iff.mpr (Or.inl NonemptyCompacts.coe_top)
lemma top_mem_ncHyperspace : (⊤ : NonemptyCompacts X) ∈ ncHyperspace X n :=
  mem_ncHyperspace_iff_or_isDegQ7.mpr (Or.inl NonemptyCompacts.coe_top)
@[simp] lemma top_mem_nonCutHyperspace (H : NonCutFamily) :
    (⊤ : NonemptyCompacts X) ∈ nonCutHyperspace X H n := by
  cases H
  · exact top_mem_ccHyperspace
  · exact top_mem_nwcHyperspace
  · exact top_mem_nbHyperspace
  · exact top_mem_nboHyperspace
  · exact top_mem_nbStarHyperspace
  · exact top_mem_shoreHyperspace
  · exact top_mem_nscHyperspace
  · exact top_mem_ncHyperspace
lemma top_mem_ccClosedHyperspace : (⊤ : NonemptyCompacts X) ∈ ccClosedHyperspace X :=
  mem_ccClosedHyperspace_iff.mpr (Or.inl NonemptyCompacts.coe_top)
end TopMembership
end NonCutHyperspaceAPI

/-! ### Part 4: Continuum Predicates and $P1$–$P5$ Point Characterizations -/

section ContinuumPredicateDefs
variable (X : Type*) [TopologicalSpace X]

/-- $X$ is *aposyndetic at $p$ with respect to $A$* if some continuum in $A^c$ has $p$ in its
interior. -/
def IsAposyndeticAtWith (p : X) (A : Set X) : Prop :=
  ∃ B : Set X, IsContinuum B ∧ B ⊆ Aᶜ ∧ p ∈ interior B

lemma isAposyndeticAtWith_def (p : X) (A : Set X) :
    IsAposyndeticAtWith X p A = (∃ B : Set X, IsContinuum B ∧ B ⊆ Aᶜ ∧ p ∈ interior B) := by rfl

/-- $X$ is *aposyndetic with respect to $A$* if it is aposyndetic at every $p \in A^c$ w.r.t. $A$.
-/
def IsAposyndeticWith (A : Set X) : Prop := ∀ p ∈ Aᶜ, IsAposyndeticAtWith X p A

lemma isAposyndeticWith_def (A : Set X) :
    IsAposyndeticWith X A = (∀ p ∈ Aᶜ, IsAposyndeticAtWith X p A) := by rfl

/-- $X$ is *aposyndetic at $p$* if it is aposyndetic at $p$ with respect to every $\{q\}$,
$q \neq p$. -/
def IsAposyndeticAt (p : X) : Prop := ∀ q : X, q ≠ p → IsAposyndeticAtWith X p {q}

lemma isAposyndeticAt_def (p : X) :
    IsAposyndeticAt X p = (∀ q : X, q ≠ p → IsAposyndeticAtWith X p {q}) := by rfl

/-- $X$ is *aposyndetic* if it is aposyndetic at every point $p \in X$. -/
def IsAposyndetic : Prop := ∀ p : X, IsAposyndeticAt X p

lemma isAposyndetic_def : IsAposyndetic X = (∀ p : X, IsAposyndeticAt X p) := by rfl

/-- $X$ is *mutually aposyndetic* if distinct $p, q \in X$ have disjoint continuum neighborhoods. -/
def IsMutuallyAposyndetic : Prop := ∀ p q : X, p ≠ q → ∃ A B : Set X,
  IsContinuum A ∧ IsContinuum B ∧ p ∈ interior A ∧ q ∈ interior B ∧ Disjoint A B

lemma isMutuallyAposyndetic_def : IsMutuallyAposyndetic X = (∀ p q : X, p ≠ q → ∃ A B : Set X,
  IsContinuum A ∧ IsContinuum B ∧ p ∈ interior A ∧ q ∈ interior B ∧ Disjoint A B) := by rfl

/-- $X$ is *semi-locally connected at $A$* if every open $U \supseteq A$ contains open
$V \supseteq A$ with $V^c$ having finitely many components. -/
def IsSemiLocallyConnectedAt (A : Set X) : Prop := ∀ U : Set X, IsOpen U → A ⊆ U →
  ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ Finite (ConnectedComponents ↥(Vᶜ : Set X))

lemma isSemiLocallyConnectedAt_def (A : Set X) : IsSemiLocallyConnectedAt X A =
  (∀ U : Set X, IsOpen U → A ⊆ U →
    ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ Finite (ConnectedComponents ↥(Vᶜ : Set X))) := by rfl

/-- $X$ is *locally connected at $p$* if every neighborhood of $p$ contains a connected open
neighborhood of $p$. -/
def IsLocallyConnectedAt (p : X) : Prop :=
  ∀ U ∈ nhds p, ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ p ∈ V ∧ IsConnected V

lemma isLocallyConnectedAt_def (p : X) : IsLocallyConnectedAt X p =
  (∀ U ∈ nhds p, ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ p ∈ V ∧ IsConnected V) := by rfl

/-- A space $X$ is *decomposable* if it is the union of two proper subcontinua. -/
def IsDecomposableSpace : Prop :=
  ∃ A B : Set X, IsContinuum A ∧ IsContinuum B ∧ A ≠ univ ∧ B ≠ univ ∧ A ∪ B = univ

lemma isDecomposableSpace_def : IsDecomposableSpace X =
  (∃ A B : Set X, IsContinuum A ∧ IsContinuum B ∧ A ≠ univ ∧ B ≠ univ ∧ A ∪ B = univ) := by rfl

/-- A space $X$ is *indecomposable* if it is compact, connected, and every proper subcontinuum has
empty interior. -/
def IsIndecomposableSpace : Prop :=
  CompactSpace X ∧ ConnectedSpace X ∧ ∀ K : Set X, IsContinuum K → K ≠ univ → interior K = ∅

lemma isIndecomposableSpace_def : IsIndecomposableSpace X =
  (CompactSpace X ∧ ConnectedSpace X ∧
    ∀ K : Set X, IsContinuum K → K ≠ univ → interior K = ∅) := by rfl

/-- A space $X$ is *irreducible about $A$* if the only continuum containing $A$ is all of $X$. -/
def IsIrreducibleAbout (A : Set X) : Prop := ∀ K : Set X, IsContinuum K → A ⊆ K → K = univ

lemma isIrreducibleAbout_def (A : Set X) :
    IsIrreducibleAbout X A = (∀ K : Set X, IsContinuum K → A ⊆ K → K = univ) := by rfl

/-- A space $X$ is *irreducible between $p$ and $q$* if it is irreducible about $\{p, q\}$. -/
def IsIrreducibleBetween (p q : X) : Prop := IsIrreducibleAbout X {p, q}

lemma isIrreducibleBetween_def (p q : X) :
    IsIrreducibleBetween X p q = IsIrreducibleAbout X {p, q} := by rfl

/-- A space $X$ is an *irreducible continuum* if it is irreducible between some pair of points. -/
def IsIrreducibleContinuum : Prop := ∃ p q : X, IsIrreducibleBetween X p q

lemma isIrreducibleContinuum_def :
    IsIrreducibleContinuum X = (∃ p q : X, IsIrreducibleBetween X p q) := by rfl

/-- A space $X$ is *continuumwise connected* if every pair of points lies in a continuum. -/
def IsContinuumwiseConnected : Prop := ∀ x y : X, ∃ K : Set X, IsContinuum K ∧ x ∈ K ∧ y ∈ K

lemma isContinuumwiseConnected_def :
    IsContinuumwiseConnected X = (∀ x y : X, ∃ K : Set X, IsContinuum K ∧ x ∈ K ∧ y ∈ K) := by
  rfl

/-- Classical $P1$ point: $X \setminus \{p\}$ is $1$-$Q1$. -/
def IsP1Point (p : X) : Prop := IsDegQ1 ↥({p}ᶜ : Set X) 1

/-- Classical $P2$ point: $X \setminus \{p\}$ is $1$-$Q2$. -/
def IsP2Point (p : X) : Prop := IsDegQ2 ↥({p}ᶜ : Set X) 1

/-- Classical $P3$ point: $X \setminus \{p\}$ is $1$-$Q4$. -/
def IsP3Point (p : X) : Prop := IsDegQ4 ↥({p}ᶜ : Set X) 1

/-- Classical $P4$ point: $X \setminus \{p\}$ is $1$-$Q5$. -/
def IsP4Point (p : X) : Prop := IsDegQ5 ↥({p}ᶜ : Set X) 1

/-- Classical $P5$ point: $X \setminus \{p\}$ is $1$-$Q6$. -/
def IsP5Point (p : X) : Prop := IsDegQ6 ↥({p}ᶜ : Set X) 1
end ContinuumPredicateDefs

section ContinuumPredicateAPI
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

@[simp, grind =] lemma isAposyndeticAtWith_iff {p : X} {A : Set X} :
    IsAposyndeticAtWith X p A ↔ ∃ B : Set X, IsContinuum B ∧ B ⊆ Aᶜ ∧ p ∈ interior B := by
  rw [isAposyndeticAtWith_def]

@[simp, grind =] lemma isAposyndeticWith_iff {A : Set X} :
    IsAposyndeticWith X A ↔ ∀ p ∈ Aᶜ, IsAposyndeticAtWith X p A := by
  rw [isAposyndeticWith_def]

@[simp, grind =] lemma isAposyndeticAt_iff {p : X} :
    IsAposyndeticAt X p ↔ ∀ q : X, q ≠ p → IsAposyndeticAtWith X p {q} := by
  rw [isAposyndeticAt_def]

@[simp, grind =] lemma isAposyndetic_iff :
    IsAposyndetic X ↔ ∀ p : X, IsAposyndeticAt X p := by
  rw [isAposyndetic_def]

@[simp, grind =] lemma isMutuallyAposyndetic_iff : IsMutuallyAposyndetic X ↔
    ∀ p q : X, p ≠ q → ∃ A B : Set X,
      IsContinuum A ∧ IsContinuum B ∧ p ∈ interior A ∧ q ∈ interior B ∧ Disjoint A B := by
  rw [isMutuallyAposyndetic_def]

@[simp, grind =] lemma isSemiLocallyConnectedAt_iff {A : Set X} : IsSemiLocallyConnectedAt X A ↔
    ∀ U : Set X, IsOpen U → A ⊆ U →
      ∃ V : Set X, IsOpen V ∧ A ⊆ V ∧ V ⊆ U ∧ Finite (ConnectedComponents ↥(Vᶜ : Set X)) := by
  rw [isSemiLocallyConnectedAt_def]

@[simp, grind =] lemma isLocallyConnectedAt_iff {p : X} : IsLocallyConnectedAt X p ↔
    ∀ U ∈ nhds p, ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ p ∈ V ∧ IsConnected V := by
  rw [isLocallyConnectedAt_def]

lemma isLocallyConnectedAt_iff_open {p : X} : IsLocallyConnectedAt X p ↔
    ∀ U : Set X, IsOpen U → p ∈ U → ∃ V : Set X, V ⊆ U ∧ IsOpen V ∧ p ∈ V ∧ IsConnected V := by
  rw [isLocallyConnectedAt_iff]
  refine ⟨fun h U hUo hpU ↦ h U (hUo.mem_nhds hpU), fun h U hUn ↦ ?_⟩
  obtain ⟨W, hWU, hWo, hpW⟩ := mem_nhds_iff.mp hUn
  obtain ⟨V, hVW, hVo, hpV, hVc⟩ := h W hWo hpW
  exact ⟨V, hVW.trans hWU, hVo, hpV, hVc⟩

lemma locallyConnectedSpace_iff_forall_isLocallyConnectedAt :
    LocallyConnectedSpace X ↔ ∀ p : X, IsLocallyConnectedAt X p :=
  locallyConnectedSpace_iff_subsets_isOpen_isConnected

@[simp, grind =] lemma isDecomposableSpace_iff : IsDecomposableSpace X ↔
    ∃ A B : Set X, IsContinuum A ∧ IsContinuum B ∧ A ≠ univ ∧ B ≠ univ ∧ A ∪ B = univ := by
  rw [isDecomposableSpace_def]

@[simp, grind =] lemma isIndecomposableSpace_iff : IsIndecomposableSpace X ↔
    CompactSpace X ∧ ConnectedSpace X ∧
      ∀ K : Set X, IsContinuum K → K ≠ univ → interior K = ∅ := by
  rw [isIndecomposableSpace_def]

@[simp, grind =] lemma isIrreducibleAbout_iff {A : Set X} :
    IsIrreducibleAbout X A ↔ ∀ K : Set X, IsContinuum K → A ⊆ K → K = univ := by
  rw [isIrreducibleAbout_def]

@[simp, grind =] lemma isIrreducibleBetween_iff {p q : X} :
    IsIrreducibleBetween X p q ↔ ∀ K : Set X, IsContinuum K → p ∈ K → q ∈ K → K = univ := by
  rw [isIrreducibleBetween_def, isIrreducibleAbout_iff]
  simp [insert_subset_iff]

@[simp, grind =] lemma isIrreducibleContinuum_iff :
    IsIrreducibleContinuum X ↔ ∃ p q : X, IsIrreducibleBetween X p q := by
  rw [isIrreducibleContinuum_def]

@[simp, grind =] lemma isContinuumwiseConnected_iff :
    IsContinuumwiseConnected X ↔ ∀ x y : X, ∃ K : Set X, IsContinuum K ∧ x ∈ K ∧ y ∈ K := by
  rw [isContinuumwiseConnected_def]

@[simp, grind =] lemma isP1Point_iff {p : X} : IsP1Point X p ↔ IsDegQ1 ↥({p}ᶜ : Set X) 1 := by
  rw [IsP1Point]
@[simp, grind =] lemma isP2Point_iff {p : X} : IsP2Point X p ↔ IsDegQ2 ↥({p}ᶜ : Set X) 1 := by
  rw [IsP2Point]
@[simp, grind =] lemma isP3Point_iff {p : X} : IsP3Point X p ↔ IsDegQ4 ↥({p}ᶜ : Set X) 1 := by
  rw [IsP3Point]
@[simp, grind =] lemma isP4Point_iff {p : X} : IsP4Point X p ↔ IsDegQ5 ↥({p}ᶜ : Set X) 1 := by
  rw [IsP4Point]
@[simp, grind =] lemma isP5Point_iff {p : X} : IsP5Point X p ↔ IsDegQ6 ↥({p}ᶜ : Set X) 1 := by
  rw [IsP5Point]

/-- Every mutually aposyndetic space is aposyndetic. -/
theorem IsMutuallyAposyndetic.isAposyndetic (h : IsMutuallyAposyndetic X) : IsAposyndetic X := by
  rw [isAposyndetic_iff]
  intro p q hqp
  obtain ⟨A, B, hA, -, hpA, hqB, hAB⟩ := isMutuallyAposyndetic_iff.mp h p q hqp.symm
  exact isAposyndeticAtWith_iff.mpr
    ⟨A, hA, fun _ hxA hxq ↦ disjoint_left.mp hAB hxA (hxq ▸ interior_subset hqB), hpA⟩

/-- Irreducibility between two points is symmetric in the endpoints. -/
lemma IsIrreducibleBetween.symm {p q : X} (h : IsIrreducibleBetween X p q) :
    IsIrreducibleBetween X q p :=
  isIrreducibleBetween_iff.mpr fun K hK hq hp ↦ isIrreducibleBetween_iff.mp h K hK hp hq

/-- A nontrivial space cannot be irreducible between a point and itself. -/
lemma IsIrreducibleBetween.ne [Nontrivial X] {p q : X} (h : IsIrreducibleBetween X p q) :
    p ≠ q := by
  rintro rfl
  have hsing : ({p} : Set X) = univ :=
    isIrreducibleBetween_iff.mp h {p}
      ⟨singleton_nonempty p, isCompact_singleton, isConnected_singleton⟩ rfl rfl
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab ((mem_singleton_iff.mp (hsing ▸ mem_univ a)).trans
    (mem_singleton_iff.mp (hsing ▸ mem_univ b)).symm)
end ContinuumPredicateAPI

end Papers.arxiv_2403_15595
