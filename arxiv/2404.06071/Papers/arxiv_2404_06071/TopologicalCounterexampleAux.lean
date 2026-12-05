module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guram Bezhanishvili, James Madden, M.
   Andrew Moshier, Marcus Tressl, Joanne Walters-Wayland, "Subfitness in distributive
   (semi)lattices", arXiv:2404.06071, https://arxiv.org/abs/2404.06071, DOI:
   https://doi.org/10.1007/s00233-025-10506-5. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Semilattice.Subfit
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.ConstructibleTopology

/-!
# Auxiliary Spectral Space for the Topological Subfitness Counterexample

This module constructs the auxiliary countable spectral space `AuxPointY` and its patch topology
used at the end of Section 5 of Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus
Tressl, and Joanne Walters-Wayland, *Subfitness in distributive (semi)lattices*
(`subfit.tex`, `arXiv:2404.06071`).

## Main declarations

- **Auxiliary spectral space (`Topology.SubfitCounterexample`)**:
  `AuxPointY`, `AuxPointY.isOpenPred`, `AuxPointY.isOpenPred_def`,
  `AuxPointY.instTopologicalSpace`, `AuxPointY.isOpen_iff`, `AuxPointY.isClosed_iff`,
  `AuxPointY.isOpen_singleton_p`, `AuxPointY.isClosed_singleton_p`,
  `AuxPointY.isClosed_singleton_x`, `AuxPointY.isClosed_singleton_y`,
  `AuxPointY.closure_singleton_z`, `AuxPointY.closure_singleton_omega`,
  `AuxPointY.closedPoints_eq`, `AuxPointY.isCompact_iff`, `AuxPointY.isCompact_and_isOpen_iff`,
  `AuxPointY.instT0Space`, `AuxPointY.instCompactSpace`, `AuxPointY.instPrespectralSpace`,
  `AuxPointY.instQuasiSeparatedSpace`, `AuxPointY.instQuasiSober`,
  `AuxPointY.instSpectralSpace`.
- **Patch topology and isolation away from $\omega$ (`Topology.SubfitCounterexample`)**:
  `patchBasis`, `patchBasis_def`, `mem_patchBasis_iff`, `patchTopology`, `patchTopology_def`,
  `isOpen_patchTopology_sdiff`, `patchTopology_eq_constructibleTopology`,
  `AuxPointY.isOpen_patchTopology_singleton_p`, `AuxPointY.isOpen_patchTopology_singleton_x`,
  `AuxPointY.isOpen_patchTopology_singleton_z`, `AuxPointY.isOpen_patchTopology_singleton_y`,
  `AuxPointY.not_isOpen_patchTopology_singleton_omega`,
  `AuxPointY.isOpen_patchTopology_singleton_iff`.

## Source correspondence

- `subfit.tex` (Section 5, `\hypertarget{CompBasedCounterExample}`,
  lines 1031–1073):
  - Auxiliary spectral space $Y$ with immediate specializations $\omega \rightsquigarrow x$,
    $\omega \rightsquigarrow z$, $z \rightsquigarrow y$, closed points $\mathrm{cp}(Y) = P \cup
    \{x, y\}$, and $\omega$ as unique non-isolated patch point:
    `AuxPointY`, `AuxPointY.instSpectralSpace`, `AuxPointY.closedPoints_eq`,
    `AuxPointY.isOpen_patchTopology_singleton_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology

namespace Papers.arxiv_2404_06071

namespace Topology
namespace SubfitCounterexample

/-! ### 1. The auxiliary spectral space `AuxPointY` -/

/-- Underlying point set `{p_0, p_1, p_2, ...} ∪ {ω, x, z, y}` of the auxiliary spectral space `Y`
in Section 5 of `arXiv:2404.06071`. -/
inductive AuxPointY : Type
  | p (n : ℕ)
  | omega
  | x
  | z
  | y
  deriving DecidableEq

namespace AuxPointY

theorem p_inj {m n : ℕ} : p m = p n ↔ m = n :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩

@[simp] theorem p_ne_omega (n : ℕ) : p n ≠ omega := nofun
@[simp] theorem omega_ne_p (n : ℕ) : omega ≠ p n := nofun
@[simp] theorem p_ne_x (n : ℕ) : p n ≠ x := nofun
@[simp] theorem x_ne_p (n : ℕ) : x ≠ p n := nofun
@[simp] theorem p_ne_z (n : ℕ) : p n ≠ z := nofun
@[simp] theorem z_ne_p (n : ℕ) : z ≠ p n := nofun
@[simp] theorem p_ne_y (n : ℕ) : p n ≠ y := nofun
@[simp] theorem y_ne_p (n : ℕ) : y ≠ p n := nofun

/-- Open-set predicate on `AuxPointY` encoding the topology where `ω` is the unique non-isolated
patch point and the immediate specializations are `ω ⇝ x`, `ω ⇝ z`, and `z ⇝ y`. -/
def isOpenPred (U : Set AuxPointY) : Prop :=
  (omega ∈ U → {n : ℕ | p n ∉ U}.Finite) ∧
    (x ∈ U → omega ∈ U) ∧
    (z ∈ U → omega ∈ U) ∧
    (y ∈ U → z ∈ U)

/-- Unfolding equation for `AuxPointY.isOpenPred`. -/
theorem isOpenPred_def (U : Set AuxPointY) :
    isOpenPred U =
      ((omega ∈ U → {n : ℕ | p n ∉ U}.Finite) ∧
        (x ∈ U → omega ∈ U) ∧
        (z ∈ U → omega ∈ U) ∧
        (y ∈ U → z ∈ U)) := rfl

/-- Spectral topology on `AuxPointY`. -/
instance instTopologicalSpace : TopologicalSpace AuxPointY where
  IsOpen := isOpenPred
  isOpen_univ := ⟨fun _ ↦ by simp, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun hω ↦ ?_, fun hx ↦ ⟨hU.2.1 hx.1, hV.2.1 hx.2⟩,
      fun hz ↦ ⟨hU.2.2.1 hz.1, hV.2.2.1 hz.2⟩, fun hy ↦ ⟨hU.2.2.2 hy.1, hV.2.2.2 hy.2⟩⟩
    exact ((hU.1 hω.1).union (hV.1 hω.2)).subset fun n hn ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, not_and_or] at hn; exact hn
  isOpen_sUnion 𝒮 h𝒮 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨U, hU𝒮, hωU⟩
      exact ((h𝒮 U hU𝒮).1 hωU).subset fun n hn hpnU ↦ hn ⟨U, hU𝒮, hpnU⟩
    · rintro ⟨U, hU𝒮, hxU⟩; exact ⟨U, hU𝒮, (h𝒮 U hU𝒮).2.1 hxU⟩
    · rintro ⟨U, hU𝒮, hzU⟩; exact ⟨U, hU𝒮, (h𝒮 U hU𝒮).2.2.1 hzU⟩
    · rintro ⟨U, hU𝒮, hyU⟩; exact ⟨U, hU𝒮, (h𝒮 U hU𝒮).2.2.2 hyU⟩

/-- Characterization of open subsets of `AuxPointY`. -/
theorem isOpen_iff {U : Set AuxPointY} :
    IsOpen U ↔
      (omega ∈ U → {n : ℕ | p n ∉ U}.Finite) ∧
        (x ∈ U → omega ∈ U) ∧
        (z ∈ U → omega ∈ U) ∧
        (y ∈ U → z ∈ U) := Iff.rfl

/-- Characterization of closed subsets of `AuxPointY`. -/
theorem isClosed_iff {F : Set AuxPointY} :
    IsClosed F ↔
      ({n : ℕ | p n ∈ F}.Infinite → omega ∈ F) ∧
        (omega ∈ F → x ∈ F) ∧
        (omega ∈ F → z ∈ F) ∧
        (z ∈ F → y ∈ F) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  simp only [Set.mem_compl_iff, not_not, Set.Infinite]
  tauto

/-- Every isolated sequence point `{p n}` is open in `AuxPointY`. -/
theorem isOpen_singleton_p (n : ℕ) : IsOpen ({p n} : Set AuxPointY) :=
  isOpen_iff.mpr ⟨by simp, by simp, by simp, by simp⟩

/-- Every sequence point `{p n}` is closed in `AuxPointY`. -/
theorem isClosed_singleton_p (n : ℕ) : IsClosed ({p n} : Set AuxPointY) :=
  isClosed_iff.mpr
    ⟨fun hinf ↦ False.elim (hinf ((Set.finite_singleton n).subset fun k hk ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, p_inj] at hk ⊢; exact hk)),
      by simp, by simp, by simp⟩

/-- The point `x` is closed in `AuxPointY`. -/
theorem isClosed_singleton_x : IsClosed ({x} : Set AuxPointY) :=
  isClosed_iff.mpr ⟨fun hinf ↦ False.elim (hinf (by simp)), by simp, by simp, by simp⟩

/-- The point `y` is closed in `AuxPointY`. -/
theorem isClosed_singleton_y : IsClosed ({y} : Set AuxPointY) :=
  isClosed_iff.mpr ⟨fun hinf ↦ False.elim (hinf (by simp)), by simp, by simp, by simp⟩

/-- The closure of `{z}` in `AuxPointY` is `{z, y}`. -/
theorem closure_singleton_z : closure ({z} : Set AuxPointY) = {z, y} := by
  have hcl : IsClosed ({z, y} : Set AuxPointY) :=
    isClosed_iff.mpr ⟨fun hinf ↦ False.elim (hinf (by simp)), by simp, by simp, fun _ ↦ by simp⟩
  refine Set.Subset.antisymm (closure_minimal (by simp) hcl) ?_
  have hcl' := isClosed_iff.mp (isClosed_closure (s := ({z} : Set AuxPointY)))
  rintro q (rfl | rfl)
  · exact subset_closure (Set.mem_singleton z)
  · exact hcl'.2.2.2 (subset_closure (Set.mem_singleton z))

/-- The closure of `{ω}` in `AuxPointY` is `{ω, x, z, y}`. -/
theorem closure_singleton_omega :
    closure ({omega} : Set AuxPointY) = {omega, x, z, y} := by
  have hcl : IsClosed ({omega, x, z, y} : Set AuxPointY) :=
    isClosed_iff.mpr
      ⟨fun hinf ↦ False.elim (hinf (by simp)), fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp⟩
  refine Set.Subset.antisymm (closure_minimal (by simp) hcl) ?_
  have hcl' := isClosed_iff.mp (isClosed_closure (s := ({omega} : Set AuxPointY)))
  have hω : omega ∈ closure ({omega} : Set AuxPointY) := subset_closure (Set.mem_singleton omega)
  have hz : z ∈ closure ({omega} : Set AuxPointY) := hcl'.2.2.1 hω
  rintro q (rfl | rfl | rfl | rfl)
  · exact hω
  · exact hcl'.2.1 hω
  · exact hz
  · exact hcl'.2.2.2 hz

private lemma specializes_omega_x : omega ⤳ x := by
  rw [specializes_iff_mem_closure, closure_singleton_omega]; simp

private lemma specializes_omega_z : omega ⤳ z := by
  rw [specializes_iff_mem_closure, closure_singleton_omega]; simp

private lemma specializes_z_y : z ⤳ y := by
  rw [specializes_iff_mem_closure, closure_singleton_z]; simp

/-- The closed points of `AuxPointY` are precisely `{p_0, p_1, ...} ∪ {x, y}`. -/
theorem closedPoints_eq :
    closedPoints AuxPointY = Set.range p ∪ {x, y} := by
  ext q
  rw [mem_closedPoints_iff]
  cases q with
  | p n => simp [isClosed_singleton_p]
  | omega =>
    simp only [Set.mem_union, Set.mem_range, p_ne_omega, exists_false, Set.mem_insert_iff,
      reduceCtorEq, Set.mem_singleton_iff, or_self, iff_false]
    intro hcl
    have hx : x ∈ ({omega} : Set AuxPointY) := (isClosed_iff.mp hcl).2.1 rfl
    simp at hx
  | x => simp [isClosed_singleton_x]
  | z =>
    simp only [Set.mem_union, Set.mem_range, p_ne_z, exists_false, Set.mem_insert_iff,
      reduceCtorEq, Set.mem_singleton_iff, or_self, iff_false]
    intro hcl
    have hy : y ∈ ({z} : Set AuxPointY) := (isClosed_iff.mp hcl).2.2.2 rfl
    simp at hy
  | y => simp [isClosed_singleton_y]

private def openRangePUnionOmega : Set AuxPointY := Set.range p ∪ {omega}
private def openRangePUnionOmegaX : Set AuxPointY := Set.range p ∪ {omega, x}
private def openRangePUnionOmegaZ : Set AuxPointY := Set.range p ∪ {omega, z}
private def openRangePUnionOmegaZY : Set AuxPointY := Set.range p ∪ {omega, z, y}

private lemma isOpen_openRangePUnionOmega : IsOpen openRangePUnionOmega :=
  isOpen_iff.mpr ⟨fun _ ↦ by simp [openRangePUnionOmega], by simp [openRangePUnionOmega],
    by simp [openRangePUnionOmega], by simp [openRangePUnionOmega]⟩

private lemma isOpen_openRangePUnionOmegaX : IsOpen openRangePUnionOmegaX :=
  isOpen_iff.mpr ⟨fun _ ↦ by simp [openRangePUnionOmegaX], fun _ ↦ by simp [openRangePUnionOmegaX],
    by simp [openRangePUnionOmegaX], by simp [openRangePUnionOmegaX]⟩

private lemma isOpen_openRangePUnionOmegaZ : IsOpen openRangePUnionOmegaZ :=
  isOpen_iff.mpr ⟨fun _ ↦ by simp [openRangePUnionOmegaZ], by simp [openRangePUnionOmegaZ],
    fun _ ↦ by simp [openRangePUnionOmegaZ], by simp [openRangePUnionOmegaZ]⟩

private lemma isOpen_openRangePUnionOmegaZY : IsOpen openRangePUnionOmegaZY :=
  isOpen_iff.mpr ⟨fun _ ↦ by simp [openRangePUnionOmegaZY], by simp [openRangePUnionOmegaZY],
    fun _ ↦ by simp [openRangePUnionOmegaZY], fun _ ↦ by simp [openRangePUnionOmegaZY]⟩

/-- A subset `K` of `AuxPointY` is compact if and only if `K` is finite or contains one of
`ω, x, z, y` (every open neighborhood of which contains `ω` and hence all but finitely many
`p n`). -/
theorem isCompact_iff {K : Set AuxPointY} :
    IsCompact K ↔ K.Finite ∨ omega ∈ K ∨ x ∈ K ∨ z ∈ K ∨ y ∈ K := by
  refine ⟨fun hK ↦ ?_, fun h ↦ ?_⟩
  · by_cases hspec : omega ∈ K ∨ x ∈ K ∨ z ∈ K ∨ y ∈ K
    · exact Or.inr hspec
    · push Not at hspec
      refine Or.inl ?_
      rw [isCompact_iff_finite_subcover] at hK
      have hKcov : K ⊆ ⋃ n : ℕ, ({p n} : Set AuxPointY) := by
        intro q hqK
        cases q with
        | p n => exact Set.mem_iUnion.mpr ⟨n, rfl⟩
        | omega => exact False.elim (hspec.1 hqK)
        | x => exact False.elim (hspec.2.1 hqK)
        | z => exact False.elim (hspec.2.2.1 hqK)
        | y => exact False.elim (hspec.2.2.2 hqK)
      obtain ⟨t, ht⟩ := hK _ isOpen_singleton_p hKcov
      exact (t.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).subset ht
  · rcases h with hfin | hspec
    · exact hfin.isCompact
    · rw [isCompact_iff_finite_subcover]
      intro ι U hUopen hKcov
      have hq₀K : ∃ q₀ ∈ K, q₀ = omega ∨ q₀ = x ∨ q₀ = z ∨ q₀ = y := by
        rcases hspec with hω | hx | hz | hy
        · exact ⟨omega, hω, Or.inl rfl⟩
        · exact ⟨x, hx, Or.inr (Or.inl rfl)⟩
        · exact ⟨z, hz, Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨y, hy, Or.inr (Or.inr (Or.inr rfl))⟩
      obtain ⟨q₀, hq₀K, hq₀⟩ := hq₀K
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hKcov hq₀K)
      have hU₀ := isOpen_iff.mp (hUopen i₀)
      have hω_i₀ : omega ∈ U i₀ := by
        rcases hq₀ with rfl | rfl | rfl | rfl
        · exact hi₀
        · exact hU₀.2.1 hi₀
        · exact hU₀.2.2.1 hi₀
        · exact hU₀.2.2.1 (hU₀.2.2.2 hi₀)
      have hrest_fin : (K \ U i₀).Finite := by
        refine (((hU₀.1 hω_i₀).image p).union
          (by simp : ({omega, x, z, y} : Set AuxPointY).Finite)).subset ?_
        rintro q ⟨_, hqnU⟩
        cases q with
        | p n => exact Or.inl ⟨n, hqnU, rfl⟩
        | omega | x | z | y => exact Or.inr (by simp)
      obtain ⟨t, ht⟩ :=
        (isCompact_iff_finite_subcover.mp hrest_fin.isCompact) U hUopen
          (Set.sdiff_subset.trans hKcov)
      classical
      refine ⟨insert i₀ t, fun q hqK ↦ ?_⟩
      by_cases hqU : q ∈ U i₀
      · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hqU⟩
      · obtain ⟨i, hit, hqi⟩ := Set.mem_iUnion₂.mp (ht ⟨hqK, hqU⟩)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hqi⟩

/-- Characterization of compact open subsets of `AuxPointY`. -/
theorem isCompact_and_isOpen_iff {U : Set AuxPointY} :
    (IsOpen U ∧ IsCompact U) ↔
      (omega ∉ U ∧ U.Finite ∧ U ⊆ Set.range p) ∨
        (omega ∈ U ∧ {n : ℕ | p n ∉ U}.Finite ∧ (y ∈ U → z ∈ U)) := by
  rw [isOpen_iff, isCompact_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨h1, hx, hz, hy⟩, hfin | hspec⟩
    · by_cases hω : omega ∈ U
      · exact Or.inr ⟨hω, h1 hω, hy⟩
      · refine Or.inl ⟨hω, hfin, fun q hqU ↦ ?_⟩
        cases q with
        | p n => exact ⟨n, rfl⟩
        | omega => exact False.elim (hω hqU)
        | x => exact False.elim (hω (hx hqU))
        | z => exact False.elim (hω (hz hqU))
        | y => exact False.elim (hω (hz (hy hqU)))
    · have hω : omega ∈ U := by
        rcases hspec with hω | h | h | h
        · exact hω
        · exact hx h
        · exact hz h
        · exact hz (hy h)
      exact Or.inr ⟨hω, h1 hω, hy⟩
  · rintro (⟨hω, hfin, hsub⟩ | ⟨hω, h1, hy⟩)
    · refine ⟨⟨fun h ↦ False.elim (hω h), ?_, ?_, ?_⟩, Or.inl hfin⟩
      · intro hx; obtain ⟨n, hn⟩ := hsub hx; simp at hn
      · intro hz; obtain ⟨n, hn⟩ := hsub hz; simp at hn
      · intro hy; obtain ⟨n, hn⟩ := hsub hy; simp at hn
    · exact ⟨⟨fun _ ↦ h1, fun _ ↦ hω, fun _ ↦ hω, hy⟩, Or.inr (Or.inl hω)⟩

/-- `AuxPointY` is a $T_0$ topological space. -/
instance instT0Space : T0Space AuxPointY where
  t0 a b hab := by
    by_contra hab_ne
    have hopen : ∀ U : Set AuxPointY, IsOpen U → (a ∈ U ↔ b ∈ U) := fun U hU ↦
      ⟨fun ha ↦ mem_of_mem_nhds (hab.nhds_eq ▸ hU.mem_nhds ha),
        fun hb ↦ mem_of_mem_nhds (hab.nhds_eq.symm ▸ hU.mem_nhds hb)⟩
    match a, b with
    | p m, p n =>
      exact hab_ne (congrArg p (Eq.symm (by simpa using hopen {p m} (isOpen_singleton_p m))))
    | p n, omega | p n, x | p n, z | p n, y | omega, p n | x, p n | z, p n | y, p n =>
      simpa using hopen {p n} (isOpen_singleton_p n)
    | omega, omega | x, x | z, z | y, y => exact hab_ne rfl
    | omega, x | omega, z | omega, y | x, omega | z, omega | y, omega =>
      simpa [openRangePUnionOmega] using hopen openRangePUnionOmega isOpen_openRangePUnionOmega
    | x, z | x, y | z, x | y, x =>
      simpa [openRangePUnionOmegaX] using hopen openRangePUnionOmegaX isOpen_openRangePUnionOmegaX
    | z, y | y, z =>
      simpa [openRangePUnionOmegaZ] using hopen openRangePUnionOmegaZ isOpen_openRangePUnionOmegaZ

/-- `AuxPointY` is compact. -/
instance instCompactSpace : CompactSpace AuxPointY :=
  ⟨isCompact_iff.mpr (Or.inr (Or.inl trivial))⟩

/-- `AuxPointY` is prespectral (compact open sets form a topological basis). -/
instance instPrespectralSpace : PrespectralSpace AuxPointY := by
  let B : Set (Set AuxPointY) := {U | IsOpen U ∧ IsCompact U}
  refine PrespectralSpace.of_isTopologicalBasis
    (B := B) (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.1) ?_)
    (fun _ hU ↦ hU.2)
  intro q W hqW hW
  have hW' := isOpen_iff.mp hW
  cases q with
  | p n =>
    exact ⟨{p n}, ⟨isOpen_singleton_p n, (Set.finite_singleton _).isCompact⟩, rfl,
      Set.singleton_subset_iff.mpr hqW⟩
  | omega =>
    let U : Set AuxPointY := {r | r = omega ∨ ∃ n, r = p n ∧ p n ∈ W}
    exact ⟨U, ⟨isOpen_iff.mpr ⟨fun _ ↦ (hW'.1 hqW).subset fun _ hn h ↦ hn (Or.inr ⟨_, rfl, h⟩),
      by simp [U], by simp [U], by simp [U]⟩, isCompact_iff.mpr (Or.inr (Or.inl (Or.inl rfl)))⟩,
      Or.inl rfl, by rintro r (rfl | ⟨n, rfl, h⟩); exacts [hqW, h]⟩
  | x =>
    let U : Set AuxPointY := {r | r = omega ∨ r = x ∨ ∃ n, r = p n ∧ p n ∈ W}
    exact ⟨U, ⟨isOpen_iff.mpr ⟨fun _ ↦ (hW'.1 (hW'.2.1 hqW)).subset fun _ hn h ↦
      hn (Or.inr (Or.inr ⟨_, rfl, h⟩)), fun _ ↦ Or.inl rfl, by simp [U], by simp [U]⟩,
      isCompact_iff.mpr (Or.inr (Or.inl (Or.inl rfl)))⟩, Or.inr (Or.inl rfl),
      by rintro r (rfl | rfl | ⟨n, rfl, h⟩); exacts [hW'.2.1 hqW, hqW, h]⟩
  | z =>
    let U : Set AuxPointY := {r | r = omega ∨ r = z ∨ ∃ n, r = p n ∧ p n ∈ W}
    exact ⟨U, ⟨isOpen_iff.mpr ⟨fun _ ↦ (hW'.1 (hW'.2.2.1 hqW)).subset fun _ hn h ↦
      hn (Or.inr (Or.inr ⟨_, rfl, h⟩)), by simp [U], fun _ ↦ Or.inl rfl, by simp [U]⟩,
      isCompact_iff.mpr (Or.inr (Or.inl (Or.inl rfl)))⟩, Or.inr (Or.inl rfl),
      by rintro r (rfl | rfl | ⟨n, rfl, h⟩); exacts [hW'.2.2.1 hqW, hqW, h]⟩
  | y =>
    let U : Set AuxPointY := {r | r = omega ∨ r = z ∨ r = y ∨ ∃ n, r = p n ∧ p n ∈ W}
    exact ⟨U, ⟨isOpen_iff.mpr ⟨fun _ ↦ (hW'.1 (hW'.2.2.1 (hW'.2.2.2 hqW))).subset fun _ hn h ↦
      hn (Or.inr (Or.inr (Or.inr ⟨_, rfl, h⟩))), by simp [U], fun _ ↦ Or.inl rfl,
      fun _ ↦ Or.inr (Or.inl rfl)⟩, isCompact_iff.mpr (Or.inr (Or.inl (Or.inl rfl)))⟩,
      Or.inr (Or.inr (Or.inl rfl)),
      by rintro r (rfl | rfl | rfl | ⟨n, rfl, h⟩)
         exacts [hW'.2.2.1 (hW'.2.2.2 hqW), hW'.2.2.2 hqW, hqW, h]⟩

/-- `AuxPointY` is quasi-separated (finite intersections of compact open sets are compact). -/
instance instQuasiSeparatedSpace : QuasiSeparatedSpace AuxPointY where
  inter_isCompact U V hUo hUc hVo hVc := by
    by_cases hω : omega ∈ U ∩ V
    · exact isCompact_iff.mpr (Or.inr (Or.inl hω))
    · by_cases hωU : omega ∈ U
      · have hωnV : omega ∉ V := fun hωV ↦ hω ⟨hωU, hωV⟩
        rcases isCompact_and_isOpen_iff.mp ⟨hVo, hVc⟩ with ⟨_, hVfin, _⟩ | ⟨hωV, _, _⟩
        · exact (hVfin.subset Set.inter_subset_right).isCompact
        · exact False.elim (hωnV hωV)
      · rcases isCompact_and_isOpen_iff.mp ⟨hUo, hUc⟩ with ⟨_, hUfin, _⟩ | ⟨hωU', _, _⟩
        · exact (hUfin.subset Set.inter_subset_left).isCompact
        · exact False.elim (hωU hωU')

/-- `AuxPointY` is quasi-sober (every irreducible closed set has a generic point). -/
instance instQuasiSober : QuasiSober AuxPointY where
  sober {S} hSirr hScl := by
    have hScl' := isClosed_iff.mp hScl
    have hsepP : ∀ n : ℕ, p n ∈ S → ∀ q ∈ S, q = p n := fun n hpnS q hqS ↦ by
      by_contra hqn
      obtain ⟨r, _, hr1, hr2⟩ := hSirr.isPreirreducible _ _ (isOpen_singleton_p n)
        (isClosed_singleton_p n).isOpen_compl ⟨p n, hpnS, rfl⟩ ⟨q, hqS, hqn⟩
      exact hr2 hr1
    by_cases hω : omega ∈ S
    · refine ⟨omega, ?_⟩
      rw [IsGenericPoint, closure_singleton_omega]
      refine Set.Subset.antisymm ?_ (fun q hqS ↦ ?_)
      · rintro q (rfl | rfl | rfl | rfl)
        · exact hω
        · exact hScl'.2.1 hω
        · exact hScl'.2.2.1 hω
        · exact hScl'.2.2.2 (hScl'.2.2.1 hω)
      · cases q with
        | p n => exact False.elim (p_ne_omega n (hsepP n hqS omega hω).symm)
        | omega | x | z | y =>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
    · by_cases hp : ∃ n : ℕ, p n ∈ S
      · obtain ⟨n, hpnS⟩ := hp
        refine ⟨p n, ?_⟩
        rw [IsGenericPoint, (isClosed_singleton_p n).closure_eq]
        exact Set.Subset.antisymm (Set.singleton_subset_iff.mpr hpnS) (hsepP n hpnS)
      · push Not at hp
        have hnot_x_zy : ∀ {w : AuxPointY}, w ∈ openRangePUnionOmegaZY →
            w ∉ openRangePUnionOmegaX → ¬ (x ∈ S ∧ w ∈ S) := by
          intro w hwZY hwnX ⟨hxS, hwS⟩
          obtain ⟨r, hrS, hr1, hr2⟩ := hSirr.isPreirreducible _ _
            isOpen_openRangePUnionOmegaX isOpen_openRangePUnionOmegaZY
            ⟨x, hxS, Or.inr (Or.inr rfl)⟩ ⟨w, hwS, hwZY⟩
          rcases hr1 with ⟨n, rfl⟩ | rfl | rfl
          · exact hp n hrS
          · exact hω hrS
          · simp [openRangePUnionOmegaZY] at hr2
        by_cases hz : z ∈ S
        · refine ⟨z, ?_⟩
          rw [IsGenericPoint, closure_singleton_z]
          refine Set.Subset.antisymm ?_ (fun q hqS ↦ ?_)
          · rintro q (rfl | rfl); exacts [hz, hScl'.2.2.2 hz]
          · cases q with
            | p n => exact False.elim (hp n hqS)
            | omega => exact False.elim (hω hqS)
            | x => exact False.elim (hnot_x_zy (Or.inr (Or.inr (Or.inl rfl)))
                (by simp [openRangePUnionOmegaX]) ⟨hqS, hz⟩)
            | z | y => simp only [Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]
        · obtain ⟨q₀, hq₀S⟩ := hSirr.nonempty
          have hxy_disj : ¬ (x ∈ S ∧ y ∈ S) :=
            hnot_x_zy (Or.inr (Or.inr (Or.inr rfl))) (by simp [openRangePUnionOmegaX])
          have hq₀xy : q₀ = x ∨ q₀ = y := by
            cases q₀ with
            | p n => exact False.elim (hp n hq₀S)
            | omega => exact False.elim (hω hq₀S)
            | x => exact Or.inl rfl
            | z => exact False.elim (hz hq₀S)
            | y => exact Or.inr rfl
          rcases hq₀xy with rfl | rfl
          · refine ⟨x, ?_⟩
            rw [IsGenericPoint, isClosed_singleton_x.closure_eq]
            refine Set.Subset.antisymm (Set.singleton_subset_iff.mpr hq₀S) (fun q hqS ↦ ?_)
            cases q with
            | p n => exact False.elim (hp n hqS)
            | omega => exact False.elim (hω hqS)
            | x => exact Set.mem_singleton_iff.mpr rfl
            | z => exact False.elim (hz hqS)
            | y => exact False.elim (hxy_disj ⟨hq₀S, hqS⟩)
          · refine ⟨y, ?_⟩
            rw [IsGenericPoint, isClosed_singleton_y.closure_eq]
            refine Set.Subset.antisymm (Set.singleton_subset_iff.mpr hq₀S) (fun q hqS ↦ ?_)
            cases q with
            | p n => exact False.elim (hp n hqS)
            | omega => exact False.elim (hω hqS)
            | x => exact False.elim (hxy_disj ⟨hqS, hq₀S⟩)
            | z => exact False.elim (hz hqS)
            | y => exact Set.mem_singleton_iff.mpr rfl

/-- `AuxPointY` is a spectral space (`SpectralSpace AuxPointY`). -/
instance instSpectralSpace : SpectralSpace AuxPointY where

end AuxPointY

/-! ### 2. The patch topology on `AuxPointY` and isolation away from `ω` -/

/-- The family `{U \ V | U, V : TopologicalSpace.CompactOpens Y}` generating the patch topology
on a topological space `Y`. -/
def patchBasis (Y : Type*) [TopologicalSpace Y] : Set (Set Y) :=
  {S : Set Y | ∃ U V : TopologicalSpace.CompactOpens Y, S = (U : Set Y) \ (V : Set Y)}

/-- Unfolding equation for `Topology.SubfitCounterexample.patchBasis`. -/
theorem patchBasis_def (Y : Type*) [TopologicalSpace Y] :
    patchBasis Y =
      {S : Set Y | ∃ U V : TopologicalSpace.CompactOpens Y, S = (U : Set Y) \ (V : Set Y)} := rfl

@[simp, grind =] theorem mem_patchBasis_iff {Y : Type*} [TopologicalSpace Y] {S : Set Y} :
    S ∈ patchBasis Y ↔
      ∃ U V : TopologicalSpace.CompactOpens Y, S = (U : Set Y) \ (V : Set Y) := Iff.rfl

/-- The patch topology on `Y` generated by differences `U \ V` of compact open subsets
(`subfit.tex:918`, Remark 5.1(iii)). -/
@[instance_reducible]
def patchTopology (Y : Type*) [TopologicalSpace Y] : TopologicalSpace Y :=
  TopologicalSpace.generateFrom (patchBasis Y)

/-- Unfolding equation for `Topology.SubfitCounterexample.patchTopology`. -/
theorem patchTopology_def (Y : Type*) [TopologicalSpace Y] :
    patchTopology Y = TopologicalSpace.generateFrom (patchBasis Y) := rfl

/-- Every difference `U \ V` of compact open sets is open in `patchTopology Y`. -/
theorem isOpen_patchTopology_sdiff {Y : Type*} [TopologicalSpace Y]
    (U V : TopologicalSpace.CompactOpens Y) :
    IsOpen[patchTopology Y] ((U : Set Y) \ (V : Set Y)) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨U, V, rfl⟩

/-- On any compact space `Y`, `patchTopology Y` coincides with Mathlib's
`constructibleTopology Y`. -/
theorem patchTopology_eq_constructibleTopology (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] :
    patchTopology Y = constructibleTopology Y := by
  refine le_antisymm ?_ ?_
  · rw [patchTopology, constructibleTopology]
    refine TopologicalSpace.generateFrom_anti fun s hs ↦ ?_
    rcases hs with ⟨hs_open, hs_comp⟩ | ⟨hs_closed, hsc_comp⟩
    · refine ⟨⟨⟨s, hs_comp⟩, hs_open⟩, (⊥ : TopologicalSpace.CompactOpens Y), ?_⟩
      simp
    · refine ⟨(⊤ : TopologicalSpace.CompactOpens Y), ⟨⟨sᶜ, hsc_comp⟩, hs_closed.isOpen_compl⟩, ?_⟩
      ext x
      simp
  · rw [patchTopology]
    refine le_generateFrom ?_
    rintro _ ⟨U, V, rfl⟩
    rw [Set.sdiff_eq]
    exact @IsOpen.inter Y (constructibleTopology Y) _ _
      (U.isCompact.isOpen_constructibleTopology_of_isOpen U.isOpen)
      (@IsClosed.isOpen_compl Y (constructibleTopology Y) (V : Set Y)
        (V.isCompact.isClosed_constructibleTopology_of_isOpen V.isOpen))

namespace AuxPointY

private def compactOpenSingletonP (n : ℕ) : TopologicalSpace.CompactOpens AuxPointY :=
  ⟨⟨{p n}, (Set.finite_singleton _).isCompact⟩, isOpen_singleton_p n⟩

private def compactOpenRangePUnionOmega : TopologicalSpace.CompactOpens AuxPointY :=
  ⟨⟨openRangePUnionOmega, isCompact_iff.mpr (Or.inr (Or.inl (by simp [openRangePUnionOmega])))⟩,
    isOpen_openRangePUnionOmega⟩

private def compactOpenRangePUnionOmegaX : TopologicalSpace.CompactOpens AuxPointY :=
  ⟨⟨openRangePUnionOmegaX, isCompact_iff.mpr (Or.inr (Or.inl (by simp [openRangePUnionOmegaX])))⟩,
    isOpen_openRangePUnionOmegaX⟩

private def compactOpenRangePUnionOmegaZ : TopologicalSpace.CompactOpens AuxPointY :=
  ⟨⟨openRangePUnionOmegaZ, isCompact_iff.mpr (Or.inr (Or.inl (by simp [openRangePUnionOmegaZ])))⟩,
    isOpen_openRangePUnionOmegaZ⟩

private def compactOpenRangePUnionOmegaZY : TopologicalSpace.CompactOpens AuxPointY :=
  ⟨⟨openRangePUnionOmegaZY, isCompact_iff.mpr (Or.inr (Or.inl (by simp [openRangePUnionOmegaZY])))⟩,
    isOpen_openRangePUnionOmegaZY⟩

/-- Every sequence point `p n` is isolated in the patch topology of `AuxPointY`. -/
theorem isOpen_patchTopology_singleton_p (n : ℕ) :
    IsOpen[patchTopology AuxPointY] ({p n} : Set AuxPointY) := by
  have heq : ({p n} : Set AuxPointY) =
      (compactOpenSingletonP n : Set AuxPointY) \
        (⊥ : TopologicalSpace.CompactOpens AuxPointY) := by
    simp [compactOpenSingletonP]
  rw [heq]
  exact isOpen_patchTopology_sdiff _ _

/-- The point `x` is isolated in the patch topology of `AuxPointY` via
`{x} = (P ∪ {ω, x}) \ (P ∪ {ω})`. -/
theorem isOpen_patchTopology_singleton_x :
    IsOpen[patchTopology AuxPointY] ({x} : Set AuxPointY) := by
  have heq : ({x} : Set AuxPointY) =
      (compactOpenRangePUnionOmegaX : Set AuxPointY) \
        (compactOpenRangePUnionOmega : Set AuxPointY) := by
    ext q; cases q <;> simp [compactOpenRangePUnionOmegaX, compactOpenRangePUnionOmega,
      openRangePUnionOmegaX, openRangePUnionOmega]
  rw [heq]
  exact isOpen_patchTopology_sdiff _ _

/-- The point `z` is isolated in the patch topology of `AuxPointY` via
`{z} = (P ∪ {ω, z}) \ (P ∪ {ω})`. -/
theorem isOpen_patchTopology_singleton_z :
    IsOpen[patchTopology AuxPointY] ({z} : Set AuxPointY) := by
  have heq : ({z} : Set AuxPointY) =
      (compactOpenRangePUnionOmegaZ : Set AuxPointY) \
        (compactOpenRangePUnionOmega : Set AuxPointY) := by
    ext q; cases q <;> simp [compactOpenRangePUnionOmegaZ, compactOpenRangePUnionOmega,
      openRangePUnionOmegaZ, openRangePUnionOmega]
  rw [heq]
  exact isOpen_patchTopology_sdiff _ _

/-- The point `y` is isolated in the patch topology of `AuxPointY` via
`{y} = (P ∪ {ω, z, y}) \ (P ∪ {ω, z})`. -/
theorem isOpen_patchTopology_singleton_y :
    IsOpen[patchTopology AuxPointY] ({y} : Set AuxPointY) := by
  have heq : ({y} : Set AuxPointY) =
      (compactOpenRangePUnionOmegaZY : Set AuxPointY) \
        (compactOpenRangePUnionOmegaZ : Set AuxPointY) := by
    ext q; cases q <;> simp [compactOpenRangePUnionOmegaZY, compactOpenRangePUnionOmegaZ,
      openRangePUnionOmegaZY, openRangePUnionOmegaZ]
  rw [heq]
  exact isOpen_patchTopology_sdiff _ _

private lemma cofinite_p_of_isOpen_patchTopology {W : Set AuxPointY}
    (hW : IsOpen[patchTopology AuxPointY] W) (hω : omega ∈ W) :
    {n : ℕ | p n ∉ W}.Finite := by
  induction hW with
  | basic S hS =>
    obtain ⟨U, V, rfl⟩ := hS
    have hωU : omega ∈ (U : Set AuxPointY) := hω.1
    have hωnV : omega ∉ (V : Set AuxPointY) := hω.2
    have hUfin : {n : ℕ | p n ∉ (U : Set AuxPointY)}.Finite := (isOpen_iff.mp U.isOpen).1 hωU
    have hVfin : (V : Set AuxPointY).Finite := by
      rcases isCompact_and_isOpen_iff.mp ⟨V.isOpen, V.isCompact⟩ with ⟨_, hVfin, _⟩ | ⟨hωV, _, _⟩
      · exact hVfin
      · exact False.elim (hωnV hωV)
    have hVpfin : {n : ℕ | p n ∈ (V : Set AuxPointY)}.Finite :=
      hVfin.preimage fun _ _ _ _ h ↦ p_inj.mp h
    refine (hUfin.union hVpfin).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_not] at hn
    by_cases hpnU : p n ∈ (U : Set AuxPointY)
    · exact Or.inr (hn hpnU)
    · exact Or.inl hpnU
  | univ =>
    simp
  | inter S T _ _ ihS ihT =>
    refine ((ihS hω.1).union (ihT hω.2)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, not_and_or] at hn
    exact hn
  | sUnion 𝒮 _ ih =>
    obtain ⟨S, hS𝒮, hωS⟩ := hω
    exact (ih S hS𝒮 hωS).subset fun n hn hpnS ↦ hn ⟨S, hS𝒮, hpnS⟩

/-- The point `ω` is NOT isolated in the patch topology of `AuxPointY`. -/
theorem not_isOpen_patchTopology_singleton_omega :
    ¬ IsOpen[patchTopology AuxPointY] ({omega} : Set AuxPointY) := by
  intro hopen
  have hfin := cofinite_p_of_isOpen_patchTopology hopen rfl
  have heq : {n : ℕ | p n ∉ ({omega} : Set AuxPointY)} = Set.univ := by
    ext n; simp
  rw [heq] at hfin
  exact Set.infinite_univ hfin

/-- A point `q` of `AuxPointY` is isolated in the patch topology if and only if `q ≠ ω`. -/
theorem isOpen_patchTopology_singleton_iff (q : AuxPointY) :
    IsOpen[patchTopology AuxPointY] ({q} : Set AuxPointY) ↔ q ≠ omega := by
  cases q with
  | p n => simp [isOpen_patchTopology_singleton_p]
  | omega => simp [not_isOpen_patchTopology_singleton_omega]
  | x => simp [isOpen_patchTopology_singleton_x]
  | z => simp [isOpen_patchTopology_singleton_z]
  | y => simp [isOpen_patchTopology_singleton_y]

end AuxPointY

end SubfitCounterexample
end Topology

end Papers.arxiv_2404_06071
