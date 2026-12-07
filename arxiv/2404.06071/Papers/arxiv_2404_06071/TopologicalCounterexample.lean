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

public import Papers.arxiv_2404_06071.SemilatticeCounterexample
public import Papers.arxiv_2404_06071.TopologicalCounterexampleAux

/-!
# Topological Counterexample to Idealness of Join-Subfit Elements

This module formalizes the topological form of Section 3's counterexample presented at the end
of Section 5 of Guram Bezhanishvili, James Madden, M. Andrew Moshier, Marcus Tressl, and Joanne
Walters-Wayland, *Subfitness in distributive (semi)lattices*
(`subfit.tex`, `arXiv:2404.06071`), building on the auxiliary
spectral space `AuxPointY` constructed in `TopologicalCounterexampleAux`.

Specifically, we construct:
1. The subspace `CounterexampleSpaceX` $= Y \setminus \{\omega\}$, together with the exact
   compactness characterization of preimages of compact open subsets of `AuxPointY` and proofs that
   `CounterexampleSpaceX` is compact, $T_0$, and compactly based (`PrespectralSpace`), yet not
   quasi-separated.
2. The explicit order isomorphism `CompactOpens CounterexampleSpaceX ≃o JoinSemilatticeDual`
   identifying $\mathcal{K}(X)$ with the Grätzer–Stone dual of Section 3's bounded distributive
   meet-semilattice `MeetSemilatticeA`, showing that $\mathcal{K}(X)$ is not join-subfit and its
   join-subfit elements do not form an order ideal.
3. Both the direct topological witness $\{z\} = (P \cup \{z\}) \setminus (P \cup \{x\})$ showing
   that the closed points of `CounterexampleSpaceX` are not patch-dense, and the compact open
   cover $X = V \cup W$ ($V = P \cup \{x\}$, $W = P \cup \{y, z\}$) for which $\mathcal{K}(V)$
   and $\mathcal{K}(W)$ are both join-subfit and have patch-dense closed points.

## Main declarations

- **Compactly based subspace $X = Y \setminus \{\omega\}$ (`Topology.SubfitCounterexample`)**:
  `CounterexampleSpaceX`, `CounterexampleSpaceX.ptP`, `CounterexampleSpaceX.ptX`,
  `CounterexampleSpaceX.ptZ`, `CounterexampleSpaceX.ptY`, `CounterexampleSpaceX.setP`,
  `CounterexampleSpaceX.isOpen_iff`, `CounterexampleSpaceX.isCompact_iff`,
  `CounterexampleSpaceX.isCompact_preimage_compactOpens_iff`,
  `CounterexampleSpaceX.instCompactSpace`, `CounterexampleSpaceX.instT0Space`,
  `CounterexampleSpaceX.isTopologicalBasis_isCompact_isOpen`,
  `CounterexampleSpaceX.instPrespectralSpace`,
  `CounterexampleSpaceX.not_quasiSeparatedSpace`.
- **Grätzer–Stone identification and failure of idealness (`Topology.SubfitCounterexample`)**:
  `CounterexampleSpaceX.compactOpensOrderIsoJoinSemilatticeDual`,
  `CounterexampleSpaceX.not_isJoinSubfit_compactOpens`,
  `CounterexampleSpaceX.not_isIdeal_setOf_isJoinSubfitElem_compactOpens`.
- **Patch-density obstruction and open-cover decomposition (`Topology.SubfitCounterexample`,
  `Topology`)**:
  `CounterexampleSpaceX.closedPoints_eq`, `CounterexampleSpaceX.singleton_ptZ_eq_sdiff`,
  `CounterexampleSpaceX.isOpen_patchTopology_singleton_ptZ`,
  `CounterexampleSpaceX.not_dense_patchTopology_closedPoints`,
  `CounterexampleSpaceX.openV`, `CounterexampleSpaceX.openW`,
  `CounterexampleSpaceX.openV_sup_openW`, `CounterexampleSpaceX.isJoinSubfit_compactOpens_openV`,
  `CounterexampleSpaceX.isJoinSubfit_compactOpens_openW`,
  `Topology.exists_compact_t0_prespectral_not_isJoinSubfit_compactOpens_cover`.

## Source correspondence

- `subfit.tex` (Section 5, lines 1027–1081, and Section 3, lines 466–752):
  - Subspace $X = Y \setminus \{\omega\}$, $P = \{p_0, p_1, \dots\}$, and compactness of $U \cap X$
    for $U \in \mathcal{K}(Y)$ iff $U \neq P_0 \cup \{\omega\}$ for all cofinite $P_0 \subseteq P$
    (lines 1074–1075): `CounterexampleSpaceX`,
    `CounterexampleSpaceX.isCompact_preimage_compactOpens_iff`.
  - Compactness, $T_0$, and compactly based property of $X$ (line 1076):
    `CounterexampleSpaceX.instCompactSpace`, `CounterexampleSpaceX.instT0Space`,
    `CounterexampleSpaceX.isTopologicalBasis_isCompact_isOpen`,
    `CounterexampleSpaceX.instPrespectralSpace`.
  - Order isomorphism $\mathcal{K}(X) \cong A^{\mathrm{op}}$ and failure of idealness of
    join-subfit elements (lines 1028–1030):
    `CounterexampleSpaceX.compactOpensOrderIsoJoinSemilatticeDual`,
    `CounterexampleSpaceX.not_isJoinSubfit_compactOpens`,
    `CounterexampleSpaceX.not_isIdeal_setOf_isJoinSubfitElem_compactOpens`.
  - Non-patch-density of $\mathrm{cp}(X)$ witnessed by $\{z\} = (P \cup \{z\}) \setminus
    (P \cup \{x\})$ (lines 1076–1077): `CounterexampleSpaceX.singleton_ptZ_eq_sdiff`,
    `CounterexampleSpaceX.not_dense_patchTopology_closedPoints`.
  - Cover $X = V \cup W$ with $V = P \cup \{x\}$ and $W = P \cup \{y, z\}$ having join-subfit
    $\mathcal{K}(V)$ and $\mathcal{K}(W)$ and patch-dense closed points (lines 1079–1081):
    `CounterexampleSpaceX.openV`, `CounterexampleSpaceX.openW`,
    `CounterexampleSpaceX.openV_sup_openW`, `CounterexampleSpaceX.isJoinSubfit_compactOpens_openV`,
    `CounterexampleSpaceX.isJoinSubfit_compactOpens_openW`.

## Formalization Notes

None.
-/

public section

open scoped Topology

namespace Papers.arxiv_2404_06071

open PaperLib

namespace Topology
namespace SubfitCounterexample

open Order.SubfitCounterexample

/-! ### 1. The subspace `CounterexampleSpaceX = Y \ {ω}` -/

/-- The subspace `X = Y \ {ω}` of `AuxPointY` (`subfit.tex:1074`). -/
abbrev CounterexampleSpaceX : Type := {q : AuxPointY // q ≠ AuxPointY.omega}

namespace CounterexampleSpaceX

/-- The sequence point `p_n` in `CounterexampleSpaceX`. -/
@[expose] def ptP (n : ℕ) : CounterexampleSpaceX := ⟨AuxPointY.p n, nofun⟩

/-- The point `x` in `CounterexampleSpaceX`. -/
@[expose] def ptX : CounterexampleSpaceX := ⟨AuxPointY.x, nofun⟩

/-- The point `z` in `CounterexampleSpaceX`. -/
@[expose] def ptZ : CounterexampleSpaceX := ⟨AuxPointY.z, nofun⟩

/-- The point `y` in `CounterexampleSpaceX`. -/
@[expose] def ptY : CounterexampleSpaceX := ⟨AuxPointY.y, nofun⟩

/-- The subset `P = {p_0, p_1, p_2, ...}` of `CounterexampleSpaceX` (`subfit.tex:1074`). -/
@[expose] def setP : Set CounterexampleSpaceX := Set.range ptP

/-- Unfolding equation for `CounterexampleSpaceX.setP`. -/
theorem setP_def : setP = Set.range ptP := rfl

@[simp] theorem ptP_inj {m n : ℕ} : ptP m = ptP n ↔ m = n := by
  simp [ptP]

@[simp] theorem ptP_ne_ptX (n : ℕ) : ptP n ≠ ptX := fun h ↦ by cases h
@[simp] theorem ptX_ne_ptP (n : ℕ) : ptX ≠ ptP n := fun h ↦ by cases h
@[simp] theorem ptP_ne_ptZ (n : ℕ) : ptP n ≠ ptZ := fun h ↦ by cases h
@[simp] theorem ptZ_ne_ptP (n : ℕ) : ptZ ≠ ptP n := fun h ↦ by cases h
@[simp] theorem ptP_ne_ptY (n : ℕ) : ptP n ≠ ptY := fun h ↦ by cases h
@[simp] theorem ptY_ne_ptP (n : ℕ) : ptY ≠ ptP n := fun h ↦ by cases h
@[simp] theorem ptX_ne_ptZ : ptX ≠ ptZ := nofun
@[simp] theorem ptZ_ne_ptX : ptZ ≠ ptX := nofun
@[simp] theorem ptX_ne_ptY : ptX ≠ ptY := nofun
@[simp] theorem ptY_ne_ptX : ptY ≠ ptX := nofun
@[simp] theorem ptZ_ne_ptY : ptZ ≠ ptY := nofun
@[simp] theorem ptY_ne_ptZ : ptY ≠ ptZ := nofun

/-- Case decomposition for elements of `CounterexampleSpaceX`. -/
theorem eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY (q : CounterexampleSpaceX) :
    (∃ n : ℕ, q = ptP n) ∨ q = ptX ∨ q = ptZ ∨ q = ptY := by
  rcases q with ⟨r, hr⟩
  cases r with
  | p n => exact Or.inl ⟨n, rfl⟩
  | omega => exact False.elim (hr rfl)
  | x => exact Or.inr (Or.inl rfl)
  | z => exact Or.inr (Or.inr (Or.inl rfl))
  | y => exact Or.inr (Or.inr (Or.inr rfl))

/-- Characterization of open subsets of `CounterexampleSpaceX`. -/
theorem isOpen_iff {W : Set CounterexampleSpaceX} :
    IsOpen W ↔
      (ptY ∈ W → ptZ ∈ W) ∧
        ((ptX ∈ W ∨ ptZ ∈ W ∨ ptY ∈ W) → {n : ℕ | ptP n ∉ W}.Finite) := by
  rw [isOpen_induced_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, rfl⟩
    have hU' := AuxPointY.isOpen_iff.mp hU
    refine ⟨fun hy ↦ hU'.2.2.2 hy, fun hxyz ↦ ?_⟩
    have hωU : AuxPointY.omega ∈ U := by
      rcases hxyz with hx | hz | hy
      · exact hU'.2.1 hx
      · exact hU'.2.2.1 hz
      · exact hU'.2.2.1 (hU'.2.2.2 hy)
    exact hU'.1 hωU
  · rintro ⟨hyz, hfin⟩
    by_cases hxyz : ptX ∈ W ∨ ptZ ∈ W ∨ ptY ∈ W
    · refine ⟨(Subtype.val '' W) ∪ {AuxPointY.omega}, ?_, ?_⟩
      · refine AuxPointY.isOpen_iff.mpr ⟨fun _ ↦ ?_, fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr rfl, ?_⟩
        · refine (hfin hxyz).subset fun n hn hpnW ↦ hn (Or.inl ⟨ptP n, hpnW, rfl⟩)
        · rintro (⟨q, hqW, hqy⟩ | hωy)
          · have hqeq : q = ptY := Subtype.ext hqy
            exact Or.inl ⟨ptZ, hyz (hqeq ▸ hqW), rfl⟩
          · simp at hωy
      · ext q
        simp only [Set.preimage_union, Set.mem_union, Set.mem_preimage, Set.mem_image,
          Subtype.exists, exists_and_right, exists_eq_right, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨_, hqW⟩ ↦ hqW) (fun hω ↦ False.elim (q.2 hω)),
          fun hqW ↦ Or.inl ⟨q.2, hqW⟩⟩
    · push Not at hxyz
      refine ⟨Subtype.val '' W, ?_, Set.preimage_image_eq W Subtype.val_injective⟩
      refine AuxPointY.isOpen_iff.mpr ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨q, _, hqω⟩; exact False.elim (q.2 hqω)
      · rintro ⟨q, hqW, hqx⟩; exact False.elim (hxyz.1 ((Subtype.ext hqx : q = ptX) ▸ hqW))
      · rintro ⟨q, hqW, hqz⟩; exact False.elim (hxyz.2.1 ((Subtype.ext hqz : q = ptZ) ▸ hqW))
      · rintro ⟨q, hqW, hqy⟩; exact False.elim (hxyz.2.2 ((Subtype.ext hqy : q = ptY) ▸ hqW))

/-- Every singleton `{ptP n}` is open in `CounterexampleSpaceX`. -/
theorem isOpen_singleton_ptP (n : ℕ) : IsOpen ({ptP n} : Set CounterexampleSpaceX) :=
  isOpen_iff.mpr ⟨by simp, by simp⟩

/-- Characterization of compact subsets of `CounterexampleSpaceX`. -/
theorem isCompact_iff {K : Set CounterexampleSpaceX} :
    IsCompact K ↔ K.Finite ∨ ptX ∈ K ∨ ptZ ∈ K ∨ ptY ∈ K := by
  refine ⟨fun hK ↦ ?_, fun h ↦ ?_⟩
  · by_cases hxyz : ptX ∈ K ∨ ptZ ∈ K ∨ ptY ∈ K
    · exact Or.inr hxyz
    · push Not at hxyz
      refine Or.inl ?_
      rw [isCompact_iff_finite_subcover] at hK
      have hKcov : K ⊆ ⋃ n : ℕ, ({ptP n} : Set CounterexampleSpaceX) := by
        intro q hqK
        rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY q with ⟨n, rfl⟩ | rfl | rfl | rfl
        · exact Set.mem_iUnion.mpr ⟨n, rfl⟩
        · exact False.elim (hxyz.1 hqK)
        · exact False.elim (hxyz.2.1 hqK)
        · exact False.elim (hxyz.2.2 hqK)
      obtain ⟨t, ht⟩ := hK _ isOpen_singleton_ptP hKcov
      exact (t.finite_toSet.biUnion fun _ _ ↦ Set.finite_singleton _).subset ht
  · rcases h with hfin | hxyz
    · exact hfin.isCompact
    · rw [isCompact_iff_finite_subcover]
      intro ι U hUopen hKcov
      have hq₀K : ∃ q₀ ∈ K, q₀ = ptX ∨ q₀ = ptZ ∨ q₀ = ptY := by
        rcases hxyz with hx | hz | hy
        · exact ⟨ptX, hx, Or.inl rfl⟩
        · exact ⟨ptZ, hz, Or.inr (Or.inl rfl)⟩
        · exact ⟨ptY, hy, Or.inr (Or.inr rfl)⟩
      obtain ⟨q₀, hq₀K, hq₀⟩ := hq₀K
      obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hKcov hq₀K)
      have hxyz_i₀ : ptX ∈ U i₀ ∨ ptZ ∈ U i₀ ∨ ptY ∈ U i₀ := by
        rcases hq₀ with rfl | rfl | rfl
        · exact Or.inl hi₀
        · exact Or.inr (Or.inl hi₀)
        · exact Or.inr (Or.inr hi₀)
      have hBfin : {n : ℕ | ptP n ∉ U i₀}.Finite := (isOpen_iff.mp (hUopen i₀)).2 hxyz_i₀
      have hrest_fin : (K \ U i₀).Finite := by
        refine ((hBfin.image ptP).union
          (by simp : ({ptX, ptZ, ptY} : Set CounterexampleSpaceX).Finite)).subset ?_
        rintro q ⟨hqK, hqnU⟩
        rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY q with ⟨n, rfl⟩ | rfl | rfl | rfl
        · exact Or.inl ⟨n, hqnU, rfl⟩
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
        · exact Or.inr (by simp)
      obtain ⟨t, ht⟩ :=
        (isCompact_iff_finite_subcover.mp hrest_fin.isCompact) U hUopen
          (Set.sdiff_subset.trans hKcov)
      classical
      refine ⟨insert i₀ t, fun q hqK ↦ ?_⟩
      by_cases hqU : q ∈ U i₀
      · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self i₀ t, hqU⟩
      · obtain ⟨i, hit, hqi⟩ := Set.mem_iUnion₂.mp (ht ⟨hqK, hqU⟩)
        exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hit, hqi⟩

/-- Exact compactness characterization of `U ∩ X` for `U : TopologicalSpace.CompactOpens AuxPointY`
(`subfit.tex:1075`): the preimage of `U` in `CounterexampleSpaceX` is compact if and only if `U` is
not of the form `P₀ ∪ {ω}` for any cofinite subset `P₀` of `Set.range AuxPointY.p`. -/
theorem isCompact_preimage_compactOpens_iff (U : TopologicalSpace.CompactOpens AuxPointY) :
    IsCompact ((↑) ⁻¹' (U : Set AuxPointY) : Set CounterexampleSpaceX) ↔
      ¬ ∃ P₀ : Set AuxPointY,
        P₀ ⊆ Set.range AuxPointY.p ∧
        (Set.range AuxPointY.p \ P₀).Finite ∧
        (U : Set AuxPointY) = P₀ ∪ {AuxPointY.omega} := by
  rw [isCompact_iff]
  refine ⟨?_, ?_⟩
  · rintro hcomp ⟨P₀, hP₀sub, hP₀cofin, hUeq⟩
    have hxU : AuxPointY.x ∉ (U : Set AuxPointY) := by
      rw [hUeq]; rintro (hxP | hxω)
      · obtain ⟨n, hn⟩ := hP₀sub hxP; simp at hn
      · simp at hxω
    have hzU : AuxPointY.z ∉ (U : Set AuxPointY) := by
      rw [hUeq]; rintro (hzP | hzω)
      · obtain ⟨n, hn⟩ := hP₀sub hzP; simp at hn
      · simp at hzω
    have hyU : AuxPointY.y ∉ (U : Set AuxPointY) := by
      rw [hUeq]; rintro (hyP | hyω)
      · obtain ⟨n, hn⟩ := hP₀sub hyP; simp at hn
      · simp at hyω
    have hfin : ((↑) ⁻¹' (U : Set AuxPointY) : Set CounterexampleSpaceX).Finite :=
      hcomp.resolve_right (by simp [ptX, ptZ, ptY, hxU, hzU, hyU])
    have hP₀fin : P₀.Finite := by
      have himg : Subtype.val '' ((↑) ⁻¹' (U : Set AuxPointY) : Set CounterexampleSpaceX) = P₀ := by
        ext q
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right, hUeq, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨fun ⟨hqω, hq⟩ ↦ hq.resolve_right hqω, fun hqP ↦ ⟨?_, Or.inl hqP⟩⟩
        obtain ⟨n, rfl⟩ := hP₀sub hqP
        exact AuxPointY.p_ne_omega n
      exact himg ▸ hfin.image Subtype.val
    have hrange_fin : (Set.range AuxPointY.p).Finite := by
      rw [← Set.union_sdiff_cancel hP₀sub]
      exact hP₀fin.union hP₀cofin
    exact Set.infinite_range_of_injective (fun _ _ h ↦ AuxPointY.p_inj.mp h) hrange_fin
  · intro hnot
    rcases AuxPointY.isCompact_and_isOpen_iff.mp ⟨U.isOpen, U.isCompact⟩ with
      ⟨_, hUfin, _⟩ | ⟨hωU, hU1, _⟩
    · exact Or.inl (hUfin.preimage Subtype.val_injective.injOn)
    · by_cases hxyz : AuxPointY.x ∈ (U : Set AuxPointY) ∨
          AuxPointY.z ∈ (U : Set AuxPointY) ∨ AuxPointY.y ∈ (U : Set AuxPointY)
      · exact Or.inr (by simpa [ptX, ptZ, ptY] using hxyz)
      · push Not at hxyz
        exfalso
        refine hnot ⟨(U : Set AuxPointY) \ {AuxPointY.omega}, ?_, ?_, ?_⟩
        · rintro q ⟨hqU, hqω⟩
          cases q with
          | p n => exact ⟨n, rfl⟩
          | omega => exact False.elim (hqω rfl)
          | x => exact False.elim (hxyz.1 hqU)
          | z => exact False.elim (hxyz.2.1 hqU)
          | y => exact False.elim (hxyz.2.2 hqU)
        · refine (hU1.image AuxPointY.p).subset ?_
          rintro _ ⟨⟨n, rfl⟩, hnotdiff⟩
          refine ⟨n, fun hpnU ↦ hnotdiff ⟨hpnU, AuxPointY.p_ne_omega n⟩, rfl⟩
        · ext q
          simp only [Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
          exact ⟨fun hqU ↦ by_cases (fun hqω ↦ Or.inr hqω) (fun hqω ↦ Or.inl ⟨hqU, hqω⟩),
            fun h ↦ h.elim And.left (fun hqω ↦ hqω ▸ hωU)⟩

/-- `CounterexampleSpaceX` is compact (`subfit.tex:1076`). -/
instance instCompactSpace : CompactSpace CounterexampleSpaceX :=
  ⟨isCompact_iff.mpr (Or.inr (Or.inl trivial))⟩

/-- `CounterexampleSpaceX` is a $T_0$ space (`subfit.tex:1076`). -/
instance instT0Space : T0Space CounterexampleSpaceX := inferInstance

/-- `CounterexampleSpaceX` is compactly based (`subfit.tex:1076`): its compact open subsets form
a topological basis. -/
theorem isTopologicalBasis_isCompact_isOpen :
    TopologicalSpace.IsTopologicalBasis
      {U : Set CounterexampleSpaceX | IsOpen U ∧ IsCompact U} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.1) ?_
  intro q W hqW hW
  have hW' := isOpen_iff.mp hW
  rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY q with ⟨n, rfl⟩ | rfl | rfl | rfl
  · exact ⟨{ptP n}, ⟨isOpen_singleton_ptP n, (Set.finite_singleton _).isCompact⟩, rfl,
      Set.singleton_subset_iff.mpr hqW⟩
  · let U : Set CounterexampleSpaceX := {r | r = ptX ∨ ∃ n, r = ptP n ∧ ptP n ∈ W}
    exact ⟨U, ⟨isOpen_iff.mpr ⟨by simp [U], fun _ ↦ (hW'.2 (Or.inl hqW)).subset fun _ hn h ↦
      hn (Or.inr ⟨_, rfl, h⟩)⟩, isCompact_iff.mpr (Or.inr (Or.inl (Or.inl rfl)))⟩,
      Or.inl rfl, by rintro r (rfl | ⟨n, rfl, h⟩) <;> assumption⟩
  · let U : Set CounterexampleSpaceX := {r | r = ptZ ∨ ∃ n, r = ptP n ∧ ptP n ∈ W}
    exact ⟨U, ⟨isOpen_iff.mpr ⟨by simp [U], fun _ ↦ (hW'.2 (Or.inr (Or.inl hqW))).subset
      fun _ hn h ↦ hn (Or.inr ⟨_, rfl, h⟩)⟩,
      isCompact_iff.mpr (Or.inr (Or.inr (Or.inl (Or.inl rfl))))⟩, Or.inl rfl,
      by rintro r (rfl | ⟨n, rfl, h⟩) <;> assumption⟩
  · have hzW : ptZ ∈ W := hW'.1 hqW
    let U : Set CounterexampleSpaceX := {r | r = ptZ ∨ r = ptY ∨ ∃ n, r = ptP n ∧ ptP n ∈ W}
    exact ⟨U, ⟨isOpen_iff.mpr ⟨fun _ ↦ Or.inl rfl, fun _ ↦ (hW'.2 (Or.inr (Or.inr hqW))).subset
      fun _ hn h ↦ hn (Or.inr (Or.inr ⟨_, rfl, h⟩))⟩,
      isCompact_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩,
      Or.inr (Or.inl rfl), by rintro r (rfl | rfl | ⟨n, rfl, h⟩) <;> assumption⟩

/-- `CounterexampleSpaceX` satisfies `PrespectralSpace` (its compact open subsets form a basis). -/
instance instPrespectralSpace : PrespectralSpace CounterexampleSpaceX :=
  PrespectralSpace.of_isTopologicalBasis isTopologicalBasis_isCompact_isOpen (fun _ hU ↦ hU.2)

/-! ### 4. Order isomorphism `CompactOpens CounterexampleSpaceX ≃o JoinSemilatticeDual` -/

/-- Explicit bijection `CounterexampleSpaceX ≃ ℕ` sending `ptX ↦ 0`, `ptY ↦ 1`, `ptZ ↦ 2`, and
`ptP n ↦ n + 3`. -/
@[expose] def equivNat : CounterexampleSpaceX ≃ ℕ where
  toFun q := match q.1 with
    | AuxPointY.x => 0
    | AuxPointY.y => 1
    | AuxPointY.z => 2
    | AuxPointY.p n => n + 3
    | AuxPointY.omega => 0
  invFun
    | 0 => ptX
    | 1 => ptY
    | 2 => ptZ
    | n + 3 => ptP n
  left_inv q := by
    rcases q with ⟨r, hr⟩
    cases r with
    | p n => rfl
    | omega => exact False.elim (hr rfl)
    | x => rfl
    | z => rfl
    | y => rfl
  right_inv n := by
    rcases n with _ | _ | _ | n <;> rfl

@[simp] theorem equivNat_ptX : equivNat ptX = 0 := rfl
@[simp] theorem equivNat_ptY : equivNat ptY = 1 := rfl
@[simp] theorem equivNat_ptZ : equivNat ptZ = 2 := rfl
@[simp] theorem equivNat_ptP (n : ℕ) : equivNat (ptP n) = n + 3 := rfl
@[simp] theorem equivNat_symm_zero : equivNat.symm 0 = ptX := rfl
@[simp] theorem equivNat_symm_one : equivNat.symm 1 = ptY := rfl
@[simp] theorem equivNat_symm_two : equivNat.symm 2 = ptZ := rfl
@[simp] theorem equivNat_symm_add_three (n : ℕ) : equivNat.symm (n + 3) = ptP n := rfl

/-- Under `equivNat`, `(equivNat '' W)ᶜ ∈ carrierA` if and only if `W` is compact and open in
`CounterexampleSpaceX`. -/
theorem compl_image_equivNat_mem_carrierA_iff {W : Set CounterexampleSpaceX} :
    (equivNat '' W)ᶜ ∈ carrierA ↔ IsOpen W ∧ IsCompact W := by
  have hcompl_eq : (equivNat '' W)ᶜ = equivNat.symm ⁻¹' Wᶜ := by
    ext n
    simp only [Set.mem_compl_iff, Set.mem_image, Set.mem_preimage]
    exact ⟨fun hn hmem ↦ hn ⟨equivNat.symm n, hmem, equivNat.apply_symm_apply n⟩,
      by rintro hn ⟨q, hqW, rfl⟩; exact hn (by simpa using hqW)⟩
  rw [hcompl_eq, mem_carrierA_iff_rule, mem_cofinZeroOneTwo_iff, isOpen_iff, isCompact_iff]
  simp only [Set.mem_preimage, Set.mem_compl_iff, equivNat_symm_zero, equivNat_symm_one,
    equivNat_symm_two, not_not]
  refine ⟨?_, ?_⟩
  · rintro (⟨hfin, hrule⟩ | ⟨hcofin_compl, h012⟩)
    · have hxyz : ptX ∈ W ∨ ptZ ∈ W ∨ ptY ∈ W := by
        by_contra hnone; push Not at hnone
        exact hnone.1 (hrule hnone.2.1).2
      refine ⟨⟨fun hyW ↦ ?_, fun _ ↦ ?_⟩, Or.inr hxyz⟩
      · by_contra hzW; exact (hrule hzW).1 hyW
      · refine (hfin.preimage fun a _ b _ (h : a + 3 = b + 3) ↦ by omega).subset fun m hm ↦ ?_
        simpa using hm
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at h012
      obtain ⟨hxW, hyW, hzW⟩ := h012
      rw [← Set.preimage_compl, compl_compl] at hcofin_compl
      exact ⟨⟨fun hy ↦ False.elim (hyW hy), fun hxyz ↦ by tauto⟩,
        Or.inl (Set.image_preimage_eq W equivNat.symm.surjective ▸
          hcofin_compl.image equivNat.symm)⟩
  · rintro ⟨⟨hyz, hfinp⟩, hWfin | hxyz⟩
    · by_cases hxyz : ptX ∈ W ∨ ptZ ∈ W ∨ ptY ∈ W
      · refine Or.inl ⟨((by simp : ({0, 1, 2} : Set ℕ).Finite).union
          ((hfinp hxyz).image (fun n : ℕ ↦ n + 3))).subset ?_,
          fun hzW ↦ ⟨fun hyW ↦ hzW (hyz hyW), by tauto⟩⟩
        rintro (_ | _ | _ | m) hn
        · simp
        · simp
        · simp
        exact Or.inr ⟨m, by simpa using hn, rfl⟩
      · push Not at hxyz
        refine Or.inr ⟨?_, by simp [Set.insert_subset_iff, hxyz.1, hxyz.2.1, hxyz.2.2]⟩
        rw [← Set.preimage_compl, compl_compl]
        have himg : equivNat.symm ⁻¹' W = equivNat '' W :=
          Set.ext fun n ↦ ⟨fun hn ↦ ⟨equivNat.symm n, hn, equivNat.apply_symm_apply n⟩,
            by rintro ⟨q, hqW, rfl⟩; simpa using hqW⟩
        rw [himg]
        exact hWfin.image equivNat
    · refine Or.inl ⟨((by simp : ({0, 1, 2} : Set ℕ).Finite).union
        ((hfinp hxyz).image (fun n : ℕ ↦ n + 3))).subset ?_,
        fun hzW ↦ ⟨fun hyW ↦ hzW (hyz hyW), by tauto⟩⟩
      rintro (_ | _ | _ | m) hn
      · simp
      · simp
      · simp
      exact Or.inr ⟨m, by simpa using hn, rfl⟩

/-- Explicit order isomorphism identifying `TopologicalSpace.CompactOpens CounterexampleSpaceX`
with `Order.SubfitCounterexample.JoinSemilatticeDual`, the Grätzer–Stone dual of Section 3's
bounded distributive meet-semilattice `MeetSemilatticeA` (`subfit.tex:1028–1030`). -/
def compactOpensOrderIsoJoinSemilatticeDual :
    TopologicalSpace.CompactOpens CounterexampleSpaceX ≃o JoinSemilatticeDual where
  toFun U := OrderDual.toDual
    ⟨(equivNat '' (U : Set CounterexampleSpaceX))ᶜ,
      compl_image_equivNat_mem_carrierA_iff.mpr ⟨U.isOpen, U.isCompact⟩⟩
  invFun a :=
    let W : Set CounterexampleSpaceX :=
      equivNat ⁻¹' ((OrderDual.ofDual a : MeetSemilatticeA) : Set ℕ)ᶜ
    have hW : IsOpen W ∧ IsCompact W := by
      rw [← compl_image_equivNat_mem_carrierA_iff]
      have himg : equivNat '' W = ((OrderDual.ofDual a : MeetSemilatticeA) : Set ℕ)ᶜ :=
        Set.image_preimage_eq _ equivNat.surjective
      rw [himg, compl_compl]
      exact (OrderDual.ofDual a).coe_mem_carrierA
    ⟨⟨W, hW.2⟩, hW.1⟩
  left_inv U := by
    ext q
    simp
  right_inv a := by
    apply OrderDual.ofDual.injective
    ext n
    simp
  map_rel_iff' {U V} := by
    change OrderDual.toDual
        (⟨(equivNat '' (U : Set CounterexampleSpaceX))ᶜ, _⟩ : MeetSemilatticeA) ≤
      OrderDual.toDual
        (⟨(equivNat '' (V : Set CounterexampleSpaceX))ᶜ, _⟩ : MeetSemilatticeA) ↔ U ≤ V
    rw [OrderDual.toDual_le_toDual]
    change (equivNat '' (V : Set CounterexampleSpaceX))ᶜ ⊆
      (equivNat '' (U : Set CounterexampleSpaceX))ᶜ ↔
      (U : Set CounterexampleSpaceX) ⊆ (V : Set CounterexampleSpaceX)
    rw [Set.compl_subset_compl, Set.image_subset_image_iff equivNat.injective]

/-- `TopologicalSpace.CompactOpens CounterexampleSpaceX` is not join-subfit
(`subfit.tex:1076`). -/
theorem not_isJoinSubfit_compactOpens :
    ¬ Order.IsJoinSubfit (TopologicalSpace.CompactOpens CounterexampleSpaceX) := by
  rw [PaperLib.OrderIso.isJoinSubfit_iff compactOpensOrderIsoJoinSemilatticeDual]
  exact not_isJoinSubfit_joinSemilatticeDual

/-- The join-subfit elements of `TopologicalSpace.CompactOpens CounterexampleSpaceX` do not form
an order ideal (`subfit.tex:1030`). -/
theorem not_isIdeal_setOf_isJoinSubfitElem_compactOpens :
    ¬ Order.IsIdeal
      {U : TopologicalSpace.CompactOpens CounterexampleSpaceX | Order.IsJoinSubfitElem U} := by
  intro hI
  let J : Order.Ideal (TopologicalSpace.CompactOpens CounterexampleSpaceX) :=
    { carrier := {U | Order.IsJoinSubfitElem U}
      lower' := hI.1
      nonempty' := hI.Nonempty
      directed' := hI.Directed }
  have hpre :
      (compactOpensOrderIsoJoinSemilatticeDual.symm ⁻¹' J.carrier) =
        {a : JoinSemilatticeDual | Order.IsJoinSubfitElem a} := by
    ext a
    simp [J, OrderIso.isJoinSubfitElem_iff]
  have hcomap : Order.IsIdeal (compactOpensOrderIsoJoinSemilatticeDual.symm ⁻¹' J.carrier) :=
    (Order.Ideal.comapOrderIso compactOpensOrderIsoJoinSemilatticeDual.symm J).isIdeal
  rw [hpre] at hcomap
  exact not_isIdeal_setOf_isJoinSubfitElem_joinSemilatticeDual hcomap

/-! ### 5. Patch-density obstruction and open-cover decomposition of `CounterexampleSpaceX` -/

/-- The closed points of `CounterexampleSpaceX` are precisely `P ∪ {x, y}` (`subfit.tex:1076`). -/
theorem closedPoints_eq :
    closedPoints CounterexampleSpaceX = setP ∪ {ptX, ptY} := by
  ext q
  rw [mem_closedPoints_iff, ← isOpen_compl_iff, isOpen_iff]
  rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY q with ⟨n, rfl⟩ | rfl | rfl | rfl <;>
    simp [setP]

/-- `ptZ` is not a closed point of `CounterexampleSpaceX`. -/
theorem ptZ_notMem_closedPoints : ptZ ∉ closedPoints CounterexampleSpaceX := by
  rw [closedPoints_eq]
  simp [setP]

/-- The compact open subset `P ∪ {x}` of `CounterexampleSpaceX` (`subfit.tex:1077, 1079`). -/
@[expose] def compactOpenPUnionX : TopologicalSpace.CompactOpens CounterexampleSpaceX :=
  ⟨⟨setP ∪ {ptX}, isCompact_iff.mpr (Or.inr (Or.inl (Or.inr rfl)))⟩,
    isOpen_iff.mpr ⟨by simp [setP], fun _ ↦ by
      have hemp : {n : ℕ | ptP n ∉ setP ∪ {ptX}} = ∅ := by ext n; simp [setP]
      rw [hemp]; exact Set.finite_empty⟩⟩

/-- The compact open subset `P ∪ {z}` of `CounterexampleSpaceX` (`subfit.tex:1077`). -/
@[expose] def compactOpenPUnionZ : TopologicalSpace.CompactOpens CounterexampleSpaceX :=
  ⟨⟨setP ∪ {ptZ}, isCompact_iff.mpr (Or.inr (Or.inr (Or.inl (Or.inr rfl))))⟩,
    isOpen_iff.mpr ⟨by simp [setP], fun _ ↦ by
      have hemp : {n : ℕ | ptP n ∉ setP ∪ {ptZ}} = ∅ := by ext n; simp [setP]
      rw [hemp]; exact Set.finite_empty⟩⟩

/-- The compact open subset `P ∪ {y, z}` of `CounterexampleSpaceX` (`subfit.tex:1079`). -/
@[expose] def compactOpenPUnionYZ : TopologicalSpace.CompactOpens CounterexampleSpaceX :=
  ⟨⟨setP ∪ {ptY, ptZ}, isCompact_iff.mpr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr rfl)))))⟩,
    isOpen_iff.mpr ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ by
      have hemp : {n : ℕ | ptP n ∉ setP ∪ {ptY, ptZ}} = ∅ := by ext n; simp [setP]
      rw [hemp]; exact Set.finite_empty⟩⟩

@[simp] theorem coe_compactOpenPUnionX :
    (compactOpenPUnionX : Set CounterexampleSpaceX) = setP ∪ {ptX} := rfl
@[simp] theorem coe_compactOpenPUnionZ :
    (compactOpenPUnionZ : Set CounterexampleSpaceX) = setP ∪ {ptZ} := rfl
@[simp] theorem coe_compactOpenPUnionYZ :
    (compactOpenPUnionYZ : Set CounterexampleSpaceX) = setP ∪ {ptY, ptZ} := rfl

/-- `CounterexampleSpaceX` is not quasi-separated: `(P ∪ {x}) ∩ (P ∪ {z}) = P` is not compact. -/
theorem not_quasiSeparatedSpace : ¬ QuasiSeparatedSpace CounterexampleSpaceX := by
  intro hqs
  have hcomp : IsCompact
      ((compactOpenPUnionX : Set CounterexampleSpaceX) ∩
        (compactOpenPUnionZ : Set CounterexampleSpaceX)) :=
    hqs.inter_isCompact _ _ compactOpenPUnionX.isOpen compactOpenPUnionX.isCompact
      compactOpenPUnionZ.isOpen compactOpenPUnionZ.isCompact
  have hinter : (compactOpenPUnionX : Set CounterexampleSpaceX) ∩
      (compactOpenPUnionZ : Set CounterexampleSpaceX) = setP := by
    ext q
    rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY q with ⟨n, rfl⟩ | rfl | rfl | rfl <;>
      simp [setP]
  rw [hinter, isCompact_iff] at hcomp
  rcases hcomp with hPfin | hxyz
  · exact Set.infinite_range_of_injective (fun _ _ h ↦ ptP_inj.mp h) hPfin
  · simp [setP] at hxyz

/-- Direct topological identity `{z} = (P ∪ {z}) \ (P ∪ {x})` (`subfit.tex:1077`). -/
theorem singleton_ptZ_eq_sdiff :
    ({ptZ} : Set CounterexampleSpaceX) =
      (compactOpenPUnionZ : Set CounterexampleSpaceX) \
        (compactOpenPUnionX : Set CounterexampleSpaceX) := by
  ext q
  rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY q with ⟨n, rfl⟩ | rfl | rfl | rfl <;>
    simp [setP]

/-- `{z}` is a nonempty open singleton in the patch topology of `CounterexampleSpaceX`. -/
theorem isOpen_patchTopology_singleton_ptZ :
    IsOpen[patchTopology CounterexampleSpaceX] ({ptZ} : Set CounterexampleSpaceX) := by
  rw [singleton_ptZ_eq_sdiff]
  exact isOpen_patchTopology_sdiff compactOpenPUnionZ compactOpenPUnionX

/-- `closedPoints CounterexampleSpaceX` is not dense in `patchTopology CounterexampleSpaceX`,
witnessed by the patch-open singleton `{z}` (`subfit.tex:1076–1077`). -/
theorem not_dense_patchTopology_closedPoints :
    ¬ @Dense CounterexampleSpaceX (patchTopology CounterexampleSpaceX)
      (closedPoints CounterexampleSpaceX) := by
  intro hdense
  have hne : (({ptZ} : Set CounterexampleSpaceX) ∩ closedPoints CounterexampleSpaceX).Nonempty :=
    (@dense_iff_inter_open CounterexampleSpaceX (patchTopology CounterexampleSpaceX) _).mp hdense
      {ptZ} isOpen_patchTopology_singleton_ptZ (Set.singleton_nonempty ptZ)
  obtain ⟨q, hqz, hqcl⟩ := hne
  rw [Set.mem_singleton_iff] at hqz
  exact ptZ_notMem_closedPoints (hqz ▸ hqcl)

/-- First piece `V = P ∪ {x}` in the compact open cover `X = V ∪ W` (`subfit.tex:1079`). -/
abbrev openV : TopologicalSpace.CompactOpens CounterexampleSpaceX := compactOpenPUnionX

/-- Second piece `W = P ∪ {y, z}` in the compact open cover `X = V ∪ W` (`subfit.tex:1079`). -/
abbrev openW : TopologicalSpace.CompactOpens CounterexampleSpaceX := compactOpenPUnionYZ

/-- `openV` is a compact subspace of `CounterexampleSpaceX`. -/
instance instCompactSpaceOpenV : CompactSpace openV :=
  isCompact_iff_compactSpace.mp openV.isCompact

/-- `openW` is a compact subspace of `CounterexampleSpaceX`. -/
instance instCompactSpaceOpenW : CompactSpace openW :=
  isCompact_iff_compactSpace.mp openW.isCompact

/-- `CounterexampleSpaceX` is covered by `V = P ∪ {x}` and `W = P ∪ {y, z}` (`subfit.tex:1079`). -/
theorem openV_sup_openW : openV ⊔ openW = ⊤ := by
  ext q
  simp only [TopologicalSpace.CompactOpens.coe_sup, Set.mem_union, coe_compactOpenPUnionX,
    coe_compactOpenPUnionYZ, TopologicalSpace.CompactOpens.coe_top, Set.mem_univ, iff_true]
  rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY q with ⟨n, rfl⟩ | rfl | rfl | rfl <;>
    simp [setP]

/-- `openV = P ∪ {x}` is a $T_1$ subspace of `CounterexampleSpaceX`. -/
instance instT1SpaceOpenV : T1Space openV where
  t1 q := by
    have hq_cl : IsClosed ({q.1} : Set CounterexampleSpaceX) := by
      rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY q.1 with ⟨n, hqn⟩ | hqx | hqz | hqy
      · rw [hqn, ← isOpen_compl_iff, isOpen_iff]; simp
      · rw [hqx, ← isOpen_compl_iff, isOpen_iff]; simp
      · exfalso; rcases q.2 with ⟨n, hn⟩ | hx
        · simp [hqz] at hn
        · simp [hqz] at hx
      · exfalso; rcases q.2 with ⟨n, hn⟩ | hx
        · simp [hqy] at hn
        · simp [hqy] at hx
    have hpre : ((↑) : openV → CounterexampleSpaceX) ⁻¹' {q.1} = ({q} : Set openV) := by
      ext r; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    rw [← hpre]
    exact hq_cl.preimage continuous_subtype_val

/-- Every point of `openV` is closed, so `closedPoints openV` is patch-dense in `openV`. -/
theorem dense_patchTopology_closedPoints_openV :
    @Dense openV (patchTopology openV) (closedPoints openV) := by
  rw [closedPoints_eq_univ]
  exact @dense_univ openV (patchTopology openV)

/-- `TopologicalSpace.CompactOpens openV` is join-subfit (`subfit.tex:1079–1080`). -/
theorem isJoinSubfit_compactOpens_openV :
    Order.IsJoinSubfit (TopologicalSpace.CompactOpens openV) := by
  let ptXV : openV := ⟨ptX, Or.inr rfl⟩
  let ptPV : ℕ → openV := fun n ↦ ⟨ptP n, Or.inl ⟨n, rfl⟩⟩
  have hVemb : Topology.IsOpenEmbedding ((↑) : openV → CounterexampleSpaceX) :=
    openV.isOpen.isOpenEmbedding_subtypeVal
  have sep_of_ne_ptXV :
      ∀ {A B : TopologicalSpace.CompactOpens openV} (r : openV),
        r ≠ ptXV → r ∈ A → r ∉ B →
        ∃ C : TopologicalSpace.CompactOpens openV, A ⊔ C = ⊤ ∧ B ⊔ C ≠ ⊤ := by
    intro A B r hrX hrA hrnB
    have hopen : IsOpen ({r} : Set openV)ᶜ := (isClosed_singleton (x := r)).isOpen_compl
    have hcomp : IsCompact ({r} : Set openV)ᶜ := by
      rw [hVemb.isInducing.isCompact_iff, isCompact_iff]
      exact Or.inr (Or.inl ⟨ptXV, fun h ↦ hrX h.symm, rfl⟩)
    let C : TopologicalSpace.CompactOpens openV := ⟨⟨{r}ᶜ, hcomp⟩, hopen⟩
    refine ⟨C, ?_, fun htop ↦ ?_⟩
    · ext s
      change s ∈ (A : Set openV) ∨ s ∈ ({r} : Set openV)ᶜ ↔ s ∈ (Set.univ : Set openV)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      by_cases hsr : s = r
      · exact Or.inl (hsr ▸ hrA)
      · exact Or.inr hsr
    · have hmem : r ∈ ((B ⊔ C : TopologicalSpace.CompactOpens openV) : Set openV) := by
        rw [htop]; trivial
      exact hmem.elim hrnB (fun hnr ↦ hnr rfl)
  rw [Order.isJoinSubfit_iff_exists_sup_eq_top_and_ne_top]
  intro A B hAB
  obtain ⟨q, hqA, hqnB⟩ := Set.not_subset.mp hAB
  by_cases hqX : q = ptXV
  · subst hqX
    let A' : Set CounterexampleSpaceX := ((↑) : openV → CounterexampleSpaceX) '' (A : Set openV)
    let B' : Set CounterexampleSpaceX := ((↑) : openV → CounterexampleSpaceX) '' (B : Set openV)
    have hA'fin : {n : ℕ | ptP n ∉ A'}.Finite :=
      (isOpen_iff.mp (hVemb.isOpenMap _ A.isOpen)).2 (Or.inl ⟨ptXV, hqA, rfl⟩)
    have hB'subV : B' ⊆ (openV : Set CounterexampleSpaceX) := by
      rintro _ ⟨r, _, rfl⟩; exact r.2
    have hB'fin : B'.Finite := by
      refine (isCompact_iff.mp (hVemb.isInducing.isCompact_iff.mp B.isCompact)).resolve_right ?_
      rintro (hx | hz | hy)
      · obtain ⟨r, hrB, hrval⟩ := hx
        exact hqnB ((Subtype.ext hrval : r = ptXV) ▸ hrB)
      · rcases hB'subV hz with ⟨n, hn⟩ | hx
        · simp at hn
        · simp at hx
      · rcases hB'subV hy with ⟨n, hn⟩ | hx
        · simp at hn
        · simp at hx
    have hnonempty :
        (({n : ℕ | ptP n ∉ A'} ∪ {n : ℕ | ptP n ∈ B'})ᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      intro huniv
      exact Set.infinite_univ
        (huniv ▸ hA'fin.union (hB'fin.preimage fun _ _ _ _ h ↦ ptP_inj.mp h))
    obtain ⟨n, hn⟩ := hnonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    obtain ⟨r, hrA, hrval⟩ := hn.1
    exact sep_of_ne_ptXV (ptPV n) (fun h ↦ ptP_ne_ptX n (congr_arg Subtype.val h))
      ((Subtype.ext hrval : r = ptPV n) ▸ hrA) (fun hmem ↦ hn.2 ⟨ptPV n, hmem, rfl⟩)
  · exact sep_of_ne_ptXV q hqX hqA hqnB

private lemma compactOpensOrderIsoJoinSemilatticeDual_openW :
    compactOpensOrderIsoJoinSemilatticeDual openW = dualElemA := by
  apply OrderDual.ofDual.injective
  ext n
  rcases n with _ | _ | _ | n <;>
    simp [compactOpensOrderIsoJoinSemilatticeDual, dualElemA, elemA, openW, setP]

private lemma symm_apply_le_openW {a : Set.Iic dualElemA} :
    ((compactOpensOrderIsoJoinSemilatticeDual.symm a.1 :
      TopologicalSpace.CompactOpens CounterexampleSpaceX) : Set CounterexampleSpaceX) ⊆
      (openW : Set CounterexampleSpaceX) := by
  change compactOpensOrderIsoJoinSemilatticeDual.symm a.1 ≤ openW
  rw [← compactOpensOrderIsoJoinSemilatticeDual.le_iff_le,
    compactOpensOrderIsoJoinSemilatticeDual.apply_symm_apply,
    compactOpensOrderIsoJoinSemilatticeDual_openW]
  exact a.2

/-- `TopologicalSpace.CompactOpens openW` is order-isomorphic to `Set.Iic dualElemA`. -/
def compactOpensOpenWOrderIso :
    TopologicalSpace.CompactOpens openW ≃o Set.Iic dualElemA where
  toFun U :=
    let U' : TopologicalSpace.CompactOpens CounterexampleSpaceX :=
      U.map (↑) continuous_subtype_val openW.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
    ⟨compactOpensOrderIsoJoinSemilatticeDual U', by
      have hle : U' ≤ openW := by rintro _ ⟨r, _, rfl⟩; exact r.2
      rw [← compactOpensOrderIsoJoinSemilatticeDual_openW]
      exact compactOpensOrderIsoJoinSemilatticeDual.monotone hle⟩
  invFun a :=
    let U' := compactOpensOrderIsoJoinSemilatticeDual.symm a.1
    have hWemb : Topology.IsOpenEmbedding ((↑) : openW → CounterexampleSpaceX) :=
      openW.isOpen.isOpenEmbedding_subtypeVal
    ⟨⟨((↑) : openW → CounterexampleSpaceX) ⁻¹' (U' : Set CounterexampleSpaceX), by
        rw [hWemb.isInducing.isCompact_iff,
          Set.image_preimage_eq_of_subset fun q hqU' ↦ ⟨⟨q, symm_apply_le_openW hqU'⟩, rfl⟩]
        exact U'.isCompact⟩,
      U'.isOpen.preimage continuous_subtype_val⟩
  left_inv U := by ext r; simp [TopologicalSpace.CompactOpens.coe_map]
  right_inv a := by
    apply Subtype.ext
    have hmap :
        (TopologicalSpace.CompactOpens.map (↑) continuous_subtype_val
          openW.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
          ⟨⟨((↑) : openW → CounterexampleSpaceX) ⁻¹'
              (compactOpensOrderIsoJoinSemilatticeDual.symm a.1 :
                Set CounterexampleSpaceX),
            by
              have hcomp : IsCompact (((↑) : openW → CounterexampleSpaceX) ''
                  (((↑) : openW → CounterexampleSpaceX) ⁻¹'
                    (compactOpensOrderIsoJoinSemilatticeDual.symm a.1 :
                      Set CounterexampleSpaceX))) := by
                rw [Set.image_preimage_eq_of_subset
                  (fun q hqU' ↦ ⟨⟨q, symm_apply_le_openW hqU'⟩, rfl⟩)]
                exact (compactOpensOrderIsoJoinSemilatticeDual.symm a.1).isCompact
              exact openW.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff.mpr hcomp⟩,
            (compactOpensOrderIsoJoinSemilatticeDual.symm a.1).isOpen.preimage
              continuous_subtype_val⟩) =
          compactOpensOrderIsoJoinSemilatticeDual.symm a.1 := by
      ext q
      simp only [TopologicalSpace.CompactOpens.coe_map, TopologicalSpace.CompactOpens.coe_mk,
        TopologicalSpace.Compacts.coe_mk]
      rw [Set.image_preimage_eq_of_subset
        (s := (compactOpensOrderIsoJoinSemilatticeDual.symm a.1 : Set CounterexampleSpaceX))
        (f := ((↑) : openW → CounterexampleSpaceX))
        fun q hqU' ↦ ⟨⟨q, symm_apply_le_openW hqU'⟩, rfl⟩]
    change compactOpensOrderIsoJoinSemilatticeDual _ = a.1
    rw [hmap, compactOpensOrderIsoJoinSemilatticeDual.apply_symm_apply]
  map_rel_iff' {U V} := by
    have hWemb := openW.isOpen.isOpenEmbedding_subtypeVal
    change compactOpensOrderIsoJoinSemilatticeDual
        (U.map (↑) continuous_subtype_val hWemb.isOpenMap) ≤
      compactOpensOrderIsoJoinSemilatticeDual
        (V.map (↑) continuous_subtype_val hWemb.isOpenMap) ↔ U ≤ V
    rw [compactOpensOrderIsoJoinSemilatticeDual.le_iff_le]
    change (((↑) : openW → CounterexampleSpaceX) '' (U : Set openW)) ⊆
      (((↑) : openW → CounterexampleSpaceX) '' (V : Set openW)) ↔
      (U : Set openW) ⊆ (V : Set openW)
    rw [Set.image_subset_image_iff Subtype.val_injective]

/-- `TopologicalSpace.CompactOpens openW` is join-subfit (`subfit.tex:1079–1080`). -/
theorem isJoinSubfit_compactOpens_openW :
    Order.IsJoinSubfit (TopologicalSpace.CompactOpens openW) := by
  rw [PaperLib.OrderIso.isJoinSubfit_iff compactOpensOpenWOrderIso, Order.isJoinSubfit_Iic_iff]
  exact isJoinSubfitElem_dualElemA

/-- The closed points of `openW = P ∪ {y, z}` are `P ∪ {y}`. -/
theorem closedPoints_openW_eq :
    closedPoints openW =
      Set.range (fun n : ℕ ↦ (⟨ptP n, Or.inl ⟨n, rfl⟩⟩ : openW)) ∪
        {⟨ptY, Or.inr (Or.inl rfl)⟩} := by
  ext r
  rw [mem_closedPoints_iff, ← isOpen_compl_iff]
  have hWemb : Topology.IsOpenEmbedding ((↑) : openW → CounterexampleSpaceX) :=
    openW.isOpen.isOpenEmbedding_subtypeVal
  have isClosed_of_val : ∀ s : openW, IsClosed ({s.1} : Set CounterexampleSpaceX) →
      IsClosed ({s} : Set openW) := fun s hs ↦ by
    have hpre : ((↑) : openW → CounterexampleSpaceX) ⁻¹' {s.1} = ({s} : Set openW) := by
      ext t; simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff]
    rw [← hpre]; exact hs.preimage continuous_subtype_val
  rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY r.1 with ⟨n, hrn⟩ | hrx | hrz | hry
  · rw [(Subtype.ext hrn : r = ⟨ptP n, Or.inl ⟨n, rfl⟩⟩)]
    have hcl : IsClosed ({(⟨ptP n, Or.inl ⟨n, rfl⟩⟩ : openW)} : Set openW) :=
      isClosed_of_val _ (by rw [← isOpen_compl_iff, isOpen_iff]; simp)
    simp [hcl.isOpen_compl]
  · exfalso
    rcases r.2 with ⟨n, hn⟩ | h1
    · exact ptP_ne_ptX n (hn.trans hrx)
    · rcases h1 with h1 | h2
      · rw [hrx] at h1; exact absurd h1 ptX_ne_ptY
      · rw [hrx] at h2; exact absurd h2 (by simp)
  · rw [(Subtype.ext hrz : r = ⟨ptZ, Or.inr (Or.inr rfl)⟩)]
    have hnot : ¬ IsOpen ({(⟨ptZ, Or.inr (Or.inr rfl)⟩ : openW)} : Set openW)ᶜ := by
      intro hopen
      have himg_open : IsOpen (((↑) : openW → CounterexampleSpaceX) ''
          ({(⟨ptZ, Or.inr (Or.inr rfl)⟩ : openW)} : Set openW)ᶜ) := hWemb.isOpenMap _ hopen
      have hy_in : ptY ∈ ((↑) : openW → CounterexampleSpaceX) ''
          ({(⟨ptZ, Or.inr (Or.inr rfl)⟩ : openW)} : Set openW)ᶜ :=
        ⟨⟨ptY, Or.inr (Or.inl rfl)⟩, fun h ↦ ptY_ne_ptZ (congr_arg Subtype.val h), rfl⟩
      obtain ⟨s, hsn, hsval⟩ := (isOpen_iff.mp himg_open).1 hy_in
      exact hsn (Subtype.ext hsval)
    simp only [hnot, false_iff, Set.mem_union, Set.mem_range, Subtype.ext_iff,
      Set.mem_singleton_iff, not_or, not_exists]
    exact ⟨fun x h ↦ ptP_ne_ptZ x (Subtype.ext h), fun h ↦ ptZ_ne_ptY (Subtype.ext h)⟩
  · rw [(Subtype.ext hry : r = ⟨ptY, Or.inr (Or.inl rfl)⟩)]
    have hcl : IsClosed ({(⟨ptY, Or.inr (Or.inl rfl)⟩ : openW)} : Set openW) :=
      isClosed_of_val _ (by rw [← isOpen_compl_iff, isOpen_iff]; simp)
    simp [hcl.isOpen_compl]

private lemma cofinite_p_of_isOpen_patchTopology_openW {U : Set openW}
    (hU : IsOpen[patchTopology openW] U)
    (hz : (⟨ptZ, Or.inr (Or.inr rfl)⟩ : openW) ∈ U) :
    {n : ℕ | (⟨ptP n, Or.inl ⟨n, rfl⟩⟩ : openW) ∉ U}.Finite := by
  have hWemb : Topology.IsOpenEmbedding ((↑) : openW → CounterexampleSpaceX) :=
    openW.isOpen.isOpenEmbedding_subtypeVal
  induction hU with
  | basic S hS =>
    obtain ⟨A, B, rfl⟩ := hS
    have hAfin : {n : ℕ | (⟨ptP n, Or.inl ⟨n, rfl⟩⟩ : openW) ∉ (A : Set openW)}.Finite := by
      refine ((isOpen_iff.mp (hWemb.isOpenMap _ A.isOpen)).2
        (Or.inr (Or.inl ⟨_, hz.1, rfl⟩))).subset fun n hn ⟨s, hsA, hsval⟩ ↦ ?_
      exact hn ((Subtype.ext hsval : s = ⟨ptP n, Or.inl ⟨n, rfl⟩⟩) ▸ hsA)
    have hB'open : IsOpen (((↑) : openW → CounterexampleSpaceX) '' (B : Set openW)) :=
      hWemb.isOpenMap _ B.isOpen
    have hy_not_B : (⟨ptY, Or.inr (Or.inl rfl)⟩ : openW) ∉ (B : Set openW) := fun hyB ↦ by
      obtain ⟨s, hsB, hsval⟩ :=
        (isOpen_iff.mp hB'open).1 ⟨⟨ptY, Or.inr (Or.inl rfl)⟩, hyB, rfl⟩
      exact hz.2 ((Subtype.ext hsval : s = ⟨ptZ, Or.inr (Or.inr rfl)⟩) ▸ hsB)
    have hB'fin : (((↑) : openW → CounterexampleSpaceX) '' (B : Set openW)).Finite := by
      refine (isCompact_iff.mp (hWemb.isInducing.isCompact_iff.mp B.isCompact)).resolve_right ?_
      rintro (hx | hz' | hy)
      · obtain ⟨s, _, hsval⟩ := hx
        rcases s.2 with ⟨n, hn⟩ | hy' | hz'
        · simp [hsval] at hn
        · simp [hsval] at hy'
        · simp [hsval] at hz'
      · obtain ⟨s, hsB, hsval⟩ := hz'
        exact hz.2 ((Subtype.ext hsval : s = ⟨ptZ, Or.inr (Or.inr rfl)⟩) ▸ hsB)
      · obtain ⟨s, hsB, hsval⟩ := hy
        exact hy_not_B ((Subtype.ext hsval : s = ⟨ptY, Or.inr (Or.inl rfl)⟩) ▸ hsB)
    have hBfin : (B : Set openW).Finite :=
      Set.preimage_image_eq (B : Set openW) Subtype.val_injective ▸
        hB'fin.preimage Subtype.val_injective.injOn
    have hBpfin : {n : ℕ | (⟨ptP n, Or.inl ⟨n, rfl⟩⟩ : openW) ∈ (B : Set openW)}.Finite :=
      hBfin.preimage fun a _ b _ h ↦ ptP_inj.mp (Subtype.ext_iff.mp h)
    refine (hAfin.union hBpfin).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, not_and, not_not] at hn
    by_cases hmemA : (⟨ptP n, Or.inl ⟨n, rfl⟩⟩ : openW) ∈ (A : Set openW)
    · exact Or.inr (hn hmemA)
    · exact Or.inl hmemA
  | univ => simp
  | inter S T _ _ ihS ihT =>
    refine ((ihS hz.1).union (ihT hz.2)).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, not_and_or] at hn; exact hn
  | sUnion 𝒮 _ ih =>
    obtain ⟨S, hS𝒮, hzS⟩ := hz
    exact (ih S hS𝒮 hzS).subset fun n hn hmemS ↦ hn ⟨S, hS𝒮, hmemS⟩

/-- `closedPoints openW` is dense in `patchTopology openW` (`subfit.tex:1081`). -/
theorem dense_patchTopology_closedPoints_openW :
    @Dense openW (patchTopology openW) (closedPoints openW) := by
  rw [@dense_iff_inter_open openW (patchTopology openW) _]
  intro U hU ⟨r, hrU⟩
  rw [closedPoints_openW_eq]
  rcases eq_ptP_or_eq_ptX_or_eq_ptZ_or_eq_ptY r.1 with ⟨n, hrn⟩ | hrx | hrz | hry
  · refine ⟨r, hrU, Or.inl ⟨n, (Subtype.ext hrn : r = ⟨ptP n, Or.inl ⟨n, rfl⟩⟩).symm⟩⟩
  · exfalso
    rcases r.2 with ⟨n, hn⟩ | hy | hz
    · simp [hrx] at hn
    · simp [hrx] at hy
    · simp [hrx] at hz
  · have hreq : r = ⟨ptZ, Or.inr (Or.inr rfl)⟩ := Subtype.ext hrz
    have hfin := cofinite_p_of_isOpen_patchTopology_openW hU (hreq ▸ hrU)
    have hne : (({n : ℕ | (⟨ptP n, Or.inl ⟨n, rfl⟩⟩ : openW) ∉ U})ᶜ).Nonempty := by
      rw [Set.nonempty_compl]
      intro huniv
      exact Set.infinite_univ (huniv ▸ hfin)
    obtain ⟨n, hn⟩ := hne
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hn
    exact ⟨⟨ptP n, Or.inl ⟨n, rfl⟩⟩, hn, Or.inl ⟨n, rfl⟩⟩
  · refine ⟨r, hrU, Or.inr (Subtype.ext hry)⟩

end CounterexampleSpaceX
end SubfitCounterexample

/-- Summary theorem from Section 5 of `arXiv:2404.06071` (`subfit.tex:1027–1081`):
there exists a compact, $T_0$, compactly based space `X` covered by two compact open subsets
`V, W` whose compact-open join-semilattices are join-subfit, whereas `CompactOpens X` is not
join-subfit and its join-subfit elements do not form an order ideal. -/
theorem exists_compact_t0_prespectral_not_isJoinSubfit_compactOpens_cover :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : T0Space X)
      (_ : PrespectralSpace X) (V W : TopologicalSpace.CompactOpens X),
      let _ : CompactSpace V := isCompact_iff_compactSpace.mp V.isCompact
      let _ : CompactSpace W := isCompact_iff_compactSpace.mp W.isCompact
      V ⊔ W = ⊤ ∧
      Order.IsJoinSubfit (TopologicalSpace.CompactOpens V) ∧
      Order.IsJoinSubfit (TopologicalSpace.CompactOpens W) ∧
      ¬ Order.IsJoinSubfit (TopologicalSpace.CompactOpens X) ∧
      ¬ Order.IsIdeal {U : TopologicalSpace.CompactOpens X | Order.IsJoinSubfitElem U} :=
  ⟨SubfitCounterexample.CounterexampleSpaceX, inferInstance, inferInstance, inferInstance,
    inferInstance, SubfitCounterexample.CounterexampleSpaceX.openV,
    SubfitCounterexample.CounterexampleSpaceX.openW,
    SubfitCounterexample.CounterexampleSpaceX.openV_sup_openW,
    SubfitCounterexample.CounterexampleSpaceX.isJoinSubfit_compactOpens_openV,
    SubfitCounterexample.CounterexampleSpaceX.isJoinSubfit_compactOpens_openW,
    SubfitCounterexample.CounterexampleSpaceX.not_isJoinSubfit_compactOpens,
    SubfitCounterexample.CounterexampleSpaceX.not_isIdeal_setOf_isJoinSubfitElem_compactOpens⟩

end Topology

end Papers.arxiv_2404_06071
