module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Can Dalkiran and Murad Özkoç, "On
   e*-topological Rings", arXiv:2402.16813 (2024-02-26), https://arxiv.org/abs/2402.16813.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.GeneralizedOpen.DeltaOpen
public import PaperLib.Topology.GeneralizedOpen.DeltaPreopen
public import PaperLib.Topology.GeneralizedOpen.EStarOpen
public import PaperLib.Topology.GeneralizedOpen.Preopen
public import Mathlib.Topology.Instances.ZMod

/-!
# Core Definitions: β-Topological Rings and e*-Topological Rings

This module formalizes the foundational definitions, hierarchy implications, and basic examples
from Sections 2–4 of Can Dalkiran and Murad Özkoç, *On $e^*$-topological Rings*
(`arXiv:2402.16813`, 2024-02-26), building on `PaperLib.Topology.GeneralizedOpen`:

1. **Open-neighborhood characterization of topological rings**:
   `Papers.arxiv_2402_16813.isTopologicalRing_iff_nhds` shows that `IsTopologicalRing R` on a
   `NonUnitalNonAssocRing R` coincides with the three open-set neighborhood conditions for addition,
   negation, and multiplication.
2. **$\beta$-topological rings**: `Papers.arxiv_2402_16813.IsBetaTopologicalRing R` replaces open
   neighborhoods by $\beta$-open (`TopologicalSpace.IsBetaOpen`) neighborhoods, together with
   `Papers.arxiv_2402_16813.isBetaTopologicalRing_iff` and the hierarchy instance
   `Papers.arxiv_2402_16813.IsTopologicalRing.toIsBetaTopologicalRing`.
3. **$e^*$-topological rings**: `Papers.arxiv_2402_16813.IsEStarTopologicalRing R` replaces open
   neighborhoods by $e^*$-open (`TopologicalSpace.IsEStarOpen`) neighborhoods, together with
   `Papers.arxiv_2402_16813.isEStarTopologicalRing_iff` and the hierarchy instances
   `Papers.arxiv_2402_16813.IsBetaTopologicalRing.toIsEStarTopologicalRing` and
   `Papers.arxiv_2402_16813.isEStarTopologicalRing_of_isTopologicalRing`.
4. **Basic examples and unital rings**: Euclidean $\mathbb{R}$
   (`Papers.arxiv_2402_16813.isEStarTopologicalRing_real`), arbitrary discrete rings
   (`isEStarTopologicalRing_of_discreteTopology`), and discrete modular rings
   $\mathbb{Z}/n\mathbb{Z}$ (`Papers.arxiv_2402_16813.isEStarTopologicalRing_zmod`) illustrating
   $e^*$-topological rings with unity (`[Ring R] [IsEStarTopologicalRing R]`, with unit group
   $R^*$ represented by `Rˣ`).

Note that $e^*$-continuity and its pointwise neighborhood characterization from Section 2 are
already provided in `PaperLib.Topology.GeneralizedOpen` as
`TopologicalSpace.EStarContinuous` and `TopologicalSpace.eStarContinuous_iff_forall_exists`.

## Main declarations

- `Papers.arxiv_2402_16813.isTopologicalRing_iff_nhds`: open-neighborhood equivalence for
  `IsTopologicalRing`.
- `Papers.arxiv_2402_16813.IsBetaTopologicalRing`,
  `Papers.arxiv_2402_16813.isBetaTopologicalRing_iff`:
  $\beta$-topological rings and their unfolding lemma.
- `Papers.arxiv_2402_16813.IsTopologicalRing.toIsBetaTopologicalRing`,
  `Papers.arxiv_2402_16813.isBetaTopologicalRing_of_isTopologicalRing`: every topological ring is a
  $\beta$-topological ring.
- `Papers.arxiv_2402_16813.IsEStarTopologicalRing`,
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_iff`:
  $e^*$-topological rings and their unfolding lemma.
- `Papers.arxiv_2402_16813.IsBetaTopologicalRing.toIsEStarTopologicalRing`,
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_of_isBetaTopologicalRing`,
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_of_isTopologicalRing`: every $\beta$-topological
  ring (and hence every topological ring) is an $e^*$-topological ring.
- `Papers.arxiv_2402_16813.isEStarTopologicalRing_real`: $(\mathbb{R}, +, \cdot)$ with the
  Euclidean topology is an $e^*$-topological ring.
- `Papers.arxiv_2402_16813.isEStarTopologicalRing_of_discreteTopology`: every discrete ring is an
  $e^*$-topological ring.
- `Papers.arxiv_2402_16813.isEStarTopologicalRing_zmod`: $\mathbb{Z}/n\mathbb{Z}$ with the discrete
  topology is an $e^*$-topological ring with unity.

## Source correspondence

- Source file: `main.tex` (`arXiv:2402.16813`, 2024-02-26).
- Section 2 (`Preliminaries`, Definition 2.1, L95–103):
  `Papers.arxiv_2402_16813.isTopologicalRing_iff_nhds`.
- Section 2 (`Preliminaries`, Definition 2.2, L105–113):
  `Papers.arxiv_2402_16813.IsBetaTopologicalRing`,
  `Papers.arxiv_2402_16813.isBetaTopologicalRing_iff`,
  `Papers.arxiv_2402_16813.IsTopologicalRing.toIsBetaTopologicalRing`,
  `Papers.arxiv_2402_16813.isBetaTopologicalRing_of_isTopologicalRing`.
- Section 2 (`Preliminaries`, Definition & Lemma, L115–121):
  `TopologicalSpace.EStarContinuous` and `TopologicalSpace.eStarContinuous_iff_forall_exists` in
  `PaperLib.Topology.GeneralizedOpen`.
- Section 3 (Definition 3.1, L133–141): `Papers.arxiv_2402_16813.IsEStarTopologicalRing`,
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_iff`.
- Section 3 (Remark 3.2, L143–145):
  `Papers.arxiv_2402_16813.IsBetaTopologicalRing.toIsEStarTopologicalRing`,
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_of_isBetaTopologicalRing`,
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_of_isTopologicalRing`.
- Section 3 (Examples 3.4 & 3.5, L182–186):
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_real`,
  `Papers.arxiv_2402_16813.isEStarTopologicalRing_of_discreteTopology`.
- Section 4 (Definition 4.2, L326–327): an $e^*$-topological ring with unity is expressed as
  `[TopologicalSpace R] [Ring R] [IsEStarTopologicalRing R]` with unit group `Rˣ` (or
  `{r : R | IsUnit r}`), illustrated by `Papers.arxiv_2402_16813.isEStarTopologicalRing_zmod`.
-/

@[expose] public section

namespace Papers.arxiv_2402_16813

open Set TopologicalSpace
open scoped Pointwise

section TopologicalRingEquiv

private lemma continuous_binop_iff_forall_isOpen {R : Type*} [TopologicalSpace R]
    (op : R → R → R) :
    Continuous (fun p : R × R ↦ op p.1 p.2) ↔
      ∀ x y : R, ∀ W : Set R, IsOpen W → op x y ∈ W →
        ∃ U V : Set R, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧ Set.image2 op U V ⊆ W := by
  constructor
  · intro hcont x y W hW hxy
    have hpre : IsOpen ((fun p : R × R ↦ op p.1 p.2) ⁻¹' W) := hW.preimage hcont
    obtain ⟨U, V, hU, hV, hxU, hyV, hsub⟩ := isOpen_prod_iff.mp hpre x y hxy
    exact ⟨U, V, hU, hxU, hV, hyV, image2_subset_iff.mpr fun a ha b hb ↦ hsub (mk_mem_prod ha hb)⟩
  · intro h
    rw [continuous_def]
    intro W hW
    rw [isOpen_prod_iff]
    intro x y hxy
    obtain ⟨U, V, hU, hxU, hV, hyV, hsub⟩ := h x y W hW hxy
    exact ⟨U, V, hU, hV, hxU, hyV, fun p hp ↦ hsub (mem_image2_of_mem hp.1 hp.2)⟩

/-- A ring equipped with a topology is a topological ring (`IsTopologicalRing`) if and only if
addition, negation, and multiplication satisfy the open-set neighborhood conditions:
1. for all $x, y \in R$ and every open set $W$ with $x + y \in W$, there exist open sets
   $U, V \subseteq R$ with $x \in U$, $y \in V$, and $U + V \subseteq W$;
2. for every $x \in R$ and every open set $V$ with $-x \in V$, there exists an open set
   $U \subseteq R$ with $x \in U$ and $-U \subseteq V$;
3. for all $x, y \in R$ and every open set $W$ with $xy \in W$, there exist open sets
   $U, V \subseteq R$ with $x \in U$, $y \in V$, and $UV \subseteq W$. -/
theorem isTopologicalRing_iff_nhds {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] :
    IsTopologicalRing R ↔
      (∀ x y : R, ∀ W : Set R, IsOpen W → x + y ∈ W →
        ∃ U V : Set R, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧ U + V ⊆ W) ∧
      (∀ x : R, ∀ V : Set R, IsOpen V → -x ∈ V →
        ∃ U : Set R, IsOpen U ∧ x ∈ U ∧ -U ⊆ V) ∧
      (∀ x y : R, ∀ W : Set R, IsOpen W → x * y ∈ W →
        ∃ U V : Set R, IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ y ∈ V ∧ U * V ⊆ W) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have hadd : Continuous (fun p : R × R ↦ p.1 + p.2) := continuous_add
      simpa only [Set.image2_add] using (continuous_binop_iff_forall_isOpen (· + ·)).mp hadd
    · intro x V hV hxV
      refine ⟨(fun a : R ↦ -a) ⁻¹' V, hV.preimage continuous_neg, hxV, ?_⟩
      intro y hy
      simpa only [Set.mem_neg, Set.mem_preimage, neg_neg] using hy
    · have hmul : Continuous (fun p : R × R ↦ p.1 * p.2) := continuous_mul
      simpa only [Set.image2_mul] using (continuous_binop_iff_forall_isOpen (· * ·)).mp hmul
  · rintro ⟨hadd, hneg, hmul⟩
    have hcAdd : ContinuousAdd R := ⟨(continuous_binop_iff_forall_isOpen (· + ·)).mpr <| by
      simpa only [Set.image2_add] using hadd⟩
    have hcNeg : ContinuousNeg R := ⟨by
      rw [continuous_def]
      intro V hV
      rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨U, hU, hxU, hsub⟩ := hneg x V hV hx
      refine ⟨U, fun a ha ↦ hsub (Set.neg_mem_neg.mpr ha), hU, hxU⟩⟩
    have hcMul : ContinuousMul R := ⟨(continuous_binop_iff_forall_isOpen (· * ·)).mpr <| by
      simpa only [Set.image2_mul] using hmul⟩
    exact { toContinuousAdd := hcAdd, toContinuousMul := hcMul, toContinuousNeg := hcNeg }

end TopologicalRingEquiv

section BetaTopologicalRing

/-- A ring $(R, +, \cdot)$ equipped with a topology is a **$\beta$-topological ring** if:
1. for all $x, y \in R$ and every open set $W$ with $x + y \in W$, there exist $\beta$-open sets
   $U, V \subseteq R$ with $x \in U$, $y \in V$, and $U + V \subseteq W$;
2. for every $x \in R$ and every open set $V$ with $-x \in V$, there exists a $\beta$-open set
   $U \subseteq R$ with $x \in U$ and $-U \subseteq V$;
3. for all $x, y \in R$ and every open set $W$ with $xy \in W$, there exist $\beta$-open sets
   $U, V \subseteq R$ with $x \in U$, $y \in V$, and $UV \subseteq W$. -/
class IsBetaTopologicalRing (R : Type*) [TopologicalSpace R] [NonUnitalNonAssocRing R] : Prop where
  /-- For all $x, y \in R$ and every open neighborhood $W$ of $x + y$, there exist $\beta$-open
  neighborhoods $U$ of $x$ and $V$ of $y$ such that $U + V \subseteq W$. -/
  exists_betaOpen_add :
    ∀ x y : R, ∀ W : Set R, IsOpen W → x + y ∈ W →
      ∃ U V : Set R, IsBetaOpen U ∧ x ∈ U ∧ IsBetaOpen V ∧ y ∈ V ∧ U + V ⊆ W
  /-- For every $x \in R$ and every open neighborhood $V$ of $-x$, there exists a $\beta$-open
  neighborhood $U$ of $x$ such that $-U \subseteq V$. -/
  exists_betaOpen_neg :
    ∀ x : R, ∀ V : Set R, IsOpen V → -x ∈ V →
      ∃ U : Set R, IsBetaOpen U ∧ x ∈ U ∧ -U ⊆ V
  /-- For all $x, y \in R$ and every open neighborhood $W$ of $xy$, there exist $\beta$-open
  neighborhoods $U$ of $x$ and $V$ of $y$ such that $UV \subseteq W$. -/
  exists_betaOpen_mul :
    ∀ x y : R, ∀ W : Set R, IsOpen W → x * y ∈ W →
      ∃ U V : Set R, IsBetaOpen U ∧ x ∈ U ∧ IsBetaOpen V ∧ y ∈ V ∧ U * V ⊆ W

/-- Unfolding characterization of `Papers.arxiv_2402_16813.IsBetaTopologicalRing`. -/
@[grind =]
lemma isBetaTopologicalRing_iff {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] :
    IsBetaTopologicalRing R ↔
      (∀ x y : R, ∀ W : Set R, IsOpen W → x + y ∈ W →
        ∃ U V : Set R, IsBetaOpen U ∧ x ∈ U ∧ IsBetaOpen V ∧ y ∈ V ∧ U + V ⊆ W) ∧
      (∀ x : R, ∀ V : Set R, IsOpen V → -x ∈ V →
        ∃ U : Set R, IsBetaOpen U ∧ x ∈ U ∧ -U ⊆ V) ∧
      (∀ x y : R, ∀ W : Set R, IsOpen W → x * y ∈ W →
        ∃ U V : Set R, IsBetaOpen U ∧ x ∈ U ∧ IsBetaOpen V ∧ y ∈ V ∧ U * V ⊆ W) :=
  ⟨fun h ↦ ⟨h.exists_betaOpen_add, h.exists_betaOpen_neg, h.exists_betaOpen_mul⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every topological ring is a $\beta$-topological ring. -/
instance (priority := 100) IsTopologicalRing.toIsBetaTopologicalRing
    {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [h : IsTopologicalRing R] :
    IsBetaTopologicalRing R := by
  obtain ⟨hadd, hneg, hmul⟩ := isTopologicalRing_iff_nhds.mp h
  refine ⟨?_, ?_, ?_⟩
  · intro x y W hW hxy
    obtain ⟨U, V, hU, hxU, hV, hyV, hsub⟩ := hadd x y W hW hxy
    exact ⟨U, V, hU.isBetaOpen, hxU, hV.isBetaOpen, hyV, hsub⟩
  · intro x V hV hxV
    obtain ⟨U, hU, hxU, hsub⟩ := hneg x V hV hxV
    exact ⟨U, hU.isBetaOpen, hxU, hsub⟩
  · intro x y W hW hxy
    obtain ⟨U, V, hU, hxU, hV, hyV, hsub⟩ := hmul x y W hW hxy
    exact ⟨U, V, hU.isBetaOpen, hxU, hV.isBetaOpen, hyV, hsub⟩

/-- Every topological ring is a $\beta$-topological ring. -/
theorem isBetaTopologicalRing_of_isTopologicalRing
    {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [IsTopologicalRing R] :
    IsBetaTopologicalRing R :=
  inferInstance

end BetaTopologicalRing

section EStarTopologicalRing

/-- A ring $(R, +, \cdot)$ equipped with a topology is an **$e^*$-topological ring** if:
1. for all $x, y \in R$ and every open set $W$ with $x + y \in W$, there exist $e^*$-open sets
   $U, V \subseteq R$ with $x \in U$, $y \in V$, and $U + V \subseteq W$;
2. for every $x \in R$ and every open set $V$ with $-x \in V$, there exists an $e^*$-open set
   $U \subseteq R$ with $x \in U$ and $-U \subseteq V$;
3. for all $x, y \in R$ and every open set $W$ with $xy \in W$, there exist $e^*$-open sets
   $U, V \subseteq R$ with $x \in U$, $y \in V$, and $UV \subseteq W$. -/
class IsEStarTopologicalRing (R : Type*) [TopologicalSpace R] [NonUnitalNonAssocRing R] : Prop where
  /-- For all $x, y \in R$ and every open neighborhood $W$ of $x + y$, there exist $e^*$-open
  neighborhoods $U$ of $x$ and $V$ of $y$ such that $U + V \subseteq W$. -/
  exists_eStarOpen_add :
    ∀ x y : R, ∀ W : Set R, IsOpen W → x + y ∈ W →
      ∃ U V : Set R, IsEStarOpen U ∧ x ∈ U ∧ IsEStarOpen V ∧ y ∈ V ∧ U + V ⊆ W
  /-- For every $x \in R$ and every open neighborhood $V$ of $-x$, there exists an $e^*$-open
  neighborhood $U$ of $x$ such that $-U \subseteq V$. -/
  exists_eStarOpen_neg :
    ∀ x : R, ∀ V : Set R, IsOpen V → -x ∈ V →
      ∃ U : Set R, IsEStarOpen U ∧ x ∈ U ∧ -U ⊆ V
  /-- For all $x, y \in R$ and every open neighborhood $W$ of $xy$, there exist $e^*$-open
  neighborhoods $U$ of $x$ and $V$ of $y$ such that $UV \subseteq W$. -/
  exists_eStarOpen_mul :
    ∀ x y : R, ∀ W : Set R, IsOpen W → x * y ∈ W →
      ∃ U V : Set R, IsEStarOpen U ∧ x ∈ U ∧ IsEStarOpen V ∧ y ∈ V ∧ U * V ⊆ W

/-- Unfolding characterization of `Papers.arxiv_2402_16813.IsEStarTopologicalRing`. -/
@[grind =]
lemma isEStarTopologicalRing_iff {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] :
    IsEStarTopologicalRing R ↔
      (∀ x y : R, ∀ W : Set R, IsOpen W → x + y ∈ W →
        ∃ U V : Set R, IsEStarOpen U ∧ x ∈ U ∧ IsEStarOpen V ∧ y ∈ V ∧ U + V ⊆ W) ∧
      (∀ x : R, ∀ V : Set R, IsOpen V → -x ∈ V →
        ∃ U : Set R, IsEStarOpen U ∧ x ∈ U ∧ -U ⊆ V) ∧
      (∀ x y : R, ∀ W : Set R, IsOpen W → x * y ∈ W →
        ∃ U V : Set R, IsEStarOpen U ∧ x ∈ U ∧ IsEStarOpen V ∧ y ∈ V ∧ U * V ⊆ W) :=
  ⟨fun h ↦ ⟨h.exists_eStarOpen_add, h.exists_eStarOpen_neg, h.exists_eStarOpen_mul⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Every $\beta$-topological ring is an $e^*$-topological ring. -/
instance (priority := 100) IsBetaTopologicalRing.toIsEStarTopologicalRing
    {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [h : IsBetaTopologicalRing R] :
    IsEStarTopologicalRing R where
  exists_eStarOpen_add x y W hW hxy :=
    let ⟨U, V, hU, hxU, hV, hyV, hsub⟩ := h.exists_betaOpen_add x y W hW hxy
    ⟨U, V, hU.isEStarOpen, hxU, hV.isEStarOpen, hyV, hsub⟩
  exists_eStarOpen_neg x V hV hxV :=
    let ⟨U, hU, hxU, hsub⟩ := h.exists_betaOpen_neg x V hV hxV
    ⟨U, hU.isEStarOpen, hxU, hsub⟩
  exists_eStarOpen_mul x y W hW hxy :=
    let ⟨U, V, hU, hxU, hV, hyV, hsub⟩ := h.exists_betaOpen_mul x y W hW hxy
    ⟨U, V, hU.isEStarOpen, hxU, hV.isEStarOpen, hyV, hsub⟩

/-- Every $\beta$-topological ring is an $e^*$-topological ring. -/
theorem isEStarTopologicalRing_of_isBetaTopologicalRing
    {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [IsBetaTopologicalRing R] :
    IsEStarTopologicalRing R :=
  inferInstance

/-- Every topological ring is an $e^*$-topological ring. -/
theorem isEStarTopologicalRing_of_isTopologicalRing
    {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [IsTopologicalRing R] :
    IsEStarTopologicalRing R :=
  inferInstance

end EStarTopologicalRing

section Examples

/-- The ring of real numbers $(\mathbb{R}, +, \cdot)$ with the Euclidean topology is an
$e^*$-topological ring. -/
theorem isEStarTopologicalRing_real : IsEStarTopologicalRing ℝ :=
  isEStarTopologicalRing_of_isTopologicalRing

/-- Any ring $(R, +, \cdot)$ equipped with the discrete topology is an $e^*$-topological ring. -/
theorem isEStarTopologicalRing_of_discreteTopology
    {R : Type*} [TopologicalSpace R] [NonUnitalNonAssocRing R] [DiscreteTopology R] :
    IsEStarTopologicalRing R :=
  isEStarTopologicalRing_of_isTopologicalRing

/-- For every natural number $n$, $\mathbb{Z}/n\mathbb{Z}$ equipped with the discrete topology is
an $e^*$-topological ring with unity. -/
theorem isEStarTopologicalRing_zmod (n : ℕ) : IsEStarTopologicalRing (ZMod n) :=
  isEStarTopologicalRing_of_discreteTopology

end Examples

end Papers.arxiv_2402_16813
