module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barría, "Hyperspaces of the
   double arrow", arXiv:2404.13741, https://arxiv.org/abs/2404.13741. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13741.Defs
import Papers.arxiv_2404_13741.ConvergentSequences

/-!
# Homogeneity of $\mathcal{C}_1(\mathbb{S})$ (`arXiv:2404.13741v1`, Section 3)

This module formalizes Section 3 (`\section{Homogeneity of $\mathcal{C}_1(\mathbb{S})$}
\label{c1s}`) of Sebastián Barría, *Hyperspaces of the double arrow* (`arXiv:2404.13741v1`):

- **Proposition 3.1 (`\label{shom}`)**: The map $\rho \colon \Delta_2(\mathbb{S}) \to
  \mathcal{C}_1(\mathbb{S})$ defined by $\rho(a, b) = [a, b]$ is a homeomorphism
  (`Papers.«arxiv-2404.13741».sorgenfreyLineOrderedPairHomeomorphC1`, and its unit-interval
  counterpart `Papers.«arxiv-2404.13741».sorgenfreyUnitIntervalOrderedPairHomeomorphC1`).
- **Homogeneity of $\Delta_2(\mathbb{S})$ and Corollary 3.2 (`\label{sorinter}`)**: We construct
  the dyadic decomposition homeomorphism
  `Papers.«arxiv-2404.13741».sorgenfreyUnitIntervalOrderedPairHomeomorphProd`
  ($\Delta_2([0, 1[) \simeq_t [0, 1[ \times [0, 1[$), deduce topological homogeneity of
  $\Delta_2([0, 1[)$ and $\Delta_2(\mathbb{S})$, and conclude that $\mathcal{C}_1([0, 1[)$ and
  $\mathcal{C}_1(\mathbb{S})$ are topologically homogeneous
  (`isTopologicallyHomogeneous_closedIntervalUnionHyperspace_sorgenfreyUnitInterval_one`,
  `isTopologicallyHomogeneous_closedIntervalUnionHyperspace_sorgenfreyLine_one`).
-/

public section

namespace Papers.arxiv_2404_13741

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Proposition 3.1 (`\label{shom}`):
$\Delta_2(\mathbb{S}) \simeq_t \mathcal{C}_1(\mathbb{S})$ -/

private lemma Icc_eq_Icc_iff_of_le {X : Type*} [PartialOrder X] {a b a' b' : X}
    (hab : a ≤ b) (hab' : a' ≤ b') :
    Set.Icc a b = Set.Icc a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  have ha : a ∈ Set.Icc a' b' := h ▸ left_mem_Icc.mpr hab
  have hb : b ∈ Set.Icc a' b' := h ▸ right_mem_Icc.mpr hab
  have ha' : a' ∈ Set.Icc a b := h.symm ▸ left_mem_Icc.mpr hab'
  have hb' : b' ∈ Set.Icc a b := h.symm ▸ right_mem_Icc.mpr hab'
  exact ⟨le_antisymm ha'.1 ha.1, le_antisymm hb.2 hb'.2⟩

/-- The interval map $\rho \colon \Delta_2(\mathbb{S}) \to \mathcal{C}_1(\mathbb{S})$ sending
$(a, b) \in \Delta_2(\mathbb{S})$ to $[a, b] \in \mathcal{C}_1(\mathbb{S})$
(Section 3, Proposition 3.1, `\label{shom}`). -/
noncomputable def sorgenfreyLineOrderedPairToC1 (p : OrderedPair SorgenfreyLine) :
    ClosedIntervalUnionHyperspace SorgenfreyLine 1 :=
  ⟨⟨⟨Set.Icc p.1.1 p.1.2, SorgenfreyLine.isClosed_Icc p.1.1 p.1.2⟩, nonempty_Icc.mpr p.2⟩,
    mem_closedIntervalUnions_iff.mpr (isClosedIntervalUnion_one_iff.mpr ⟨p.1.1, p.1.2, p.2, rfl⟩)⟩

@[simp]
lemma coe_sorgenfreyLineOrderedPairToC1 (p : OrderedPair SorgenfreyLine) :
    ((sorgenfreyLineOrderedPairToC1 p :
      ClosedIntervalUnionHyperspace SorgenfreyLine 1) : Set SorgenfreyLine) =
      Set.Icc p.1.1 p.1.2 := by rfl

/-- The interval map $\rho \colon \Delta_2(\mathbb{S}) \to \mathcal{C}_1(\mathbb{S})$ is
bijective (Section 3, Proposition 3.1, `\label{shom}`). -/
theorem bijective_sorgenfreyLineOrderedPairToC1 :
    Bijective sorgenfreyLineOrderedPairToC1 := by
  refine ⟨fun p q hpq ↦ ?_, fun A ↦ ?_⟩
  · have hset : Set.Icc p.1.1 p.1.2 = Set.Icc q.1.1 q.1.2 :=
      congrArg (fun B : ClosedIntervalUnionHyperspace SorgenfreyLine 1 ↦ (B : Set SorgenfreyLine))
        hpq
    obtain ⟨h1, h2⟩ := (Icc_eq_Icc_iff_of_le p.2 q.2).mp hset
    exact Subtype.ext (Prod.ext h1 h2)
  · obtain ⟨a, b, hab, hA⟩ :=
      isClosedIntervalUnion_one_iff.mp (mem_closedIntervalUnions_iff.mp A.property)
    exact ⟨⟨(a, b), hab⟩, NonemptyCloseds.VietorisSubspace.coe_injective hA.symm⟩

private lemma isOpen_preimage_upperOpen_sorgenfreyLineOrderedPairToC1 {V : Set SorgenfreyLine}
    (hV : IsOpen V) :
    IsOpen (sorgenfreyLineOrderedPairToC1 ⁻¹'
      NonemptyCloseds.VietorisSubspace.upperOpen V) := by
  rw [isOpen_iff_forall_mem_open]; intro p hp
  rw [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
    coe_sorgenfreyLineOrderedPairToC1] at hp
  obtain ⟨d, hbd, hdV⟩ :=
    SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hV p.1.2 (hp (right_mem_Icc.mpr p.2))
  have hBsub : Set.Ico p.1.1 d ⊆ V := fun z hz ↦ by
    rcases le_or_gt z p.1.2 with hzb | hbz
    · exact hp ⟨hz.1, hzb⟩
    · exact hdV ⟨hbz.le, hz.2⟩
  refine ⟨{q : OrderedPair SorgenfreyLine |
      q.1.1 ∈ Set.Ico p.1.1 d ∧ q.1.2 ∈ Set.Ico p.1.1 d}, ?_, ?_, ?_⟩
  · intro q hq
    rw [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
      coe_sorgenfreyLineOrderedPairToC1]
    exact fun z hz ↦ hBsub ⟨le_trans hq.1.1 hz.1, lt_of_le_of_lt hz.2 hq.2.2⟩
  · exact ((SorgenfreyLine.isOpen_Ico p.1.1 d).prod
      (SorgenfreyLine.isOpen_Ico p.1.1 d)).preimage continuous_subtype_val
  · exact ⟨⟨le_rfl, lt_of_le_of_lt p.2 hbd⟩, ⟨p.2, hbd⟩⟩

private lemma isOpen_preimage_lowerOpen_sorgenfreyLineOrderedPairToC1 {W : Set SorgenfreyLine}
    (hW : IsOpen W) :
    IsOpen (sorgenfreyLineOrderedPairToC1 ⁻¹'
      NonemptyCloseds.VietorisSubspace.lowerOpen W) := by
  rw [isOpen_iff_forall_mem_open]; intro p hp
  rw [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff,
    coe_sorgenfreyLineOrderedPairToC1] at hp
  obtain ⟨z, ⟨haz, hzb⟩, hzW⟩ := hp
  obtain ⟨d, hzd, hdW⟩ := SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hW z hzW
  refine ⟨{q : OrderedPair SorgenfreyLine |
      q.1.1 ∈ Set.Iio d ∧ q.1.2 ∈ Set.Ici z}, ?_, ?_, ⟨lt_of_le_of_lt haz hzd, hzb⟩⟩
  · intro q ⟨hq1, hq2⟩
    rw [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff,
      coe_sorgenfreyLineOrderedPairToC1]
    exact ⟨max q.1.1 z, ⟨le_max_left _ _, max_le q.2 hq2⟩, hdW ⟨le_max_right _ _, max_lt hq1 hzd⟩⟩
  · exact ((SorgenfreyLine.isOpen_Iio d).prod
      (SorgenfreyLine.isOpen_Ici z)).preimage continuous_subtype_val

/-- The interval map $\rho \colon \Delta_2(\mathbb{S}) \to \mathcal{C}_1(\mathbb{S})$ is
continuous (Section 3, Proposition 3.1, `\label{shom}`). -/
theorem continuous_sorgenfreyLineOrderedPairToC1 :
    Continuous sorgenfreyLineOrderedPairToC1 := by
  rw [NonemptyCloseds.VietorisSubspace.isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  rw [NonemptyCloseds.VietorisSubspace.splitOpen_def, preimage_inter, preimage_iInter]
  exact (isOpen_preimage_upperOpen_sorgenfreyLineOrderedPairToC1 hU₀).inter
    (isOpen_iInter_of_finite fun i ↦
      isOpen_preimage_lowerOpen_sorgenfreyLineOrderedPairToC1 (hU i))

/-- The interval map $\rho \colon \Delta_2(\mathbb{S}) \to \mathcal{C}_1(\mathbb{S})$ is an open
map (Section 3, Proposition 3.1, `\label{shom}`). -/
theorem isOpenMap_sorgenfreyLineOrderedPairToC1 :
    IsOpenMap sorgenfreyLineOrderedPairToC1 := by
  intro U hU; rw [isOpen_iff_forall_mem_open]; rintro _ ⟨p, hpU, rfl⟩
  rw [isOpen_induced_iff] at hU; obtain ⟨W, hWopen, rfl⟩ := hU
  obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hprod⟩ := isOpen_prod_iff.mp hWopen p.1.1 p.1.2 hpU
  obtain ⟨b₁, hab₁, hb₁⟩ := SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hU₁ p.1.1 hp₁
  obtain ⟨b₂, hbb₂, hb₂⟩ := SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hU₂ p.1.2 hp₂
  let G : Set (ClosedIntervalUnionHyperspace SorgenfreyLine 1) :=
    NonemptyCloseds.VietorisSubspace.upperOpen (Set.Ico p.1.1 b₂) ∩
      (NonemptyCloseds.VietorisSubspace.lowerOpen (Set.Ico p.1.1 b₁) ∩
        NonemptyCloseds.VietorisSubspace.lowerOpen (Set.Ico p.1.2 b₂))
  refine ⟨G, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨q, rfl⟩ := bijective_sorgenfreyLineOrderedPairToC1.2 A
    rcases hA with ⟨hsub, ⟨z₁, hz₁, hz₁'⟩, ⟨z₂, hz₂, hz₂'⟩⟩
    rw [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
      coe_sorgenfreyLineOrderedPairToC1] at hsub
    rw [coe_sorgenfreyLineOrderedPairToC1] at hz₁ hz₂
    refine ⟨q, hprod ⟨hb₁ ⟨(hsub (left_mem_Icc.mpr q.2)).1, lt_of_le_of_lt hz₁.1 hz₁'.2⟩,
      hb₂ ⟨le_trans hz₂'.1 hz₂.2, (hsub (right_mem_Icc.mpr q.2)).2⟩⟩, rfl⟩
  · exact (NonemptyCloseds.VietorisSubspace.isOpen_upperOpen
      (SorgenfreyLine.isOpen_Ico p.1.1 b₂)).inter
      ((NonemptyCloseds.VietorisSubspace.isOpen_lowerOpen
        (SorgenfreyLine.isOpen_Ico p.1.1 b₁)).inter
        (NonemptyCloseds.VietorisSubspace.isOpen_lowerOpen
          (SorgenfreyLine.isOpen_Ico p.1.2 b₂)))
  · refine ⟨?_, ⟨p.1.1, left_mem_Icc.mpr p.2, le_rfl, hab₁⟩,
      ⟨p.1.2, right_mem_Icc.mpr p.2, le_rfl, hbb₂⟩⟩
    rw [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff, coe_sorgenfreyLineOrderedPairToC1]
    exact fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hbb₂⟩

/-- **Proposition 3.1 (`\label{shom}`)**: The function $\rho \colon \Delta_2(\mathbb{S}) \to
\mathcal{C}_1(\mathbb{S})$ defined by $\rho(a, b) = [a, b]$ is a homeomorphism. -/
noncomputable def sorgenfreyLineOrderedPairHomeomorphC1 :
    OrderedPair SorgenfreyLine ≃ₜ ClosedIntervalUnionHyperspace SorgenfreyLine 1 where
  __ := Equiv.ofBijective sorgenfreyLineOrderedPairToC1 bijective_sorgenfreyLineOrderedPairToC1
  continuous_toFun := continuous_sorgenfreyLineOrderedPairToC1
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    change IsOpen ((Equiv.ofBijective sorgenfreyLineOrderedPairToC1
      bijective_sorgenfreyLineOrderedPairToC1).symm ⁻¹' U)
    rw [← (Equiv.ofBijective sorgenfreyLineOrderedPairToC1
      bijective_sorgenfreyLineOrderedPairToC1).image_eq_preimage_symm]
    exact isOpenMap_sorgenfreyLineOrderedPairToC1 U hU

@[simp]
lemma sorgenfreyLineOrderedPairHomeomorphC1_apply (p : OrderedPair SorgenfreyLine) :
    sorgenfreyLineOrderedPairHomeomorphC1 p = sorgenfreyLineOrderedPairToC1 p := by rfl

lemma coe_sorgenfreyLineOrderedPairHomeomorphC1 (p : OrderedPair SorgenfreyLine) :
    ((sorgenfreyLineOrderedPairHomeomorphC1 p :
      ClosedIntervalUnionHyperspace SorgenfreyLine 1) : Set SorgenfreyLine) =
      Set.Icc p.1.1 p.1.2 := by rfl

/-- The interval map $\rho \colon \Delta_2([0, 1[) \to \mathcal{C}_1([0, 1[)$ on the Sorgenfrey
unit interval `SorgenfreyUnitInterval` sending $(a, b)$ to $[a, b]$
(Section 3, Proposition 3.1, `\label{shom}`). -/
noncomputable def sorgenfreyUnitIntervalOrderedPairToC1
    (p : OrderedPair SorgenfreyUnitInterval) :
    ClosedIntervalUnionHyperspace SorgenfreyUnitInterval 1 :=
  ⟨⟨⟨Set.Icc p.1.1 p.1.2, SorgenfreyUnitInterval.isClosed_Icc p.1.1 p.1.2⟩, nonempty_Icc.mpr p.2⟩,
    mem_closedIntervalUnions_iff.mpr (isClosedIntervalUnion_one_iff.mpr ⟨p.1.1, p.1.2, p.2, rfl⟩)⟩

@[simp]
lemma coe_sorgenfreyUnitIntervalOrderedPairToC1 (p : OrderedPair SorgenfreyUnitInterval) :
    ((sorgenfreyUnitIntervalOrderedPairToC1 p :
      ClosedIntervalUnionHyperspace SorgenfreyUnitInterval 1) : Set SorgenfreyUnitInterval) =
      Set.Icc p.1.1 p.1.2 := by rfl

/-- The interval map $\rho \colon \Delta_2([0, 1[) \to \mathcal{C}_1([0, 1[)$ is bijective. -/
theorem bijective_sorgenfreyUnitIntervalOrderedPairToC1 :
    Bijective sorgenfreyUnitIntervalOrderedPairToC1 := by
  refine ⟨fun p q hpq ↦ ?_, fun A ↦ ?_⟩
  · have hset : Set.Icc p.1.1 p.1.2 = Set.Icc q.1.1 q.1.2 :=
      congrArg (fun B : ClosedIntervalUnionHyperspace SorgenfreyUnitInterval 1 ↦
        (B : Set SorgenfreyUnitInterval)) hpq
    obtain ⟨h1, h2⟩ := (Icc_eq_Icc_iff_of_le p.2 q.2).mp hset
    exact Subtype.ext (Prod.ext h1 h2)
  · obtain ⟨a, b, hab, hA⟩ :=
      isClosedIntervalUnion_one_iff.mp (mem_closedIntervalUnions_iff.mp A.property)
    exact ⟨⟨(a, b), hab⟩, NonemptyCloseds.VietorisSubspace.coe_injective hA.symm⟩

private lemma exists_Ico_subset_of_isOpen_sorgenfreyUnitInterval
    {V : Set SorgenfreyUnitInterval} (hV : IsOpen V) {x : SorgenfreyUnitInterval} (hx : x ∈ V) :
    ∃ d : SorgenfreyLine, x.1 < d ∧
      ((Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico x.1 d) ⊆ V := by
  rw [isOpen_induced_iff] at hV; obtain ⟨V', hV'open, rfl⟩ := hV
  obtain ⟨d, hxd, hdV'⟩ := SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hV'open x.1 hx
  exact ⟨d, hxd, preimage_mono hdV'⟩

private lemma isOpen_preimage_Ico_sorgenfreyUnitInterval (a d : SorgenfreyLine) :
    IsOpen ((Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico a d) :=
  (SorgenfreyLine.isOpen_Ico a d).preimage continuous_subtype_val

private lemma isOpen_preimage_Iio_sorgenfreyUnitInterval (d : SorgenfreyLine) :
    IsOpen ((Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Iio d) :=
  (SorgenfreyLine.isOpen_Iio d).preimage continuous_subtype_val

private lemma isOpen_preimage_upperOpen_sorgenfreyUnitIntervalOrderedPairToC1
    {V : Set SorgenfreyUnitInterval} (hV : IsOpen V) :
    IsOpen (sorgenfreyUnitIntervalOrderedPairToC1 ⁻¹'
      NonemptyCloseds.VietorisSubspace.upperOpen V) := by
  rw [isOpen_iff_forall_mem_open]; intro p hp
  rw [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
    coe_sorgenfreyUnitIntervalOrderedPairToC1] at hp
  obtain ⟨d, hbd, hdV⟩ :=
    exists_Ico_subset_of_isOpen_sorgenfreyUnitInterval hV (hp (right_mem_Icc.mpr p.2))
  let B : Set SorgenfreyUnitInterval :=
    (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico p.1.1.1 d
  have hBsub : B ⊆ V := fun z hz ↦ by
    rcases le_or_gt z p.1.2 with hzb | hbz
    · exact hp ⟨hz.1, hzb⟩
    · exact hdV ⟨hbz.le, hz.2⟩
  refine ⟨{q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B ∧ q.1.2 ∈ B}, ?_, ?_, ?_⟩
  · intro q hq
    rw [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
      coe_sorgenfreyUnitIntervalOrderedPairToC1]
    exact fun z hz ↦ hBsub ⟨le_trans hq.1.1 hz.1, lt_of_le_of_lt hz.2 hq.2.2⟩
  · exact ((isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.1.1 d).prod
      (isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.1.1 d)).preimage continuous_subtype_val
  · exact ⟨⟨le_rfl, lt_of_le_of_lt p.2 hbd⟩, ⟨p.2, hbd⟩⟩

private lemma isOpen_preimage_lowerOpen_sorgenfreyUnitIntervalOrderedPairToC1
    {W : Set SorgenfreyUnitInterval} (hW : IsOpen W) :
    IsOpen (sorgenfreyUnitIntervalOrderedPairToC1 ⁻¹'
      NonemptyCloseds.VietorisSubspace.lowerOpen W) := by
  rw [isOpen_iff_forall_mem_open]; intro p hp
  rw [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff,
    coe_sorgenfreyUnitIntervalOrderedPairToC1] at hp
  obtain ⟨z, ⟨haz, hzb⟩, hzW⟩ := hp
  obtain ⟨d, hzd, hdW⟩ := exists_Ico_subset_of_isOpen_sorgenfreyUnitInterval hW hzW
  let U₁ : Set SorgenfreyUnitInterval :=
    (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Iio d
  refine ⟨{q : OrderedPair SorgenfreyUnitInterval |
      q.1.1 ∈ U₁ ∧ q.1.2 ∈ Set.Ici z}, ?_, ?_,
    ⟨lt_of_le_of_lt (Subtype.coe_le_coe.mpr haz) hzd, hzb⟩⟩
  · intro q ⟨hq1, hq2⟩
    rw [mem_preimage, NonemptyCloseds.VietorisSubspace.mem_lowerOpen_iff,
      coe_sorgenfreyUnitIntervalOrderedPairToC1]
    exact ⟨max q.1.1 z, ⟨le_max_left _ _, max_le q.2 hq2⟩,
      hdW ⟨le_max_right q.1.1.1 z.1, max_lt hq1 hzd⟩⟩
  · exact ((isOpen_preimage_Iio_sorgenfreyUnitInterval d).prod
      (SorgenfreyUnitInterval.isOpen_Ici z)).preimage continuous_subtype_val

/-- The interval map $\rho \colon \Delta_2([0, 1[) \to \mathcal{C}_1([0, 1[)$ is continuous. -/
theorem continuous_sorgenfreyUnitIntervalOrderedPairToC1 :
    Continuous sorgenfreyUnitIntervalOrderedPairToC1 := by
  rw [NonemptyCloseds.VietorisSubspace.isTopologicalBasis_splitOpen.continuous_iff]
  rintro _ ⟨k, U₀, U, hU₀, hU, rfl⟩
  rw [NonemptyCloseds.VietorisSubspace.splitOpen_def, preimage_inter, preimage_iInter]
  exact (isOpen_preimage_upperOpen_sorgenfreyUnitIntervalOrderedPairToC1 hU₀).inter
    (isOpen_iInter_of_finite fun i ↦
      isOpen_preimage_lowerOpen_sorgenfreyUnitIntervalOrderedPairToC1 (hU i))

/-- The interval map $\rho \colon \Delta_2([0, 1[) \to \mathcal{C}_1([0, 1[)$ is an open map. -/
theorem isOpenMap_sorgenfreyUnitIntervalOrderedPairToC1 :
    IsOpenMap sorgenfreyUnitIntervalOrderedPairToC1 := by
  intro U hU; rw [isOpen_iff_forall_mem_open]; rintro _ ⟨p, hpU, rfl⟩
  rw [isOpen_induced_iff] at hU; obtain ⟨W, hWopen, rfl⟩ := hU
  obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hprod⟩ := isOpen_prod_iff.mp hWopen p.1.1 p.1.2 hpU
  obtain ⟨b₁, hab₁, hb₁⟩ := exists_Ico_subset_of_isOpen_sorgenfreyUnitInterval hU₁ hp₁
  obtain ⟨b₂, hbb₂, hb₂⟩ := exists_Ico_subset_of_isOpen_sorgenfreyUnitInterval hU₂ hp₂
  let B₀ : Set SorgenfreyUnitInterval :=
    (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico p.1.1.1 b₂
  let B₁ : Set SorgenfreyUnitInterval :=
    (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico p.1.1.1 b₁
  let B₂ : Set SorgenfreyUnitInterval :=
    (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico p.1.2.1 b₂
  let G : Set (ClosedIntervalUnionHyperspace SorgenfreyUnitInterval 1) :=
    NonemptyCloseds.VietorisSubspace.upperOpen B₀ ∩
      (NonemptyCloseds.VietorisSubspace.lowerOpen B₁ ∩
        NonemptyCloseds.VietorisSubspace.lowerOpen B₂)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨q, rfl⟩ := bijective_sorgenfreyUnitIntervalOrderedPairToC1.2 A
    rcases hA with ⟨hsub, ⟨z₁, hz₁, hz₁'⟩, ⟨z₂, hz₂, hz₂'⟩⟩
    rw [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
      coe_sorgenfreyUnitIntervalOrderedPairToC1] at hsub
    rw [coe_sorgenfreyUnitIntervalOrderedPairToC1] at hz₁ hz₂
    refine ⟨q, hprod ⟨hb₁ ⟨(hsub (left_mem_Icc.mpr q.2)).1, lt_of_le_of_lt hz₁.1 hz₁'.2⟩,
      hb₂ ⟨le_trans hz₂'.1 hz₂.2, (hsub (right_mem_Icc.mpr q.2)).2⟩⟩, rfl⟩
  · exact (NonemptyCloseds.VietorisSubspace.isOpen_upperOpen
      (isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.1.1 b₂)).inter
      ((NonemptyCloseds.VietorisSubspace.isOpen_lowerOpen
        (isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.1.1 b₁)).inter
        (NonemptyCloseds.VietorisSubspace.isOpen_lowerOpen
          (isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.2.1 b₂)))
  · refine ⟨?_, ⟨p.1.1, left_mem_Icc.mpr p.2, le_rfl, hab₁⟩,
      ⟨p.1.2, right_mem_Icc.mpr p.2, le_rfl, hbb₂⟩⟩
    rw [NonemptyCloseds.VietorisSubspace.mem_upperOpen_iff,
      coe_sorgenfreyUnitIntervalOrderedPairToC1]
    exact fun z hz ↦ ⟨hz.1, lt_of_le_of_lt hz.2 hbb₂⟩

/-- **Proposition 3.1 (`\label{shom}`, unit-interval version)**: The function
$\rho \colon \Delta_2([0, 1[) \to \mathcal{C}_1([0, 1[)$ defined by $\rho(a, b) = [a, b]$ is a
homeomorphism. -/
noncomputable def sorgenfreyUnitIntervalOrderedPairHomeomorphC1 :
    OrderedPair SorgenfreyUnitInterval ≃ₜ
      ClosedIntervalUnionHyperspace SorgenfreyUnitInterval 1 where
  __ := Equiv.ofBijective sorgenfreyUnitIntervalOrderedPairToC1
    bijective_sorgenfreyUnitIntervalOrderedPairToC1
  continuous_toFun := continuous_sorgenfreyUnitIntervalOrderedPairToC1
  continuous_invFun := continuous_def.mpr fun U hU ↦ by
    change IsOpen ((Equiv.ofBijective sorgenfreyUnitIntervalOrderedPairToC1
      bijective_sorgenfreyUnitIntervalOrderedPairToC1).symm ⁻¹' U)
    rw [← (Equiv.ofBijective sorgenfreyUnitIntervalOrderedPairToC1
      bijective_sorgenfreyUnitIntervalOrderedPairToC1).image_eq_preimage_symm]
    exact isOpenMap_sorgenfreyUnitIntervalOrderedPairToC1 U hU

@[simp]
lemma sorgenfreyUnitIntervalOrderedPairHomeomorphC1_apply
    (p : OrderedPair SorgenfreyUnitInterval) :
    sorgenfreyUnitIntervalOrderedPairHomeomorphC1 p =
      sorgenfreyUnitIntervalOrderedPairToC1 p := by rfl

lemma coe_sorgenfreyUnitIntervalOrderedPairHomeomorphC1
    (p : OrderedPair SorgenfreyUnitInterval) :
    ((sorgenfreyUnitIntervalOrderedPairHomeomorphC1 p :
      ClosedIntervalUnionHyperspace SorgenfreyUnitInterval 1) : Set SorgenfreyUnitInterval) =
      Set.Icc p.1.1 p.1.2 := by rfl

/-! ### 2. Dyadic Decomposition Homeomorphism $\Delta_2([0, 1[) \simeq_t [0, 1[^2$ -/

private def IsDyadicSep (m : ℕ) (k : ℤ) (s t : ℝ) : Prop :=
  (2 * k : ℝ) ≤ (2 : ℝ) ^ (m + 1) * s ∧ (2 : ℝ) ^ (m + 1) * s < (2 * k + 1 : ℝ) ∧
  (2 * k + 1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * t ∧ (2 : ℝ) ^ (m + 1) * t < (2 * k + 2 : ℝ)

private lemma IsDyadicSep.lt {m : ℕ} {k : ℤ} {s t : ℝ} (h : IsDyadicSep m k s t) : s < t :=
  lt_of_mul_lt_mul_left (lt_of_lt_of_le h.2.1 h.2.2.1) (by positivity)

private lemma IsDyadicSep.coarse_bounds {m : ℕ} {k : ℤ} {s t : ℝ} (h : IsDyadicSep m k s t) :
    (k : ℝ) ≤ (2 : ℝ) ^ m * s ∧ (2 : ℝ) ^ m * s < (k + 1 : ℝ) ∧
    (k : ℝ) ≤ (2 : ℝ) ^ m * t ∧ (2 : ℝ) ^ m * t < (k + 1 : ℝ) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  rw [pow_succ'] at h1 h2 h3 h4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma IsDyadicSep.bounds_of_dyadic_box {m M : ℕ} {k k₀ : ℤ} {s t : ℝ}
    (h : IsDyadicSep m k s t)
    (hs : (k₀ : ℝ) ≤ (2 : ℝ) ^ M * s) (ht : (2 : ℝ) ^ M * t < (k₀ + 1 : ℝ)) :
    M ≤ m ∧ (k₀ : ℝ) * (2 : ℝ) ^ m ≤ (k : ℝ) * (2 : ℝ) ^ M ∧
      (k + 1 : ℝ) * (2 : ℝ) ^ M ≤ (k₀ + 1 : ℝ) * (2 : ℝ) ^ m := by
  have hMm : M ≤ m := by
    by_contra! hlt
    have hpow : (2 : ℝ) ^ M = (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (M - (m + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hlt]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (M - (m + 1)) := by positivity
    let N : ℤ := (2 * k + 1) * 2 ^ (M - (m + 1))
    have hN : (N : ℝ) = (2 * k + 1 : ℝ) * (2 : ℝ) ^ (M - (m + 1)) := by dsimp [N]; push_cast; rfl
    have hNs : (2 : ℝ) ^ M * s < (N : ℝ) := by
      rw [hpow, hN]; nlinarith [mul_lt_mul_of_pos_right h.2.1 hpos]
    have hNt : (N : ℝ) ≤ (2 : ℝ) ^ M * t := by
      rw [hpow, hN]; nlinarith [mul_le_mul_of_nonneg_right h.2.2.1 hpos.le]
    have h1' : k₀ < N := Int.cast_lt.mp (lt_of_le_of_lt hs hNs)
    have h2' : N < k₀ + 1 := Int.cast_lt.mp (by push_cast; exact lt_of_le_of_lt hNt ht)
    omega
  obtain ⟨hks, hsk1, _, htk1⟩ := h.coarse_bounds
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ M * (2 : ℝ) ^ (m - M) := by
    rw [← pow_add, Nat.add_sub_of_le hMm]
  have hposM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hposDiff : (0 : ℝ) < (2 : ℝ) ^ (m - M) := by positivity
  let N₁ : ℤ := k₀ * 2 ^ (m - M)
  have hN₁ : (N₁ : ℝ) = (k₀ : ℝ) * (2 : ℝ) ^ (m - M) := by dsimp [N₁]; push_cast; rfl
  have hN₁_lt : (N₁ : ℝ) < ((k + 1 : ℤ) : ℝ) := by
    push_cast
    have hle : (N₁ : ℝ) ≤ (2 : ℝ) ^ m * s := by
      rw [hpow, hN₁]; nlinarith [mul_le_mul_of_nonneg_right hs hposDiff.le]
    exact lt_of_le_of_lt hle hsk1
  have hN₁_le : N₁ ≤ k := by have := Int.cast_lt.mp hN₁_lt; omega
  have hleft : (k₀ : ℝ) * (2 : ℝ) ^ m ≤ (k : ℝ) * (2 : ℝ) ^ M := by
    have hcast : (N₁ : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hN₁_le
    rw [hN₁] at hcast; rw [hpow]; nlinarith
  let N₂ : ℤ := (k₀ + 1) * 2 ^ (m - M)
  have hN₂ : (N₂ : ℝ) = (k₀ + 1 : ℝ) * (2 : ℝ) ^ (m - M) := by dsimp [N₂]; push_cast; rfl
  have hk_lt_N₂ : (k : ℝ) < (N₂ : ℝ) := by
    have hlt' : (2 : ℝ) ^ m * t < (N₂ : ℝ) := by
      rw [hpow, hN₂]; nlinarith [mul_lt_mul_of_pos_right ht hposDiff]
    have hst' : (2 : ℝ) ^ m * s ≤ (2 : ℝ) ^ m * t :=
      mul_le_mul_of_nonneg_left h.lt.le (by positivity)
    exact lt_of_le_of_lt (le_trans hks hst') hlt'
  have hk1_le_N₂ : k + 1 ≤ N₂ := by have := Int.cast_lt.mp hk_lt_N₂; omega
  have hright : (k + 1 : ℝ) * (2 : ℝ) ^ M ≤ (k₀ + 1 : ℝ) * (2 : ℝ) ^ m := by
    have hcast : ((k + 1 : ℤ) : ℝ) ≤ (N₂ : ℝ) := Int.cast_le.mpr hk1_le_N₂
    push_cast at hcast; rw [hN₂] at hcast; rw [hpow]; nlinarith
  exact ⟨hMm, hleft, hright⟩

private lemma IsDyadicSep.unique {m₁ m₂ : ℕ} {k₁ k₂ : ℤ} {s t : ℝ}
    (h₁ : IsDyadicSep m₁ k₁ s t) (h₂ : IsDyadicSep m₂ k₂ s t) :
    m₁ = m₂ ∧ k₁ = k₂ := by
  obtain ⟨hc₂1, hc₂2, _, hc₂4⟩ := h₂.coarse_bounds
  obtain ⟨hc₁1, hc₁2, _, hc₁4⟩ := h₁.coarse_bounds
  have hm : m₁ = m₂ := le_antisymm (h₂.bounds_of_dyadic_box hc₁1 hc₁4).1
    (h₁.bounds_of_dyadic_box hc₂1 hc₂4).1
  subst hm
  have hk1' : k₁ < k₂ + 1 := Int.cast_lt.mp (by push_cast; exact lt_of_le_of_lt hc₁1 hc₂2)
  have hk2' : k₂ < k₁ + 1 := Int.cast_lt.mp (by push_cast; exact lt_of_le_of_lt hc₂1 hc₁2)
  exact ⟨rfl, by omega⟩

private lemma nat_add_one_le_two_pow (n : ℕ) : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih => push_cast; rw [pow_succ']; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma exists_isDyadicSep {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t) (ht1 : t < 1) :
    ∃ m k, IsDyadicSep m k s t := by
  classical
  let P : ℕ → Prop := fun n ↦ ⌊(2 : ℝ) ^ n * s⌋ ≠ ⌊(2 : ℝ) ^ n * t⌋
  have hex : ∃ n, P n := by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hst)
    refine ⟨n + 1, fun heq ↦ ?_⟩
    have h1 : (2 : ℝ) ^ (n + 1) * t < (⌊(2 : ℝ) ^ (n + 1) * t⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have h2 : (⌊(2 : ℝ) ^ (n + 1) * s⌋ : ℝ) ≤ (2 : ℝ) ^ (n + 1) * s := Int.floor_le _
    rw [heq] at h2
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hn' : 1 < ((n : ℝ) + 1) * (t - s) := by rwa [div_lt_iff₀ hpos, mul_comm] at hn
    have hge := mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow n) (sub_nonneg.mpr hst.le)
    linarith
  let n := Nat.find hex
  have hn_spec : P n := Nat.find_spec hex
  have h0 : ¬ P 0 := by
    dsimp [P]; rw [pow_zero, one_mul, one_mul]
    have hfs : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hs0, by simpa using hst.trans ht1⟩
    have hft : ⌊t⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by simpa using (hs0.trans_lt hst).le, by simpa using ht1⟩
    rw [hfs, hft]; exact not_not.mpr rfl
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hn_spec)
  let m := n - 1
  have hnm : n = m + 1 := (Nat.sub_add_cancel hn_pos).symm
  have hm_not : ¬ P m := Nat.find_min hex (by omega)
  dsimp [P] at hm_not hn_spec; rw [not_not] at hm_not; rw [hnm] at hn_spec
  let k : ℤ := ⌊(2 : ℝ) ^ m * s⌋
  have hks : (k : ℝ) ≤ (2 : ℝ) ^ m * s := Int.floor_le _
  have hsk : (2 : ℝ) ^ m * s < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hkt : (k : ℝ) ≤ (2 : ℝ) ^ m * t := by dsimp [k]; rw [hm_not]; exact Int.floor_le _
  have htk : (2 : ℝ) ^ m * t < (k : ℝ) + 1 := by
    dsimp [k]; rw [hm_not]; exact Int.lt_floor_add_one _
  let j₁ : ℤ := ⌊(2 : ℝ) ^ (m + 1) * s⌋
  let j₂ : ℤ := ⌊(2 : ℝ) ^ (m + 1) * t⌋
  have hj1_le : (j₁ : ℝ) ≤ (2 : ℝ) ^ (m + 1) * s := Int.floor_le _
  have hj1_lt : (2 : ℝ) ^ (m + 1) * s < (j₁ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj2_le : (j₂ : ℝ) ≤ (2 : ℝ) ^ (m + 1) * t := Int.floor_le _
  have hj2_lt : (2 : ℝ) ^ (m + 1) * t < (j₂ : ℝ) + 1 := Int.lt_floor_add_one _
  have hj1_le' : (j₁ : ℝ) ≤ 2 * ((2 : ℝ) ^ m * s) := by
    have := hj1_le; rw [pow_succ'] at this; linarith
  have hj1_lt' : 2 * ((2 : ℝ) ^ m * s) < (j₁ : ℝ) + 1 := by
    have := hj1_lt; rw [pow_succ'] at this; linarith
  have hj2_le' : (j₂ : ℝ) ≤ 2 * ((2 : ℝ) ^ m * t) := by
    have := hj2_le; rw [pow_succ'] at this; linarith
  have hj2_lt' : 2 * ((2 : ℝ) ^ m * t) < (j₂ : ℝ) + 1 := by
    have := hj2_lt; rw [pow_succ'] at this; linarith
  have b1 : 2 * k < j₁ + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have b2 : j₁ < 2 * k + 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have b3 : 2 * k < j₂ + 1 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have b4 : j₂ < 2 * k + 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have b5 : j₁ < j₂ + 1 := (Int.cast_lt (R := ℝ)).mp (by
    push_cast
    have : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    nlinarith)
  have hj1_eq : (j₁ : ℝ) = (2 * k : ℝ) := by exact_mod_cast (by omega : j₁ = 2 * k)
  have hj2_eq : (j₂ : ℝ) = (2 * k + 1 : ℝ) := by exact_mod_cast (by omega : j₂ = 2 * k + 1)
  exact ⟨m, k, by linarith, by linarith, by linarith, by linarith⟩

private noncomputable def dyadicFwdPiece (m : ℕ) (k : ℤ) (x y : ℝ) : ℝ × ℝ :=
  if (2 : ℝ) ^ (m + 2) * y < (4 * k + 3 : ℝ) then
    (x, 2 * y - (2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1))
  else
    (2 * y - (2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1), x)

private noncomputable def dyadicInvUpperPiece (m : ℕ) (k : ℤ) (u v : ℝ) : ℝ × ℝ :=
  (u, (v + (2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2)

private noncomputable def dyadicInvLowerPiece (m : ℕ) (k : ℤ) (u v : ℝ) : ℝ × ℝ :=
  (v, (u + (2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2)

private lemma dyadicFwdPiece_of_lt {m : ℕ} {k : ℤ} {x y : ℝ}
    (h : IsDyadicSep m k x y) (hy : (2 : ℝ) ^ (m + 2) * y < (4 * k + 3 : ℝ)) :
    IsDyadicSep m k (dyadicFwdPiece m k x y).1 (dyadicFwdPiece m k x y).2 ∧
      dyadicInvUpperPiece m k (dyadicFwdPiece m k x y).1 (dyadicFwdPiece m k x y).2 = (x, y) := by
  have hne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := pow_succ' 2 (m + 1)
  have hmul : (2 : ℝ) ^ (m + 1) * (2 * y - (2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1)) =
      2 * ((2 : ℝ) ^ (m + 1) * y) - (2 * k + 1 : ℝ) := by
    rw [mul_sub, ← mul_left_comm, mul_div_cancel₀ _ hne]
  rcases h with ⟨h1, h2, h3, _⟩
  have hy' := hy; rw [hpow] at hy'
  dsimp [dyadicFwdPiece, dyadicInvUpperPiece]; simp only [hy, ↓reduceIte]
  exact ⟨⟨h1, h2, by rw [hmul]; linarith, by rw [hmul]; linarith⟩, by ext <;> dsimp; ring⟩

private lemma dyadicFwdPiece_of_ge {m : ℕ} {k : ℤ} {x y : ℝ}
    (h : IsDyadicSep m k x y) (hy : ¬ (2 : ℝ) ^ (m + 2) * y < (4 * k + 3 : ℝ)) :
    IsDyadicSep m k (dyadicFwdPiece m k x y).2 (dyadicFwdPiece m k x y).1 ∧
      dyadicInvLowerPiece m k (dyadicFwdPiece m k x y).1 (dyadicFwdPiece m k x y).2 = (x, y) := by
  have hne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := pow_succ' 2 (m + 1)
  have hmul : (2 : ℝ) ^ (m + 1) * (2 * y - (2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1)) =
      2 * ((2 : ℝ) ^ (m + 1) * y) - (2 * k + 2 : ℝ) := by
    rw [mul_sub, ← mul_left_comm, mul_div_cancel₀ _ hne]
  rcases h with ⟨h1, h2, _, h4⟩
  have hy' := hy; rw [hpow] at hy'
  dsimp [dyadicFwdPiece, dyadicInvLowerPiece]; simp only [hy, ↓reduceIte]
  exact ⟨⟨h1, h2, by rw [hmul]; linarith, by rw [hmul]; linarith⟩, by ext <;> dsimp; ring⟩

private lemma dyadicInvUpperPiece_spec {m : ℕ} {k : ℤ} {u v : ℝ}
    (h : IsDyadicSep m k u v) :
    IsDyadicSep m k (dyadicInvUpperPiece m k u v).1 (dyadicInvUpperPiece m k u v).2 ∧
      (2 : ℝ) ^ (m + 2) * (dyadicInvUpperPiece m k u v).2 < (4 * k + 3 : ℝ) ∧
      dyadicFwdPiece m k (dyadicInvUpperPiece m k u v).1 (dyadicInvUpperPiece m k u v).2 =
        (u, v) := by
  have hne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := pow_succ' 2 (m + 1)
  have hmul : (2 : ℝ) ^ (m + 1) * ((v + (2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2) =
      ((2 : ℝ) ^ (m + 1) * v + (2 * k + 1 : ℝ)) / 2 := by
    rw [← mul_div_assoc, mul_add, mul_div_cancel₀ _ hne]
  rcases h with ⟨h1, h2, h3, h4⟩
  have hlt : (2 : ℝ) ^ (m + 2) * ((v + (2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2) <
      (4 * k + 3 : ℝ) := by rw [hpow, mul_assoc, hmul]; linarith
  dsimp [dyadicInvUpperPiece, dyadicFwdPiece]
  refine ⟨⟨h1, h2, by rw [hmul]; linarith, by rw [hmul]; linarith⟩, hlt, ?_⟩
  simp only [hlt, ↓reduceIte]; ext <;> dsimp; ring

private lemma dyadicInvLowerPiece_spec {m : ℕ} {k : ℤ} {u v : ℝ}
    (h : IsDyadicSep m k v u) :
    IsDyadicSep m k (dyadicInvLowerPiece m k u v).1 (dyadicInvLowerPiece m k u v).2 ∧
      ¬ (2 : ℝ) ^ (m + 2) * (dyadicInvLowerPiece m k u v).2 < (4 * k + 3 : ℝ) ∧
      dyadicFwdPiece m k (dyadicInvLowerPiece m k u v).1 (dyadicInvLowerPiece m k u v).2 =
        (u, v) := by
  have hne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := pow_succ' 2 (m + 1)
  have hmul : (2 : ℝ) ^ (m + 1) * ((u + (2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2) =
      ((2 : ℝ) ^ (m + 1) * u + (2 * k + 2 : ℝ)) / 2 := by
    rw [← mul_div_assoc, mul_add, mul_div_cancel₀ _ hne]
  rcases h with ⟨h1, h2, h3, h4⟩
  have hge : ¬ (2 : ℝ) ^ (m + 2) * ((u + (2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2) <
      (4 * k + 3 : ℝ) := by rw [hpow, mul_assoc, hmul]; linarith
  dsimp [dyadicInvLowerPiece, dyadicFwdPiece]
  refine ⟨⟨h1, h2, by rw [hmul]; linarith, by rw [hmul]; linarith⟩, hge, ?_⟩
  simp only [hge, ↓reduceIte]; ext <;> dsimp; ring

private noncomputable def dyadicFwdVal (x y : ℝ) : ℝ × ℝ := by
  classical
  exact if h : ∃ m k, IsDyadicSep m k x y then
    dyadicFwdPiece h.choose h.choose_spec.choose x y
  else (x, y)

private noncomputable def dyadicInvVal (u v : ℝ) : ℝ × ℝ := by
  classical
  exact if h1 : ∃ m k, IsDyadicSep m k u v then
    dyadicInvUpperPiece h1.choose h1.choose_spec.choose u v
  else if h2 : ∃ m k, IsDyadicSep m k v u then
    dyadicInvLowerPiece h2.choose h2.choose_spec.choose u v
  else (u, v)

private lemma dyadicFwdVal_of_isDyadicSep {m : ℕ} {k : ℤ} {x y : ℝ}
    (h : IsDyadicSep m k x y) :
    dyadicFwdVal x y = dyadicFwdPiece m k x y := by
  classical
  have hex : ∃ m' k', IsDyadicSep m' k' x y := ⟨m, k, h⟩
  dsimp [dyadicFwdVal]; simp only [hex, ↓reduceDIte]
  obtain ⟨rfl, rfl⟩ := hex.choose_spec.choose_spec.unique h; rfl

private lemma dyadicFwdVal_of_eq {x y : ℝ} (h : x = y) :
    dyadicFwdVal x y = (x, y) := by
  classical
  subst h
  have hne : ¬ ∃ m k, IsDyadicSep m k x x := fun ⟨_, _, hmk⟩ ↦ lt_irrefl x hmk.lt
  dsimp [dyadicFwdVal]; simp only [hne, ↓reduceDIte]

private lemma dyadicInvVal_of_isDyadicSep_lt {m : ℕ} {k : ℤ} {u v : ℝ}
    (h : IsDyadicSep m k u v) :
    dyadicInvVal u v = dyadicInvUpperPiece m k u v := by
  classical
  have hex : ∃ m' k', IsDyadicSep m' k' u v := ⟨m, k, h⟩
  dsimp [dyadicInvVal]; simp only [hex, ↓reduceDIte]
  obtain ⟨rfl, rfl⟩ := hex.choose_spec.choose_spec.unique h; rfl

private lemma dyadicInvVal_of_isDyadicSep_gt {m : ℕ} {k : ℤ} {u v : ℝ}
    (h : IsDyadicSep m k v u) :
    dyadicInvVal u v = dyadicInvLowerPiece m k u v := by
  classical
  have hnot1 : ¬ ∃ m' k', IsDyadicSep m' k' u v := fun ⟨_, _, h'⟩ ↦ lt_asymm h.lt h'.lt
  have hex2 : ∃ m' k', IsDyadicSep m' k' v u := ⟨m, k, h⟩
  dsimp [dyadicInvVal]; simp only [hnot1, hex2, ↓reduceDIte]
  obtain ⟨rfl, rfl⟩ := hex2.choose_spec.choose_spec.unique h; rfl

private lemma dyadicInvVal_of_eq {u v : ℝ} (h : u = v) :
    dyadicInvVal u v = (u, v) := by
  classical
  subst h
  have hne : ¬ ∃ m k, IsDyadicSep m k u u := fun ⟨_, _, hmk⟩ ↦ lt_irrefl u hmk.lt
  dsimp [dyadicInvVal]; simp only [hne, ↓reduceDIte]

private lemma dyadicInvVal_dyadicFwdVal {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    dyadicInvVal (dyadicFwdVal x y).1 (dyadicFwdVal x y).2 = (x, y) := by
  rcases eq_or_lt_of_le hxy with heq | hlt
  · rw [dyadicFwdVal_of_eq heq, dyadicInvVal_of_eq heq]
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep hx0 hlt hy1
    rw [dyadicFwdVal_of_isDyadicSep hmk]
    by_cases hy : (2 : ℝ) ^ (m + 2) * y < (4 * k + 3 : ℝ)
    · obtain ⟨hsep, hinv⟩ := dyadicFwdPiece_of_lt hmk hy
      rw [dyadicInvVal_of_isDyadicSep_lt hsep, hinv]
    · obtain ⟨hsep, hinv⟩ := dyadicFwdPiece_of_ge hmk hy
      rw [dyadicInvVal_of_isDyadicSep_gt hsep, hinv]

private lemma dyadicFwdVal_dyadicInvVal {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    dyadicFwdVal (dyadicInvVal u v).1 (dyadicInvVal u v).2 = (u, v) := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep hu0 hlt hv1
    rw [dyadicInvVal_of_isDyadicSep_lt hmk]
    obtain ⟨hsep, _, hfwd⟩ := dyadicInvUpperPiece_spec hmk
    rw [dyadicFwdVal_of_isDyadicSep hsep, hfwd]
  · rw [dyadicInvVal_of_eq heq, dyadicFwdVal_of_eq heq]
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep hv0 hgt hu1
    rw [dyadicInvVal_of_isDyadicSep_gt hmk]
    obtain ⟨hsep, _, hfwd⟩ := dyadicInvLowerPiece_spec hmk
    rw [dyadicFwdVal_of_isDyadicSep hsep, hfwd]

private lemma dyadicInvVal_fst_le_snd {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (dyadicInvVal u v).1 ≤ (dyadicInvVal u v).2 := by
  rcases lt_trichotomy u v with hlt | heq | hgt
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep hu0 hlt hv1
    rw [dyadicInvVal_of_isDyadicSep_lt hmk]; exact (dyadicInvUpperPiece_spec hmk).1.lt.le
  · rw [dyadicInvVal_of_eq heq, heq]
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep hv0 hgt hu1
    rw [dyadicInvVal_of_isDyadicSep_gt hmk]; exact (dyadicInvLowerPiece_spec hmk).1.lt.le

private lemma isDyadicSep_box_bounds {m M : ℕ} {k k₀ : ℤ} {x₀ a b : ℝ}
    (h : IsDyadicSep m k a b) (hx₀ : x₀ ≤ a) (hbM : (2 : ℝ) ^ M * b < (k₀ + 1 : ℝ)) :
    x₀ ≤ a ∧ (2 : ℝ) ^ M * a < (k₀ + 1 : ℝ) ∧
      x₀ ≤ b ∧ (2 : ℝ) ^ M * b < (k₀ + 1 : ℝ) := by
  have hab : a < b := h.lt
  have hposM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  exact ⟨hx₀, lt_trans (mul_lt_mul_of_pos_left hab hposM) hbM, le_trans hx₀ hab.le, hbM⟩

private lemma dyadicFwdVal_mem_box {M : ℕ} {k₀ : ℤ} {x₀ x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1)
    (hk₀ : (k₀ : ℝ) ≤ (2 : ℝ) ^ M * x₀)
    (hx_low : x₀ ≤ x) (hy_high : (2 : ℝ) ^ M * y < (k₀ + 1 : ℝ)) :
    x₀ ≤ (dyadicFwdVal x y).1 ∧ (2 : ℝ) ^ M * (dyadicFwdVal x y).1 < (k₀ + 1 : ℝ) ∧
      x₀ ≤ (dyadicFwdVal x y).2 ∧ (2 : ℝ) ^ M * (dyadicFwdVal x y).2 < (k₀ + 1 : ℝ) := by
  have hposM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hx_high : (2 : ℝ) ^ M * x < (k₀ + 1 : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxy hposM.le) hy_high
  rcases eq_or_lt_of_le hxy with heq | hlt
  · rw [dyadicFwdVal_of_eq heq]; exact ⟨hx_low, hx_high, heq ▸ hx_low, hy_high⟩
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep hx0 hlt hy1
    rw [dyadicFwdVal_of_isDyadicSep hmk]
    have hx_k₀ : (k₀ : ℝ) ≤ (2 : ℝ) ^ M * x :=
      le_trans hk₀ (mul_le_mul_of_nonneg_left hx_low hposM.le)
    obtain ⟨_, _, hright⟩ := hmk.bounds_of_dyadic_box hx_k₀ hy_high
    have hpos_m1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hright' : (2 * k + 2 : ℝ) * (2 : ℝ) ^ M ≤ (k₀ + 1 : ℝ) * (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ']; linarith
    by_cases hy : (2 : ℝ) ^ (m + 2) * y < (4 * k + 3 : ℝ)
    · obtain ⟨hsep, _⟩ := dyadicFwdPiece_of_lt hmk hy
      have hb_high : (2 : ℝ) ^ M * (dyadicFwdPiece m k x y).2 < (k₀ + 1 : ℝ) := by
        nlinarith [hsep.2.2.2]
      have hx_low' : x₀ ≤ (dyadicFwdPiece m k x y).1 := by simp [dyadicFwdPiece, hy, hx_low]
      exact isDyadicSep_box_bounds hsep hx_low' hb_high
    · obtain ⟨hsep, _⟩ := dyadicFwdPiece_of_ge hmk hy
      have hb_high : (2 : ℝ) ^ M * (dyadicFwdPiece m k x y).1 < (k₀ + 1 : ℝ) := by
        nlinarith [hsep.2.2.2]
      have hx_low' : x₀ ≤ (dyadicFwdPiece m k x y).2 := by simp [dyadicFwdPiece, hy, hx_low]
      obtain ⟨h1, h2, h3, h4⟩ := isDyadicSep_box_bounds hsep hx_low' hb_high
      exact ⟨h3, h4, h1, h2⟩

private lemma dyadicInvVal_mem_box {M : ℕ} {k₀ : ℤ} {x₀ u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v < 1)
    (hk₀ : (k₀ : ℝ) ≤ (2 : ℝ) ^ M * x₀)
    (hu_low : x₀ ≤ u) (hu_high : (2 : ℝ) ^ M * u < (k₀ + 1 : ℝ))
    (hv_low : x₀ ≤ v) (hv_high : (2 : ℝ) ^ M * v < (k₀ + 1 : ℝ)) :
    x₀ ≤ (dyadicInvVal u v).1 ∧ (2 : ℝ) ^ M * (dyadicInvVal u v).1 < (k₀ + 1 : ℝ) ∧
      x₀ ≤ (dyadicInvVal u v).2 ∧ (2 : ℝ) ^ M * (dyadicInvVal u v).2 < (k₀ + 1 : ℝ) := by
  have hposM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  rcases lt_trichotomy u v with hlt | heq | hgt
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep hu0 hlt hv1
    rw [dyadicInvVal_of_isDyadicSep_lt hmk]
    have hu_k₀ : (k₀ : ℝ) ≤ (2 : ℝ) ^ M * u :=
      le_trans hk₀ (mul_le_mul_of_nonneg_left hu_low hposM.le)
    obtain ⟨_, _, hright⟩ := hmk.bounds_of_dyadic_box hu_k₀ hv_high
    have hpos_m1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hright' : (2 * k + 2 : ℝ) * (2 : ℝ) ^ M ≤ (k₀ + 1 : ℝ) * (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ']; linarith
    obtain ⟨hsep, _, _⟩ := dyadicInvUpperPiece_spec hmk
    have hb_high : (2 : ℝ) ^ M * (dyadicInvUpperPiece m k u v).2 < (k₀ + 1 : ℝ) := by
      nlinarith [hsep.2.2.2]
    exact isDyadicSep_box_bounds hsep hu_low hb_high
  · rw [dyadicInvVal_of_eq heq]; exact ⟨hu_low, hu_high, hv_low, hv_high⟩
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep hv0 hgt hu1
    rw [dyadicInvVal_of_isDyadicSep_gt hmk]
    have hv_k₀ : (k₀ : ℝ) ≤ (2 : ℝ) ^ M * v :=
      le_trans hk₀ (mul_le_mul_of_nonneg_left hv_low hposM.le)
    obtain ⟨_, _, hright⟩ := hmk.bounds_of_dyadic_box hv_k₀ hu_high
    have hpos_m1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hright' : (2 * k + 2 : ℝ) * (2 : ℝ) ^ M ≤ (k₀ + 1 : ℝ) * (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ']; linarith
    obtain ⟨hsep, _, _⟩ := dyadicInvLowerPiece_spec hmk
    have hb_high : (2 : ℝ) ^ M * (dyadicInvLowerPiece m k u v).2 < (k₀ + 1 : ℝ) := by
      nlinarith [hsep.2.2.2]
    exact isDyadicSep_box_bounds hsep hv_low hb_high

private lemma dyadicFwdVal_mem_Ico_zero_one {x y : ℝ}
    (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy1 : y < 1) :
    (0 ≤ (dyadicFwdVal x y).1 ∧ (dyadicFwdVal x y).1 < 1) ∧
      (0 ≤ (dyadicFwdVal x y).2 ∧ (dyadicFwdVal x y).2 < 1) := by
  have h := dyadicFwdVal_mem_box (M := 0) (k₀ := 0) (x₀ := 0) hx0 hxy hy1
    (by simp) hx0 (by simpa using hy1)
  simp only [pow_zero, one_mul, Int.cast_zero, zero_add] at h
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩

private lemma dyadicInvVal_mem_Ico_zero_one {u v : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (0 ≤ (dyadicInvVal u v).1 ∧ (dyadicInvVal u v).1 < 1) ∧
      (0 ≤ (dyadicInvVal u v).2 ∧ (dyadicInvVal u v).2 < 1) := by
  have h := dyadicInvVal_mem_box (M := 0) (k₀ := 0) (x₀ := 0) hu0 hu1 hv0 hv1
    (by simp) hu0 (by simpa using hu1) hv0 (by simpa using hv1)
  simp only [pow_zero, one_mul, Int.cast_zero, zero_add] at h
  exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩

private noncomputable def dyadicFwd (p : OrderedPair SorgenfreyUnitInterval) :
    SorgenfreyUnitInterval × SorgenfreyUnitInterval :=
  let h := dyadicFwdVal_mem_Ico_zero_one p.1.1.2.1 p.2 p.1.2.2.2
  (⟨SorgenfreyLine.ofReal (dyadicFwdVal p.1.1.1.toReal p.1.2.1.toReal).1, h.1.1, h.1.2⟩,
   ⟨SorgenfreyLine.ofReal (dyadicFwdVal p.1.1.1.toReal p.1.2.1.toReal).2, h.2.1, h.2.2⟩)

private noncomputable def dyadicInv
    (q : SorgenfreyUnitInterval × SorgenfreyUnitInterval) :
    OrderedPair SorgenfreyUnitInterval :=
  let h := dyadicInvVal_mem_Ico_zero_one q.1.2.1 q.1.2.2 q.2.2.1 q.2.2.2
  ⟨(⟨SorgenfreyLine.ofReal (dyadicInvVal q.1.1.toReal q.2.1.toReal).1, h.1.1, h.1.2⟩,
    ⟨SorgenfreyLine.ofReal (dyadicInvVal q.1.1.toReal q.2.1.toReal).2, h.2.1, h.2.2⟩),
   dyadicInvVal_fst_le_snd q.1.2.1 q.1.2.2 q.2.2.1 q.2.2.2⟩

private lemma exists_dyadic_upper_bound {x₀ : ℝ} {b : SorgenfreyLine} (hxb : x₀ < b.toReal) :
    ∃ (M : ℕ) (k₀ : ℤ),
      (k₀ : ℝ) ≤ (2 : ℝ) ^ M * x₀ ∧
      (2 : ℝ) ^ M * x₀ < (k₀ + 1 : ℝ) ∧
      ((k₀ + 1 : ℝ) / (2 : ℝ) ^ M) ≤ b.toReal := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxb)
  let M := n + 1
  let k₀ : ℤ := ⌊(2 : ℝ) ^ M * x₀⌋
  have hk1 : (k₀ : ℝ) ≤ (2 : ℝ) ^ M * x₀ := Int.floor_le _
  have hk2 : (2 : ℝ) ^ M * x₀ < (k₀ + 1 : ℝ) := Int.lt_floor_add_one _
  have hposM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have hposn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv := one_div_le_one_div_of_le hposn (nat_add_one_le_two_pow n)
  refine ⟨M, k₀, hk1, hk2, (div_le_iff₀ hposM).mpr ?_⟩
  have : 1 < (b.toReal - x₀) * (2 : ℝ) ^ M :=
    (div_lt_iff₀ hposM).mp (lt_of_le_of_lt hinv hn)
  nlinarith

private lemma isDyadicSep_of_mem_Ico {m : ℕ} {k : ℤ} {s t : ℝ}
    (hs1 : (2 * k : ℝ) / (2 : ℝ) ^ (m + 1) ≤ s)
    (hs2 : s < (2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1))
    (ht1 : (2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ t)
    (ht2 : t < (2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1)) :
    IsDyadicSep m k s t := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [div_le_iff₀ hpos] at hs1 ht1
  rw [lt_div_iff₀ hpos] at hs2 ht2
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma continuous_affine_sorgenfreyLine {r : ℝ} (hr : 0 < r) (c : ℝ) :
    Continuous (fun x : SorgenfreyLine ↦ SorgenfreyLine.ofReal (r * x.toReal + c)) := by
  have heq : (fun x : SorgenfreyLine ↦ SorgenfreyLine.ofReal (r * x.toReal + c)) =
      SorgenfreyLine.affineHomeomorph c r hr := by
    ext x
    rw [SorgenfreyLine.toReal_affineHomeomorph, SorgenfreyLine.toReal_ofReal, add_comm]
  exact heq ▸ (SorgenfreyLine.affineHomeomorph c r hr).continuous

private lemma continuous_dyadicFwd : Continuous dyadicFwd := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, nhds_prod_eq, Filter.tendsto_prod_iff',
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  rcases eq_or_lt_of_le p.2 with heq | hlt
  · have hpeq : p.1.1.1.toReal = p.1.2.1.toReal :=
      congrArg (fun z : SorgenfreyUnitInterval ↦ z.1.toReal) heq
    have hp1 : (dyadicFwd p).1.1 = p.1.1.1 := SorgenfreyLine.ext (by
      change (dyadicFwdVal p.1.1.1.toReal p.1.2.1.toReal).1 = p.1.1.1.toReal
      rw [dyadicFwdVal_of_eq hpeq])
    have hp2 : (dyadicFwd p).2.1 = p.1.1.1 := SorgenfreyLine.ext (by
      change (dyadicFwdVal p.1.1.1.toReal p.1.2.1.toReal).2 = p.1.1.1.toReal
      rw [dyadicFwdVal_of_eq hpeq, hpeq])
    rw [hp1, hp2,
      (SorgenfreyLine.hasBasis_nhds_Ico p.1.1.1).tendsto_right_iff,
      (SorgenfreyLine.hasBasis_nhds_Ico p.1.1.1).tendsto_right_iff]
    have hbox : ∀ b : SorgenfreyLine, p.1.1.1 < b →
        ∀ᶠ q : OrderedPair SorgenfreyUnitInterval in 𝓝 p,
          (dyadicFwd q).1.1 ∈ Set.Ico p.1.1.1 b ∧ (dyadicFwd q).2.1 ∈ Set.Ico p.1.1.1 b := by
      intro b hb
      obtain ⟨M, k₀, hk1, hk2, hkb⟩ := exists_dyadic_upper_bound hb
      have hposM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      let bM : SorgenfreyLine := SorgenfreyLine.ofReal ((k₀ + 1 : ℝ) / (2 : ℝ) ^ M)
      have hpbM : p.1.1.1 < bM := by
        rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal, lt_div_iff₀ hposM]
        linarith
      let B : Set SorgenfreyUnitInterval :=
        (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico p.1.1.1 bM
      have hU : IsOpen {q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B ∧ q.1.2 ∈ B} :=
        ((isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.1.1 bM).prod
          (isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.1.1 bM)).preimage continuous_subtype_val
      have hpU : p ∈ {q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B ∧ q.1.2 ∈ B} :=
        ⟨⟨le_rfl, hpbM⟩, heq ▸ ⟨le_rfl, hpbM⟩⟩
      refine Filter.eventually_of_mem (hU.mem_nhds hpU) fun q ⟨hq1, hq2⟩ ↦ ?_
      have hq2_high : (2 : ℝ) ^ M * q.1.2.1.toReal < (k₀ + 1 : ℝ) := by
        have hlt' : q.1.2.1.toReal < (k₀ + 1 : ℝ) / (2 : ℝ) ^ M := hq2.2
        rwa [lt_div_iff₀ hposM, mul_comm] at hlt'
      obtain ⟨hf1, hf2, hf3, hf4⟩ :=
        dyadicFwdVal_mem_box q.1.1.2.1 q.2 q.1.2.2.2 hk1 hq1.1 hq2_high
      have hf2' : (dyadicFwdVal q.1.1.1.toReal q.1.2.1.toReal).1 < b.toReal :=
        lt_of_lt_of_le ((lt_div_iff₀ hposM).mpr (by linarith)) hkb
      have hf4' : (dyadicFwdVal q.1.1.1.toReal q.1.2.1.toReal).2 < b.toReal :=
        lt_of_lt_of_le ((lt_div_iff₀ hposM).mpr (by linarith)) hkb
      exact ⟨⟨hf1, hf2'⟩, ⟨hf3, hf4'⟩⟩
    exact ⟨fun b hb ↦ (hbox b hb).mono fun _ h ↦ h.1, fun b hb ↦ (hbox b hb).mono fun _ h ↦ h.2⟩
  · have hlt_real : p.1.1.1.toReal < p.1.2.1.toReal := hlt
    obtain ⟨m, k, hmk⟩ := exists_isDyadicSep p.1.1.2.1 hlt_real p.1.2.2.2
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (m + 2) := by positivity
    have hpow2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := pow_succ' 2 (m + 1)
    let aL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k : ℝ) / (2 : ℝ) ^ (m + 1))
    let cL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1))
    let dL : SorgenfreyLine := SorgenfreyLine.ofReal ((4 * k + 3 : ℝ) / (2 : ℝ) ^ (m + 2))
    let bL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1))
    let B₁ : Set SorgenfreyUnitInterval :=
      (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico aL cL
    have hp1 : p.1.1 ∈ B₁ :=
      ⟨(div_le_iff₀ hpos1).mpr (by linarith [hmk.1]),
       (lt_div_iff₀ hpos1).mpr (by linarith [hmk.2.1])⟩
    by_cases hy : (2 : ℝ) ^ (m + 2) * p.1.2.1.toReal < (4 * k + 3 : ℝ)
    · let B₂ : Set SorgenfreyUnitInterval :=
        (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico cL dL
      have hp2 : p.1.2 ∈ B₂ :=
        ⟨(div_le_iff₀ hpos1).mpr (by linarith [hmk.2.2.1]),
         (lt_div_iff₀ hpos2).mpr (by linarith [hy])⟩
      have hU : IsOpen {q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B₁ ∧ q.1.2 ∈ B₂} :=
        ((isOpen_preimage_Ico_sorgenfreyUnitInterval aL cL).prod
          (isOpen_preimage_Ico_sorgenfreyUnitInterval cL dL)).preimage continuous_subtype_val
      have hmem : {q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B₁ ∧ q.1.2 ∈ B₂} ∈ 𝓝 p :=
        hU.mem_nhds ⟨hp1, hp2⟩
      have hfg : ∀ q ∈ {q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B₁ ∧ q.1.2 ∈ B₂},
          (dyadicFwd q).1.1 = q.1.1.1 ∧
            (dyadicFwd q).2.1 =
              SorgenfreyLine.ofReal
                (2 * q.1.2.1.toReal + -((2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1))) := by
        rintro q ⟨⟨hq1a, hq1c⟩, ⟨hq2c, hq2d⟩⟩
        have hq2d' : (2 : ℝ) ^ (m + 2) * q.1.2.1.toReal < (4 * k + 3 : ℝ) := by
          have : q.1.2.1.toReal < (4 * k + 3 : ℝ) / (2 : ℝ) ^ (m + 2) := hq2d
          rwa [lt_div_iff₀ hpos2, mul_comm] at this
        have hq2b : q.1.2.1.toReal < (2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1) := by
          rw [lt_div_iff₀ hpos1]; rw [hpow2] at hq2d'; linarith
        have hsep : IsDyadicSep m k q.1.1.1.toReal q.1.2.1.toReal :=
          isDyadicSep_of_mem_Ico hq1a hq1c hq2c hq2b
        refine ⟨SorgenfreyLine.ext ?_, SorgenfreyLine.ext ?_⟩
        · change (dyadicFwdVal q.1.1.1.toReal q.1.2.1.toReal).1 = q.1.1.1.toReal
          rw [dyadicFwdVal_of_isDyadicSep hsep]; simp [dyadicFwdPiece, hq2d']
        · change (dyadicFwdVal q.1.1.1.toReal q.1.2.1.toReal).2 = _
          rw [dyadicFwdVal_of_isDyadicSep hsep]; simp [dyadicFwdPiece, hq2d', sub_eq_add_neg]
      have hc1 : Continuous (fun q : OrderedPair SorgenfreyUnitInterval ↦ q.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hc2 : Continuous (fun q : OrderedPair SorgenfreyUnitInterval ↦
          SorgenfreyLine.ofReal
            (2 * q.1.2.1.toReal + -((2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1)))) :=
        (continuous_affine_sorgenfreyLine zero_lt_two _).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      exact ⟨hc1.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun q hq ↦ (hfg q hq).1.symm),
        hc2.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun q hq ↦ (hfg q hq).2.symm)⟩
    · let B₂ : Set SorgenfreyUnitInterval :=
        (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico dL bL
      have hp2 : p.1.2 ∈ B₂ :=
        ⟨(div_le_iff₀ hpos2).mpr (by linarith [hy]),
         (lt_div_iff₀ hpos1).mpr (by linarith [hmk.2.2.2])⟩
      have hU : IsOpen {q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B₁ ∧ q.1.2 ∈ B₂} :=
        ((isOpen_preimage_Ico_sorgenfreyUnitInterval aL cL).prod
          (isOpen_preimage_Ico_sorgenfreyUnitInterval dL bL)).preimage continuous_subtype_val
      have hmem : {q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B₁ ∧ q.1.2 ∈ B₂} ∈ 𝓝 p :=
        hU.mem_nhds ⟨hp1, hp2⟩
      have hfg : ∀ q ∈ {q : OrderedPair SorgenfreyUnitInterval | q.1.1 ∈ B₁ ∧ q.1.2 ∈ B₂},
          (dyadicFwd q).1.1 =
            SorgenfreyLine.ofReal
              (2 * q.1.2.1.toReal + -((2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1))) ∧
            (dyadicFwd q).2.1 = q.1.1.1 := by
        rintro q ⟨⟨hq1a, hq1c⟩, ⟨hq2d, hq2b⟩⟩
        have hq2d' : ¬ (2 : ℝ) ^ (m + 2) * q.1.2.1.toReal < (4 * k + 3 : ℝ) := by
          have : (4 * k + 3 : ℝ) / (2 : ℝ) ^ (m + 2) ≤ q.1.2.1.toReal := hq2d
          rw [div_le_iff₀ hpos2, mul_comm] at this; linarith
        have hq2c : (2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1) ≤ q.1.2.1.toReal := by
          rw [div_le_iff₀ hpos1]; rw [hpow2] at hq2d'; linarith
        have hsep : IsDyadicSep m k q.1.1.1.toReal q.1.2.1.toReal :=
          isDyadicSep_of_mem_Ico hq1a hq1c hq2c hq2b
        refine ⟨SorgenfreyLine.ext ?_, SorgenfreyLine.ext ?_⟩
        · change (dyadicFwdVal q.1.1.1.toReal q.1.2.1.toReal).1 = _
          rw [dyadicFwdVal_of_isDyadicSep hsep]; simp [dyadicFwdPiece, hq2d', sub_eq_add_neg]
        · change (dyadicFwdVal q.1.1.1.toReal q.1.2.1.toReal).2 = q.1.1.1.toReal
          rw [dyadicFwdVal_of_isDyadicSep hsep]; simp [dyadicFwdPiece, hq2d']
      have hc1 : Continuous (fun q : OrderedPair SorgenfreyUnitInterval ↦
          SorgenfreyLine.ofReal
            (2 * q.1.2.1.toReal + -((2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1)))) :=
        (continuous_affine_sorgenfreyLine zero_lt_two _).comp
          (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      have hc2 : Continuous (fun q : OrderedPair SorgenfreyUnitInterval ↦ q.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      exact ⟨hc1.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun q hq ↦ (hfg q hq).1.symm),
        hc2.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun q hq ↦ (hfg q hq).2.symm)⟩

private lemma continuous_dyadicInv : Continuous dyadicInv := by
  refine Continuous.subtype_mk (f := fun q ↦ (dyadicInv q).1) ?_ (fun q ↦ (dyadicInv q).2)
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt,
    @nhds_prod_eq SorgenfreyUnitInterval SorgenfreyUnitInterval _ _
      (dyadicInv p).1.1 (dyadicInv p).1.2,
    Filter.tendsto_prod_iff',
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff,
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
  rcases lt_trichotomy p.1.1.toReal p.2.1.toReal with hlt | heq | hgt
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep p.1.2.1 hlt p.2.2.2
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    let aL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k : ℝ) / (2 : ℝ) ^ (m + 1))
    let cL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1))
    let bL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1))
    let B₁ : Set SorgenfreyUnitInterval :=
      (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico aL cL
    let B₂ : Set SorgenfreyUnitInterval :=
      (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico cL bL
    have hp1 : p.1 ∈ B₁ :=
      ⟨(div_le_iff₀ hpos1).mpr (by linarith [hmk.1]),
       (lt_div_iff₀ hpos1).mpr (by linarith [hmk.2.1])⟩
    have hp2 : p.2 ∈ B₂ :=
      ⟨(div_le_iff₀ hpos1).mpr (by linarith [hmk.2.2.1]),
       (lt_div_iff₀ hpos1).mpr (by linarith [hmk.2.2.2])⟩
    have hU : IsOpen (B₁ ×ˢ B₂) :=
      (isOpen_preimage_Ico_sorgenfreyUnitInterval aL cL).prod
        (isOpen_preimage_Ico_sorgenfreyUnitInterval cL bL)
    have hmem : B₁ ×ˢ B₂ ∈ 𝓝 p := hU.mem_nhds ⟨hp1, hp2⟩
    have hfg : ∀ q ∈ B₁ ×ˢ B₂,
        (dyadicInv q).1.1.1 = q.1.1 ∧
          (dyadicInv q).1.2.1 =
            SorgenfreyLine.ofReal
              ((1 / 2 : ℝ) * q.2.1.toReal + ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2) := by
      rintro q ⟨⟨hq1a, hq1c⟩, ⟨hq2c, hq2b⟩⟩
      have hsep : IsDyadicSep m k q.1.1.toReal q.2.1.toReal :=
        isDyadicSep_of_mem_Ico hq1a hq1c hq2c hq2b
      refine ⟨SorgenfreyLine.ext ?_, SorgenfreyLine.ext ?_⟩
      · change (dyadicInvVal q.1.1.toReal q.2.1.toReal).1 = q.1.1.toReal
        rw [dyadicInvVal_of_isDyadicSep_lt hsep]; rfl
      · change (dyadicInvVal q.1.1.toReal q.2.1.toReal).2 = _
        rw [dyadicInvVal_of_isDyadicSep_lt hsep]; dsimp [dyadicInvUpperPiece]; ring
    have hc1 : Continuous (fun q : SorgenfreyUnitInterval × SorgenfreyUnitInterval ↦ q.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hc2 : Continuous (fun q : SorgenfreyUnitInterval × SorgenfreyUnitInterval ↦
        SorgenfreyLine.ofReal
          ((1 / 2 : ℝ) * q.2.1.toReal + ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2)) :=
      (continuous_affine_sorgenfreyLine (by norm_num) _).comp
        (continuous_subtype_val.comp continuous_snd)
    exact ⟨hc1.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun q hq ↦ (hfg q hq).1.symm),
      hc2.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun q hq ↦ (hfg q hq).2.symm)⟩
  · have hp_eq : p.1.1 = p.2.1 := SorgenfreyLine.ext heq
    have hp1 : (dyadicInv p).1.1.1 = p.1.1 := SorgenfreyLine.ext (by
      change (dyadicInvVal p.1.1.toReal p.2.1.toReal).1 = p.1.1.toReal
      rw [dyadicInvVal_of_eq heq])
    have hp2 : (dyadicInv p).1.2.1 = p.1.1 := SorgenfreyLine.ext (by
      change (dyadicInvVal p.1.1.toReal p.2.1.toReal).2 = p.1.1.toReal
      rw [dyadicInvVal_of_eq heq, heq])
    rw [hp1, hp2,
      (SorgenfreyLine.hasBasis_nhds_Ico p.1.1).tendsto_right_iff,
      (SorgenfreyLine.hasBasis_nhds_Ico p.1.1).tendsto_right_iff]
    have hbox : ∀ b : SorgenfreyLine, p.1.1 < b →
        ∀ᶠ q : SorgenfreyUnitInterval × SorgenfreyUnitInterval in 𝓝 p,
          (dyadicInv q).1.1.1 ∈ Set.Ico p.1.1 b ∧ (dyadicInv q).1.2.1 ∈ Set.Ico p.1.1 b := by
      intro b hb
      obtain ⟨M, k₀, hk1, hk2, hkb⟩ := exists_dyadic_upper_bound hb
      have hposM : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
      let bM : SorgenfreyLine := SorgenfreyLine.ofReal ((k₀ + 1 : ℝ) / (2 : ℝ) ^ M)
      have hpbM : p.1.1 < bM := by
        rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal, lt_div_iff₀ hposM]
        linarith
      let B : Set SorgenfreyUnitInterval :=
        (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico p.1.1 bM
      have hU : IsOpen (B ×ˢ B) :=
        (isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.1 bM).prod
          (isOpen_preimage_Ico_sorgenfreyUnitInterval p.1.1 bM)
      have hpU : p ∈ B ×ˢ B := ⟨⟨le_rfl, hpbM⟩, ⟨hp_eq.le, hp_eq ▸ hpbM⟩⟩
      refine Filter.eventually_of_mem (hU.mem_nhds hpU) fun q ⟨hq1, hq2⟩ ↦ ?_
      have hq1_high : (2 : ℝ) ^ M * q.1.1.toReal < (k₀ + 1 : ℝ) := by
        have hlt' : q.1.1.toReal < (k₀ + 1 : ℝ) / (2 : ℝ) ^ M := hq1.2
        rwa [lt_div_iff₀ hposM, mul_comm] at hlt'
      have hq2_high : (2 : ℝ) ^ M * q.2.1.toReal < (k₀ + 1 : ℝ) := by
        have hlt' : q.2.1.toReal < (k₀ + 1 : ℝ) / (2 : ℝ) ^ M := hq2.2
        rwa [lt_div_iff₀ hposM, mul_comm] at hlt'
      obtain ⟨hf1, hf2, hf3, hf4⟩ :=
        dyadicInvVal_mem_box q.1.2.1 q.1.2.2 q.2.2.1 q.2.2.2 hk1 hq1.1 hq1_high hq2.1 hq2_high
      have hf2' : (dyadicInvVal q.1.1.toReal q.2.1.toReal).1 < b.toReal :=
        lt_of_lt_of_le ((lt_div_iff₀ hposM).mpr (by linarith)) hkb
      have hf4' : (dyadicInvVal q.1.1.toReal q.2.1.toReal).2 < b.toReal :=
        lt_of_lt_of_le ((lt_div_iff₀ hposM).mpr (by linarith)) hkb
      exact ⟨⟨hf1, hf2'⟩, ⟨hf3, hf4'⟩⟩
    exact ⟨fun b hb ↦ (hbox b hb).mono fun _ h ↦ h.1, fun b hb ↦ (hbox b hb).mono fun _ h ↦ h.2⟩
  · obtain ⟨m, k, hmk⟩ := exists_isDyadicSep p.2.2.1 hgt p.1.2.2
    have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    let aL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k : ℝ) / (2 : ℝ) ^ (m + 1))
    let cL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k + 1 : ℝ) / (2 : ℝ) ^ (m + 1))
    let bL : SorgenfreyLine := SorgenfreyLine.ofReal ((2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1))
    let B₁ : Set SorgenfreyUnitInterval :=
      (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico cL bL
    let B₂ : Set SorgenfreyUnitInterval :=
      (Subtype.val : SorgenfreyUnitInterval → SorgenfreyLine) ⁻¹' Set.Ico aL cL
    have hp1 : p.1 ∈ B₁ :=
      ⟨(div_le_iff₀ hpos1).mpr (by linarith [hmk.2.2.1]),
       (lt_div_iff₀ hpos1).mpr (by linarith [hmk.2.2.2])⟩
    have hp2 : p.2 ∈ B₂ :=
      ⟨(div_le_iff₀ hpos1).mpr (by linarith [hmk.1]),
       (lt_div_iff₀ hpos1).mpr (by linarith [hmk.2.1])⟩
    have hU : IsOpen (B₁ ×ˢ B₂) :=
      (isOpen_preimage_Ico_sorgenfreyUnitInterval cL bL).prod
        (isOpen_preimage_Ico_sorgenfreyUnitInterval aL cL)
    have hmem : B₁ ×ˢ B₂ ∈ 𝓝 p := hU.mem_nhds ⟨hp1, hp2⟩
    have hfg : ∀ q ∈ B₁ ×ˢ B₂,
        (dyadicInv q).1.1.1 = q.2.1 ∧
          (dyadicInv q).1.2.1 =
            SorgenfreyLine.ofReal
              ((1 / 2 : ℝ) * q.1.1.toReal + ((2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2) := by
      rintro q ⟨⟨hq1c, hq1b⟩, ⟨hq2a, hq2c⟩⟩
      have hsep : IsDyadicSep m k q.2.1.toReal q.1.1.toReal :=
        isDyadicSep_of_mem_Ico hq2a hq2c hq1c hq1b
      refine ⟨SorgenfreyLine.ext ?_, SorgenfreyLine.ext ?_⟩
      · change (dyadicInvVal q.1.1.toReal q.2.1.toReal).1 = q.2.1.toReal
        rw [dyadicInvVal_of_isDyadicSep_gt hsep]; rfl
      · change (dyadicInvVal q.1.1.toReal q.2.1.toReal).2 = _
        rw [dyadicInvVal_of_isDyadicSep_gt hsep]; dsimp [dyadicInvLowerPiece]; ring
    have hc1 : Continuous (fun q : SorgenfreyUnitInterval × SorgenfreyUnitInterval ↦ q.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hc2 : Continuous (fun q : SorgenfreyUnitInterval × SorgenfreyUnitInterval ↦
        SorgenfreyLine.ofReal
          ((1 / 2 : ℝ) * q.1.1.toReal + ((2 * k + 2 : ℝ) / (2 : ℝ) ^ (m + 1)) / 2)) :=
      (continuous_affine_sorgenfreyLine (by norm_num) _).comp
        (continuous_subtype_val.comp continuous_fst)
    exact ⟨hc1.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun q hq ↦ (hfg q hq).1.symm),
      hc2.continuousAt.congr (Filter.eventuallyEq_of_mem hmem fun q hq ↦ (hfg q hq).2.symm)⟩

/-- Dyadic decomposition homeomorphism $\Delta_2([0, 1[) \simeq_t [0, 1[ \times [0, 1[$ on the
Sorgenfrey unit interval (Section 3, Corollary 3.2, `\label{sorinter}`). -/
noncomputable def sorgenfreyUnitIntervalOrderedPairHomeomorphProd :
    OrderedPair SorgenfreyUnitInterval ≃ₜ SorgenfreyUnitInterval × SorgenfreyUnitInterval where
  toFun := dyadicFwd
  invFun := dyadicInv
  left_inv p := by
    have h := dyadicInvVal_dyadicFwdVal p.1.1.2.1 p.2 p.1.2.2.2
    exact Subtype.ext (Prod.ext (Subtype.ext (SorgenfreyLine.ext (congrArg Prod.fst h)))
      (Subtype.ext (SorgenfreyLine.ext (congrArg Prod.snd h))))
  right_inv q := by
    have h := dyadicFwdVal_dyadicInvVal q.1.2.1 q.1.2.2 q.2.2.1 q.2.2.2
    exact Prod.ext (Subtype.ext (SorgenfreyLine.ext (congrArg Prod.fst h)))
      (Subtype.ext (SorgenfreyLine.ext (congrArg Prod.snd h)))
  continuous_toFun := continuous_dyadicFwd
  continuous_invFun := continuous_dyadicInv

/-- The ordered simplex $\Delta_2([0, 1[)$ of the Sorgenfrey unit interval is topologically
homogeneous (Section 3, Corollary 3.2, `\label{sorinter}`). -/
theorem isTopologicallyHomogeneous_orderedPair_sorgenfreyUnitInterval :
    IsTopologicallyHomogeneous (OrderedPair SorgenfreyUnitInterval) :=
  have : IsTopologicallyHomogeneous SorgenfreyUnitInterval :=
    SorgenfreyUnitInterval.isTopologicallyHomogeneous
  sorgenfreyUnitIntervalOrderedPairHomeomorphProd.symm.isTopologicallyHomogeneous

/-! ### 3. Homogeneity of $\Delta_2(\mathbb{S})$ and Corollary 3.2 (`\label{sorinter}`) -/

private noncomputable def orderedPairAffineMap (r : ℝ) (hr : 0 < r) (c : ℝ)
    (p : OrderedPair SorgenfreyLine) : OrderedPair SorgenfreyLine :=
  ⟨(SorgenfreyLine.affineHomeomorph c r hr p.1.1,
    SorgenfreyLine.affineHomeomorph c r hr p.1.2), by
    rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_affineHomeomorph,
      SorgenfreyLine.toReal_affineHomeomorph]
    have hxy : p.1.1.toReal ≤ p.1.2.toReal := p.2
    nlinarith⟩

private lemma continuous_orderedPairAffineMap (r : ℝ) (hr : 0 < r) (c : ℝ) :
    Continuous (orderedPairAffineMap r hr c) :=
  Continuous.subtype_mk
    (((SorgenfreyLine.affineHomeomorph c r hr).continuous.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      ((SorgenfreyLine.affineHomeomorph c r hr).continuous.comp
        (continuous_snd.comp continuous_subtype_val)))
    _

private noncomputable def orderedPairAffineHomeomorph (r : ℝ) (hr : 0 < r) (c : ℝ) :
    OrderedPair SorgenfreyLine ≃ₜ OrderedPair SorgenfreyLine where
  toFun := orderedPairAffineMap r hr c
  invFun := orderedPairAffineMap r⁻¹ (inv_pos.mpr hr) (-(r⁻¹ * c))
  left_inv p := by
    apply Subtype.ext; apply Prod.ext <;> apply SorgenfreyLine.ext <;>
      dsimp [orderedPairAffineMap] <;>
      rw [SorgenfreyLine.toReal_affineHomeomorph, SorgenfreyLine.toReal_affineHomeomorph] <;>
      field_simp [hr.ne'] <;> ring
  right_inv p := by
    apply Subtype.ext; apply Prod.ext <;> apply SorgenfreyLine.ext <;>
      dsimp [orderedPairAffineMap] <;>
      rw [SorgenfreyLine.toReal_affineHomeomorph, SorgenfreyLine.toReal_affineHomeomorph] <;>
      field_simp [hr.ne'] <;> ring
  continuous_toFun := continuous_orderedPairAffineMap r hr c
  continuous_invFun := continuous_orderedPairAffineMap r⁻¹ (inv_pos.mpr hr) (-(r⁻¹ * c))

private noncomputable def extendOrderedPairFun
    (f : OrderedPair SorgenfreyUnitInterval → OrderedPair SorgenfreyUnitInterval)
    (p : OrderedPair SorgenfreyLine) : OrderedPair SorgenfreyLine :=
  if h : p.1.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) ∧
      p.1.2 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) then
    let q := f ⟨(⟨p.1.1, h.1⟩, ⟨p.1.2, h.2⟩), p.2⟩
    ⟨(q.1.1.1, q.1.2.1), q.2⟩
  else
    p

private lemma extendOrderedPairFun_of_mem
    (f : OrderedPair SorgenfreyUnitInterval → OrderedPair SorgenfreyUnitInterval)
    {p : OrderedPair SorgenfreyLine}
    (hp : p.1.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) ∧
      p.1.2 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1)) :
    extendOrderedPairFun f p =
      ⟨((f ⟨(⟨p.1.1, hp.1⟩, ⟨p.1.2, hp.2⟩), p.2⟩).1.1.1,
        (f ⟨(⟨p.1.1, hp.1⟩, ⟨p.1.2, hp.2⟩), p.2⟩).1.2.1),
       (f ⟨(⟨p.1.1, hp.1⟩, ⟨p.1.2, hp.2⟩), p.2⟩).2⟩ := by
  unfold extendOrderedPairFun
  split_ifs
  rfl

private lemma extendOrderedPairFun_of_not_mem
    (f : OrderedPair SorgenfreyUnitInterval → OrderedPair SorgenfreyUnitInterval)
    {p : OrderedPair SorgenfreyLine}
    (hp : ¬ (p.1.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) ∧
      p.1.2 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1))) :
    extendOrderedPairFun f p = p := by
  unfold extendOrderedPairFun
  split_ifs
  rfl

private lemma continuous_extendOrderedPairFun
    {f : OrderedPair SorgenfreyUnitInterval → OrderedPair SorgenfreyUnitInterval}
    (hf : Continuous f) :
    Continuous (extendOrderedPairFun f) := by
  let I01 : Set SorgenfreyLine := Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1)
  let U : Set (OrderedPair SorgenfreyLine) :=
    {p : OrderedPair SorgenfreyLine | p.1.1 ∈ I01 ∧ p.1.2 ∈ I01}
  have hUclopen : IsClopen U :=
    ((SorgenfreyLine.isClopen_Ico _ _).prod
      (SorgenfreyLine.isClopen_Ico _ _)).preimage continuous_subtype_val
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ U
  · have hcontU : Continuous (U.domRestrict (extendOrderedPairFun f)) := by
      let emb : ↥U → OrderedPair SorgenfreyUnitInterval := fun x ↦
        ⟨(⟨x.1.1.1, x.2.1⟩, ⟨x.1.1.2, x.2.2⟩), x.1.2⟩
      let unemb : OrderedPair SorgenfreyUnitInterval → OrderedPair SorgenfreyLine := fun q ↦
        ⟨(q.1.1.1, q.1.2.1), q.2⟩
      have hemb : Continuous emb :=
        Continuous.subtype_mk
          ((Continuous.subtype_mk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _).prodMk
            (Continuous.subtype_mk
              (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _))
          _
      have hunemb : Continuous unemb :=
        Continuous.subtype_mk
          ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
            (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
          _
      have heq : U.domRestrict (extendOrderedPairFun f) = unemb ∘ f ∘ emb :=
        funext fun x ↦ extendOrderedPairFun_of_mem f x.2
      rw [heq]
      exact hunemb.comp (hf.comp hemb)
    exact (continuousOn_iff_continuous_domRestrict.mpr hcontU).continuousAt
      (hUclopen.isOpen.mem_nhds hp)
  · exact continuousAt_id.congr
      (Filter.eventuallyEq_of_mem (hUclopen.compl.isOpen.mem_nhds hp)
        fun q hq ↦ (extendOrderedPairFun_of_not_mem f hq).symm)

private noncomputable def extendOrderedPairHomeomorph
    (g : OrderedPair SorgenfreyUnitInterval ≃ₜ OrderedPair SorgenfreyUnitInterval) :
    OrderedPair SorgenfreyLine ≃ₜ OrderedPair SorgenfreyLine where
  toFun := extendOrderedPairFun g
  invFun := extendOrderedPairFun g.symm
  left_inv p := by
    by_cases hp : p.1.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) ∧
        p.1.2 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1)
    · rw [extendOrderedPairFun_of_mem _ hp]
      let q := g ⟨(⟨p.1.1, hp.1⟩, ⟨p.1.2, hp.2⟩), p.2⟩
      have hq : q.1.1.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) ∧
          q.1.2.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) :=
        ⟨q.1.1.2, q.1.2.2⟩
      rw [extendOrderedPairFun_of_mem _ hq]
      have hsymm : g.symm q = ⟨(⟨p.1.1, hp.1⟩, ⟨p.1.2, hp.2⟩), p.2⟩ :=
        g.symm_apply_apply _
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun z : OrderedPair SorgenfreyUnitInterval ↦ z.1.1.1) hsymm
      · exact congrArg (fun z : OrderedPair SorgenfreyUnitInterval ↦ z.1.2.1) hsymm
    · rw [extendOrderedPairFun_of_not_mem _ hp, extendOrderedPairFun_of_not_mem _ hp]
  right_inv p := by
    by_cases hp : p.1.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) ∧
        p.1.2 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1)
    · rw [extendOrderedPairFun_of_mem _ hp]
      let q := g.symm ⟨(⟨p.1.1, hp.1⟩, ⟨p.1.2, hp.2⟩), p.2⟩
      have hq : q.1.1.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) ∧
          q.1.2.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) :=
        ⟨q.1.1.2, q.1.2.2⟩
      rw [extendOrderedPairFun_of_mem _ hq]
      have happly : g q = ⟨(⟨p.1.1, hp.1⟩, ⟨p.1.2, hp.2⟩), p.2⟩ :=
        g.apply_symm_apply _
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun z : OrderedPair SorgenfreyUnitInterval ↦ z.1.1.1) happly
      · exact congrArg (fun z : OrderedPair SorgenfreyUnitInterval ↦ z.1.2.1) happly
    · rw [extendOrderedPairFun_of_not_mem _ hp, extendOrderedPairFun_of_not_mem _ hp]
  continuous_toFun := continuous_extendOrderedPairFun g.continuous
  continuous_invFun := continuous_extendOrderedPairFun g.symm.continuous

/-- The ordered simplex $\Delta_2(\mathbb{S})$ of the Sorgenfrey line is topologically homogeneous
(Section 3, Corollary 3.2, `\label{sorinter}`). -/
theorem isTopologicallyHomogeneous_orderedPair_sorgenfreyLine :
    IsTopologicallyHomogeneous (OrderedPair SorgenfreyLine) := by
  let p₀ : OrderedPair SorgenfreyLine :=
    ⟨(SorgenfreyLine.ofReal 0, SorgenfreyLine.ofReal 0), le_rfl⟩
  let p₁ : OrderedPair SorgenfreyLine :=
    ⟨(SorgenfreyLine.ofReal 0, SorgenfreyLine.ofReal (1 / 2)),
      SorgenfreyLine.ofReal_le_ofReal.mpr (by norm_num)⟩
  let u₀ : SorgenfreyUnitInterval :=
    ⟨SorgenfreyLine.ofReal 0, le_rfl, SorgenfreyLine.ofReal_lt_ofReal.mpr zero_lt_one⟩
  let u₁ : SorgenfreyUnitInterval :=
    ⟨SorgenfreyLine.ofReal (1 / 2), SorgenfreyLine.ofReal_le_ofReal.mpr (by norm_num),
      SorgenfreyLine.ofReal_lt_ofReal.mpr (by norm_num)⟩
  obtain ⟨g₀, hg₀⟩ :=
    isTopologicallyHomogeneous_orderedPair_sorgenfreyUnitInterval.exists_homeomorph_apply_eq
      (⟨(u₀, u₁), SorgenfreyLine.ofReal_le_ofReal.mpr (by norm_num)⟩ :
        OrderedPair SorgenfreyUnitInterval)
      ⟨(u₀, u₀), le_rfl⟩
  let gExt : OrderedPair SorgenfreyLine ≃ₜ OrderedPair SorgenfreyLine :=
    extendOrderedPairHomeomorph g₀
  have hgExt : gExt p₁ = p₀ := by
    change extendOrderedPairFun g₀ p₁ = p₀
    have hp₁ : p₁.1.1 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) ∧
        p₁.1.2 ∈ Set.Ico (SorgenfreyLine.ofReal 0) (SorgenfreyLine.ofReal 1) :=
      ⟨u₀.2, u₁.2⟩
    rw [extendOrderedPairFun_of_mem _ hp₁]
    have hq : g₀ ⟨(⟨p₁.1.1, hp₁.1⟩, ⟨p₁.1.2, hp₁.2⟩), p₁.2⟩ = ⟨(u₀, u₀), le_rfl⟩ := hg₀
    rw [hq]
  have htoZero : ∀ p : OrderedPair SorgenfreyLine,
      ∃ h : OrderedPair SorgenfreyLine ≃ₜ OrderedPair SorgenfreyLine, h p = p₀ := by
    intro p
    rcases eq_or_lt_of_le p.2 with heq | hlt
    · refine ⟨orderedPairAffineHomeomorph 1 zero_lt_one (-p.1.1.toReal), ?_⟩
      apply Subtype.ext
      apply Prod.ext <;> apply SorgenfreyLine.ext <;>
        dsimp [orderedPairAffineHomeomorph, orderedPairAffineMap, p₀] <;>
        rw [SorgenfreyLine.toReal_affineHomeomorph]
      · ring
      · have hpeq : p.1.2.toReal = p.1.1.toReal := congrArg SorgenfreyLine.toReal heq.symm
        linarith
    · have hdiff : 0 < p.1.2.toReal - p.1.1.toReal := sub_pos.mpr hlt
      let r : ℝ := 1 / (2 * (p.1.2.toReal - p.1.1.toReal))
      have hr : 0 < r := by positivity
      let hAff := orderedPairAffineHomeomorph r hr (-(r * p.1.1.toReal))
      have hhAff : hAff p = p₁ := by
        apply Subtype.ext
        apply Prod.ext <;> apply SorgenfreyLine.ext <;>
          dsimp [hAff, orderedPairAffineHomeomorph, orderedPairAffineMap, p₁, r] <;>
          rw [SorgenfreyLine.toReal_affineHomeomorph]
        · ring
        · have hne : p.1.2.toReal - p.1.1.toReal ≠ 0 := hdiff.ne'
          field_simp [hne]
          ring
      exact ⟨hAff.trans gExt, by rw [Homeomorph.trans_apply, hhAff, hgExt]⟩
  refine ⟨fun p q ↦ ?_⟩
  obtain ⟨hp, hhp⟩ := htoZero p
  obtain ⟨hq, hhq⟩ := htoZero q
  exact ⟨hp.trans hq.symm, by rw [Homeomorph.trans_apply, hhp, ← hhq, hq.symm_apply_apply]⟩

/-- **Corollary 3.2 (`\label{sorinter}`, unit-interval version)**: The hyperspace
$\mathcal{C}_1([0, 1[)$ of non-empty closed intervals of the Sorgenfrey unit interval is
topologically homogeneous. -/
theorem isTopologicallyHomogeneous_closedIntervalUnionHyperspace_sorgenfreyUnitInterval_one :
    IsTopologicallyHomogeneous (ClosedIntervalUnionHyperspace SorgenfreyUnitInterval 1) :=
  have : IsTopologicallyHomogeneous (OrderedPair SorgenfreyUnitInterval) :=
    isTopologicallyHomogeneous_orderedPair_sorgenfreyUnitInterval
  sorgenfreyUnitIntervalOrderedPairHomeomorphC1.isTopologicallyHomogeneous

/-- **Corollary 3.2 (`\label{sorinter}`)**: The hyperspace $\mathcal{C}_1(\mathbb{S})$ of
non-empty closed intervals of the Sorgenfrey line $\mathbb{S}$ is topologically homogeneous. -/
theorem isTopologicallyHomogeneous_closedIntervalUnionHyperspace_sorgenfreyLine_one :
    IsTopologicallyHomogeneous (ClosedIntervalUnionHyperspace SorgenfreyLine 1) :=
  have : IsTopologicallyHomogeneous (OrderedPair SorgenfreyLine) :=
    isTopologicallyHomogeneous_orderedPair_sorgenfreyLine
  sorgenfreyLineOrderedPairHomeomorphC1.isTopologicallyHomogeneous

end Papers.arxiv_2404_13741
