module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "A result on the
   Chermak-Delgado measure of a finite group", arXiv:2408.16781 (2024-08-15),
   https://arxiv.org/abs/2408.16781. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Basic
public import PaperLib.GroupTheory.Finite.ChermakDelgado.Extremal
public import PaperLib.GroupTheory.Finite.ChermakDelgado.Lattice
public import PaperLib.GroupTheory.Finite.ChermakDelgado.MeasureImage
public import PaperLib.GroupTheory.Finite.ChermakDelgado.ProductHeight
public import PaperLib.GroupTheory.Finite.ChermakDelgado.Subnormality
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Definitions and Introductory Chermak–Delgado Properties (`arXiv:2408.16781`, Section 1)

Foundational definitions, equivalence-transfer APIs, and introductory Chermak–Delgado properties
supporting the formalization of Marius Tărnăuceanu, "A result on the Chermak-Delgado measure of a
finite group" (`arXiv:2408.16781`, Section 1; `main.tex`):

- **Recalled Chermak–Delgado properties** (`PaperLib.GroupTheory.Finite.ChermakDelgado`):
  monotonicity under centralizers (`Subgroup.chermakDelgadoMeasure_le_centralizer`,
  `Subgroup.chermakDelgadoMeasure_centralizer_eq_iff`), centralizer duality on $\mathcal{CD}(G)$
  (`Subgroup.IsChermakDelgado.centralizer`, `Subgroup.IsChermakDelgado.centralizer_centralizer`),
  characteristicity and $\mathcal{CD}(M) \simeq_o \mathcal{CD}(G)$ for the maximal member $M(G)$
  (`Group.instCharacteristicChermakDelgadoMax`, `Group.maxChermakDelgadoMeasure_chermakDelgadoMax`,
  `Subgroup.isChermakDelgado_subgroupOf_chermakDelgadoMax_iff`,
  `ChermakDelgado.chermakDelgadoMaxOrderIso`), and characteristicity, commutativity, and
  centrality containment for the minimal member (`Group.instCharacteristicChermakDelgadoMin`,
  `Group.instIsMulCommutativeChermakDelgadoMin`, `Group.center_le_chermakDelgadoMin`).
- **TH-$p$-groups** (`Papers.arxiv_2408_16781.IsTHPGroup`): $p$-groups (for a prime $p$) whose
  first ohm subgroup $\Omega_1(G)$ lies in the center $Z(G)$, equivalently those $p$-groups in
  which every element of order $p$ is central, together with isomorphism invariance.
- **Nontrivial cyclic and abelian subgroup families**
  (`Papers.arxiv_2408_16781.nontrivialCyclicSubgroups` and
  `Papers.arxiv_2408_16781.nontrivialAbelianSubgroups`): the sets $C(G)^*$ of nontrivial cyclic
  subgroups and nontrivial abelian subgroups of $G$, with membership, nonemptiness, containment, and
  isomorphism APIs.
- **Non-constancy of $m_G$**
  (`Papers.arxiv_2408_16781.exists_chermakDelgadoMeasure_ne_of_nontrivial`):
  existence of two subgroups with distinct Chermak–Delgado measures on any nontrivial finite group.
- **Cyclic and generalized quaternion helpers**: cyclic group isomorphism to
  `Multiplicative (ZMod n)` and exact exponent $2^{r+1}$ of `QuaternionGroup (2 ^ r)` for
  $r \ge 1$.

## Main declarations

- `Papers.arxiv_2408_16781.IsTHPGroup`, `Papers.arxiv_2408_16781.isTHPGroup_def`,
  `Papers.arxiv_2408_16781.isTHPGroup_iff`, `Papers.arxiv_2408_16781.IsTHPGroup.prime`,
  `Papers.arxiv_2408_16781.IsTHPGroup.isPGroup`,
  `Papers.arxiv_2408_16781.IsTHPGroup.ohm_one_le_center`,
  `Papers.arxiv_2408_16781.isTHPGroup_iff_forall_orderOf_eq_prime`,
  `Papers.arxiv_2408_16781.isTHPGroup_iff_of_mulEquiv`: TH-$p$-group predicate and API.
- `Papers.arxiv_2408_16781.nontrivialCyclicSubgroups`,
  `Papers.arxiv_2408_16781.nontrivialCyclicSubgroups_def`,
  `Papers.arxiv_2408_16781.mem_nontrivialCyclicSubgroups_iff`,
  `Papers.arxiv_2408_16781.zpowers_mem_nontrivialCyclicSubgroups_iff`,
  `Papers.arxiv_2408_16781.nontrivialCyclicSubgroups_nonempty`,
  `Papers.arxiv_2408_16781.map_mem_nontrivialCyclicSubgroups_iff`:
  nontrivial cyclic subgroups $C(G)^*$.
- `Papers.arxiv_2408_16781.nontrivialAbelianSubgroups`,
  `Papers.arxiv_2408_16781.nontrivialAbelianSubgroups_def`,
  `Papers.arxiv_2408_16781.mem_nontrivialAbelianSubgroups_iff`,
  `Papers.arxiv_2408_16781.mem_nontrivialAbelianSubgroups_of_mem_nontrivialCyclicSubgroups`,
  `Papers.arxiv_2408_16781.map_mem_nontrivialAbelianSubgroups_iff`:
  nontrivial abelian subgroups.
- `Papers.arxiv_2408_16781.exists_chermakDelgadoMeasure_ne_of_nontrivial`:
  non-constancy of $m_G$ on nontrivial finite groups.
- `Papers.arxiv_2408_16781.nonempty_mulEquiv_multiplicative_zmod_of_isCyclic`,
  `Papers.arxiv_2408_16781.quaternionGroup_exponent_two_pow`:
  structural helpers for cyclic groups and generalized quaternion $2$-groups.

## Source correspondence

- `main.tex` (Section 1, lines 53–88):
  - Recalled Chermak–Delgado properties (lines 60–64):
    `PaperLib.GroupTheory.Finite.ChermakDelgado.{Basic,Lattice,MeasureImage}`.
  - Non-constancy of $m_G$ on nontrivial finite groups (line 69):
    `Papers.arxiv_2408_16781.exists_chermakDelgadoMeasure_ne_of_nontrivial`.
  - TH-$p$-groups (line 71): `Papers.arxiv_2408_16781.IsTHPGroup`,
    `Papers.arxiv_2408_16781.isTHPGroup_iff_forall_orderOf_eq_prime`,
    `Papers.arxiv_2408_16781.isTHPGroup_iff_of_mulEquiv`.
  - Set $C(G)^*$ of nontrivial cyclic subgroups (line 74) and nontrivial abelian subgroups
    (line 85): `Papers.arxiv_2408_16781.nontrivialCyclicSubgroups`,
    `Papers.arxiv_2408_16781.nontrivialAbelianSubgroups`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_16781

/-! ### 1. TH-p-Groups -/

section IsTHPGroup

/-- A group $G$ is a **TH-$p$-group** (`IsTHPGroup p G`) if $p$ is prime, $G$ is a
$p$-group, and the first ohm subgroup $\Omega_1(G) = (\top : \mathrm{Subgroup}\; G).\mathrm{ohm}\;
p\; 1$ is contained in the center $Z(G)$. -/
@[expose, nolint defsWithUnderscore]
def IsTHPGroup (p : ℕ) (G : Type*) [Group G] : Prop :=
  p.Prime ∧ IsPGroup p G ∧ (⊤ : Subgroup G).ohm p 1 ≤ Subgroup.center G

/-- Definitional expansion of `IsTHPGroup`. -/
theorem isTHPGroup_def (p : ℕ) (G : Type*) [Group G] :
    IsTHPGroup p G = (p.Prime ∧ IsPGroup p G ∧ (⊤ : Subgroup G).ohm p 1 ≤ Subgroup.center G) :=
  rfl

/-- Characterization of `IsTHPGroup p G`. -/
@[simp, grind =]
theorem isTHPGroup_iff {p : ℕ} {G : Type*} [Group G] :
    IsTHPGroup p G ↔ p.Prime ∧ IsPGroup p G ∧ (⊤ : Subgroup G).ohm p 1 ≤ Subgroup.center G :=
  Iff.rfl

/-- The prime parameter extracted from `IsTHPGroup p G`. -/
theorem IsTHPGroup.prime {p : ℕ} {G : Type*} [Group G] (hG : IsTHPGroup p G) : p.Prime :=
  hG.1

/-- The $p$-group property extracted from `IsTHPGroup p G`. -/
theorem IsTHPGroup.isPGroup {p : ℕ} {G : Type*} [Group G] (hG : IsTHPGroup p G) : IsPGroup p G :=
  hG.2.1

/-- Centrality of $\Omega_1(G)$ extracted from `IsTHPGroup p G`. -/
theorem IsTHPGroup.ohm_one_le_center {p : ℕ} {G : Type*} [Group G] (hG : IsTHPGroup p G) :
    (⊤ : Subgroup G).ohm p 1 ≤ Subgroup.center G :=
  hG.2.2

/-- A group $G$ is a TH-$p$-group if and only if $p$ is prime, $G$ is a $p$-group, and every
element of $G$ of order $p$ belongs to the center $Z(G)$. -/
theorem isTHPGroup_iff_forall_orderOf_eq_prime {p : ℕ} {G : Type*} [Group G] :
    IsTHPGroup p G ↔
      p.Prime ∧ IsPGroup p G ∧ ∀ g : G, orderOf g = p → g ∈ Subgroup.center G := by
  rw [isTHPGroup_iff]
  refine and_congr_right fun hp ↦ and_congr_right fun _ ↦ ?_
  rw [Subgroup.ohm_le_iff]
  refine ⟨fun h g hg ↦ h g (Subgroup.mem_top g) (by rw [pow_one, ← hg, pow_orderOf_eq_one]),
    fun h g _ hpow ↦ ?_⟩
  rw [pow_one] at hpow
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hpow) with h1 | hp_ord
  · rw [orderOf_eq_one_iff.mp h1]
    exact Subgroup.one_mem _
  · exact h g hp_ord

/-- Isomorphic groups are simultaneously TH-$p$-groups. -/
theorem isTHPGroup_iff_of_mulEquiv {p : ℕ} {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') :
    IsTHPGroup p G ↔ IsTHPGroup p G' := by
  rw [isTHPGroup_iff_forall_orderOf_eq_prime, isTHPGroup_iff_forall_orderOf_eq_prime]
  refine and_congr_right fun _ ↦ and_congr ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩ ?_
  refine ⟨fun h g' hg' ↦ ?_, fun h g hg ↦ ?_⟩
  · have hmem : e.symm g' ∈ Subgroup.center G := h (e.symm g') (by simpa using hg')
    rw [Subgroup.mem_center_iff] at hmem ⊢
    intro y'
    obtain ⟨y, rfl⟩ := e.surjective y'
    have hy := congrArg e (hmem y)
    simpa only [map_mul, e.apply_symm_apply] using hy
  · have hmem : e g ∈ Subgroup.center G' := h (e g) (by simpa using hg)
    rw [Subgroup.mem_center_iff] at hmem ⊢
    intro y
    exact e.injective (by simpa only [map_mul] using hmem (e y))

end IsTHPGroup

/-! ### 2. Nontrivial Cyclic and Abelian Subgroups -/

section NontrivialSubgroups

/-- The set $C(G)^*$ of nontrivial cyclic subgroups of a group $G$. -/
@[expose, nolint defsWithUnderscore]
def nontrivialCyclicSubgroups (G : Type*) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G | H ≠ ⊥ ∧ IsCyclic H}

/-- Definitional expansion of `nontrivialCyclicSubgroups`. -/
theorem nontrivialCyclicSubgroups_def (G : Type*) [Group G] :
    nontrivialCyclicSubgroups G = {H : Subgroup G | H ≠ ⊥ ∧ IsCyclic H} :=
  rfl

/-- Membership characterization for `nontrivialCyclicSubgroups`. -/
@[simp, grind =]
theorem mem_nontrivialCyclicSubgroups_iff {G : Type*} [Group G] {H : Subgroup G} :
    H ∈ nontrivialCyclicSubgroups G ↔ H ≠ ⊥ ∧ IsCyclic H :=
  Iff.rfl

/-- The cyclic subgroup generated by $x \in G$ lies in $C(G)^*$ if and only if $x \ne 1$. -/
theorem zpowers_mem_nontrivialCyclicSubgroups_iff {G : Type*} [Group G] {x : G} :
    Subgroup.zpowers x ∈ nontrivialCyclicSubgroups G ↔ x ≠ 1 := by
  rw [mem_nontrivialCyclicSubgroups_iff, ne_eq, Subgroup.zpowers_eq_bot]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, inferInstance⟩⟩

/-- Every nontrivial group has at least one nontrivial cyclic subgroup. -/
theorem nontrivialCyclicSubgroups_nonempty (G : Type*) [Group G] [Nontrivial G] :
    (nontrivialCyclicSubgroups G).Nonempty := by
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  exact ⟨Subgroup.zpowers x, zpowers_mem_nontrivialCyclicSubgroups_iff.mpr hx⟩

/-- The set of nontrivial abelian subgroups of a group $G$. -/
@[expose, nolint defsWithUnderscore]
def nontrivialAbelianSubgroups (G : Type*) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G | H ≠ ⊥ ∧ IsMulCommutative H}

/-- Definitional expansion of `nontrivialAbelianSubgroups`. -/
theorem nontrivialAbelianSubgroups_def (G : Type*) [Group G] :
    nontrivialAbelianSubgroups G = {H : Subgroup G | H ≠ ⊥ ∧ IsMulCommutative H} :=
  rfl

/-- Membership characterization for `nontrivialAbelianSubgroups`. -/
@[simp, grind =]
theorem mem_nontrivialAbelianSubgroups_iff {G : Type*} [Group G] {H : Subgroup G} :
    H ∈ nontrivialAbelianSubgroups G ↔ H ≠ ⊥ ∧ IsMulCommutative H :=
  Iff.rfl

/-- Every nontrivial cyclic subgroup is a nontrivial abelian subgroup. -/
theorem mem_nontrivialAbelianSubgroups_of_mem_nontrivialCyclicSubgroups
    {G : Type*} [Group G] {H : Subgroup G} (hH : H ∈ nontrivialCyclicSubgroups G) :
    H ∈ nontrivialAbelianSubgroups G := by
  rw [mem_nontrivialCyclicSubgroups_iff] at hH
  exact mem_nontrivialAbelianSubgroups_iff.mpr ⟨hH.1, hH.2.isMulCommutative⟩

/-- Group isomorphisms preserve membership in `nontrivialCyclicSubgroups`. -/
theorem map_mem_nontrivialCyclicSubgroups_iff {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G} :
    H.map (e : G →* G') ∈ nontrivialCyclicSubgroups G' ↔ H ∈ nontrivialCyclicSubgroups G := by
  rw [mem_nontrivialCyclicSubgroups_iff, mem_nontrivialCyclicSubgroups_iff,
    ne_eq, ne_eq, Subgroup.map_eq_bot_iff_of_injective _ e.injective]
  exact and_congr_right fun _ ↦ (e.subgroupMap H).symm.isCyclic

/-- Group isomorphisms preserve membership in `nontrivialAbelianSubgroups`. -/
theorem map_mem_nontrivialAbelianSubgroups_iff {G G' : Type*} [Group G] [Group G']
    (e : G ≃* G') {H : Subgroup G} :
    H.map (e : G →* G') ∈ nontrivialAbelianSubgroups G' ↔ H ∈ nontrivialAbelianSubgroups G := by
  rw [mem_nontrivialAbelianSubgroups_iff, mem_nontrivialAbelianSubgroups_iff,
    ne_eq, ne_eq, Subgroup.map_eq_bot_iff_of_injective _ e.injective]
  refine and_congr_right fun _ ↦ ⟨fun (_ : IsMulCommutative _) ↦ ?_,
    fun (_ : IsMulCommutative _) ↦ ?_⟩
  · exact (e.subgroupMap H).symm.surjective.isMulCommutative
  · exact (e.subgroupMap H).surjective.isMulCommutative

end NontrivialSubgroups

/-! ### 3. Introductory Chermak–Delgado Non-Constancy -/

section ChermakDelgadoProperties

/-- Every nontrivial finite group admits two subgroups with distinct Chermak–Delgado measures. -/
theorem exists_chermakDelgadoMeasure_ne_of_nontrivial (G : Type*) [Group G] [Finite G]
    [Nontrivial G] :
    ∃ H₁ H₂ : Subgroup G, H₁.chermakDelgadoMeasure ≠ H₂.chermakDelgadoMeasure := by
  have h2 := Group.two_le_natCard_range_chermakDelgadoMeasure_of_nontrivial (G := G)
  have : Finite (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) :=
    (Set.finite_range _).to_subtype
  have hnt : Nontrivial (Set.range (Subgroup.chermakDelgadoMeasure (G := G))) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨_, H₁, rfl⟩, ⟨_, H₂, rfl⟩, hne⟩ :=
    exists_pair_ne (Set.range (Subgroup.chermakDelgadoMeasure (G := G)))
  exact ⟨H₁, H₂, fun heq ↦ hne (Subtype.ext heq)⟩

end ChermakDelgadoProperties

/-! ### 4. Reusable Cyclic and Generalized Quaternion Helpers -/

section StructuralHelpers

/-- Any cyclic group of positive finite cardinality $n$ is isomorphic to
`Multiplicative (ZMod n)`. -/
theorem nonempty_mulEquiv_multiplicative_zmod_of_isCyclic {G : Type*} [Group G] [IsCyclic G]
    {n : ℕ} (hn : Nat.card G = n) (hn_pos : 0 < n) :
    Nonempty (G ≃* Multiplicative (ZMod n)) := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hcard : Nat.card G = Nat.card (Multiplicative (ZMod n)) := by
    rw [hn, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card n]
  exact ⟨mulEquivOfCyclicCardEq hcard⟩

/-- For every $r \ge 1$, the generalized quaternion $2$-group `QuaternionGroup (2 ^ r)` of order
$2^{r+2}$ has exponent $2^{r+1}$. -/
theorem quaternionGroup_exponent_two_pow {r : ℕ} (hr : 1 ≤ r) :
    Monoid.exponent (QuaternionGroup (2 ^ r)) = 2 ^ (r + 1) := by
  rw [QuaternionGroup.exponent, lcm_eq_nat_lcm,
    Nat.lcm_eq_left (dvd_pow_self 2 (Nat.ne_of_gt hr)), pow_succ']

end StructuralHelpers

end Papers.arxiv_2408_16781
