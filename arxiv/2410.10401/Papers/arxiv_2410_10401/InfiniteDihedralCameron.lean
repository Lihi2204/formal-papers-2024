module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Surbhi and Geetha Venkataraman,
"Infinite groups with isomorphic power graph and commuting graph", arXiv:2410.10401 (v1),
https://arxiv.org/abs/2410.10401v1. Original paper copyright (c) 2024 Surbhi and Geetha
Venkataraman, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Papers.arxiv_2410_10401.Groups
public import Papers.arxiv_2410_10401.HierarchyEquality
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# The Infinite Dihedral Group and P. J. Cameron's Stronger Question (`arXiv:2410.10401v1`)

This module formalizes the second half of Section 3 ("Infinite Groups", together with Theorem 5 of
Section 1) of Surbhi and Geetha Venkataraman, *Infinite groups with isomorphic power graph and
commuting graph* (`arXiv:2410.10401v1`), analyzing the graph hierarchy of the infinite dihedral
group $D_\infty$ (`DihedralGroup 0`, with `ZMod 0 = ℤ`) and resolving P. J. Cameron's stronger
question on cross-isomorphism between power graphs and commuting graphs:

1. **Graph hierarchy of the infinite dihedral group $D_\infty$**:
   - Exact commutativity criteria for rotations `DihedralGroup.r i` and reflections
     `DihedralGroup.sr j` in `DihedralGroup 0`: all rotations commute pairwise, a rotation `r i`
     commutes with a reflection `sr j` if and only if `i = 0`, and two reflections `sr i` and
     `sr j` commute if and only if `i = j` (so the identity `1 = r 0` is the unique central /
     universal vertex of `Group.totalCommutingGraph (DihedralGroup 0)`).
   - Subgroup structure of `DihedralGroup 0`: `Subgroup.zpowers (DihedralGroup.r 1)` is isomorphic
     to `Multiplicative ℤ`, whereas every commutative subgroup of `DihedralGroup 0` is cyclic, so
     `DihedralGroup 0` contains no subgroup isomorphic to `Multiplicative ℤ × Multiplicative ℤ`,
     `Multiplicative ℤ × Multiplicative (ZMod p)`, or
     `Multiplicative (ZMod p) × Multiplicative (ZMod p)` for any prime `p`.
   - Connecting to the general hierarchy characterizations in `HierarchyEquality`, we deduce
     `Group.powerGraph (DihedralGroup 0) < Group.enhancedPowerGraph (DihedralGroup 0)` and
     `Group.enhancedPowerGraph (DihedralGroup 0) = Group.totalCommutingGraph (DihedralGroup 0)`,
     hence `Group.powerGraph (DihedralGroup 0) ≠ Group.totalCommutingGraph (DihedralGroup 0)`.
2. **Power graph of the locally dihedral group $D_{2^\infty}$, coset bijections, and Cameron's
   stronger question**:
   - Adjacency characterization in `Group.powerGraph LocallyDihedralGroup`: any two distinct
     rotations `GeneralizedDihedral.rot c` and `GeneralizedDihedral.rot d` are adjacent (since both
     belong to a common finite cyclic $2$-subgroup `Subgroup.zpowers (pruferTwoGen m)`), whereas
     every reflection `GeneralizedDihedral.refl c` is a maximal involution
     (`Group.IsMaximalInvolution`) whose sole neighbor in `Group.powerGraph LocallyDihedralGroup`
     is `1 = GeneralizedDihedral.rot 1`.
   - For any bijection `e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)`, the coset extension
     `dihedralZeroEquivLocallyDihedral e : DihedralGroup 0 ≃ LocallyDihedralGroup` sending
     `r i ↦ rot (e i)` and `sr i ↦ refl (e i)` preserves and reflects adjacency between
     `Group.totalCommutingGraph (DihedralGroup 0)` and `Group.powerGraph LocallyDihedralGroup`
     if and only if `e 0 = 1` (`dihedralZeroEquivLocallyDihedral_isGraphIso_iff`; see
     **Source discrepancies**).
   - Constructing a pointed equivalence `intEquivPruferTwoPointed` sending `0 ↦ 1`, we obtain the
     explicit graph isomorphism `locallyDihedralPowerIsoDihedralZeroComm` between
     `Group.powerGraph LocallyDihedralGroup` and `Group.totalCommutingGraph (DihedralGroup 0)`,
     prove group non-isomorphism `not_nonempty_mulEquiv_dihedralZero_locallyDihedral`, prove
     `locallyDihedral_dihedralZero_powerGraph_iso_totalCommutingGraph_and_ne` and
     `exists_nonisomorphic_groups_powerGraph_iso_totalCommutingGraph_both_ne`, and decompose both
     graphs as `((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1))`.

## Main declarations

* `DihedralGroup.commute_r_r_zero`, `DihedralGroup.commute_r_sr_zero_iff`,
  `DihedralGroup.commute_sr_r_zero_iff`, `DihedralGroup.commute_sr_sr_zero_iff`,
  `DihedralGroup.totalCommutingGraph_zero_adj_iff`, `DihedralGroup.center_zero_eq_bot`.
* `DihedralGroup.zpowersROneZeroMulEquivMultiplicativeInt`,
  `DihedralGroup.exists_subgroup_zero_mulEquiv_multiplicative_int`,
  `DihedralGroup.isCyclic_of_commute_subgroup_zero`,
  `DihedralGroup.not_exists_subgroup_zero_mulEquiv_int_prod_int`,
  `DihedralGroup.not_exists_subgroup_zero_mulEquiv_int_prod_zmod`,
  `DihedralGroup.not_exists_subgroup_zero_mulEquiv_zmod_prod_self`.
* `DihedralGroup.powerGraph_zero_lt_enhancedPowerGraph`,
  `DihedralGroup.powerGraph_zero_ne_enhancedPowerGraph`,
  `DihedralGroup.enhancedPowerGraph_zero_eq_totalCommutingGraph`,
  `DihedralGroup.powerGraph_zero_ne_totalCommutingGraph`.
* `locallyDihedral_powerGraph_adj_rot_rot`, `isMaximalInvolution_locallyDihedral_refl`,
  `locallyDihedral_powerGraph_adj_refl_left_iff`,
  `locallyDihedral_powerGraph_adj_refl_right_iff`,
  `locallyDihedral_powerGraph_adj_iff`.
* `dihedralZeroEquivLocallyDihedral`, `dihedralZeroEquivLocallyDihedral_isGraphIso_iff`,
  `exists_equiv_not_isGraphIso_dihedralZeroEquivLocallyDihedral`,
  `intEquivPruferTwoPointed`, `locallyDihedralPowerIsoDihedralZeroComm`,
  `nonempty_locallyDihedral_powerGraph_iso_dihedralZero_totalCommutingGraph`.
* `not_nonempty_mulEquiv_dihedralZero_locallyDihedral`,
  `locallyDihedral_dihedralZero_powerGraph_iso_totalCommutingGraph_and_ne`,
  `exists_nonisomorphic_groups_powerGraph_iso_totalCommutingGraph_both_ne`,
  `dihedralZeroCommutingGraphIsoJoin`, `locallyDihedralPowerGraphIsoJoin`,
  `nonempty_dihedralZero_totalCommutingGraph_iso_join`,
  `nonempty_locallyDihedral_powerGraph_iso_join`.

## Source correspondence

Source correspondence in `arXiv:2410.10401v1`
(`infinite_groups_with_isomorphic-power_and_commuting_graphs_arxiv.tex` under
`arXiv:2410.10401`):
* Section 3, Infinite dihedral group $D_\infty$ and unlabelled Corollary (lines 380–391):
  `DihedralGroup.commute_r_r_zero`, `DihedralGroup.commute_r_sr_zero_iff`,
  `DihedralGroup.commute_sr_sr_zero_iff`,
  `DihedralGroup.exists_subgroup_zero_mulEquiv_multiplicative_int`,
  `DihedralGroup.not_exists_subgroup_zero_mulEquiv_int_prod_int`,
  `DihedralGroup.not_exists_subgroup_zero_mulEquiv_int_prod_zmod`,
  `DihedralGroup.not_exists_subgroup_zero_mulEquiv_zmod_prod_self`,
  `DihedralGroup.powerGraph_zero_lt_enhancedPowerGraph`,
  `DihedralGroup.powerGraph_zero_ne_enhancedPowerGraph`,
  `DihedralGroup.enhancedPowerGraph_zero_eq_totalCommutingGraph`,
  `DihedralGroup.powerGraph_zero_ne_totalCommutingGraph`.
* Section 1, `\label{thm5}` and Cameron's stronger question (lines 205–209), together with
  Section 3, unlabelled Theorem and structural join descriptions (lines 392–409):
  `locallyDihedral_powerGraph_adj_rot_rot`, `isMaximalInvolution_locallyDihedral_refl`,
  `dihedralZeroEquivLocallyDihedral`, `dihedralZeroEquivLocallyDihedral_isGraphIso_iff`,
  `locallyDihedralPowerIsoDihedralZeroComm`,
  `nonempty_locallyDihedral_powerGraph_iso_dihedralZero_totalCommutingGraph`,
  `not_nonempty_mulEquiv_dihedralZero_locallyDihedral`,
  `locallyDihedral_dihedralZero_powerGraph_iso_totalCommutingGraph_and_ne`,
  `exists_nonisomorphic_groups_powerGraph_iso_totalCommutingGraph_both_ne`,
  `nonempty_dihedralZero_totalCommutingGraph_iso_join`,
  `nonempty_locallyDihedral_powerGraph_iso_join`.

## Formalization Notes

* **Section 3, proof of unlabelled Theorem on $\mathrm{Pow}(D_{2^\infty}) \cong
  \mathrm{Com}(D_\infty)$ (lines 399–400)**: The proof takes an arbitrary bijection
  $f : \langle r \rangle \to C$ between the infinite cyclic rotation subgroup of $D_\infty$ and the
  Prüfer $2$-subgroup $C \le D_{2^\infty}$, extends it to $D_\infty \to D_{2^\infty}$ via
  $f(r^i t) = f(r^i) s$, and claims that for every reflection $x = r^i t$ and every rotation
  $y = r^j$, $x$ and $y$ are non-adjacent in $\mathrm{Com}(D_\infty)$ just as $f(x) = f(r^i) s$ and
  $f(y) = f(r^j)$ are non-adjacent in $\mathrm{Pow}(D_{2^\infty})$. In fact, at $j = 0$ the
  identity $r^0 = 1$ commutes with every reflection $r^i t$ in $D_\infty$, whereas in
  $\mathrm{Pow}(D_{2^\infty})$ the maximal involution $f(r^i) s$ is adjacent exclusively to the
  identity $1 \in C$. Consequently, the coset extension of $f$ is a graph isomorphism if and only
  if $f$ preserves the identity element ($f(1) = 1$, i.e., `e 0 = 1`; see
  `dihedralZeroEquivLocallyDihedral_isGraphIso_iff` and
  `exists_equiv_not_isGraphIso_dihedralZeroEquivLocallyDihedral`). Requiring $f(1) = 1$
  (`intEquivPruferTwoPointed`) immediately repairs the construction, leaving the theorem statement
  completely valid.
-/

@[expose] public section

namespace Papers.arxiv_2410_10401

open scoped Papers.arxiv_2410_10401

/-! ### 1. Commutativity, Subgroups, and Graph Hierarchy of the Infinite Dihedral Group -/

namespace DihedralGroup

open _root_.DihedralGroup

section InfiniteDihedral

/-- Any two rotations `r i` and `r j` in the infinite dihedral group `DihedralGroup 0` commute. -/
theorem commute_r_r_zero (i j : ZMod 0) :
    Commute (r i : DihedralGroup 0) (r j) := by
  rw [commute_iff_eq, r_mul_r, r_mul_r, add_comm]

/-- In `DihedralGroup 0`, a rotation `r i` commutes with a reflection `sr j` if and only if
`i = 0` (that is, `r i = 1`). -/
@[simp, grind =]
theorem commute_r_sr_zero_iff {i j : ZMod 0} :
    Commute (r i : DihedralGroup 0) (sr j) ↔ i = 0 := by
  rw [commute_iff_eq, r_mul_sr, sr_mul_r, sr.injEq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_zero, add_zero]⟩
  have h2 : (2 : ZMod 0) * i = 0 := by
    calc (2 : ZMod 0) * i = (j + i) - (j - i) := by ring
      _ = 0 := sub_eq_zero.mpr h.symm
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- In `DihedralGroup 0`, a reflection `sr i` commutes with a rotation `r j` if and only if
`j = 0` (that is, `r j = 1`). -/
@[simp, grind =]
theorem commute_sr_r_zero_iff {i j : ZMod 0} :
    Commute (sr i : DihedralGroup 0) (r j) ↔ j = 0 := by
  rw [Commute.symm_iff, commute_r_sr_zero_iff]

/-- In `DihedralGroup 0`, two reflections `sr i` and `sr j` commute if and only if `i = j`. -/
@[simp, grind =]
theorem commute_sr_sr_zero_iff {i j : ZMod 0} :
    Commute (sr i : DihedralGroup 0) (sr j) ↔ i = j := by
  rw [commute_iff_eq, sr_mul_sr, sr_mul_sr, r.injEq]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h2 : (2 : ZMod 0) * (j - i) = 0 := by
    calc (2 : ZMod 0) * (j - i) = (j - i) - (i - j) := by ring
      _ = 0 := sub_eq_zero.mpr h
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)).symm

/-- Complete adjacency characterization for `Group.totalCommutingGraph (DihedralGroup 0)`: distinct
elements commute if and only if either both are rotations (`r i` and `r j` with `i ≠ j`) or one is
the identity `r 0 = 1` and the other is a reflection `sr j`. -/
theorem totalCommutingGraph_zero_adj_iff {x y : DihedralGroup 0} :
    (Group.totalCommutingGraph (DihedralGroup 0)).Adj x y ↔
      (∃ i j : ZMod 0, i ≠ j ∧ x = r i ∧ y = r j) ∨
      (∃ j : ZMod 0, x = r 0 ∧ y = sr j) ∨
      (∃ i : ZMod 0, x = sr i ∧ y = r 0) := by
  rcases x with i | i <;> rcases y with j | j
  · simp [Group.totalCommutingGraph_adj, commute_r_r_zero]
  · simp only [Group.totalCommutingGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true,
      commute_r_sr_zero_iff, true_and, r.injEq, sr.injEq]
    exact ⟨fun hi ↦ Or.inr (Or.inl ⟨j, hi, rfl⟩), by
      rintro (⟨_, _, _, _, ⟨⟩⟩ | ⟨_, hi, _⟩ | ⟨_, ⟨⟩, _⟩)
      exact hi⟩
  · simp only [Group.totalCommutingGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true,
      commute_sr_r_zero_iff, true_and, r.injEq, sr.injEq]
    exact ⟨fun hj ↦ Or.inr (Or.inr ⟨i, rfl, hj⟩), by
      rintro (⟨_, _, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, _, hj⟩)
      exact hj⟩
  · simp only [Group.totalCommutingGraph_adj, ne_eq, sr.injEq, commute_sr_sr_zero_iff]
    exact ⟨fun ⟨hne, heq⟩ ↦ (hne heq).elim,
      by rintro (⟨_, _, _, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩ | ⟨_, _, ⟨⟩⟩)⟩

/-- The center of `DihedralGroup 0` is trivial (`⊥`), so `1 = r 0` is the sole universal vertex of
`Group.totalCommutingGraph (DihedralGroup 0)`. -/
theorem center_zero_eq_bot : Subgroup.center (DihedralGroup 0) = ⊥ := by
  rw [eq_bot_iff]
  rintro (i | i) hi
  · rw [Subgroup.mem_center_iff] at hi
    have h0 : Commute (r i : DihedralGroup 0) (sr 0) := (hi (sr 0)).symm
    rw [commute_r_sr_zero_iff.mp h0, r_zero]
    exact Subgroup.mem_bot.mpr rfl
  · rw [Subgroup.mem_center_iff] at hi
    have h1 : Commute (sr i : DihedralGroup 0) (r 1) := (hi (r 1)).symm
    exact absurd (commute_sr_r_zero_iff.mp h1) one_ne_zero

/-- The rotation `r 1` in `DihedralGroup 0` does not have finite order. -/
theorem not_isOfFinOrder_r_one_zero : ¬ IsOfFinOrder (r 1 : DihedralGroup 0) := by
  rw [← orderOf_eq_zero_iff]
  exact orderOf_r_one

/-- The cyclic subgroup `Subgroup.zpowers (r 1)` of `DihedralGroup 0` equals the full rotation
subgroup `TauCeti.dihedralRotations 0`. -/
theorem zpowers_r_one_zero_eq_dihedralRotations :
    Subgroup.zpowers (r 1 : DihedralGroup 0) = TauCeti.dihedralRotations 0 := by
  refine le_antisymm (Subgroup.zpowers_le.mpr (TauCeti.r_mem_dihedralRotations 1)) fun g hg ↦ ?_
  obtain ⟨i, rfl⟩ := TauCeti.mem_dihedralRotations_iff.mp hg
  rw [Subgroup.mem_zpowers_iff]
  refine ⟨ZMod.cast i, ?_⟩
  rw [r_one_zpow, ZMod.intCast_zmod_cast]

/-- Explicit group isomorphism `Subgroup.zpowers (r 1 : DihedralGroup 0) ≃* Multiplicative ℤ`
identifying `r i = (r 1) ^ i` with `Multiplicative.ofAdd i`. -/
def zpowersROneZeroMulEquivMultiplicativeInt :
    Subgroup.zpowers (r 1 : DihedralGroup 0) ≃* Multiplicative ℤ :=
  (MulEquiv.subgroupCongr zpowers_r_one_zero_eq_dihedralRotations).trans
    ((TauCeti.dihedralRotationsMulEquiv 0).trans (MulEquiv.refl (Multiplicative ℤ)))

/-- `DihedralGroup 0` contains a subgroup isomorphic to `Multiplicative ℤ` (namely
`Subgroup.zpowers (r 1)`). -/
theorem exists_subgroup_zero_mulEquiv_multiplicative_int :
    ∃ H : Subgroup (DihedralGroup 0), Nonempty (H ≃* Multiplicative ℤ) :=
  ⟨Subgroup.zpowers (r 1), ⟨zpowersROneZeroMulEquivMultiplicativeInt⟩⟩

/-- Every subgroup `H ≤ DihedralGroup 0` whose elements commute pairwise is cyclic: either `H` is
contained in the cyclic rotation subgroup `TauCeti.dihedralRotations 0`, or `H` contains a
reflection `sr i₀` and equals `{1, sr i₀} = Subgroup.zpowers (sr i₀)`. -/
theorem isCyclic_of_commute_subgroup_zero {H : Subgroup (DihedralGroup 0)}
    (hcomm : ∀ a b : H, Commute (a : DihedralGroup 0) (b : DihedralGroup 0)) :
    IsCyclic H := by
  by_cases hle : H ≤ TauCeti.dihedralRotations 0
  · exact Subgroup.isCyclic_of_le hle
  · obtain ⟨g, hgH, hgR⟩ := IsConcreteLE.not_le_iff_exists.mp hle
    rcases g with i₀ | i₀
    · exact False.elim (hgR (TauCeti.r_mem_dihedralRotations i₀))
    · rw [isCyclic_iff_exists_zpowers_eq_top]
      refine ⟨⟨sr i₀, hgH⟩, (Subgroup.eq_top_iff' _).mpr fun y ↦ ?_⟩
      have hc : Commute (y : DihedralGroup 0) (sr i₀) := hcomm y ⟨sr i₀, hgH⟩
      rcases hy : (y : DihedralGroup 0) with j | j
      · rw [hy, commute_r_sr_zero_iff] at hc
        have hy1 : y = 1 := Subtype.ext (hy.trans (hc ▸ r_zero))
        rw [hy1]
        exact one_mem _
      · rw [hy, commute_sr_sr_zero_iff] at hc
        have hy_eq : y = ⟨sr i₀, hgH⟩ := Subtype.ext (hy.trans (congrArg sr hc))
        rw [hy_eq]
        exact Subgroup.mem_zpowers _

private lemma not_exists_subgroup_zero_mulEquiv_of_comm_not_isCyclic {A : Type*} [CommGroup A]
    (hA : ¬ IsCyclic A) :
    ¬ ∃ H : Subgroup (DihedralGroup 0), Nonempty (H ≃* A) := by
  rintro ⟨H, ⟨e⟩⟩
  have hcomm : ∀ a b : H, Commute (a : DihedralGroup 0) (b : DihedralGroup 0) := fun a b ↦ by
    have hmul : a * b = b * a := e.injective (by rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val hmul
  have hcycH : IsCyclic H := isCyclic_of_commute_subgroup_zero hcomm
  exact hA (isCyclic_of_surjective e.toMonoidHom e.surjective)

private lemma not_isCyclic_of_enhancedPowerGraph_ne_totalCommutingGraph {A : Type*} [Group A]
    (hne : Group.enhancedPowerGraph A ≠ Group.totalCommutingGraph A) :
    ¬ IsCyclic A := by
  intro hcyc
  apply hne
  exact le_antisymm (Group.enhancedPowerGraph_le_totalCommutingGraph A)
    (Group.enhancedPowerGraph_eq_top_of_isCyclic (G := A) ▸ le_top)

/-- `DihedralGroup 0` contains no subgroup isomorphic to `Multiplicative ℤ × Multiplicative ℤ`. -/
theorem not_exists_subgroup_zero_mulEquiv_int_prod_int :
    ¬ ∃ H : Subgroup (DihedralGroup 0),
      Nonempty (H ≃* Multiplicative ℤ × Multiplicative ℤ) := by
  refine not_exists_subgroup_zero_mulEquiv_of_comm_not_isCyclic ?_
  refine not_isCyclic_of_enhancedPowerGraph_ne_totalCommutingGraph fun heq ↦ ?_
  exact ((enhancedPowerGraph_eq_totalCommutingGraph_iff
    (Multiplicative ℤ × Multiplicative ℤ)).mp heq).1 ⟨⊤, ⟨Subgroup.topEquiv⟩⟩

/-- For every prime `p`, `DihedralGroup 0` contains no subgroup isomorphic to
`Multiplicative ℤ × Multiplicative (ZMod p)`. -/
theorem not_exists_subgroup_zero_mulEquiv_int_prod_zmod {p : ℕ} (hp : p.Prime) :
    ¬ ∃ H : Subgroup (DihedralGroup 0),
      Nonempty (H ≃* Multiplicative ℤ × Multiplicative (ZMod p)) := by
  refine not_exists_subgroup_zero_mulEquiv_of_comm_not_isCyclic ?_
  refine not_isCyclic_of_enhancedPowerGraph_ne_totalCommutingGraph fun heq ↦ ?_
  exact ((enhancedPowerGraph_eq_totalCommutingGraph_iff
    (Multiplicative ℤ × Multiplicative (ZMod p))).mp heq).2.1 ⟨p, ⊤, hp, ⟨Subgroup.topEquiv⟩⟩

/-- For every prime `p`, `DihedralGroup 0` contains no subgroup isomorphic to
`Multiplicative (ZMod p) × Multiplicative (ZMod p)`. -/
theorem not_exists_subgroup_zero_mulEquiv_zmod_prod_self {p : ℕ} (hp : p.Prime) :
    ¬ ∃ H : Subgroup (DihedralGroup 0),
      Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
  refine not_exists_subgroup_zero_mulEquiv_of_comm_not_isCyclic ?_
  refine not_isCyclic_of_enhancedPowerGraph_ne_totalCommutingGraph fun heq ↦ ?_
  exact ((enhancedPowerGraph_eq_totalCommutingGraph_iff
    (Multiplicative (ZMod p) × Multiplicative (ZMod p))).mp heq).2.2
    ⟨p, ⊤, hp, ⟨Subgroup.topEquiv⟩⟩

/-- The power graph of `DihedralGroup 0` is not equal to its enhanced power graph. -/
theorem powerGraph_zero_ne_enhancedPowerGraph :
    Group.powerGraph (DihedralGroup 0) ≠ Group.enhancedPowerGraph (DihedralGroup 0) := fun heq ↦
  ((powerGraph_eq_enhancedPowerGraph_iff (DihedralGroup 0)).mp heq).1
    exists_subgroup_zero_mulEquiv_multiplicative_int

/-- The power graph of `DihedralGroup 0` is a strict spanning subgraph of its enhanced power
graph. -/
theorem powerGraph_zero_lt_enhancedPowerGraph :
    Group.powerGraph (DihedralGroup 0) < Group.enhancedPowerGraph (DihedralGroup 0) :=
  lt_of_le_of_ne (Group.powerGraph_le_enhancedPowerGraph (DihedralGroup 0))
    powerGraph_zero_ne_enhancedPowerGraph

/-- The enhanced power graph and the commuting graph of `DihedralGroup 0` are equal. -/
theorem enhancedPowerGraph_zero_eq_totalCommutingGraph :
    Group.enhancedPowerGraph (DihedralGroup 0) = Group.totalCommutingGraph (DihedralGroup 0) := by
  rw [enhancedPowerGraph_eq_totalCommutingGraph_iff]
  refine ⟨not_exists_subgroup_zero_mulEquiv_int_prod_int, ?_, ?_⟩
  · rintro ⟨p, H, hp, hH⟩
    exact not_exists_subgroup_zero_mulEquiv_int_prod_zmod hp ⟨H, hH⟩
  · rintro ⟨p, H, hp, hH⟩
    exact not_exists_subgroup_zero_mulEquiv_zmod_prod_self hp ⟨H, hH⟩

/-- The power graph and the commuting graph of `DihedralGroup 0` are not equal. -/
theorem powerGraph_zero_ne_totalCommutingGraph :
    Group.powerGraph (DihedralGroup 0) ≠ Group.totalCommutingGraph (DihedralGroup 0) := by
  rw [← enhancedPowerGraph_zero_eq_totalCommutingGraph]
  exact powerGraph_zero_ne_enhancedPowerGraph

end InfiniteDihedral

end DihedralGroup

/-! ### 2. Power Graph of `LocallyDihedralGroup`, Coset Bijections, and Cameron's Question -/

section LocallyDihedralAndCameron

/-- Any two distinct rotations `GeneralizedDihedral.rot c` and `GeneralizedDihedral.rot d` (`c ≠ d`)
are adjacent in `Group.powerGraph LocallyDihedralGroup`, since both belong to a common finite cyclic
$2$-subgroup `Subgroup.zpowers (pruferTwoGen m)`. -/
theorem locallyDihedral_powerGraph_adj_rot_rot {c d : Multiplicative (Rat.PruferGroup 2)}
    (hcd : c ≠ d) :
    (Group.powerGraph LocallyDihedralGroup).Adj
      (GeneralizedDihedral.rot c) (GeneralizedDihedral.rot d) := by
  obtain ⟨k₁, hk₁⟩ := isPGroup_multiplicative_pruferTwo c
  obtain ⟨k₂, hk₂⟩ := isPGroup_multiplicative_pruferTwo d
  let m := max k₁ k₂
  have hc_pow : c ^ (2 ^ m) = 1 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_left k₁ k₂)
    have hm : m = k₁ + t := ht
    rw [hm, pow_add, pow_mul, hk₁, one_pow]
  have hd_pow : d ^ (2 ^ m) = 1 := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (le_max_right k₁ k₂)
    have hm : m = k₂ + t := ht
    rw [hm, pow_add, pow_mul, hk₂, one_pow]
  let g : LocallyDihedralGroup := GeneralizedDihedral.rot (pruferTwoGen m)
  let C : Subgroup LocallyDihedralGroup := Subgroup.zpowers g
  have hord_g : orderOf g = 2 ^ m := by
    change orderOf (SemidirectProduct.inl (pruferTwoGen m) : LocallyDihedralGroup) = 2 ^ m
    rw [orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
      orderOf_pruferTwoGen]
  have hcard : Nat.card C = 2 ^ m := by
    rw [Nat.card_zpowers, hord_g]
  have : Finite C := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have hcC : GeneralizedDihedral.rot c ∈ C := by
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_pruferTwoGen_iff.mpr hc_pow)
    exact ⟨t, GeneralizedDihedral.rot_zpow (pruferTwoGen m) t⟩
  have hdC : GeneralizedDihedral.rot d ∈ C := by
    obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_pruferTwoGen_iff.mpr hd_pow)
    exact ⟨t, GeneralizedDihedral.rot_zpow (pruferTwoGen m) t⟩
  let u : C := ⟨GeneralizedDihedral.rot c, hcC⟩
  let v : C := ⟨GeneralizedDihedral.rot d, hdC⟩
  have huv : u ≠ v := fun h ↦ hcd (GeneralizedDihedral.rot_inj.mp (congrArg Subtype.val h))
  have : Nontrivial C := ⟨⟨u, v, huv⟩⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    have hcard1 : Nat.card C = 1 := by rw [hcard, hm_zero, pow_zero]
    have hgt1 : 1 < Nat.card C := Finite.one_lt_card
    omega
  have hpp : IsPrimePow (Nat.card C) := by
    rw [hcard, isPrimePow_nat_iff]
    exact ⟨2, m, Nat.prime_two, hm_pos, rfl⟩
  have htop : Group.powerGraph C = ⊤ :=
    Group.powerGraph_eq_top_iff_of_nontrivial.mpr ⟨Subgroup.isCyclic_zpowers g, hpp⟩
  have hadjC : (Group.powerGraph C).Adj u v := htop.symm ▸ huv
  have hmap := (Group.powerGraphSubgroupIso C).map_rel_iff (a := u) (b := v)
  simp only [Group.powerGraphSubgroupIso_apply, SimpleGraph.induce_adj] at hmap
  exact hmap.mp hadjC

/-- Every reflection `GeneralizedDihedral.refl c` in `LocallyDihedralGroup` is a maximal involution
(`Group.IsMaximalInvolution`). -/
theorem isMaximalInvolution_locallyDihedral_refl (c : Multiplicative (Rat.PruferGroup 2)) :
    Group.IsMaximalInvolution (GeneralizedDihedral.refl c : LocallyDihedralGroup) := by
  rw [Group.isMaximalInvolution_iff_forall_zpowers_eq]
  refine ⟨GeneralizedDihedral.orderOf_refl c, fun y hy ↦ ?_⟩
  rcases GeneralizedDihedral.eq_rot_or_refl y with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · exfalso
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
    rw [GeneralizedDihedral.rot_zpow] at hk
    exact GeneralizedDihedral.rot_ne_refl (d ^ k) c hk
  · refine le_antisymm (Subgroup.zpowers_le.mpr hy) (Subgroup.zpowers_le.mpr ?_)
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
    have hmod := zpow_mod_orderOf (GeneralizedDihedral.refl d : LocallyDihedralGroup) k
    rw [GeneralizedDihedral.orderOf_refl, Nat.cast_ofNat] at hmod
    rw [← hmod] at hk
    rcases Int.emod_two_eq_zero_or_one k with hk0 | hk1
    · rw [hk0, zpow_zero] at hk
      exact False.elim (GeneralizedDihedral.refl_ne_rot c 1 hk.symm)
    · rw [hk1, zpow_one] at hk
      rw [hk]
      exact Subgroup.mem_zpowers _

/-- In `Group.powerGraph LocallyDihedralGroup`, a reflection `GeneralizedDihedral.refl c` is
adjacent to `y` if and only if `y = 1`. -/
@[grind =]
theorem locallyDihedral_powerGraph_adj_refl_left_iff
    {c : Multiplicative (Rat.PruferGroup 2)} {y : LocallyDihedralGroup} :
    (Group.powerGraph LocallyDihedralGroup).Adj (GeneralizedDihedral.refl c) y ↔ y = 1 :=
  Group.powerGraph_adj_iff_eq_one_of_isMaximalInvolution
    (isMaximalInvolution_locallyDihedral_refl c)

/-- In `Group.powerGraph LocallyDihedralGroup`, `x` is adjacent to a reflection
`GeneralizedDihedral.refl c` if and only if `x = 1`. -/
@[grind =]
theorem locallyDihedral_powerGraph_adj_refl_right_iff
    {x : LocallyDihedralGroup} {c : Multiplicative (Rat.PruferGroup 2)} :
    (Group.powerGraph LocallyDihedralGroup).Adj x (GeneralizedDihedral.refl c) ↔ x = 1 := by
  rw [SimpleGraph.adj_comm, locallyDihedral_powerGraph_adj_refl_left_iff]

/-- Complete adjacency characterization for `Group.powerGraph LocallyDihedralGroup`: two elements
are adjacent if and only if either both are distinct rotations (`rot c` and `rot d` with `c ≠ d`)
or one is `1 = rot 1` and the other is a reflection `refl c`. -/
theorem locallyDihedral_powerGraph_adj_iff {x y : LocallyDihedralGroup} :
    (Group.powerGraph LocallyDihedralGroup).Adj x y ↔
      (∃ c d : Multiplicative (Rat.PruferGroup 2),
        c ≠ d ∧ x = GeneralizedDihedral.rot c ∧ y = GeneralizedDihedral.rot d) ∨
      (∃ d : Multiplicative (Rat.PruferGroup 2), x = 1 ∧ y = GeneralizedDihedral.refl d) ∨
      (∃ c : Multiplicative (Rat.PruferGroup 2), x = GeneralizedDihedral.refl c ∧ y = 1) := by
  rcases GeneralizedDihedral.eq_rot_or_refl x with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;>
    rcases GeneralizedDihedral.eq_rot_or_refl y with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · constructor
    · intro h
      have hcd : c ≠ d := fun h' ↦ h.1 (congrArg GeneralizedDihedral.rot h')
      exact Or.inl ⟨c, d, hcd, rfl, rfl⟩
    · rintro (⟨c', d', hcd', hc', hd'⟩ | ⟨d', _, hd'⟩ | ⟨c', hc', _⟩)
      · rw [GeneralizedDihedral.rot_inj.mp hc', GeneralizedDihedral.rot_inj.mp hd']
        exact locallyDihedral_powerGraph_adj_rot_rot hcd'
      · exact False.elim (GeneralizedDihedral.rot_ne_refl d d' hd')
      · exact False.elim (GeneralizedDihedral.rot_ne_refl c c' hc')
  · rw [locallyDihedral_powerGraph_adj_refl_right_iff]
    exact ⟨fun hc1 ↦ Or.inr (Or.inl ⟨d, hc1, rfl⟩), by
      rintro (⟨_, _, _, _, hd'⟩ | ⟨_, hc1, _⟩ | ⟨_, hc', _⟩)
      · exact False.elim (GeneralizedDihedral.refl_ne_rot d _ hd')
      · exact hc1
      · exact False.elim (GeneralizedDihedral.rot_ne_refl c _ hc')⟩
  · rw [locallyDihedral_powerGraph_adj_refl_left_iff]
    exact ⟨fun hd1 ↦ Or.inr (Or.inr ⟨c, rfl, hd1⟩), by
      rintro (⟨_, _, _, hc', _⟩ | ⟨_, _, hd'⟩ | ⟨_, _, hd1⟩)
      · exact False.elim (GeneralizedDihedral.refl_ne_rot c _ hc')
      · exact False.elim (GeneralizedDihedral.rot_ne_refl d _ hd')
      · exact hd1⟩
  · rw [locallyDihedral_powerGraph_adj_refl_left_iff]
    exact ⟨fun hd1 ↦ False.elim (GeneralizedDihedral.refl_ne_rot d 1 (hd1.trans
      GeneralizedDihedral.rot_one.symm)), by
      rintro (⟨_, _, _, hc', _⟩ | ⟨_, hc1, _⟩ | ⟨_, _, hd1⟩)
      · exact False.elim (GeneralizedDihedral.refl_ne_rot c _ hc')
      · exact False.elim (GeneralizedDihedral.refl_ne_rot c 1 (hc1.trans
          GeneralizedDihedral.rot_one.symm))
      · exact False.elim (GeneralizedDihedral.refl_ne_rot d 1 (hd1.trans
          GeneralizedDihedral.rot_one.symm))⟩

/-- Coset bijection extension `DihedralGroup 0 ≃ LocallyDihedralGroup` induced by an equivalence
`e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)`, sending `DihedralGroup.r i` to
`GeneralizedDihedral.rot (e i)` and `DihedralGroup.sr i` to `GeneralizedDihedral.refl (e i)`
(using the definitional equality `ZMod 0 = ℤ`). -/
def dihedralZeroEquivLocallyDihedral
    (e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)) :
    DihedralGroup 0 ≃ LocallyDihedralGroup where
  toFun
    | .r i => GeneralizedDihedral.rot (e i)
    | .sr i => GeneralizedDihedral.refl (e i)
  invFun y :=
    if y.right = 1 then DihedralGroup.r (e.symm y.left)
    else DihedralGroup.sr (e.symm y.left)
  left_inv := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rintro (i | i)
    · simp only [GeneralizedDihedral.right_rot, ↓reduceIte, GeneralizedDihedral.left_rot]
      exact congrArg DihedralGroup.r (e.symm_apply_apply i)
    · simp only [GeneralizedDihedral.right_refl, hne, ↓reduceIte, GeneralizedDihedral.left_refl]
      exact congrArg DihedralGroup.sr (e.symm_apply_apply i)
  right_inv y := by
    have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
    rcases GeneralizedDihedral.eq_rot_or_refl y with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · simp only [GeneralizedDihedral.right_rot, ↓reduceIte, GeneralizedDihedral.left_rot,
        Equiv.apply_symm_apply]
    · simp only [GeneralizedDihedral.right_refl, hne, ↓reduceIte, GeneralizedDihedral.left_refl,
        Equiv.apply_symm_apply]

/-- Unfolding equation for `dihedralZeroEquivLocallyDihedral`. -/
theorem dihedralZeroEquivLocallyDihedral_def
    (e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)) (x : DihedralGroup 0) :
    dihedralZeroEquivLocallyDihedral e x =
      match x with
      | .r i => GeneralizedDihedral.rot (e i)
      | .sr i => GeneralizedDihedral.refl (e i) := rfl

@[simp, grind =]
theorem dihedralZeroEquivLocallyDihedral_r
    (e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)) (i : ZMod 0) :
    dihedralZeroEquivLocallyDihedral e (DihedralGroup.r i) =
      GeneralizedDihedral.rot (e i) := rfl

@[simp, grind =]
theorem dihedralZeroEquivLocallyDihedral_sr
    (e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)) (i : ZMod 0) :
    dihedralZeroEquivLocallyDihedral e (DihedralGroup.sr i) =
      GeneralizedDihedral.refl (e i) := rfl

@[simp, grind =]
theorem dihedralZeroEquivLocallyDihedral_symm_rot
    (e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)) (c : Multiplicative (Rat.PruferGroup 2)) :
    (dihedralZeroEquivLocallyDihedral e).symm (GeneralizedDihedral.rot c) =
      DihedralGroup.r (e.symm c : ZMod 0) := rfl

@[simp, grind =]
theorem dihedralZeroEquivLocallyDihedral_symm_refl
    (e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)) (c : Multiplicative (Rat.PruferGroup 2)) :
    (dihedralZeroEquivLocallyDihedral e).symm (GeneralizedDihedral.refl c) =
      DihedralGroup.sr (e.symm c : ZMod 0) := by
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  simp [dihedralZeroEquivLocallyDihedral, hne]

/-- **Sharp pointedness criterion for the coset bijection**: for any equivalence
`e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)`, the induced coset bijection
`dihedralZeroEquivLocallyDihedral e : DihedralGroup 0 ≃ LocallyDihedralGroup` preserves and
reflects edges between `Group.totalCommutingGraph (DihedralGroup 0)` and
`Group.powerGraph LocallyDihedralGroup` if and only if `e 0 = 1`. -/
theorem dihedralZeroEquivLocallyDihedral_isGraphIso_iff
    (e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)) :
    (∀ x y : DihedralGroup 0,
      (Group.totalCommutingGraph (DihedralGroup 0)).Adj x y ↔
        (Group.powerGraph LocallyDihedralGroup).Adj
          (dihedralZeroEquivLocallyDihedral e x) (dihedralZeroEquivLocallyDihedral e y)) ↔
      e 0 = 1 := by
  constructor
  · intro h
    have hadj : (Group.totalCommutingGraph (DihedralGroup 0)).Adj
        (DihedralGroup.r 0) (DihedralGroup.sr 0) := by
      rw [Group.totalCommutingGraph_adj]
      exact ⟨by decide, DihedralGroup.commute_r_sr_zero_iff.mpr rfl⟩
    have hpow := (h (DihedralGroup.r 0) (DihedralGroup.sr 0)).mp hadj
    rw [dihedralZeroEquivLocallyDihedral_r, dihedralZeroEquivLocallyDihedral_sr,
      locallyDihedral_powerGraph_adj_refl_right_iff, ← GeneralizedDihedral.rot_one,
      GeneralizedDihedral.rot_inj] at hpow
    exact hpow
  · intro he0 x y
    rcases x with i | i <;> rcases y with j | j
    · simp only [Group.totalCommutingGraph_adj, ne_eq, DihedralGroup.r.injEq,
        DihedralGroup.commute_r_r_zero, and_true, dihedralZeroEquivLocallyDihedral_r]
      refine ⟨fun hij ↦ locallyDihedral_powerGraph_adj_rot_rot (e.injective.ne hij),
        fun hadj hij ↦ ?_⟩
      subst hij
      exact hadj.1 rfl
    · simp only [Group.totalCommutingGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true,
        DihedralGroup.commute_r_sr_zero_iff, true_and, dihedralZeroEquivLocallyDihedral_r,
        dihedralZeroEquivLocallyDihedral_sr, locallyDihedral_powerGraph_adj_refl_right_iff,
        ← GeneralizedDihedral.rot_one, GeneralizedDihedral.rot_inj]
      exact ⟨fun hi ↦ hi ▸ he0, fun hi ↦ e.injective (hi.trans he0.symm)⟩
    · simp only [Group.totalCommutingGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true,
        DihedralGroup.commute_sr_r_zero_iff, true_and, dihedralZeroEquivLocallyDihedral_sr,
        dihedralZeroEquivLocallyDihedral_r, locallyDihedral_powerGraph_adj_refl_left_iff,
        ← GeneralizedDihedral.rot_one, GeneralizedDihedral.rot_inj]
      exact ⟨fun hj ↦ hj ▸ he0, fun hj ↦ e.injective (hj.trans he0.symm)⟩
    · simp only [Group.totalCommutingGraph_adj, ne_eq, DihedralGroup.sr.injEq,
        DihedralGroup.commute_sr_sr_zero_iff, dihedralZeroEquivLocallyDihedral_sr,
        locallyDihedral_powerGraph_adj_refl_left_iff, ← GeneralizedDihedral.rot_one]
      exact ⟨fun ⟨hne, heq⟩ ↦ (hne heq).elim,
        fun h ↦ False.elim (GeneralizedDihedral.refl_ne_rot _ 1 h)⟩

/-- Pointed equivalence `ℤ ≃ Multiplicative (Rat.PruferGroup 2)` sending `0` to `1`. -/
noncomputable def intEquivPruferTwoPointed :
    ℤ ≃ Multiplicative (Rat.PruferGroup 2) := by
  classical
  let e₀ : ℤ ≃ Multiplicative (Rat.PruferGroup 2) :=
    Classical.choice (inferInstance : Nonempty (ℤ ≃ Multiplicative (Rat.PruferGroup 2)))
  exact e₀.trans (Equiv.swap (e₀ 0) 1)

/-- `intEquivPruferTwoPointed` maps `0 : ℤ` to `1 : Multiplicative (Rat.PruferGroup 2)`. -/
@[simp, grind =]
theorem intEquivPruferTwoPointed_zero : intEquivPruferTwoPointed 0 = 1 := by
  classical
  simp [intEquivPruferTwoPointed]

/-- `intEquivPruferTwoPointed.symm` maps `1` to `0 : ℤ`. -/
@[simp, grind =]
theorem intEquivPruferTwoPointed_symm_one : intEquivPruferTwoPointed.symm 1 = 0 :=
  intEquivPruferTwoPointed.symm_apply_eq.mpr intEquivPruferTwoPointed_zero.symm

/-- Explicit counterexample showing that an unpointed bijection
`e : ℤ ≃ Multiplicative (Rat.PruferGroup 2)` (with `e 0 ≠ 1`) fails to induce a graph isomorphism
via `dihedralZeroEquivLocallyDihedral e`. -/
theorem exists_equiv_not_isGraphIso_dihedralZeroEquivLocallyDihedral :
    ∃ e : ℤ ≃ Multiplicative (Rat.PruferGroup 2),
      ¬ ∀ x y : DihedralGroup 0,
        (Group.totalCommutingGraph (DihedralGroup 0)).Adj x y ↔
          (Group.powerGraph LocallyDihedralGroup).Adj
            (dihedralZeroEquivLocallyDihedral e x) (dihedralZeroEquivLocallyDihedral e y) := by
  classical
  refine ⟨intEquivPruferTwoPointed.trans (Equiv.swap 1 pruferTwoInvolution), ?_⟩
  rw [dihedralZeroEquivLocallyDihedral_isGraphIso_iff]
  simp [pruferTwoInvolution_ne_one]

/-- Explicit graph isomorphism between `Group.powerGraph LocallyDihedralGroup`
($\mathrm{Pow}(D_{2^\infty})$) and `Group.totalCommutingGraph (DihedralGroup 0)`
($\mathrm{Com}(D_\infty)$). -/
noncomputable def locallyDihedralPowerIsoDihedralZeroComm :
    Group.powerGraph LocallyDihedralGroup ≃g Group.totalCommutingGraph (DihedralGroup 0) where
  toEquiv := (dihedralZeroEquivLocallyDihedral intEquivPruferTwoPointed).symm
  map_rel_iff' {x y} := by
    let e := intEquivPruferTwoPointed
    have h := (dihedralZeroEquivLocallyDihedral_isGraphIso_iff e).mpr intEquivPruferTwoPointed_zero
      ((dihedralZeroEquivLocallyDihedral e).symm x)
      ((dihedralZeroEquivLocallyDihedral e).symm y)
    simpa using h

/-- Unfolding equation for `locallyDihedralPowerIsoDihedralZeroComm`. -/
theorem locallyDihedralPowerIsoDihedralZeroComm_def :
    locallyDihedralPowerIsoDihedralZeroComm.toEquiv =
      (dihedralZeroEquivLocallyDihedral intEquivPruferTwoPointed).symm := rfl

@[simp, grind =]
theorem locallyDihedralPowerIsoDihedralZeroComm_rot
    (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyDihedralPowerIsoDihedralZeroComm (GeneralizedDihedral.rot c) =
      DihedralGroup.r (intEquivPruferTwoPointed.symm c : ZMod 0) := rfl

@[simp, grind =]
theorem locallyDihedralPowerIsoDihedralZeroComm_refl
    (c : Multiplicative (Rat.PruferGroup 2)) :
    locallyDihedralPowerIsoDihedralZeroComm (GeneralizedDihedral.refl c) =
      DihedralGroup.sr (intEquivPruferTwoPointed.symm c : ZMod 0) :=
  dihedralZeroEquivLocallyDihedral_symm_refl intEquivPruferTwoPointed c

@[simp, grind =]
theorem locallyDihedralPowerIsoDihedralZeroComm_symm_r (i : ZMod 0) :
    locallyDihedralPowerIsoDihedralZeroComm.symm (DihedralGroup.r i) =
      GeneralizedDihedral.rot (intEquivPruferTwoPointed i) := rfl

@[simp, grind =]
theorem locallyDihedralPowerIsoDihedralZeroComm_symm_sr (i : ZMod 0) :
    locallyDihedralPowerIsoDihedralZeroComm.symm (DihedralGroup.sr i) =
      GeneralizedDihedral.refl (intEquivPruferTwoPointed i) := rfl

/-- The power graph of the locally dihedral group `LocallyDihedralGroup` is isomorphic to the
commuting graph of the infinite dihedral group `DihedralGroup 0`. -/
theorem nonempty_locallyDihedral_powerGraph_iso_dihedralZero_totalCommutingGraph :
    Nonempty (Group.powerGraph LocallyDihedralGroup ≃g
      Group.totalCommutingGraph (DihedralGroup 0)) :=
  ⟨locallyDihedralPowerIsoDihedralZeroComm⟩

/-- The infinite dihedral group `DihedralGroup 0` and the locally dihedral group
`LocallyDihedralGroup` are not isomorphic as groups (since `LocallyDihedralGroup` is a torsion
group whereas `DihedralGroup.r 1 : DihedralGroup 0` has infinite order). -/
theorem not_nonempty_mulEquiv_dihedralZero_locallyDihedral :
    ¬ Nonempty (DihedralGroup 0 ≃* LocallyDihedralGroup) := by
  rintro ⟨e⟩
  have hfin : IsOfFinOrder (e (DihedralGroup.r 1)) :=
    isTorsion_locallyDihedralGroup (e (DihedralGroup.r 1))
  have hr1 : IsOfFinOrder (DihedralGroup.r 1 : DihedralGroup 0) := by
    simpa using e.symm.toMonoidHom.isOfFinOrder hfin
  exact DihedralGroup.not_isOfFinOrder_r_one_zero hr1

/-- Symmetric form of `not_nonempty_mulEquiv_dihedralZero_locallyDihedral`: `LocallyDihedralGroup`
is not isomorphic as a group to `DihedralGroup 0`. -/
theorem not_nonempty_mulEquiv_locallyDihedral_dihedralZero :
    ¬ Nonempty (LocallyDihedralGroup ≃* DihedralGroup 0) := fun ⟨e⟩ ↦
  not_nonempty_mulEquiv_dihedralZero_locallyDihedral ⟨e.symm⟩

private lemma locallyDihedral_powerGraph_ne_totalCommutingGraph' :
    Group.powerGraph LocallyDihedralGroup ≠ Group.totalCommutingGraph LocallyDihedralGroup := by
  intro heq
  let u : LocallyDihedralGroup := GeneralizedDihedral.rot pruferTwoInvolution
  let v : LocallyDihedralGroup := GeneralizedDihedral.refl 1
  have huv : u ≠ v := GeneralizedDihedral.rot_ne_refl _ _
  have hcomm : Commute u v := by
    have hz : u ∈ Subgroup.center LocallyDihedralGroup :=
      (GeneralizedDihedral.mem_center_rot_iff pruferTwoInvolution).mpr Fact.out
    exact (Subgroup.mem_center_iff.mp hz v).symm
  have hadj_comm : (Group.totalCommutingGraph LocallyDihedralGroup).Adj u v := ⟨huv, hcomm⟩
  have hadj_pow : (Group.powerGraph LocallyDihedralGroup).Adj u v := heq.symm ▸ hadj_comm
  have hu1 : u = 1 := locallyDihedral_powerGraph_adj_refl_right_iff.mp hadj_pow
  rw [← GeneralizedDihedral.rot_one] at hu1
  exact pruferTwoInvolution_ne_one (GeneralizedDihedral.rot_inj.mp hu1)

/-- Full statement of the cross-isomorphism theorem for `LocallyDihedralGroup` ($D_{2^\infty}$) and
`DihedralGroup 0` ($D_\infty$): $\mathrm{Pow}(D_{2^\infty}) \cong \mathrm{Com}(D_\infty)$, both
groups have power graph distinct from commuting graph, and the two groups are non-isomorphic. -/
theorem locallyDihedral_dihedralZero_powerGraph_iso_totalCommutingGraph_and_ne :
    Nonempty (Group.powerGraph LocallyDihedralGroup ≃g
      Group.totalCommutingGraph (DihedralGroup 0)) ∧
    Group.powerGraph (DihedralGroup 0) ≠ Group.totalCommutingGraph (DihedralGroup 0) ∧
    Group.powerGraph LocallyDihedralGroup ≠ Group.totalCommutingGraph LocallyDihedralGroup ∧
    ¬ Nonempty (LocallyDihedralGroup ≃* DihedralGroup 0) :=
  ⟨nonempty_locallyDihedral_powerGraph_iso_dihedralZero_totalCommutingGraph,
    DihedralGroup.powerGraph_zero_ne_totalCommutingGraph,
    locallyDihedral_powerGraph_ne_totalCommutingGraph',
    not_nonempty_mulEquiv_locallyDihedral_dihedralZero⟩

/-- **Positive resolution of P. J. Cameron's stronger question**: there exist two non-isomorphic
infinite groups `G₁` and `G₂` (`LocallyDihedralGroup` and `DihedralGroup 0`) such that
`Group.powerGraph G₁ ≠ Group.totalCommutingGraph G₁`,
`Group.powerGraph G₂ ≠ Group.totalCommutingGraph G₂`,
and `Group.powerGraph G₁` is isomorphic to `Group.totalCommutingGraph G₂`. -/
theorem exists_nonisomorphic_groups_powerGraph_iso_totalCommutingGraph_both_ne :
    ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂),
      Infinite G₁ ∧ Infinite G₂ ∧
      ¬ Nonempty (G₁ ≃* G₂) ∧
      Group.powerGraph G₁ ≠ Group.totalCommutingGraph G₁ ∧
      Group.powerGraph G₂ ≠ Group.totalCommutingGraph G₂ ∧
      Nonempty (Group.powerGraph G₁ ≃g Group.totalCommutingGraph G₂) :=
  ⟨LocallyDihedralGroup, DihedralGroup 0, inferInstance, inferInstance,
    inferInstance, inferInstance,
    not_nonempty_mulEquiv_locallyDihedral_dihedralZero,
    locallyDihedral_powerGraph_ne_totalCommutingGraph',
    DihedralGroup.powerGraph_zero_ne_totalCommutingGraph,
    nonempty_locallyDihedral_powerGraph_iso_dihedralZero_totalCommutingGraph⟩

/-! ### 3. Structural Join Decomposition -/

/-- Enumeration of the nonzero elements `{i : ZMod 0 // i ≠ 0}` by `ℕ`. -/
noncomputable def nonzeroZModZeroEquivNat : {i : ZMod 0 // i ≠ 0} ≃ ℕ := by
  have hcast_ne (n : ℕ) : ((n + 1 : ℕ) : ZMod 0) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff (ZMod 0) 0, zero_dvd_iff]
    omega
  have : Infinite {i : ZMod 0 // i ≠ 0} :=
    Infinite.of_injective
      (fun n : ℕ ↦ (⟨((n + 1 : ℕ) : ZMod 0), hcast_ne n⟩ : {i : ZMod 0 // i ≠ 0}))
      fun m n h ↦ by
        have h' : ((m + 1 : ℕ) : ZMod 0) = ((n + 1 : ℕ) : ZMod 0) := congrArg Subtype.val h
        have hm := ZMod.val_natCast 0 (m + 1)
        have hn := ZMod.val_natCast 0 (n + 1)
        rw [Nat.mod_zero] at hm hn
        have heq : m + 1 = n + 1 := hm.symm.trans ((congrArg ZMod.val h').trans hn)
        omega
  have hcnt : Countable (ZMod 0) := (inferInstance : Countable ℤ)
  have : Countable {i : ZMod 0 // i ≠ 0} := Subtype.val_injective.countable
  exact Classical.choice (inferInstance : Nonempty ({i : ZMod 0 // i ≠ 0} ≃ ℕ))

/-- Enumeration of `ZMod 0` by `ℕ`. -/
def zmodZeroEquivNat : ZMod 0 ≃ ℕ :=
  Denumerable.eqv ℤ

/-- Bijection partitioning `DihedralGroup 0` into non-identity rotations (`.inl (.inl n)`),
reflections (`.inl (.inr n)`), and the universal identity vertex `r 0` (`.inr 0`). -/
noncomputable def dihedralZeroEquivJoin : DihedralGroup 0 ≃ (ℕ ⊕ ℕ) ⊕ Fin 1 where
  toFun
    | .r i => if hi : i = 0 then .inr 0 else .inl (.inl (nonzeroZModZeroEquivNat ⟨i, hi⟩))
    | .sr i => .inl (.inr (zmodZeroEquivNat i))
  invFun
    | .inr _ => .r 0
    | .inl (.inl n) => .r (nonzeroZModZeroEquivNat.symm n).1
    | .inl (.inr n) => .sr (zmodZeroEquivNat.symm n)
  left_inv := by
    rintro (i | i)
    · by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
    · simp
  right_inv := by
    rintro ((n | n) | k)
    · have hne : (nonzeroZModZeroEquivNat.symm n).1 ≠ 0 := (nonzeroZModZeroEquivNat.symm n).2
      simp [hne]
    · simp
    · simp [Fin.eq_zero k]

private lemma dihedralZeroEquivJoin_r_zero :
    dihedralZeroEquivJoin (DihedralGroup.r 0) = .inr 0 := rfl

private lemma dihedralZeroEquivJoin_r_of_ne {i : ZMod 0} (hi : i ≠ 0) :
    dihedralZeroEquivJoin (DihedralGroup.r i) =
      .inl (.inl (nonzeroZModZeroEquivNat ⟨i, hi⟩)) := by
  simp [dihedralZeroEquivJoin, hi]

private lemma dihedralZeroEquivJoin_sr (i : ZMod 0) :
    dihedralZeroEquivJoin (DihedralGroup.sr i) = .inl (.inr (zmodZeroEquivNat i)) := rfl

/-- Explicit graph isomorphism decomposing `Group.totalCommutingGraph (DihedralGroup 0)` as the join
`((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1))` of a universal
identity vertex `Fin 1` with the disjoint union of a countably infinite clique (non-identity
rotations) and countably infinitely many isolated vertices (reflections, each forming a copy of
$K_2$ with the identity). -/
noncomputable def dihedralZeroCommutingGraphIsoJoin :
    Group.totalCommutingGraph (DihedralGroup 0) ≃g
      ((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1)) where
  toEquiv := dihedralZeroEquivJoin
  map_rel_iff' {x y} := by
    rcases x with i | i <;> rcases y with j | j
    · by_cases hi : i = 0 <;> by_cases hj : j = 0
      · subst hi hj
        rw [dihedralZeroEquivJoin_r_zero]
        simp
      · subst hi
        rw [dihedralZeroEquivJoin_r_zero, dihedralZeroEquivJoin_r_of_ne hj]
        exact ⟨fun _ ↦ ⟨fun h ↦ hj (DihedralGroup.r.inj h).symm,
            DihedralGroup.commute_r_r_zero 0 j⟩,
          fun _ ↦ SimpleGraph.join_adj_inr_inl 0 _⟩
      · subst hj
        rw [dihedralZeroEquivJoin_r_of_ne hi, dihedralZeroEquivJoin_r_zero]
        exact ⟨fun _ ↦ ⟨fun h ↦ hi (DihedralGroup.r.inj h),
            DihedralGroup.commute_r_r_zero i 0⟩,
          fun _ ↦ SimpleGraph.join_adj_inl_inr _ 0⟩
      · rw [dihedralZeroEquivJoin_r_of_ne hi, dihedralZeroEquivJoin_r_of_ne hj]
        simp [Subtype.ext_iff, DihedralGroup.commute_r_r_zero]
    · by_cases hi : i = 0
      · subst hi
        rw [dihedralZeroEquivJoin_r_zero, dihedralZeroEquivJoin_sr]
        exact ⟨fun _ ↦ ⟨(TauCeti.dihedralSr_ne_one j).symm,
            DihedralGroup.commute_r_sr_zero_iff.mpr rfl⟩,
          fun _ ↦ SimpleGraph.join_adj_inr_inl 0 _⟩
      · rw [dihedralZeroEquivJoin_r_of_ne hi, dihedralZeroEquivJoin_sr]
        simp [hi]
    · by_cases hj : j = 0
      · subst hj
        rw [dihedralZeroEquivJoin_sr, dihedralZeroEquivJoin_r_zero]
        exact ⟨fun _ ↦ ⟨TauCeti.dihedralSr_ne_one i,
            DihedralGroup.commute_sr_r_zero_iff.mpr rfl⟩,
          fun _ ↦ SimpleGraph.join_adj_inl_inr _ 0⟩
      · rw [dihedralZeroEquivJoin_sr, dihedralZeroEquivJoin_r_of_ne hj]
        simp [hj]
    · rw [dihedralZeroEquivJoin_sr, dihedralZeroEquivJoin_sr]
      simp only [SimpleGraph.join_adj_inl, SimpleGraph.sum_adj_inr, SimpleGraph.bot_adj,
        Group.totalCommutingGraph_adj, ne_eq, DihedralGroup.sr.injEq,
        DihedralGroup.commute_sr_sr_zero_iff]
      exact ⟨fun h ↦ h.elim, fun ⟨hne, heq⟩ ↦ hne heq⟩

/-- Structural decomposition of `Group.totalCommutingGraph (DihedralGroup 0)` as
`((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1))`: one countably
infinite complete graph on the translations and countably infinitely many copies of $K_2$ on the
reflections, all intersecting exclusively in the universal identity vertex. -/
theorem nonempty_dihedralZero_totalCommutingGraph_iso_join :
    Nonempty (Group.totalCommutingGraph (DihedralGroup 0) ≃g
      ((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1))) :=
  ⟨dihedralZeroCommutingGraphIsoJoin⟩

/-- Explicit graph isomorphism decomposing `Group.powerGraph LocallyDihedralGroup` as
`((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1))`. -/
noncomputable def locallyDihedralPowerGraphIsoJoin :
    Group.powerGraph LocallyDihedralGroup ≃g
      ((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1)) :=
  locallyDihedralPowerIsoDihedralZeroComm.trans dihedralZeroCommutingGraphIsoJoin

/-- Structural decomposition of `Group.powerGraph LocallyDihedralGroup` as
`((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1))`: one countably
infinite complete graph on the rotations and countably infinitely many copies of $K_2$ on the
reflections, all intersecting exclusively in the universal identity vertex. -/
theorem nonempty_locallyDihedral_powerGraph_iso_join :
    Nonempty (Group.powerGraph LocallyDihedralGroup ≃g
      ((⊤ : SimpleGraph ℕ) ⊕g (⊥ : SimpleGraph ℕ)).join (⊤ : SimpleGraph (Fin 1))) :=
  ⟨locallyDihedralPowerGraphIsoJoin⟩

end LocallyDihedralAndCameron

end Papers.arxiv_2410_10401
