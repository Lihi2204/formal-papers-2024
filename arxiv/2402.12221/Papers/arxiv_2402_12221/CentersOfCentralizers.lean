module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, "A lower bound on the size
   of maximal abelian subgroups", arXiv:2402.12221, https://arxiv.org/abs/2402.12221. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Subgroup.Centralizer

/-!
# Centers of Centralizers

This file formalizes Section 2 ("The Centers of Centralizers") and the centralizer-center set
definitions from Section 1 of Mark L. Lewis, "A lower bound on the size of maximal abelian
subgroups" (`arXiv:2402.12221`).

## Main definitions and results

* `centerCentralizer G a`: the subgroup $Z(a) = Z(C_G(a))$ embedded in $G$.
* `centerCentralizerSet G`: the family $\mathcal{Z}(G) = \{ Z(a) \mid a \in G \setminus Z(G) \}$.
* `centerCentralizerSetWithin G A`: the family $\mathcal{Z}(G \mid A) = \{ Z \in \mathcal{Z}(G)
  \mid Z \le A \}$.
* `center_eq_iInf_centralizer`: $Z(G) = \bigcap_{x \in G} C_G(x)$.
* `centerCentralizer_eq_iInf_centralizer`: $Z(a) = \bigcap_{b \in C_G(a)} C_G(b)$.
* `mem_centralizer_iff_centerCentralizer_le` and `centerCentralizer_le_iff_comm`:
  $a \in C_G(b) \iff Z(a) \le C_G(b) \iff Z(b) \le C_G(a)$.
* `isMulCommutative_iff_forall_centerCentralizer_le`: $H \le G$ is abelian iff
  $Z(a) \le C_G(b)$ for all $a, b \in H \setminus Z(G)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2402_12221

public section

/-- The center $Z(a) = Z(C_G(a))$ of the centralizer of an element $a \in G$, viewed as a
subgroup of $G$. -/
def centerCentralizer (G : Type*) [Group G] (a : G) : Subgroup G :=
  (Subgroup.center (Subgroup.centralizer ({a} : Set G))).map
    (Subgroup.centralizer ({a} : Set G)).subtype

/-- Definitional unfolding of `centerCentralizer`. -/
theorem centerCentralizer_def (G : Type*) [Group G] (a : G) :
    centerCentralizer G a =
      (Subgroup.center (Subgroup.centralizer ({a} : Set G))).map
        (Subgroup.centralizer ({a} : Set G)).subtype :=
  by rfl

/-- Membership characterization for `centerCentralizer G a`. -/
@[simp, grind =]
theorem mem_centerCentralizer_iff {G : Type*} [Group G] {a x : G} :
    x ∈ centerCentralizer G a ↔
      x ∈ Subgroup.centralizer ({a} : Set G) ∧
        ∀ y ∈ Subgroup.centralizer ({a} : Set G), y * x = x * y := by
  rw [centerCentralizer_def, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.2, fun z hz ↦ ?_⟩
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hy ⟨z, hz⟩)
  · rintro ⟨hx, hcomm⟩
    exact ⟨⟨x, hx⟩, Subgroup.mem_center_iff.mpr fun z ↦ Subtype.ext (hcomm z z.2), rfl⟩

/-- An element lies in `centerCentralizer G a` iff it centralizes all of `C_G({a})`. -/
theorem mem_centerCentralizer_iff_forall_comm {G : Type*} [Group G] {a x : G} :
    x ∈ centerCentralizer G a ↔
      ∀ y ∈ Subgroup.centralizer ({a} : Set G), y * x = x * y := by
  rw [mem_centerCentralizer_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact Subgroup.mem_centralizer_singleton_iff.mpr
    (h a (Subgroup.mem_centralizer_singleton_iff.mpr rfl)).symm

/-- Every element `a : G` lies in `centerCentralizer G a`. -/
theorem self_mem_centerCentralizer {G : Type*} [Group G] (a : G) :
    a ∈ centerCentralizer G a := by
  rw [mem_centerCentralizer_iff]
  refine ⟨Subgroup.mem_centralizer_singleton_iff.mpr rfl, fun y hy ↦ ?_⟩
  exact Subgroup.mem_centralizer_singleton_iff.mp hy

/-- The center of `G` is contained in `centerCentralizer G a`. -/
theorem center_le_centerCentralizer {G : Type*} [Group G] (a : G) :
    Subgroup.center G ≤ centerCentralizer G a := by
  intro z hz
  rw [mem_centerCentralizer_iff]
  exact ⟨Subgroup.center_le_centralizer {a} hz, fun y _ ↦ Subgroup.mem_center_iff.mp hz y⟩

/-- `centerCentralizer G a` is contained in the centralizer `C_G({a})`. -/
theorem centerCentralizer_le_centralizer {G : Type*} [Group G] (a : G) :
    centerCentralizer G a ≤ Subgroup.centralizer ({a} : Set G) := by
  intro x hx
  exact (mem_centerCentralizer_iff.mp hx).1

/-- `centerCentralizer G a` is an abelian subgroup of `G`. -/
instance isMulCommutative_centerCentralizer {G : Type*} [Group G] (a : G) :
    IsMulCommutative ↥(centerCentralizer G a) :=
  IsMulCommutative.of_setLike_mul_comm fun _ hx _ hy ↦
    (mem_centerCentralizer_iff.mp hy).2 _ (centerCentralizer_le_centralizer a hx)

/-- The set $\mathcal{Z}(G) = \{ Z(a) \mid a \in G \setminus Z(G) \}$ of centers of centralizers
of noncentral elements of `G`. -/
def centerCentralizerSet (G : Type*) [Group G] : Set (Subgroup G) :=
  {Z | ∃ a : G, a ∉ Subgroup.center G ∧ Z = centerCentralizer G a}

/-- Definitional unfolding of `centerCentralizerSet`. -/
theorem centerCentralizerSet_def (G : Type*) [Group G] :
    centerCentralizerSet G =
      {Z | ∃ a : G, a ∉ Subgroup.center G ∧ Z = centerCentralizer G a} :=
  by rfl

/-- Membership characterization for `centerCentralizerSet G`. -/
@[simp, grind =]
theorem mem_centerCentralizerSet_iff {G : Type*} [Group G] {Z : Subgroup G} :
    Z ∈ centerCentralizerSet G ↔
      ∃ a : G, a ∉ Subgroup.center G ∧ Z = centerCentralizer G a :=
  Iff.rfl

/-- The set $\mathcal{Z}(G \mid A) = \{ Z \in \mathcal{Z}(G) \mid Z \le A \}$ of members of
`centerCentralizerSet G` contained in `A`. -/
def centerCentralizerSetWithin (G : Type*) [Group G] (A : Subgroup G) : Set (Subgroup G) :=
  {Z ∈ centerCentralizerSet G | Z ≤ A}

/-- Definitional unfolding of `centerCentralizerSetWithin`. -/
theorem centerCentralizerSetWithin_def (G : Type*) [Group G] (A : Subgroup G) :
    centerCentralizerSetWithin G A = {Z ∈ centerCentralizerSet G | Z ≤ A} :=
  by rfl

/-- Membership characterization for `centerCentralizerSetWithin G A`. -/
@[simp, grind =]
theorem mem_centerCentralizerSetWithin_iff {G : Type*} [Group G] {A Z : Subgroup G} :
    Z ∈ centerCentralizerSetWithin G A ↔ Z ∈ centerCentralizerSet G ∧ Z ≤ A :=
  Iff.rfl

/-- Lemma (`\label{well}`): the center of `G` equals the intersection of all element
centralizers in `G`. -/
theorem center_eq_iInf_centralizer {G : Type*} [Group G] :
    Subgroup.center G = ⨅ x : G, Subgroup.centralizer ({x} : Set G) := by
  ext y
  simp only [Subgroup.mem_center_iff, Subgroup.mem_iInf, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h i ↦ (h i).symm, fun h g ↦ (h g).symm⟩

/-- Lemma (`\label{threee}`): for any `a : G`, `centerCentralizer G a` equals the intersection
of the centralizers `C_G({b})` over `b : C_G({a})`. -/
theorem centerCentralizer_eq_iInf_centralizer {G : Type*} [Group G] (a : G) :
    centerCentralizer G a =
      ⨅ b : Subgroup.centralizer ({a} : Set G), Subgroup.centralizer ({(b : G)} : Set G) := by
  ext x
  rw [mem_centerCentralizer_iff, Subgroup.mem_iInf]
  constructor
  · intro hx b
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hx.2 b b.2).symm
  · intro hx
    refine ⟨?_, fun y hy ↦ (Subgroup.mem_centralizer_singleton_iff.mp (hx ⟨y, hy⟩)).symm⟩
    exact hx ⟨a, Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩

/-- Bounded-infimum variant of Lemma (`\label{threee}`):
`centerCentralizer G a = ⨅ b ∈ Subgroup.centralizer ({a} : Set G), C_G({b})`. -/
theorem centerCentralizer_eq_biInf_centralizer {G : Type*} [Group G] (a : G) :
    centerCentralizer G a =
      ⨅ b ∈ Subgroup.centralizer ({a} : Set G), Subgroup.centralizer ({b} : Set G) := by
  rw [centerCentralizer_eq_iInf_centralizer]
  ext x
  simp

/-- Lemma (`\label{three}`, part 1): `a ∈ C_G({b})` iff `Z(a) ≤ C_G({b})`. -/
theorem mem_centralizer_iff_centerCentralizer_le {G : Type*} [Group G] {a b : G} :
    a ∈ Subgroup.centralizer ({b} : Set G) ↔
      centerCentralizer G a ≤ Subgroup.centralizer ({b} : Set G) := by
  constructor
  · intro hab x hx
    have hba : b ∈ Subgroup.centralizer ({a} : Set G) :=
      Subgroup.mem_centralizer_singleton_iff.mpr
        (Subgroup.mem_centralizer_singleton_iff.mp hab).symm
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      ((mem_centerCentralizer_iff.mp hx).2 b hba).symm
  · intro hle
    exact hle (self_mem_centerCentralizer a)

/-- Lemma (`\label{three}`, part 2): `Z(a) ≤ C_G({b})` iff `Z(b) ≤ C_G({a})`. -/
theorem centerCentralizer_le_iff_comm {G : Type*} [Group G] {a b : G} :
    centerCentralizer G a ≤ Subgroup.centralizer ({b} : Set G) ↔
      centerCentralizer G b ≤ Subgroup.centralizer ({a} : Set G) := by
  rw [← mem_centralizer_iff_centerCentralizer_le, ← mem_centralizer_iff_centerCentralizer_le,
    Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  exact ⟨Commute.symm, Commute.symm⟩

/-- Lemma (`\label{threef}`): a subgroup `H ≤ G` is abelian iff `Z(a) ≤ C_G({b})` for all
noncentral elements `a, b ∈ H \ Z(G)`. -/
theorem isMulCommutative_iff_forall_centerCentralizer_le {G : Type*} [Group G] (H : Subgroup G) :
    IsMulCommutative ↥H ↔
      ∀ a ∈ H, a ∉ Subgroup.center G → ∀ b ∈ H, b ∉ Subgroup.center G →
        centerCentralizer G a ≤ Subgroup.centralizer ({b} : Set G) := by
  constructor
  · intro hH a ha _ b hb _
    rw [← mem_centralizer_iff_centerCentralizer_le, Subgroup.mem_centralizer_singleton_iff]
    exact setLike_mul_comm ha hb
  · intro h
    refine IsMulCommutative.of_setLike_mul_comm fun a ha b hb ↦ ?_
    by_cases haZ : a ∈ Subgroup.center G
    · exact (Subgroup.mem_center_iff.mp haZ b).symm
    · by_cases hbZ : b ∈ Subgroup.center G
      · exact Subgroup.mem_center_iff.mp hbZ a
      · exact Subgroup.mem_centralizer_singleton_iff.mp
          (mem_centralizer_iff_centerCentralizer_le.mpr (h a ha haZ b hb hbZ))

end

end Papers.arxiv_2402_12221
