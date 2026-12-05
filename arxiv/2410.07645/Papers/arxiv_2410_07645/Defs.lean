module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weicai Wu, Mingxuan Yang, Yangbo Zhou, Chao
   Rong, "Square commutative groups", arXiv:2410.07645, https://arxiv.org/abs/2410.07645.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Center

import Mathlib.Tactic.Group

/-!
# Core Definitions and Elementary Identities for Square Commutative Groups

This module sets up the core definitions and initial general results from Wu, Yang, Zhou, and
Rong, *Square commutative groups* (`arXiv:2410.07645`):

- `IsSquareCommutative`: $(xy)^2 = (yx)^2$ for all $x, y \in G$ (`\label{1.0}`).
- `centerTwoTorsion` ($Z_G^2$) and `CentralTwoQuotient` ($\widehat{G} = G / Z_G^2$), together with
  the equivalence relation `SquareEquivRel` ($x \sim y \iff \exists d \in Z_G^2, x = y d$).
- `sqSet` ($X^{[2]}$), `sqImage` ($G^{[2]} = \{x^2 \mid x \in G\}$), and elementwise
  conjugation/commutativity criteria: `(x * y * x) ^ m * y ^ n = y ^ n * (x * y * x) ^ m`
  (`\label{1.1}`(i)), abelianity from commuting generators (`\label{1.1}`(ii)), and
  `(a * b) ^ 2 = (b * a) ^ 2`, `a ^ 2 * b = b * a ^ 2`, `b ^ 2 * a = a * b ^ 2` (`\label{1.2}`).

## Main declarations

- `IsSquareCommutative`, `centerTwoTorsion`, `CentralTwoQuotient`, `SquareEquivRel`,
  `sqSet`, `sqImage`
- `IsSquareCommutative.conj_zpow_commute` (`\label{1.1}`(i))
- `isMulCommutative_iff_generators_commute`, `isMulCommutative_iff_fin_generators_commute`,
  `isMulCommutative_freeGroup_iff` (`\label{1.1}`(ii))
- `IsSquareCommutative.sq_comm_of_sqComm`, `IsSquareCommutative.sq_mem_center` (`\label{1.2}`)

## Source correspondence

- `main.tex`:
  - `\label{1.0}`: `IsSquareCommutative`
  - `\label{1.1}`: `IsSquareCommutative.conj_zpow_commute`,
    `isMulCommutative_iff_generators_commute`, `isMulCommutative_iff_fin_generators_commute`,
    `isMulCommutative_freeGroup_iff`
  - `\label{1.2}`: `IsSquareCommutative.sq_comm_of_sqComm`, `IsSquareCommutative.sq_mem_center`
  - L121, L387: `centerTwoTorsion`, `CentralTwoQuotient`, `SquareEquivRel`, `sqSet`, `sqImage`

## Formalization notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2410_07645

/-! ### Square Commutativity Definition and Basic Transfers -/

/-- A group $G$ is *square commutative* if $(xy)^2 = (yx)^2$ for all $x, y \in G$. -/
def IsSquareCommutative (G : Type*) [Group G] : Prop :=
  ∀ x y : G, (x * y) ^ 2 = (y * x) ^ 2

/-- Unfolding characterization of `IsSquareCommutative`. -/
theorem isSquareCommutative_def (G : Type*) [Group G] :
    IsSquareCommutative G ↔ ∀ x y : G, (x * y) ^ 2 = (y * x) ^ 2 := Iff.rfl

/-- Constructor for `IsSquareCommutative G`. -/
theorem isSquareCommutative_of_sq_mul_eq {G : Type*} [Group G]
    (h : ∀ x y : G, (x * y) ^ 2 = (y * x) ^ 2) : IsSquareCommutative G := h

/-- Eliminator for `IsSquareCommutative G`. -/
theorem IsSquareCommutative.sq_mul_eq {G : Type*} [Group G] (hG : IsSquareCommutative G)
    (x y : G) : (x * y) ^ 2 = (y * x) ^ 2 := hG x y

/-- Every commutative group is square commutative. -/
theorem isSquareCommutative_of_isMulCommutative {G : Type*} [Group G] [h : IsMulCommutative G] :
    IsSquareCommutative G := fun x y ↦ by rw [h.1.comm x y]

/-- Transfer of `IsSquareCommutative` along a group isomorphism. -/
theorem IsSquareCommutative.of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hG : IsSquareCommutative G) : IsSquareCommutative H := fun x y ↦ by
  have h := congrArg e (hG (e.symm x) (e.symm y))
  simpa only [map_pow, map_mul, e.apply_symm_apply] using h

/-- Equivalence of `IsSquareCommutative` along a group isomorphism. -/
theorem isSquareCommutative_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsSquareCommutative G ↔ IsSquareCommutative H :=
  ⟨fun h ↦ h.of_mulEquiv e, fun h ↦ h.of_mulEquiv e.symm⟩

/-- Every subgroup of a square commutative group is square commutative. -/
theorem IsSquareCommutative.subgroup {G : Type*} [Group G] (hG : IsSquareCommutative G)
    (H : Subgroup G) : IsSquareCommutative H := fun x y ↦
  Subtype.ext (by simpa only [Subgroup.coe_pow, Subgroup.coe_mul] using hG.sq_mul_eq x y)

/-- Every surjective homomorphic image of a square commutative group is square commutative. -/
theorem IsSquareCommutative.of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (hG : IsSquareCommutative G) :
    IsSquareCommutative H := fun x y ↦ by
  obtain ⟨a, rfl⟩ := hf x
  obtain ⟨b, rfl⟩ := hf y
  have h := congrArg f (hG.sq_mul_eq a b)
  simpa only [map_pow, map_mul] using h

/-- Every quotient of a square commutative group by a normal subgroup is square commutative. -/
theorem IsSquareCommutative.quotient {G : Type*} [Group G] (hG : IsSquareCommutative G)
    (N : Subgroup G) [N.Normal] : IsSquareCommutative (G ⧸ N) :=
  hG.of_surjective (QuotientGroup.mk' N) QuotientGroup.mk_surjective

/-! ### Central Two-Torsion Subgroup, Central-Two Quotient, and Equivalence Relation -/

/-- The central $2$-torsion subgroup $Z_G^2 = \{d \in Z_G \mid d^2 = 1\}$ of a group $G$. -/
def centerTwoTorsion (G : Type*) [Group G] : Subgroup G where
  carrier := {d : G | d ∈ Subgroup.center G ∧ d ^ 2 = 1}
  mul_mem' := by
    rintro a b ⟨haZ, ha2⟩ ⟨hbZ, hb2⟩
    refine ⟨Subgroup.center G |>.mul_mem haZ hbZ, ?_⟩
    have hcomm : Commute a b := (Subgroup.mem_center_iff.mp haZ b).symm
    rw [hcomm.mul_pow, ha2, hb2, one_mul]
  one_mem' := ⟨Subgroup.one_mem _, one_pow 2⟩
  inv_mem' := by
    rintro a ⟨haZ, ha2⟩
    refine ⟨(Subgroup.center G).inv_mem haZ, ?_⟩
    rw [inv_pow, ha2, inv_one]

/-- Membership criterion for `centerTwoTorsion G`. -/
@[simp] theorem mem_centerTwoTorsion_iff {G : Type*} [Group G] {d : G} :
    d ∈ centerTwoTorsion G ↔ d ∈ Subgroup.center G ∧ d ^ 2 = 1 := Iff.rfl

/-- `centerTwoTorsion G` is contained in the center `Subgroup.center G`. -/
theorem centerTwoTorsion_le_center (G : Type*) [Group G] :
    centerTwoTorsion G ≤ Subgroup.center G := fun _ hd ↦ hd.1

/-- `centerTwoTorsion G` is a normal subgroup of $G$. -/
instance instNormalCenterTwoTorsion (G : Type*) [Group G] : (centerTwoTorsion G).Normal :=
  Subgroup.normal_of_le_center (centerTwoTorsion_le_center G)

/-- If $d \in Z_G^2$, then $d^{-1} = d$. -/
theorem inv_eq_self_of_mem_centerTwoTorsion {G : Type*} [Group G] {d : G}
    (hd : d ∈ centerTwoTorsion G) : d⁻¹ = d := by
  rw [inv_eq_iff_mul_eq_one, ← sq]
  exact hd.2

/-- The central-$2$-torsion quotient $\widehat{G} = G / Z_G^2$. -/
abbrev CentralTwoQuotient (G : Type*) [Group G] : Type _ := G ⧸ centerTwoTorsion G

/-- The equivalence relation $x \sim y$ defined by $\exists d \in Z_G^2, x = y d$. -/
def SquareEquivRel (G : Type*) [Group G] (x y : G) : Prop :=
  ∃ d ∈ centerTwoTorsion G, x = y * d

/-- Unfolding characterization of `SquareEquivRel`. -/
theorem squareEquivRel_iff {G : Type*} [Group G] {x y : G} :
    SquareEquivRel G x y ↔ ∃ d ∈ centerTwoTorsion G, x = y * d := Iff.rfl

/-- `SquareEquivRel G` is an equivalence relation on $G$. -/
theorem equivalence_squareEquivRel (G : Type*) [Group G] : Equivalence (SquareEquivRel G) where
  refl x := ⟨1, (centerTwoTorsion G).one_mem, (mul_one x).symm⟩
  symm := by
    rintro x y ⟨d, hd, rfl⟩
    refine ⟨d⁻¹, (centerTwoTorsion G).inv_mem hd, ?_⟩
    rw [mul_assoc, mul_inv_cancel, mul_one]
  trans := by
    rintro x y z ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, rfl⟩
    refine ⟨d₂ * d₁, (centerTwoTorsion G).mul_mem hd₂ hd₁, ?_⟩
    rw [mul_assoc]

/-- `SquareEquivRel G x y` holds iff $x$ and $y$ have the same image in `CentralTwoQuotient G`. -/
theorem squareEquivRel_iff_quotient_mk_eq {G : Type*} [Group G] {x y : G} :
    SquareEquivRel G x y ↔
      (QuotientGroup.mk x : CentralTwoQuotient G) = QuotientGroup.mk y := by
  rw [eq_comm, QuotientGroup.eq]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hy : y⁻¹ * (y * d) = d := by group
    rwa [hy]
  · intro hmem
    refine ⟨y⁻¹ * x, hmem, ?_⟩
    group

/-- The subset $X^{[2]} = \{x^2 \mid x \in X\}$ of squares of elements of $X \subseteq G$. -/
def sqSet {G : Type*} [Group G] (X : Set G) : Set G :=
  (fun x : G ↦ x ^ 2) '' X

/-- Membership criterion for `sqSet X`. -/
@[simp] theorem mem_sqSet_iff {G : Type*} [Group G] {X : Set G} {g : G} :
    g ∈ sqSet X ↔ ∃ x ∈ X, x ^ 2 = g := Iff.rfl

/-- The subset $G^{[2]} = \{x^2 \mid x \in G\}$ of squares in $G$. -/
def sqImage (G : Type*) [Group G] : Set G :=
  Set.range (fun x : G ↦ x ^ 2)

/-- `sqSet Set.univ` coincides with `sqImage G`. -/
@[simp] theorem sqSet_univ (G : Type*) [Group G] :
    sqSet (Set.univ : Set G) = sqImage G := Set.image_univ

/-- Membership criterion for `sqImage G`. -/
@[simp] theorem mem_sqImage_iff {G : Type*} [Group G] {g : G} :
    g ∈ sqImage G ↔ ∃ x : G, x ^ 2 = g := Iff.rfl

/-! ### Elementary Identities (`\label{1.1}` and `\label{1.2}`) -/

/-- If $G$ is square commutative, then $(xyx)^m y^n = y^n (xyx)^m$ for all $x, y \in G$ and
$m, n \in \mathbb{Z}$. -/
theorem IsSquareCommutative.conj_zpow_commute {G : Type*} [Group G]
    (hG : IsSquareCommutative G) (x y : G) (m n : ℤ) :
    (x * y * x) ^ m * y ^ n = y ^ n * (x * y * x) ^ m := by
  have hxyx : Commute (x * y * x) y := by
    dsimp [Commute, SemiconjBy]
    have hsq : (x * y) ^ 2 = (y * x) ^ 2 := hG.sq_mul_eq x y
    simpa [sq, mul_assoc] using hsq
  exact (hxyx.zpow_zpow m n).eq

/-- A group $G$ generated by $S \subseteq G$ is abelian iff all elements of $S$ commute
pairwise. -/
theorem isMulCommutative_iff_generators_commute {G : Type*} [Group G] (S : Set G)
    (hgen : Subgroup.closure S = ⊤) :
    IsMulCommutative G ↔ ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
  constructor
  · intro hcomm x _ y _
    exact hcomm.1.comm x y
  · intro hS
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    have hx : x ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top x
    have hy : y ∈ Subgroup.closure S := hgen ▸ Subgroup.mem_top y
    induction hx using Subgroup.closure_induction generalizing y with
    | mem u hu =>
      induction hy using Subgroup.closure_induction with
      | mem v hv => exact hS u hu v hv
      | one => simp
      | mul v w _ _ ihv ihw =>
        calc u * (v * w) = (u * v) * w := (mul_assoc _ _ _).symm
          _ = (v * u) * w := by rw [ihv]
          _ = v * (u * w) := mul_assoc _ _ _
          _ = v * (w * u) := by rw [ihw]
          _ = (v * w) * u := (mul_assoc _ _ _).symm
      | inv v _ ihv =>
        calc u * v⁻¹ = v⁻¹ * (v * u) * v⁻¹ := by group
          _ = v⁻¹ * (u * v) * v⁻¹ := by rw [ihv]
          _ = v⁻¹ * u := by group
    | one => simp
    | mul u w _ _ ihu ihw =>
      calc (u * w) * y = u * (w * y) := mul_assoc _ _ _
        _ = u * (y * w) := by rw [ihw y hy]
        _ = (u * y) * w := (mul_assoc _ _ _).symm
        _ = (y * u) * w := by rw [ihu y hy]
        _ = y * (u * w) := mul_assoc _ _ _
    | inv u _ ihu =>
      have hcomm_u : u * y = y * u := ihu y hy
      calc u⁻¹ * y = u⁻¹ * (y * u) * u⁻¹ := by group
        _ = u⁻¹ * (u * y) * u⁻¹ := by rw [hcomm_u]
        _ = y * u⁻¹ := by group

/-- A group $G$ generated by $\{a_0, \dots, a_{n-1}\}$ is abelian iff all pairs of generators
commute. -/
theorem isMulCommutative_iff_fin_generators_commute {G : Type*} [Group G] {n : ℕ}
    (a : Fin n → G) (hgen : Subgroup.closure (Set.range a) = ⊤) :
    IsMulCommutative G ↔ ∀ i j : Fin n, a i * a j = a j * a i := by
  rw [isMulCommutative_iff_generators_commute (Set.range a) hgen]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- Specialization of generator-commutativity to a free group `FreeGroup α`: `FreeGroup α` is
abelian iff all pairs of canonical generators commute. -/
theorem isMulCommutative_freeGroup_iff (α : Type*) :
    IsMulCommutative (FreeGroup α) ↔
      ∀ i j : α, FreeGroup.of i * FreeGroup.of j = FreeGroup.of j * FreeGroup.of i := by
  have hgen : Subgroup.closure (Set.range (FreeGroup.of : α → FreeGroup α)) = ⊤ :=
    FreeGroup.closure_range_of α
  rw [isMulCommutative_iff_generators_commute _ hgen]
  simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]

/-- If $G$ is square commutative, then $(ab)^2 = (ba)^2$, $a^2 b = b a^2$, and $b^2 a = a b^2$
for all $a, b \in G$. -/
theorem IsSquareCommutative.sq_comm_of_sqComm {G : Type*} [Group G]
    (hG : IsSquareCommutative G) (a b : G) :
    (a * b) ^ 2 = (b * a) ^ 2 ∧ a ^ 2 * b = b * a ^ 2 ∧ b ^ 2 * a = a * b ^ 2 := by
  have hab : (a * b) ^ 2 = (b * a) ^ 2 := hG.sq_mul_eq a b
  have hsq_comm (x y : G) : y * x ^ 2 = x ^ 2 * y := by
    have h1 : x * y * x * y = y * x * y * x := by
      simpa only [sq, mul_assoc] using hG.sq_mul_eq x y
    have hbab : y * x * y = x * y * x * y * x⁻¹ := by
      calc y * x * y = (y * x * y * x) * x⁻¹ := by group
        _ = (x * y * x * y) * x⁻¹ := by rw [← h1]
        _ = x * y * x * y * x⁻¹ := by simp only [mul_assoc]
    have h2 : y * x * y * y * x * y = x * y * y * x * y * y := by
      simpa only [sq, mul_assoc] using hG.sq_mul_eq y (x * y)
    have h4 : (y * x * y) * (y * x) = (x * y) * (y * x * y) := by
      apply mul_right_cancel (b := y)
      simpa only [mul_assoc] using h2
    rw [hbab] at h4
    have h5 : (x * y * x * y) * (x⁻¹ * y * x) = (x * y * x * y) * (x * y * x⁻¹) := by
      simpa only [mul_assoc] using h4
    have h6 : x⁻¹ * y * x = x * y * x⁻¹ := mul_left_cancel h5
    have h7 := congrArg (fun g ↦ x * g * x) h6
    have hres : y * (x * x) = (x * x) * y := by
      calc y * (x * x) = x * (x⁻¹ * y * x) * x := by group
        _ = x * (x * y * x⁻¹) * x := h7
        _ = (x * x) * y := by group
    simpa only [sq] using hres
  exact ⟨hab, (hsq_comm a b).symm, (hsq_comm b a).symm⟩

/-- In any square commutative group, every square belongs to the center $Z_G$. -/
theorem IsSquareCommutative.sq_mem_center {G : Type*} [Group G]
    (hG : IsSquareCommutative G) (x : G) : x ^ 2 ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun y ↦ (hG.sq_comm_of_sqComm x y).2.1.symm

end Papers.arxiv_2410_07645
