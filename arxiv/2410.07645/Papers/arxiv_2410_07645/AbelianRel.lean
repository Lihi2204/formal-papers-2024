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

public import Papers.arxiv_2410_07645.Defs
public import Papers.arxiv_2410_07645.TwoGen
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relationship Between Square Commutative Groups and Abelian Groups (Section 4)

This module formalizes Section 4 of Wu, Yang, Zhou, and Rong, *Square commutative groups*
(`arXiv:2410.07645`, L328–413, plus Theorems 4.4 and 4.8 at L128 and L130) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Proposition 4.1**: For every group $G$, if $G$ is square commutative, then
  $G / Z_G$ is abelian (`IsSquareCommutative.isMulCommutative_quotient_center`).
- **Remark 4.2**: Counterexample to the converse using `TauCeti.HeisenbergGroup ℝ`
  (`not_isSquareCommutative_heisenbergReal` and `heisenbergReal_sq_counterexample`).
- **Proposition 4.3 and L385 remark**: Two-generator characterization via
  $G / Z_G$ abelian plus any one of $(ab)^2 = (ba)^2$, $a^2 b = b a^2$, or $a b^2 = b^2 a$, and
  the four-way equivalence `comm_center_sq_tfae` when $ab = bad$ with $d \in Z_G$.
- **Theorem 4.4**: $G$ is square commutative iff $\widehat{G}$
  is abelian, in which case $xy \sim yx$ for all $x, y \in G$.
- **Corollary 4.5**: For a $p$-group $G$ ($p > 2$ prime), $Z_G^2 = \bot$,
  $\widehat{G} \simeq^* G$, and $G$ is square commutative iff $G$ is abelian.
- **Example 4.6**: For $|G| = p^3$ ($p > 2$ prime), $|Z_G| \in \{p, p^3\}$; when
  $|Z_G| = p$, $G / Z_G$ is abelian while $G$ is not square commutative, instantiated on
  `TauCeti.HeisenbergGroup (ZMod p)`.
- **Example 4.7 (counterexample + sharp repair)**: Counterexample at $k = 1$
  ($n = 2$, `DihedralGroup 2`) and sharp classification for $k \ge 2$ and all $k \ge 1$.
- **Theorem 4.8**: $G^{[2]} \subseteq Z_G$ iff $G$ is square
  commutative (`sqImage_subset_center_iff_isSquareCommutative`).

## Source correspondence

- `main.tex` (Section 4, L328–413; L128, L130):
  - Proposition 4.1 (`\label{5.6}`): `IsSquareCommutative.isMulCommutative_quotient_center`
  - Remark 4.2 (`\label{5.7}`): `heisenbergGroup_center_eq_zAxis`,
    `heisenbergGroup_ker_projXY_eq_center`, `heisenbergGroup_projXY_surjective`,
    `heisenbergGroup_quotient_center_mulEquiv`, `heisenbergGroup_quotient_center_mulEquiv_mk`,
    `heisenbergGroup_quotient_center_isMulCommutative`,
    `heisenbergReal_sq_counterexample`, `not_isSquareCommutative_heisenbergReal`
  - Proposition 4.3 (`\label{5.8}`) & L385: `comm_center_sq_tfae`,
    `isSquareCommutative_twoGen_iff_quotient_center_and_ab_sq`,
    `isSquareCommutative_twoGen_iff_quotient_center_and_a_sq_mul`,
    `isSquareCommutative_twoGen_iff_quotient_center_and_mul_b_sq`
  - Theorem 4.4 (`\label{5.9}`): `IsSquareCommutative.squareEquivRel_mul_comm`,
    `isSquareCommutative_iff_isMulCommutative_centralTwoQuotient`, `theorem_5_9`
  - Corollary 4.5 (`\label{5.9'}`): `centerTwoTorsion_eq_bot_of_isPGroup`,
    `centralTwoQuotient_mulEquiv_of_isPGroup`, `centralTwoQuotient_mulEquiv_of_isPGroup_mk`,
    `isSquareCommutative_iff_isMulCommutative_of_isPGroup`,
    `isSquareCommutative_iff_isMulCommutative_of_prime_pow_card`
  - Example 4.6 (`\label{5.10}`): `card_center_ne_prime_sq_of_card_eq_prime_cube`,
    `card_center_eq_prime_or_prime_cube`, `example_5_10_of_card_center_eq_prime_cube`,
    `example_5_10_of_card_center_eq_prime`, `heisenbergZMod_example_5_10`
  - Example 4.7 (`\label{5.11}`): `example_5_11_counterexample_k_one`, `dihedral_two_mul_center_eq`,
    `dihedral_two_mul_centerTwoTorsion_eq`, `dihedral_two_mul_centralTwoQuotient_mulEquiv`,
    `dihedral_two_mul_centralTwoQuotient_mulEquiv_mk_r`,
    `dihedral_two_mul_centralTwoQuotient_mulEquiv_mk_sr`,
    `isMulCommutative_dihedral_two_mul_half_iff`,
    `isSquareCommutative_dihedral_two_mul_iff_of_two_le`,
    `isSquareCommutative_dihedral_two_mul_iff`
  - Theorem 4.8 (`\label{5.12}`): `sqImage_subset_center_iff_isSquareCommutative`

## Formalization notes

Example 4.7 (`main.tex` L407–408) considers $D_{2n}$ with $n = 2k$ and
$k \in \mathbb{N}$ ($\mathbb{N} = \{x \in \mathbb{Z} \mid x > 0\}$, L137) and claims that
$Z_{D_{2n}} = \{e, a^k\}$, $\widehat{D_{2n}} \cong D_{2k}$, $D_{2k}$ is non-abelian except for
$k = 2$, and $D_{2n}$ square commutative implies $n = 4$. At $k = 1$ ($n = 2$), `DihedralGroup 2`
($D_4 \simeq V_4$) is abelian with center $\top$ of cardinality $4$,
`CentralTwoQuotient (DihedralGroup 2)` is trivial of cardinality $1 \neq |D_2| = 2$,
`DihedralGroup 1` is abelian, and `DihedralGroup 2` is square commutative with $n = 2 \neq 4$
(`example_5_11_counterexample_k_one`). The claims hold for $k \ge 2$ (`dihedral_two_mul_*`), and
for all $k \ge 1$, `DihedralGroup (2 * k)` is square commutative iff $k = 1 \vee k = 2$
(`isSquareCommutative_dihedral_two_mul_iff`).
-/

public section

namespace Papers.arxiv_2410_07645

/-! ### Proposition 5.6 (`\label{5.6}`) -/

/-- Proposition 5.6 (`\label{5.6}`): in any square commutative group $G$, the central quotient
$G / Z_G$ is abelian. -/
theorem IsSquareCommutative.isMulCommutative_quotient_center {G : Type*} [Group G]
    (hG : IsSquareCommutative G) : IsMulCommutative (G ⧸ Subgroup.center G) := by
  have hu2 : ∀ u : G ⧸ Subgroup.center G, u ^ 2 = 1 := fun u ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hG.sq_mem_center x
  have hinv : ∀ u : G ⧸ Subgroup.center G, u⁻¹ = u := fun u ↦
    inv_eq_iff_mul_eq_one.mpr (by rw [← sq]; exact hu2 u)
  refine ⟨⟨fun u v ↦ ?_⟩⟩
  calc
    u * v = (u * v)⁻¹ := (hinv (u * v)).symm
    _ = v⁻¹ * u⁻¹ := mul_inv_rev u v
    _ = v * u := by rw [hinv v, hinv u]

/-! ### Remark 5.7 (`\label{5.7}`): The Real Heisenberg Group Counterexample -/

/-- For any ring $R$, the center of `TauCeti.HeisenbergGroup R` equals the $z$-axis
`TauCeti.HeisenbergGroup.zAxis`. -/
theorem heisenbergGroup_center_eq_zAxis (R : Type*) [Ring R] :
    Subgroup.center (TauCeti.HeisenbergGroup R) = TauCeti.HeisenbergGroup.zAxis := by
  refine le_antisymm ?_ TauCeti.HeisenbergGroup.zAxis_le_center
  intro a ha
  rw [TauCeti.HeisenbergGroup.mem_zAxis_iff]
  have hx := congrArg TauCeti.HeisenbergGroup.z
    ((Subgroup.mem_center_iff.mp ha ⟨0, 1, 0⟩).symm)
  have hy := congrArg TauCeti.HeisenbergGroup.z
    ((Subgroup.mem_center_iff.mp ha ⟨1, 0, 0⟩).symm)
  simp only [TauCeti.HeisenbergGroup.mul_z, mul_one, one_mul, mul_zero, zero_mul, add_zero,
    zero_add] at hx hy
  exact ⟨add_left_cancel (by rw [add_zero]; exact hx),
    add_left_cancel (by rw [add_zero]; exact hy.symm)⟩

/-- The projection `TauCeti.HeisenbergGroup.projXY` has kernel equal to the center of
`TauCeti.HeisenbergGroup R`. -/
theorem heisenbergGroup_ker_projXY_eq_center (R : Type*) [Ring R] :
    (TauCeti.HeisenbergGroup.projXY :
      TauCeti.HeisenbergGroup R →* Multiplicative (R × R)).ker =
      Subgroup.center (TauCeti.HeisenbergGroup R) :=
  TauCeti.HeisenbergGroup.ker_projXY.trans (heisenbergGroup_center_eq_zAxis R).symm

/-- The projection `TauCeti.HeisenbergGroup.projXY` is surjective for every ring $R$. -/
theorem heisenbergGroup_projXY_surjective (R : Type*) [Ring R] :
    Function.Surjective (TauCeti.HeisenbergGroup.projXY :
      TauCeti.HeisenbergGroup R →* Multiplicative (R × R)) := fun v ↦
  ⟨⟨v.toAdd.1, v.toAdd.2, 0⟩, by rw [TauCeti.HeisenbergGroup.projXY_apply]; rfl⟩

/-- Isomorphism `HeisenbergGroup R ⧸ Z(HeisenbergGroup R) ≃* Multiplicative (R × R)` induced by
`TauCeti.HeisenbergGroup.projXY`. -/
def heisenbergGroup_quotient_center_mulEquiv (R : Type*) [Ring R] :
    TauCeti.HeisenbergGroup R ⧸ Subgroup.center (TauCeti.HeisenbergGroup R) ≃*
      Multiplicative (R × R) :=
  (QuotientGroup.quotientMulEquivOfEq (heisenbergGroup_ker_projXY_eq_center R).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse
      (TauCeti.HeisenbergGroup.projXY :
        TauCeti.HeisenbergGroup R →* Multiplicative (R × R))
      (fun v ↦ (⟨v.toAdd.1, v.toAdd.2, 0⟩ : TauCeti.HeisenbergGroup R))
      fun _ ↦ by rw [TauCeti.HeisenbergGroup.projXY_apply]; rfl)

/-- Evaluation of `heisenbergGroup_quotient_center_mulEquiv` on cosets. -/
@[simp] theorem heisenbergGroup_quotient_center_mulEquiv_mk (R : Type*) [Ring R]
    (a : TauCeti.HeisenbergGroup R) :
    heisenbergGroup_quotient_center_mulEquiv R (QuotientGroup.mk a) =
      Multiplicative.ofAdd (a.x, a.y) := by
  simp [heisenbergGroup_quotient_center_mulEquiv]

private lemma isMulCommutative_congr_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : IsMulCommutative G ↔ IsMulCommutative H :=
  ⟨fun hG ↦ ⟨⟨fun x y ↦ e.symm.injective (by simp [hG.1.comm (e.symm x) (e.symm y)])⟩⟩,
    fun hH ↦ ⟨⟨fun x y ↦ e.injective (by simp [hH.1.comm (e x) (e y)])⟩⟩⟩

/-- For any commutative ring $R$, the central quotient of `TauCeti.HeisenbergGroup R` is
abelian. -/
theorem heisenbergGroup_quotient_center_isMulCommutative (R : Type*) [CommRing R] :
    IsMulCommutative
      (TauCeti.HeisenbergGroup R ⧸ Subgroup.center (TauCeti.HeisenbergGroup R)) :=
  (isMulCommutative_congr_mulEquiv (heisenbergGroup_quotient_center_mulEquiv R)).mpr
    inferInstance

/-- Concrete matrix and square calculation from Remark 5.7 (`\label{5.7}`) in
`TauCeti.HeisenbergGroup ℝ`: for $u = \langle 0, 1, 0 \rangle$ and $v = \langle 1, 0, 0 \rangle$,
$(uv)^2 = \langle 2, 2, 1 \rangle \neq \langle 2, 2, 3 \rangle = (vu)^2$. -/
theorem heisenbergReal_sq_counterexample :
    let u : TauCeti.HeisenbergGroup ℝ := ⟨0, 1, 0⟩
    let v : TauCeti.HeisenbergGroup ℝ := ⟨1, 0, 0⟩
    TauCeti.HeisenbergGroup.toMatrix u =
        Matrix.of (fun i j : Fin 3 ↦
          if i = j then (1 : ℝ) else if i = 1 ∧ j = 2 then 1 else 0) ∧
      TauCeti.HeisenbergGroup.toMatrix v =
        Matrix.of (fun i j : Fin 3 ↦
          if i = j then (1 : ℝ) else if i = 0 ∧ j = 1 then 1 else 0) ∧
      (u * v) ^ 2 = ⟨2, 2, 1⟩ ∧
      (v * u) ^ 2 = ⟨2, 2, 3⟩ ∧
      TauCeti.HeisenbergGroup.toMatrix ((u * v) ^ 2) 0 2 = 1 ∧
      TauCeti.HeisenbergGroup.toMatrix ((v * u) ^ 2) 0 2 = 3 ∧
      (u * v) ^ 2 ≠ (v * u) ^ 2 := by
  intro u v
  have huv : (u * v) ^ 2 = ⟨2, 2, 1⟩ := by ext <;> simp [sq, u, v] <;> norm_num
  have hvu : (v * u) ^ 2 = ⟨2, 2, 3⟩ := by ext <;> simp [sq, u, v] <;> norm_num
  have hne : (u * v) ^ 2 ≠ (v * u) ^ 2 := fun h ↦ by
    have h02 := congrArg TauCeti.HeisenbergGroup.z h
    rw [huv, hvu] at h02
    norm_num at h02
  refine ⟨?_, ?_, huv, hvu, ?_, ?_, hne⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.HeisenbergGroup.toMatrix_apply, u]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.HeisenbergGroup.toMatrix_apply, v]
  · rw [huv]; simp [TauCeti.HeisenbergGroup.toMatrix_apply]
  · rw [hvu]; simp [TauCeti.HeisenbergGroup.toMatrix_apply]

/-- Remark 5.7 (`\label{5.7}`): `TauCeti.HeisenbergGroup ℝ` is not square commutative, even
though its central quotient is abelian. -/
theorem not_isSquareCommutative_heisenbergReal :
    ¬ IsSquareCommutative (TauCeti.HeisenbergGroup ℝ) := fun hG ↦
  heisenbergReal_sq_counterexample.2.2.2.2.2.2 (hG.sq_mul_eq ⟨0, 1, 0⟩ ⟨1, 0, 0⟩)

/-! ### Proposition 5.8 (`\label{5.8}`) and L385 Equivalences -/

/-- L385 remark following Proposition 5.8: when $ab = bad$ with $d \in Z_G$, the four conditions
$d^2 = 1$, $(ab)^2 = (ba)^2$, $a^2 b = b a^2$, and $a b^2 = b^2 a$ are pairwise equivalent. -/
theorem comm_center_sq_tfae {G : Type*} [Group G] {a b d : G} (hd : d ∈ Subgroup.center G)
    (hab : a * b = b * a * d) :
    List.TFAE [d ^ 2 = 1, (a * b) ^ 2 = (b * a) ^ 2, a ^ 2 * b = b * a ^ 2,
      a * b ^ 2 = b ^ 2 * a] := by
  have hda : d * a = a * d := (Subgroup.mem_center_iff.mp hd a).symm
  have hdb : d * b = b * d := (Subgroup.mem_center_iff.mp hd b).symm
  have hd_ba : Commute (b * a) d := Subgroup.mem_center_iff.mp hd (b * a)
  have h12 : d ^ 2 = 1 ↔ (a * b) ^ 2 = (b * a) ^ 2 := by
    rw [hab, hd_ba.mul_pow, mul_eq_left, eq_comm]
  have h13 : d ^ 2 = 1 ↔ a ^ 2 * b = b * a ^ 2 := by
    have ha2b : a ^ 2 * b = b * a ^ 2 * d ^ 2 := by
      calc
        a ^ 2 * b = a * (b * a * d) := by rw [sq, mul_assoc, hab]
        _ = (a * b) * a * d := by simp only [mul_assoc]
        _ = b * a * (d * a) * d := by rw [hab]; simp only [mul_assoc]
        _ = b * a ^ 2 * d ^ 2 := by rw [hda]; simp only [sq, mul_assoc]
    rw [ha2b, mul_eq_left, eq_comm]
  have h14 : d ^ 2 = 1 ↔ a * b ^ 2 = b ^ 2 * a := by
    have hab2 : a * b ^ 2 = b ^ 2 * a * d ^ 2 := by
      calc
        a * b ^ 2 = (a * b) * b := by simp only [sq, mul_assoc]
        _ = b * a * (d * b) := by rw [hab]; simp only [mul_assoc]
        _ = b * (a * b) * d := by rw [hdb]; simp only [mul_assoc]
        _ = b ^ 2 * a * d ^ 2 := by rw [hab]; simp only [sq, mul_assoc]
    rw [hab2, mul_eq_left, eq_comm]
  tfae_have 1 ↔ 2 := h12
  tfae_have 1 ↔ 3 := h13
  tfae_have 1 ↔ 4 := h14
  tfae_finish

private lemma isSquareCommutative_of_quotient_center_and_one_rel {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤)
    (hcomm : IsMulCommutative (G ⧸ Subgroup.center G))
    (hrel : (a * b) ^ 2 = (b * a) ^ 2 ∨ a ^ 2 * b = b * a ^ 2 ∨ a * b ^ 2 = b ^ 2 * a) :
    IsSquareCommutative G := by
  have hmk : (QuotientGroup.mk (a * b) : G ⧸ Subgroup.center G) = QuotientGroup.mk (b * a) := by
    change (QuotientGroup.mk a : G ⧸ Subgroup.center G) * QuotientGroup.mk b =
      (QuotientGroup.mk b : G ⧸ Subgroup.center G) * QuotientGroup.mk a
    exact hcomm.1.comm _ _
  have hd_mem : (b * a)⁻¹ * (a * b) ∈ Subgroup.center G := by
    rwa [eq_comm, QuotientGroup.eq] at hmk
  have hab : a * b = b * a * ((b * a)⁻¹ * (a * b)) := by group
  have htfae := comm_center_sq_tfae hd_mem hab
  have h1 : (a * b) ^ 2 = (b * a) ^ 2 := by
    rcases hrel with h | h | h
    · exact h
    · exact (htfae.out 3 2).mp h
    · exact (htfae.out 4 2).mp h
  have h2 : a ^ 2 * b = b * a ^ 2 := (htfae.out 2 3).mp h1
  have h3' : a * b ^ 2 = b ^ 2 * a := (htfae.out 2 4).mp h1
  exact (isSquareCommutative_twoGen_iff hgen).mpr ⟨h1, h2, h3'.symm⟩

/-- Proposition 5.8 (`\label{5.8}`): if $G$ is generated by $a$ and $b$, then $G$ is square
commutative iff $G / Z_G$ is abelian and $(ab)^2 = (ba)^2$. -/
theorem isSquareCommutative_twoGen_iff_quotient_center_and_ab_sq {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    IsSquareCommutative G ↔
      IsMulCommutative (G ⧸ Subgroup.center G) ∧ (a * b) ^ 2 = (b * a) ^ 2 :=
  ⟨fun hG ↦ ⟨hG.isMulCommutative_quotient_center, hG.sq_mul_eq a b⟩,
    fun ⟨hcomm, h⟩ ↦ isSquareCommutative_of_quotient_center_and_one_rel hgen hcomm (Or.inl h)⟩

/-- L385 variant of Proposition 5.8: for $G = \langle a, b \rangle$, $G$ is square commutative
iff $G / Z_G$ is abelian and $a^2 b = b a^2$. -/
theorem isSquareCommutative_twoGen_iff_quotient_center_and_a_sq_mul {G : Type*} [Group G]
    {a b : G} (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    IsSquareCommutative G ↔
      IsMulCommutative (G ⧸ Subgroup.center G) ∧ a ^ 2 * b = b * a ^ 2 :=
  ⟨fun hG ↦ ⟨hG.isMulCommutative_quotient_center, (hG.sq_comm_of_sqComm a b).2.1⟩,
    fun ⟨hcomm, h⟩ ↦
      isSquareCommutative_of_quotient_center_and_one_rel hgen hcomm (Or.inr (Or.inl h))⟩

/-- L385 variant of Proposition 5.8: for $G = \langle a, b \rangle$, $G$ is square commutative
iff $G / Z_G$ is abelian and $a b^2 = b^2 a$. -/
theorem isSquareCommutative_twoGen_iff_quotient_center_and_mul_b_sq {G : Type*} [Group G]
    {a b : G} (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) :
    IsSquareCommutative G ↔
      IsMulCommutative (G ⧸ Subgroup.center G) ∧ a * b ^ 2 = b ^ 2 * a :=
  ⟨fun hG ↦ ⟨hG.isMulCommutative_quotient_center, (hG.sq_comm_of_sqComm a b).2.2.symm⟩,
    fun ⟨hcomm, h⟩ ↦
      isSquareCommutative_of_quotient_center_and_one_rel hgen hcomm (Or.inr (Or.inr h))⟩

/-! ### Theorem 5.9 (= Theorem 4.4, `\label{5.9}`) -/

/-- If $G$ is square commutative, then $x y \sim y x$ for all $x, y \in G$ ($xy = yxd$ for some
$d \in Z_G^2$). -/
theorem IsSquareCommutative.squareEquivRel_mul_comm {G : Type*} [Group G]
    (hG : IsSquareCommutative G) (x y : G) : SquareEquivRel G (x * y) (y * x) := by
  have hcomm := hG.isMulCommutative_quotient_center
  have hmk : (QuotientGroup.mk (x * y) : G ⧸ Subgroup.center G) = QuotientGroup.mk (y * x) := by
    change (QuotientGroup.mk x : G ⧸ Subgroup.center G) * QuotientGroup.mk y =
      (QuotientGroup.mk y : G ⧸ Subgroup.center G) * QuotientGroup.mk x
    exact hcomm.1.comm _ _
  have hdZ : (y * x)⁻¹ * (x * y) ∈ Subgroup.center G := by
    rwa [eq_comm, QuotientGroup.eq] at hmk
  have hxy : x * y = (y * x) * ((y * x)⁻¹ * (x * y)) := by group
  have hcomm_d : Commute (y * x) ((y * x)⁻¹ * (x * y)) :=
    Subgroup.mem_center_iff.mp hdZ (y * x)
  have hsq : (x * y) ^ 2 = (y * x) ^ 2 * ((y * x)⁻¹ * (x * y)) ^ 2 := by
    rw [← hcomm_d.mul_pow, ← hxy]
  have hd2 : ((y * x)⁻¹ * (x * y)) ^ 2 = 1 := by
    rw [hG.sq_mul_eq x y, eq_comm, mul_eq_left] at hsq
    exact hsq
  exact squareEquivRel_iff.mpr
    ⟨(y * x)⁻¹ * (x * y), mem_centerTwoTorsion_iff.mpr ⟨hdZ, hd2⟩, hxy⟩

/-- Theorem 5.9 (= Theorem 4.4, `\label{5.9}`): for any group $G$, $G$ is square commutative iff
the central-2-torsion quotient $\widehat{G} = G / Z_G^2$ is abelian. -/
theorem isSquareCommutative_iff_isMulCommutative_centralTwoQuotient {G : Type*} [Group G] :
    IsSquareCommutative G ↔ IsMulCommutative (CentralTwoQuotient G) := by
  constructor
  · intro hG
    refine ⟨⟨fun u v ↦ ?_⟩⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
    exact squareEquivRel_iff_quotient_mk_eq.mp (hG.squareEquivRel_mul_comm x y)
  · intro hcomm
    apply isSquareCommutative_of_sq_mul_eq
    intro x y
    have hmk :
        (QuotientGroup.mk (x * y) : CentralTwoQuotient G) = QuotientGroup.mk (y * x) := by
      change (QuotientGroup.mk x : CentralTwoQuotient G) * QuotientGroup.mk y =
        (QuotientGroup.mk y : CentralTwoQuotient G) * QuotientGroup.mk x
      exact hcomm.1.comm _ _
    obtain ⟨d, hd, hxy⟩ := squareEquivRel_iff.mp (squareEquivRel_iff_quotient_mk_eq.mpr hmk)
    obtain ⟨hdZ, hd2⟩ := mem_centerTwoTorsion_iff.mp hd
    have hcomm_d : Commute (y * x) d := Subgroup.mem_center_iff.mp hdZ (y * x)
    rw [hxy, hcomm_d.mul_pow, hd2, mul_one]

/-- Combined statement of Theorem 5.9 (= Theorem 4.4, `\label{5.9}`). -/
theorem theorem_5_9 (G : Type*) [Group G] :
    (IsSquareCommutative G ↔ IsMulCommutative (CentralTwoQuotient G)) ∧
      (IsSquareCommutative G → ∀ x y : G, SquareEquivRel G (x * y) (y * x)) :=
  ⟨isSquareCommutative_iff_isMulCommutative_centralTwoQuotient,
    fun hG x y ↦ hG.squareEquivRel_mul_comm x y⟩

/-! ### Corollary 5.9' (`\label{5.9'}`) -/

/-- For a $p$-group $G$ with $p > 2$ prime, the central $2$-torsion subgroup $Z_G^2$ is
trivial. -/
theorem centerTwoTorsion_eq_bot_of_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hG : IsPGroup p G) : centerTwoTorsion G = ⊥ := by
  rw [eq_bot_iff]
  intro d hd
  rw [Subgroup.mem_bot, ← orderOf_eq_one_iff]
  have hdvd : orderOf d ∣ 2 := orderOf_dvd_of_pow_eq_one (mem_centerTwoTorsion_iff.mp hd).2
  have hcop_p : p.Coprime 2 :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by norm_num) hp2)
  exact Nat.eq_one_of_dvd_coprimes (hG.orderOf_coprime hcop_p d) (dvd_refl _) hdvd

/-- For a $p$-group $G$ with $p > 2$ prime, $\widehat{G} = G / Z_G^2$ is canonically isomorphic to
$G$. -/
def centralTwoQuotient_mulEquiv_of_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hp2 : 2 < p) (hG : IsPGroup p G) : CentralTwoQuotient G ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (centerTwoTorsion_eq_bot_of_isPGroup hp hp2 hG)).trans
    QuotientGroup.quotientBot

/-- Evaluation of `centralTwoQuotient_mulEquiv_of_isPGroup` on cosets. -/
@[simp] theorem centralTwoQuotient_mulEquiv_of_isPGroup_mk {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hG : IsPGroup p G) (g : G) :
    centralTwoQuotient_mulEquiv_of_isPGroup hp hp2 hG (QuotientGroup.mk g) = g := by
  rw [centralTwoQuotient_mulEquiv_of_isPGroup]; rfl

/-- Corollary 5.9' (`\label{5.9'}`), general `IsPGroup` form: a $p$-group $G$ with $p > 2$
prime is square commutative iff it is abelian. -/
theorem isSquareCommutative_iff_isMulCommutative_of_isPGroup {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hG : IsPGroup p G) :
    IsSquareCommutative G ↔ IsMulCommutative G := by
  rw [isSquareCommutative_iff_isMulCommutative_centralTwoQuotient]
  exact isMulCommutative_congr_mulEquiv (centralTwoQuotient_mulEquiv_of_isPGroup hp hp2 hG)

/-- Corollary 5.9' (`\label{5.9'}`), finite cardinality form: a $p$-group $G$ of order $p^n$
with $p > 2$ prime is square commutative iff it is abelian. -/
theorem isSquareCommutative_iff_isMulCommutative_of_prime_pow_card {G : Type*} [Group G]
    [Finite G] {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hcard : Nat.card G = p ^ n) :
    IsSquareCommutative G ↔ IsMulCommutative G :=
  isSquareCommutative_iff_isMulCommutative_of_isPGroup hp hp2
    (isPGroup_iff_card_dvd_pow.mpr ⟨n, hcard.dvd⟩)

/-! ### Example 5.10 (`\label{5.10}`) -/

private lemma isMulCommutative_iff_center_eq_top {G : Type*} [Group G] :
    IsMulCommutative G ↔ Subgroup.center G = ⊤ :=
  ⟨fun _ ↦ Subgroup.center_eq_top, fun h ↦
    ⟨⟨fun a b ↦ Subgroup.mem_center_iff.mp (h ▸ Subgroup.mem_top b) a⟩⟩⟩

/-- In a group $G$ of order $p^3$ ($p > 2$ prime), $|Z_G| \neq p^2$. -/
theorem card_center_ne_prime_sq_of_card_eq_prime_cube {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hcard : Nat.card G = p ^ 3) :
    Nat.card (Subgroup.center G) ≠ p ^ 2 := by
  intro hZ
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  rw [hcard, hZ, show p ^ 3 = p * p ^ 2 by ring] at hlag
  have hq : Nat.card (G ⧸ Subgroup.center G) = p :=
    mul_right_cancel₀ (pow_ne_zero 2 hp.ne_zero) hlag.symm
  have : Fact p.Prime := ⟨hp⟩
  have hcyc : IsCyclic (G ⧸ Subgroup.center G) := isCyclic_of_prime_card hq
  have hcomm : IsMulCommutative G :=
    MonoidHom.isMulCommutative_of_isCyclic_of_ker_le_center
      (QuotientGroup.mk' (Subgroup.center G)) (by rw [QuotientGroup.ker_mk'])
  have hZ_top : Nat.card (Subgroup.center G) = p ^ 3 := by
    rw [isMulCommutative_iff_center_eq_top.mp hcomm, ← hcard]
    exact Nat.card_congr Subgroup.topEquiv.toEquiv
  have hlt : p ^ 2 < p ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  omega

/-- Example 5.10 (`\label{5.10}`): for any group $G$ of order $p^3$ ($p > 2$ prime), the center
has order $p$ or $p^3$. -/
theorem card_center_eq_prime_or_prime_cube {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hcard : Nat.card G = p ^ 3) :
    Nat.card (Subgroup.center G) = p ∨ Nat.card (Subgroup.center G) = p ^ 3 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hkpos, hZk⟩ := IsPGroup.card_center_eq_prime_pow hcard (by norm_num)
  have hdvd : p ^ k ∣ p ^ 3 := by
    rw [← hZk, ← hcard]
    exact Subgroup.card_subgroup_dvd_card (Subgroup.center G)
  have hle : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact Or.inl (by simpa using hZk)
  · exact absurd hZk (card_center_ne_prime_sq_of_card_eq_prime_cube hp hp2 hcard)
  · exact Or.inr hZk

/-- Example 5.10 (`\label{5.10}`), abelian branch: if $|G| = |Z_G| = p^3$, then $G$ is abelian
and square commutative. -/
theorem example_5_10_of_card_center_eq_prime_cube {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hcard : Nat.card G = p ^ 3) (hZ : Nat.card (Subgroup.center G) = p ^ 3) :
    IsMulCommutative G ∧ IsSquareCommutative G := by
  have htop : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq _ (hZ.trans hcard.symm)
  have hcomm : IsMulCommutative G := isMulCommutative_iff_center_eq_top.mpr htop
  exact ⟨hcomm, isSquareCommutative_of_isMulCommutative⟩

/-- Example 5.10 (`\label{5.10}`), non-abelian branch: if $|G| = p^3$ ($p > 2$ prime) and
$|Z_G| = p$, then $|G / Z_G| = p^2$, $G / Z_G$ is abelian, and $G$ is neither abelian nor square
commutative. -/
theorem example_5_10_of_card_center_eq_prime {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hcard : Nat.card G = p ^ 3)
    (hZ : Nat.card (Subgroup.center G) = p) :
    Nat.card (G ⧸ Subgroup.center G) = p ^ 2 ∧
      IsMulCommutative (G ⧸ Subgroup.center G) ∧
      ¬ IsMulCommutative G ∧
      ¬ IsSquareCommutative G := by
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center G)
  rw [hcard, hZ, show p ^ 3 = p ^ 2 * p by ring] at hlag
  have hq : Nat.card (G ⧸ Subgroup.center G) = p ^ 2 := mul_right_cancel₀ hp.ne_zero hlag.symm
  have : Fact p.Prime := ⟨hp⟩
  have hcomm_q : IsMulCommutative (G ⧸ Subgroup.center G) :=
    IsPGroup.isMulCommutative_of_card_eq_prime_sq hq
  have hnc : ¬ IsMulCommutative G := fun hcomm ↦ by
    have hZ3 : Nat.card (Subgroup.center G) = p ^ 3 := by
      rw [isMulCommutative_iff_center_eq_top.mp hcomm, ← hcard]
      exact Nat.card_congr Subgroup.topEquiv.toEquiv
    have hlt : p < p ^ 3 := by
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
    omega
  have hnsc : ¬ IsSquareCommutative G := by
    rw [isSquareCommutative_iff_isMulCommutative_of_prime_pow_card hp hp2 hcard]
    exact hnc
  exact ⟨hq, hcomm_q, hnc, hnsc⟩

/-- Non-vacuity witness for Example 5.10 (`\label{5.10}`): for any prime $p > 2$,
`TauCeti.HeisenbergGroup (ZMod p)` has order $p^3$, center of order $p$, abelian central
quotient, and is neither abelian nor square commutative. -/
theorem heisenbergZMod_example_5_10 {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 ∧
      Nat.card (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p ∧
      IsMulCommutative
        (TauCeti.HeisenbergGroup (ZMod p) ⧸ Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ∧
      ¬ IsMulCommutative (TauCeti.HeisenbergGroup (ZMod p)) ∧
      ¬ IsSquareCommutative (TauCeti.HeisenbergGroup (ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (TauCeti.HeisenbergGroup (ZMod p)) = p ^ 3 := by
    rw [TauCeti.HeisenbergGroup.card_eq, Nat.card_zmod]
  have heq_z : Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)) ≃ ZMod p :=
    { toFun := fun g ↦ g.1.z
      invFun := fun z ↦ ⟨⟨0, 0, z⟩, by
        rw [heisenbergGroup_center_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff]
        exact ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        rw [heisenbergGroup_center_eq_zAxis, TauCeti.HeisenbergGroup.mem_zAxis_iff] at hg
        apply Subtype.ext; ext <;> simp [hg.1, hg.2]
      right_inv := fun _ ↦ rfl }
  have hZ : Nat.card (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) = p := by
    rw [Nat.card_congr heq_z, Nat.card_zmod]
  obtain ⟨_, hcomm_q, hnc, hnsc⟩ := example_5_10_of_card_center_eq_prime hp hp2 hcard hZ
  exact ⟨hcard, hZ, hcomm_q, hnc, hnsc⟩

/-! ### Example 5.11 (`\label{5.11}`): Counterexample at $k = 1$ and Sharp Classification -/

/-- Counterexample for Example 5.11 (`\label{5.11}`) at $k = 1$ ($n = 2$):
`DihedralGroup 2` ($D_4 \simeq V_4$) is abelian with center $\top$ of cardinality $4$ (not $2$),
its central-$2$-torsion quotient has cardinality $1$ (not isomorphic to `DihedralGroup 1`),
`DihedralGroup 1` is abelian, and `DihedralGroup (2 * 1)` is square commutative despite
$2 \cdot 1 \neq 4$. -/
theorem example_5_11_counterexample_k_one :
    Subgroup.center (DihedralGroup 2) = ⊤ ∧
      (Subgroup.center (DihedralGroup 2) : Set (DihedralGroup 2)) ≠
        {1, DihedralGroup.r 1} ∧
      Nat.card (Subgroup.center (DihedralGroup 2)) = 4 ∧
      centerTwoTorsion (DihedralGroup 2) = ⊤ ∧
      Nat.card (CentralTwoQuotient (DihedralGroup 2)) = 1 ∧
      ¬ Nonempty (CentralTwoQuotient (DihedralGroup 2) ≃* DihedralGroup 1) ∧
      IsMulCommutative (DihedralGroup 1) ∧
      IsSquareCommutative (DihedralGroup (2 * 1)) ∧
      2 * 1 ≠ 4 := by
  have hcomm2 : IsMulCommutative (DihedralGroup 2) :=
    DihedralGroup.commutative_iff.mpr (Or.inr rfl)
  have hcenter : Subgroup.center (DihedralGroup 2) = ⊤ :=
    isMulCommutative_iff_center_eq_top.mp hcomm2
  have hcenter_ne :
      (Subgroup.center (DihedralGroup 2) : Set (DihedralGroup 2)) ≠
        {1, DihedralGroup.r 1} := fun h ↦ by
    have hmem : DihedralGroup.sr 0 ∈ ({1, DihedralGroup.r 1} : Set (DihedralGroup 2)) := by
      rw [← h, SetLike.mem_coe, hcenter]; trivial
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.one_def] at hmem
    rcases hmem with h1 | h1 <;> cases h1
  have hcenter_card : Nat.card (Subgroup.center (DihedralGroup 2)) = 4 := by
    rw [hcenter, Nat.card_congr Subgroup.topEquiv.toEquiv, DihedralGroup.nat_card]
  have hc2 : centerTwoTorsion (DihedralGroup 2) = ⊤ := by
    rw [eq_top_iff]
    refine fun x _ ↦ mem_centerTwoTorsion_iff.mpr ⟨hcenter ▸ Subgroup.mem_top x, ?_⟩
    rcases x with i | i <;> fin_cases i <;> decide
  have hq_card : Nat.card (CentralTwoQuotient (DihedralGroup 2)) = 1 := by
    have hlag :=
      Subgroup.card_eq_card_quotient_mul_card_subgroup (centerTwoTorsion (DihedralGroup 2))
    have hsub : Nat.card (centerTwoTorsion (DihedralGroup 2)) = 4 := by
      rw [hc2, Nat.card_congr Subgroup.topEquiv.toEquiv, DihedralGroup.nat_card]
    rw [DihedralGroup.nat_card, hsub] at hlag
    exact mul_right_cancel₀ (by norm_num) (hlag.symm.trans (by norm_num))
  have hnot_iso : ¬ Nonempty (CentralTwoQuotient (DihedralGroup 2) ≃* DihedralGroup 1) := by
    rintro ⟨e⟩
    have hc := Nat.card_congr e.toEquiv
    rw [hq_card, DihedralGroup.nat_card] at hc
    norm_num at hc
  have hcomm1 : IsMulCommutative (DihedralGroup 1) :=
    DihedralGroup.commutative_iff.mpr (Or.inl rfl)
  have hsc2 : IsSquareCommutative (DihedralGroup (2 * 1)) :=
    (isSquareCommutative_dihedralGroup_iff 2).mpr (Or.inr (Or.inl rfl))
  exact ⟨hcenter, hcenter_ne, hcenter_card, hc2, hq_card, hnot_iso, hcomm1, hsc2, by norm_num⟩

private lemma zpow_two_sq_eq_one' {G : Type*} [Group G] {u : G} (hu2 : u ^ 2 = 1) (k : ℤ) :
    u ^ k = 1 ∨ u ^ k = u := by
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hdiv : k = ((2 : ℕ) : ℤ) * (k / 2) + k % 2 := by omega
  rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hu2, one_zpow, one_mul]
  rcases hk with h0 | h1
  · left; simp [h0]
  · right; simp [h1]

/-- For every $k \ge 2$, the center of `DihedralGroup (2 * k)` is
$\langle r_k \rangle = \{1, r_k\}$ and has cardinality $2$. -/
theorem dihedral_two_mul_center_eq {k : ℕ} (hk : 2 ≤ k) :
    Subgroup.center (DihedralGroup (2 * k)) = Subgroup.zpowers (DihedralGroup.r k) ∧
      (Subgroup.center (DihedralGroup (2 * k)) : Set (DihedralGroup (2 * k))) =
        {1, DihedralGroup.r k} ∧
      Nat.card (Subgroup.center (DihedralGroup (2 * k))) = 2 := by
  have hc : Subgroup.center (DihedralGroup (2 * k)) = Subgroup.zpowers (DihedralGroup.r k) := by
    rw [DihedralGroup.center_eq_closure_of_even_ne_two ⟨k, by ring⟩ (by omega),
      show (2 * k) / 2 = k by omega]
  have hsq : (DihedralGroup.r (k : ZMod (2 * k))) ^ 2 = 1 := by
    rw [DihedralGroup.r_pow, ← Nat.cast_mul, mul_comm, ZMod.natCast_self, DihedralGroup.r_zero]
  have hne : DihedralGroup.r (k : ZMod (2 * k)) ≠ 1 := fun h ↦ by
    rw [← DihedralGroup.r_zero, DihedralGroup.r.injEq, ZMod.natCast_eq_zero_iff] at h
    have hle := Nat.le_of_dvd (by omega) h
    omega
  have hset :
      (Subgroup.center (DihedralGroup (2 * k)) : Set (DihedralGroup (2 * k))) =
        {1, DihedralGroup.r k} := by
    rw [hc]; ext x
    simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨m, hm⟩ ↦ hm ▸ zpow_two_sq_eq_one' hsq m,
      fun h ↦ h.elim (fun h1 ↦ ⟨0, h1 ▸ zpow_zero _⟩) (fun h2 ↦ ⟨1, h2 ▸ zpow_one _⟩)⟩
  have hcard : Nat.card (Subgroup.center (DihedralGroup (2 * k))) = 2 := by
    let s : Finset (DihedralGroup (2 * k)) := {1, DihedralGroup.r k}
    have hs : ∀ x, x ∈ Subgroup.center (DihedralGroup (2 * k)) ↔ x ∈ s := fun x ↦ by
      rw [← SetLike.mem_coe, hset]; simp [s]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hs), Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_pair hne.symm
  exact ⟨hc, hset, hcard⟩

/-- For every $k \ge 2$, `centerTwoTorsion (DihedralGroup (2 * k))` equals the full center
`Subgroup.center (DihedralGroup (2 * k))`. -/
theorem dihedral_two_mul_centerTwoTorsion_eq {k : ℕ} (hk : 2 ≤ k) :
    centerTwoTorsion (DihedralGroup (2 * k)) = Subgroup.center (DihedralGroup (2 * k)) := by
  refine le_antisymm (centerTwoTorsion_le_center _) fun x hx ↦
    mem_centerTwoTorsion_iff.mpr ⟨hx, ?_⟩
  have hx' : x ∈ (Subgroup.center (DihedralGroup (2 * k)) : Set (DihedralGroup (2 * k))) := hx
  rw [(dihedral_two_mul_center_eq hk).2.1, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
  rcases hx' with rfl | rfl
  · exact one_pow 2
  · rw [DihedralGroup.r_pow, ← Nat.cast_mul, mul_comm, ZMod.natCast_self, DihedralGroup.r_zero]

private def dihedralDoubleProj (k : ℕ) : DihedralGroup (2 * k) →* DihedralGroup k where
  toFun
    | .r i => DihedralGroup.r (ZMod.castHom (dvd_mul_left k 2) (ZMod k) i)
    | .sr i => DihedralGroup.sr (ZMod.castHom (dvd_mul_left k 2) (ZMod k) i)
  map_one' := by
    change DihedralGroup.r (ZMod.castHom (dvd_mul_left k 2) (ZMod k) 0) = DihedralGroup.r 0
    rw [map_zero]
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j
    · simp only [DihedralGroup.r_mul_r, map_add]
    · simp only [DihedralGroup.r_mul_sr, map_sub]
    · simp only [DihedralGroup.sr_mul_r, map_add]
    · simp only [DihedralGroup.sr_mul_sr, map_sub]

/-- For every $k \ge 2$, $\widehat{D_{4k}} =
\mathrm{CentralTwoQuotient}(\mathrm{DihedralGroup}\ (2k)) \simeq^* \mathrm{DihedralGroup}\ k$. -/
noncomputable def dihedral_two_mul_centralTwoQuotient_mulEquiv {k : ℕ} (hk : 2 ≤ k) :
    CentralTwoQuotient (DihedralGroup (2 * k)) ≃* DihedralGroup k := by
  have hsurj : Function.Surjective (dihedralDoubleProj k) := by
    have hcast := ZMod.castHom_surjective (dvd_mul_left k 2)
    rintro (j | j)
    · obtain ⟨i, rfl⟩ := hcast j; exact ⟨DihedralGroup.r i, rfl⟩
    · obtain ⟨i, rfl⟩ := hcast j; exact ⟨DihedralGroup.sr i, rfl⟩
  have hker : (dihedralDoubleProj k).ker = centerTwoTorsion (DihedralGroup (2 * k)) := by
    ext x
    rw [MonoidHom.mem_ker, dihedral_two_mul_centerTwoTorsion_eq hk, ← SetLike.mem_coe,
      (dihedral_two_mul_center_eq hk).2.1, Set.mem_insert_iff, Set.mem_singleton_iff]
    have : NeZero (2 * k) := ⟨by omega⟩
    have : NeZero k := ⟨by omega⟩
    rcases x with i | i
    · change DihedralGroup.r (ZMod.castHom (dvd_mul_left k 2) (ZMod k) i) = DihedralGroup.r 0 ↔
        DihedralGroup.r i = 1 ∨ DihedralGroup.r i = DihedralGroup.r k
      rw [DihedralGroup.r.injEq, ← ZMod.natCast_zmod_val i, map_natCast,
        ZMod.natCast_eq_zero_iff, ← DihedralGroup.r_zero, DihedralGroup.r.injEq,
        DihedralGroup.r.injEq]
      constructor
      · rintro ⟨m, hm⟩
        have hlt : i.val < 2 * k := ZMod.val_lt i
        have hm2 : m < 2 := by nlinarith
        have hm_cases : m = 0 ∨ m = 1 := by omega
        rcases hm_cases with rfl | rfl
        · left; rw [hm, mul_zero, Nat.cast_zero]
        · right; rw [hm, mul_one]
      · rintro (h | h)
        · rw [ZMod.natCast_zmod_val] at h
          rw [h, ZMod.val_zero]; exact dvd_zero k
        · rw [ZMod.natCast_zmod_val] at h
          rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · change DihedralGroup.sr (ZMod.castHom (dvd_mul_left k 2) (ZMod k) i) = 1 ↔
        DihedralGroup.sr i = 1 ∨ DihedralGroup.sr i = DihedralGroup.r k
      rw [DihedralGroup.one_def]
      constructor
      · intro h; cases h
      · rintro (h | h) <;> cases h
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (dihedralDoubleProj k) hsurj)

/-- Evaluation of `dihedral_two_mul_centralTwoQuotient_mulEquiv` on rotations. -/
@[simp] theorem dihedral_two_mul_centralTwoQuotient_mulEquiv_mk_r {k : ℕ} (hk : 2 ≤ k)
    (i : ZMod (2 * k)) :
    dihedral_two_mul_centralTwoQuotient_mulEquiv hk
        (QuotientGroup.mk (DihedralGroup.r i)) =
      DihedralGroup.r (ZMod.castHom (dvd_mul_left k 2) (ZMod k) i) := by
  rw [dihedral_two_mul_centralTwoQuotient_mulEquiv]; rfl

/-- Evaluation of `dihedral_two_mul_centralTwoQuotient_mulEquiv` on reflections. -/
@[simp] theorem dihedral_two_mul_centralTwoQuotient_mulEquiv_mk_sr {k : ℕ} (hk : 2 ≤ k)
    (i : ZMod (2 * k)) :
    dihedral_two_mul_centralTwoQuotient_mulEquiv hk
        (QuotientGroup.mk (DihedralGroup.sr i)) =
      DihedralGroup.sr (ZMod.castHom (dvd_mul_left k 2) (ZMod k) i) := by
  rw [dihedral_two_mul_centralTwoQuotient_mulEquiv]; rfl

/-- For $k \ge 2$, `DihedralGroup k` is abelian iff $k = 2$. -/
theorem isMulCommutative_dihedral_two_mul_half_iff {k : ℕ} (hk : 2 ≤ k) :
    IsMulCommutative (DihedralGroup k) ↔ k = 2 := by
  rw [DihedralGroup.commutative_iff]; omega

/-- Sharp classification of Example 5.11 (`\label{5.11}`) for $k \ge 2$: `DihedralGroup (2 * k)`
is square commutative iff $k = 2$ (i.e., $n = 4$). -/
theorem isSquareCommutative_dihedral_two_mul_iff_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    IsSquareCommutative (DihedralGroup (2 * k)) ↔ k = 2 := by
  rw [isSquareCommutative_iff_isMulCommutative_centralTwoQuotient,
    isMulCommutative_congr_mulEquiv (dihedral_two_mul_centralTwoQuotient_mulEquiv hk),
    isMulCommutative_dihedral_two_mul_half_iff hk]

/-- Sharp classification of Example 5.11 (`\label{5.11}`) for all $k \ge 1$:
`DihedralGroup (2 * k)` is square commutative iff $k = 1 \vee k = 2$ (i.e.,
$n = 2 \vee n = 4$). -/
theorem isSquareCommutative_dihedral_two_mul_iff {k : ℕ} (hk : 1 ≤ k) :
    IsSquareCommutative (DihedralGroup (2 * k)) ↔ k = 1 ∨ k = 2 := by
  rw [isSquareCommutative_dihedralGroup_iff]; omega

/-! ### Theorem 5.12 (= Theorem 4.8, `\label{5.12}`) -/

/-- Theorem 5.12 (= Theorem 4.8, `\label{5.12}`): for any group $G$, the set of squares
$G^{[2]} = \{x^2 \mid x \in G\}$ is contained in the center $Z_G$ iff $G$ is square
commutative. -/
theorem sqImage_subset_center_iff_isSquareCommutative {G : Type*} [Group G] :
    sqImage G ⊆ (Subgroup.center G : Set G) ↔ IsSquareCommutative G := by
  constructor
  · intro hsub
    apply isSquareCommutative_of_sq_mul_eq
    intro x y
    have hy2 : y ^ 2 ∈ Subgroup.center G := hsub (mem_sqImage_iff.mpr ⟨y, rfl⟩)
    have hyx2 : (y * x) ^ 2 ∈ Subgroup.center G := hsub (mem_sqImage_iff.mpr ⟨y * x, rfl⟩)
    have hcomm1 : (x * y * x) * y ^ 2 = y ^ 2 * (x * y * x) :=
      Subgroup.mem_center_iff.mp hy2 (x * y * x)
    have hcomm2 : y * (y * x) ^ 2 = (y * x) ^ 2 * y :=
      Subgroup.mem_center_iff.mp hyx2 y
    apply mul_right_cancel (b := y)
    calc
      (x * y) ^ 2 * y = (x * y * x) * y ^ 2 := by simp only [sq, mul_assoc]
      _ = y ^ 2 * (x * y * x) := hcomm1
      _ = y * (y * x) ^ 2 := by simp only [sq, mul_assoc]
      _ = (y * x) ^ 2 * y := hcomm2
  · intro hG g hg
    obtain ⟨x, rfl⟩ := mem_sqImage_iff.mp hg
    exact hG.sq_mem_center x

end Papers.arxiv_2410_07645
