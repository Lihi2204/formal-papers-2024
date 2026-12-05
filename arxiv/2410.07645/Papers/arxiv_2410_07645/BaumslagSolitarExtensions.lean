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
public import Papers.arxiv_2410_07645.BaumslagSolitar
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic

/-!
# Baumslag–Solitar Extensions and Finite Quotients (Section 5, Part 2)

Formalization of Section 5 (Part 2) of Wu, Yang, Zhou, and Rong, *Square commutative groups*
(`arXiv:2410.07645`, L474–563), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `isSquareCommutative_iff_of_mul_eq_mul_zpow_odd`,
  `isSquareCommutative_iff_of_mul_eq_mul_zpow_even`,
  `isSquareCommutative_iff_of_mul_eq_mul_zpow`: Theorem 5.4.
- `Cor1_9_iGroup`, `isSquareCommutative_cor1_9_i_one`,
  `isSquareCommutative_cor1_9_i_six_three`, `isSquareCommutative_cor1_9_i_four_two`,
  `not_cor1_9_i_literal`, `not_cor1_9_i_literal_two_le`,
  `orderOf_cor1_9_i_of_coprime`, `isSquareCommutative_cor1_9_i_iff_of_coprime`:
  Corollary 5.5(i) literal disproofs and sharp coprime repair.
- `Cor1_9_iiGroup`, `cor1_9_ii_5_2_2MulEquiv`, `cor1_9_ii_4_3_3MulEquiv`,
  `isSquareCommutative_cor1_9_ii_6_3_5`, `not_cor1_9_ii_card_literal`,
  `not_cor1_9_ii_sqComm_literal`, `not_cor1_9_ii_j_eq_n_sub_one_literal`,
  `cor1_9_iiMulEquiv`, `natCard_cor1_9_ii`, `cor1_9_ii_eq_b_pow_mul_a_pow`,
  `isSquareCommutative_cor1_9_ii_iff`, `cor1_9_ii_eq_four_of_j_eq_sub_one`,
  `cor1_9_iiDihedralMulEquiv`, `Cor1_9_iiD8Group`, `cor1_9_iiD8MulEquiv_universalD8`,
  `not_mulEquiv_dihedral_cor1_9_ii_8_2_5`: Corollary 5.5(ii) disproofs, sharp metacyclic
  repair under $n \mid j^m - 1$, dihedral specialization, and $D_8$ isomorphism.
- `isSquareCommutative_of_sq_comm_of_sq_eq_one`, `dihedralFour_cor1_9_iii_witness`,
  `intProdZMod2_cor1_9_iii_witness`, `zmod3ProdZMod2_cor1_9_iii_witness`,
  `not_cor1_9_iii_literal_nonabelian`, `not_cor1_9_iii_literal`,
  `not_cor1_9_iii_literal_infinite_order`,
  `isSquareCommutative_iff_of_zpow_rel_of_b_sq_eq_one`,
  `eq_of_isSquareCommutative_of_not_isOfFinOrder`, `UnivA2B_B2Group`,
  `not_isSquareCommutative_univA2B_B2Group`: Corollary 5.5(iii) soundness, disproofs, and
  sharp repair.
- `isSquareCommutative_iff_quotient_center_commutative`: Proposition 5.6.

## Source correspondence

- `main.tex` (Section 5, L474–563):
  - Theorem 5.4 (`\label{2.2}`, L474–549): `isSquareCommutative_iff_of_mul_eq_mul_zpow_odd`,
    `isSquareCommutative_iff_of_mul_eq_mul_zpow_even`,
    `isSquareCommutative_iff_of_mul_eq_mul_zpow`
  - Corollary 5.5(i) (`\label{1.9}`, L551): `Cor1_9_iGroup`, `not_cor1_9_i_literal`,
    `not_cor1_9_i_literal_two_le`, `orderOf_cor1_9_i_of_coprime`,
    `isSquareCommutative_cor1_9_i_iff_of_coprime`, `isSquareCommutative_cor1_9_i_one`
  - Corollary 5.5(ii) (`\label{1.9}`, L553–554): `Cor1_9_iiGroup`, `not_cor1_9_ii_card_literal`,
    `not_cor1_9_ii_sqComm_literal`, `not_cor1_9_ii_j_eq_n_sub_one_literal`,
    `cor1_9_iiMulEquiv`, `natCard_cor1_9_ii`, `cor1_9_ii_eq_b_pow_mul_a_pow`,
    `isSquareCommutative_cor1_9_ii_iff`, `cor1_9_ii_eq_four_of_j_eq_sub_one`,
    `cor1_9_iiDihedralMulEquiv`, `natCard_cor1_9_ii_dihedral`,
    `cor1_9_iiD8MulEquiv_universalD8`, `not_mulEquiv_dihedral_cor1_9_ii_8_2_5`
  - Corollary 5.5(iii) (`\label{1.9}`, L556): `isSquareCommutative_of_sq_comm_of_sq_eq_one`,
    `not_cor1_9_iii_literal_nonabelian`, `not_cor1_9_iii_literal`,
    `not_cor1_9_iii_literal_infinite_order`,
    `isSquareCommutative_iff_of_zpow_rel_of_b_sq_eq_one`,
    `not_isSquareCommutative_univA2B_B2Group`
  - Proposition 5.6 (`\label{2.10}`, L559–562):
    `isSquareCommutative_iff_quotient_center_commutative`

## Formalization notes

- Corollary 5.5(i) (`main.tex` L551): omits $j = 1$ (abelian $\mathbb{Z}_n \times \mathbb{Z}$) and
  cases with $\gcd(n, j) > 1$ such as $(6, 3)$ and $(4, 2)$ where $a$ has order strictly smaller
  than $n$ (`not_cor1_9_i_literal`, `not_cor1_9_i_literal_two_le`). Repaired sharply for
  $2 \le j < n$ under $\gcd(n, j) = 1$ (`isSquareCommutative_cor1_9_i_iff_of_coprime`).
- Corollary 5.5(ii) (`main.tex` L553–554): requires the metacyclic compatibility condition
  $n \mid j^m - 1$ for $|G| = mn$, $n = 2(j - 1)$, and $j = n - 1 \implies n = 4$; counterexamples
  `(5, 2, 2)`, `(4, 3, 3)`, and `(6, 3, 5)` satisfy $\gcd(n, j) = 1$ yet fail $|G| = mn$ and the
  square-commutativity conclusions (`not_cor1_9_ii_*_literal`). Repaired sharply under
  $n \mid j^m - 1$ (`cor1_9_iiMulEquiv`, `isSquareCommutative_cor1_9_ii_iff`); note also that
  `Cor1_9_iiGroup 8 2 5` shows $m = 2$ alone does not force a dihedral group unless $j = n - 1$
  (`not_mulEquiv_dihedral_cor1_9_ii_8_2_5`).
- Corollary 5.5(iii) (`main.tex` L556): under $a^p b = b a^q$, $b^2 = 1$, $|p|, |q| \ge 2$, the
  sufficiency direction $(ab)^2 = (ba)^2 \wedge p = q = \pm 2$ holds
  (`isSquareCommutative_of_sq_comm_of_sq_eq_one`), whereas necessity fails on `DihedralGroup 4`
  ($p = q = 4$), `Multiplicative (ℤ × ZMod 2)` ($p = q = 3$, infinite-order $a$), and
  `Multiplicative (ZMod 3 × ZMod 2)` ($p = 2, q = 5$). Repaired sharply by
  `isSquareCommutative_iff_of_zpow_rel_of_b_sq_eq_one`.
-/

public section

namespace Papers.arxiv_2410_07645

/-! ### Private Group, Semidirect, and Dihedral Helpers -/

private lemma mulZMod_ofAdd_one_pow_nat (n k : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ k = Multiplicative.ofAdd (k : ZMod n) := by
  rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one]

private lemma mulZMod_ofAdd_one_pow (n : ℕ) : (Multiplicative.ofAdd (1 : ZMod n)) ^ n = 1 := by
  rw [mulZMod_ofAdd_one_pow_nat, ZMod.natCast_self]; rfl

private lemma mulZMod_hom_ext {n : ℕ} {G : Type*} [Group G] {f g : Multiplicative (ZMod n) →* G}
    (h1 : f (Multiplicative.ofAdd 1) = g (Multiplicative.ofAdd 1)) : f = g :=
  MonoidHom.ext fun x ↦ by
    have hx : x = (Multiplicative.ofAdd (1 : ZMod n)) ^ (ZMod.cast x.toAdd : ℤ) :=
      Multiplicative.toAdd.injective (by simp [zsmul_eq_mul])
    rw [hx, map_zpow, map_zpow, h1]

private lemma zmult_nat_zero {n : ℕ} {G : Type*} [Group G] (g : G) (hg : g ^ n = 1) :
    zmultiplesHom (Additive G) (Additive.ofMul g) (n : ℤ) = 0 := by
  rw [zmultiplesHom_apply, ← ofMul_zpow, zpow_natCast, hg]; rfl

private def mulZModHom {n : ℕ} {G : Type*} [Group G] (g : G) (hg : g ^ n = 1) :
    Multiplicative (ZMod n) →* G :=
  (ZMod.lift n ⟨zmultiplesHom (Additive G) (Additive.ofMul g),
    zmult_nat_zero g hg⟩).toMultiplicativeLeft

private lemma mulZModHom_ofAdd_one {n : ℕ} {G : Type*} [Group G] (g : G) (hg : g ^ n = 1) :
    mulZModHom g hg (Multiplicative.ofAdd 1) = g := by
  simpa [mulZModHom] using congrArg Additive.toMul
    (ZMod.lift_coe n ⟨zmultiplesHom (Additive G) (Additive.ofMul g), zmult_nat_zero g hg⟩ 1)

private lemma semidirect_conj_cond {m d : ℕ} [NeZero d] {u : (ZMod m)ˣ} {hu : u ^ d = 1}
    {G : Type*} [Group G] (fL : Multiplicative (ZMod m) →* G) (fR : Multiplicative (ZMod d) →* G)
    (h1 : fL (SplitMetacyclicGroup.action m d u hu (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 1)) = fR (Multiplicative.ofAdd 1) * fL (Multiplicative.ofAdd 1) *
        (fR (Multiplicative.ofAdd 1))⁻¹) : ∀ y : Multiplicative (ZMod d),
    fL.comp (SplitMetacyclicGroup.action m d u hu y).toMonoidHom =
      (MulAut.conj (fR y)).toMonoidHom.comp fL := fun y ↦ MonoidHom.ext fun x ↦ by
  have hstep (z : Multiplicative (ZMod m)) := DFunLike.congr_fun (mulZMod_hom_ext
    (f := fL.comp (SplitMetacyclicGroup.action m d u hu (Multiplicative.ofAdd 1)).toMonoidHom)
    (g := (MulAut.conj (fR (Multiplicative.ofAdd 1))).toMonoidHom.comp fL) h1) z
  have hy : y = (Multiplicative.ofAdd (1 : ZMod d)) ^ y.toAdd.val := by
    rw [mulZMod_ofAdd_one_pow_nat, ZMod.natCast_zmod_val, ofAdd_toAdd]
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hstep ⊢
  rw [hy]; generalize y.toAdd.val = n; induction n generalizing x with
  | zero => simp
  | succ k ih => rw [pow_succ', map_mul, map_mul, MulAut.mul_apply, hstep, ih]; group

private lemma dihedral_comp_id {H : Type*} [Group H] {n : ℕ} [NeZero n]
    {f : H →* DihedralGroup n} {g : DihedralGroup n →* H}
    (hr : f (g (DihedralGroup.r 1)) = DihedralGroup.r 1)
    (hs : f (g (DihedralGroup.sr 0)) = DihedralGroup.sr 0) : f.comp g = MonoidHom.id _ := by
  ext x; simp only [MonoidHom.comp_apply, MonoidHom.id_apply]; rcases x with i | i
  · rw [← ZMod.natCast_zmod_val i, ← DihedralGroup.r_one_pow, map_pow, map_pow, hr]
  · rw [show DihedralGroup.sr i = DihedralGroup.sr 0 * (DihedralGroup.r 1) ^ i.val from by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val, DihedralGroup.sr_mul_r, zero_add],
      map_mul, map_mul, map_pow, map_pow, hr, hs]

private def twoGenFun {G : Type*} (a b : G) : Fin 2 → G | 0 => a | 1 => b

private lemma presented_twoGen_comp_id {rels : Set (FreeGroup (Fin 2))} {G : Type*} [Group G]
    {f : G →* PresentedGroup rels} {g : PresentedGroup rels →* G}
    (h0 : f (g (PresentedGroup.of 0)) = PresentedGroup.of 0)
    (h1 : f (g (PresentedGroup.of 1)) = PresentedGroup.of 1) : f.comp g = MonoidHom.id _ :=
  PresentedGroup.ext fun i ↦ by fin_cases i <;> [exact h0; exact h1]

private lemma presented_twoGen_closure (rels : Set (FreeGroup (Fin 2))) :
    Subgroup.closure ({(PresentedGroup.of 0 : PresentedGroup rels),
      PresentedGroup.of 1} : Set (PresentedGroup rels)) = ⊤ :=
  by rw [← PresentedGroup.closure_range_of]; congr 1; ext x; simp [Fin.exists_fin_two, eq_comm]

private lemma presented_pow_eq_one {rels : Set (FreeGroup (Fin 2))} (i : Fin 2) (k : ℕ)
    (h : (FreeGroup.of i) ^ k ∈ rels) : (PresentedGroup.of i : PresentedGroup rels) ^ k = 1 :=
  (show PresentedGroup.mk rels ((FreeGroup.of i) ^ k) = 1 from PresentedGroup.one_of_mem h)

private lemma isMulComm_twoGen {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hab : a * b = b * a) : IsMulCommutative G :=
  (isMulCommutative_iff_generators_commute _ hgen).mpr fun x hx y hy ↦ by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hab]

private lemma conj_pow_iter {G : Type*} [Group G] {a b : G} {j : ℕ}
    (hconj : b⁻¹ * a * b = a ^ j) : ∀ k : ℕ, b⁻¹ ^ k * a * b ^ k = a ^ (j ^ k)
  | 0 => by simp
  | k + 1 => by
    have hc : b⁻¹ * a ^ (j ^ k) * b = (b⁻¹ * a * b) ^ (j ^ k) :=
      (by have h := conj_pow (a := b⁻¹) (b := a) (i := j ^ k); rw [inv_inv] at h; exact h.symm)
    rw [pow_succ', pow_succ, mul_assoc b⁻¹, mul_assoc b⁻¹, ← mul_assoc (b⁻¹ ^ k * a),
      conj_pow_iter hconj k, ← mul_assoc b⁻¹, hc, hconj, ← pow_mul, mul_comm, ← pow_succ]

/-! ### Theorem 2.2 (`\label{2.2}`) -/

/-- **Theorem 2.2 (odd case)**: $G = \langle a, b \rangle$ with $a b = b a^j$
($j \in \mathbb{Z}$ odd) is square commutative iff $a^{2(j-1)} = 1$. -/
theorem isSquareCommutative_iff_of_mul_eq_mul_zpow_odd {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) {j : ℤ}
    (hrel : a * b = b * a ^ j) (hj : Odd j) : IsSquareCommutative G ↔ a ^ (2 * (j - 1)) = 1 := by
  refine ⟨fun hG ↦ ?_, fun hpow ↦ ?_⟩
  · have hneg := sqComm_rel_zpow_of_odd a b hG (by rwa [zpow_one]) ⟨odd_one, hj⟩
    rw [show 2 * (j - 1) = -(2 * (1 - j)) by ring, zpow_neg, hneg, inv_one]
  · have ha2b : a ^ 2 * b = b * a ^ 2 := by
      rw [sq, mul_assoc, hrel, ← mul_assoc, hrel, mul_assoc, ← zpow_add,
        show j + j = (2 : ℤ) + 2 * (j - 1) by ring, zpow_add, hpow, mul_one, zpow_ofNat, ← sq]
    have hcomm_jm1 : Commute (a ^ (j - 1)) b := by
      obtain ⟨k, hk⟩ := hj.sub_odd odd_one
      rw [hk, ← two_mul, zpow_mul, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast]
      exact Commute.zpow_left ha2b k
    have hajb : a ^ j * b = b * a := by
      rw [show j = 1 + (j - 1) by ring, zpow_add, zpow_one, mul_assoc, hcomm_jm1.eq, ← mul_assoc,
        hrel, mul_assoc, ← zpow_add, show j + (j - 1) = 1 + 2 * (j - 1) by ring, zpow_add, hpow,
        mul_one, zpow_one]
    have hab2 : a * b ^ 2 = b ^ 2 * a := by
      rw [sq, ← mul_assoc, hrel, mul_assoc, hajb, ← mul_assoc, ← sq]
    have hab_sq : (a * b) ^ 2 = (b * a) ^ 2 := by
      rw [sq, mul_assoc, hrel, ← mul_assoc b b, ← sq, ← mul_assoc, hab2, mul_assoc,
        ← zpow_one_add, add_comm, zpow_add, zpow_one, sq b, mul_assoc b,
        ← mul_assoc b (a ^ j) a, ← hrel]; simp only [sq, mul_assoc]
    exact isSquareCommutative_of_twoGen_rels hgen hab2 ha2b.symm hab_sq

/-- **Theorem 2.2 (even case)**: $G = \langle a, b \rangle$ with $a b = b a^j$
($j \in \mathbb{Z}$ even) is square commutative iff $a^{j-1} = 1$. -/
theorem isSquareCommutative_iff_of_mul_eq_mul_zpow_even {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) {j : ℤ} (hrel : a * b = b * a ^ j)
    (hj : Even j) : IsSquareCommutative G ↔ a ^ (j - 1) = 1 := by
  refine ⟨fun hG ↦ ?_, fun hpow ↦ ?_⟩
  · have hneg := sqComm_rel_zpow_of_even a b hG (by rwa [zpow_one]) (Or.inr hj)
    rw [show j - 1 = -(1 - j) by ring, zpow_neg, hneg, inv_one]
  · have haj : a ^ j = a := by
      rw [show j = 1 + (j - 1) by ring, zpow_add, hpow, mul_one, zpow_one]
    exact @isSquareCommutative_of_isMulCommutative _ _ (isMulComm_twoGen hgen (by rw [hrel, haj]))

/-- **Theorem 2.2 (piecewise form)**: $G = \langle a, b \rangle$ with $a b = b a^j$ is square
commutative iff $a^{2(j-1)} = 1$ ($j$ odd) or $a^{j-1} = 1$ ($j$ even). -/
theorem isSquareCommutative_iff_of_mul_eq_mul_zpow {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) {j : ℤ} (hrel : a * b = b * a ^ j) :
    IsSquareCommutative G ↔ if Odd j then a ^ (2 * (j - 1)) = 1 else a ^ (j - 1) = 1 := by
  split_ifs with hj
  · exact isSquareCommutative_iff_of_mul_eq_mul_zpow_odd hgen hrel hj
  · exact isSquareCommutative_iff_of_mul_eq_mul_zpow_even hgen hrel (Int.not_odd_iff_even.mp hj)

private lemma sqComm_of_twoGen_orderOf_rel {G : Type*} [Group G] {a b : G} {n j : ℕ}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (hrel : a * b = b * a ^ (j : ℤ))
    (hord : orderOf a = n) (hj : 2 ≤ j) (hjn : j < n) (hG : IsSquareCommutative G) :
    Odd j ∧ n = 2 * (j - 1) := by
  by_cases hodd : Odd j
  · have hp := (isSquareCommutative_iff_of_mul_eq_mul_zpow_odd hgen hrel
      ((Int.odd_natCast j).mpr hodd)).mp hG
    rw [show 2 * ((j : ℤ) - 1) = ((2 * (j - 1) : ℕ) : ℤ) by omega, zpow_natCast,
      ← orderOf_dvd_iff_pow_eq_one, hord] at hp
    obtain ⟨_ | _ | k, hk⟩ := hp
    · simp at hk; omega
    · exact ⟨hodd, by omega⟩
    · exact absurd (by nlinarith : 2 * n ≤ 2 * (j - 1)) (by omega)
  · have hp := (isSquareCommutative_iff_of_mul_eq_mul_zpow_even hgen hrel
      ((Int.even_natCast j).mpr (Nat.not_odd_iff_even.mp hodd))).mp hG
    rw [show ((j : ℤ) - 1) = ((j - 1 : ℕ) : ℤ) by omega, zpow_natCast,
      ← orderOf_dvd_iff_pow_eq_one, hord] at hp
    exact absurd (Nat.le_of_dvd (by omega) hp) (by omega)

/-! ### Corollary 1.9(i) (`\label{1.9}`): Counterexamples and Sharp Repair -/

/-- Relators $\{a^n, ab(ba^j)^{-1}\}$ for the presentation in Corollary 1.9(i). -/
def cor1_9_i_relators (n : ℕ) (j : ℤ) : Set (FreeGroup (Fin 2)) :=
  { (FreeGroup.of 0) ^ n,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0) ^ j)⁻¹ }

/-- Definitional characterization of `cor1_9_i_relators`. -/
theorem cor1_9_i_relators_def (n : ℕ) (j : ℤ) : cor1_9_i_relators n j =
    { (FreeGroup.of 0) ^ n, FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 1 * (FreeGroup.of 0) ^ j)⁻¹ } := by simp only [cor1_9_i_relators]

/-- Presented group $\langle a, b \mid a^n = 1, ab = ba^j \rangle$ of Corollary 1.9(i). -/
abbrev Cor1_9_iGroup (n : ℕ) (j : ℤ) : Type := PresentedGroup (cor1_9_i_relators n j)

private lemma cor1_9_i_a_pow (n : ℕ) (j : ℤ) :
    (PresentedGroup.of 0 : Cor1_9_iGroup n j) ^ n = 1 :=
  presented_pow_eq_one 0 n (by simp [cor1_9_i_relators_def])

private lemma cor1_9_i_rel (n : ℕ) (j : ℤ) :
    (PresentedGroup.of 0 : Cor1_9_iGroup n j) * PresentedGroup.of 1 =
      PresentedGroup.of 1 * (PresentedGroup.of 0) ^ j :=
  eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [cor1_9_i_relators_def]))

/-- For every $n \in \mathbb{N}$, `Cor1_9_iGroup n 1` is abelian and square commutative. -/
theorem isSquareCommutative_cor1_9_i_one (n : ℕ) : IsSquareCommutative (Cor1_9_iGroup n 1) :=
  @isSquareCommutative_of_isMulCommutative _ _ (isMulComm_twoGen (presented_twoGen_closure _)
    (by simpa only [zpow_one] using cor1_9_i_rel n 1))

/-- Counterexample $(n, j) = (6, 3)$: `Cor1_9_iGroup 6 3` is abelian ($a^2 = 1$) and square
commutative while $6 \neq 2(3 - 1) = 4$. -/
theorem isSquareCommutative_cor1_9_i_six_three : IsSquareCommutative (Cor1_9_iGroup 6 3) :=
  have ha2 : (PresentedGroup.of 0 : Cor1_9_iGroup 6 3) ^ 2 = 1 :=
    mul_right_cancel (b := PresentedGroup.of 1) <| by
      rw [sq, mul_assoc, cor1_9_i_rel, ← mul_assoc, cor1_9_i_rel, mul_assoc, ← zpow_add,
        show (3 : ℤ) + 3 = (6 : ℕ) by rfl, zpow_natCast, cor1_9_i_a_pow, mul_one, one_mul]
  @isSquareCommutative_of_isMulCommutative _ _ <| isMulComm_twoGen (presented_twoGen_closure _) <|
    by rw [cor1_9_i_rel, show (3 : ℤ) = (2 : ℕ) + 1 by rfl, zpow_add, zpow_natCast, zpow_one,
        ha2, one_mul]

/-- Counterexample $(n, j) = (4, 2)$: `Cor1_9_iGroup 4 2` is cyclic ($a = 1$) and square
commutative. -/
theorem isSquareCommutative_cor1_9_i_four_two : IsSquareCommutative (Cor1_9_iGroup 4 2) :=
  have ha2 : (PresentedGroup.of 0 : Cor1_9_iGroup 4 2) ^ 2 = 1 :=
    mul_right_cancel (b := PresentedGroup.of 1) <| by
      rw [sq, mul_assoc, cor1_9_i_rel, ← mul_assoc, cor1_9_i_rel, mul_assoc, ← zpow_add,
        show (2 : ℤ) + 2 = (4 : ℕ) by rfl, zpow_natCast, cor1_9_i_a_pow, mul_one, one_mul]
  have ha1 : (PresentedGroup.of 0 : Cor1_9_iGroup 4 2) = 1 :=
    mul_right_cancel (b := PresentedGroup.of 1) <| by
      rw [cor1_9_i_rel, show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast, ha2, mul_one, one_mul]
  @isSquareCommutative_of_isMulCommutative _ _
    (isMulComm_twoGen (presented_twoGen_closure _) (by rw [ha1, one_mul, mul_one]))

/-- Literal Corollary 1.9(i) fails under $2 \le n$, $1 \le j < n$. -/
theorem not_cor1_9_i_literal : ¬ (∀ n j : ℕ, 2 ≤ n → 1 ≤ j → j < n →
    (IsSquareCommutative (Cor1_9_iGroup n j) ↔ Odd j ∧ n = 2 * (j - 1))) := fun h ↦ by
  have := (h 2 1 (by decide) (by decide) (by decide)).mp (isSquareCommutative_cor1_9_i_one 2)
  omega

/-- Literal Corollary 1.9(i) fails even under $2 \le j < n$. -/
theorem not_cor1_9_i_literal_two_le : ¬ (∀ n j : ℕ, 2 ≤ n → 2 ≤ j → j < n →
    (IsSquareCommutative (Cor1_9_iGroup n j) ↔ Odd j ∧ n = 2 * (j - 1))) := fun h ↦ by
  have := (h 6 3 (by decide) (by decide) (by decide)).mp isSquareCommutative_cor1_9_i_six_three
  omega

/-- Under $\gcd(n, j) = 1$, generator $a$ in `Cor1_9_iGroup n j` has exact order $n$. -/
theorem orderOf_cor1_9_i_of_coprime {n j : ℕ} (hcop : Nat.Coprime n j) :
    orderOf (PresentedGroup.of 0 : Cor1_9_iGroup n j) = n := by
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (cor1_9_i_a_pow n j)) ?_
  let act := zpowersHom _ (TauCeti.affineAction (ZMod n) (ZMod.unitOfCoprime j hcop.symm))
  let a₀ : Multiplicative (ZMod n) ⋊[act] Multiplicative ℤ :=
    SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let b₀ : Multiplicative (ZMod n) ⋊[act] Multiplicative ℤ :=
    SemidirectProduct.inr (Multiplicative.ofAdd (-1))
  let φ : Cor1_9_iGroup n j →* Multiplicative (ZMod n) ⋊[act] Multiplicative ℤ :=
    PresentedGroup.toGroup (f := twoGenFun a₀ b₀) fun r hr ↦ by
      simp only [cor1_9_i_relators_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · simp only [map_pow, FreeGroup.lift_apply_of, twoGenFun, a₀,
          ← SemidirectProduct.inl.map_pow, mulZMod_ofAdd_one_pow, map_one]
      · simp only [map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, twoGenFun]
        have hconj : b₀⁻¹ * a₀ * b₀ = a₀ ^ (j : ℤ) := by
          rw [show b₀ = (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ from by
            dsimp only [b₀]; rw [← SemidirectProduct.inr.map_inv]; rfl, inv_inv]
          dsimp only [a₀]; rw [← SemidirectProduct.inl.map_zpow, ← SemidirectProduct.inr.map_inv,
            ← SemidirectProduct.inl_aut]; congr 1; apply Multiplicative.toAdd.injective
          simp [act, TauCeti.affineAction_apply_toAdd]
        rw [show a₀ * b₀ = b₀ * a₀ ^ (j : ℤ) by rw [← hconj]; group, mul_inv_cancel]
  have hmap := orderOf_map_dvd φ (PresentedGroup.of 0)
  rw [show φ (PresentedGroup.of 0) = a₀ from PresentedGroup.toGroup.of _ (x := 0),
    orderOf_injective _ SemidirectProduct.inl_injective] at hmap
  change addOrderOf (1 : ZMod n) ∣ _ at hmap; rwa [ZMod.addOrderOf_one] at hmap

/-- Sufficiency of Corollary 1.9(i): if $j$ is odd and $n = 2(j - 1)$, `Cor1_9_iGroup n j` is
square commutative. -/
theorem isSquareCommutative_cor1_9_i_of_odd_eq {n j : ℕ} (hodd : Odd j) (heq : n = 2 * (j - 1)) :
    IsSquareCommutative (Cor1_9_iGroup n j) := by
  have := hodd.pos
  rw [isSquareCommutative_iff_of_mul_eq_mul_zpow_odd (presented_twoGen_closure _)
    (cor1_9_i_rel n j) ((Int.odd_natCast j).mpr hodd),
    show 2 * ((j : ℤ) - 1) = ((n : ℕ) : ℤ) by omega, zpow_natCast]
  exact cor1_9_i_a_pow n j

/-- **Corollary 1.9(i) (repaired sharp classification)**: for $2 \le j < n$ with $\gcd(n, j) = 1$,
`Cor1_9_iGroup n j` is square commutative iff $j$ is odd and $n = 2(j - 1)$. -/
theorem isSquareCommutative_cor1_9_i_iff_of_coprime {n j : ℕ} (hj : 2 ≤ j) (hjn : j < n)
    (hcop : Nat.Coprime n j) :
    IsSquareCommutative (Cor1_9_iGroup n j) ↔ Odd j ∧ n = 2 * (j - 1) :=
  ⟨sqComm_of_twoGen_orderOf_rel (presented_twoGen_closure _) (cor1_9_i_rel n j)
      (orderOf_cor1_9_i_of_coprime hcop) hj hjn,
    fun ⟨hodd, heq⟩ ↦ isSquareCommutative_cor1_9_i_of_odd_eq hodd heq⟩

/-! ### Corollary 1.9(ii) (`\label{1.9}`): Counterexamples and Sharp Repair -/

/-- Relators $\{a^n, b^m, ab(ba^j)^{-1}\}$ for the presentation in Corollary 1.9(ii). -/
def cor1_9_ii_relators (n m j : ℕ) : Set (FreeGroup (Fin 2)) :=
  { (FreeGroup.of 0) ^ n, (FreeGroup.of 1) ^ m,
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0) ^ j)⁻¹ }

/-- Definitional characterization of `cor1_9_ii_relators`. -/
theorem cor1_9_ii_relators_def (n m j : ℕ) : cor1_9_ii_relators n m j = { (FreeGroup.of 0) ^ n,
    (FreeGroup.of 1) ^ m, FreeGroup.of 0 * FreeGroup.of 1 *
      (FreeGroup.of 1 * (FreeGroup.of 0) ^ j)⁻¹ } := by simp only [cor1_9_ii_relators]

/-- Presented group $\langle a, b \mid a^n = b^m = 1, ab = ba^j \rangle$ of Corollary 1.9(ii). -/
abbrev Cor1_9_iiGroup (n m j : ℕ) : Type := PresentedGroup (cor1_9_ii_relators n m j)

private lemma cor1_9_ii_a_pow (n m j : ℕ) :
    (PresentedGroup.of 0 : Cor1_9_iiGroup n m j) ^ n = 1 :=
  presented_pow_eq_one 0 n (by simp [cor1_9_ii_relators_def])

private lemma cor1_9_ii_b_pow (n m j : ℕ) :
    (PresentedGroup.of 1 : Cor1_9_iiGroup n m j) ^ m = 1 :=
  presented_pow_eq_one 1 m (by simp [cor1_9_ii_relators_def])

private lemma cor1_9_ii_rel (n m j : ℕ) :
    (PresentedGroup.of 0 : Cor1_9_iiGroup n m j) * PresentedGroup.of 1 =
      PresentedGroup.of 1 * (PresentedGroup.of 0) ^ j :=
  eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [cor1_9_ii_relators_def]))

private lemma cor1_9_ii_a_eq_pow (n m j : ℕ) :
    (PresentedGroup.of 0 : Cor1_9_iiGroup n m j) = (PresentedGroup.of 0) ^ (j ^ m) := by
  have h := conj_pow_iter (a := (PresentedGroup.of 0 : Cor1_9_iiGroup n m j))
    (b := PresentedGroup.of 1) (j := j) (by rw [mul_assoc, cor1_9_ii_rel, inv_mul_cancel_left]) m
  rwa [inv_pow, cor1_9_ii_b_pow, inv_one, one_mul, mul_one] at h

private def cor1_9_iiHom {n m j : ℕ} {G : Type*} [Group G] (a b : G)
    (ha : a ^ n = 1) (hb : b ^ m = 1) (hrel : a * b = b * a ^ j) : Cor1_9_iiGroup n m j →* G :=
  PresentedGroup.toGroup (f := twoGenFun a b) fun r hr ↦ by
    simp only [cor1_9_ii_relators_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl
    · simp only [map_pow, FreeGroup.lift_apply_of]; exact ha
    · simp only [map_pow, FreeGroup.lift_apply_of]; exact hb
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of]
      change a * b * (b * a ^ j)⁻¹ = 1; rw [hrel, mul_inv_cancel]

private lemma cor1_9_iiHom_of_zero {n m j : ℕ} {G : Type*} [Group G] (a b : G)
    (ha : a ^ n = 1) (hb : b ^ m = 1) (hrel : a * b = b * a ^ j) :
    cor1_9_iiHom a b ha hb hrel (PresentedGroup.of 0) = a := PresentedGroup.toGroup.of _ (x := 0)

private lemma cor1_9_iiHom_of_one {n m j : ℕ} {G : Type*} [Group G] (a b : G)
    (ha : a ^ n = 1) (hb : b ^ m = 1) (hrel : a * b = b * a ^ j) :
    cor1_9_iiHom a b ha hb hrel (PresentedGroup.of 1) = b := PresentedGroup.toGroup.of _ (x := 1)

/-- Counterexample $(5, 2, 2)$: `Cor1_9_iiGroup 5 2 2 ≃* Multiplicative (ZMod 2)`. -/
def cor1_9_ii_5_2_2MulEquiv : Cor1_9_iiGroup 5 2 2 ≃* Multiplicative (ZMod 2) := by
  let a : Cor1_9_iiGroup 5 2 2 := PresentedGroup.of 0
  have ha3 : a ^ 3 = 1 := mul_left_cancel (a := a) <| by
    rw [mul_one, ← pow_succ', show (3 + 1 : ℕ) = 2 ^ 2 by rfl, ← cor1_9_ii_a_eq_pow 5 2 2]
  have ha1 : a = 1 := by
    have h5 : a ^ 5 = 1 := cor1_9_ii_a_pow 5 2 2; rw [← mul_one a]
    conv_lhs => rw [← h5, ← pow_succ', show (5 + 1 : ℕ) = 3 * 2 by rfl, pow_mul, ha3, one_pow]
  let fwd := cor1_9_iiHom (n := 5) (m := 2) (j := 2) (1 : Multiplicative (ZMod 2))
    (Multiplicative.ofAdd 1) (by decide) (by decide) (by decide)
  exact MonoidHom.toMulEquiv fwd (mulZModHom (PresentedGroup.of 1) (cor1_9_ii_b_pow 5 2 2))
    (presented_twoGen_comp_id
      (by change mulZModHom _ _ (fwd _) = a; rw [cor1_9_iiHom_of_zero, map_one, ha1])
      (by rw [cor1_9_iiHom_of_one, mulZModHom_ofAdd_one]))
    (mulZMod_hom_ext (by rw [MonoidHom.comp_apply, MonoidHom.id_apply, mulZModHom_ofAdd_one,
      cor1_9_iiHom_of_one]))

/-- `Nat.card (Cor1_9_iiGroup 5 2 2) = 2` (whereas $m n = 10$). -/
theorem natCard_cor1_9_ii_5_2_2 : Nat.card (Cor1_9_iiGroup 5 2 2) = 2 := by
  rw [Nat.card_congr cor1_9_ii_5_2_2MulEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- `Cor1_9_iiGroup 5 2 2` is square commutative while $j = 2$ is even and $5 \neq 2$. -/
theorem isSquareCommutative_cor1_9_ii_5_2_2 : IsSquareCommutative (Cor1_9_iiGroup 5 2 2) :=
  (isSquareCommutative_congr cor1_9_ii_5_2_2MulEquiv).mpr isSquareCommutative_of_isMulCommutative

/-- Counterexample $(4, 3, 3)$: `Cor1_9_iiGroup 4 3 3 ≃* Multiplicative (ZMod 6)`. -/
def cor1_9_ii_4_3_3MulEquiv : Cor1_9_iiGroup 4 3 3 ≃* Multiplicative (ZMod 6) := by
  let a : Cor1_9_iiGroup 4 3 3 := PresentedGroup.of 0
  let b : Cor1_9_iiGroup 4 3 3 := PresentedGroup.of 1; have hb3 := cor1_9_ii_b_pow 4 3 3
  have ha3 : a = a ^ 3 := by
    have h := cor1_9_ii_a_eq_pow 4 3 3
    rwa [show (3 ^ 3 : ℕ) = 4 * 6 + 3 by rfl, pow_add, pow_mul, cor1_9_ii_a_pow 4 3 3,
      one_pow, one_mul] at h
  have ha2 : a ^ 2 = 1 := mul_left_cancel (a := a) (by rw [mul_one, ← pow_succ', ← ha3])
  have hcomm : Commute a b⁻¹ :=
    Commute.inv_right ((cor1_9_ii_rel 4 3 3).trans (congrArg (b * ·) ha3.symm))
  have h6 : (a * b⁻¹) ^ 6 = 1 := by
    rw [hcomm.mul_pow, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, ha2, one_pow, one_mul, inv_pow,
      show 2 * 3 = 3 * 2 by rfl, pow_mul, hb3, one_pow, inv_one]
  let fwd := cor1_9_iiHom (n := 4) (m := 3) (j := 3) (Multiplicative.ofAdd (3 : ZMod 6))
    (Multiplicative.ofAdd 2) (by decide) (by decide) (by decide)
  exact MonoidHom.toMulEquiv fwd (mulZModHom (a * b⁻¹) h6)
    (presented_twoGen_comp_id
      (by rw [cor1_9_iiHom_of_zero, show (3 : ZMod 6) = ((3 : ℕ) : ZMod 6) from rfl,
            ← mulZMod_ofAdd_one_pow_nat 6 3, map_pow, mulZModHom_ofAdd_one, hcomm.mul_pow,
            pow_succ a 2, ha2, one_mul, inv_pow, hb3, inv_one, mul_one])
      (by rw [cor1_9_iiHom_of_one, show (2 : ZMod 6) = ((2 : ℕ) : ZMod 6) from rfl,
            ← mulZMod_ofAdd_one_pow_nat 6 2, map_pow, mulZModHom_ofAdd_one, hcomm.mul_pow, ha2,
            one_mul, inv_pow, inv_eq_iff_mul_eq_one.mpr (by rw [← pow_succ, hb3])]))
    (mulZMod_hom_ext (by rw [MonoidHom.comp_apply, MonoidHom.id_apply, mulZModHom_ofAdd_one,
      map_mul, map_inv, cor1_9_iiHom_of_zero, cor1_9_iiHom_of_one]; decide))

/-- `Nat.card (Cor1_9_iiGroup 4 3 3) = 6` (whereas $m n = 12$). -/
theorem natCard_cor1_9_ii_4_3_3 : Nat.card (Cor1_9_iiGroup 4 3 3) = 6 := by
  rw [Nat.card_congr cor1_9_ii_4_3_3MulEquiv.toEquiv, Nat.card_congr Multiplicative.toAdd,
    Nat.card_zmod]

/-- Counterexample $(6, 3, 5)$: $j = n - 1$ and `Cor1_9_iiGroup 6 3 5` is square commutative,
yet $n = 6 \neq 4$. -/
theorem isSquareCommutative_cor1_9_ii_6_3_5 : IsSquareCommutative (Cor1_9_iiGroup 6 3 5) :=
  have ha5 : (PresentedGroup.of 0 : Cor1_9_iiGroup 6 3 5) = (PresentedGroup.of 0) ^ 5 := by
    have h := cor1_9_ii_a_eq_pow 6 3 5
    rwa [show (5 ^ 3 : ℕ) = 6 * 20 + 5 by rfl, pow_add, pow_mul, cor1_9_ii_a_pow 6 3 5,
      one_pow, one_mul] at h
  @isSquareCommutative_of_isMulCommutative _ _
    (isMulComm_twoGen (presented_twoGen_closure _) (by rw [cor1_9_ii_rel 6 3 5, ← ha5]))

/-- Literal Corollary 1.9(ii) cardinality $|G| = mn$ fails even under $\gcd(n, j) = 1$. -/
theorem not_cor1_9_ii_card_literal : ¬ (∀ n m j : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ j → j < n →
    Nat.Coprime n j → Nat.card (Cor1_9_iiGroup n m j) = m * n) := fun h ↦ by
  have := h 5 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [natCard_cor1_9_ii_5_2_2] at this; omega

/-- Literal Corollary 1.9(ii) square-commutativity fails even under $\gcd(n, j) = 1$. -/
theorem not_cor1_9_ii_sqComm_literal : ¬ (∀ n m j : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ j → j < n →
    Nat.Coprime n j → IsSquareCommutative (Cor1_9_iiGroup n m j) →
      Odd j ∧ n = 2 * (j - 1)) := fun h ↦ by
  have := h 5 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    isSquareCommutative_cor1_9_ii_5_2_2; omega

/-- Literal Corollary 1.9(ii) "$j = n - 1 \implies n = 4$" fails without $n \mid j^m - 1$. -/
theorem not_cor1_9_ii_j_eq_n_sub_one_literal : ¬ (∀ n m j : ℕ, 2 ≤ n → 2 ≤ m → 2 ≤ j → j < n →
    Nat.Coprime n j → IsSquareCommutative (Cor1_9_iiGroup n m j) →
      j = n - 1 → n = 4) := fun h ↦ by
  have := h 6 3 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    isSquareCommutative_cor1_9_ii_6_3_5 rfl; omega

private lemma coprime_of_dvd_pow_sub_one {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hdvd : n ∣ j ^ m - 1) : Nat.Coprime j n :=
  Nat.coprime_of_dvd fun p hp hpj hpn ↦ hp.not_dvd_one <| by
    have h1 := Nat.dvd_sub (dvd_trans hpj (dvd_pow_self j (Nat.ne_of_gt hm))) (dvd_trans hpn hdvd)
    rwa [Nat.sub_sub_self (Nat.one_le_pow m j hj)] at h1

/-- Scaling unit $j \in (\mathbb{Z}/n\mathbb{Z})^\times$ induced by $n \mid j^m - 1$. -/
def cor1_9_iiUnit {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hdvd : n ∣ j ^ m - 1) : (ZMod n)ˣ :=
  ZMod.unitOfCoprime j (coprime_of_dvd_pow_sub_one hm hj hdvd)

/-- Underlying `ZMod n` value of `cor1_9_iiUnit`. -/
@[simp] theorem val_cor1_9_iiUnit {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hdvd : n ∣ j ^ m - 1) :
    ((cor1_9_iiUnit hm hj hdvd : (ZMod n)ˣ) : ZMod n) = j := ZMod.coe_unitOfCoprime j _

/-- Order-$m$ relation $u^m = 1$ for `cor1_9_iiUnit` when $n \mid j^m - 1$. -/
theorem cor1_9_iiUnit_pow {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hdvd : n ∣ j ^ m - 1) :
    (cor1_9_iiUnit hm hj hdvd) ^ m = 1 := by
  ext; rw [Units.val_pow_eq_pow_val, val_cor1_9_iiUnit, Units.val_one]
  have h0 : ((j ^ m - 1 : ℕ) : ZMod n) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rwa [Nat.cast_sub (Nat.one_le_pow m j hj), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0

/-- **Corollary 1.9(ii) (repaired split-metacyclic isomorphism)**: under $m, j \ge 1$ and
$n \mid j^m - 1$, `Cor1_9_iiGroup n m j ≃* SplitMetacyclicGroup n m u hu`. -/
def cor1_9_iiMulEquiv {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hdvd : n ∣ j ^ m - 1) :
    Cor1_9_iiGroup n m j ≃*
      SplitMetacyclicGroup n m (cor1_9_iiUnit hm hj hdvd) (cor1_9_iiUnit_pow hm hj hdvd) :=
  let _ : NeZero m := ⟨by omega⟩
  let u := cor1_9_iiUnit hm hj hdvd; let hu := cor1_9_iiUnit_pow hm hj hdvd
  let f : Cor1_9_iiGroup n m j →* SplitMetacyclicGroup n m u hu :=
    cor1_9_iiHom (SplitMetacyclicGroup.a n m u hu) (SplitMetacyclicGroup.s n m u hu)⁻¹
      (by rw [SplitMetacyclicGroup.a_def, ← map_pow, mulZMod_ofAdd_one_pow, map_one])
      (by rw [inv_pow, SplitMetacyclicGroup.s_def, ← map_pow, mulZMod_ofAdd_one_pow, map_one,
            inv_one])
      (by have hc := SplitMetacyclicGroup.conj_s_inl n m u hu 1; dsimp only [u] at hc ⊢
          rw [← SplitMetacyclicGroup.a_def, val_cor1_9_iiUnit, mul_one,
            ← mulZMod_ofAdd_one_pow_nat n j, map_pow, ← SplitMetacyclicGroup.a_def] at hc
          rw [← hc]; group)
  let fL := mulZModHom (PresentedGroup.of 0 : Cor1_9_iiGroup n m j) (cor1_9_ii_a_pow n m j)
  let fR := mulZModHom (PresentedGroup.of 1 : Cor1_9_iiGroup n m j)⁻¹
    (by rw [inv_pow, cor1_9_ii_b_pow, inv_one])
  let g : SplitMetacyclicGroup n m u hu →* Cor1_9_iiGroup n m j :=
    SemidirectProduct.lift fL fR (semidirect_conj_cond (u := u) (hu := hu) fL fR (by
      dsimp only [u]
      rw [SplitMetacyclicGroup.action_ofAdd_one, val_cor1_9_iiUnit, mul_one,
        ← mulZMod_ofAdd_one_pow_nat n j, map_pow, mulZModHom_ofAdd_one, mulZModHom_ofAdd_one,
        inv_inv, mul_assoc (PresentedGroup.of 1)⁻¹, cor1_9_ii_rel n m j, inv_mul_cancel_left]))
  MonoidHom.toMulEquiv f g
    (presented_twoGen_comp_id
      (by dsimp only [f, g]; rw [cor1_9_iiHom_of_zero, SplitMetacyclicGroup.a_def,
            SemidirectProduct.lift_inl, mulZModHom_ofAdd_one])
      (by dsimp only [f, g]; rw [cor1_9_iiHom_of_one, map_inv, SplitMetacyclicGroup.s_def,
            SemidirectProduct.lift_inr, mulZModHom_ofAdd_one, inv_inv]))
    (SemidirectProduct.hom_ext
      (mulZMod_hom_ext <| by
        dsimp only [f, g]; simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [SemidirectProduct.lift_inl, mulZModHom_ofAdd_one, cor1_9_iiHom_of_zero,
          SplitMetacyclicGroup.a_def])
      (mulZMod_hom_ext <| by
        dsimp only [f, g]; simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        rw [SemidirectProduct.lift_inr, mulZModHom_ofAdd_one, map_inv, cor1_9_iiHom_of_one,
          inv_inv, SplitMetacyclicGroup.s_def]))

/-- Image of the first generator under `cor1_9_iiMulEquiv`. -/
@[simp] theorem cor1_9_iiMulEquiv_of_zero {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hdvd : n ∣ j ^ m - 1) : cor1_9_iiMulEquiv hm hj hdvd (PresentedGroup.of 0) =
      SplitMetacyclicGroup.a n m (cor1_9_iiUnit hm hj hdvd) (cor1_9_iiUnit_pow hm hj hdvd) := by
  dsimp only [cor1_9_iiMulEquiv]; rw [MonoidHom.toMulEquiv_apply, cor1_9_iiHom_of_zero]

/-- Image of the second generator under `cor1_9_iiMulEquiv`. -/
@[simp] theorem cor1_9_iiMulEquiv_of_one {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hdvd : n ∣ j ^ m - 1) : cor1_9_iiMulEquiv hm hj hdvd (PresentedGroup.of 1) =
      (SplitMetacyclicGroup.s n m
        (cor1_9_iiUnit hm hj hdvd) (cor1_9_iiUnit_pow hm hj hdvd))⁻¹ := by
  dsimp only [cor1_9_iiMulEquiv]; rw [MonoidHom.toMulEquiv_apply, cor1_9_iiHom_of_one]

/-- **Corollary 1.9(ii) (repaired cardinality)**: $|G| = m n$ under $n \mid j^m - 1$. -/
theorem natCard_cor1_9_ii {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hdvd : n ∣ j ^ m - 1) :
    Nat.card (Cor1_9_iiGroup n m j) = m * n := by
  rw [Nat.card_congr (cor1_9_iiMulEquiv hm hj hdvd).toEquiv, SplitMetacyclicGroup.nat_card,
    mul_comm]

/-- **Corollary 1.9(ii) (normal form)**: every $g \in G$ equals $b^i a^k$ ($i < m, k < n$). -/
theorem cor1_9_ii_eq_b_pow_mul_a_pow {n m j : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hj : 1 ≤ j)
    (hdvd : n ∣ j ^ m - 1) (g : Cor1_9_iiGroup n m j) :
    ∃ i : Fin m, ∃ k : Fin n,
      g = (PresentedGroup.of 1) ^ (i : ℕ) * (PresentedGroup.of 0) ^ (k : ℕ) := by
  have : NeZero n := ⟨by omega⟩; have : NeZero m := ⟨by omega⟩
  let u := cor1_9_iiUnit hm hj hdvd; let hu := cor1_9_iiUnit_pow hm hj hdvd
  let h := cor1_9_iiMulEquiv hm hj hdvd g
  let l' := SplitMetacyclicGroup.action n m u hu h.right⁻¹ h.left
  refine ⟨⟨(-h.right.toAdd).val, ZMod.val_lt _⟩, ⟨l'.toAdd.val, ZMod.val_lt _⟩,
    (cor1_9_iiMulEquiv hm hj hdvd).injective ?_⟩
  rw [map_mul, map_pow, map_pow, cor1_9_iiMulEquiv_of_one, cor1_9_iiMulEquiv_of_zero]
  have hr : (SplitMetacyclicGroup.s n m u hu)⁻¹ ^ (-h.right.toAdd).val =
      SemidirectProduct.inr h.right := by
    rw [SplitMetacyclicGroup.s_def, inv_pow, ← map_pow, mulZMod_ofAdd_one_pow_nat,
      ZMod.natCast_zmod_val, ← map_inv]; simp
  have hl : (SplitMetacyclicGroup.a n m u hu) ^ l'.toAdd.val = SemidirectProduct.inl l' := by
    rw [SplitMetacyclicGroup.a_def, ← map_pow, mulZMod_ofAdd_one_pow_nat,
      ZMod.natCast_zmod_val]; rfl
  rw [hr, hl]
  have hconj : SemidirectProduct.inr (φ := SplitMetacyclicGroup.action n m u hu) h.right *
      SemidirectProduct.inl l' * (SemidirectProduct.inr h.right)⁻¹ =
      SemidirectProduct.inl h.left := by
    rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut]; congr 1; dsimp only [l']
    change (SplitMetacyclicGroup.action n m u hu h.right *
      SplitMetacyclicGroup.action n m u hu h.right⁻¹) h.left = h.left
    rw [← map_mul, mul_inv_cancel, map_one, MulAut.one_apply]
  conv_lhs => change h; rw [← SemidirectProduct.inl_left_mul_inr_right h, ← hconj]
  group

/-- Under $m, j \ge 1$ and $n \mid j^m - 1$, `PresentedGroup.of 0` has exact order $n$. -/
theorem orderOf_cor1_9_ii {n m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) (hdvd : n ∣ j ^ m - 1) :
    orderOf (PresentedGroup.of 0 : Cor1_9_iiGroup n m j) = n := by
  rw [← orderOf_injective (cor1_9_iiMulEquiv hm hj hdvd).toMonoidHom
    (cor1_9_iiMulEquiv hm hj hdvd).injective,
    show (cor1_9_iiMulEquiv hm hj hdvd).toMonoidHom (PresentedGroup.of 0) = _ from
      cor1_9_iiMulEquiv_of_zero hm hj hdvd,
    SplitMetacyclicGroup.a_def, orderOf_injective _ SemidirectProduct.inl_injective]
  exact ZMod.addOrderOf_one n

/-- **Corollary 1.9(ii) (repaired classification)**: under $m \ge 1$, $2 \le j < n$, and
$n \mid j^m - 1$, `Cor1_9_iiGroup n m j` is square commutative iff $j$ is odd and
$n = 2(j - 1)$. -/
theorem isSquareCommutative_cor1_9_ii_iff {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 ≤ j) (hjn : j < n)
    (hdvd : n ∣ j ^ m - 1) :
    IsSquareCommutative (Cor1_9_iiGroup n m j) ↔ Odd j ∧ n = 2 * (j - 1) := by
  have hrel : (PresentedGroup.of 0 : Cor1_9_iiGroup n m j) * PresentedGroup.of 1 =
      PresentedGroup.of 1 * (PresentedGroup.of 0) ^ (j : ℤ) := by
    simpa only [zpow_natCast] using cor1_9_ii_rel n m j
  refine ⟨sqComm_of_twoGen_orderOf_rel (presented_twoGen_closure _) hrel
      (orderOf_cor1_9_ii hm (by omega) hdvd) hj hjn, fun ⟨hodd, heq⟩ ↦ ?_⟩
  rw [isSquareCommutative_iff_of_mul_eq_mul_zpow_odd (presented_twoGen_closure _) hrel
    ((Int.odd_natCast j).mpr hodd), show 2 * ((j : ℤ) - 1) = ((n : ℕ) : ℤ) by omega,
    zpow_natCast]; exact cor1_9_ii_a_pow n m j

/-- **Corollary 1.9(ii) ($j = n - 1$ consequence)**: under $m \ge 1$, $2 \le j < n$, and
$n \mid j^m - 1$, if `Cor1_9_iiGroup n m j` is square commutative and $j = n - 1$,
then $n = 4$. -/
theorem cor1_9_ii_eq_four_of_j_eq_sub_one {n m j : ℕ} (hm : 1 ≤ m) (hj : 2 ≤ j) (hjn : j < n)
    (hdvd : n ∣ j ^ m - 1) (hsc : IsSquareCommutative (Cor1_9_iiGroup n m j)) (hsub : j = n - 1) :
    n = 4 := by
  have := ((isSquareCommutative_cor1_9_ii_iff hm hj hjn hdvd).mp hsc).2; omega

/-- For $j = 1$, `Cor1_9_iiGroup n m 1` is abelian and hence square commutative for all $n, m$. -/
theorem isSquareCommutative_cor1_9_ii_one (n m : ℕ) :
    IsSquareCommutative (Cor1_9_iiGroup n m 1) :=
  @isSquareCommutative_of_isMulCommutative _ _ (isMulComm_twoGen (presented_twoGen_closure _)
    (by simpa only [pow_one] using cor1_9_ii_rel n m 1))

/-- **Corollary 1.9(ii) ($m = 2$, $j = n - 1$ dihedral isomorphism)**: for $n \ge 1$,
`Cor1_9_iiGroup n 2 (n - 1) ≃* DihedralGroup n`. -/
def cor1_9_iiDihedralMulEquiv (n : ℕ) (hn : 1 ≤ n) :
    Cor1_9_iiGroup n 2 (n - 1) ≃* DihedralGroup n := by
  have : NeZero n := ⟨by omega⟩; have ha := cor1_9_ii_a_pow n 2 (n - 1)
  let a : Cor1_9_iiGroup n 2 (n - 1) := PresentedGroup.of 0
  let b : Cor1_9_iiGroup n 2 (n - 1) := PresentedGroup.of 1
  have hb2 : b * b = 1 := by rw [← sq]; exact cor1_9_ii_b_pow n 2 (n - 1)
  have hba2 : (b * a) * (b * a) = 1 := by
    rw [mul_assoc b a, ← mul_assoc a b a, cor1_9_ii_rel n 2 (n - 1), mul_assoc b, ← mul_assoc b b,
      hb2, one_mul, ← pow_succ, Nat.sub_add_cancel hn, ha]
  have hprod : b * (b * a) = a := by rw [← mul_assoc, hb2, one_mul]
  let f := cor1_9_iiHom (n := n) (m := 2) (j := n - 1) (DihedralGroup.r 1) (DihedralGroup.sr 0)
    (by rw [DihedralGroup.r_one_pow, ZMod.natCast_self]; rfl) (by simp [sq]) (by
      rw [DihedralGroup.r_one_pow, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, zero_sub,
        zero_add, Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one])
  let g := TauCeti.dihedralHom hb2 hba2 (by rw [hprod]; exact ha)
  exact MonoidHom.toMulEquiv f g
    (presented_twoGen_comp_id
      (by dsimp only [f, g]; rw [cor1_9_iiHom_of_zero, TauCeti.dihedralHom_r, hprod]
          rcases eq_or_ne n 1 with rfl | hne
          · rw [pow_one] at ha; dsimp only [a]; rw [ha, one_zpow]
          · have : Fact (1 < n) := ⟨by omega⟩; simp [a, ZMod.cast_eq_val, ZMod.val_one])
      (by dsimp only [f, g]
          rw [cor1_9_iiHom_of_one, TauCeti.dihedralHom_sr, ZMod.cast_zero, zpow_zero, mul_one]))
    (dihedral_comp_id
      (by dsimp only [f, g]; rw [TauCeti.dihedralHom_r, hprod, map_zpow, cor1_9_iiHom_of_zero,
            DihedralGroup.r_one_zpow, ZMod.intCast_zmod_cast])
      (by dsimp only [f, g]; rw [TauCeti.dihedralHom_sr, ZMod.cast_zero, zpow_zero, mul_one,
            cor1_9_iiHom_of_one]))

/-- Cardinality of `Cor1_9_iiGroup n 2 (n - 1)`: $|G| = 2n$. -/
theorem natCard_cor1_9_ii_dihedral (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Cor1_9_iiGroup n 2 (n - 1)) = 2 * n := by
  rw [Nat.card_congr (cor1_9_iiDihedralMulEquiv n hn).toEquiv, DihedralGroup.nat_card]

/-- Classification of square commutative `Cor1_9_iiGroup n 2 (n - 1)` ($n \ge 1$). -/
theorem isSquareCommutative_cor1_9_ii_dihedral_iff (n : ℕ) (hn : 1 ≤ n) :
    IsSquareCommutative (Cor1_9_iiGroup n 2 (n - 1)) ↔ n = 1 ∨ n = 2 ∨ n = 4 :=
  (isSquareCommutative_congr (cor1_9_iiDihedralMulEquiv n hn)).trans
    (isSquareCommutative_dihedralGroup_iff n)

/-- For $n \ge 3$, `Cor1_9_iiGroup n 2 (n - 1)` is square commutative iff $n = 4$. -/
theorem isSquareCommutative_cor1_9_ii_dihedral_iff_of_three_le (n : ℕ) (hn : 3 ≤ n) :
    IsSquareCommutative (Cor1_9_iiGroup n 2 (n - 1)) ↔ n = 4 := by
  rw [isSquareCommutative_cor1_9_ii_dihedral_iff n (by omega)]; omega

/-- Relators $\{a^4, b^2, aba b^{-1}\}$ for $\langle a, b \mid a^4 = b^2 = 1, aba = b \rangle$. -/
def cor1_9_iiD8Relators : Set (FreeGroup (Fin 2)) :=
  { (FreeGroup.of 0) ^ 4, (FreeGroup.of 1) ^ 2,
    FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ }

/-- Definitional characterization of `cor1_9_iiD8Relators`. -/
theorem cor1_9_iiD8Relators_def : cor1_9_iiD8Relators = { (FreeGroup.of 0) ^ 4,
    (FreeGroup.of 1) ^ 2, FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 *
      (FreeGroup.of 1)⁻¹ } := by simp only [cor1_9_iiD8Relators]

/-- Presented group $\langle a, b \mid a^4 = b^2 = 1, aba = b \rangle$ of Corollary 1.9(ii). -/
abbrev Cor1_9_iiD8Group : Type := PresentedGroup cor1_9_iiD8Relators

/-- Isomorphism identifying `Cor1_9_iiD8Group` with `Cor1_9_iiGroup 4 2 3`. -/
def cor1_9_iiD8MulEquiv_cor1_9_ii : Cor1_9_iiD8Group ≃* Cor1_9_iiGroup 4 2 3 := by
  let a1 : Cor1_9_iiD8Group := PresentedGroup.of 0
  have ha1 : a1 ^ 4 = 1 := presented_pow_eq_one 0 4 (by simp [cor1_9_iiD8Relators_def])
  have haba1 : a1 * PresentedGroup.of 1 * a1 = PresentedGroup.of 1 :=
    eq_of_mul_inv_eq_one (PresentedGroup.one_of_mem (by simp [cor1_9_iiD8Relators_def]))
  let f : Cor1_9_iiD8Group →* Cor1_9_iiGroup 4 2 3 :=
    PresentedGroup.toGroup (f := twoGenFun (PresentedGroup.of 0) (PresentedGroup.of 1))
      fun r hr ↦ by
        simp only [cor1_9_iiD8Relators_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl | rfl
        · simpa only [map_pow, FreeGroup.lift_apply_of, twoGenFun] using cor1_9_ii_a_pow 4 2 3
        · simpa only [map_pow, FreeGroup.lift_apply_of, twoGenFun] using cor1_9_ii_b_pow 4 2 3
        · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, twoGenFun]
          rw [cor1_9_ii_rel 4 2 3, mul_assoc (PresentedGroup.of 1),
            mul_assoc (PresentedGroup.of 1), ← pow_succ, cor1_9_ii_a_pow 4 2 3, one_mul,
            mul_inv_cancel]
  let g := cor1_9_iiHom (n := 4) (m := 2) (j := 3) a1 (PresentedGroup.of 1) ha1
    (presented_pow_eq_one 1 2 (by simp [cor1_9_iiD8Relators_def]))
    (by conv_rhs => rw [← haba1]; simp only [mul_assoc]; rw [← pow_succ', ha1, mul_one])
  exact MonoidHom.toMulEquiv f g
    (presented_twoGen_comp_id
      (by dsimp only [f, g]; rw [PresentedGroup.toGroup.of _ (x := 0)]; dsimp only [twoGenFun]
          rw [cor1_9_iiHom_of_zero])
      (by dsimp only [f, g]; rw [PresentedGroup.toGroup.of _ (x := 1)]; dsimp only [twoGenFun]
          rw [cor1_9_iiHom_of_one]))
    (presented_twoGen_comp_id
      (by dsimp only [f, g]; rw [cor1_9_iiHom_of_zero, PresentedGroup.toGroup.of _ (x := 0)]; rfl)
      (by dsimp only [f, g]; rw [cor1_9_iiHom_of_one, PresentedGroup.toGroup.of _ (x := 1)]; rfl))

/-- Final isomorphism of Corollary 1.9(ii):
$\langle a, b \mid a^4 = b^2 = 1, aba = b \rangle \simeq
\langle a, b \mid a^2 = b^2 = 1, (ab)^2 = (ba)^2 \rangle$. -/
def cor1_9_iiD8MulEquiv_universalD8 : Cor1_9_iiD8Group ≃* UniversalD8Group :=
  cor1_9_iiD8MulEquiv_cor1_9_ii.trans
    ((cor1_9_iiDihedralMulEquiv 4 (by decide)).trans universalD8_mulEquiv_dihedralFour.symm)

/-- Non-dihedral square-commutative $m = 2$ group `Cor1_9_iiGroup 8 2 5` has cardinality $16$. -/
theorem natCard_cor1_9_ii_8_2_5 : Nat.card (Cor1_9_iiGroup 8 2 5) = 16 :=
  natCard_cor1_9_ii (by decide) (by decide) (by decide)

/-- `Cor1_9_iiGroup 8 2 5` is square commutative ($8 \mid 5^2 - 1$, $5$ odd, $8 = 2(5 - 1)$). -/
theorem isSquareCommutative_cor1_9_ii_8_2_5 : IsSquareCommutative (Cor1_9_iiGroup 8 2 5) :=
  (isSquareCommutative_cor1_9_ii_iff (n := 8) (m := 2) (j := 5)
    (by decide) (by decide) (by decide) (by decide)).mpr ⟨by decide, rfl⟩

/-- `Cor1_9_iiGroup 8 2 5` (with $m = 2$) is not isomorphic to any `DihedralGroup k`. -/
theorem not_mulEquiv_dihedral_cor1_9_ii_8_2_5 (k : ℕ) :
    IsEmpty (Cor1_9_iiGroup 8 2 5 ≃* DihedralGroup k) := ⟨fun e ↦ by
  have hk := (isSquareCommutative_dihedralGroup_iff k).mp
    ((isSquareCommutative_congr e).mp isSquareCommutative_cor1_9_ii_8_2_5)
  have hcard : 16 = 2 * k := by
    rw [← natCard_cor1_9_ii_8_2_5, Nat.card_congr e.toEquiv, DihedralGroup.nat_card]
  omega⟩

/-! ### Corollary 1.9(iii) (`\label{1.9}`): Counterexamples and Sharp Repair -/

/-- Sound sufficiency direction of Corollary 1.9(iii): $G = \langle a, b \rangle$ with
$b^2 = 1$, $(ab)^2 = (ba)^2$, and $a^p b = b a^q$ for $p = q = \pm 2$ is square commutative. -/
theorem isSquareCommutative_of_sq_comm_of_sq_eq_one {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) {p q : ℤ}
    (hrel : a ^ p * b = b * a ^ q) (hb2 : b ^ 2 = 1) (hab2 : (a * b) ^ 2 = (b * a) ^ 2)
    (hpq : (p = 2 ∧ q = 2) ∨ (p = -2 ∧ q = -2)) : IsSquareCommutative G := by
  have ha2b : a ^ 2 * b = b * a ^ 2 := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [zpow_ofNat] using hrel
    · have h2 : a ^ (2 : ℤ) * b = b * a ^ (2 : ℤ) :=
        calc a ^ (2 : ℤ) * b = a ^ (2 : ℤ) * (b * a ^ (-2 : ℤ)) * a ^ (2 : ℤ) := by group
          _ = b * a ^ (2 : ℤ) := by rw [← hrel]; group
      simpa only [zpow_ofNat] using h2
  exact (isSquareCommutative_twoGen_iff_of_sq_eq_one hgen hb2).mpr ⟨hab2, ha2b⟩

/-- Non-abelian counterexample to literal Corollary 1.9(iii): `DihedralGroup 4` ($p = q = 4$). -/
theorem dihedralFour_cor1_9_iii_witness :
    let a : DihedralGroup 4 := DihedralGroup.r 1
    let b : DihedralGroup 4 := DihedralGroup.sr 0
    Subgroup.closure ({a, b} : Set (DihedralGroup 4)) = ⊤ ∧
      a ^ (4 : ℤ) * b = b * a ^ (4 : ℤ) ∧ b ^ 2 = 1 ∧
      IsSquareCommutative (DihedralGroup 4) := by
  intro a b; refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, by decide, by decide,
    (isSquareCommutative_dihedralGroup_iff 4).mpr (by decide)⟩
  have ha : a ∈ Subgroup.closure ({a, b} : Set _) := Subgroup.subset_closure (Or.inl rfl)
  have hb : b ∈ Subgroup.closure ({a, b} : Set _) := Subgroup.subset_closure (Or.inr rfl)
  rcases x with i | i
  · simpa [a, DihedralGroup.r_one_pow] using pow_mem ha i.val
  · simpa [a, b, DihedralGroup.r_one_pow] using mul_mem hb (pow_mem ha i.val)

/-- Infinite-order-$a$ abelian counterexample: `Multiplicative (ℤ × ZMod 2)` ($p = q = 3$). -/
theorem intProdZMod2_cor1_9_iii_witness :
    let a : Multiplicative (ℤ × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let b : Multiplicative (ℤ × ZMod 2) := Multiplicative.ofAdd (0, 1)
    Subgroup.closure ({a, b} : Set (Multiplicative (ℤ × ZMod 2))) = ⊤ ∧
      ¬ IsOfFinOrder a ∧ a ^ (3 : ℤ) * b = b * a ^ (3 : ℤ) ∧ b ^ 2 = 1 ∧
      IsSquareCommutative (Multiplicative (ℤ × ZMod 2)) := by
  intro a b; refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, fun h ↦ ?_, mul_comm _ _,
    Multiplicative.toAdd.injective (by
      simp only [b, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat, toAdd_one]; decide),
    isSquareCommutative_of_isMulCommutative⟩
  · rw [show x = a ^ x.toAdd.1 * b ^ x.toAdd.2.val from
      Multiplicative.toAdd.injective (by simp [a, b, nsmul_eq_mul])]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
      (pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)
  · obtain ⟨n, _, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp h
    have h1 := congrArg (fun x : Multiplicative (ℤ × ZMod 2) ↦ x.toAdd.1) hp
    simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_zero, a] at h1
    change (n : ℤ) * 1 = 0 at h1; omega

/-- Distinct-$(p, q)$ counterexample: `Multiplicative (ZMod 3 × ZMod 2)` ($p = 2, q = 5$). -/
theorem zmod3ProdZMod2_cor1_9_iii_witness :
    let a : Multiplicative (ZMod 3 × ZMod 2) := Multiplicative.ofAdd (1, 0)
    let b : Multiplicative (ZMod 3 × ZMod 2) := Multiplicative.ofAdd (0, 1)
    Subgroup.closure ({a, b} : Set (Multiplicative (ZMod 3 × ZMod 2))) = ⊤ ∧
      a ^ (2 : ℤ) * b = b * a ^ (5 : ℤ) ∧ b ^ 2 = 1 ∧
      IsSquareCommutative (Multiplicative (ZMod 3 × ZMod 2)) := by
  intro a b; refine ⟨eq_top_iff.mpr fun x _ ↦ ?_, by decide, by decide,
    isSquareCommutative_of_isMulCommutative⟩
  rw [show x = a ^ x.toAdd.1.val * b ^ x.toAdd.2.val from
    Multiplicative.toAdd.injective (by simp [a, b, nsmul_eq_mul])]
  exact mul_mem (pow_mem (Subgroup.subset_closure (Or.inl rfl)) _)
    (pow_mem (Subgroup.subset_closure (Or.inr rfl)) _)

/-- Literal Corollary 1.9(iii) fails even when $G$ is non-abelian (`DihedralGroup 4`). -/
theorem not_cor1_9_iii_literal_nonabelian : ¬ (∀ (G : Type) [Group G] (a b : G) (p q : ℤ),
    ¬ IsMulCommutative G → Subgroup.closure ({a, b} : Set G) = ⊤ → a ^ p * b = b * a ^ q →
    b ^ 2 = 1 → 2 ≤ p.natAbs → 2 ≤ q.natAbs → (IsSquareCommutative G ↔
      (a * b) ^ 2 = (b * a) ^ 2 ∧ ((p = 2 ∧ q = 2) ∨ (p = -2 ∧ q = -2)))) := fun h ↦ by
  obtain ⟨hgen, hrel, hb2, hsc⟩ := dihedralFour_cor1_9_iii_witness
  have := (h _ (DihedralGroup.r 1) (DihedralGroup.sr 0) 4 4
    (DihedralGroup.not_commutative (by decide) (by decide))
    hgen hrel hb2 (by decide) (by decide)).mp hsc; omega

/-- Literal Corollary 1.9(iii) fails. -/
theorem not_cor1_9_iii_literal : ¬ (∀ (G : Type) [Group G] (a b : G) (p q : ℤ),
    Subgroup.closure ({a, b} : Set G) = ⊤ → a ^ p * b = b * a ^ q → b ^ 2 = 1 →
    2 ≤ p.natAbs → 2 ≤ q.natAbs → (IsSquareCommutative G ↔
      (a * b) ^ 2 = (b * a) ^ 2 ∧ ((p = 2 ∧ q = 2) ∨ (p = -2 ∧ q = -2)))) :=
  fun h ↦ not_cor1_9_iii_literal_nonabelian fun G _ a b p q _ ↦ h G a b p q

/-- Literal Corollary 1.9(iii) fails even when $a$ has infinite order. -/
theorem not_cor1_9_iii_literal_infinite_order : ¬ (∀ (G : Type) [Group G] (a b : G) (p q : ℤ),
    ¬ IsOfFinOrder a → Subgroup.closure ({a, b} : Set G) = ⊤ → a ^ p * b = b * a ^ q →
    b ^ 2 = 1 → 2 ≤ p.natAbs → 2 ≤ q.natAbs → (IsSquareCommutative G ↔
      (a * b) ^ 2 = (b * a) ^ 2 ∧ ((p = 2 ∧ q = 2) ∨ (p = -2 ∧ q = -2)))) := fun h ↦ by
  obtain ⟨hgen, ha_inf, hrel, hb2, hsc⟩ := intProdZMod2_cor1_9_iii_witness
  have := (h _ (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))
    3 3 ha_inf hgen hrel hb2 (by decide) (by decide)).mp hsc; omega

/-- **Corollary 1.9(iii) (repaired sharp criterion)**: for $G = \langle a, b \rangle$ with
$a^p b = b a^q$ and $b^2 = 1$, $G$ is square commutative iff $(ab)^2 = (ba)^2$,
$a^2 b = b a^2$, and $a^{p - q} = 1$ (if $p$ or $q$ is even) or $a^{2(p - q)} = 1$ (both odd). -/
theorem isSquareCommutative_iff_of_zpow_rel_of_b_sq_eq_one {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) {p q : ℤ}
    (hrel : a ^ p * b = b * a ^ q) (hb2 : b ^ 2 = 1) :
    IsSquareCommutative G ↔
      (a * b) ^ 2 = (b * a) ^ 2 ∧ a ^ 2 * b = b * a ^ 2 ∧
        (if Even p ∨ Even q then a ^ (p - q) = 1 else a ^ (2 * (p - q)) = 1) := by
  refine ⟨fun hG ↦ ?_, fun ⟨hab2, ha2b, _⟩ ↦
      (isSquareCommutative_twoGen_iff_of_sq_eq_one hgen hb2).mpr ⟨hab2, ha2b⟩⟩
  obtain ⟨hab2, ha2b⟩ := (isSquareCommutative_twoGen_iff_of_sq_eq_one hgen hb2).mp hG
  refine ⟨hab2, ha2b, ?_⟩
  split_ifs with hpq
  · exact sqComm_rel_zpow_of_even a b hG hrel hpq
  · push Not at hpq; exact sqComm_rel_zpow_of_odd a b hG hrel hpq

/-- If $G$ is square commutative, $a^p b = b a^q$, and $a$ has infinite order, then $p = q$. -/
theorem eq_of_isSquareCommutative_of_not_isOfFinOrder {G : Type*} [Group G] {a b : G} {p q : ℤ}
    (hG : IsSquareCommutative G) (hrel : a ^ p * b = b * a ^ q) (ha : ¬ IsOfFinOrder a) :
    p = q := by
  have hinj := injective_zpow_iff_not_isOfFinOrder.mpr ha
  by_cases hpq : Even p ∨ Even q
  · exact sub_eq_zero.mp
      (hinj ((sqComm_rel_zpow_of_even a b hG hrel hpq).trans (zpow_zero a).symm))
  · push Not at hpq
    have := hinj ((sqComm_rel_zpow_of_odd a b hG hrel hpq).trans (zpow_zero a).symm)
    omega

/-- Relators $\{a^2 b (b a^2)^{-1}, b^2\}$ for
$\langle a, b \mid a^2 b = b a^2, b^2 = 1 \rangle$. -/
def univA2B_B2_relators : Set (FreeGroup (Fin 2)) :=
  { (FreeGroup.of 0) ^ 2 * FreeGroup.of 1 * (FreeGroup.of 1 * (FreeGroup.of 0) ^ 2)⁻¹,
    (FreeGroup.of 1) ^ 2 }

/-- Definitional characterization of `univA2B_B2_relators`. -/
theorem univA2B_B2_relators_def : univA2B_B2_relators = { (FreeGroup.of 0) ^ 2 * FreeGroup.of 1 *
    (FreeGroup.of 1 * (FreeGroup.of 0) ^ 2)⁻¹, (FreeGroup.of 1) ^ 2 } := by
  simp only [univA2B_B2_relators]

/-- Universal group $\langle a, b \mid a^2 b = b a^2, b^2 = 1 \rangle$. -/
abbrev UnivA2B_B2Group : Type := PresentedGroup univA2B_B2_relators

/-- `UnivA2B_B2Group` is not square commutative, since it surjects onto `Order16Presented`. -/
theorem not_isSquareCommutative_univA2B_B2Group : ¬ IsSquareCommutative UnivA2B_B2Group := by
  let φ : UnivA2B_B2Group →* Order16Presented :=
    PresentedGroup.toGroup (f := twoGenFun (PresentedGroup.of 0) (PresentedGroup.of 1))
      fun r hr ↦ by
        simp only [univA2B_B2_relators_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
        rcases hr with rfl | rfl
        · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, twoGenFun]
          rw [order16Presented_witness_properties.1.symm, mul_inv_cancel]
        · simp only [map_pow, FreeGroup.lift_apply_of, twoGenFun]
          exact order16PresentedMulEquiv.injective <| by
            rw [map_pow, map_one, order16PresentedMulEquiv_of_one, SplitMetacyclicGroup.s_def,
              ← map_pow, mulZMod_ofAdd_one_pow, map_one]
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, ← top_le_iff, ← presented_twoGen_closure, Subgroup.closure_le]
    rintro _ (rfl | rfl) <;> [exact ⟨PresentedGroup.of 0, PresentedGroup.toGroup.of _ (x := 0)⟩;
      exact ⟨PresentedGroup.of 1, PresentedGroup.toGroup.of _ (x := 1)⟩]
  exact fun hsc ↦ not_isSquareCommutative_order16Presented (hsc.of_surjective φ hsurj)

/-! ### Proposition 2.10 (`\label{2.10}`) -/

/-- **Proposition 2.10**: if $G = \langle a, b \rangle$ satisfies $a^2 b = b a^2$, then $G$ is
square commutative iff $G / Z_G$ is abelian. -/
theorem isSquareCommutative_iff_quotient_center_commutative {G : Type*} [Group G] {a b : G}
    (hgen : Subgroup.closure ({a, b} : Set G) = ⊤) (h2 : a ^ 2 * b = b * a ^ 2) :
    IsSquareCommutative G ↔ IsMulCommutative (G ⧸ Subgroup.center G) := by
  refine ⟨fun hG ↦ ⟨⟨fun x y ↦ ?_⟩⟩, fun hcomm ↦ ?_⟩
  · have hinv (q : G ⧸ Subgroup.center G) : q⁻¹ = q := by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; refine inv_eq_iff_mul_eq_one.mpr ?_
      rw [← sq]; exact (QuotientGroup.eq_one_iff _).mpr (hG.sq_mem_center g)
    rw [← hinv (x * y), mul_inv_rev, hinv x, hinv y]
  · obtain ⟨d, hd_mem, hab⟩ : ∃ d ∈ Subgroup.center G, a * b = b * a * d := ⟨(b * a)⁻¹ * (a * b),
      QuotientGroup.eq.mp (hcomm.1.comm (QuotientGroup.mk b) (QuotientGroup.mk a)), by group⟩
    have hd (x : G) : d * x = x * d := (Subgroup.mem_center_iff.mp hd_mem x).symm
    have ha2b' : a ^ 2 * b = b * a ^ 2 * d ^ 2 := by
      rw [sq, mul_assoc, hab, ← mul_assoc a (b * a), ← mul_assoc a b, hab, mul_assoc (b * a) d a,
        hd a, ← mul_assoc (b * a), mul_assoc b a a, ← sq, mul_assoc (b * a ^ 2), ← sq]
    have hd2 : d ^ 2 = 1 := mul_left_cancel (a := b * a ^ 2) (by rw [mul_one, ← ha2b', h2])
    have hab2 : a * b ^ 2 = b ^ 2 * a := by
      rw [sq, ← mul_assoc, hab, mul_assoc, hd b, ← mul_assoc, mul_assoc b a b, hab,
        ← mul_assoc b (b * a) d, ← mul_assoc b b a, ← sq, mul_assoc, ← sq, hd2, mul_one]
    have hab_sq : (a * b) ^ 2 = (b * a) ^ 2 := by
      rw [sq, hab, ← mul_assoc (b * a * d), mul_assoc (b * a) d, hd (b * a), ← mul_assoc (b * a),
        ← sq, mul_assoc, ← sq, hd2, mul_one]
    exact isSquareCommutative_of_twoGen_rels hgen hab2 h2.symm hab_sq

end Papers.arxiv_2410_07645
