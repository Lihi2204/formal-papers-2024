module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Holomorph.Basic
public import PaperLib.GroupTheory.SpecificGroups.Semidihedral
public import PaperLib.RepresentationTheory.CharacterTable.HaradaNumber
public import Papers.arxiv_2408_16242.CentralQuotient

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Papers.arxiv_2408_16242.Dihedral
import TauCeti.Data.ZMod.Two

/-!
# Harada's Number for Semidihedral $2$-Groups (Section 4.4, Proposition 4.6)

This module formalizes Section 4.4, Proposition 4.6 (`\label{propsd}`, lines 1762–1808) of
Toshiyuki Abe, *Harada's conjecture II and Gramian determinants* (`arXiv:2408.16242v1`), for every
semidihedral $2$-group $G = \mathrm{SD}_{2^{k+4}} = \mathrm{SemidihedralGroup}\; k$ ($k \in
\mathbb{N}$, corresponding to $n = k + 4 \ge 4$, order $2^{k+4} = 4q$ with $q = 2^{k+2}$ and
half-index $h = q/2 = 2^{k+1}$), using only standard Lean axioms:

* Classification of conjugacy classes of `SemidihedralGroup k`, order-$2$ center $Z = Z(G) =
  \langle z \rangle$, central quotient $G / Z \simeq* D_{2^{k+2}}$, stabilizer count
  $|I(G : Z)_Z| = 3$, and scaling factor $\kappa_Z(G) = 8$.
* Faithful-character ideal $e_\phi Z(\mathbb{C}[G])$ ($\phi : Z \to^* \mathbb{C}^\times$,
  $\phi \ne 1$): exact multiplication table, center-involution signs, vanishing of non-identity
  traces, diagonal Gramian matrix, $\gamma_\phi(G) = q^{q/2} / 2$, $c_\phi(G) = 2 q^{q/2}$, and
  $\mu_\phi(G) = 1/4$.
* Combination with the prime-order center factorization and the even dihedral formula
  $h(D_{2^{k+2}}) = (2^{k+1})^2$ to establish
  $h(\mathrm{SD}_{2^{k+4}}) = 2^{2(k+2)} = |[G, G]|^2$ and Harada–Chigira divisibility.

## Main declarations

* `Papers.«arxiv-2408.16242».orbitIndexCard_center_semidihedralGroup`:
  $|I(\mathrm{SD}_{2^{k+4}} : Z)_Z| = 3$.
* `Papers.«arxiv-2408.16242».kappa_center_semidihedralGroup`:
  $\kappa_Z(\mathrm{SD}_{2^{k+4}}) = 8$.
* `Papers.«arxiv-2408.16242».gammaPhi_semidihedralGroup`:
  $\gamma_\phi(\mathrm{SD}_{2^{k+4}}) = (2^{k+2})^{2^{k+1}} / 2$.
* `Papers.«arxiv-2408.16242».cPhi_semidihedralGroup`:
  $c_\phi(\mathrm{SD}_{2^{k+4}}) = 2 (2^{k+2})^{2^{k+1}}$.
* `Papers.«arxiv-2408.16242».muPhi_semidihedralGroup`:
  $\mu_\phi(\mathrm{SD}_{2^{k+4}}) = 1/4$.
* `Papers.«arxiv-2408.16242».haradaNumber_semidihedralGroup`:
  **Proposition 4.6 (`\label{propsd}`)**, $h(\mathrm{SD}_{2^{k+4}}) = 2^{2(k+2)}$.
* `Papers.«arxiv-2408.16242».haradaNumber_semidihedralGroup_eq_card_commutator_sq`:
  commutator-order form
  $h(\mathrm{SD}_{2^{k+4}}) = |[\mathrm{SD}_{2^{k+4}}, \mathrm{SD}_{2^{k+4}}]|^2$.
* `Papers.«arxiv-2408.16242».card_commutator_dvd_haradaNumber_semidihedralGroup`:
  Harada–Chigira divisibility for all semidihedral $2$-groups.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`), Section 4.4 (lines 1762–1808):
  * Conjugacy classes, $|I(G:Z)_Z| = 3$, $\kappa_Z(G) = 8$: lines 1773–1786, 1806.
  * Faithful-character algebra, traces, $\gamma_\phi$, $c_\phi$, $\mu_\phi$: lines 1787–1805.
  * Proposition 4.6 (`\label{propsd}`, lines 1769–1771, 1806–1808):
    `haradaNumber_semidihedralGroup`, `haradaNumber_semidihedralGroup_eq_card_commutator_sq`,
    `card_commutator_dvd_haradaNumber_semidihedralGroup`.

## Formalization notes

* Proposition 4.6 (`\label{propsd}`, `arXiv:2408.16242v1`, line 1770) states $n \ge 2$, whereas the
  semidihedral presentation at line 1767 is for $n \ge 4$ (`SemidihedralGroup k` models
  $n = k + 4 \ge 4$). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix

section SemidihedralGroupHarada

/-! ### 1. Group arithmetic, conjugation, and conjugacy classes of `SemidihedralGroup k` -/

private abbrev sdBase (k : ℕ) (i : ZMod (2 ^ (k + 3))) : SemidihedralGroup k :=
  SemidirectProduct.inl (Multiplicative.ofAdd i)

private abbrev sdCoset (k : ℕ) (i : ZMod (2 ^ (k + 3))) : SemidihedralGroup k :=
  ⟨Multiplicative.ofAdd i, Multiplicative.ofAdd 1⟩

private abbrev sdZ (k : ℕ) : SemidihedralGroup k :=
  sdBase k ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2))

private abbrev sdU (k : ℕ) : ZMod (2 ^ (k + 3)) :=
  (SemidihedralGroup.scaleUnit k : ZMod (2 ^ (k + 3)))

private theorem sd_eq_base_or_coset (k : ℕ) (g : SemidihedralGroup k) :
    (∃ i : ZMod (2 ^ (k + 3)), g = sdBase k i) ∨
      (∃ i : ZMod (2 ^ (k + 3)), g = sdCoset k i) := by
  rcases g with ⟨x, y⟩
  rcases y.eq_one_or_eq_ofAdd_one with rfl | rfl
  · left
    exact ⟨Multiplicative.toAdd x, SemidirectProduct.ext (by simp [sdBase]) rfl⟩
  · right
    exact ⟨Multiplicative.toAdd x, SemidirectProduct.ext (by simp) rfl⟩

private theorem sdBase_inj {k : ℕ} {i j : ZMod (2 ^ (k + 3))} :
    sdBase k i = sdBase k j ↔ i = j :=
  ⟨fun h ↦ Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h), congrArg _⟩

private theorem sdCoset_inj {k : ℕ} {i j : ZMod (2 ^ (k + 3))} :
    sdCoset k i = sdCoset k j ↔ i = j :=
  ⟨fun h ↦ Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left h), congrArg _⟩

private theorem sdBase_ne_sdCoset (k : ℕ) (i j : ZMod (2 ^ (k + 3))) :
    sdBase k i ≠ sdCoset k j := by
  intro h
  have hr := congrArg SemidirectProduct.right h
  exact absurd (Multiplicative.ofAdd.injective hr) (by decide)

private theorem sdU_sq (k : ℕ) : sdU k * sdU k = 1 := by
  have h := congrArg Units.val (SemidihedralGroup.scaleUnit_sq k)
  simpa [sdU, sq] using h

private theorem two_mul_q_eq_zero (k : ℕ) :
    (2 : ZMod (2 ^ (k + 3))) * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 := by
  rw [← pow_succ']
  exact_mod_cast ZMod.natCast_self (2 ^ (k + 3))

private theorem sdU_mul_natCast (k n : ℕ) :
    sdU k * (n : ZMod (2 ^ (k + 3))) =
      if Even n then -(n : ZMod (2 ^ (k + 3)))
      else (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - (n : ZMod (2 ^ (k + 3))) := by
  have h2q := two_mul_q_eq_zero k
  rcases Nat.even_or_odd n with hev | hodd
  · simp only [hev, ↓reduceIte]
    obtain ⟨t, rfl⟩ := even_iff_two_dvd.mp hev
    rw [sdU, SemidihedralGroup.val_scaleUnit, Nat.cast_mul, Nat.cast_ofNat]
    calc
      ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1) * (2 * (t : ZMod (2 ^ (k + 3)))) =
          ((2 : ZMod (2 ^ (k + 3))) * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) * (t : ZMod _) -
            (2 * (t : ZMod _)) := by ring
      _ = -(2 * (t : ZMod _)) := by rw [h2q, zero_mul, zero_sub]
  · have hnev : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
    simp only [hnev, ↓reduceIte]
    obtain ⟨t, rfl⟩ := hodd
    rw [sdU, SemidihedralGroup.val_scaleUnit, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    calc
      ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - 1) * (2 * (t : ZMod (2 ^ (k + 3))) + 1) =
          ((2 : ZMod (2 ^ (k + 3))) * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) * (t : ZMod _) +
            (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - (2 * (t : ZMod _) + 1) := by ring
      _ = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - (2 * (t : ZMod _) + 1) := by
        rw [h2q, zero_mul, zero_add]

private theorem isUnit_one_sub_h (k : ℕ) :
    IsUnit (1 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 1)) := by
  have h : IsUnit ((2 : ZMod (2 ^ (k + 3))) ^ (k + 1) - 1) := by
    rw [pow_succ' (2 : ZMod _) k, sub_eq_add_neg]
    exact ZMod.isUnit_two_mul_add isUnit_one.neg
  simpa only [neg_sub] using h.neg

private theorem one_sub_sdU_eq (k : ℕ) :
    1 - sdU k = 2 * (1 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 1)) := by
  rw [sdU, SemidihedralGroup.val_scaleUnit, pow_succ' (2 : ZMod _) (k + 1)]
  ring

private theorem sdBase_zero (k : ℕ) : sdBase k 0 = 1 := by
  rw [sdBase, ofAdd_zero, map_one]

private theorem sdBase_mul_sdBase (k : ℕ) (i j : ZMod (2 ^ (k + 3))) :
    sdBase k i * sdBase k j = sdBase k (i + j) := by
  rw [sdBase, sdBase, ← map_mul, ← ofAdd_add]

private theorem sdBase_mul_sdCoset (k : ℕ) (i j : ZMod (2 ^ (k + 3))) :
    sdBase k i * sdCoset k j = sdCoset k (i + j) := by
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
  · simp [sdBase, sdCoset]
  · simp [sdBase, sdCoset]

private theorem sdCoset_mul_sdBase (k : ℕ) (i j : ZMod (2 ^ (k + 3))) :
    sdCoset k i * sdBase k j = sdCoset k (i + sdU k * j) := by
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
  · simp [sdBase, sdCoset, hcast1, sdU]
  · simp [sdBase, sdCoset]

private theorem sdCoset_mul_sdCoset (k : ℕ) (i j : ZMod (2 ^ (k + 3))) :
    sdCoset k i * sdCoset k j = sdBase k (i + sdU k * j) := by
  have hcast1 : (ZMod.cast (1 : ZMod 2) : ℤ) = 1 := rfl
  refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
  · simp [sdBase, sdCoset, hcast1, sdU]
  · change Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1
    rw [← ofAdd_add]; decide

private theorem sdBase_inv (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    (sdBase k i)⁻¹ = sdBase k (-i) := by
  rw [sdBase, ← map_inv, ← ofAdd_neg]

private theorem sdCoset_inv (k : ℕ) (i : ZMod (2 ^ (k + 3))) :
    (sdCoset k i)⁻¹ = sdCoset k (-(sdU k * i)) := by
  symm
  refine eq_inv_of_mul_eq_one_right ?_
  rw [sdCoset_mul_sdCoset, mul_neg, ← mul_assoc, sdU_sq, one_mul, add_neg_cancel, sdBase_zero]

private theorem sd_isConj_base_iff (k : ℕ) (i j : ZMod (2 ^ (k + 3))) :
    IsConj (sdBase k i) (sdBase k j) ↔ j = i ∨ j = sdU k * i := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    rcases sd_eq_base_or_coset k g with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [sdBase_mul_sdBase, sdBase_inv, sdBase_mul_sdBase, sdBase_inj] at hg
      left; rw [← hg]; ring
    · rw [sdCoset_mul_sdBase, sdCoset_inv, sdCoset_mul_sdCoset, sdBase_inj] at hg
      right
      rw [← hg]
      calc
        a + sdU k * i + sdU k * -(sdU k * a) =
            a - (sdU k * sdU k) * a + sdU k * i := by ring
        _ = sdU k * i := by rw [sdU_sq]; ring
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · refine ⟨sdCoset k 0, ?_⟩
      rw [sdCoset_mul_sdBase, sdCoset_inv, sdCoset_mul_sdCoset]
      simp

private theorem sd_not_isConj_base_coset (k : ℕ) (i j : ZMod (2 ^ (k + 3))) :
    ¬ IsConj (sdBase k i) (sdCoset k j) := by
  rw [isConj_iff]
  rintro ⟨g, hg⟩
  rcases sd_eq_base_or_coset k g with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [sdBase_mul_sdBase, sdBase_inv, sdBase_mul_sdBase] at hg
    exact sdBase_ne_sdCoset k _ _ hg
  · rw [sdCoset_mul_sdBase, sdCoset_inv, sdCoset_mul_sdCoset] at hg
    exact sdBase_ne_sdCoset k _ _ hg

private theorem sd_isConj_coset_iff (k : ℕ) (i j : ZMod (2 ^ (k + 3))) :
    IsConj (sdCoset k i) (sdCoset k j) ↔ ∃ t : ZMod (2 ^ (k + 3)), j = i + 2 * t := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    rcases sd_eq_base_or_coset k g with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [sdBase_mul_sdCoset, sdBase_inv, sdCoset_mul_sdBase, sdCoset_inj] at hg
      refine ⟨(1 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 1)) * a, ?_⟩
      rw [← hg]
      have h1 : a + i + sdU k * -a = i + (1 - sdU k) * a := by ring
      rw [h1, one_sub_sdU_eq]; ring
    · rw [sdCoset_mul_sdCoset, sdCoset_inv, sdBase_mul_sdCoset, sdCoset_inj] at hg
      refine ⟨(1 - (2 : ZMod (2 ^ (k + 3))) ^ (k + 1)) * (a - i), ?_⟩
      rw [← hg]
      have h1 : a + sdU k * i + -(sdU k * a) = i + (1 - sdU k) * (a - i) := by ring
      rw [h1, one_sub_sdU_eq]; ring
  · rintro ⟨t, rfl⟩
    obtain ⟨w, hw⟩ := isUnit_one_sub_h k
    refine ⟨sdBase k ((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) * t), ?_⟩
    rw [sdBase_mul_sdCoset, sdBase_inv, sdCoset_mul_sdBase, sdCoset_inj]
    have h1 : ((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) : ZMod _) * t + i +
        sdU k * -(((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) : ZMod _) * t) =
        i + (1 - sdU k) * (((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) : ZMod _) * t) := by ring
    rw [h1, one_sub_sdU_eq, ← hw]
    calc
      i + 2 * (w : ZMod (2 ^ (k + 3))) * (((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) : ZMod _) * t) =
          i + 2 * (((w : ZMod (2 ^ (k + 3))) * ((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) : ZMod _)) * t) := by
            ring
      _ = i + 2 * t := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private theorem sdU_mul_ne_self_of_pos_lt_h {k a : ℕ} (ha0 : 0 < a) (hah : a < 2 ^ (k + 1)) :
    sdU k * (a : ZMod (2 ^ (k + 3))) ≠ (a : ZMod (2 ^ (k + 3))) := by
  intro heq
  have h0 : (1 - sdU k) * (a : ZMod (2 ^ (k + 3))) = 0 := by
    rw [sub_mul, one_mul, heq, sub_self]
  rw [one_sub_sdU_eq] at h0
  obtain ⟨w, hw⟩ := isUnit_one_sub_h k
  rw [← hw] at h0
  have h2a : (2 : ZMod (2 ^ (k + 3))) * (a : ZMod (2 ^ (k + 3))) = 0 := by
    have hmul : ((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) : ZMod _) *
        (2 * (w : ZMod (2 ^ (k + 3))) * (a : ZMod (2 ^ (k + 3)))) = 0 := by
      rw [h0, mul_zero]
    calc
      (2 : ZMod (2 ^ (k + 3))) * (a : ZMod (2 ^ (k + 3))) =
          ((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) : ZMod _) * (w : ZMod (2 ^ (k + 3))) *
            (2 * (a : ZMod (2 ^ (k + 3)))) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = ((w⁻¹ : (ZMod (2 ^ (k + 3)))ˣ) : ZMod _) *
            (2 * (w : ZMod (2 ^ (k + 3))) * (a : ZMod (2 ^ (k + 3)))) := by ring
      _ = 0 := hmul
  have hlt : 2 * a < 2 ^ (k + 3) := by
    have hp : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
    omega
  exact zmod_natCast_ne_zero (by omega) hlt (by push_cast; exact h2a)

private theorem card_conjClass_sdBase_of_eq {k : ℕ} {i : ZMod (2 ^ (k + 3))}
    (hi : sdU k * i = i) :
    Nat.card (ConjClasses.mk (sdBase k i)).carrier = 1 := by
  have heq : (ConjClasses.mk (sdBase k i)).carrier = {sdBase k i} := by
    ext g
    simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff]
    rcases sd_eq_base_or_coset k g with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, sd_isConj_base_iff, hi, or_self,
        sdBase_inj]
    · have hne : ConjClasses.mk (sdCoset k j) ≠ ConjClasses.mk (sdBase k i) := by
        rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
        exact sd_not_isConj_base_coset k i j
      exact iff_of_false hne (sdBase_ne_sdCoset k i j).symm
  rw [heq, Nat.card_unique]

private theorem card_conjClass_sdBase_of_ne {k : ℕ} {i : ZMod (2 ^ (k + 3))}
    (hi : sdU k * i ≠ i) :
    Nat.card (ConjClasses.mk (sdBase k i)).carrier = 2 := by
  have heq : (ConjClasses.mk (sdBase k i)).carrier = {sdBase k i, sdBase k (sdU k * i)} := by
    ext g
    simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases sd_eq_base_or_coset k g with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, sd_isConj_base_iff,
        sdBase_inj, sdBase_inj]
    · have hne : ConjClasses.mk (sdCoset k j) ≠ ConjClasses.mk (sdBase k i) := by
        rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
        exact sd_not_isConj_base_coset k i j
      exact iff_of_false hne
        (not_or.mpr ⟨(sdBase_ne_sdCoset k i j).symm, (sdBase_ne_sdCoset k _ j).symm⟩)
  rw [heq]
  have hne : sdBase k i ≠ sdBase k (sdU k * i) := fun h ↦ hi (sdBase_inj.mp h).symm
  classical
  let e : ({sdBase k i, sdBase k (sdU k * i)} : Set (SemidihedralGroup k)) ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = sdBase k i)
      invFun := fun b ↦
        if b then ⟨sdBase k i, Or.inl rfl⟩ else ⟨sdBase k (sdU k * i), Or.inr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        rcases hx with rfl | rfl
        · simp only [decide_true, ↓reduceIte]
        · simp only [decide_eq_false hne.symm, Bool.false_eq_true, ↓reduceIte])
      right_inv := fun b ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false hne.symm]
        · simp only [↓reduceIte, decide_true] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private theorem classSum_sdBase_of_eq {k : ℕ} {i : ZMod (2 ^ (k + 3))}
    (hi : sdU k * i = i) :
    TauCeti.classSum ℂ (ConjClasses.mk (sdBase k i)) =
      MonoidAlgebra.of ℂ (SemidihedralGroup k) (sdBase k i) := by
  ext g
  rw [TauCeti.classSum_coeff, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rcases sd_eq_base_or_coset k g with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hiff : ConjClasses.mk (sdBase k j) = ConjClasses.mk (sdBase k i) ↔
        sdBase k i = sdBase k j := by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, sd_isConj_base_iff, hi, or_self,
        sdBase_inj, eq_comm]
    simp only [hiff]
  · have hne : ConjClasses.mk (sdCoset k j) ≠ ConjClasses.mk (sdBase k i) := by
      rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
      exact sd_not_isConj_base_coset k i j
    simp only [hne, sdBase_ne_sdCoset k i j, ↓reduceIte]

private theorem classSum_sdBase_of_ne {k : ℕ} {i : ZMod (2 ^ (k + 3))}
    (hi : sdU k * i ≠ i) :
    TauCeti.classSum ℂ (ConjClasses.mk (sdBase k i)) =
      MonoidAlgebra.of ℂ (SemidihedralGroup k) (sdBase k i) +
        MonoidAlgebra.of ℂ (SemidihedralGroup k) (sdBase k (sdU k * i)) := by
  ext g
  rw [TauCeti.classSum_coeff, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  rcases sd_eq_base_or_coset k g with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hiff : ConjClasses.mk (sdBase k j) = ConjClasses.mk (sdBase k i) ↔
        j = i ∨ j = sdU k * i := by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, sd_isConj_base_iff]
    by_cases h1 : j = i
    · subst h1
      have h2 : sdBase k (sdU k * j) ≠ sdBase k j := fun h ↦ hi (sdBase_inj.mp h)
      simp only [h2, ↓reduceIte, add_zero]
    · by_cases h2 : j = sdU k * i
      · subst h2
        have hm : ConjClasses.mk (sdBase k (sdU k * i)) = ConjClasses.mk (sdBase k i) :=
          hiff.mpr (Or.inr rfl)
        have h1' : sdBase k i ≠ sdBase k (sdU k * i) := fun h ↦ h1 (sdBase_inj.mp h).symm
        simp only [hm, h1', ↓reduceIte, zero_add]
      · have hm : ConjClasses.mk (sdBase k j) ≠ ConjClasses.mk (sdBase k i) := by
          rw [ne_eq, hiff]; exact not_or.mpr ⟨h1, h2⟩
        have h1' : sdBase k i ≠ sdBase k j := fun h ↦ h1 (sdBase_inj.mp h).symm
        have h2' : sdBase k (sdU k * i) ≠ sdBase k j := fun h ↦ h2 (sdBase_inj.mp h).symm
        simp only [hm, h1', h2', ↓reduceIte, add_zero]
  · have hne : ConjClasses.mk (sdCoset k j) ≠ ConjClasses.mk (sdBase k i) := by
      rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
      exact sd_not_isConj_base_coset k i j
    simp only [hne, sdBase_ne_sdCoset k _ j, ↓reduceIte, add_zero]

/-! ### 2. Center, central quotient orbits, stabilizers, and `κ_Z` -/

private theorem sdZ_ne_one (k : ℕ) : sdZ k ≠ 1 := by
  rw [← sdBase_zero k, ne_eq, sdBase_inj]
  have hlt : 2 ^ (k + 2) < 2 ^ (k + 3) :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
  have hpos : 0 < 2 ^ (k + 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using zmod_natCast_ne_zero hpos hlt

private theorem sdZ_mul_sdZ (k : ℕ) : sdZ k * sdZ k = 1 := by
  rw [sdBase_mul_sdBase, ← two_mul, two_mul_q_eq_zero, sdBase_zero]

private theorem mem_center_sd_iff (k : ℕ) (g : SemidihedralGroup k) :
    g ∈ Subgroup.center (SemidihedralGroup k) ↔ g = 1 ∨ g = sdZ k := by
  rw [SemidihedralGroup.center_eq_zpowers, Subgroup.mem_zpowers_iff]
  have hz2 : sdZ k ^ (2 : ℤ) = 1 := by
    change sdZ k ^ (2 : ℕ) = 1
    rw [sq, sdZ_mul_sdZ]
  constructor
  · rintro ⟨m, rfl⟩
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · left; rw [show m = 2 * (m / 2) by omega, zpow_mul, hz2, one_zpow]
    · right; rw [show m = 2 * (m / 2) + 1 by omega, zpow_add, zpow_mul, hz2, one_zpow, one_mul,
        zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

private theorem center_sd_ne_bot (k : ℕ) : Subgroup.center (SemidihedralGroup k) ≠ ⊥ := by
  intro h
  have hmem : sdZ k ∈ Subgroup.center (SemidihedralGroup k) :=
    (mem_center_sd_iff k _).mpr (Or.inr rfl)
  rw [h, Subgroup.mem_bot] at hmem
  exact sdZ_ne_one k hmem

private abbrev SDQuotIdx (k : ℕ) : Type := Fin (2 ^ (k + 1)) ⊕ Fin 3

private def sdRep (k : ℕ) : SDQuotIdx k → ConjClasses (SemidihedralGroup k)
  | Sum.inl a => ConjClasses.mk (sdBase k (a.1 : ZMod (2 ^ (k + 3))))
  | Sum.inr ⟨0, _⟩ => ConjClasses.mk (sdBase k ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 3))))
  | Sum.inr ⟨1, _⟩ => ConjClasses.mk (sdCoset k 0)
  | Sum.inr ⟨2, _⟩ => ConjClasses.mk (sdCoset k 1)

private def sdQuotClass (k : ℕ) :
    SDQuotIdx k →
      ConjClasses (SemidihedralGroup k ⧸ Subgroup.center (SemidihedralGroup k)) :=
  fun x ↦ ConjClasses.map (QuotientGroup.mk' (Subgroup.center (SemidihedralGroup k))) (sdRep k x)

private theorem sdQuotClass_bijective (k : ℕ) : Function.Bijective (sdQuotClass k) := by
  let _ : Fintype (ConjClasses (SemidihedralGroup k ⧸
      Subgroup.center (SemidihedralGroup k))) := Fintype.ofFinite _
  let z : Subgroup.center (SemidihedralGroup k) :=
    ⟨sdZ k, (mem_center_sd_iff k _).mpr (Or.inr rfl)⟩
  have hmap_eq : ∀ C₁ C₂ : ConjClasses (SemidihedralGroup k),
      ConjClasses.map (QuotientGroup.mk' (Subgroup.center (SemidihedralGroup k))) C₁ =
        ConjClasses.map (QuotientGroup.mk' (Subgroup.center (SemidihedralGroup k))) C₂ ↔
        C₁ = C₂ ∨ zMulClass (le_refl _) z C₁ = C₂ := fun C₁ C₂ ↦ by
    rw [map_mk_eq_iff_exists_zMulClass (le_refl _)]
    constructor
    · rintro ⟨w, rfl⟩
      rcases (mem_center_sd_iff k w.1).mp w.2 with hw | hw
      · left; rw [show w = 1 from Subtype.ext hw, zMulClass_one]
      · right; rw [show w = z from Subtype.ext hw]
    · rintro (rfl | rfl)
      · exact ⟨1, zMulClass_one (le_refl _) C₁⟩
      · exact ⟨z, rfl⟩
  have hkpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hh : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  have hm : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
  have hbase_mod : ∀ a b : ℕ, a ≤ 2 ^ (k + 1) → b ≤ 2 ^ (k + 1) →
      (ConjClasses.mk (sdBase k (a : ZMod (2 ^ (k + 3)))) =
          ConjClasses.mk (sdBase k (b : ZMod (2 ^ (k + 3)))) ∨
        zMulClass (le_refl _) z (ConjClasses.mk (sdBase k (a : ZMod (2 ^ (k + 3))))) =
          ConjClasses.mk (sdBase k (b : ZMod (2 ^ (k + 3))))) → a = b := by
    intro a b ha hb h
    rw [zMulClass_mk, sdBase_mul_sdBase] at h
    simp only [ConjClasses.mk_eq_mk_iff_isConj, sd_isConj_base_iff] at h
    have hqcast : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) :=
      by push_cast; rfl
    have h2q : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 := by
      rw [← two_mul, two_mul_q_eq_zero]
    have huq : sdU k * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by
      rw [hqcast, sdU_mul_natCast]
      have hev : Even (2 ^ (k + 2)) := ⟨2 ^ (k + 1), by ring⟩
      simp only [hev, ↓reduceIte, ← hqcast]
      exact neg_eq_iff_add_eq_zero.mpr h2q
    rcases h with (h | h) | (h | h)
    · exact (zmod_natCast_injOn (by omega) (by omega) h).symm
    · rw [sdU_mul_natCast] at h
      split_ifs at h with hev
      · have h0 : ((b + a : ℕ) : ZMod (2 ^ (k + 3))) = 0 := by
          rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h
        have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) (by omega)
        omega
      · have h1 : ((b + a : ℕ) : ZMod (2 ^ (k + 3))) = ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) :=
          by rw [Nat.cast_add, ← hqcast]; exact eq_sub_iff_add_eq.mp h
        have hba := zmod_natCast_injOn (by omega) (by omega) h1
        omega
    · have h1 : ((2 ^ (k + 2) + a : ℕ) : ZMod (2 ^ (k + 3))) = (b : ZMod (2 ^ (k + 3))) := by
        rw [Nat.cast_add, ← hqcast]; exact h.symm
      have := zmod_natCast_injOn (by omega) (by omega) h1
      omega
    · rw [mul_add, huq, sdU_mul_natCast] at h
      split_ifs at h with hev
      · have h1 : ((b + a : ℕ) : ZMod (2 ^ (k + 3))) = ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) :=
          by rw [Nat.cast_add, ← hqcast]; linear_combination h
        have hba := zmod_natCast_injOn (by omega) (by omega) h1
        omega
      · have h0 : ((b + a : ℕ) : ZMod (2 ^ (k + 3))) = 0 := by
          rw [Nat.cast_add]; linear_combination h + h2q
        have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) (by omega)
        omega
  have hbc : ∀ (i j : ZMod (2 ^ (k + 3))),
      ¬ (ConjClasses.mk (sdBase k i) = ConjClasses.mk (sdCoset k j) ∨
        zMulClass (le_refl _) z (ConjClasses.mk (sdBase k i)) =
          ConjClasses.mk (sdCoset k j)) := fun i j h ↦ by
    rw [zMulClass_mk, sdBase_mul_sdBase] at h
    simp only [ConjClasses.mk_eq_mk_iff_isConj] at h
    rcases h with h | h <;> exact sd_not_isConj_base_coset k _ _ h
  have hc01 : ¬ (ConjClasses.mk (sdCoset k 0) = ConjClasses.mk (sdCoset k 1) ∨
      zMulClass (le_refl _) z (ConjClasses.mk (sdCoset k 0)) =
        ConjClasses.mk (sdCoset k 1)) := by
    let p : ZMod (2 ^ (k + 3)) →+* ZMod 2 :=
      ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero _)) (ZMod 2)
    have hp2 : p 2 = 0 := by
      change ZMod.castHom _ (ZMod 2) ((2 : ℕ) : ZMod (2 ^ (k + 3))) = 0
      rw [map_natCast]; decide
    have hpq : p ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) = 0 := by
      rw [map_pow, hp2, zero_pow (Nat.succ_ne_zero _)]
    rw [zMulClass_mk, sdBase_mul_sdCoset]
    simp only [ConjClasses.mk_eq_mk_iff_isConj, sd_isConj_coset_iff]
    rintro (⟨t, ht⟩ | ⟨t, ht⟩)
    · have h := congrArg p ht; simp [hp2] at h
    · have h := congrArg p ht; simp [hp2, hpq] at h
  have hinj : Function.Injective (sdQuotClass k) := by
    intro x y hxy
    rw [sdQuotClass, sdQuotClass, hmap_eq] at hxy
    have hsym : ∀ C₁ C₂, C₁ = C₂ ∨ zMulClass (le_refl _) z C₁ = C₂ →
        C₂ = C₁ ∨ zMulClass (le_refl _) z C₂ = C₁ := fun C₁ C₂ h ↦ by
      rw [← hmap_eq, eq_comm, hmap_eq] at h; exact h
    rcases x with a | ⟨i, hi⟩ <;> rcases y with b | ⟨j, hj⟩
    · exact congrArg Sum.inl (Fin.ext (hbase_mod a.1 b.1 a.2.le b.2.le hxy))
    · interval_cases j
      · exact absurd (hbase_mod a.1 (2 ^ (k + 1)) a.2.le le_rfl hxy) (by omega)
      · exact absurd hxy (hbc _ _)
      · exact absurd hxy (hbc _ _)
    · interval_cases i
      · exact absurd (hbase_mod (2 ^ (k + 1)) b.1 le_rfl b.2.le hxy) (by omega)
      · exact absurd (hsym _ _ hxy) (hbc _ _)
      · exact absurd (hsym _ _ hxy) (hbc _ _)
    · interval_cases i <;> interval_cases j
      · rfl
      · exact absurd hxy (hbc _ _)
      · exact absurd hxy (hbc _ _)
      · exact absurd (hsym _ _ hxy) (hbc _ _)
      · rfl
      · exact absurd hxy hc01
      · exact absurd (hsym _ _ hxy) (hbc _ _)
      · exact absurd (hsym _ _ hxy) hc01
      · rfl
  refine (Fintype.bijective_iff_injective_and_card (sdQuotClass k)).mpr ⟨hinj, ?_⟩
  have hcardQ : Nat.card (ConjClasses (SemidihedralGroup k ⧸
      Subgroup.center (SemidihedralGroup k))) = 2 ^ (k + 1) + 3 := by
    rw [Nat.card_congr (SemidihedralGroup.quotientCenterMulEquiv k).conjClassesEquiv,
      show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by ring,
      DihedralGroup.card_conjClasses_even (pow_ne_zero _ (by decide))]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardQ, Nat.card_eq_fintype_card]
  simp

private noncomputable def sdQuotEquiv (k : ℕ) :
    SDQuotIdx k ≃
      ConjClasses (SemidihedralGroup k ⧸ Subgroup.center (SemidihedralGroup k)) :=
  Equiv.ofBijective (sdQuotClass k) (sdQuotClass_bijective k)

private theorem sd_orbitAnnZ (k : ℕ) (x : SDQuotIdx k) :
    orbitAnnZ (le_refl (Subgroup.center (SemidihedralGroup k))) (sdQuotClass k x) =
      match x with
      | Sum.inl _ => ⊥
      | Sum.inr _ => Subgroup.center (SemidihedralGroup k) := by
  have hkpos : 0 < 2 ^ k := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have hh : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have hq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  have hm : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by ring
  have hqcast : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) :=
    by push_cast; rfl
  rw [sdQuotClass, orbitAnnZ_map_mk]
  ext g
  rw [mem_annZ_iff]
  rcases x with a | ⟨i, hi⟩
  · simp only [Subgroup.mem_bot]
    constructor
    · rintro ⟨hgZ, hgC⟩
      rcases (mem_center_sd_iff k g).mp hgZ with rfl | rfl
      · rfl
      · exfalso
        rw [sdRep, zMulClass_mk, sdBase_mul_sdBase, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
          sd_isConj_base_iff] at hgC
        rcases hgC with h | h
        · have hq0 : ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) = 0 := by
            rw [← hqcast]; linear_combination h
          exact zmod_natCast_ne_zero (by positivity) (by omega) hq0
        · rw [sdU_mul_natCast] at h
          split_ifs at h with hev
          · have hsum : ((2 ^ (k + 2) + 2 * a.1 : ℕ) : ZMod (2 ^ (k + 3))) = 0 := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ← hqcast]; linear_combination h
            exact zmod_natCast_ne_zero (by positivity) (by omega) hsum
          · have h2a : ((2 * a.1 : ℕ) : ZMod (2 ^ (k + 3))) = 0 := by
              rw [Nat.cast_mul, Nat.cast_ofNat]; linear_combination h
            have ha0 : 0 < a.1 := by
              by_contra h0; push Not at h0
              have hae : a.1 = 0 := by omega
              exact hev (hae ▸ Even.zero)
            exact zmod_natCast_ne_zero (by omega) (by omega) h2a
    · rintro rfl; exact ⟨(Subgroup.center _).one_mem, zMulClass_one (le_refl _) _⟩
  · constructor
    · exact fun ⟨hgZ, _⟩ ↦ hgZ
    · intro hgZ
      refine ⟨hgZ, ?_⟩
      rcases (mem_center_sd_iff k g).mp hgZ with rfl | rfl
      · exact zMulClass_one (le_refl _) _
      · interval_cases i
        · rw [sdRep, zMulClass_mk, sdBase_mul_sdBase, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
            sd_isConj_base_iff]
          right
          rw [sdU_mul_natCast]
          have hev : Even (2 ^ (k + 1)) := ⟨2 ^ k, by ring⟩
          simp only [hev, ↓reduceIte]
          refine eq_neg_iff_add_eq_zero.mpr ?_
          rw [hqcast, ← Nat.cast_add, ← Nat.cast_add,
            show 2 ^ (k + 2) + 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 3) by omega,
            ZMod.natCast_self]
        · rw [sdRep, zMulClass_mk, sdBase_mul_sdCoset, ConjClasses.mk_eq_mk_iff_isConj,
            isConj_comm, sd_isConj_coset_iff]
          refine ⟨(2 : ZMod (2 ^ (k + 3))) ^ (k + 1), ?_⟩
          rw [pow_succ' (2 : ZMod _) (k + 1)]; ring
        · rw [sdRep, zMulClass_mk, sdBase_mul_sdCoset, ConjClasses.mk_eq_mk_iff_isConj,
            isConj_comm, sd_isConj_coset_iff]
          refine ⟨(2 : ZMod (2 ^ (k + 3))) ^ (k + 1), ?_⟩
          rw [pow_succ' (2 : ZMod _) (k + 1)]; ring

/-- For `G = SemidihedralGroup k`, `|I(G : Z)_Z| = 3`. -/
theorem orbitIndexCard_center_semidihedralGroup (k : ℕ) :
    orbitIndexCard (le_refl (Subgroup.center (SemidihedralGroup k)))
      (Subgroup.center (SemidihedralGroup k)) = 3 := by
  set Z := Subgroup.center (SemidihedralGroup k)
  have hinv_inr : ∀ u : ConjClasses (SemidihedralGroup k ⧸ Z),
      orbitAnnZ (le_refl Z) u = Z →
        ∃ i : Fin 3, (sdQuotEquiv k).symm u = Sum.inr i := fun u hu ↦ by
    cases h : (sdQuotEquiv k).symm u with
    | inr i => exact ⟨i, rfl⟩
    | inl a =>
      have hu' : u = sdQuotClass k (Sum.inl a) := (sdQuotEquiv k).symm_apply_eq.mp h
      rw [hu', sd_orbitAnnZ k (Sum.inl a)] at hu
      exact absurd hu.symm (center_sd_ne_bot k)
  rw [orbitIndexCard_def]
  let e : Fin 3 ≃ {u : ConjClasses (SemidihedralGroup k ⧸ Z) // orbitAnnZ (le_refl Z) u = Z} :=
    { toFun := fun i ↦ ⟨sdQuotClass k (Sum.inr i), sd_orbitAnnZ k (Sum.inr i)⟩
      invFun := fun u ↦ (hinv_inr u.1 u.2).choose
      left_inv := fun i ↦ by
        have hspec := (hinv_inr _ (sd_orbitAnnZ k (Sum.inr i))).choose_spec
        have hsymm : (sdQuotEquiv k).symm (sdQuotClass k (Sum.inr i)) = Sum.inr i :=
          (sdQuotEquiv k).symm_apply_apply (Sum.inr i)
        exact Sum.inr.inj (hspec.symm.trans hsymm)
      right_inv := fun u ↦ Subtype.ext
        ((sdQuotEquiv k).symm_apply_eq.mp (hinv_inr u.1 u.2).choose_spec).symm }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `G = SemidihedralGroup k`, `κ_Z(G) = 8`. -/
theorem kappa_center_semidihedralGroup (k : ℕ) :
    kappa (le_refl (Subgroup.center (SemidihedralGroup k)))
      (Subgroup.center (SemidihedralGroup k)) = 8 := by
  rw [kappa_of_prime_card (le_refl _) Nat.prime_two (SemidihedralGroup.natCard_center k),
    orbitIndexCard_center_semidihedralGroup k]
  norm_num

/-! ### 3. Faithful-character ideal `e_φ Z(ℂ[SD])`, multiplication, trace, and Gramian -/

private theorem nontrivial_char_val_sdZ (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1) :
    (φ ⟨sdZ k, (mem_center_sd_iff k _).mpr (Or.inr rfl)⟩ : ℂ) = -1 := by
  set z : Subgroup.center (SemidihedralGroup k) :=
    ⟨sdZ k, (mem_center_sd_iff k _).mpr (Or.inr rfl)⟩
  have hz2 : z * z = 1 := Subtype.ext (sdZ_mul_sdZ k)
  have hsq : (φ z : ℂ) ^ 2 = 1 := by
    have h1 : ((φ z * φ z : ℂˣ) : ℂ) = 1 := by rw [← map_mul, hz2, map_one, Units.val_one]
    simpa [sq] using h1
  have hne1 : (φ z : ℂ) ≠ 1 := by
    intro h1; apply hφ; ext w
    rcases (mem_center_sd_iff k w.1).mp w.2 with hw | hw
    · rw [show w = 1 from Subtype.ext hw, map_one, MonoidHom.one_apply]
    · rw [show w = z from Subtype.ext hw, MonoidHom.one_apply, Units.val_one]; exact h1
  exact (sq_eq_one_iff.mp hsq).resolve_left hne1

private theorem centralKer_sd_eq_bot_of_nontrivial (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1) :
    centralKer (le_refl (Subgroup.center (SemidihedralGroup k))) φ = ⊥ := by
  ext g
  rw [mem_centralKer_iff, Subgroup.mem_bot]
  constructor
  · rintro ⟨hgZ, hg1⟩
    rcases (mem_center_sd_iff k g).mp hgZ with rfl | rfl
    · rfl
    · have h1 : (φ ⟨sdZ k, hgZ⟩ : ℂ) = 1 := by rw [hg1, Units.val_one]
      rw [nontrivial_char_val_sdZ k φ hφ] at h1
      norm_num at h1
  · rintro rfl; exact ⟨(Subgroup.center _).one_mem, map_one φ⟩

private noncomputable def sdPhiEquiv (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1) :
    Fin (2 ^ (k + 1)) ≃
      {u : ConjClasses (SemidihedralGroup k ⧸ Subgroup.center (SemidihedralGroup k)) //
        orbitAnnZ (le_refl (Subgroup.center (SemidihedralGroup k))) u ≤
          centralKer (le_refl (Subgroup.center (SemidihedralGroup k))) φ} := by
  have hker := centralKer_sd_eq_bot_of_nontrivial k φ hφ
  have hinv_inl :
      ∀ u : ConjClasses (SemidihedralGroup k ⧸ Subgroup.center (SemidihedralGroup k)),
        orbitAnnZ (le_refl (Subgroup.center (SemidihedralGroup k))) u ≤
            centralKer (le_refl (Subgroup.center (SemidihedralGroup k))) φ →
          ∃ a : Fin (2 ^ (k + 1)), (sdQuotEquiv k).symm u = Sum.inl a := fun u hle ↦ by
    cases h : (sdQuotEquiv k).symm u with
    | inl a => exact ⟨a, rfl⟩
    | inr i =>
      have hu' : u = sdQuotClass k (Sum.inr i) := (sdQuotEquiv k).symm_apply_eq.mp h
      rw [hu', sd_orbitAnnZ k (Sum.inr i), hker, le_bot_iff] at hle
      exact absurd hle (center_sd_ne_bot k)
  exact
    { toFun := fun a ↦ ⟨sdQuotClass k (Sum.inl a), by rw [sd_orbitAnnZ k (Sum.inl a)]; exact bot_le⟩
      invFun := fun u ↦ (hinv_inl u.1 u.2).choose
      left_inv := fun a ↦ by
        have hle : orbitAnnZ (le_refl (Subgroup.center (SemidihedralGroup k)))
            (sdQuotClass k (Sum.inl a)) ≤
            centralKer (le_refl (Subgroup.center (SemidihedralGroup k))) φ := by
          rw [sd_orbitAnnZ k (Sum.inl a)]; exact bot_le
        have hspec := (hinv_inl _ hle).choose_spec
        have hsymm : (sdQuotEquiv k).symm (sdQuotClass k (Sum.inl a)) = Sum.inl a :=
          (sdQuotEquiv k).symm_apply_apply (Sum.inl a)
        exact Sum.inl.inj (hspec.symm.trans hsymm)
      right_inv := fun u ↦ Subtype.ext
        ((sdQuotEquiv k).symm_apply_eq.mp (hinv_inl u.1 u.2).choose_spec).symm }

private def sdZero (k : ℕ) : Fin (2 ^ (k + 1)) :=
  ⟨0, Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))⟩

private def sdRevFun (k : ℕ) (c : Fin (2 ^ (k + 1))) : Fin (2 ^ (k + 1)) :=
  if h0 : c.1 = 0 then sdZero k else ⟨2 ^ (k + 1) - c.1, by omega⟩

private theorem sdRevFun_val (k : ℕ) (c : Fin (2 ^ (k + 1))) :
    (sdRevFun k c).1 = if c.1 = 0 then 0 else 2 ^ (k + 1) - c.1 := by
  dsimp only [sdRevFun, sdZero]; split_ifs <;> rfl

private def sdRevEquiv (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin (2 ^ (k + 1)) where
  toFun := sdRevFun k
  invFun := sdRevFun k
  left_inv c := Fin.ext (by rw [sdRevFun_val, sdRevFun_val]; split_ifs <;> omega)
  right_inv c := Fin.ext (by rw [sdRevFun_val, sdRevFun_val]; split_ifs <;> omega)

private noncomputable def sdS (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ)
    (x : ZMod (2 ^ (k + 3))) : MonoidAlgebra ℂ (SemidihedralGroup k) :=
  (centralIdempotent (le_refl (Subgroup.center (SemidihedralGroup k))) φ :
      MonoidAlgebra ℂ (SemidihedralGroup k)) *
    MonoidAlgebra.of ℂ (SemidihedralGroup k) (sdBase k x)

private theorem sdS_mul (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ)
    (x y : ZMod (2 ^ (k + 3))) :
    sdS k φ x * sdS k φ y = sdS k φ (x + y) := by
  set e := centralIdempotent (le_refl (Subgroup.center (SemidihedralGroup k))) φ
  have hcomm : (e : MonoidAlgebra ℂ (SemidihedralGroup k)) *
      MonoidAlgebra.of ℂ (SemidihedralGroup k) (sdBase k x) =
      MonoidAlgebra.of ℂ (SemidihedralGroup k) (sdBase k x) * e.1 :=
    (Subalgebra.mem_center_iff.mp e.2 _).symm
  have hidem : (e : MonoidAlgebra ℂ (SemidihedralGroup k)) * e.1 = e.1 := by
    rw [← MulMemClass.coe_mul, centralIdempotent_mul_self]
  dsimp only [sdS]
  calc
    (e.1 * MonoidAlgebra.of ℂ _ (sdBase k x)) * (e.1 * MonoidAlgebra.of ℂ _ (sdBase k y)) =
        (e.1 * e.1) * (MonoidAlgebra.of ℂ _ (sdBase k x) * MonoidAlgebra.of ℂ _ (sdBase k y)) := by
          rw [mul_assoc, ← mul_assoc (MonoidAlgebra.of ℂ _ (sdBase k x)) e.1, ← hcomm, mul_assoc,
            ← mul_assoc e.1 e.1]
    _ = e.1 * MonoidAlgebra.of ℂ _ (sdBase k (x + y)) := by
          rw [hidem, ← map_mul, sdBase_mul_sdBase]

private theorem sdS_add_q (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1)
    (x : ZMod (2 ^ (k + 3))) :
    sdS k φ ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + x) = -sdS k φ x := by
  let hZ : Subgroup.center (SemidihedralGroup k) ≤ Subgroup.center (SemidihedralGroup k) := le_rfl
  let z : Subgroup.center (SemidihedralGroup k) :=
    ⟨sdZ k, (mem_center_sd_iff k _).mpr (Or.inr rfl)⟩
  have hφz : (φ z : ℂ) = -1 := nontrivial_char_val_sdZ k φ hφ
  have hcz : zMulClass hZ z (ConjClasses.mk (sdBase k 0)) = ConjClasses.mk (sdZ k) := by
    rw [zMulClass_mk, sdBase_mul_sdBase, add_zero]
  have h1 : TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (sdBase k 0)) = 1 := by
    apply Subtype.ext
    rw [TauCeti.classSumCenter_coe, OneMemClass.coe_one, classSum_sdBase_of_eq (mul_zero _),
      sdBase_zero, map_one]
  have huq : sdU k * (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by
    have hqcast : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) =
        ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) := by push_cast; rfl
    rw [hqcast, sdU_mul_natCast]
    have hev : Even (2 ^ (k + 2)) := ⟨2 ^ (k + 1), by ring⟩
    simp only [hev, ↓reduceIte, ← hqcast]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← two_mul, two_mul_q_eq_zero])
  have hez : (centralIdempotent hZ φ : MonoidAlgebra ℂ (SemidihedralGroup k)) *
      MonoidAlgebra.of ℂ (SemidihedralGroup k) (sdZ k) =
      -(centralIdempotent hZ φ : MonoidAlgebra ℂ (SemidihedralGroup k)) := by
    have hcent := centralIdempotent_mul_classSumCenter_zMulClass hZ φ z
      (ConjClasses.mk (sdBase k 0))
    rw [hcz, h1, mul_one, hφz, neg_one_smul] at hcent
    have hcoe := congrArg Subtype.val hcent
    rw [MulMemClass.coe_mul, TauCeti.classSumCenter_coe, classSum_sdBase_of_eq huq,
      NegMemClass.coe_neg] at hcoe
    exact hcoe
  dsimp only [sdS]
  rw [← sdBase_mul_sdBase, map_mul, ← mul_assoc, hez, neg_mul]

private noncomputable def sdW (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ)
    (n : ℤ) : MonoidAlgebra ℂ (SemidihedralGroup k) :=
  sdS k φ (n : ZMod (2 ^ (k + 3))) +
    ((-1 : ℂ) ^ n) • sdS k φ (-(n : ZMod (2 ^ (k + 3))))

private theorem neg_one_zpow_neg (n : ℤ) : (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
  rw [zpow_neg]
  symm
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

private theorem neg_one_zpow_mul_self (n : ℤ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
  norm_num

private theorem sdW_zero (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) :
    sdW k φ 0 = (2 : ℂ) • sdS k φ 0 := by
  simp [sdW, two_smul]

private theorem sdW_neg (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (n : ℤ) :
    sdW k φ (-n) = ((-1 : ℂ) ^ n) • sdW k φ n := by
  simp only [sdW, Int.cast_neg, neg_neg, neg_one_zpow_neg, smul_add, smul_smul,
    neg_one_zpow_mul_self, one_smul, add_comm]

private theorem sdW_h (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1) :
    sdW k φ (2 ^ (k + 1) : ℕ) = 0 := by
  have hev : Even (2 ^ (k + 1) : ℕ) := ⟨2 ^ k, by ring⟩
  have hpow : (-1 : ℂ) ^ ((2 ^ (k + 1) : ℕ) : ℤ) = 1 := by
    rw [zpow_natCast]; exact hev.neg_one_pow
  have hneg : -(((2 ^ (k + 1) : ℕ) : ℤ) : ZMod (2 ^ (k + 3))) =
      (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (((2 ^ (k + 1) : ℕ) : ℤ) : ZMod (2 ^ (k + 3))) := by
    refine neg_eq_iff_add_eq_zero.mpr ?_
    rw [Int.cast_natCast]
    have hqcast : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) =
        ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) := by push_cast; rfl
    rw [hqcast, ← Nat.cast_add, ← Nat.cast_add,
      show 2 ^ (k + 1) + (2 ^ (k + 2) + 2 ^ (k + 1)) = 2 ^ (k + 3) by ring, ZMod.natCast_self]
  rw [sdW, hpow, one_smul, hneg, sdS_add_q k φ hφ, add_neg_cancel]

private theorem sdW_q_sub (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1)
    (n : ℤ) :
    sdW k φ ((2 ^ (k + 2) : ℕ) - n) = -((-1 : ℂ) ^ n) • sdW k φ n := by
  have hqcast : ((2 ^ (k + 2) : ℕ) : ZMod (2 ^ (k + 3))) = (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) := by
    push_cast; rfl
  have h2q : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 := by
    rw [← two_mul, two_mul_q_eq_zero]
  have hevq : Even (2 ^ (k + 2) : ℕ) := ⟨2 ^ (k + 1), by ring⟩
  have hpow : (-1 : ℂ) ^ ((2 ^ (k + 2) : ℕ) - n : ℤ) = (-1 : ℂ) ^ n := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, hevq.neg_one_pow, one_div,
      ← zpow_neg, neg_one_zpow_neg]
  have h1 : (((2 ^ (k + 2) : ℕ) - n : ℤ) : ZMod (2 ^ (k + 3))) =
      (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + -(n : ZMod (2 ^ (k + 3))) := by
    rw [Int.cast_sub, Int.cast_natCast, hqcast, sub_eq_add_neg]
  have h2 : -((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + -(n : ZMod (2 ^ (k + 3)))) =
      (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (n : ZMod (2 ^ (k + 3))) := by
    rw [neg_add, neg_neg, neg_eq_iff_add_eq_zero.mpr h2q]
  rw [sdW, h1, h2, hpow, sdS_add_q k φ hφ, sdS_add_q k φ hφ, sdW, neg_smul, smul_add, smul_smul,
    neg_one_zpow_mul_self, one_smul, smul_neg, neg_add]
  abel

private theorem sdW_mul (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (m n : ℤ) :
    sdW k φ m * sdW k φ n = sdW k φ (m + n) + ((-1 : ℂ) ^ n) • sdW k φ (m - n) := by
  have hne : (-1 : ℂ) ≠ 0 := by norm_num
  have h1 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m + n) := by
    rw [mul_comm, ← zpow_add₀ hne]
  have h2 : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (m - n) = (-1 : ℂ) ^ m := by
    rw [← zpow_add₀ hne, add_sub_cancel]
  simp only [sdW, add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    sdS_mul, smul_add, Int.cast_add, Int.cast_sub, neg_add, neg_sub, h1, h2]
  have ha : (m : ZMod (2 ^ (k + 3))) + -(n : ZMod (2 ^ (k + 3))) =
      (m : ZMod (2 ^ (k + 3))) - (n : ZMod (2 ^ (k + 3))) := (sub_eq_add_neg _ _).symm
  have hb : -(m : ZMod (2 ^ (k + 3))) + (n : ZMod (2 ^ (k + 3))) =
      (n : ZMod (2 ^ (k + 3))) - (m : ZMod (2 ^ (k + 3))) := by ring
  rw [ha, hb]
  abel

private noncomputable def sdV (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ)
    (a : Fin (2 ^ (k + 1))) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ (SemidihedralGroup k)) :=
  centralIdempotent (le_refl (Subgroup.center (SemidihedralGroup k))) φ *
    TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (sdBase k (a.1 : ZMod (2 ^ (k + 3)))))

private theorem sdV_mem (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ)
    (a : Fin (2 ^ (k + 1))) :
    sdV k φ a ∈ phiIdeal (le_refl (Subgroup.center (SemidihedralGroup k))) φ :=
  centralIdempotent_mul_mem_phiIdeal _ φ _

private theorem sdV_zero (k : ℕ) (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) :
    sdV k φ (sdZero k) =
      centralIdempotent (le_refl (Subgroup.center (SemidihedralGroup k))) φ := by
  have h1 : TauCeti.classSumCenter (k := ℂ)
      (ConjClasses.mk (sdBase k ((0 : ℕ) : ZMod (2 ^ (k + 3))))) = 1 := by
    apply Subtype.ext
    rw [TauCeti.classSumCenter_coe, OneMemClass.coe_one, Nat.cast_zero,
      classSum_sdBase_of_eq (mul_zero _), sdBase_zero, map_one]
  dsimp only [sdV, sdZero]
  rw [h1, mul_one]

private theorem sdV_coe_of_ne_zero (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1)
    {a : Fin (2 ^ (k + 1))} (ha : a.1 ≠ 0) :
    (sdV k φ a : MonoidAlgebra ℂ (SemidihedralGroup k)) = sdW k φ (a.1 : ℤ) := by
  have hne : sdU k * (a.1 : ZMod (2 ^ (k + 3))) ≠ (a.1 : ZMod (2 ^ (k + 3))) :=
    sdU_mul_ne_self_of_pos_lt_h (by omega) a.2
  rw [sdV, MulMemClass.coe_mul, TauCeti.classSumCenter_coe, classSum_sdBase_of_ne hne, mul_add]
  change sdS k φ (a.1 : ZMod (2 ^ (k + 3))) + sdS k φ (sdU k * (a.1 : ZMod (2 ^ (k + 3)))) =
    sdS k φ (((a.1 : ℤ) : ZMod (2 ^ (k + 3)))) +
      ((-1 : ℂ) ^ (a.1 : ℤ)) • sdS k φ (-(((a.1 : ℤ) : ZMod (2 ^ (k + 3)))))
  rw [Int.cast_natCast, zpow_natCast, sdU_mul_natCast]
  congr 1
  split_ifs with hev
  · rw [hev.neg_one_pow, one_smul]
  · have hodd : Odd a.1 := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_one_pow, neg_one_smul, sub_eq_add_neg, sdS_add_q k φ hφ]

private theorem sdV_conj (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1)
    (a : Fin (2 ^ (k + 1))) :
    centerConj (SemidihedralGroup k) (sdV k φ a) = ((-1 : ℂ) ^ a.1) • sdV k φ a := by
  let hZ : Subgroup.center (SemidihedralGroup k) ≤ Subgroup.center (SemidihedralGroup k) := le_rfl
  let z : Subgroup.center (SemidihedralGroup k) :=
    ⟨sdZ k, (mem_center_sd_iff k _).mpr (Or.inr rfl)⟩
  dsimp only [sdV]
  rw [centerConj_mul, centerConj_centralIdempotent, centerConj_classSumCenter, ConjClasses.inv_mk,
    sdBase_inv]
  rcases Nat.even_or_odd a.1 with hev | hodd
  · rw [hev.neg_one_pow, one_smul]
    congr 2
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, sd_isConj_base_iff, sdU_mul_natCast]
    simp [hev]
  · rw [hodd.neg_one_pow, neg_one_smul]
    have hinv : ConjClasses.mk (sdBase k (-(a.1 : ZMod (2 ^ (k + 3))))) =
        zMulClass hZ z (ConjClasses.mk (sdBase k (a.1 : ZMod (2 ^ (k + 3))))) := by
      rw [zMulClass_mk, sdBase_mul_sdBase, ConjClasses.mk_eq_mk_iff_isConj, sd_isConj_base_iff]
      right
      have h2q : (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) = 0 := by
        rw [← two_mul, two_mul_q_eq_zero]
      have hnev : ¬ Even a.1 := Nat.not_even_iff_odd.mpr hodd
      have hmul : sdU k * (a.1 : ZMod (2 ^ (k + 3))) =
          (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - (a.1 : ZMod (2 ^ (k + 3))) := by
        rw [sdU_mul_natCast]; simp [hnev]
      calc
        (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (a.1 : ZMod (2 ^ (k + 3))) =
            (2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (a.1 : ZMod (2 ^ (k + 3))) -
              ((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) + (2 : ZMod (2 ^ (k + 3))) ^ (k + 2)) := by
              rw [h2q, sub_zero]
        _ = -((2 : ZMod (2 ^ (k + 3))) ^ (k + 2) - (a.1 : ZMod (2 ^ (k + 3)))) := by ring
        _ = -(sdU k * (a.1 : ZMod (2 ^ (k + 3)))) := by rw [hmul]
        _ = sdU k * -(a.1 : ZMod (2 ^ (k + 3))) := (mul_neg _ _).symm
    rw [hinv, centralIdempotent_mul_classSumCenter_zMulClass, nontrivial_char_val_sdZ k φ hφ,
      neg_one_smul]

private noncomputable def sdSumTerm (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (a c : Fin (2 ^ (k + 1))) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ (SemidihedralGroup k)) :=
  if hlt : a.1 + c.1 < 2 ^ (k + 1) then sdV k φ ⟨a.1 + c.1, hlt⟩
  else if heq : a.1 + c.1 = 2 ^ (k + 1) then 0
  else -((-1 : ℂ) ^ (2 ^ (k + 2) - (a.1 + c.1))) •
    sdV k φ ⟨2 ^ (k + 2) - (a.1 + c.1), by
      have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have := a.2; have := c.2; omega⟩

private noncomputable def sdDiffTerm (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (a c : Fin (2 ^ (k + 1))) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ (SemidihedralGroup k)) :=
  if a = c then ((2 : ℂ) * (-1 : ℂ) ^ a.1) • sdV k φ (sdZero k)
  else if hlt : c.1 < a.1 then ((-1 : ℂ) ^ c.1) • sdV k φ ⟨a.1 - c.1, by omega⟩
  else ((-1 : ℂ) ^ a.1) • sdV k φ ⟨c.1 - a.1, by omega⟩

private theorem sdV_mul (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1)
    {a c : Fin (2 ^ (k + 1))} (ha : a.1 ≠ 0) (hc : c.1 ≠ 0) :
    sdV k φ a * sdV k φ c = sdSumTerm k φ a c + sdDiffTerm k φ a c := by
  have hq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
  apply Subtype.ext
  rw [MulMemClass.coe_mul, AddMemClass.coe_add, sdV_coe_of_ne_zero k φ hφ ha,
    sdV_coe_of_ne_zero k φ hφ hc, sdW_mul]
  congr 1
  · dsimp only [sdSumTerm]
    by_cases hlt : a.1 + c.1 < 2 ^ (k + 1)
    · simp only [hlt, ↓reduceDIte]
      rw [sdV_coe_of_ne_zero k φ hφ (by dsimp only; omega)]
      simp
    · simp only [hlt, ↓reduceDIte]
      by_cases heq : a.1 + c.1 = 2 ^ (k + 1)
      · simp only [heq, ↓reduceDIte, ZeroMemClass.coe_zero]
        rw [← Int.natCast_add, heq, sdW_h k φ hφ]
      · simp only [heq, ↓reduceDIte, SetLike.val_smul]
        let r : Fin (2 ^ (k + 1)) := ⟨2 ^ (k + 2) - (a.1 + c.1), by omega⟩
        have hr0 : r.1 ≠ 0 := by dsimp only [r]; omega
        rw [sdV_coe_of_ne_zero k φ hφ hr0]
        have hsub : (a.1 : ℤ) + (c.1 : ℤ) = (2 ^ (k + 2) : ℕ) - (r.1 : ℤ) := by
          dsimp only [r]; omega
        rw [hsub, sdW_q_sub k φ hφ, zpow_natCast]
  · dsimp only [sdDiffTerm]
    by_cases hac : a = c
    · subst hac
      simp only [↓reduceIte, sub_self, sdW_zero, zpow_natCast, SetLike.val_smul, sdV_zero,
        smul_smul]
      have h0 : sdS k φ 0 =
          (centralIdempotent (le_refl (Subgroup.center (SemidihedralGroup k))) φ :
            MonoidAlgebra ℂ (SemidihedralGroup k)) := by
        rw [sdS, sdBase_zero, map_one, mul_one]
      rw [h0, mul_comm]
    · simp only [hac, ↓reduceIte]
      by_cases hlt : c.1 < a.1
      · simp only [hlt, ↓reduceDIte, SetLike.val_smul]
        rw [sdV_coe_of_ne_zero k φ hφ (by dsimp only; omega), zpow_natCast]
        have hsub : (a.1 : ℤ) - (c.1 : ℤ) = ((a.1 - c.1 : ℕ) : ℤ) := by omega
        rw [hsub]
      · have hgt : a.1 < c.1 := by
          have : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h); omega
        simp only [hlt, ↓reduceDIte, SetLike.val_smul]
        rw [sdV_coe_of_ne_zero k φ hφ (by dsimp only; omega)]
        have hsub : (a.1 : ℤ) - (c.1 : ℤ) = -((c.1 - a.1 : ℕ) : ℤ) := by omega
        rw [hsub, sdW_neg, smul_smul, zpow_natCast, zpow_natCast]
        congr 1
        have hpow : (-1 : ℂ) ^ c.1 * (-1 : ℂ) ^ (c.1 - a.1) = (-1 : ℂ) ^ a.1 := by
          rw [← pow_add, show c.1 + (c.1 - a.1) = 2 * (c.1 - a.1) + a.1 by omega, pow_add,
            pow_mul]
          norm_num
        rw [hpow]

private theorem sdV_trace (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1)
    (a : Fin (2 ^ (k + 1))) :
    LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ (SemidihedralGroup k)))
        (Algebra.lmul ℂ _ (sdV k φ a)) =
      if a.1 = 0 then ((2 ^ (k + 1) : ℕ) : ℂ) else 0 := by
  classical
  let hZ : Subgroup.center (SemidihedralGroup k) ≤ Subgroup.center (SemidihedralGroup k) := le_rfl
  let rep : ConjClasses (SemidihedralGroup k ⧸ Subgroup.center (SemidihedralGroup k)) →
      ConjClasses (SemidihedralGroup k) :=
    fun u ↦ sdRep k ((sdQuotEquiv k).symm u)
  have hrep : ∀ u, ConjClasses.map
      (QuotientGroup.mk' (Subgroup.center (SemidihedralGroup k))) (rep u) = u := fun u ↦
    (sdQuotEquiv k).apply_symm_apply u
  let eIdx := sdPhiEquiv k φ hφ
  have hv_eq : ∀ x : Fin (2 ^ (k + 1)), phiBasisVec hZ φ rep (eIdx x) = sdV k φ x := fun x ↦ by
    have hsymm : (sdQuotEquiv k).symm (sdQuotClass k (Sum.inl x)) = Sum.inl x :=
      (sdQuotEquiv k).symm_apply_apply (Sum.inl x)
    rw [phiBasisVec_apply]
    change centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ)
      (sdRep k ((sdQuotEquiv k).symm (sdQuotClass k (Sum.inl x)))) = sdV k φ x
    rw [hsymm]; rfl
  have hrep_z : ∀ u, ∃ w : Subgroup.center (SemidihedralGroup k),
      zMulClass hZ w (orbitRep hZ u) = rep u := fun u ↦
    (map_mk_eq_iff_exists_zMulClass hZ (orbitRep hZ u) (rep u)).mp
      ((map_mk_orbitRep hZ u).trans (hrep u).symm)
  choose zf hzf using hrep_z
  let b : Module.Basis (Fin (2 ^ (k + 1))) ℂ (phiIdeal hZ φ) :=
    ((phiBasis hZ φ).reindex eIdx.symm).unitsSMul (fun x ↦ φ (zf (eIdx x).1))
  have hb_apply : ∀ x : Fin (2 ^ (k + 1)),
      (b x : Subalgebra.center ℂ (MonoidAlgebra ℂ (SemidihedralGroup k))) = sdV k φ x :=
    fun x ↦ by
      simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Units.smul_def, SetLike.val_smul, phiBasis_apply]
      rw [← hv_eq x, phiBasisVec_apply, phiBasisVec_apply,
        ← centralIdempotent_mul_classSumCenter_zMulClass, hzf (eIdx x).1]
  rw [trace_lmul_of_basis_phiIdeal hZ φ b (sdV_mem k φ a)]
  by_cases ha0 : a.1 = 0
  · simp only [ha0, ↓reduceIte]
    have ha_eq : a = sdZero k := Fin.ext ha0
    subst ha_eq
    have hterm : ∀ c : Fin (2 ^ (k + 1)),
        b.repr ⟨sdV k φ (sdZero k) * (b c).1,
          mul_mem_phiIdeal_left hZ φ (sdV_mem k φ _) (b c).1⟩ c = 1 := fun c ↦ by
      have helem : (⟨sdV k φ (sdZero k) * (b c).1,
          mul_mem_phiIdeal_left hZ φ (sdV_mem k φ _) (b c).1⟩ : phiIdeal hZ φ) = b c :=
        Subtype.ext (by change sdV k φ (sdZero k) * (b c).1 = (b c).1
                        rw [sdV_zero k φ, (mem_phiIdeal_iff hZ φ).mp (b c).2])
      rw [helem, Module.Basis.repr_self, Finsupp.single_eq_same]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [ha0, ↓reduceIte]
    have hq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hterm : ∀ c : Fin (2 ^ (k + 1)),
        b.repr ⟨sdV k φ a * (b c).1, mul_mem_phiIdeal_left hZ φ (sdV_mem k φ a) (b c).1⟩ c =
          (if 2 * c.1 = a.1 then (-1 : ℂ) ^ c.1 else 0) -
            (if 2 * c.1 = 2 ^ (k + 2) - a.1 then (-1 : ℂ) ^ c.1 else 0) := fun c ↦ by
      by_cases hc0 : c.1 = 0
      · have hc_eq : c = sdZero k := Fin.ext hc0
        subst hc_eq
        have helem : (⟨sdV k φ a * (b (sdZero k)).1,
            mul_mem_phiIdeal_left hZ φ (sdV_mem k φ a) (b (sdZero k)).1⟩ : phiIdeal hZ φ) =
            b a := Subtype.ext (by
          change sdV k φ a * (b (sdZero k)).1 = (b a).1
          rw [hb_apply, hb_apply, sdV_zero k φ, mul_comm (sdV k φ a),
            (mem_phiIdeal_iff hZ φ).mp (sdV_mem k φ a)])
        have hne : a ≠ sdZero k := fun h ↦ ha0 (congrArg Fin.val h)
        rw [helem, Module.Basis.repr_self, Finsupp.single_apply]
        simp only [hne, ↓reduceIte]
        have h1 : ¬ (2 * (sdZero k).1 = a.1) := by dsimp only [sdZero]; omega
        have h2 : ¬ (2 * (sdZero k).1 = 2 ^ (k + 2) - a.1) := by dsimp only [sdZero]; omega
        simp [h1, h2]
      · let sumElem : phiIdeal hZ φ :=
          if hlt : a.1 + c.1 < 2 ^ (k + 1) then b ⟨a.1 + c.1, hlt⟩
          else if heq : a.1 + c.1 = 2 ^ (k + 1) then 0
          else -((-1 : ℂ) ^ (2 ^ (k + 2) - (a.1 + c.1))) •
            b ⟨2 ^ (k + 2) - (a.1 + c.1), by omega⟩
        let diffElem : phiIdeal hZ φ :=
          if a = c then ((2 : ℂ) * (-1 : ℂ) ^ a.1) • b (sdZero k)
          else if hlt : c.1 < a.1 then ((-1 : ℂ) ^ c.1) • b ⟨a.1 - c.1, by omega⟩
          else ((-1 : ℂ) ^ a.1) • b ⟨c.1 - a.1, by omega⟩
        have helem : (⟨sdV k φ a * (b c).1,
            mul_mem_phiIdeal_left hZ φ (sdV_mem k φ a) (b c).1⟩ : phiIdeal hZ φ) =
            sumElem + diffElem := by
          apply Subtype.ext
          change sdV k φ a * (b c).1 = _
          rw [hb_apply, sdV_mul k φ hφ ha0 hc0, Submodule.coe_add]
          congr 1
          · dsimp only [sdSumTerm, sumElem]; split_ifs <;> simp [hb_apply]
          · dsimp only [sdDiffTerm, diffElem]; split_ifs <;> simp [hb_apply]
        rw [helem, map_add, Finsupp.add_apply]
        have hpart1 : b.repr sumElem c =
            -(if 2 * c.1 = 2 ^ (k + 2) - a.1 then (-1 : ℂ) ^ c.1 else 0) := by
          dsimp only [sumElem]
          by_cases hlt : a.1 + c.1 < 2 ^ (k + 1)
          · simp only [hlt, ↓reduceDIte, Module.Basis.repr_self, Finsupp.single_apply]
            have hne : (⟨a.1 + c.1, hlt⟩ : Fin (2 ^ (k + 1))) ≠ c := fun h ↦ by
              have hv := Fin.ext_iff.mp h; dsimp only at hv; omega
            simp [hne, show 2 * c.1 ≠ 2 ^ (k + 2) - a.1 by omega]
          · simp only [hlt, ↓reduceDIte]
            by_cases heq : a.1 + c.1 = 2 ^ (k + 1)
            · simp only [heq, ↓reduceDIte, b.repr.map_zero, Finsupp.zero_apply,
                show 2 * c.1 ≠ 2 ^ (k + 2) - a.1 by omega, ↓reduceIte, neg_zero]
            · simp only [heq, ↓reduceDIte, map_smul,
                Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
              have hiff : (⟨2 ^ (k + 2) - (a.1 + c.1), by omega⟩ : Fin (2 ^ (k + 1))) = c ↔
                  2 * c.1 = 2 ^ (k + 2) - a.1 := by rw [Fin.ext_iff]; dsimp only; omega
              by_cases h2c : 2 * c.1 = 2 ^ (k + 2) - a.1
              · have heq' : 2 ^ (k + 2) - (a.1 + c.1) = c.1 := by omega
                simp [h2c, heq']
              · simp [hiff.not.mpr h2c, h2c]
        have hpart2 : b.repr diffElem c = if 2 * c.1 = a.1 then (-1 : ℂ) ^ c.1 else 0 := by
          dsimp only [diffElem]
          by_cases hac : a = c
          · subst hac
            have hne : sdZero k ≠ a := fun h ↦ hc0 (congrArg Fin.val h).symm
            simp [hne, show 2 * a.1 ≠ a.1 by omega]
          · simp only [hac, ↓reduceIte]
            by_cases hlt : c.1 < a.1
            · simp only [hlt, ↓reduceDIte, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
                Finsupp.single_apply, smul_eq_mul]
              have hiff : (⟨a.1 - c.1, by omega⟩ : Fin (2 ^ (k + 1))) = c ↔ 2 * c.1 = a.1 := by
                rw [Fin.ext_iff]; dsimp only; omega
              simp [hiff]
            · simp only [hlt, ↓reduceDIte, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
                Finsupp.single_apply, smul_eq_mul]
              have hne : (⟨c.1 - a.1, by omega⟩ : Fin (2 ^ (k + 1))) ≠ c := fun h ↦ by
                have hv := Fin.ext_iff.mp h; dsimp only at hv; omega
              simp [hne, show 2 * c.1 ≠ a.1 by omega]
        rw [hpart1, hpart2]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsum_eq : ∑ c : Fin (2 ^ (k + 1)), (if 2 * c.1 = a.1 then (-1 : ℂ) ^ c.1 else 0) =
        ∑ c : Fin (2 ^ (k + 1)),
          (if 2 * c.1 = 2 ^ (k + 2) - a.1 then (-1 : ℂ) ^ c.1 else 0) := by
      refine Fintype.sum_equiv (sdRevEquiv k) _ _ fun c ↦ ?_
      have hiff : 2 * c.1 = a.1 ↔ 2 * (sdRevEquiv k c).1 = 2 ^ (k + 2) - a.1 := by
        change 2 * c.1 = a.1 ↔ 2 * (sdRevFun k c).1 = 2 ^ (k + 2) - a.1
        rw [sdRevFun_val]; split_ifs <;> omega
      by_cases h2c : 2 * c.1 = a.1
      · simp only [h2c, ↓reduceIte, hiff.mp h2c]
        have hc_ne : c.1 ≠ 0 := by omega
        have hval : (sdRevEquiv k c).1 = 2 ^ (k + 1) - c.1 := by
          change (sdRevFun k c).1 = _; rw [sdRevFun_val]; simp [hc_ne]
        rw [hval]
        have hevh : Even (2 ^ (k + 1) : ℕ) := ⟨2 ^ k, by ring⟩
        have hpow : (-1 : ℂ) ^ (2 ^ (k + 1) - c.1) * (-1 : ℂ) ^ c.1 = 1 := by
          rw [← pow_add, Nat.sub_add_cancel c.2.le]
          exact hevh.neg_one_pow
        have hsq : (-1 : ℂ) ^ c.1 * (-1 : ℂ) ^ c.1 = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℂ) ^ c.1 = ((-1 : ℂ) ^ (2 ^ (k + 1) - c.1) * (-1 : ℂ) ^ c.1) * (-1 : ℂ) ^ c.1 :=
            by rw [hpow, one_mul]
          _ = (-1 : ℂ) ^ (2 ^ (k + 1) - c.1) * ((-1 : ℂ) ^ c.1 * (-1 : ℂ) ^ c.1) := by ring
          _ = (-1 : ℂ) ^ (2 ^ (k + 1) - c.1) := by rw [hsq, mul_one]
      · simp [h2c, hiff.not.mp h2c]
    rw [hsum_eq, sub_self]

private theorem sdV_traceForm (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1)
    (a c : Fin (2 ^ (k + 1))) :
    traceForm (centerConj (SemidihedralGroup k)) (sdV k φ a) (sdV k φ c) =
      if a = c then
        (if a.1 = 0 then ((2 ^ (k + 1) : ℕ) : ℂ) else ((2 ^ (k + 2) : ℕ) : ℂ))
      else 0 := by
  let hZ : Subgroup.center (SemidihedralGroup k) ≤ Subgroup.center (SemidihedralGroup k) := le_rfl
  rw [traceForm_def, sdV_conj k φ hφ, smul_mul_assoc, map_smul, map_smul, smul_eq_mul]
  by_cases ha0 : a.1 = 0
  · have ha_eq : a = sdZero k := Fin.ext ha0
    subst ha_eq
    rw [sdV_zero k φ, (mem_phiIdeal_iff hZ φ).mp (sdV_mem k φ c), sdV_trace k φ hφ]
    by_cases hc0 : c.1 = 0
    · have hc_eq : c = sdZero k := Fin.ext hc0
      subst hc_eq; simp [sdZero]
    · have hne : sdZero k ≠ c := fun h ↦ hc0 (congrArg Fin.val h).symm
      simp [hc0, hne]
  · by_cases hc0 : c.1 = 0
    · have hc_eq : c = sdZero k := Fin.ext hc0
      subst hc_eq
      rw [sdV_zero k φ, mul_comm (sdV k φ a), (mem_phiIdeal_iff hZ φ).mp (sdV_mem k φ a),
        sdV_trace k φ hφ]
      have hne : a ≠ sdZero k := fun h ↦ ha0 (congrArg Fin.val h)
      simp [ha0, hne]
    · rw [sdV_mul k φ hφ ha0 hc0, map_add, map_add]
      have hq : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      have htr1 : LinearMap.trace ℂ
          (Subalgebra.center ℂ (MonoidAlgebra ℂ (SemidihedralGroup k)))
          (Algebra.lmul ℂ _ (sdSumTerm k φ a c)) = 0 := by
        dsimp only [sdSumTerm]
        by_cases hlt : a.1 + c.1 < 2 ^ (k + 1)
        · simp only [hlt, ↓reduceDIte, sdV_trace k φ hφ]; simp [ha0]
        · simp only [hlt, ↓reduceDIte]
          by_cases heq : a.1 + c.1 = 2 ^ (k + 1)
          · simp [heq]
          · simp only [heq, ↓reduceDIte, map_smul, sdV_trace k φ hφ]
            simp [show 2 ^ (k + 2) - (a.1 + c.1) ≠ 0 by omega]
      rw [htr1, zero_add]
      by_cases hac : a = c
      · subst hac
        simp only [sdDiffTerm, ↓reduceIte, map_smul, sdV_trace k φ hφ, sdZero, smul_eq_mul, ha0]
        have hsq : (-1 : ℂ) ^ a.1 * (-1 : ℂ) ^ a.1 = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℂ) ^ a.1 * (2 * (-1 : ℂ) ^ a.1 * ((2 ^ (k + 1) : ℕ) : ℂ)) =
              2 * ((-1 : ℂ) ^ a.1 * (-1 : ℂ) ^ a.1) * ((2 ^ (k + 1) : ℕ) : ℂ) := by ring
          _ = ((2 ^ (k + 2) : ℕ) : ℂ) := by rw [hsq, mul_one, hq]; push_cast; ring
      · simp only [sdDiffTerm, hac, ↓reduceIte]
        by_cases hlt : c.1 < a.1
        · simp only [hlt, ↓reduceDIte, map_smul, sdV_trace k φ hφ, smul_eq_mul]
          simp [show a.1 - c.1 ≠ 0 by omega]
        · have hgt : a.1 < c.1 := by
            have : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h); omega
          simp only [hlt, ↓reduceDIte, map_smul, sdV_trace k φ hφ, smul_eq_mul]
          simp [show c.1 - a.1 ≠ 0 by omega]

/-! ### 4. Evaluation of `γ_φ`, `c_φ`, `μ_φ`, and Proposition 4.6 (`\label{propsd}`) -/

/-- **Gramian determinant for `SemidihedralGroup k` and nontrivial `φ : Z →* ℂˣ`**:
`γ_φ(SemidihedralGroup k) = (2 ^ (k + 2)) ^ (2 ^ (k + 1)) / 2`. -/
theorem gammaPhi_semidihedralGroup (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1) :
    gammaPhi (le_refl (Subgroup.center (SemidihedralGroup k))) φ =
      ((2 : ℝ) ^ (k + 2)) ^ (2 ^ (k + 1)) / 2 := by
  classical
  let hZ : Subgroup.center (SemidihedralGroup k) ≤ Subgroup.center (SemidihedralGroup k) := le_rfl
  let _ : Fintype {u : ConjClasses (SemidihedralGroup k ⧸
      Subgroup.center (SemidihedralGroup k)) // orbitAnnZ hZ u ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let rep : ConjClasses (SemidihedralGroup k ⧸ Subgroup.center (SemidihedralGroup k)) →
      ConjClasses (SemidihedralGroup k) :=
    fun u ↦ sdRep k ((sdQuotEquiv k).symm u)
  have hrep : ∀ u, ConjClasses.map
      (QuotientGroup.mk' (Subgroup.center (SemidihedralGroup k))) (rep u) = u := fun u ↦
    (sdQuotEquiv k).apply_symm_apply u
  let eIdx := sdPhiEquiv k φ hφ
  have hv_eq : ∀ a : Fin (2 ^ (k + 1)), phiBasisVec hZ φ rep (eIdx a) = sdV k φ a := fun a ↦ by
    have hsymm : (sdQuotEquiv k).symm (sdQuotClass k (Sum.inl a)) = Sum.inl a :=
      (sdQuotEquiv k).symm_apply_apply (Sum.inl a)
    rw [phiBasisVec_apply]
    change centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ)
      (sdRep k ((sdQuotEquiv k).symm (sdQuotClass k (Sum.inl a)))) = sdV k φ a
    rw [hsymm]; rfl
  rw [gammaPhi_eq_gramDet_of_reps hZ φ rep hrep,
    ← gramDet_reindex (centerConj (SemidihedralGroup k)) (phiBasisVec hZ φ rep) eIdx,
    gramDet_def]
  have hmat : gramMatrix (centerConj (SemidihedralGroup k)) (phiBasisVec hZ φ rep ∘ eIdx) =
      Matrix.diagonal (fun a : Fin (2 ^ (k + 1)) ↦
        if a.1 = 0 then ((2 ^ (k + 1) : ℕ) : ℂ) else ((2 ^ (k + 2) : ℕ) : ℂ)) := by
    ext a c
    rw [gramMatrix_apply, Function.comp_apply, Function.comp_apply, hv_eq, hv_eq,
      sdV_traceForm k φ hφ, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_diagonal]
  have hmem0 : sdZero k ∈ (Finset.univ : Finset (Fin (2 ^ (k + 1)))) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem0]
  have hval0 : (if (sdZero k).1 = 0 then ((2 ^ (k + 1) : ℕ) : ℂ) else ((2 ^ (k + 2) : ℕ) : ℂ)) =
      ((2 ^ (k + 1) : ℕ) : ℂ) := by simp [sdZero]
  rw [hval0]
  have herase : ∏ a ∈ (Finset.univ : Finset (Fin (2 ^ (k + 1)))).erase (sdZero k),
      (if a.1 = 0 then ((2 ^ (k + 1) : ℕ) : ℂ) else ((2 ^ (k + 2) : ℕ) : ℂ)) =
      (((2 ^ (k + 2) : ℕ) : ℂ)) ^ (2 ^ (k + 1) - 1) := by
    have hcongr : ∀ a ∈ (Finset.univ : Finset (Fin (2 ^ (k + 1)))).erase (sdZero k),
        (if a.1 = 0 then ((2 ^ (k + 1) : ℕ) : ℂ) else ((2 ^ (k + 2) : ℕ) : ℂ)) =
          ((2 ^ (k + 2) : ℕ) : ℂ) := fun a ha ↦ by
      have hne : a.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [hne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem hmem0,
      Finset.card_univ, Fintype.card_fin]
  rw [herase]
  have hhpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hcomb : ((2 ^ (k + 1) : ℕ) : ℂ) * (((2 ^ (k + 2) : ℕ) : ℂ)) ^ (2 ^ (k + 1) - 1) =
      ((((2 : ℝ) ^ (k + 2)) ^ (2 ^ (k + 1)) / 2 : ℝ) : ℂ) := by
    push_cast
    have hhalf : (2 : ℂ) ^ (k + 1) = (2 : ℂ) ^ (k + 2) / 2 := by
      rw [pow_succ (2 : ℂ) (k + 1)]; ring
    rw [hhalf, div_mul_eq_mul_div, ← pow_succ', Nat.sub_add_cancel hhpos]
  rw [hcomb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Centralizer factor for `SemidihedralGroup k` and nontrivial `φ : Z →* ℂˣ`**:
`c_φ(SemidihedralGroup k) = 2 * (2 ^ (k + 2)) ^ (2 ^ (k + 1))`. -/
theorem cPhi_semidihedralGroup (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1) :
    cPhi (le_refl (Subgroup.center (SemidihedralGroup k))) φ =
      2 * (2 ^ (k + 2)) ^ (2 ^ (k + 1)) := by
  let hZ : Subgroup.center (SemidihedralGroup k) ≤ Subgroup.center (SemidihedralGroup k) := le_rfl
  let _ : Fintype {u : ConjClasses (SemidihedralGroup k ⧸
      Subgroup.center (SemidihedralGroup k)) // orbitAnnZ hZ u ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let eIdx := sdPhiEquiv k φ hφ
  rw [cPhi_eq_prod, ← Equiv.prod_comp eIdx]
  have hfactor : ∀ a : Fin (2 ^ (k + 1)),
      orbitCentralizerCard hZ (eIdx a).1 /
          (Nat.card (Subgroup.center (SemidihedralGroup k)) /
            Nat.card (orbitAnnZ hZ (eIdx a).1)) =
        if a.1 = 0 then 2 * 2 ^ (k + 2) else 2 ^ (k + 2) := fun a ↦ by
    change orbitCentralizerCard hZ (sdQuotClass k (Sum.inl a)) /
      (Nat.card (Subgroup.center (SemidihedralGroup k)) /
        Nat.card (orbitAnnZ hZ (sdQuotClass k (Sum.inl a)))) = _
    rw [sd_orbitAnnZ k (Sum.inl a), Subgroup.card_bot, Nat.div_one,
      SemidihedralGroup.natCard_center k, sdQuotClass, orbitCentralizerCard_map_mk, sdRep,
      SemidihedralGroup.nat_card k]
    by_cases ha0 : a.1 = 0
    · simp only [ha0, ↓reduceIte, Nat.cast_zero, card_conjClass_sdBase_of_eq (mul_zero _),
        Nat.div_one]
      have hpow : 2 ^ (k + 4) = 2 * (2 * 2 ^ (k + 2)) := by ring
      omega
    · have hne : sdU k * (a.1 : ZMod (2 ^ (k + 3))) ≠ (a.1 : ZMod (2 ^ (k + 3))) :=
        sdU_mul_ne_self_of_pos_lt_h (by omega) a.2
      simp only [ha0, ↓reduceIte, card_conjClass_sdBase_of_ne hne]
      have hpow : 2 ^ (k + 4) = 4 * 2 ^ (k + 2) := by ring
      omega
  simp_rw [hfactor]
  have hmem0 : sdZero k ∈ (Finset.univ : Finset (Fin (2 ^ (k + 1)))) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem0]
  have hval0 : (if (sdZero k).1 = 0 then 2 * 2 ^ (k + 2) else 2 ^ (k + 2)) = 2 * 2 ^ (k + 2) := by
    simp [sdZero]
  rw [hval0]
  have herase : ∏ a ∈ (Finset.univ : Finset (Fin (2 ^ (k + 1)))).erase (sdZero k),
      (if a.1 = 0 then 2 * 2 ^ (k + 2) else 2 ^ (k + 2)) =
      (2 ^ (k + 2)) ^ (2 ^ (k + 1) - 1) := by
    have hcongr : ∀ a ∈ (Finset.univ : Finset (Fin (2 ^ (k + 1)))).erase (sdZero k),
        (if a.1 = 0 then 2 * 2 ^ (k + 2) else 2 ^ (k + 2)) = 2 ^ (k + 2) := fun a ha ↦ by
      have hne : a.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [hne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem hmem0,
      Finset.card_univ, Fintype.card_fin]
  rw [herase, mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]

/-- For any nontrivial central character `φ : Z(SemidihedralGroup k) →* ℂˣ`,
`μ_φ(SemidihedralGroup k) = 1 / 4`. -/
theorem muPhi_semidihedralGroup (k : ℕ)
    (φ : Subgroup.center (SemidihedralGroup k) →* ℂˣ) (hφ : φ ≠ 1) :
    muPhi (le_refl (Subgroup.center (SemidihedralGroup k))) φ = 1 / 4 := by
  rw [muPhi_def, gammaPhi_semidihedralGroup k φ hφ, cPhi_semidihedralGroup k φ hφ]
  have hpos : ((2 : ℝ) ^ (k + 2)) ^ (2 ^ (k + 1)) ≠ 0 := by positivity
  push_cast
  field_simp [hpos]
  norm_num

/-- **Proposition 4.6 (`\label{propsd}`, lines 1769–1771, 1806–1808)**:
for every `k : ℕ` (corresponding to `n = k + 4 ≥ 4`),
`h(SemidihedralGroup k) = 2 ^ (2 * (k + 2))`. -/
theorem haradaNumber_semidihedralGroup (k : ℕ) :
    Group.haradaNumber (SemidihedralGroup k) = (2 : ℚ) ^ (2 * (k + 2)) := by
  set Z := Subgroup.center (SemidihedralGroup k)
  have hZcard : Nat.card Z = 2 := SemidihedralGroup.natCard_center k
  have _ : IsMulCommutative Z :=
    ⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1)⟩⟩
  have hcard_hom : 1 < Nat.card (Z →* ℂˣ) := by
    rw [natCard_monoidHom_units_eq Z, hZcard]
    omega
  have _ : Nontrivial (Z →* ℂˣ) := Finite.one_lt_card_iff_nontrivial.mp hcard_hom
  obtain ⟨φ, hφ⟩ := exists_ne (1 : Z →* ℂˣ)
  have hmu : muVal (SemidihedralGroup k) =
      (2 : ℝ) ^ (2 * orbitIndexCard (le_refl Z) Z) * muVal (SemidihedralGroup k ⧸ Z) *
        ∏ a ∈ Finset.Ico 1 2, muPhi (le_refl Z) (φ ^ a) :=
    muVal_eq_prime_pow_mul_prod_Ico (le_refl Z) Nat.prime_two hZcard φ hφ
  have hico : Finset.Ico 1 2 = {1} := by decide
  rw [hico, Finset.prod_singleton, pow_one,
    orbitIndexCard_center_semidihedralGroup k,
    muPhi_semidihedralGroup k φ hφ,
    muVal_congr (SemidihedralGroup.quotientCenterMulEquiv k),
    muVal_eq_haradaNumber_sq, muVal_eq_haradaNumber_sq] at hmu
  have hdih : Group.haradaNumber (DihedralGroup (2 ^ (k + 2))) = (2 : ℚ) ^ (2 * k + 2) := by
    have hpos : 0 < 2 ^ (k + 2) := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    have heven : Even (2 ^ (k + 2)) := ⟨2 ^ (k + 1), by ring⟩
    rw [haradaNumber_dihedralGroup_of_even hpos heven]
    push_cast
    have h1 : ((2 : ℚ) ^ (k + 2)) ^ 2 = 4 * (2 : ℚ) ^ (2 * k + 2) := by
      rw [← pow_mul, show (k + 2) * 2 = 2 + (2 * k + 2) by omega, pow_add]; norm_num
    rw [h1]; ring
  rw [hdih] at hmu
  have hsq : (Group.haradaNumber (SemidihedralGroup k) : ℝ) ^ 2 =
      (((2 : ℚ) ^ (2 * (k + 2)) : ℚ) : ℝ) ^ 2 := by
    rw [hmu]
    push_cast
    have h1 : (2 : ℝ) ^ (2 * (k + 2)) = 4 * (2 : ℝ) ^ (2 * k + 2) := by
      rw [show 2 * (k + 2) = 2 + (2 * k + 2) by omega, pow_add]; norm_num
    rw [h1]; ring
  have hnn1 : (0 : ℝ) ≤ (Group.haradaNumber (SemidihedralGroup k) : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos (SemidihedralGroup k)).le
  have hnn2 : (0 : ℝ) ≤ (((2 : ℚ) ^ (2 * (k + 2)) : ℚ) : ℝ) := by positivity
  have hreal : (Group.haradaNumber (SemidihedralGroup k) : ℝ) =
      (((2 : ℚ) ^ (2 * (k + 2)) : ℚ) : ℝ) := by
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq]
  exact_mod_cast hreal

/-- **Proposition 4.6 (`\label{propsd}`), commutator-order form**:
for every `k : ℕ`, `h(SemidihedralGroup k) = |[SD_k, SD_k]| ^ 2`. -/
theorem haradaNumber_semidihedralGroup_eq_card_commutator_sq (k : ℕ) :
    Group.haradaNumber (SemidihedralGroup k) =
      (Nat.card (commutator (SemidihedralGroup k)) : ℚ) ^ 2 := by
  rw [haradaNumber_semidihedralGroup k, SemidihedralGroup.natCard_commutator k]
  push_cast
  rw [← pow_mul, mul_comm]

/-- Harada–Chigira divisibility for all semidihedral $2$-groups `SemidihedralGroup k`:
`|[SD_k, SD_k]|` divides `h(SD_k)`. -/
theorem card_commutator_dvd_haradaNumber_semidihedralGroup (k : ℕ) :
    ∃ n : ℤ, Group.haradaNumber (SemidihedralGroup k) =
      (Nat.card (commutator (SemidihedralGroup k)) : ℚ) * n := by
  refine ⟨(Nat.card (commutator (SemidihedralGroup k)) : ℤ), ?_⟩
  rw [haradaNumber_semidihedralGroup_eq_card_commutator_sq k]
  push_cast
  ring

end SemidihedralGroupHarada

end Papers.arxiv_2408_16242
