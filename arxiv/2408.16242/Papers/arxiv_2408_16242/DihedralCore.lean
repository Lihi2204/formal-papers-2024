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

public import Papers.arxiv_2408_16242.CentralBasis
public import Papers.arxiv_2408_16242.DihedralOdd

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 4.2 (Part 2): Dihedral Groups `n = 4 * q` (`q ≥ 2`) Core Invariants

This module re-exports `Papers.«arxiv-2408.16242».DihedralOdd` (odd and `n ≡ 2 (mod 4)` cases of
Proposition 4.2, `\label{prop4-222}`) and formalizes the `n = 4 * q` (`q ≥ 2`, lines 1442–1525)
central-quotient, stabilizer, scaling-factor, and faithful-character invariants of Toshiyuki Abe,
*Harada's conjecture II and Gramian determinants* (`arXiv:2408.16242v1`):

* Order-2 center $Z = Z(D_{8q}) = \langle r(2q) \rangle$ and quotient isomorphism
  $D_{8q} / Z \cong D_{4q}$.
* $Z$-stabilizer count $|I(D_{8q} : Z)_Z| = 3$ and scaling factor $\kappa_Z(D_{8q}) = 8$.
* For the unique nontrivial character $\phi : Z \to^* \mathbb{C}^\times$ ($\phi \neq 1$),
  multiplication rules in $e_\phi Z(\mathbb{C}[D_{8q}])$, trace formulas, diagonal Gramian matrix,
  $\gamma_\phi(D_{8q}) = 2^{q-1} q^q$, $c_\phi(D_{8q}) = 2^{q+1} q^q$, and
  $\mu_\phi(D_{8q}) = 1/4$ (equation `(4.6)`, `\label{eqn4-13}`).

## Main declarations

* `Papers.«arxiv-2408.16242».dihedralQuotCenterMulEquiv`:
  $D_{8q} / Z(D_{8q}) \simeq^* D_{4q}$ for $q \ge 2$.
* `Papers.«arxiv-2408.16242».orbitIndexCard_center_dihedralGroup_four_mul`:
  $|I(D_{8q} : Z)_Z| = 3$.
* `Papers.«arxiv-2408.16242».kappa_center_dihedralGroup_four_mul`:
  $\kappa_Z(D_{8q}) = 8$.
* `Papers.«arxiv-2408.16242».gammaPhi_dihedralGroup_four_mul`:
  $\gamma_\phi(D_{8q}) = 2^{q-1} q^q$.
* `Papers.«arxiv-2408.16242».cPhi_dihedralGroup_four_mul`:
  $c_\phi(D_{8q}) = 2^{q+1} q^q$.
* `Papers.«arxiv-2408.16242».muPhi_dihedralGroup_four_mul`:
  equation `(4.6)` (`\label{eqn4-13}`), $\mu_\phi(D_{8q}) = 1/4$.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`), Section 4.2 (lines 1442–1525):
  * Central quotient, $|I(G : Z)_Z| = 3$, $\kappa_Z(G) = 8$: lines 1462, 1476, 1521.
  * Faithful character $\gamma_\phi$, $c_\phi$, and equation `(4.6)` (`\label{eqn4-13}`):
    lines 1483–1517.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix

/-! ### Case 3: `n = 4 * q` (`q ≥ 2`) — center, quotient, stabilizers, and faithful `μ_φ` -/

section FourMulDihedral

private theorem four_mul_center_eq_zpowers {q : ℕ} (hq : 2 ≤ q) :
    Subgroup.center (DihedralGroup (4 * q)) =
      Subgroup.zpowers (DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q))) := by
  rw [DihedralGroup.center_eq_closure_of_even_ne_two ⟨2 * q, by omega⟩ (by omega),
    show 4 * q / 2 = 2 * q by omega]

private theorem r_two_mul_orderOf {q : ℕ} (hq : 2 ≤ q) :
    orderOf (DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q))) = 2 := by
  have : NeZero (4 * q) := ⟨by omega⟩
  rw [DihedralGroup.orderOf_r, ZMod.val_natCast_of_lt (by omega),
    Nat.gcd_eq_right ⟨2, by ring⟩]
  exact Nat.div_eq_of_eq_mul_left (by omega) (by ring)

private theorem mem_center_four_mul_iff {q : ℕ} (hq : 2 ≤ q) (g : DihedralGroup (4 * q)) :
    g ∈ Subgroup.center (DihedralGroup (4 * q)) ↔
      g = 1 ∨ g = DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)) := by
  have : NeZero (4 * q) := ⟨by omega⟩
  rw [four_mul_center_eq_zpowers hq, Subgroup.mem_zpowers_iff]
  set z : DihedralGroup (4 * q) := DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q))
  have hz2 : z ^ (2 : ℤ) = 1 := by
    change z ^ (2 : ℕ) = 1
    rw [sq, DihedralGroup.r_mul_r, DihedralGroup.one_def]
    congr 1
    rw [← Nat.cast_add, show 2 * q + 2 * q = 4 * q by omega, ZMod.natCast_self]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Int.emod_two_eq_zero_or_one k with hk | hk
    · left; rw [show k = 2 * (k / 2) by omega, zpow_mul, hz2, one_zpow]
    · right; rw [show k = 2 * (k / 2) + 1 by omega, zpow_add, zpow_mul, hz2, one_zpow, one_mul,
        zpow_one]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero z⟩
    · exact ⟨1, zpow_one z⟩

private theorem r_two_mul_ne_one {q : ℕ} (hq : 2 ≤ q) :
    DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)) ≠ (1 : DihedralGroup (4 * q)) := by
  rw [DihedralGroup.one_def, ne_eq, DihedralGroup.r.injEq]
  exact zmod_natCast_ne_zero (by omega) (by omega)

private theorem card_center_four_mul {q : ℕ} (hq : 2 ≤ q) :
    Nat.card (Subgroup.center (DihedralGroup (4 * q))) = 2 := by
  rw [four_mul_center_eq_zpowers hq, Nat.card_zpowers, r_two_mul_orderOf hq]

private theorem center_four_mul_ne_bot {q : ℕ} (hq : 2 ≤ q) :
    Subgroup.center (DihedralGroup (4 * q)) ≠ ⊥ := by
  intro h
  have hmem : DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)) ∈
      Subgroup.center (DihedralGroup (4 * q)) := (mem_center_four_mul_iff hq _).mpr (Or.inr rfl)
  rw [h, Subgroup.mem_bot] at hmem
  exact r_two_mul_ne_one hq hmem

/-- Quotient isomorphism
`DihedralGroup (4 * q) ⧸ Z(DihedralGroup (4 * q)) ≃* DihedralGroup (2 * q)` for `q ≥ 2`. -/
noncomputable def dihedralQuotCenterMulEquiv {q : ℕ} (hq : 2 ≤ q) :
    DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q)) ≃* DihedralGroup (2 * q) := by
  have : NeZero (4 * q) := ⟨by omega⟩
  have : NeZero (2 * q) := ⟨by omega⟩
  let cast : ZMod (4 * q) →+* ZMod (2 * q) :=
    ZMod.castHom (show 2 * q ∣ 4 * q from ⟨2, by ring⟩) (ZMod (2 * q))
  let π : DihedralGroup (4 * q) →* DihedralGroup (2 * q) :=
    { toFun := fun g ↦ match g with
        | DihedralGroup.r i => DihedralGroup.r (cast i)
        | DihedralGroup.sr i => DihedralGroup.sr (cast i)
      map_one' := by change DihedralGroup.r (cast 0) = 1; rw [map_zero, DihedralGroup.r_zero]
      map_mul' := fun x y ↦ by cases x <;> cases y <;> simp [map_add, map_sub] }
  have hker : π.ker = Subgroup.center (DihedralGroup (4 * q)) := by
    ext g
    rw [MonoidHom.mem_ker, mem_center_four_mul_iff hq]
    cases g with
    | r i =>
      simp only [π, MonoidHom.coe_mk, OneHom.coe_mk, DihedralGroup.one_def, DihedralGroup.r.injEq]
      have hcast : cast i = 0 ↔ (2 * q) ∣ i.val := by
        have h1 : cast i = (i.val : ZMod (2 * q)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val i]
          exact map_natCast cast i.val
        rw [h1, ZMod.natCast_eq_zero_iff]
      rw [hcast]
      constructor
      · rintro ⟨k, hk⟩
        have hi : i.val < 4 * q := i.val_lt
        have hk2 : k = 0 ∨ k = 1 := by
          by_contra hk'
          have : 2 ≤ k := by omega
          nlinarith
        rcases hk2 with rfl | rfl
        · left; rw [← ZMod.natCast_zmod_val i, hk]; simp
        · right; rw [← ZMod.natCast_zmod_val i, hk]; simp [mul_comm]
      · rintro (rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by rw [ZMod.val_natCast_of_lt (by omega)]; ring⟩
    | sr i =>
      simp only [π, MonoidHom.coe_mk, OneHom.coe_mk, DihedralGroup.one_def, reduceCtorEq, false_iff,
        not_or]
      exact ⟨by simp, by simp⟩
  have hsurj : Function.Surjective π := fun y ↦ by
    cases y with
    | r a =>
      refine ⟨DihedralGroup.r (a.val : ZMod (4 * q)), ?_⟩
      change DihedralGroup.r (cast (a.val : ZMod (4 * q))) = DihedralGroup.r a
      rw [map_natCast, ZMod.natCast_zmod_val]
    | sr a =>
      refine ⟨DihedralGroup.sr (a.val : ZMod (4 * q)), ?_⟩
      change DihedralGroup.sr (cast (a.val : ZMod (4 * q))) = DihedralGroup.sr a
      rw [map_natCast, ZMod.natCast_zmod_val]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective π hsurj)

private abbrev FourMulQuotIdx (q : ℕ) : Type := Fin q ⊕ Fin 3

private def fourMulRep (q : ℕ) : FourMulQuotIdx q → ConjClasses (DihedralGroup (4 * q))
  | Sum.inl a => ConjClasses.mk (DihedralGroup.r (a.1 : ZMod (4 * q)))
  | Sum.inr ⟨0, _⟩ => ConjClasses.mk (DihedralGroup.r (q : ZMod (4 * q)))
  | Sum.inr ⟨1, _⟩ => ConjClasses.mk (DihedralGroup.sr 0)
  | Sum.inr ⟨2, _⟩ => ConjClasses.mk (DihedralGroup.sr 1)

private def fourMulQuotClass (q : ℕ) :
    FourMulQuotIdx q →
      ConjClasses (DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q))) :=
  fun x ↦ ConjClasses.map (QuotientGroup.mk' (Subgroup.center (DihedralGroup (4 * q))))
    (fourMulRep q x)

private theorem fourMulQuotClass_bijective {q : ℕ} (hq : 2 ≤ q) :
    Function.Bijective (fourMulQuotClass q) := by
  have : NeZero (4 * q) := ⟨by omega⟩
  have : NeZero (2 * q) := ⟨by omega⟩
  let _ : Fintype (ConjClasses (DihedralGroup (4 * q) ⧸
      Subgroup.center (DihedralGroup (4 * q)))) := Fintype.ofFinite _
  let z : Subgroup.center (DihedralGroup (4 * q)) :=
    ⟨DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)), (mem_center_four_mul_iff hq _).mpr (Or.inr rfl)⟩
  have hmap_eq : ∀ C₁ C₂ : ConjClasses (DihedralGroup (4 * q)),
      ConjClasses.map (QuotientGroup.mk' (Subgroup.center (DihedralGroup (4 * q)))) C₁ =
        ConjClasses.map (QuotientGroup.mk' (Subgroup.center (DihedralGroup (4 * q)))) C₂ ↔
        C₁ = C₂ ∨ zMulClass (le_refl _) z C₁ = C₂ := fun C₁ C₂ ↦ by
    rw [map_mk_eq_iff_exists_zMulClass (le_refl _)]
    constructor
    · rintro ⟨w, rfl⟩
      rcases (mem_center_four_mul_iff hq w.1).mp w.2 with hw | hw
      · left; rw [show w = 1 from Subtype.ext hw, zMulClass_one]
      · right; rw [show w = z from Subtype.ext hw]
    · rintro (rfl | rfl)
      · exact ⟨1, zMulClass_one (le_refl _) C₁⟩
      · exact ⟨z, rfl⟩
  have hrot_mod : ∀ a b : ℕ, a ≤ q → b ≤ q →
      (ConjClasses.mk (DihedralGroup.r (a : ZMod (4 * q))) =
          ConjClasses.mk (DihedralGroup.r (b : ZMod (4 * q))) ∨
        zMulClass (le_refl _) z (ConjClasses.mk (DihedralGroup.r (a : ZMod (4 * q)))) =
          ConjClasses.mk (DihedralGroup.r (b : ZMod (4 * q)))) → a = b := by
    intro a b ha hb h
    rw [zMulClass_mk, DihedralGroup.r_mul_r] at h
    simp only [ConjClasses.mk_eq_mk_iff_isConj, dihedral_isConj_r_iff] at h
    rcases h with (h | h) | (h | h)
    · exact (zmod_natCast_injOn (by omega) (by omega) h).symm
    · have h0 : ((b + a : ℕ) : ZMod (4 * q)) = 0 := by
        rw [Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h
      have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp h0) (by omega)
      omega
    · have h1 : ((2 * q + a : ℕ) : ZMod (4 * q)) = (b : ZMod (4 * q)) := by
        rw [Nat.cast_add]; exact h.symm
      have := zmod_natCast_injOn (by omega) (by omega) h1
      omega
    · have h0 : ((b + (2 * q + a) : ℕ) : ZMod (4 * q)) = 0 := by
        rw [Nat.cast_add, Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp h0
      have hge := Nat.le_of_dvd (by omega) hdvd
      omega
  have hr_sr : ∀ (i j : ZMod (4 * q)),
      ¬ (ConjClasses.mk (DihedralGroup.r i) = ConjClasses.mk (DihedralGroup.sr j) ∨
        zMulClass (le_refl _) z (ConjClasses.mk (DihedralGroup.r i)) =
          ConjClasses.mk (DihedralGroup.sr j)) := fun i j h ↦ by
    rw [zMulClass_mk, DihedralGroup.r_mul_r] at h
    simp only [ConjClasses.mk_eq_mk_iff_isConj] at h
    rcases h with h | h <;> exact dihedral_not_isConj_r_sr _ _ h
  have hsr_01 : ¬ (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (4 * q))) =
        ConjClasses.mk (DihedralGroup.sr 1) ∨
      zMulClass (le_refl _) z (ConjClasses.mk (DihedralGroup.sr 0)) =
        ConjClasses.mk (DihedralGroup.sr 1)) := by
    let p : ZMod (4 * q) →+* ZMod 2 :=
      ZMod.castHom (show 2 ∣ 4 * q from ⟨2 * q, by ring⟩) (ZMod 2)
    have hp2 : p 2 = 0 := by
      change ZMod.castHom _ (ZMod 2) ((2 : ℕ) : ZMod (4 * q)) = 0
      rw [map_natCast]; decide
    rw [zMulClass_mk, DihedralGroup.r_mul_sr]
    simp only [ConjClasses.mk_eq_mk_iff_isConj, dihedral_isConj_sr_iff]
    rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · have h := congrArg p hk; simp [hp2] at h
    · have h := congrArg p hk; simp [hp2] at h
  have hinj : Function.Injective (fourMulQuotClass q) := by
    intro x y hxy
    rw [fourMulQuotClass, fourMulQuotClass, hmap_eq] at hxy
    have hsym : ∀ C₁ C₂, C₁ = C₂ ∨ zMulClass (le_refl _) z C₁ = C₂ →
        C₂ = C₁ ∨ zMulClass (le_refl _) z C₂ = C₁ := fun C₁ C₂ h ↦ by
      rw [← hmap_eq, eq_comm, hmap_eq] at h; exact h
    rcases x with a | ⟨i, hi⟩ <;> rcases y with b | ⟨j, hj⟩
    · exact congrArg Sum.inl (Fin.ext (hrot_mod a.1 b.1 a.2.le b.2.le hxy))
    · interval_cases j
      · exact absurd (hrot_mod a.1 q a.2.le le_rfl hxy) (by omega)
      · exact absurd hxy (hr_sr _ _)
      · exact absurd hxy (hr_sr _ _)
    · interval_cases i
      · exact absurd (hrot_mod q b.1 le_rfl b.2.le hxy) (by omega)
      · exact absurd (hsym _ _ hxy) (hr_sr _ _)
      · exact absurd (hsym _ _ hxy) (hr_sr _ _)
    · interval_cases i <;> interval_cases j
      · rfl
      · exact absurd hxy (hr_sr _ _)
      · exact absurd hxy (hr_sr _ _)
      · exact absurd (hsym _ _ hxy) (hr_sr _ _)
      · rfl
      · exact absurd hxy hsr_01
      · exact absurd (hsym _ _ hxy) (hr_sr _ _)
      · exact absurd (hsym _ _ hxy) hsr_01
      · rfl
  refine (Fintype.bijective_iff_injective_and_card (fourMulQuotClass q)).mpr ⟨hinj, ?_⟩
  have hcardQ : Nat.card (ConjClasses (DihedralGroup (4 * q) ⧸
      Subgroup.center (DihedralGroup (4 * q)))) = q + 3 := by
    rw [Nat.card_congr (dihedralQuotCenterMulEquiv hq).conjClassesEquiv,
      DihedralGroup.card_conjClasses_even (by omega)]
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcardQ, Nat.card_eq_fintype_card]
  simp

private noncomputable def fourMulQuotEquiv {q : ℕ} (hq : 2 ≤ q) :
    FourMulQuotIdx q ≃
      ConjClasses (DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q))) :=
  Equiv.ofBijective (fourMulQuotClass q) (fourMulQuotClass_bijective hq)

private theorem fourMul_orbitAnnZ {q : ℕ} (hq : 2 ≤ q) (x : FourMulQuotIdx q) :
    orbitAnnZ (le_refl (Subgroup.center (DihedralGroup (4 * q)))) (fourMulQuotClass q x) =
      match x with
      | Sum.inl _ => ⊥
      | Sum.inr _ => Subgroup.center (DihedralGroup (4 * q)) := by
  have : NeZero (4 * q) := ⟨by omega⟩
  rw [fourMulQuotClass, orbitAnnZ_map_mk]
  ext g
  rw [mem_annZ_iff]
  rcases x with a | ⟨i, hi⟩
  · simp only [Subgroup.mem_bot]
    constructor
    · rintro ⟨hgZ, hgC⟩
      rcases (mem_center_four_mul_iff hq g).mp hgZ with rfl | rfl
      · rfl
      · exfalso
        rw [fourMulRep, zMulClass_mk, DihedralGroup.r_mul_r, ConjClasses.mk_eq_mk_iff_isConj,
          dihedral_isConj_r_iff] at hgC
        rcases hgC with h | h
        · exact zmod_natCast_ne_zero (n := 4 * q) (k := 2 * q) (by omega) (by omega)
            (by linear_combination -h)
        · have hsum : ((a.1 + (2 * q + a.1) : ℕ) : ZMod (4 * q)) = 0 := by
            rw [Nat.cast_add, Nat.cast_add]; exact add_eq_zero_iff_eq_neg.mpr h
          exact zmod_natCast_ne_zero (by omega) (by omega) hsum
    · rintro rfl; exact ⟨(Subgroup.center _).one_mem, zMulClass_one (le_refl _) _⟩
  · constructor
    · exact fun ⟨hgZ, _⟩ ↦ hgZ
    · intro hgZ
      refine ⟨hgZ, ?_⟩
      rcases (mem_center_four_mul_iff hq g).mp hgZ with rfl | rfl
      · exact zMulClass_one (le_refl _) _
      · interval_cases i
        · rw [fourMulRep, zMulClass_mk, DihedralGroup.r_mul_r, ConjClasses.mk_eq_mk_iff_isConj,
            dihedral_isConj_r_iff]
          right
          refine eq_neg_iff_add_eq_zero.mpr ?_
          rw [← Nat.cast_add, ← Nat.cast_add, show q + (2 * q + q) = 4 * q by omega,
            ZMod.natCast_self]
        · rw [fourMulRep, zMulClass_mk, DihedralGroup.r_mul_sr, ConjClasses.mk_eq_mk_iff_isConj,
            dihedral_isConj_sr_iff]
          refine ⟨(q : ZMod (4 * q)), ?_⟩
          rw [Nat.cast_mul, Nat.cast_ofNat]; ring
        · rw [fourMulRep, zMulClass_mk, DihedralGroup.r_mul_sr, ConjClasses.mk_eq_mk_iff_isConj,
            dihedral_isConj_sr_iff]
          refine ⟨(q : ZMod (4 * q)), ?_⟩
          rw [Nat.cast_mul, Nat.cast_ofNat]; ring

/-- For `G = DihedralGroup (4 * q)` (`q ≥ 2`), `|I(G : Z)_Z| = 3`. -/
theorem orbitIndexCard_center_dihedralGroup_four_mul {q : ℕ} (hq : 2 ≤ q) :
    orbitIndexCard (le_refl (Subgroup.center (DihedralGroup (4 * q))))
      (Subgroup.center (DihedralGroup (4 * q))) = 3 := by
  set Z := Subgroup.center (DihedralGroup (4 * q))
  have hinv_inr : ∀ u : ConjClasses (DihedralGroup (4 * q) ⧸ Z),
      orbitAnnZ (le_refl Z) u = Z →
        ∃ i : Fin 3, (fourMulQuotEquiv hq).symm u = Sum.inr i := fun u hu ↦ by
    cases h : (fourMulQuotEquiv hq).symm u with
    | inr i => exact ⟨i, rfl⟩
    | inl a =>
      have hu' : u = fourMulQuotClass q (Sum.inl a) := (fourMulQuotEquiv hq).symm_apply_eq.mp h
      rw [hu', fourMul_orbitAnnZ hq (Sum.inl a)] at hu
      exact absurd hu.symm (center_four_mul_ne_bot hq)
  rw [orbitIndexCard_def]
  let e : Fin 3 ≃ {u : ConjClasses (DihedralGroup (4 * q) ⧸ Z) // orbitAnnZ (le_refl Z) u = Z} :=
    { toFun := fun i ↦ ⟨fourMulQuotClass q (Sum.inr i), fourMul_orbitAnnZ hq (Sum.inr i)⟩
      invFun := fun u ↦ (hinv_inr u.1 u.2).choose
      left_inv := fun i ↦ by
        have hspec := (hinv_inr _ (fourMul_orbitAnnZ hq (Sum.inr i))).choose_spec
        have hsymm : (fourMulQuotEquiv hq).symm (fourMulQuotClass q (Sum.inr i)) = Sum.inr i :=
          (fourMulQuotEquiv hq).symm_apply_apply (Sum.inr i)
        exact Sum.inr.inj (hspec.symm.trans hsymm)
      right_inv := fun u ↦ Subtype.ext
        ((fourMulQuotEquiv hq).symm_apply_eq.mp (hinv_inr u.1 u.2).choose_spec).symm }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For `G = DihedralGroup (4 * q)` (`q ≥ 2`), `κ_Z(G) = 8`. -/
theorem kappa_center_dihedralGroup_four_mul {q : ℕ} (hq : 2 ≤ q) :
    kappa (le_refl (Subgroup.center (DihedralGroup (4 * q))))
      (Subgroup.center (DihedralGroup (4 * q))) = 8 := by
  have : NeZero (4 * q) := ⟨by omega⟩
  rw [kappa_of_prime_card (le_refl _) Nat.prime_two (card_center_four_mul hq),
    orbitIndexCard_center_dihedralGroup_four_mul hq]
  norm_num

private theorem nontrivial_char_val_z {q : ℕ} (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1) :
    (φ ⟨DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)),
      (mem_center_four_mul_iff hq _).mpr (Or.inr rfl)⟩ : ℂ) = -1 := by
  have : NeZero (4 * q) := ⟨by omega⟩
  set z : Subgroup.center (DihedralGroup (4 * q)) :=
    ⟨DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)), (mem_center_four_mul_iff hq _).mpr (Or.inr rfl)⟩
  have hz2 : z * z = 1 := by
    apply Subtype.ext
    change DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)) *
      DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)) = 1
    rw [DihedralGroup.r_mul_r, DihedralGroup.one_def]
    congr 1
    rw [← Nat.cast_add, show 2 * q + 2 * q = 4 * q by omega, ZMod.natCast_self]
  have hsq : (φ z : ℂ) ^ 2 = 1 := by
    have h1 : ((φ z * φ z : ℂˣ) : ℂ) = 1 := by rw [← map_mul, hz2, map_one, Units.val_one]
    simpa [sq] using h1
  have hne1 : (φ z : ℂ) ≠ 1 := by
    intro h1; apply hφ; ext w
    rcases (mem_center_four_mul_iff hq w.1).mp w.2 with hw | hw
    · rw [show w = 1 from Subtype.ext hw, map_one, MonoidHom.one_apply]
    · rw [show w = z from Subtype.ext hw, MonoidHom.one_apply, Units.val_one]; exact h1
  exact (sq_eq_one_iff.mp hsq).resolve_left hne1

private theorem centralKer_eq_bot_of_nontrivial {q : ℕ} (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1) :
    centralKer (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ = ⊥ := by
  ext g
  rw [mem_centralKer_iff, Subgroup.mem_bot]
  constructor
  · rintro ⟨hgZ, hg1⟩
    rcases (mem_center_four_mul_iff hq g).mp hgZ with rfl | rfl
    · rfl
    · have h1 : (φ ⟨DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)), hgZ⟩ : ℂ) = 1 := by
        rw [hg1, Units.val_one]
      rw [nontrivial_char_val_z hq φ hφ] at h1
      norm_num at h1
  · rintro rfl; exact ⟨(Subgroup.center _).one_mem, map_one φ⟩

private noncomputable def fourMulPhiEquiv {q : ℕ} (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1) :
    Fin q ≃
      {u : ConjClasses (DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q))) //
        orbitAnnZ (le_refl (Subgroup.center (DihedralGroup (4 * q)))) u ≤
          centralKer (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ} := by
  have hker := centralKer_eq_bot_of_nontrivial hq φ hφ
  have hinv_inl :
      ∀ u : ConjClasses (DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q))),
        orbitAnnZ (le_refl (Subgroup.center (DihedralGroup (4 * q)))) u ≤
            centralKer (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ →
          ∃ a : Fin q, (fourMulQuotEquiv hq).symm u = Sum.inl a := fun u hle ↦ by
    cases h : (fourMulQuotEquiv hq).symm u with
    | inl a => exact ⟨a, rfl⟩
    | inr i =>
      have hu' : u = fourMulQuotClass q (Sum.inr i) := (fourMulQuotEquiv hq).symm_apply_eq.mp h
      rw [hu', fourMul_orbitAnnZ hq (Sum.inr i), hker, le_bot_iff] at hle
      exact absurd hle (center_four_mul_ne_bot hq)
  exact
    { toFun := fun a ↦ ⟨fourMulQuotClass q (Sum.inl a), by
        rw [fourMul_orbitAnnZ hq (Sum.inl a)]; exact bot_le⟩
      invFun := fun u ↦ (hinv_inl u.1 u.2).choose
      left_inv := fun a ↦ by
        have hle : orbitAnnZ (le_refl (Subgroup.center (DihedralGroup (4 * q))))
            (fourMulQuotClass q (Sum.inl a)) ≤
            centralKer (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ := by
          rw [fourMul_orbitAnnZ hq (Sum.inl a)]; exact bot_le
        have hspec := (hinv_inl _ hle).choose_spec
        have hsymm : (fourMulQuotEquiv hq).symm (fourMulQuotClass q (Sum.inl a)) = Sum.inl a :=
          (fourMulQuotEquiv hq).symm_apply_apply (Sum.inl a)
        exact Sum.inl.inj (hspec.symm.trans hsymm)
      right_inv := fun u ↦ Subtype.ext
        ((fourMulQuotEquiv hq).symm_apply_eq.mp (hinv_inl u.1 u.2).choose_spec).symm }

private def finZero {q : ℕ} (hq : 2 ≤ q) : Fin q := ⟨0, by omega⟩

private def finAbsDiff {q : ℕ} (a c : Fin q) : Fin q :=
  ⟨if a.1 ≤ c.1 then c.1 - a.1 else a.1 - c.1, by split_ifs <;> omega⟩

private def finRevFun {q : ℕ} (hq : 2 ≤ q) (c : Fin q) : Fin q :=
  if h0 : c.1 = 0 then finZero hq else ⟨q - c.1, by omega⟩

private theorem finRevFun_val {q : ℕ} (hq : 2 ≤ q) (c : Fin q) :
    (finRevFun hq c).1 = if c.1 = 0 then 0 else q - c.1 := by
  dsimp only [finRevFun, finZero]; split_ifs <;> rfl

private def finRevEquiv {q : ℕ} (hq : 2 ≤ q) : Fin q ≃ Fin q where
  toFun := finRevFun hq
  invFun := finRevFun hq
  left_inv c := Fin.ext (by rw [finRevFun_val, finRevFun_val]; split_ifs <;> omega)
  right_inv c := Fin.ext (by rw [finRevFun_val, finRevFun_val]; split_ifs <;> omega)

/-! ### Faithful-character ideal multiplication, trace, and Gramian entries for `D_{8q}` -/

private noncomputable def fourMulV {q : ℕ} [NeZero (4 * q)]
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (a : Fin q) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup (4 * q))) :=
  centralIdempotent (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ *
    TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (DihedralGroup.r (a.1 : ZMod (4 * q))))

private theorem fourMulV_mem {q : ℕ} [NeZero (4 * q)]
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (a : Fin q) :
    fourMulV φ a ∈ phiIdeal (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ :=
  centralIdempotent_mul_mem_phiIdeal _ φ _

private theorem fourMulV_zero {q : ℕ} [NeZero (4 * q)] (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) :
    fourMulV φ (finZero hq) =
      centralIdempotent (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ := by
  classical
  have h0 : (0 : ZMod (4 * q)) = -(0 : ZMod (4 * q)) := by simp
  have h1 : TauCeti.classSumCenter (k := ℂ)
      (ConjClasses.mk (DihedralGroup.r ((0 : ℕ) : ZMod (4 * q)))) = 1 := by
    apply Subtype.ext
    rw [TauCeti.classSumCenter_coe, OneMemClass.coe_one, Nat.cast_zero,
      classSum_r_eq_of_eq_neg h0, DihedralGroup.r_zero, map_one]
  dsimp only [fourMulV, finZero]
  rw [h1, mul_one]

private theorem fourMulV_conj {q : ℕ} [NeZero (4 * q)]
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (a : Fin q) :
    centerConj (DihedralGroup (4 * q)) (fourMulV φ a) = fourMulV φ a := by
  classical
  dsimp only [fourMulV]
  rw [centerConj_mul, centerConj_centralIdempotent, centerConj_classSumCenter,
    dihedral_conjClass_inv]

private noncomputable def fourMulSumTerm {q : ℕ} [NeZero (4 * q)]
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (a c : Fin q) :
    Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup (4 * q))) :=
  if hlt : a.1 + c.1 < q then fourMulV φ ⟨a.1 + c.1, hlt⟩
  else if heq : a.1 + c.1 = q then 0
  else -fourMulV φ ⟨2 * q - (a.1 + c.1), by omega⟩

private theorem fourMulV_mul {q : ℕ} [NeZero (4 * q)] (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1)
    {a c : Fin q} (ha : a.1 ≠ 0) (hc : c.1 ≠ 0) :
    fourMulV φ a * fourMulV φ c =
      fourMulSumTerm φ a c +
        (if a = c then (2 : ℂ) • fourMulV φ (finZero hq) else fourMulV φ (finAbsDiff a c)) := by
  classical
  let hZ : Subgroup.center (DihedralGroup (4 * q)) ≤ Subgroup.center (DihedralGroup (4 * q)) :=
    le_rfl
  let z : Subgroup.center (DihedralGroup (4 * q)) :=
    ⟨DihedralGroup.r ((2 * q : ℕ) : ZMod (4 * q)), (mem_center_four_mul_iff hq _).mpr (Or.inr rfl)⟩
  have hφz : (φ z : ℂ) = -1 := nontrivial_char_val_z hq φ hφ
  have hshift : ∀ k : ZMod (4 * q),
      centralIdempotent hZ φ *
          TauCeti.classSumCenter (k := ℂ)
            (ConjClasses.mk (DihedralGroup.r (((2 * q : ℕ) : ZMod (4 * q)) + k))) =
        -(centralIdempotent hZ φ *
          TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (DihedralGroup.r k))) := fun k ↦ by
    have hzm : zMulClass hZ z (ConjClasses.mk (DihedralGroup.r k)) =
        ConjClasses.mk (DihedralGroup.r (((2 * q : ℕ) : ZMod (4 * q)) + k)) := by
      rw [zMulClass_mk]; rfl
    rw [← hzm, centralIdempotent_mul_classSumCenter_zMulClass, hφz, neg_one_smul]
  have hreflect : ∀ k : ℕ, k ≤ 2 * q →
      centralIdempotent hZ φ *
          TauCeti.classSumCenter (k := ℂ)
            (ConjClasses.mk (DihedralGroup.r ((2 * q - k : ℕ) : ZMod (4 * q)))) =
        -(centralIdempotent hZ φ *
          TauCeti.classSumCenter (k := ℂ)
            (ConjClasses.mk (DihedralGroup.r (k : ZMod (4 * q))))) := fun k hk ↦ by
    have hneg : ConjClasses.mk (DihedralGroup.r (-(k : ZMod (4 * q)))) =
        ConjClasses.mk (DihedralGroup.r (k : ZMod (4 * q))) :=
      ConjClasses.mk_eq_mk_iff_isConj.mpr
        ((dihedral_isConj_r_iff _ _).mpr (Or.inr (neg_neg _).symm))
    rw [Nat.cast_sub hk, sub_eq_add_neg, hshift, hneg]
  have hKq_zero : centralIdempotent hZ φ *
      TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (DihedralGroup.r (q : ZMod (4 * q)))) =
      0 := by
    have h1 := hreflect q (by omega)
    rw [show 2 * q - q = q by omega] at h1
    have h2 : (2 : ℂ) • (centralIdempotent hZ φ *
        TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (DihedralGroup.r (q : ZMod (4 * q))))) =
        0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  let ca := TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (DihedralGroup.r (a.1 : ZMod (4 * q))))
  let cc := TauCeti.classSumCenter (k := ℂ) (ConjClasses.mk (DihedralGroup.r (c.1 : ZMod (4 * q))))
  have hprod : ca * cc =
      TauCeti.classSumCenter (k := ℂ)
        (ConjClasses.mk (DihedralGroup.r ((a.1 + c.1 : ℕ) : ZMod (4 * q)))) +
      (if a = c then
          (2 : ℂ) • TauCeti.classSumCenter (k := ℂ)
            (ConjClasses.mk (DihedralGroup.r ((0 : ℕ) : ZMod (4 * q))))
        else TauCeti.classSumCenter (k := ℂ)
          (ConjClasses.mk (DihedralGroup.r ((finAbsDiff a c).1 : ZMod (4 * q))))) := by
    apply Subtype.ext
    have hcoeA : (ca : MonoidAlgebra ℂ (DihedralGroup (4 * q))) =
        twoRot (4 * q) (a.1 : ZMod (4 * q)) := by
      rw [TauCeti.classSumCenter_coe,
        classSum_r_eq_twoRot (zmod_natCast_ne_neg (n := 4 * q) (by omega) (by omega))]
    have hcoeC : (cc : MonoidAlgebra ℂ (DihedralGroup (4 * q))) =
        twoRot (4 * q) (c.1 : ZMod (4 * q)) := by
      rw [TauCeti.classSumCenter_coe,
        classSum_r_eq_twoRot (zmod_natCast_ne_neg (n := 4 * q) (by omega) (by omega))]
    rw [MulMemClass.coe_mul, AddMemClass.coe_add, hcoeA, hcoeC, twoRot_mul_twoRot,
      TauCeti.classSumCenter_coe,
      classSum_r_eq_twoRot (zmod_natCast_ne_neg (n := 4 * q) (by omega) (by omega)), Nat.cast_add]
    congr 1
    by_cases hac : a = c
    · subst hac
      have h0 : (0 : ZMod (4 * q)) = -(0 : ZMod (4 * q)) := by simp
      simp only [↓reduceIte, SetLike.val_smul, TauCeti.classSumCenter_coe, sub_self, twoRot_zero,
        Nat.cast_zero, classSum_r_eq_of_eq_neg h0]
    · simp only [hac, ↓reduceIte, TauCeti.classSumCenter_coe, finAbsDiff]
      by_cases hle : a.1 ≤ c.1
      · have hne0 : 0 < c.1 - a.1 := by
          have : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h); omega
        simp only [hle, ↓reduceIte,
          classSum_r_eq_twoRot (zmod_natCast_ne_neg (n := 4 * q) hne0 (by omega))]
        rw [Nat.cast_sub hle, ← twoRot_neg, neg_sub]
      · have hne0 : 0 < a.1 - c.1 := by omega
        simp only [hle, ↓reduceIte,
          classSum_r_eq_twoRot (zmod_natCast_ne_neg (n := 4 * q) hne0 (by omega))]
        rw [Nat.cast_sub (by omega)]
  have hmul_e : fourMulV φ a * fourMulV φ c = centralIdempotent hZ φ * (ca * cc) := by
    change (centralIdempotent hZ φ * ca) * (centralIdempotent hZ φ * cc) = _
    calc
      (centralIdempotent hZ φ * ca) * (centralIdempotent hZ φ * cc) =
          (centralIdempotent hZ φ * centralIdempotent hZ φ) * (ca * cc) := by ring
      _ = centralIdempotent hZ φ * (ca * cc) := by rw [centralIdempotent_mul_self]
  rw [hmul_e, hprod, mul_add]
  congr 1
  · dsimp only [fourMulSumTerm]
    by_cases hlt : a.1 + c.1 < q
    · simp only [hlt, ↓reduceDIte]; rfl
    · simp only [hlt, ↓reduceDIte]
      by_cases heq : a.1 + c.1 = q
      · simp only [heq, ↓reduceDIte]; exact hKq_zero
      · simp only [heq, ↓reduceDIte]
        have hr := hreflect (2 * q - (a.1 + c.1)) (by omega)
        rw [show 2 * q - (2 * q - (a.1 + c.1)) = a.1 + c.1 by omega] at hr
        exact hr
  · by_cases hac : a = c
    · simp only [hac, ↓reduceIte, Algebra.mul_smul_comm]; rfl
    · simp only [hac, ↓reduceIte]; rfl

private theorem fourMulV_trace {q : ℕ} [NeZero (4 * q)] (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1) (a : Fin q) :
    LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup (4 * q))))
        (Algebra.lmul ℂ _ (fourMulV φ a)) =
      if a.1 = 0 then (q : ℂ) else 0 := by
  classical
  let hZ : Subgroup.center (DihedralGroup (4 * q)) ≤ Subgroup.center (DihedralGroup (4 * q)) :=
    le_rfl
  let rep : ConjClasses (DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q))) →
      ConjClasses (DihedralGroup (4 * q)) :=
    fun u ↦ fourMulRep q ((fourMulQuotEquiv hq).symm u)
  have hrep : ∀ u, ConjClasses.map
      (QuotientGroup.mk' (Subgroup.center (DihedralGroup (4 * q)))) (rep u) = u := fun u ↦
    (fourMulQuotEquiv hq).apply_symm_apply u
  let eIdx := fourMulPhiEquiv hq φ hφ
  have hv_eq : ∀ x : Fin q, phiBasisVec hZ φ rep (eIdx x) = fourMulV φ x := fun x ↦ by
    have hsymm : (fourMulQuotEquiv hq).symm (fourMulQuotClass q (Sum.inl x)) = Sum.inl x :=
      (fourMulQuotEquiv hq).symm_apply_apply (Sum.inl x)
    rw [phiBasisVec_apply]
    change centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ)
      (fourMulRep q ((fourMulQuotEquiv hq).symm (fourMulQuotClass q (Sum.inl x)))) = fourMulV φ x
    rw [hsymm]; rfl
  have hrep_z : ∀ u, ∃ w : Subgroup.center (DihedralGroup (4 * q)),
      zMulClass hZ w (orbitRep hZ u) = rep u := fun u ↦
    (map_mk_eq_iff_exists_zMulClass hZ (orbitRep hZ u) (rep u)).mp
      ((map_mk_orbitRep hZ u).trans (hrep u).symm)
  choose zf hzf using hrep_z
  let b : Module.Basis (Fin q) ℂ (phiIdeal hZ φ) :=
    ((phiBasis hZ φ).reindex eIdx.symm).unitsSMul (fun x ↦ φ (zf (eIdx x).1))
  have hb_apply : ∀ x : Fin q,
      (b x : Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup (4 * q)))) = fourMulV φ x :=
    fun x ↦ by
      simp only [b, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Equiv.symm_symm,
        Units.smul_def, SetLike.val_smul, phiBasis_apply]
      rw [← hv_eq x, phiBasisVec_apply, phiBasisVec_apply,
        ← centralIdempotent_mul_classSumCenter_zMulClass, hzf (eIdx x).1]
  rw [trace_lmul_of_basis_phiIdeal hZ φ b (fourMulV_mem φ a)]
  by_cases ha0 : a.1 = 0
  · simp only [ha0, ↓reduceIte]
    have ha_eq : a = finZero hq := Fin.ext ha0
    subst ha_eq
    have hterm : ∀ c : Fin q,
        b.repr ⟨fourMulV φ (finZero hq) * (b c).1,
          mul_mem_phiIdeal_left hZ φ (fourMulV_mem φ _) (b c).1⟩ c = 1 := fun c ↦ by
      have helem : (⟨fourMulV φ (finZero hq) * (b c).1,
          mul_mem_phiIdeal_left hZ φ (fourMulV_mem φ _) (b c).1⟩ : phiIdeal hZ φ) = b c :=
        Subtype.ext (by change fourMulV φ (finZero hq) * (b c).1 = (b c).1
                        rw [fourMulV_zero hq φ, (mem_phiIdeal_iff hZ φ).mp (b c).2])
      rw [helem, Module.Basis.repr_self, Finsupp.single_eq_same]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · simp only [ha0, ↓reduceIte]
    have hterm : ∀ c : Fin q,
        b.repr ⟨fourMulV φ a * (b c).1, mul_mem_phiIdeal_left hZ φ (fourMulV_mem φ a) (b c).1⟩ c =
          (if 2 * c.1 = a.1 then (1 : ℂ) else 0) -
            (if 2 * c.1 = 2 * q - a.1 then (1 : ℂ) else 0) := fun c ↦ by
      by_cases hc0 : c.1 = 0
      · have hc_eq : c = finZero hq := Fin.ext hc0
        subst hc_eq
        have helem : (⟨fourMulV φ a * (b (finZero hq)).1,
            mul_mem_phiIdeal_left hZ φ (fourMulV_mem φ a) (b (finZero hq)).1⟩ : phiIdeal hZ φ) =
            b a := Subtype.ext (by
          change fourMulV φ a * (b (finZero hq)).1 = (b a).1
          rw [hb_apply, hb_apply, fourMulV_zero hq φ, mul_comm (fourMulV φ a),
            (mem_phiIdeal_iff hZ φ).mp (fourMulV_mem φ a)])
        have hne : a ≠ finZero hq := fun h ↦ ha0 (congrArg Fin.val h)
        rw [helem, Module.Basis.repr_self, Finsupp.single_apply]
        simp only [hne, ↓reduceIte]
        have h1 : ¬ (2 * (finZero hq).1 = a.1) := by dsimp only [finZero]; omega
        have h2 : ¬ (2 * (finZero hq).1 = 2 * q - a.1) := by dsimp only [finZero]; omega
        simp [h1, h2]
      · let sumElem : phiIdeal hZ φ :=
          if hlt : a.1 + c.1 < q then b ⟨a.1 + c.1, hlt⟩
          else if heq : a.1 + c.1 = q then 0
          else -b ⟨2 * q - (a.1 + c.1), by omega⟩
        let diffElem : phiIdeal hZ φ :=
          if a = c then (2 : ℂ) • b (finZero hq) else b (finAbsDiff a c)
        have helem : (⟨fourMulV φ a * (b c).1,
            mul_mem_phiIdeal_left hZ φ (fourMulV_mem φ a) (b c).1⟩ : phiIdeal hZ φ) =
            sumElem + diffElem := by
          apply Subtype.ext
          change fourMulV φ a * (b c).1 = _
          rw [hb_apply, fourMulV_mul hq φ hφ ha0 hc0, Submodule.coe_add]
          congr 1
          · dsimp only [fourMulSumTerm, sumElem]; split_ifs <;> simp [hb_apply]
          · dsimp only [diffElem]; split_ifs <;> simp [hb_apply]
        rw [helem, map_add, Finsupp.add_apply]
        have hpart1 : b.repr sumElem c = -(if 2 * c.1 = 2 * q - a.1 then (1 : ℂ) else 0) := by
          dsimp only [sumElem]
          by_cases hlt : a.1 + c.1 < q
          · simp only [hlt, ↓reduceDIte, Module.Basis.repr_self, Finsupp.single_apply]
            have hne : (⟨a.1 + c.1, hlt⟩ : Fin q) ≠ c := fun h ↦ by
              have hv := Fin.ext_iff.mp h; dsimp only at hv; omega
            simp [hne, show 2 * c.1 ≠ 2 * q - a.1 by omega]
          · simp only [hlt, ↓reduceDIte]
            by_cases heq : a.1 + c.1 = q
            · simp only [heq, ↓reduceDIte, b.repr.map_zero, Finsupp.zero_apply,
                show 2 * c.1 ≠ 2 * q - a.1 by omega, ↓reduceIte, neg_zero]
            · simp only [heq, ↓reduceDIte]
              have hneg : b.repr (-b ⟨2 * q - (a.1 + c.1), by omega⟩) =
                  -b.repr (b ⟨2 * q - (a.1 + c.1), by omega⟩) := b.repr.map_neg _
              rw [hneg, Finsupp.neg_apply, Module.Basis.repr_self, Finsupp.single_apply]
              have hiff : (⟨2 * q - (a.1 + c.1), by omega⟩ : Fin q) = c ↔
                  2 * c.1 = 2 * q - a.1 := by rw [Fin.ext_iff]; dsimp only; omega
              simp only [hiff]
        have hpart2 : b.repr diffElem c = if 2 * c.1 = a.1 then (1 : ℂ) else 0 := by
          dsimp only [diffElem]
          by_cases hac : a = c
          · subst hac
            have hne : finZero hq ≠ a := fun h ↦ hc0 (congrArg Fin.val h).symm
            simp [hne, show 2 * a.1 ≠ a.1 by omega]
          · simp only [hac, ↓reduceIte, Module.Basis.repr_self, Finsupp.single_apply]
            have hiff : finAbsDiff a c = c ↔ 2 * c.1 = a.1 := by
              rw [Fin.ext_iff]; dsimp only [finAbsDiff]; split_ifs <;> omega
            simp only [hiff]
        rw [hpart1, hpart2]; ring
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsum_eq : ∑ c : Fin q, (if 2 * c.1 = a.1 then (1 : ℂ) else 0) =
        ∑ c : Fin q, (if 2 * c.1 = 2 * q - a.1 then (1 : ℂ) else 0) := by
      refine Fintype.sum_equiv (finRevEquiv hq) _ _ fun c ↦ ?_
      have hiff : 2 * c.1 = a.1 ↔ 2 * (finRevEquiv hq c).1 = 2 * q - a.1 := by
        change 2 * c.1 = a.1 ↔ 2 * (finRevFun hq c).1 = 2 * q - a.1
        rw [finRevFun_val]; split_ifs <;> omega
      simp only [hiff]
    rw [hsum_eq, sub_self]

private theorem fourMulV_traceForm {q : ℕ} [NeZero (4 * q)] (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1) (a c : Fin q) :
    traceForm (centerConj (DihedralGroup (4 * q))) (fourMulV φ a) (fourMulV φ c) =
      if a = c then (if a.1 = 0 then (q : ℂ) else (2 * q : ℂ)) else 0 := by
  let hZ : Subgroup.center (DihedralGroup (4 * q)) ≤ Subgroup.center (DihedralGroup (4 * q)) :=
    le_rfl
  rw [traceForm_def, fourMulV_conj]
  by_cases ha0 : a.1 = 0
  · have ha_eq : a = finZero hq := Fin.ext ha0
    subst ha_eq
    rw [fourMulV_zero hq φ, (mem_phiIdeal_iff hZ φ).mp (fourMulV_mem φ c), fourMulV_trace hq φ hφ]
    by_cases hc0 : c.1 = 0
    · have hc_eq : c = finZero hq := Fin.ext hc0
      subst hc_eq; simp [finZero]
    · have hne : finZero hq ≠ c := fun h ↦ hc0 (congrArg Fin.val h).symm
      simp [hc0, hne]
  · by_cases hc0 : c.1 = 0
    · have hc_eq : c = finZero hq := Fin.ext hc0
      subst hc_eq
      rw [fourMulV_zero hq φ, mul_comm (fourMulV φ a),
        (mem_phiIdeal_iff hZ φ).mp (fourMulV_mem φ a), fourMulV_trace hq φ hφ]
      have hne : a ≠ finZero hq := fun h ↦ ha0 (congrArg Fin.val h)
      simp [ha0, hne]
    · rw [fourMulV_mul hq φ hφ ha0 hc0, map_add, map_add]
      have htr1 : LinearMap.trace ℂ
          (Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup (4 * q))))
          (Algebra.lmul ℂ _ (fourMulSumTerm φ a c)) = 0 := by
        dsimp only [fourMulSumTerm]
        by_cases hlt : a.1 + c.1 < q
        · simp only [hlt, ↓reduceDIte, fourMulV_trace hq φ hφ]; simp [ha0]
        · simp only [hlt, ↓reduceDIte]
          by_cases heq : a.1 + c.1 = q
          · simp [heq]
          · simp only [heq, ↓reduceDIte, map_neg, fourMulV_trace hq φ hφ]
            simp [show 2 * q - (a.1 + c.1) ≠ 0 by omega]
      rw [htr1, zero_add]
      by_cases hac : a = c
      · subst hac
        simp only [↓reduceIte, map_smul, fourMulV_trace hq φ hφ, finZero, smul_eq_mul, ha0]
      · simp only [hac, ↓reduceIte, fourMulV_trace hq φ hφ]
        have hne0 : (finAbsDiff a c).1 ≠ 0 := by
          have : a.1 ≠ c.1 := fun h ↦ hac (Fin.ext h)
          dsimp only [finAbsDiff]; split_ifs <;> omega
        simp [hne0]

/-- **Gramian determinant for `DihedralGroup (4 * q)` (`q ≥ 2`) and nontrivial `φ : Z →* ℂˣ`**:
`γ_φ(DihedralGroup (4 * q)) = 2 ^ (q - 1) * q ^ q`. -/
theorem gammaPhi_dihedralGroup_four_mul {q : ℕ} [Finite (DihedralGroup (4 * q))] (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1) :
    gammaPhi (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ =
      (2 : ℝ) ^ (q - 1) * (q : ℝ) ^ q := by
  classical
  have : NeZero (4 * q) := ⟨by omega⟩
  let hZ : Subgroup.center (DihedralGroup (4 * q)) ≤ Subgroup.center (DihedralGroup (4 * q)) :=
    le_rfl
  let _ : Fintype {u : ConjClasses (DihedralGroup (4 * q) ⧸
      Subgroup.center (DihedralGroup (4 * q))) // orbitAnnZ hZ u ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let rep : ConjClasses (DihedralGroup (4 * q) ⧸ Subgroup.center (DihedralGroup (4 * q))) →
      ConjClasses (DihedralGroup (4 * q)) :=
    fun u ↦ fourMulRep q ((fourMulQuotEquiv hq).symm u)
  have hrep : ∀ u, ConjClasses.map
      (QuotientGroup.mk' (Subgroup.center (DihedralGroup (4 * q)))) (rep u) = u := fun u ↦
    (fourMulQuotEquiv hq).apply_symm_apply u
  let eIdx := fourMulPhiEquiv hq φ hφ
  have hv_eq : ∀ a : Fin q, phiBasisVec hZ φ rep (eIdx a) = fourMulV φ a := fun a ↦ by
    have hsymm : (fourMulQuotEquiv hq).symm (fourMulQuotClass q (Sum.inl a)) = Sum.inl a :=
      (fourMulQuotEquiv hq).symm_apply_apply (Sum.inl a)
    rw [phiBasisVec_apply]
    change centralIdempotent hZ φ * TauCeti.classSumCenter (k := ℂ)
      (fourMulRep q ((fourMulQuotEquiv hq).symm (fourMulQuotClass q (Sum.inl a)))) = fourMulV φ a
    rw [hsymm]; rfl
  rw [gammaPhi_eq_gramDet_of_reps hZ φ rep hrep,
    ← gramDet_reindex (centerConj (DihedralGroup (4 * q))) (phiBasisVec hZ φ rep) eIdx,
    gramDet_def]
  have hmat : gramMatrix (centerConj (DihedralGroup (4 * q))) (phiBasisVec hZ φ rep ∘ eIdx) =
      Matrix.diagonal (fun a : Fin q ↦ if a.1 = 0 then (q : ℂ) else (2 * q : ℂ)) := by
    ext a c
    rw [gramMatrix_apply, Function.comp_apply, Function.comp_apply, hv_eq, hv_eq,
      fourMulV_traceForm hq φ hφ, Matrix.diagonal_apply]
  rw [hmat, Matrix.det_diagonal]
  have hmem0 : finZero hq ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem0]
  have hval0 : (if (finZero hq).1 = 0 then (q : ℂ) else (2 * q : ℂ)) = (q : ℂ) := by
    simp [finZero]
  rw [hval0]
  have herase : ∏ a ∈ (Finset.univ : Finset (Fin q)).erase (finZero hq),
      (if a.1 = 0 then (q : ℂ) else (2 * q : ℂ)) = (2 * (q : ℂ)) ^ (q - 1) := by
    have hcongr : ∀ a ∈ (Finset.univ : Finset (Fin q)).erase (finZero hq),
        (if a.1 = 0 then (q : ℂ) else (2 * q : ℂ)) = 2 * (q : ℂ) := fun a ha ↦ by
      have hne : a.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [hne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem hmem0,
      Finset.card_univ, Fintype.card_fin]
  rw [herase, mul_pow]
  have hcomb : (q : ℂ) * ((2 : ℂ) ^ (q - 1) * (q : ℂ) ^ (q - 1)) =
      (((2 : ℝ) ^ (q - 1) * (q : ℝ) ^ q : ℝ) : ℂ) := by
    have hq1 : (q : ℂ) * (q : ℂ) ^ (q - 1) = (q : ℂ) ^ q := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    push_cast
    calc
      (q : ℂ) * ((2 : ℂ) ^ (q - 1) * (q : ℂ) ^ (q - 1)) =
          (2 : ℂ) ^ (q - 1) * ((q : ℂ) * (q : ℂ) ^ (q - 1)) := by ring
      _ = (2 : ℂ) ^ (q - 1) * (q : ℂ) ^ q := by rw [hq1]
  rw [hcomb, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Centralizer factor for `DihedralGroup (4 * q)` (`q ≥ 2`) and nontrivial `φ : Z →* ℂˣ`**:
`c_φ(DihedralGroup (4 * q)) = 2 ^ (q + 1) * q ^ q`. -/
theorem cPhi_dihedralGroup_four_mul {q : ℕ} (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1) :
    cPhi (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ = 2 ^ (q + 1) * q ^ q := by
  have : NeZero (4 * q) := ⟨by omega⟩
  let hZ : Subgroup.center (DihedralGroup (4 * q)) ≤ Subgroup.center (DihedralGroup (4 * q)) :=
    le_rfl
  let _ : Fintype {u : ConjClasses (DihedralGroup (4 * q) ⧸
      Subgroup.center (DihedralGroup (4 * q))) // orbitAnnZ hZ u ≤ centralKer hZ φ} :=
    Fintype.ofFinite _
  let eIdx := fourMulPhiEquiv hq φ hφ
  rw [cPhi_eq_prod, ← Equiv.prod_comp eIdx]
  have hfactor : ∀ a : Fin q,
      orbitCentralizerCard hZ (eIdx a).1 /
          (Nat.card (Subgroup.center (DihedralGroup (4 * q))) /
            Nat.card (orbitAnnZ hZ (eIdx a).1)) =
        if a.1 = 0 then 4 * q else 2 * q := fun a ↦ by
    change orbitCentralizerCard hZ (fourMulQuotClass q (Sum.inl a)) /
      (Nat.card (Subgroup.center (DihedralGroup (4 * q))) /
        Nat.card (orbitAnnZ hZ (fourMulQuotClass q (Sum.inl a)))) = _
    rw [fourMul_orbitAnnZ hq (Sum.inl a), Subgroup.card_bot, Nat.div_one, card_center_four_mul hq,
      fourMulQuotClass, orbitCentralizerCard_map_mk, fourMulRep, DihedralGroup.nat_card]
    by_cases ha0 : a.1 = 0
    · have h0 : (0 : ZMod (4 * q)) = -(0 : ZMod (4 * q)) := by simp
      simp only [ha0, ↓reduceIte, Nat.cast_zero, card_conjClass_r_of_eq_neg h0]
      omega
    · have hne : (a.1 : ZMod (4 * q)) ≠ -(a.1 : ZMod (4 * q)) :=
        zmod_natCast_ne_neg (n := 4 * q) (k := a.1) (by omega) (by omega)
      simp only [ha0, ↓reduceIte, card_conjClass_r_of_ne_neg hne]
      omega
  simp_rw [hfactor]
  have hmem0 : finZero hq ∈ (Finset.univ : Finset (Fin q)) := Finset.mem_univ _
  rw [← Finset.mul_prod_erase _ _ hmem0]
  have hval0 : (if (finZero hq).1 = 0 then 4 * q else 2 * q) = 4 * q := by simp [finZero]
  rw [hval0]
  have herase : ∏ a ∈ (Finset.univ : Finset (Fin q)).erase (finZero hq),
      (if a.1 = 0 then 4 * q else 2 * q) = (2 * q) ^ (q - 1) := by
    have hcongr : ∀ a ∈ (Finset.univ : Finset (Fin q)).erase (finZero hq),
        (if a.1 = 0 then 4 * q else 2 * q) = 2 * q := fun a ha ↦ by
      have hne : a.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp ha).1 (Fin.ext h)
      simp [hne]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_erase_of_mem hmem0,
      Finset.card_univ, Fintype.card_fin]
  rw [herase, mul_pow]
  have h2pow : 4 * 2 ^ (q - 1) = 2 ^ (q + 1) := by
    calc
      4 * 2 ^ (q - 1) = 2 ^ 2 * 2 ^ (q - 1) := by norm_num
      _ = 2 ^ (2 + (q - 1)) := by rw [← pow_add]
      _ = 2 ^ (q + 1) := by congr 1; omega
  have hqpow : q * q ^ (q - 1) = q ^ q := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  calc
    4 * q * (2 ^ (q - 1) * q ^ (q - 1)) = (4 * 2 ^ (q - 1)) * (q * q ^ (q - 1)) := by ring
    _ = 2 ^ (q + 1) * q ^ q := by rw [h2pow, hqpow]

/-- For `q ≥ 2` and any nontrivial character `φ : Z(DihedralGroup (4 * q)) →* ℂˣ`,
`μ_φ(DihedralGroup (4 * q)) = 1 / 4`. -/
theorem muPhi_dihedralGroup_four_mul {q : ℕ} [Finite (DihedralGroup (4 * q))] (hq : 2 ≤ q)
    (φ : Subgroup.center (DihedralGroup (4 * q)) →* ℂˣ) (hφ : φ ≠ 1) :
    muPhi (le_refl (Subgroup.center (DihedralGroup (4 * q)))) φ = 1 / 4 := by
  rw [muPhi_def, gammaPhi_dihedralGroup_four_mul hq φ hφ, cPhi_dihedralGroup_four_mul hq φ hφ]
  have h2pow : (2 : ℝ) ^ (q + 1) = 4 * (2 : ℝ) ^ (q - 1) := by
    rw [show q + 1 = 2 + (q - 1) by omega, pow_add]; norm_num
  have hpos : (2 : ℝ) ^ (q - 1) * (q : ℝ) ^ q ≠ 0 := by
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    positivity
  push_cast
  rw [h2pow]
  field_simp [hpos]

end FourMulDihedral

end Papers.arxiv_2408_16242
