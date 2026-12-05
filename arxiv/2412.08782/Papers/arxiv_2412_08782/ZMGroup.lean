module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   dense solitary subgroups", arXiv:2412.08782, https://arxiv.org/abs/2412.08782v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

import TauCeti.Data.ZMod.OrderOf

/-!
# ZM-Groups, Semidirect Decomposition, Multiplicative Order, and Center

This module formalizes the abstract predicate `Group.IsZMGroup` for ZM-groups (finite non-abelian
groups whose Sylow subgroups are all cyclic), the finitely presented group
$$\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1,\, b^{-1} a b = a^r \rangle,$$
its canonical isomorphism with `SplitMetacyclicGroup`, the standing arithmetic conditions
`ZMGroup.ValidParams m n r`, the multiplicative order $d = o_m(r)$, and the center formula
$Z(\mathrm{ZM}(m, n, r)) = \langle b^d \rangle$ following Section 1 of Marius Tărnăuceanu,
*Finite groups with dense solitary subgroups* (`arXiv:2412.08782v1`).

## Main declarations

* `Papers.arxiv_2412_08782.Group.IsZMGroup`, `Papers.arxiv_2412_08782.Group.isZMGroup_def`,
  `Papers.arxiv_2412_08782.Group.isZMGroup_iff`,
  `Papers.arxiv_2412_08782.Group.isZMGroup_congr`,
  `Papers.arxiv_2412_08782.Group.isZMGroup_of_isZGroup_of_not_isCyclic`:
  abstract ZM-group predicate and invariance.
* `Papers.arxiv_2412_08782.zmRelators`, `Papers.arxiv_2412_08782.ZMGroup`,
  `Papers.arxiv_2412_08782.ZMGroup.a`, `Papers.arxiv_2412_08782.ZMGroup.b`,
  `Papers.arxiv_2412_08782.ZMGroup.lift`, `Papers.arxiv_2412_08782.ZMGroup.hom_ext`,
  `Papers.arxiv_2412_08782.ZMGroup.mulEquivSplitMetacyclic`:
  presentation of $\mathrm{ZM}(m, n, r)$ and semidirect product equivalence.
* `Papers.arxiv_2412_08782.ZMGroup.ValidParams`, `Papers.arxiv_2412_08782.ZMGroup.multOrder`,
  `Papers.arxiv_2412_08782.ZMGroup.center_eq`, `Papers.arxiv_2412_08782.ZMGroup.natCard_center`:
  valid parameter triples, multiplicative order $d = o_m(r)$, and center structure.

## Source correspondence

* `main.tex` (`arXiv:2412.08782v1`):
  * Section 1, lines 58–69: `Group.IsZMGroup`, `ZMGroup`, `ZMGroup.ValidParams`,
    `ZMGroup.multOrder`, `ZMGroup.center_eq`, `ZMGroup.natCard_center`.
  * Section 1, line 87 (concrete parameter checks): `ZMGroup.validParams_3_2_2`,
    `ZMGroup.validParams_3_4_2`, `ZMGroup.not_validParams_13_6_2`,
    `ZMGroup.multOrder_13_2`, `ZMGroup.natCard_zmGroup_13_6_2`,
    `ZMGroup.validParams_13_6_12`, `ZMGroup.multOrder_13_12`, `ZMGroup.validParams_13_12_12`.

## Formalization Notes

In Section 1, line 87 of `arXiv:2412.08782v1`, the example written as $\mathrm{ZM}(13, 6, 2) =
\mathrm{SmallGroup}(78, 4)$ with $d = 2$ has $o_{13}(2) = 12$ and $2^6 \equiv 12 \not\equiv 1
\pmod{13}$ (so the presentation collapses to order $6$); replacing $r = 2$ by $r = 12$ gives the
intended group $\mathrm{ZM}(13, 6, 12)$ of order $78$ with $o_{13}(12) = 2$ (analogous to the
paper's own $\mathrm{ZM}(13, 12, 12)$ on the next line).
-/

public section

namespace Papers.arxiv_2412_08782

open Subgroup
open scoped IsMulCommutative

/-! ### 1. Abstract ZM-Group Predicate -/

namespace Group

/-- A **ZM-group** is a finite non-abelian group whose Sylow subgroups are all cyclic. -/
@[expose] def IsZMGroup (G : Type*) [Group G] : Prop :=
  Finite G ∧ ¬ IsMulCommutative G ∧ IsZGroup G

/-- Definitional equation for `Group.IsZMGroup`. -/
theorem isZMGroup_def (G : Type*) [Group G] :
    IsZMGroup G = (Finite G ∧ ¬ IsMulCommutative G ∧ IsZGroup G) := rfl

/-- Unfolded characterization of `Group.IsZMGroup`. -/
@[simp, grind =]
theorem isZMGroup_iff {G : Type*} [Group G] :
    IsZMGroup G ↔ Finite G ∧ ¬ IsMulCommutative G ∧ IsZGroup G := Iff.rfl

/-- Every finite non-cyclic Z-group is a ZM-group, since any finite commutative Z-group is
nilpotent and hence cyclic. -/
theorem isZMGroup_of_isZGroup_of_not_isCyclic {G : Type*} [Group G] [Finite G] [IsZGroup G]
    (hnc : ¬ IsCyclic G) : IsZMGroup G := by
  refine ⟨‹Finite G›, fun hcomm ↦ hnc ?_, ‹IsZGroup G›⟩
  let _ : CommGroup G := ⟨hcomm.is_comm.comm⟩
  infer_instance

/-- Multiplicative equivalences preserve `Group.IsZMGroup`. -/
theorem isZMGroup_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    IsZMGroup G ↔ IsZMGroup H := by
  have hcomm : IsMulCommutative G ↔ IsMulCommutative H :=
    ⟨fun h ↦ ⟨⟨fun x y ↦ e.symm.injective (by simp [h.is_comm.comm])⟩⟩,
     fun h ↦ ⟨⟨fun x y ↦ e.injective (by simp [h.is_comm.comm])⟩⟩⟩
  have hz : IsZGroup G ↔ IsZGroup H :=
    ⟨fun _ ↦ IsZGroup.of_injective (f := e.symm.toMonoidHom) e.symm.injective,
     fun _ ↦ IsZGroup.of_injective (f := e.toMonoidHom) e.injective⟩
  simp [isZMGroup_iff, e.toEquiv.finite_iff, hcomm, hz]

end Group

/-! ### 2. Presentation of `ZMGroup m n r` and Semidirect Isomorphism -/

/-- Defining relators $\{x_0^m,\, x_1^n,\, x_1^{-1} x_0 x_1 x_0^{-r}\}$ of $\mathrm{ZM}(m, n, r)$
in `FreeGroup (Fin 2)`. -/
@[expose] def zmRelators (m n r : ℕ) : Set (FreeGroup (Fin 2)) :=
  {(FreeGroup.of 0) ^ m, (FreeGroup.of 1) ^ n,
    (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * ((FreeGroup.of 0) ^ r)⁻¹}

/-- Definitional equation for `zmRelators`. -/
theorem zmRelators_def (m n r : ℕ) :
    zmRelators m n r =
      {(FreeGroup.of 0) ^ m, (FreeGroup.of 1) ^ n,
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * ((FreeGroup.of 0) ^ r)⁻¹} := rfl

/-- The presented group
$\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1,\, b^{-1} a b = a^r \rangle$
on `FreeGroup (Fin 2)`. -/
abbrev ZMGroup (m n r : ℕ) : Type := PresentedGroup (zmRelators m n r)

namespace ZMGroup

section Presentation

/-- Canonical normal-base generator $a$ (image of `0 : Fin 2`) of `ZMGroup m n r`. -/
@[expose] def a (m n r : ℕ) : ZMGroup m n r := PresentedGroup.of 0

/-- Definitional equation for `ZMGroup.a`. -/
theorem a_def (m n r : ℕ) : a m n r = PresentedGroup.of 0 := rfl

/-- Canonical acting generator $b$ (image of `1 : Fin 2`) of `ZMGroup m n r`. -/
@[expose] def b (m n r : ℕ) : ZMGroup m n r := PresentedGroup.of 1

/-- Definitional equation for `ZMGroup.b`. -/
theorem b_def (m n r : ℕ) : b m n r = PresentedGroup.of 1 := rfl

/-- Defining power relation $a^m = 1$ in `ZMGroup m n r`. -/
@[simp, grind =]
theorem a_pow_self (m n r : ℕ) : (a m n r) ^ m = 1 := by
  have h : PresentedGroup.mk (zmRelators m n r) ((FreeGroup.of 0) ^ m) = 1 :=
    PresentedGroup.one_of_mem (by simp [zmRelators_def])
  rwa [map_pow] at h

/-- Defining power relation $b^n = 1$ in `ZMGroup m n r`. -/
@[simp, grind =]
theorem b_pow_self (m n r : ℕ) : (b m n r) ^ n = 1 := by
  have h : PresentedGroup.mk (zmRelators m n r) ((FreeGroup.of 1) ^ n) = 1 :=
    PresentedGroup.one_of_mem (by simp [zmRelators_def])
  rwa [map_pow] at h

/-- Defining conjugation relation $b^{-1} a b = a^r$ in `ZMGroup m n r`. -/
theorem b_inv_mul_a_mul_b (m n r : ℕ) :
    (b m n r)⁻¹ * a m n r * b m n r = (a m n r) ^ r := by
  have h := PresentedGroup.one_of_mem (rels := zmRelators m n r)
    (x := (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * ((FreeGroup.of 0) ^ r)⁻¹)
    (by simp [zmRelators_def])
  simp only [map_mul, map_inv, map_pow] at h
  exact eq_of_mul_inv_eq_one h

/-- Reordering relation $a b = b a^r$ in `ZMGroup m n r`. -/
theorem a_mul_b (m n r : ℕ) : a m n r * b m n r = b m n r * (a m n r) ^ r := by
  rw [← b_inv_mul_a_mul_b m n r]; group

/-- Power reordering relation $a^y b = b a^{y r}$ in `ZMGroup m n r`. -/
theorem a_pow_mul_b (m n r y : ℕ) :
    (a m n r) ^ y * b m n r = b m n r * (a m n r) ^ (y * r) := by
  have hm : MulAut.conj (b m n r)⁻¹ ((a m n r) ^ y) = ((a m n r) ^ r) ^ y := by
    rw [map_pow, MulAut.conj_apply, inv_inv, b_inv_mul_a_mul_b]
  have hconj : (b m n r)⁻¹ * (a m n r) ^ y * b m n r = (a m n r) ^ (y * r) := by
    simpa only [MulAut.conj_apply, inv_inv, ← pow_mul, mul_comm y r] using hm
  rw [← hconj]; group

/-- General reordering relation $a^y b^x = b^x a^{y r^x}$ in `ZMGroup m n r`. -/
theorem a_pow_mul_b_pow (m n r y x : ℕ) :
    (a m n r) ^ y * (b m n r) ^ x = (b m n r) ^ x * (a m n r) ^ (y * r ^ x) := by
  induction x generalizing y with
  | zero => simp
  | succ x ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, a_pow_mul_b, ← mul_assoc, ← pow_succ,
      mul_assoc y (r ^ x) r, ← pow_succ]

/-- Conjugating `a ^ i` (`i : ℤ`) by `b⁻¹` raises it to the `r`-th power. -/
theorem b_inv_mul_a_zpow_mul_b (m n r : ℕ) (i : ℤ) :
    (b m n r)⁻¹ * (a m n r) ^ i * b m n r = (a m n r) ^ ((r : ℤ) * i) := by
  have h : MulAut.conj (b m n r)⁻¹ ((a m n r) ^ i) = ((a m n r) ^ r) ^ i := by
    rw [map_zpow, MulAut.conj_apply, inv_inv, b_inv_mul_a_mul_b]
  simpa only [MulAut.conj_apply, inv_inv, ← zpow_natCast, ← zpow_mul] using h

/-- Conjugating `a ^ z` (`z : ℤ`) by `(b⁻¹) ^ k` raises it to the `r ^ k`-th power. -/
theorem conj_b_inv_pow_a_zpow (m n r k : ℕ) (z : ℤ) :
    ((b m n r)⁻¹) ^ k * (a m n r) ^ z * (((b m n r)⁻¹) ^ k)⁻¹ =
      (a m n r) ^ (((r : ℤ) ^ k) * z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hstep : ((b m n r)⁻¹) ^ (k + 1) * (a m n r) ^ z * (((b m n r)⁻¹) ^ (k + 1))⁻¹ =
        ((b m n r)⁻¹) ^ k * ((b m n r)⁻¹ * (a m n r) ^ z * b m n r) * (((b m n r)⁻¹) ^ k)⁻¹ := by
      rw [pow_succ ((b m n r)⁻¹) k]
      group
    rw [hstep, b_inv_mul_a_zpow_mul_b, ih, pow_succ, mul_assoc]

/-- The canonical generators `a m n r` and `b m n r` generate `ZMGroup m n r`. -/
@[simp]
theorem closure_a_b (m n r : ℕ) :
    Subgroup.closure ({a m n r, b m n r} : Set (ZMGroup m n r)) = ⊤ := by
  have hrange : Set.range (PresentedGroup.of : Fin 2 → ZMGroup m n r) = {a m n r, b m n r} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff,
      a_def, b_def]
    tauto
  rw [← hrange, PresentedGroup.closure_range_of]

/-- Every group `ZMGroup m n r` is finitely generated. -/
instance instFG (m n r : ℕ) : Group.FG (ZMGroup m n r) :=
  Group.fg_iff.mpr ⟨{a m n r, b m n r}, closure_a_b m n r, Set.toFinite _⟩

/-- Universal homomorphism out of `ZMGroup m n r` sending `a ↦ ga` and `b ↦ gb`. -/
@[expose] def lift {G : Type*} [Group G] {m n r : ℕ} (ga gb : G)
    (ha : ga ^ m = 1) (hb : gb ^ n = 1) (hrel : gb⁻¹ * ga * gb = ga ^ r) :
    ZMGroup m n r →* G :=
  PresentedGroup.toGroup (f := ![ga, gb]) fun w hw ↦ by
    rcases hw with rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hrel, mul_inv_cancel]

/-- Evaluation of `ZMGroup.lift` on `a m n r`. -/
@[simp, grind =]
theorem lift_a {G : Type*} [Group G] {m n r : ℕ} (ga gb : G)
    (ha : ga ^ m = 1) (hb : gb ^ n = 1) (hrel : gb⁻¹ * ga * gb = ga ^ r) :
    lift ga gb ha hb hrel (a m n r) = ga :=
  (PresentedGroup.toGroup.of (f := ![ga, gb]) _ (x := 0)).trans rfl

/-- Evaluation of `ZMGroup.lift` on `b m n r`. -/
@[simp, grind =]
theorem lift_b {G : Type*} [Group G] {m n r : ℕ} (ga gb : G)
    (ha : ga ^ m = 1) (hb : gb ^ n = 1) (hrel : gb⁻¹ * ga * gb = ga ^ r) :
    lift ga gb ha hb hrel (b m n r) = gb :=
  (PresentedGroup.toGroup.of (f := ![ga, gb]) _ (x := 1)).trans rfl

/-- Two homomorphisms out of `ZMGroup m n r` are equal if they agree on `a m n r` and `b m n r`. -/
@[ext]
theorem hom_ext {G : Type*} [Group G] {m n r : ℕ} {φ ψ : ZMGroup m n r →* G}
    (ha : φ (a m n r) = ψ (a m n r)) (hb : φ (b m n r) = ψ (b m n r)) : φ = ψ :=
  PresentedGroup.ext (Fin.forall_fin_two.mpr ⟨ha, hb⟩)

end Presentation

section Semidirect

/-- Unit $u \in (\mathbb{Z}/m\mathbb{Z})^\times$ with residue `r : ZMod m`, constructed whenever
`0 < n` and `r ^ n ≡ 1 [MOD m]`. -/
@[expose] def scaleUnit (m : ℕ) {n : ℕ} (hn : 0 < n) {r : ℕ} (hr : r ^ n ≡ 1 [MOD m]) :
    (ZMod m)ˣ where
  val := (r : ZMod m)
  inv := (r : ZMod m) ^ (n - 1)
  val_inv := by
    rw [← pow_succ', Nat.sub_add_cancel hn, ← Nat.cast_pow]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (r ^ n) 1 m).mpr hr
  inv_val := by
    rw [← pow_succ, Nat.sub_add_cancel hn, ← Nat.cast_pow]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (r ^ n) 1 m).mpr hr

/-- Underlying residue of `ZMGroup.scaleUnit`. -/
@[simp, grind =]
theorem val_scaleUnit (m : ℕ) {n : ℕ} (hn : 0 < n) {r : ℕ} (hr : r ^ n ≡ 1 [MOD m]) :
    ((scaleUnit m hn hr : (ZMod m)ˣ) : ZMod m) = (r : ZMod m) := rfl

/-- The scaling unit `scaleUnit m hn hr` satisfies `u ^ n = 1` in `(ZMod m)ˣ`. -/
theorem scaleUnit_pow (m : ℕ) {n : ℕ} (hn : 0 < n) {r : ℕ} (hr : r ^ n ≡ 1 [MOD m]) :
    (scaleUnit m hn hr) ^ n = 1 := by
  ext
  rw [Units.val_pow_eq_pow_val, val_scaleUnit, Units.val_one, ← Nat.cast_pow]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff (r ^ n) 1 m).mpr hr

private lemma zmultiples_a_zero (m n r : ℕ) :
    zmultiplesHom (Additive (ZMGroup m n r)) (Additive.ofMul (a m n r)) (m : ℤ) = 0 := by
  rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, a_pow_self, ofMul_one]

private def baseLiftHom (m n r : ℕ) : Multiplicative (ZMod m) →* ZMGroup m n r :=
  (ZMod.lift m ⟨zmultiplesHom (Additive (ZMGroup m n r)) (Additive.ofMul (a m n r)),
    zmultiples_a_zero m n r⟩).toMultiplicativeLeft

private lemma baseLiftHom_ofAdd_intCast (m n r : ℕ) (z : ℤ) :
    baseLiftHom m n r (Multiplicative.ofAdd (z : ZMod m)) = (a m n r) ^ z := by
  let p : {f : ℤ →+ Additive (ZMGroup m n r) // f (m : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive (ZMGroup m n r)) (Additive.ofMul (a m n r)),
      zmultiples_a_zero m n r⟩
  have h := congrArg Additive.toMul (ZMod.lift_coe m p z)
  simpa only [baseLiftHom, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using h

private lemma zmultiples_b_inv_zero (m n r : ℕ) :
    zmultiplesHom (Additive (ZMGroup m n r)) (Additive.ofMul (b m n r)⁻¹) (n : ℤ) = 0 := by
  rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, inv_pow, b_pow_self, inv_one, ofMul_one]

private def actLiftHom (m n r : ℕ) : Multiplicative (ZMod n) →* ZMGroup m n r :=
  (ZMod.lift n ⟨zmultiplesHom (Additive (ZMGroup m n r)) (Additive.ofMul (b m n r)⁻¹),
    zmultiples_b_inv_zero m n r⟩).toMultiplicativeLeft

private lemma actLiftHom_ofAdd_intCast (m n r : ℕ) (z : ℤ) :
    actLiftHom m n r (Multiplicative.ofAdd (z : ZMod n)) = (b m n r) ^ (-z) := by
  let p : {f : ℤ →+ Additive (ZMGroup m n r) // f (n : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive (ZMGroup m n r)) (Additive.ofMul (b m n r)⁻¹),
      zmultiples_b_inv_zero m n r⟩
  have h := congrArg Additive.toMul (ZMod.lift_coe n p z)
  simpa only [actLiftHom, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul, inv_zpow, zpow_neg] using h

private lemma base_act_equivariant {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : (ZMod m)ˣ) (hu_val : (u : ZMod m) = (r : ZMod m)) (hu : u ^ n = 1)
    (y : Multiplicative (ZMod n)) :
    (baseLiftHom m n r).comp (SplitMetacyclicGroup.action m n u hu y).toMonoidHom =
      (MulAut.conj (actLiftHom m n r y)).toMonoidHom.comp (baseLiftHom m n r) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  refine MonoidHom.ext fun x ↦ ?_
  let k : ℕ := (Multiplicative.toAdd y).val
  let i : ℕ := (Multiplicative.toAdd x).val
  have hy : y = Multiplicative.ofAdd ((k : ℤ) : ZMod n) := by simp [k]
  have hx : x = Multiplicative.ofAdd ((i : ℤ) : ZMod m) := by simp [i]
  rw [hy, hx]
  change baseLiftHom m n r
      (SplitMetacyclicGroup.action m n u hu (Multiplicative.ofAdd ((k : ℤ) : ZMod n))
        (Multiplicative.ofAdd ((i : ℤ) : ZMod m))) =
    actLiftHom m n r (Multiplicative.ofAdd ((k : ℤ) : ZMod n)) *
      baseLiftHom m n r (Multiplicative.ofAdd ((i : ℤ) : ZMod m)) *
      (actLiftHom m n r (Multiplicative.ofAdd ((k : ℤ) : ZMod n)))⁻¹
  rw [SplitMetacyclicGroup.action_ofAdd_intCast, baseLiftHom_ofAdd_intCast,
    actLiftHom_ofAdd_intCast]
  have hcast : (((u ^ (k : ℤ) : (ZMod m)ˣ) : ZMod m) * ((i : ℤ) : ZMod m)) =
      ((((r : ℤ) ^ k * (i : ℤ)) : ℤ) : ZMod m) := by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hu_val]
    push_cast
    rfl
  rw [hcast, baseLiftHom_ofAdd_intCast, zpow_neg, ← inv_zpow, zpow_natCast]
  exact (conj_b_inv_pow_a_zpow m n r k (i : ℤ)).symm

/-- Canonical isomorphism between `ZMGroup m n r` and `SplitMetacyclicGroup m n u hu` for any
unit `u : (ZMod m)ˣ` with `(u : ZMod m) = (r : ZMod m)` and `u ^ n = 1` (assuming `0 < m` and
`0 < n`), mapping `a ↦ (1, 0)` and `b ↦ s⁻¹ = (0, -1)`. -/
def mulEquivSplitMetacyclic {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : (ZMod m)ˣ) (hu_val : (u : ZMod m) = (r : ZMod m)) (hu : u ^ n = 1) :
    ZMGroup m n r ≃* SplitMetacyclicGroup m n u hu :=
  let inrHom : Multiplicative (ZMod n) →* SplitMetacyclicGroup m n u hu := SemidirectProduct.inr
  let inlHom : Multiplicative (ZMod m) →* SplitMetacyclicGroup m n u hu := SemidirectProduct.inl
  let fwd : ZMGroup m n r →* SplitMetacyclicGroup m n u hu :=
    lift (SplitMetacyclicGroup.a m n u hu) (SplitMetacyclicGroup.s m n u hu)⁻¹
      (by
        rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul, ofAdd_zero, map_one])
      (by
        rw [inv_pow, SplitMetacyclicGroup.s_def, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul,
          ZMod.natCast_self, zero_mul, ofAdd_zero, map_one, inv_one])
      (by
        rw [inv_inv, SplitMetacyclicGroup.a_def, SplitMetacyclicGroup.conj_s_inl, hu_val,
          mul_one, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one])
  let bwd : SplitMetacyclicGroup m n u hu →* ZMGroup m n r :=
    SemidirectProduct.lift (baseLiftHom m n r) (actLiftHom m n r)
      (base_act_equivariant hm hn u hu_val hu)
  MonoidHom.toMulEquiv fwd bwd
    (by
      ext
      · simpa [fwd, bwd, SplitMetacyclicGroup.a_def] using baseLiftHom_ofAdd_intCast m n r 1
      · dsimp only [fwd, bwd]
        rw [MonoidHom.comp_apply, lift_b, SplitMetacyclicGroup.s_def, ← map_inv, ← ofAdd_neg,
          SemidirectProduct.lift_inr, MonoidHom.id_apply]
        simpa using actLiftHom_ofAdd_intCast m n r (-1))
    (SemidirectProduct.hom_ext
      (MonoidHom.ext fun x ↦ by
        let z : ℤ := ZMod.cast (Multiplicative.toAdd x)
        have hx : x = Multiplicative.ofAdd (z : ZMod m) := by simp [z]
        rw [hx]
        change fwd (bwd (SemidirectProduct.inl (Multiplicative.ofAdd (z : ZMod m)))) =
          inlHom (Multiplicative.ofAdd (z : ZMod m))
        dsimp only [fwd, bwd]
        rw [SemidirectProduct.lift_inl, baseLiftHom_ofAdd_intCast, map_zpow, lift_a,
          SplitMetacyclicGroup.a_def]
        change inlHom (Multiplicative.ofAdd 1) ^ z = inlHom (Multiplicative.ofAdd (z : ZMod m))
        rw [← inlHom.map_zpow]
        congr 1
        apply Multiplicative.toAdd.injective
        simp [zsmul_eq_mul])
      (MonoidHom.ext fun y ↦ by
        let z : ℤ := ZMod.cast (Multiplicative.toAdd y)
        have hy : y = Multiplicative.ofAdd (z : ZMod n) := by simp [z]
        rw [hy]
        change fwd (bwd (SemidirectProduct.inr (Multiplicative.ofAdd (z : ZMod n)))) =
          inrHom (Multiplicative.ofAdd (z : ZMod n))
        dsimp only [fwd, bwd]
        rw [SemidirectProduct.lift_inr, actLiftHom_ofAdd_intCast, map_zpow, lift_b,
          SplitMetacyclicGroup.s_def, inv_zpow, zpow_neg, inv_inv]
        change inrHom (Multiplicative.ofAdd 1) ^ z = inrHom (Multiplicative.ofAdd (z : ZMod n))
        rw [← inrHom.map_zpow]
        congr 1
        apply Multiplicative.toAdd.injective
        simp [zsmul_eq_mul]))

/-- Forward evaluation of `mulEquivSplitMetacyclic` on `a m n r`. -/
@[simp, grind =]
theorem mulEquivSplitMetacyclic_a {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : (ZMod m)ˣ) (hu_val : (u : ZMod m) = (r : ZMod m)) (hu : u ^ n = 1) :
    mulEquivSplitMetacyclic hm hn u hu_val hu (a m n r) = SplitMetacyclicGroup.a m n u hu := by
  simp [mulEquivSplitMetacyclic]

/-- Forward evaluation of `mulEquivSplitMetacyclic` on `b m n r`. -/
@[simp, grind =]
theorem mulEquivSplitMetacyclic_b {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : (ZMod m)ˣ) (hu_val : (u : ZMod m) = (r : ZMod m)) (hu : u ^ n = 1) :
    mulEquivSplitMetacyclic hm hn u hu_val hu (b m n r) =
      (SplitMetacyclicGroup.s m n u hu)⁻¹ := by
  simp [mulEquivSplitMetacyclic]

/-- Inverse evaluation of `mulEquivSplitMetacyclic` on `SemidirectProduct.inl (ofAdd i)`. -/
@[simp, grind =]
theorem mulEquivSplitMetacyclic_symm_inl {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : (ZMod m)ˣ) (hu_val : (u : ZMod m) = (r : ZMod m)) (hu : u ^ n = 1) (i : ZMod m) :
    (mulEquivSplitMetacyclic hm hn u hu_val hu).symm
        (SemidirectProduct.inl (Multiplicative.ofAdd i)) =
      (a m n r) ^ (ZMod.cast i : ℤ) := by
  have hi : i = ((ZMod.cast i : ℤ) : ZMod m) := (ZMod.intCast_zmod_cast i).symm
  conv_lhs => rw [hi]
  simpa [mulEquivSplitMetacyclic] using baseLiftHom_ofAdd_intCast m n r (ZMod.cast i : ℤ)

/-- Inverse evaluation of `mulEquivSplitMetacyclic` on `SemidirectProduct.inr (ofAdd j)`. -/
@[simp, grind =]
theorem mulEquivSplitMetacyclic_symm_inr {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (u : (ZMod m)ˣ) (hu_val : (u : ZMod m) = (r : ZMod m)) (hu : u ^ n = 1) (j : ZMod n) :
    (mulEquivSplitMetacyclic hm hn u hu_val hu).symm
        (SemidirectProduct.inr (Multiplicative.ofAdd j)) =
      (b m n r) ^ (-(ZMod.cast j : ℤ)) := by
  have hj : j = ((ZMod.cast j : ℤ) : ZMod n) := (ZMod.intCast_zmod_cast j).symm
  conv_lhs => rw [hj]
  simpa [mulEquivSplitMetacyclic] using actLiftHom_ofAdd_intCast m n r (ZMod.cast j : ℤ)

/-- Finiteness of `ZMGroup m n r` whenever `0 < m`, `0 < n`, and `r ^ n ≡ 1 [MOD m]`. -/
theorem finite_of_modEq {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    Finite (ZMGroup m n r) := by
  let e := mulEquivSplitMetacyclic hm hn (scaleUnit m hn hr) (val_scaleUnit m hn hr)
    (scaleUnit_pow m hn hr)
  exact Nat.finite_of_card_ne_zero <| by
    rw [Nat.card_congr e.toEquiv, SplitMetacyclicGroup.nat_card]
    exact Nat.mul_ne_zero hm.ne' hn.ne'

/-- Order formula `Nat.card (ZMGroup m n r) = m * n` whenever `0 < m`, `0 < n`, and
`r ^ n ≡ 1 [MOD m]`. -/
theorem natCard_of_modEq {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    Nat.card (ZMGroup m n r) = m * n := by
  let e := mulEquivSplitMetacyclic hm hn (scaleUnit m hn hr) (val_scaleUnit m hn hr)
    (scaleUnit_pow m hn hr)
  rw [Nat.card_congr e.toEquiv, SplitMetacyclicGroup.nat_card]

/-- Exact order `orderOf (a m n r) = m` whenever `0 < m`, `0 < n`, and `r ^ n ≡ 1 [MOD m]`. -/
theorem orderOf_a_of_modEq {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    orderOf (a m n r) = m := by
  have : NeZero m := ⟨hm.ne'⟩
  let u := scaleUnit m hn hr
  let hu := scaleUnit_pow m hn hr
  let e := mulEquivSplitMetacyclic hm hn u (val_scaleUnit m hn hr) hu
  rw [← MulEquiv.orderOf_eq e, mulEquivSplitMetacyclic_a, SplitMetacyclicGroup.a_def,
    orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  change addOrderOf (1 : ZMod m) = m
  simp

/-- Exact order `orderOf (b m n r) = n` whenever `0 < m`, `0 < n`, and `r ^ n ≡ 1 [MOD m]`. -/
theorem orderOf_b_of_modEq {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    orderOf (b m n r) = n := by
  have : NeZero n := ⟨hn.ne'⟩
  let u := scaleUnit m hn hr
  let hu := scaleUnit_pow m hn hr
  let e := mulEquivSplitMetacyclic hm hn u (val_scaleUnit m hn hr) hu
  rw [← MulEquiv.orderOf_eq e, mulEquivSplitMetacyclic_b, orderOf_inv, SplitMetacyclicGroup.s_def,
    orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  change addOrderOf (1 : ZMod n) = n
  simp

/-- Cardinality of the cyclic base subgroup `⟨a⟩` is `m` whenever `0 < m`, `0 < n`, and
`r ^ n ≡ 1 [MOD m]`. -/
theorem natCard_zpowers_a {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    Nat.card (Subgroup.zpowers (a m n r)) = m := by
  rw [Nat.card_zpowers, orderOf_a_of_modEq hm hn hr]

/-- Cardinality of the cyclic acting subgroup `⟨b⟩` is `n` whenever `0 < m`, `0 < n`, and
`r ^ n ≡ 1 [MOD m]`. -/
theorem natCard_zpowers_b {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    Nat.card (Subgroup.zpowers (b m n r)) = n := by
  rw [Nat.card_zpowers, orderOf_b_of_modEq hm hn hr]

/-- The cyclic subgroup `⟨a⟩` is normal in `ZMGroup m n r` whenever `0 < m`, `0 < n`, and
`r ^ n ≡ 1 [MOD m]`. -/
theorem normal_zpowers_a {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    (Subgroup.zpowers (a m n r)).Normal := by
  let u := scaleUnit m hn hr
  let hu := scaleUnit_pow m hn hr
  let e := mulEquivSplitMetacyclic hm hn u (val_scaleUnit m hn hr) hu
  have hcomap : Subgroup.zpowers (a m n r) =
      (SplitMetacyclicGroup.baseSubgroup m n u hu).comap e.toMonoidHom := by
    refine le_antisymm (Subgroup.zpowers_le.mpr ?_) fun g hg ↦ ?_
    · simp [e, Subgroup.mem_comap, SplitMetacyclicGroup.mem_baseSubgroup_iff]
    · rw [Subgroup.mem_comap, SplitMetacyclicGroup.mem_baseSubgroup_iff] at hg
      let i : ZMod m := Multiplicative.toAdd (e g).left
      have heg : e g = SemidirectProduct.inl (Multiplicative.ofAdd i) :=
        SemidirectProduct.ext (ofAdd_toAdd _).symm hg
      have hg' := congrArg e.symm heg
      rw [MulEquiv.symm_apply_apply, mulEquivSplitMetacyclic_symm_inl] at hg'
      exact hg' ▸ Subgroup.zpow_mem_zpowers (a m n r) _
  rw [hcomap]
  exact Subgroup.Normal.comap (SplitMetacyclicGroup.normal_baseSubgroup m n u hu) e.toMonoidHom

/-- Under `0 < m`, `0 < n`, and `r ^ n ≡ 1 [MOD m]`, `⟨a⟩` and `⟨b⟩` intersect trivially. -/
theorem zpowers_a_inf_zpowers_b {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hr : r ^ n ≡ 1 [MOD m]) :
    Subgroup.zpowers (a m n r) ⊓ Subgroup.zpowers (b m n r) = ⊥ := by
  let u := scaleUnit m hn hr; let hu := scaleUnit_pow m hn hr
  let e := mulEquivSplitMetacyclic hm hn u (val_scaleUnit m hn hr) hu
  let inrHom : Multiplicative (ZMod n) →* SplitMetacyclicGroup m n u hu := SemidirectProduct.inr
  let inlHom : Multiplicative (ZMod m) →* SplitMetacyclicGroup m n u hu := SemidirectProduct.inl
  rw [eq_bot_iff]
  rintro g ⟨hga, hgb⟩
  obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hga
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hgb
  have hleft : (e ((b m n r) ^ j)).left = 1 := by
    rw [map_zpow, mulEquivSplitMetacyclic_b, inv_zpow, SplitMetacyclicGroup.s_def]
    change ((inrHom (Multiplicative.ofAdd 1) ^ j)⁻¹).left = 1
    rw [← inrHom.map_zpow, ← inrHom.map_inv]; rfl
  have hright : (e ((a m n r) ^ i)).right = 1 := by
    rw [map_zpow, mulEquivSplitMetacyclic_a, SplitMetacyclicGroup.a_def]
    change (inlHom (Multiplicative.ofAdd 1) ^ i).right = 1
    rw [← inlHom.map_zpow]; rfl
  exact Subgroup.mem_bot.mpr
    (e.injective ((SemidirectProduct.ext (hj ▸ hleft) hright).trans (map_one e).symm))

/-- Unique normal-form decomposition in `ZMGroup m n r`: when `0 < m`, `0 < n`, and
`r ^ n ≡ 1 [MOD m]`, every element `g` is uniquely of the form `b ^ x * a ^ y` with `x < n` and
`y < m`. -/
theorem existsUnique_b_pow_mul_a_pow {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hr : r ^ n ≡ 1 [MOD m]) (g : ZMGroup m n r) :
    ∃! p : ℕ × ℕ, p.1 < n ∧ p.2 < m ∧ (b m n r) ^ p.1 * (a m n r) ^ p.2 = g := by
  have : NeZero m := ⟨hm.ne'⟩; have : NeZero n := ⟨hn.ne'⟩
  let u := scaleUnit m hn hr; let hu := scaleUnit_pow m hn hr
  let e := mulEquivSplitMetacyclic hm hn u (val_scaleUnit m hn hr) hu
  let inrHom : Multiplicative (ZMod n) →* SplitMetacyclicGroup m n u hu := SemidirectProduct.inr
  let inlHom : Multiplicative (ZMod m) →* SplitMetacyclicGroup m n u hu := SemidirectProduct.inl
  have hcoord : ∀ x y : ℕ, e ((b m n r) ^ x * (a m n r) ^ y) =
      ⟨Multiplicative.ofAdd (((u ^ (-(x : ℤ)) : (ZMod m)ˣ) : ZMod m) * (y : ZMod m)),
        Multiplicative.ofAdd (-(x : ZMod n))⟩ := fun x y ↦ by
    have hb : e ((b m n r) ^ x) = inrHom (Multiplicative.ofAdd (-(x : ZMod n))) := by
      rw [map_pow, mulEquivSplitMetacyclic_b, inv_pow, SplitMetacyclicGroup.s_def]
      change (inrHom (Multiplicative.ofAdd 1) ^ x)⁻¹ = inrHom (Multiplicative.ofAdd (-(x : ZMod n)))
      rw [← inrHom.map_pow, ← inrHom.map_inv, ← ofAdd_nsmul, ← ofAdd_neg, nsmul_eq_mul, mul_one]
    have ha : e ((a m n r) ^ y) = inlHom (Multiplicative.ofAdd (y : ZMod m)) := by
      rw [map_pow, mulEquivSplitMetacyclic_a, SplitMetacyclicGroup.a_def]
      change inlHom (Multiplicative.ofAdd 1) ^ y = inlHom (Multiplicative.ofAdd (y : ZMod m))
      rw [← inlHom.map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
    rw [map_mul, hb, ha]
    refine SemidirectProduct.ext ?_ (by simp [inrHom, inlHom])
    have hact := SplitMetacyclicGroup.action_ofAdd_intCast hu (-(x : ℤ)) (y : ZMod m)
    rw [Int.cast_neg, Int.cast_natCast] at hact; dsimp only [inrHom, inlHom]
    rw [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      one_mul, SemidirectProduct.left_inl, hact]
  let x₀ : ℕ := (-Multiplicative.toAdd (e g).right).val
  let y₀ : ℕ := (((u ^ (x₀ : ℤ) : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd (e g).left).val
  refine ⟨(x₀, y₀), ⟨ZMod.val_lt _, ZMod.val_lt _, e.injective ?_⟩, ?_⟩
  · rw [hcoord]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · simp only [toAdd_ofAdd, y₀, ZMod.natCast_zmod_val, ← mul_assoc, ← Units.val_mul,
        ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
    · simp only [toAdd_ofAdd, x₀, ZMod.natCast_zmod_val, neg_neg]
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    dsimp only at hx hy hxy
    have he := (hcoord x y).symm.trans (congrArg e hxy)
    have hr_eq : -(x : ZMod n) = Multiplicative.toAdd (e g).right :=
      Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right he)
    have hx_cast : (x : ZMod n) = -Multiplicative.toAdd (e g).right := by linear_combination -hr_eq
    have hx_eq : x = x₀ := by rw [← ZMod.val_natCast_of_lt hx, hx_cast]
    have hl_eq : (((u ^ (-(x : ℤ)) : (ZMod m)ˣ) : ZMod m) * (y : ZMod m)) =
        Multiplicative.toAdd (e g).left :=
      Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left he)
    have hy_cast : (y : ZMod m) =
        ((u ^ (x₀ : ℤ) : (ZMod m)ˣ) : ZMod m) * Multiplicative.toAdd (e g).left := by
      rw [← hx_eq, ← hl_eq, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_mul]
    exact Prod.ext hx_eq (by rw [← ZMod.val_natCast_of_lt hy, hy_cast])

end Semidirect

/-! ### 3. Standing Parameter Conditions, Multiplicative Order, and Center -/

section ValidParams

/-- Standing arithmetic conditions on $(m, n, r)$ defining a genuine ZM-group $\mathrm{ZM}(m,n,r)$:
$2 \le m$, $1 \le n$, $1 \le r$, $\gcd(m, n) = \gcd(m, r - 1) = 1$, and
$r^n \equiv 1 \pmod{m}$. -/
@[expose] def ValidParams (m n r : ℕ) : Prop :=
  2 ≤ m ∧ 1 ≤ n ∧ 1 ≤ r ∧ m.Coprime n ∧ m.Coprime (r - 1) ∧ r ^ n ≡ 1 [MOD m]

/-- Definitional equation for `ZMGroup.ValidParams`. -/
theorem validParams_def (m n r : ℕ) :
    ValidParams m n r =
      (2 ≤ m ∧ 1 ≤ n ∧ 1 ≤ r ∧ m.Coprime n ∧ m.Coprime (r - 1) ∧ r ^ n ≡ 1 [MOD m]) := rfl

/-- Unfolded characterization of `ZMGroup.ValidParams`. -/
@[simp, grind =]
theorem validParams_iff {m n r : ℕ} :
    ValidParams m n r ↔
      2 ≤ m ∧ 1 ≤ n ∧ 1 ≤ r ∧ m.Coprime n ∧ m.Coprime (r - 1) ∧ r ^ n ≡ 1 [MOD m] := Iff.rfl

/-- Under `ValidParams m n r`, `0 < m`. -/
theorem ValidParams.pos_m {m n r : ℕ} (h : ValidParams m n r) : 0 < m := by
  have := h.1; omega

/-- Under `ValidParams m n r`, `0 < n`. -/
theorem ValidParams.pos_n {m n r : ℕ} (h : ValidParams m n r) : 0 < n := h.2.1

/-- Under `ValidParams m n r`, `m` does not divide `r - 1`. -/
theorem ValidParams.not_dvd_sub_one {m n r : ℕ} (h : ValidParams m n r) : ¬ m ∣ r - 1 := by
  intro hdvd
  have hm1 : m ∣ 1 := h.2.2.2.2.1.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd
  have := Nat.le_of_dvd one_pos hm1
  have := h.1
  omega

/-- Under `ValidParams m n r`, `2 ≤ r` (so `1 ≤ r - 1`). -/
theorem ValidParams.two_le_r {m n r : ℕ} (h : ValidParams m n r) : 2 ≤ r := by
  have hr1 := h.2.2.1
  by_contra hlt
  have hr_eq : r = 1 := by omega
  exact h.not_dvd_sub_one (by simp [hr_eq])

/-- Under `ValidParams m n r`, `m` and `r` are coprime. -/
theorem ValidParams.coprime_m_r {m n r : ℕ} (h : ValidParams m n r) : m.Coprime r := by
  have : NeZero m := ⟨h.pos_m.ne'⟩
  have hu : IsUnit (r : ZMod m) := (scaleUnit m h.pos_n h.2.2.2.2.2).isUnit
  exact ((ZMod.isUnit_iff_coprime r m).mp hu).symm

/-- Under `ValidParams m n r`, `m` is odd. -/
theorem ValidParams.odd_m {m n r : ℕ} (h : ValidParams m n r) : Odd m := by
  rw [← Nat.not_even_iff_odd]; intro hm_even
  have h2m : 2 ∣ m := hm_even.two_dvd
  have h2r : ¬ 2 ∣ r := fun hd ↦ by
    have := Nat.dvd_gcd dvd_rfl hd
    rw [(h.coprime_m_r.coprime_dvd_left h2m).gcd_eq_one] at this; omega
  have h2r1 : ¬ 2 ∣ r - 1 := fun hd ↦ by
    have := Nat.dvd_gcd dvd_rfl hd
    rw [(h.2.2.2.2.1.coprime_dvd_left h2m).gcd_eq_one] at this; omega
  have := h.two_le_r; omega

/-- Under `ValidParams m n r`, `3 ≤ m`. -/
theorem ValidParams.three_le_m {m n r : ℕ} (h : ValidParams m n r) : 3 ≤ m := by
  obtain ⟨k, hk⟩ := h.odd_m; have := h.1; omega

/-- Under `ValidParams m n r`, `2 ≤ n`. -/
theorem ValidParams.two_le_n {m n r : ℕ} (h : ValidParams m n r) : 2 ≤ n := by
  have := h.2.1; by_contra hlt
  have hn_eq : n = 1 := by omega
  have hmod : r ≡ 1 [MOD m] := by simpa [hn_eq] using h.2.2.2.2.2
  exact h.not_dvd_sub_one ((Nat.modEq_iff_dvd' h.2.2.1).mp hmod.symm)

/-- Under `1 ≤ m`, `1 ≤ n`, `1 ≤ r`, `m.Coprime (r - 1)`, and `r ^ n ≡ 1 [MOD m]`,
`ZMGroup m n r` is non-commutative if and only if `2 ≤ m`. -/
theorem not_isMulCommutative_iff {m n r : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hr1 : 1 ≤ r)
    (hmr : m.Coprime (r - 1)) (hmod : r ^ n ≡ 1 [MOD m]) :
    ¬ IsMulCommutative (ZMGroup m n r) ↔ 2 ≤ m := by
  let u := scaleUnit m hn hmod; let hu := scaleUnit_pow m hn hmod
  let e := mulEquivSplitMetacyclic hm hn u (val_scaleUnit m hn hmod) hu
  have hcomm_iff : IsMulCommutative (ZMGroup m n r) ↔
      IsMulCommutative (SplitMetacyclicGroup m n u hu) :=
    ⟨fun hc ↦ ⟨⟨fun x y ↦ e.symm.injective (by simp [hc.is_comm.comm])⟩⟩,
     fun hc ↦ ⟨⟨fun x y ↦ e.injective (by simp [hc.is_comm.comm])⟩⟩⟩
  rw [hcomm_iff, SplitMetacyclicGroup.isMulCommutative_iff]
  refine ⟨fun hne ↦ ?_, fun hm2 hu1 ↦ ?_⟩
  · by_contra hlt; obtain rfl : m = 1 := by omega
    exact hne (Subsingleton.elim _ _)
  · have hval : (r : ZMod m) = (1 : ZMod m) := congrArg Units.val hu1
    have hrmod : r ≡ 1 [MOD m] := (ZMod.natCast_eq_natCast_iff r 1 m).mp (by simpa using hval)
    have hm1 : m ∣ 1 :=
      hmr.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl ((Nat.modEq_iff_dvd' hr1).mp hrmod.symm)
    have := Nat.le_of_dvd one_pos hm1; omega

/-- Under `ValidParams m n r`, `ZMGroup m n r` is finite. -/
theorem ValidParams.finite {m n r : ℕ} (h : ValidParams m n r) : Finite (ZMGroup m n r) :=
  finite_of_modEq h.pos_m h.pos_n h.2.2.2.2.2

/-- Under `ValidParams m n r`, `ZMGroup m n r` is non-commutative. -/
theorem ValidParams.not_isMulCommutative {m n r : ℕ} (h : ValidParams m n r) :
    ¬ IsMulCommutative (ZMGroup m n r) :=
  (not_isMulCommutative_iff h.pos_m h.pos_n h.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).mpr h.1

/-- Under `ValidParams m n r`, `ZMGroup m n r` is not cyclic. -/
theorem ValidParams.not_isCyclic {m n r : ℕ} (h : ValidParams m n r) :
    ¬ IsCyclic (ZMGroup m n r) := fun hcyc ↦
  h.not_isMulCommutative hcyc.isMulCommutative

end ValidParams

section MultOrderAndCenter

/-- The multiplicative order $d = o_m(r)$ of $r$ modulo $m$, defined as `orderOf (r : ZMod m)`. -/
@[expose] noncomputable def multOrder (m r : ℕ) : ℕ := orderOf (r : ZMod m)

/-- Definitional equation for `ZMGroup.multOrder`. -/
theorem multOrder_def (m r : ℕ) : multOrder m r = orderOf (r : ZMod m) := rfl

/-- When `1 ≤ n` and `r ^ n ≡ 1 [MOD m]`, `(r : ZMod m)` is a unit. -/
theorem isUnit_natCast_of_modEq {m n r : ℕ} (hn : 1 ≤ n) (hr : r ^ n ≡ 1 [MOD m]) :
    IsUnit (r : ZMod m) :=
  (scaleUnit m hn hr).isUnit

/-- When `1 ≤ n` and `r ^ n ≡ 1 [MOD m]`, `(r : ZMod m)` has finite multiplicative order. -/
theorem isOfFinOrder_natCast_of_modEq {m n r : ℕ} (hn : 1 ≤ n) (hr : r ^ n ≡ 1 [MOD m]) :
    IsOfFinOrder (r : ZMod m) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
    rw [← Nat.cast_pow]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (r ^ n) 1 m).mpr hr⟩

/-- When `1 ≤ n` and `r ^ n ≡ 1 [MOD m]`, `0 < multOrder m r`. -/
theorem multOrder_pos {m n r : ℕ} (hn : 1 ≤ n) (hr : r ^ n ≡ 1 [MOD m]) :
    0 < multOrder m r :=
  orderOf_pos_iff.mpr (isOfFinOrder_natCast_of_modEq hn hr)

/-- Divisibility characterization of `ZMGroup.multOrder`: for any `m, r, k : ℕ`,
`multOrder m r ∣ k ↔ r ^ k ≡ 1 [MOD m]`. -/
theorem multOrder_dvd_iff_modEq {m r k : ℕ} :
    multOrder m r ∣ k ↔ r ^ k ≡ 1 [MOD m] := by
  rw [multOrder_def, orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow, ← Nat.cast_one,
    ZMod.natCast_eq_natCast_iff]

/-- Whenever `r ^ n ≡ 1 [MOD m]`, `multOrder m r` divides `n`. -/
theorem multOrder_dvd_of_modEq {m n r : ℕ} (hr : r ^ n ≡ 1 [MOD m]) :
    multOrder m r ∣ n :=
  multOrder_dvd_iff_modEq.mpr hr

/-- Infimum characterization matching $d = \min\{k \in \mathbb{N}^* \mid r^k \equiv 1 \pmod m\}$
whenever `1 ≤ n` and `r ^ n ≡ 1 [MOD m]`. -/
theorem multOrder_eq_sInf {m n r : ℕ} (hn : 1 ≤ n) (hr : r ^ n ≡ 1 [MOD m]) :
    multOrder m r = sInf {k : ℕ | 1 ≤ k ∧ r ^ k ≡ 1 [MOD m]} := by
  have hd_pos : 1 ≤ multOrder m r := multOrder_pos hn hr
  have hl : IsLeast {k : ℕ | 1 ≤ k ∧ r ^ k ≡ 1 [MOD m]} (multOrder m r) :=
    ⟨⟨hd_pos, multOrder_dvd_iff_modEq.mp dvd_rfl⟩, fun k ⟨hk1, hmod⟩ ↦
      Nat.le_of_dvd hk1 (multOrder_dvd_iff_modEq.mpr hmod)⟩
  exact hl.csInf_eq.symm

/-- Under `ValidParams m n r`, `2 ≤ multOrder m r`. -/
theorem ValidParams.two_le_multOrder {m n r : ℕ} (h : ValidParams m n r) :
    2 ≤ multOrder m r := by
  have hd_pos : 1 ≤ multOrder m r := multOrder_pos h.2.1 h.2.2.2.2.2
  by_contra hlt
  have hd1 : multOrder m r = 1 := by omega
  have hmod : r ^ 1 ≡ 1 [MOD m] := multOrder_dvd_iff_modEq.mp (hd1 ▸ dvd_rfl)
  rw [pow_one] at hmod
  exact h.not_dvd_sub_one ((Nat.modEq_iff_dvd' h.2.2.1).mp hmod.symm)

/-- Under `ValidParams m n r`, `multOrder m r ≠ 1`. -/
theorem ValidParams.multOrder_ne_one {m n r : ℕ} (h : ValidParams m n r) :
    multOrder m r ≠ 1 := by
  have := h.two_le_multOrder; omega

/-- **Center of a ZM-group**: under `ValidParams m n r`,
$Z(\mathrm{ZM}(m, n, r)) = \langle b^d \rangle$ where $d = o_m(r)$. -/
theorem center_eq {m n r : ℕ} (h : ValidParams m n r) :
    Subgroup.center (ZMGroup m n r) = Subgroup.zpowers ((b m n r) ^ multOrder m r) := by
  let d := multOrder m r
  have hord_a : orderOf (a m n r) = m := orderOf_a_of_modEq h.pos_m h.pos_n h.2.2.2.2.2
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · obtain ⟨⟨x, y⟩, ⟨hx, hy, rfl⟩, -⟩ :=
      existsUnique_b_pow_mul_a_pow h.pos_m h.pos_n h.2.2.2.2.2 g
    dsimp only at hx hy hg ⊢
    rw [Subgroup.mem_center_iff] at hg
    have hcomm_a : a m n r * ((b m n r) ^ x * (a m n r) ^ y) =
        ((b m n r) ^ x * (a m n r) ^ y) * a m n r := hg (a m n r)
    have ha_lhs : a m n r * ((b m n r) ^ x * (a m n r) ^ y) =
        (b m n r) ^ x * ((a m n r) ^ (r ^ x) * (a m n r) ^ y) := by
      have h1 := a_pow_mul_b_pow m n r 1 x
      rw [pow_one, one_mul] at h1
      rw [← mul_assoc, h1, mul_assoc]
    have ha_rhs : ((b m n r) ^ x * (a m n r) ^ y) * a m n r =
        (b m n r) ^ x * ((a m n r) ^ 1 * (a m n r) ^ y) := by
      rw [mul_assoc, ← pow_succ, ← pow_add, add_comm y 1, pow_add]
    rw [ha_lhs, ha_rhs] at hcomm_a
    have ha_eq : (a m n r) ^ (r ^ x) = (a m n r) ^ 1 :=
      mul_right_cancel (mul_left_cancel hcomm_a)
    have hd_dvd_x : d ∣ x := multOrder_dvd_iff_modEq.mpr (by rwa [← hord_a, ← pow_eq_pow_iff_modEq])
    have hcomm_b : b m n r * ((b m n r) ^ x * (a m n r) ^ y) =
        ((b m n r) ^ x * (a m n r) ^ y) * b m n r := hg (b m n r)
    rw [← mul_assoc, ← pow_succ', mul_assoc ((b m n r) ^ x), a_pow_mul_b, ← mul_assoc,
      ← pow_succ] at hcomm_b
    have hyr_mod : y * r ≡ y [MOD m] := by
      rw [← hord_a, ← pow_eq_pow_iff_modEq]
      exact (mul_left_cancel hcomm_b).symm
    have hm_dvd_sub : m ∣ y * (r - 1) := by
      rw [Nat.mul_sub_one]
      exact (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_right y h.2.2.1)).mp hyr_mod.symm
    have hy0 : y = 0 :=
      Nat.eq_zero_of_dvd_of_lt (h.2.2.2.2.1.dvd_of_dvd_mul_right hm_dvd_sub) hy
    obtain ⟨q, rfl⟩ := hd_dvd_x
    rw [hy0, pow_zero, mul_one, pow_mul]
    exact pow_mem (Subgroup.mem_zpowers _) q
  · have htop : (⊤ : Subgroup (ZMGroup m n r)) ≤
        Subgroup.centralizer ({(b m n r) ^ d} : Set (ZMGroup m n r)) := by
      rw [← closure_a_b m n r, Subgroup.closure_le]
      rintro z (rfl | rfl)
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw]
        have h1 := a_pow_mul_b_pow m n r 1 d
        rw [pow_one, one_mul] at h1
        have hrd_eq : (a m n r) ^ (r ^ d) = (a m n r) ^ 1 := by
          rw [pow_eq_pow_iff_modEq, hord_a]
          exact multOrder_dvd_iff_modEq.mp dvd_rfl
        rw [h1, hrd_eq, pow_one]
      · rw [SetLike.mem_coe, Subgroup.mem_centralizer_iff]
        intro w hw
        rw [Set.mem_singleton_iff.mp hw, ← pow_succ, ← pow_succ']
    rw [Subgroup.mem_center_iff]
    intro g
    have hg := htop (Subgroup.mem_top g)
    rw [Subgroup.mem_centralizer_iff] at hg
    exact (hg ((b m n r) ^ d) (Set.mem_singleton _)).symm

/-- **Cardinality of the center of a ZM-group**: under `ValidParams m n r`,
$|Z(\mathrm{ZM}(m, n, r))| = n / o_m(r)$. -/
theorem natCard_center {m n r : ℕ} (h : ValidParams m n r) :
    Nat.card (Subgroup.center (ZMGroup m n r)) = n / multOrder m r := by
  have := h.finite
  rw [center_eq h, Nat.card_zpowers, orderOf_pow,
    orderOf_b_of_modEq h.pos_m h.pos_n h.2.2.2.2.2,
    Nat.gcd_eq_right (multOrder_dvd_of_modEq h.2.2.2.2.2)]

end MultOrderAndCenter

section ConcreteExamples

/-- `ValidParams 3 2 2` holds (corresponding to $S_3 \cong \mathrm{ZM}(3, 2, 2)$). -/
theorem validParams_3_2_2 : ValidParams 3 2 2 := by
  rw [validParams_iff]; decide

/-- `ValidParams 3 4 2` holds (corresponding to $\mathrm{Dic}_3 \cong \mathrm{ZM}(3, 4, 2)$). -/
theorem validParams_3_4_2 : ValidParams 3 4 2 := by
  rw [validParams_iff]; decide

/-- `(13, 6, 2)` does not satisfy `ValidParams` because
$2^6 = 64 \equiv 12 \not\equiv 1 \pmod{13}$. -/
theorem not_validParams_13_6_2 : ¬ ValidParams 13 6 2 := by
  rw [validParams_iff]; decide

/-- Multiplicative order $o_{13}(2) = 12$ (rather than $2$). -/
theorem multOrder_13_2 : multOrder 13 2 = 12 := by
  have hdvd : multOrder 13 2 ∣ 12 := multOrder_dvd_iff_modEq.mpr (by decide)
  have hpos : 0 < multOrder 13 2 := multOrder_pos (n := 12) (by decide) (by decide)
  have hle : multOrder 13 2 ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  have hpow : (2 : ZMod 13) ^ multOrder 13 2 = 1 := pow_orderOf_eq_one (2 : ZMod 13)
  set k := multOrder 13 2
  interval_cases k <;> revert hpow <;> decide

/-- In `ZMGroup 13 6 2`, the relations $a^{13} = 1$, $b^6 = 1$, and $b^{-1} a b = a^2$ force
$a = 1$, collapsing `ZMGroup 13 6 2` to a cyclic group of cardinality $6$ (rather than $78$). -/
theorem natCard_zmGroup_13_6_2 : Nat.card (ZMGroup 13 6 2) = 6 := by
  have ha1 : a 13 6 2 = 1 := by
    have hconj6 : ((b 13 6 2)⁻¹) ^ 6 * a 13 6 2 * (((b 13 6 2)⁻¹) ^ 6)⁻¹ = (a 13 6 2) ^ 64 := by
      simpa using conj_b_inv_pow_a_zpow 13 6 2 6 1
    rw [inv_pow, b_pow_self, inv_one, inv_one, one_mul, mul_one] at hconj6
    have ha65 : (a 13 6 2) ^ 65 = 1 := by
      rw [show (65 : ℕ) = 13 * 5 by decide, pow_mul, a_pow_self, one_pow]
    have ha2 : (a 13 6 2) ^ 2 = 1 := by
      calc (a 13 6 2) ^ 2
          = a 13 6 2 * a 13 6 2 := sq _
        _ = (a 13 6 2) ^ 64 * a 13 6 2 := by nth_rw 1 [hconj6]
        _ = (a 13 6 2) ^ 65 := by rw [← pow_succ]
        _ = 1 := ha65
    calc a 13 6 2
        = (a 13 6 2) ^ 13 * a 13 6 2 := by rw [a_pow_self, one_mul]
      _ = ((a 13 6 2) ^ 2) ^ 7 := by rw [← pow_succ, ← pow_mul]
      _ = 1 := by rw [ha2, one_pow]
  let fwd : ZMGroup 13 6 2 →* Multiplicative (ZMod 6) :=
    lift 1 (Multiplicative.ofAdd (-1)) (one_pow 13)
      (by rw [← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero])
      (by simp)
  let e : ZMGroup 13 6 2 ≃* Multiplicative (ZMod 6) :=
    MonoidHom.toMulEquiv fwd (actLiftHom 13 6 2)
      (by
        ext
        · simp [fwd, ha1]
        · simpa [fwd] using actLiftHom_ofAdd_intCast 13 6 2 (-1))
      (MonoidHom.ext fun x ↦ by
        let z : ℤ := ZMod.cast (Multiplicative.toAdd x)
        have hx : x = Multiplicative.ofAdd (z : ZMod 6) := by simp [z]
        rw [hx, MonoidHom.comp_apply, actLiftHom_ofAdd_intCast, map_zpow]
        dsimp only [fwd]
        rw [lift_b]
        apply Multiplicative.toAdd.injective
        simp [zsmul_eq_mul])
  rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- Repaired parameter triple `(13, 6, 12)` satisfies `ValidParams` (giving a genuine ZM-group of
order $78$). -/
theorem validParams_13_6_12 : ValidParams 13 6 12 := by
  rw [validParams_iff]; decide

/-- Multiplicative order $o_{13}(12) = 2$. -/
theorem multOrder_13_12 : multOrder 13 12 = 2 := by
  have hdvd : multOrder 13 12 ∣ 2 := multOrder_dvd_iff_modEq.mpr (by decide)
  have hpos : 0 < multOrder 13 12 := multOrder_pos (n := 2) (by decide) (by decide)
  have hle : multOrder 13 12 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpow : (12 : ZMod 13) ^ multOrder 13 12 = 1 := pow_orderOf_eq_one (12 : ZMod 13)
  set k := multOrder 13 12
  interval_cases k <;> revert hpow <;> decide

/-- `ValidParams 13 12 12` holds. -/
theorem validParams_13_12_12 : ValidParams 13 12 12 := by
  rw [validParams_iff]; decide

end ConcreteExamples

end ZMGroup

end Papers.arxiv_2412_08782

end
