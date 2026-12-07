module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Luis Castiglioni, Rodolfo
   Ertola-Biraben, "Assume-guarantee contract algebras are dp-algebras", arXiv:2402.12514 (v3),
   https://arxiv.org/abs/2402.12514. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12514.CategoricalEquivalence
public import Papers.arxiv_2402_12514.Varieties

/-!
# Term Equivalences for Centred Three-Valued dp-Algebras

This module formalizes Section 5.4 (Theorem 5.10, `\label{MainThm}`) of Castiglioni and
Ertola-Biraben, *Assume-guarantee contract algebras are dp-algebras* (`arXiv:2402.12514v3`):

1. **Term equivalence between `B3SM` and `C3DP`**: mutual term translations
   `BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra` (`¬x := ~(x * ⊤)`, `Dx := ~x * ⊤`, `c := 1`)
   and `C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid`
   (`x * y := (x ⊓ ¬¬y) ⊔ (¬¬x ⊓ y)`, `~x := Dx ⊓ (x ⊔ ¬x)`, `1 := c`), their round-trip
   identities, and the bundled equivalence `b3smTermEquivC3DP`.
2. **Term equivalence between `C3DP` and `C3Ł`**: mutual term translations
   `C3DPAlgebra.toC3LAlgebra` (`~x := Dx ⊓ (x ⊔ ¬x)`, `∇x := ¬¬x`, `z := c`) and
   `C3LAlgebra.toC3DPAlgebra` (`¬x := ~∇x`, `Dx := ∇~x`, `c := z`), their round-trip identities,
   and the bundled equivalence `c3dpTermEquivC3L`.
3. **Term equivalence between `C3DP` and `C3MV`**: mutual term translations
   `C3DPAlgebra.toC3MVAlgebra` (`0 := ⊥`, `c := c`, `~x := Dx ⊓ (x ⊔ ¬x)`,
   `x ⊕ y := (x ⊔ ¬¬y) ⊓ (¬¬x ⊔ y)`) and `C3MVAlgebra.toC3DPAlgebra`
   (`c := c`, `⊥ := 0`, `⊤ := ~0`, `¬x := ~(x ⊕ x)`, `Dx := ~x ⊕ ~x`,
   `x ⊔ y := ~(~x ⊕ y) ⊕ y`, `x ⊓ y := ~(~x ⊕ ~(~x ⊕ y))`), their round-trip identities, and
   the bundled equivalence `c3dpTermEquivC3MV`.

## Main declarations

- `Papers.«arxiv-2402.12514».BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra`,
  `Papers.«arxiv-2402.12514».C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid`,
  `Papers.«arxiv-2402.12514».b3smTermEquivC3DP`: term equivalence between `B3SM` and `C3DP`.
- `Papers.«arxiv-2402.12514».C3DPAlgebra.toC3LAlgebra`,
  `Papers.«arxiv-2402.12514».C3LAlgebra.toC3DPAlgebra`,
  `Papers.«arxiv-2402.12514».c3dpTermEquivC3L`: term equivalence between `C3DP` and `C3Ł`.
- `Papers.«arxiv-2402.12514».C3DPAlgebra.toC3MVAlgebra`,
  `Papers.«arxiv-2402.12514».C3MVAlgebra.toC3DPAlgebra`,
  `Papers.«arxiv-2402.12514».c3dpTermEquivC3MV`: term equivalence between `C3DP` and `C3MV`.

## Source correspondence

- Theorem 5.10 (`\label{MainThm}`, `AGCs_are_dps.tex:610-640`):
  `BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra`,
  `C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid`,
  `toC3DPAlgebra_toBoundedThreeValuedSugiharaMonoid`,
  `toBoundedThreeValuedSugiharaMonoid_toC3DPAlgebra`, `b3smTermEquivC3DP`,
  `C3DPAlgebra.toC3LAlgebra`, `C3LAlgebra.toC3DPAlgebra`, `toC3LAlgebra_toC3DPAlgebra`,
  `toC3DPAlgebra_toC3LAlgebra`, `c3dpTermEquivC3L`,
  `C3DPAlgebra.toC3MVAlgebra`, `C3MVAlgebra.toC3DPAlgebra`, `toC3MVAlgebra_toC3DPAlgebra`,
  `toC3DPAlgebra_toC3MVAlgebra`, `c3dpTermEquivC3MV` (in `AGCs_are_dps.tex:637-639`, line 637
  gives the $\mathsf{C3MV} \to \mathsf{C3DP}$ direction `C3MVAlgebra.toC3DPAlgebra` and line 639
  gives the $\mathsf{C3DP} \to \mathsf{C3MV}$ direction `C3DPAlgebra.toC3MVAlgebra`).
-/

@[expose] public section

namespace Papers.arxiv_2402_12514

universe u

/-! ### Section 5.4.1: Term Equivalence Between `B3SM` and `C3DP` -/

namespace BoundedThreeValuedSugiharaMonoid

open OddSugiharaMonoid BoundedOddSugiharaMonoid

section
variable {A : Type u} [BoundedThreeValuedSugiharaMonoid A]

/-- In a bounded three-valued Sugihara monoid, `x ⊔ ~(x * ⊤) = x ⊔ ~x`. -/
theorem sup_sInv_mul_top_eq_sup_sInv (x : A) : x ⊔ sInv (x * ⊤) = x ⊔ sInv x := by
  rw [← sInv_inj, sInv_sup, sInv_sInv, sInv_inf_mul_top, sInv_sup, sInv_sInv, inf_comm]

/-- In a bounded three-valued Sugihara monoid, `(~x * ⊤) ⊓ (x ⊔ ~(x * ⊤)) = ~x`. -/
theorem mul_top_sInv_inf_sup_sInv_mul_top (x : A) :
    (sInv x * ⊤) ⊓ (x ⊔ sInv (x * ⊤)) = sInv x := by
  rw [sup_sInv_mul_top_eq_sup_sInv, inf_sup_left, inf_comm (sInv x * ⊤) x]
  have h1 := sInv_inf_mul_top (sInv x); rw [sInv_sInv] at h1
  rw [h1, inf_eq_right.mpr (le_mul_top (sInv x)), sup_comm, sup_inf_self]
end

/-- Construct a `C3DPAlgebra` structure on a bounded three-valued Sugihara monoid `A` by setting
`pcompl x := ~(x * ⊤)`, `dpcompl x := ~x * ⊤`, and `center := 1`. -/
@[instance_reducible]
def toC3DPAlgebra (A : Type u) [inst : BoundedThreeValuedSugiharaMonoid A] : C3DPAlgebra A where
  __ := inst.toDistribLattice
  __ := inst.toBoundedOrder
  pcompl x := sInv (x * ⊤)
  dpcompl x := sInv x * ⊤
  center := 1
  le_pcompl_iff a b := by
    rw [inf_comm]
    constructor
    · intro hb
      exact le_bot_iff.mp ((inf_le_inf_left a hb).trans (inf_sInv_mul_top_eq_bot a).le)
    · intro hab
      have hmul : (a * ⊤) ⊓ (b * ⊤) = ⊥ := by rw [← inf_mul_top, hab, bot_mul]
      calc b ≤ b * ⊤ := le_mul_top b
        _ = (b * ⊤) ⊓ ((a * ⊤) ⊔ sInv (a * ⊤)) := by rw [mul_top_sup_sInv_mul_top, inf_top_eq]
        _ = ((b * ⊤) ⊓ (a * ⊤)) ⊔ ((b * ⊤) ⊓ sInv (a * ⊤)) := inf_sup_left _ _ _
        _ = (b * ⊤) ⊓ sInv (a * ⊤) := by rw [inf_comm (b * ⊤) (a * ⊤), hmul, bot_sup_eq]
        _ ≤ sInv (a * ⊤) := inf_le_right
  dpcompl_le_iff a b := by
    rw [sup_comm, ← sInv_inj, sInv_sup, sInv_top, ← sInv_le_sInv_iff]
    constructor
    · intro hb
      exact le_bot_iff.mp ((inf_le_inf_left (sInv a) hb).trans
        (inf_sInv_mul_top_eq_bot (sInv a)).le)
    · intro hab
      have hmul : (sInv a * ⊤) ⊓ (sInv b * ⊤) = ⊥ := by rw [← inf_mul_top, hab, bot_mul]
      calc sInv b ≤ sInv b * ⊤ := le_mul_top (sInv b)
        _ = (sInv b * ⊤) ⊓ ((sInv a * ⊤) ⊔ sInv (sInv a * ⊤)) := by
          rw [mul_top_sup_sInv_mul_top, inf_top_eq]
        _ = ((sInv b * ⊤) ⊓ (sInv a * ⊤)) ⊔ ((sInv b * ⊤) ⊓ sInv (sInv a * ⊤)) :=
          inf_sup_left _ _ _
        _ = (sInv b * ⊤) ⊓ sInv (sInv a * ⊤) := by
          rw [inf_comm (sInv b * ⊤) (sInv a * ⊤), hmul, bot_sup_eq]
        _ ≤ sInv (sInv a * ⊤) := inf_le_right
  pcompl_sup_pcompl_pcompl x := by
    rw [sInv_mul_top_mul_top, sInv_sInv, sup_comm]; exact mul_top_sup_sInv_mul_top x
  dpcompl_inf_dpcompl_dpcompl x := by
    rw [sInv_mul_top_mul_top]; exact mul_top_inf_sInv_mul_top (sInv x)
  pcompl_eq_and_dpcompl_eq_imp_eq {a b} hp hd := by
    have hvar : ∀ u v : A, u ⊓ (sInv u * ⊤) ≤ v ⊔ sInv (v * ⊤) := by
      intro u v
      have h1 := sInv_inf_mul_top (sInv u); rw [sInv_sInv] at h1
      have hu : u ⊓ (sInv u * ⊤) ≤ 1 := by rw [h1, inf_comm]; exact inf_sInv_self_le_one u
      exact hu.trans (one_le_sup_sInv_mul_top v)
    have hle : ∀ u v : A, sInv (u * ⊤) = sInv (v * ⊤) → sInv u * ⊤ = sInv v * ⊤ → u ≤ v := by
      intro u v hpu hdpu
      have hutop : u * ⊤ = v * ⊤ := sInv_inj.mp hpu
      have hvtop : v ⊔ (sInv v * ⊤) = ⊤ := by
        rw [← sInv_inj, sInv_sup, sInv_top, inf_sInv_mul_top_eq_bot]
      have hu1 : u ≤ v ⊔ sInv (v * ⊤) := by
        calc
          u = u ⊓ ⊤ := (inf_top_eq u).symm
          _ = u ⊓ (v ⊔ (sInv v * ⊤)) := by rw [hvtop]
          _ = (u ⊓ v) ⊔ (u ⊓ (sInv v * ⊤)) := inf_sup_left _ _ _
          _ = (u ⊓ v) ⊔ (u ⊓ (sInv u * ⊤)) := by rw [← hdpu]
          _ ≤ v ⊔ (v ⊔ sInv (v * ⊤)) := sup_le_sup inf_le_right (hvar u v)
          _ = (v ⊔ v) ⊔ sInv (v * ⊤) := (sup_assoc _ _ _).symm
          _ = v ⊔ sInv (v * ⊤) := by rw [sup_idem]
      calc
        u = u ⊓ (u * ⊤) := left_eq_inf.mpr (le_mul_top u)
        _ = u ⊓ (v * ⊤) := by rw [hutop]
        _ ≤ (v ⊔ sInv (v * ⊤)) ⊓ (v * ⊤) := inf_le_inf_right _ hu1
        _ = (v ⊓ (v * ⊤)) ⊔ (sInv (v * ⊤) ⊓ (v * ⊤)) := inf_sup_right _ _ _
        _ = v ⊔ ⊥ := by
          rw [← left_eq_inf.mpr (le_mul_top v), inf_comm (sInv (v * ⊤)) (v * ⊤),
            mul_top_inf_sInv_mul_top]
        _ = v := sup_bot_eq v
    exact le_antisymm (hle a b hp hd) (hle b a hp.symm hd.symm)
  pcompl_center := by rw [one_mul, sInv_top]
  dpcompl_center := by rw [sInv_one, one_mul]

end BoundedThreeValuedSugiharaMonoid

namespace C3DPAlgebra

open DoubleStoneAlgebra ThreeValuedDPAlgebra

section
variable {A : Type u} [C3DPAlgebra A]

/-- Derived Sugihara multiplication `x * y := (x ⊓ ¬¬y) ⊔ (¬¬x ⊓ y)` in a c3dp-algebra. -/
def b3smMul (x y : A) : A := (x ⊓ pcompl (pcompl y)) ⊔ (pcompl (pcompl x) ⊓ y)

/-- Derived De Morgan involution `~x := Dx ⊓ (x ⊔ ¬x)` in a c3dp-algebra. -/
def b3smInv (x : A) : A := dpcompl x ⊓ (x ⊔ pcompl x)

@[simp, grind =] theorem c3dpEquivContractAlgebraLowerIdeal_b3smMul (x y : A) :
    c3dpEquivContractAlgebraLowerIdeal A (b3smMul x y) =
      c3dpEquivContractAlgebraLowerIdeal A x * c3dpEquivContractAlgebraLowerIdeal A y := by
  let φ := c3dpEquivContractAlgebraLowerIdeal A
  change φ ((x ⊓ pcompl (pcompl y)) ⊔ (pcompl (pcompl x) ⊓ y)) = (φ x).comp (φ y)
  rw [ContractAlgebra.comp_eq_inf_pneg_pneg_sup]; simp

@[simp, grind =] theorem c3dpEquivContractAlgebraLowerIdeal_b3smInv (x : A) :
    c3dpEquivContractAlgebraLowerIdeal A (b3smInv x) =
      OddSugiharaMonoid.sInv (c3dpEquivContractAlgebraLowerIdeal A x) := by
  let φ := c3dpEquivContractAlgebraLowerIdeal A
  change φ (dpcompl x ⊓ (x ⊔ pcompl x)) = (φ x).recip
  rw [ContractAlgebra.recip_eq_dneg_inf_sup_pneg]; simp

@[simp, grind =] theorem b3smMul_top (x : A) : b3smMul x ⊤ = pcompl (pcompl x) := by
  dsimp [b3smMul]
  rw [pcompl_top, pcompl_bot, inf_top_eq, inf_top_eq, sup_eq_right.mpr (le_pcompl_pcompl x)]

@[simp, grind =] theorem b3smInv_pneg_pneg (x : A) : b3smInv (pcompl (pcompl x)) = pcompl x := by
  dsimp [b3smInv]
  rw [dneg_pneg, pcompl_pcompl_pcompl, sup_comm, pcompl_sup_pcompl_pcompl, inf_top_eq]

@[simp, grind =] theorem pneg_b3smInv (x : A) : pcompl (b3smInv x) = dpcompl (dpcompl x) := by
  dsimp [b3smInv]; rw [pneg_inf, pcompl_sup, inf_pcompl_eq_bot, sup_bot_eq, pneg_dneg]

@[grind =] theorem pneg_pneg_b3smInv (x : A) : pcompl (pcompl (b3smInv x)) = dpcompl x := by
  rw [pneg_b3smInv, pneg_dneg, dpcompl_dpcompl_dpcompl]

theorem b3smMul_assoc (a b c : A) : b3smMul (b3smMul a b) c = b3smMul a (b3smMul b c) :=
  (c3dpEquivContractAlgebraLowerIdeal A).injective <| by simp [mul_assoc]

theorem center_b3smMul (a : A) : b3smMul center a = a :=
  (c3dpEquivContractAlgebraLowerIdeal A).injective <| by
    rw [c3dpEquivContractAlgebraLowerIdeal_b3smMul, C3DPEquiv.map_center]
    exact one_mul (c3dpEquivContractAlgebraLowerIdeal A a)

theorem b3smMul_center (a : A) : b3smMul a center = a :=
  (c3dpEquivContractAlgebraLowerIdeal A).injective <| by
    rw [c3dpEquivContractAlgebraLowerIdeal_b3smMul, C3DPEquiv.map_center]
    exact mul_one (c3dpEquivContractAlgebraLowerIdeal A a)

theorem b3smMul_comm (a b : A) : b3smMul a b = b3smMul b a :=
  (c3dpEquivContractAlgebraLowerIdeal A).injective <| by simp [mul_comm]

theorem le_b3smMul_self (a : A) : a ≤ b3smMul a a := by
  rw [← (c3dpEquivContractAlgebraLowerIdeal A).toOrderIso.map_rel_iff]
  change c3dpEquivContractAlgebraLowerIdeal A a ≤
    c3dpEquivContractAlgebraLowerIdeal A (b3smMul a a)
  rw [c3dpEquivContractAlgebraLowerIdeal_b3smMul]
  exact OddSugiharaMonoid.le_mul_self (c3dpEquivContractAlgebraLowerIdeal A a)

@[simp, grind =] theorem b3smInv_b3smInv (a : A) : b3smInv (b3smInv a) = a :=
  (c3dpEquivContractAlgebraLowerIdeal A).injective <| by simp [OddSugiharaMonoid.sInv_sInv]

theorem b3smMul_b3smInv_le_b3smInv {x y z : A} (h : b3smMul z x ≤ y) :
    b3smMul z (b3smInv y) ≤ b3smInv x := by
  rw [← (c3dpEquivContractAlgebraLowerIdeal A).toOrderIso.map_rel_iff] at h ⊢
  change c3dpEquivContractAlgebraLowerIdeal A (b3smMul z x) ≤
    c3dpEquivContractAlgebraLowerIdeal A y at h
  change c3dpEquivContractAlgebraLowerIdeal A (b3smMul z (b3smInv y)) ≤
    c3dpEquivContractAlgebraLowerIdeal A (b3smInv x)
  rw [c3dpEquivContractAlgebraLowerIdeal_b3smMul] at h
  rw [c3dpEquivContractAlgebraLowerIdeal_b3smMul, c3dpEquivContractAlgebraLowerIdeal_b3smInv,
    c3dpEquivContractAlgebraLowerIdeal_b3smInv]
  exact OddSugiharaMonoid.mul_sInv_le_sInv h

@[simp, grind =] theorem b3smInv_center : b3smInv (center : A) = center := by
  dsimp [b3smInv]; rw [dpcompl_center, pcompl_center, sup_bot_eq, top_inf_eq]

theorem center_le_sup_b3smInv_b3smMul_top (a : A) :
    (center : A) ≤ a ⊔ b3smInv (b3smMul a ⊤) := by
  rw [b3smMul_top, b3smInv_pneg_pneg]; exact center_le_sup_pcompl a
end

/-- Construct a `BoundedThreeValuedSugiharaMonoid` structure on a c3dp-algebra `A` by setting
`x * y := (x ⊓ ¬¬y) ⊔ (¬¬x ⊓ y)`, `~x := Dx ⊓ (x ⊔ ¬x)`, and `1 := center`. -/
@[instance_reducible]
def toBoundedThreeValuedSugiharaMonoid (A : Type u) [inst : C3DPAlgebra A] :
    BoundedThreeValuedSugiharaMonoid A where
  __ := inst.toDistribLattice
  __ := inst.toBoundedOrder
  mul := b3smMul
  one := center
  sInv := b3smInv
  mul_assoc := b3smMul_assoc
  one_mul := center_b3smMul
  mul_one := b3smMul_center
  mul_comm := b3smMul_comm
  le_mul_self := le_b3smMul_self
  sInv_sInv := b3smInv_b3smInv
  mul_sInv_le_sInv := b3smMul_b3smInv_le_b3smInv
  sInv_one := b3smInv_center
  one_le_sup_sInv_mul_top := center_le_sup_b3smInv_b3smMul_top

end C3DPAlgebra

/-- Round-trip identity `B3SM → C3DP → B3SM`. -/
@[simp] theorem toC3DPAlgebra_toBoundedThreeValuedSugiharaMonoid (A : Type u)
    [inst : BoundedThreeValuedSugiharaMonoid A] :
    @C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A
      (@BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A inst) = inst := by
  have hmul : ∀ a b : A,
      (a ⊓ OddSugiharaMonoid.sInv (OddSugiharaMonoid.sInv (b * ⊤) * ⊤)) ⊔
        (OddSugiharaMonoid.sInv (OddSugiharaMonoid.sInv (a * ⊤) * ⊤) ⊓ b) = a * b := by
    intro a b
    rw [BoundedOddSugiharaMonoid.sInv_mul_top_mul_top,
      BoundedOddSugiharaMonoid.sInv_mul_top_mul_top,
      OddSugiharaMonoid.sInv_sInv, OddSugiharaMonoid.sInv_sInv,
      ← BoundedThreeValuedSugiharaMonoid.mul_eq_inf_mul_top_sup]
  refine BoundedThreeValuedSugiharaMonoid.ext rfl rfl rfl rfl rfl
    (funext₂ hmul) (funext₂ fun n x ↦ ?_)
    (funext BoundedThreeValuedSugiharaMonoid.mul_top_sInv_inf_sup_sInv_mul_top) rfl rfl
  induction n with
  | zero => exact (inst.npow_zero x).symm
  | succ n ih =>
    exact (congrArg (fun y ↦ (y ⊓ OddSugiharaMonoid.sInv (OddSugiharaMonoid.sInv (x * ⊤) * ⊤)) ⊔
      (OddSugiharaMonoid.sInv (OddSugiharaMonoid.sInv (y * ⊤) * ⊤) ⊓ x)) ih).trans
      ((hmul (inst.npow n x) x).trans (inst.npow_succ n x).symm)

/-- Round-trip identity `C3DP → B3SM → C3DP`. -/
@[simp] theorem toBoundedThreeValuedSugiharaMonoid_toC3DPAlgebra (A : Type u)
    [inst : C3DPAlgebra A] :
    @BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A
      (@C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A inst) = inst := by
  refine C3DPAlgebra.ext rfl rfl rfl rfl rfl rfl (funext fun x ↦ ?_) (funext fun x ↦ ?_) rfl
  · change C3DPAlgebra.b3smInv (C3DPAlgebra.b3smMul x ⊤) = DoubleStoneAlgebra.pcompl x
    rw [C3DPAlgebra.b3smMul_top, C3DPAlgebra.b3smInv_pneg_pneg]
  · change C3DPAlgebra.b3smMul (C3DPAlgebra.b3smInv x) ⊤ = DoubleStoneAlgebra.dpcompl x
    rw [C3DPAlgebra.b3smMul_top, C3DPAlgebra.pneg_pneg_b3smInv]

/-- Bundled term equivalence between bounded three-valued Sugihara monoid structures and
c3dp-algebra structures on a carrier type `A`. -/
def b3smTermEquivC3DP (A : Type u) :
    BoundedThreeValuedSugiharaMonoid A ≃ C3DPAlgebra A where
  toFun inst := @BoundedThreeValuedSugiharaMonoid.toC3DPAlgebra A inst
  invFun inst := @C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A inst
  left_inv inst := @toC3DPAlgebra_toBoundedThreeValuedSugiharaMonoid A inst
  right_inv inst := @toBoundedThreeValuedSugiharaMonoid_toC3DPAlgebra A inst

/-! ### Section 5.4.2: Term Equivalence Between `C3DP` and `C3Ł` -/

namespace C3DPAlgebra

open DoubleStoneAlgebra ThreeValuedDPAlgebra

section
variable {A : Type u} [C3DPAlgebra A]

@[simp, grind =] theorem b3smInv_inf (a b : A) : b3smInv (a ⊓ b) = b3smInv a ⊔ b3smInv b :=
  @OddSugiharaMonoid.sInv_inf A
    (C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A).toOddSugiharaMonoid a b

@[simp, grind =] theorem b3smInv_sup (a b : A) : b3smInv (a ⊔ b) = b3smInv a ⊓ b3smInv b :=
  @OddSugiharaMonoid.sInv_sup A
    (C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A).toOddSugiharaMonoid a b

theorem b3smInv_antitone : Antitone (b3smInv : A → A) :=
  @OddSugiharaMonoid.sInv_antitone A
    (C3DPAlgebra.toBoundedThreeValuedSugiharaMonoid A).toOddSugiharaMonoid
end

/-- Construct a `C3LAlgebra` structure on a c3dp-algebra `A` by setting
`inv x := Dx ⊓ (x ⊔ ¬x)`, `nabla x := ¬¬x`, and `center := center`. -/
@[instance_reducible]
def toC3LAlgebra (A : Type u) [inst : C3DPAlgebra A] : C3LAlgebra A where
  __ := inst.toDistribLattice
  __ := inst.toBoundedOrder
  inv := b3smInv
  inv_antitone _ _ h := b3smInv_antitone h
  inv_inv := b3smInv_b3smInv
  nabla x := DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl x)
  center := center
  inv_sup_nabla a := by
    change (DoubleStoneAlgebra.dpcompl a ⊓ (a ⊔ DoubleStoneAlgebra.pcompl a)) ⊔
      DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a) = ⊤
    rw [sup_inf_right, sup_assoc, DoubleStoneAlgebra.pcompl_sup_pcompl_pcompl, sup_top_eq,
      inf_top_eq]
    exact top_unique ((DoubleStoneAlgebra.dpcompl_sup_eq_top a).ge.trans
      (sup_le_sup_left (DoubleStoneAlgebra.le_pcompl_pcompl a) (DoubleStoneAlgebra.dpcompl a)))
  inf_inv_eq_inv_inf_nabla a := by
    change a ⊓ (DoubleStoneAlgebra.dpcompl a ⊓ (a ⊔ DoubleStoneAlgebra.pcompl a)) =
      (DoubleStoneAlgebra.dpcompl a ⊓ (a ⊔ DoubleStoneAlgebra.pcompl a)) ⊓
        DoubleStoneAlgebra.pcompl (DoubleStoneAlgebra.pcompl a)
    rw [inf_left_comm a (DoubleStoneAlgebra.dpcompl a) (a ⊔ DoubleStoneAlgebra.pcompl a),
      inf_sup_self, inf_assoc (DoubleStoneAlgebra.dpcompl a), inf_sup_right,
      inf_eq_left.mpr (DoubleStoneAlgebra.le_pcompl_pcompl a),
      DoubleStoneAlgebra.inf_pcompl_eq_bot, sup_bot_eq, inf_comm]
  nabla_inf := DoubleStoneAlgebra.pcompl_pcompl_inf
  inv_center := b3smInv_center

end C3DPAlgebra

namespace ThreeValuedLukasiewiczAlgebra

open InvolutionLattice Order.ThreeValuedLukasiewiczAlgebra

variable {A : Type u} [ThreeValuedLukasiewiczAlgebra A]

private theorem inf_nabla_inv (a : A) : a ⊓ nabla (inv a) = a ⊓ inv a := by
  have h := inf_inv_eq_inv_inf_nabla (inv a)
  rw [InvolutionLattice.inv_inv, inf_comm (inv a) a] at h; exact h.symm

private theorem sup_inv_nabla_eq_sup_inv (a : A) : a ⊔ inv (nabla a) = a ⊔ inv a := by
  rw [← InvolutionLattice.inv_inj, InvolutionLattice.inv_sup, InvolutionLattice.inv_inv,
    InvolutionLattice.inv_sup, InvolutionLattice.inv_inv, inf_comm (inv a) a,
    inf_inv_eq_inv_inf_nabla]

private theorem nabla_inv_inf_sup_inv_nabla (a : A) :
    nabla (inv a) ⊓ (a ⊔ inv (nabla a)) = inv a := by
  rw [sup_inv_nabla_eq_sup_inv, inf_sup_left, inf_comm (nabla (inv a)) a, inf_nabla_inv,
    inf_eq_right.mpr (le_nabla (inv a)), inf_comm a (inv a), sup_comm, sup_inf_self]

private theorem nabla_inv_nabla (a : A) : nabla (inv (nabla a)) = inv (nabla a) := by
  rw [inv_nabla, nabla_delta, ← inv_nabla]

end ThreeValuedLukasiewiczAlgebra

namespace C3LAlgebra

open InvolutionLattice Order.ThreeValuedLukasiewiczAlgebra ThreeValuedLukasiewiczAlgebra

/-- Construct a `C3DPAlgebra` structure on a centred three-valued Łukasiewicz algebra `A` by
setting `pcompl x := ~∇x`, `dpcompl x := ∇~x`, and `center := center`. -/
@[instance_reducible]
def toC3DPAlgebra (A : Type u) [inst : C3LAlgebra A] : C3DPAlgebra A where
  __ := inst.toDistribLattice
  __ := inst.toBoundedOrder
  pcompl x := inv (nabla x)
  dpcompl x := nabla (inv x)
  center := Order.CenteredThreeValuedLukasiewiczAlgebra.center
  le_pcompl_iff a b := by
    constructor
    · intro hb
      exact le_bot_iff.mp ((inf_le_inf_right a hb).trans
        (by rw [inf_comm]; exact (inf_inv_nabla_eq_bot a).le))
    · intro hab
      have hnab : nabla b ⊓ nabla a = ⊥ := by rw [← nabla_inf, hab, nabla_bot]
      calc b ≤ nabla b := le_nabla b
        _ = nabla b ⊓ (inv (nabla a) ⊔ nabla a) := by
          rw [sup_comm (inv (nabla a)), sup_inv_nabla, inf_top_eq]
        _ = (nabla b ⊓ inv (nabla a)) ⊔ (nabla b ⊓ nabla a) := inf_sup_left _ _ _
        _ = nabla b ⊓ inv (nabla a) := by rw [hnab, sup_bot_eq]
        _ ≤ inv (nabla a) := inf_le_right
  dpcompl_le_iff a b := by
    rw [sup_comm, ← inv_delta a]
    exact (sup_eq_top_iff_dualPseudocompl_le a b).symm
  pcompl_sup_pcompl_pcompl := stone_identity
  dpcompl_inf_dpcompl_dpcompl x := by
    simp only [← inv_delta]
    exact dualPseudocompl_inf_dualPseudocompl_dualPseudocompl x
  pcompl_eq_and_dpcompl_eq_imp_eq {a b} hp hd := by
    simp only [← inv_delta] at hd
    exact eq_of_inv_nabla_eq_of_dualPseudocompl_eq hp hd
  pcompl_center := by
    change inv (nabla (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A)) = ⊥
    rw [nabla_center, inv_top]
  dpcompl_center := by
    change nabla (inv (Order.CenteredThreeValuedLukasiewiczAlgebra.center : A)) = ⊤
    rw [Order.CenteredThreeValuedLukasiewiczAlgebra.inv_center, nabla_center]

end C3LAlgebra

/-- Round-trip identity `C3DP → C3Ł → C3DP`. -/
@[simp] theorem toC3LAlgebra_toC3DPAlgebra (A : Type u) [inst : C3DPAlgebra A] :
    @C3LAlgebra.toC3DPAlgebra A (@C3DPAlgebra.toC3LAlgebra A inst) = inst :=
  C3DPAlgebra.ext rfl rfl rfl rfl rfl rfl
    (funext C3DPAlgebra.b3smInv_pneg_pneg) (funext C3DPAlgebra.pneg_pneg_b3smInv) rfl

private theorem c3LAlgebra_eq_of_fields {A : Type u}
    {toLat : Lattice A} {toBO : BoundedOrder A}
    {le_sup_inf : ∀ x y z : A, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z}
    {inv₁ inv₂ : A → A} {ha₁ ha₂ hi₁ hi₂}
    {nabla₁ nabla₂ : A → A} {h1₁ h1₂ h2₁ h2₂ h3₁ h3₂}
    {center : A} {hc₁ hc₂}
    (hinv : inv₁ = inv₂) (hnab : nabla₁ = nabla₂) :
    (@Order.CenteredThreeValuedLukasiewiczAlgebra.mk A
      (@Order.ThreeValuedLukasiewiczAlgebra.mk A
        (@InvolutionLattice.DeMorganAlgebra.mk A
          (@BoundedInvolutionLattice.mk A
            (@InvolutionLattice.mk A toLat inv₁ ha₁ hi₁) toBO) le_sup_inf)
        nabla₁ h1₁ h2₁ h3₁) center hc₁) =
    @Order.CenteredThreeValuedLukasiewiczAlgebra.mk A
      (@Order.ThreeValuedLukasiewiczAlgebra.mk A
        (@InvolutionLattice.DeMorganAlgebra.mk A
          (@BoundedInvolutionLattice.mk A
            (@InvolutionLattice.mk A toLat inv₂ ha₂ hi₂) toBO) le_sup_inf)
        nabla₂ h1₂ h2₂ h3₂) center hc₂ := by
  subst hinv hnab; rfl

/-- Round-trip identity `C3Ł → C3DP → C3Ł`. -/
@[simp] theorem toC3DPAlgebra_toC3LAlgebra (A : Type u) [inst : C3LAlgebra A] :
    @C3DPAlgebra.toC3LAlgebra A (@C3LAlgebra.toC3DPAlgebra A inst) = inst :=
  c3LAlgebra_eq_of_fields
    (funext ThreeValuedLukasiewiczAlgebra.nabla_inv_inf_sup_inv_nabla)
    (funext fun x ↦ by
      change InvolutionLattice.inv (Order.ThreeValuedLukasiewiczAlgebra.nabla
        (InvolutionLattice.inv (Order.ThreeValuedLukasiewiczAlgebra.nabla x))) =
        Order.ThreeValuedLukasiewiczAlgebra.nabla x
      rw [ThreeValuedLukasiewiczAlgebra.nabla_inv_nabla, InvolutionLattice.inv_inv])

/-- Bundled term equivalence between c3dp-algebra structures and centred three-valued Łukasiewicz
algebra structures on a carrier type `A`. -/
def c3dpTermEquivC3L (A : Type u) : C3DPAlgebra A ≃ C3LAlgebra A where
  toFun inst := @C3DPAlgebra.toC3LAlgebra A inst
  invFun inst := @C3LAlgebra.toC3DPAlgebra A inst
  left_inv inst := @toC3LAlgebra_toC3DPAlgebra A inst
  right_inv inst := @toC3DPAlgebra_toC3LAlgebra A inst

/-! ### Section 5.4.3: Term Equivalence Between `C3DP` and `C3MV` -/

namespace C3DPAlgebra

open DoubleStoneAlgebra ThreeValuedDPAlgebra

section
variable {A : Type u} [C3DPAlgebra A]

/-- Derived Łukasiewicz addition `x ⊕ y := (x ⊔ ¬¬y) ⊓ (¬¬x ⊔ y)` in a c3dp-algebra. -/
def c3mvAdd (x y : A) : A := (x ⊔ pcompl (pcompl y)) ⊓ (pcompl (pcompl x) ⊔ y)

theorem pneg_le_dneg (a : A) : pcompl a ≤ dpcompl a := by
  calc pcompl a = pcompl a ⊓ (a ⊔ dpcompl a) := by rw [sup_dpcompl_eq_top, inf_top_eq]
    _ = (pcompl a ⊓ a) ⊔ (pcompl a ⊓ dpcompl a) := inf_sup_left _ _ _
    _ = pcompl a ⊓ dpcompl a := by rw [pcompl_inf_eq_bot, bot_sup_eq]
    _ ≤ dpcompl a := inf_le_right

theorem c3mvAdd_eq_sup_sup_inf (x y : A) :
    c3mvAdd x y = x ⊔ y ⊔ (pcompl (pcompl x) ⊓ pcompl (pcompl y)) := by
  dsimp [c3mvAdd]
  refine le_antisymm ?_ ?_
  · rw [inf_sup_left, inf_sup_right, inf_sup_right]
    refine sup_le (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left)) ?_)
      (sup_le (inf_le_right.trans (le_sup_right.trans le_sup_left))
        (inf_le_right.trans (le_sup_right.trans le_sup_left)))
    rw [inf_comm]; exact le_sup_right
  · exact le_inf
      (sup_le (sup_le le_sup_left ((le_pcompl_pcompl y).trans le_sup_right))
        (inf_le_right.trans le_sup_right))
      (sup_le (sup_le ((le_pcompl_pcompl x).trans le_sup_left) le_sup_right)
        (inf_le_left.trans le_sup_left))

@[simp, grind =] theorem pneg_c3mvAdd (x y : A) :
    pcompl (c3mvAdd x y) = pcompl x ⊓ pcompl y := by
  dsimp [c3mvAdd]
  rw [pneg_inf, pcompl_sup, pcompl_sup, pcompl_pcompl_pcompl, pcompl_pcompl_pcompl, sup_idem]

@[grind =] theorem pneg_pneg_c3mvAdd (x y : A) :
    pcompl (pcompl (c3mvAdd x y)) = pcompl (pcompl x) ⊔ pcompl (pcompl y) := by
  rw [pneg_c3mvAdd, pneg_inf]

@[simp, grind =] theorem dneg_c3mvAdd (x y : A) :
    dpcompl (c3mvAdd x y) = (dpcompl x ⊓ pcompl y) ⊔ (pcompl x ⊓ dpcompl y) := by
  dsimp [c3mvAdd]
  rw [dpcompl_inf, dneg_sup, dneg_sup, dneg_pneg, dneg_pneg, pcompl_pcompl_pcompl,
    pcompl_pcompl_pcompl]

@[simp, grind =] theorem dneg_b3smInv (x : A) : dpcompl (b3smInv x) = pcompl (pcompl x) := by
  simpa using (pneg_pneg_b3smInv (b3smInv x)).symm

theorem c3mvAdd_assoc (x y z : A) : c3mvAdd (c3mvAdd x y) z = c3mvAdd x (c3mvAdd y z) := by
  rw [c3mvAdd_eq_sup_sup_inf, pneg_pneg_c3mvAdd, c3mvAdd_eq_sup_sup_inf x y, inf_sup_right,
    c3mvAdd_eq_sup_sup_inf x (c3mvAdd y z), pneg_pneg_c3mvAdd, c3mvAdd_eq_sup_sup_inf y z,
    inf_sup_left]
  ac_rfl

theorem c3mvAdd_comm (x y : A) : c3mvAdd x y = c3mvAdd y x := by
  dsimp [c3mvAdd]; rw [sup_comm x, sup_comm _ y, inf_comm]

@[simp, grind =] theorem c3mvAdd_bot (x : A) : c3mvAdd x ⊥ = x := by
  dsimp [c3mvAdd]
  rw [pcompl_bot, pcompl_top, sup_bot_eq, sup_bot_eq, inf_eq_left.mpr (le_pcompl_pcompl x)]

@[simp, grind =] theorem b3smInv_bot : b3smInv (⊥ : A) = ⊤ := by
  dsimp [b3smInv]; rw [dpcompl_bot, pcompl_bot, bot_sup_eq, top_inf_eq]

@[grind =] theorem c3mvAdd_b3smInv_bot (x : A) : c3mvAdd x (b3smInv ⊥) = b3smInv ⊥ := by
  rw [b3smInv_bot]; dsimp [c3mvAdd]
  rw [pcompl_top, pcompl_bot, sup_top_eq, sup_top_eq, top_inf_eq]

@[simp, grind =] theorem c3mvAdd_self (x : A) : c3mvAdd x x = pcompl (pcompl x) := by
  dsimp [c3mvAdd]
  rw [sup_eq_right.mpr (le_pcompl_pcompl x), sup_eq_left.mpr (le_pcompl_pcompl x), inf_idem]

@[grind =] theorem c3mvAdd_three_eq_two (x : A) : c3mvAdd x (c3mvAdd x x) = c3mvAdd x x := by
  rw [c3mvAdd_self]; dsimp [c3mvAdd]
  rw [pcompl_pcompl_pcompl, sup_eq_right.mpr (le_pcompl_pcompl x), sup_idem, inf_idem]

theorem c3mvAdd_b3smInv_c3mvAdd_b3smInv (x y : A) :
    c3mvAdd (b3smInv (c3mvAdd (b3smInv x) y)) y = x ⊔ y := by
  refine RegularDoubleStoneAlgebra.pcompl_eq_and_dpcompl_eq_imp_eq ?_ ?_
  · rw [pneg_c3mvAdd, pneg_b3smInv, dneg_c3mvAdd, dneg_b3smInv, pneg_b3smInv,
      dneg_sup, dpcompl_inf, dpcompl_inf, dneg_pneg, dneg_pneg, pcompl_pcompl_pcompl,
      dpcompl_dpcompl_dpcompl, inf_right_comm, inf_sup_right (pcompl x), pcompl_inf_eq_bot,
      sup_bot_eq, pcompl_sup]
    exact inf_eq_left.mpr ((inf_le_left.trans (pneg_le_dneg x)).trans le_sup_left)
  · rw [dneg_c3mvAdd, dneg_b3smInv, pneg_c3mvAdd, pneg_b3smInv, pneg_inf, pneg_dneg,
      dpcompl_dpcompl_dpcompl, inf_sup_right (dpcompl x), pcompl_inf_eq_bot, sup_bot_eq,
      pneg_b3smInv, dneg_c3mvAdd, dneg_b3smInv, pneg_b3smInv,
      dneg_sup, dpcompl_inf, dpcompl_inf, dneg_pneg, dneg_pneg, pcompl_pcompl_pcompl,
      dpcompl_dpcompl_dpcompl, inf_assoc, inf_sup_right (dpcompl x),
      inf_comm (dpcompl (dpcompl y)), dpcompl_inf_dpcompl_dpcompl, sup_bot_eq,
      inf_comm (pcompl x ⊔ pcompl (pcompl y)), dneg_sup]
    have hpy : dpcompl x ⊓ pcompl y = (dpcompl x ⊓ dpcompl y) ⊓ pcompl y := by
      rw [inf_assoc, inf_eq_right.mpr (pneg_le_dneg y)]
    rw [hpy, ← inf_sup_left, sup_left_comm (pcompl y), pcompl_sup_pcompl_pcompl, sup_top_eq,
      inf_top_eq]

theorem b3smInv_c3mvAdd_b3smInv_b3smInv_c3mvAdd (x y : A) :
    b3smInv (c3mvAdd (b3smInv x) (b3smInv (c3mvAdd (b3smInv x) y))) = x ⊓ y := by
  have h : c3mvAdd (b3smInv x) (b3smInv (c3mvAdd (b3smInv x) y)) = b3smInv y ⊔ b3smInv x := by
    calc c3mvAdd (b3smInv x) (b3smInv (c3mvAdd (b3smInv x) y))
        = c3mvAdd (b3smInv (c3mvAdd (b3smInv (b3smInv y)) (b3smInv x))) (b3smInv x) := by
          rw [b3smInv_b3smInv, c3mvAdd_comm y (b3smInv x), c3mvAdd_comm (b3smInv x)]
      _ = b3smInv y ⊔ b3smInv x := c3mvAdd_b3smInv_c3mvAdd_b3smInv (b3smInv y) (b3smInv x)
  rw [h, b3smInv_sup, b3smInv_b3smInv, b3smInv_b3smInv, inf_comm]
end

/-- Construct a `C3MVAlgebra` structure on a c3dp-algebra `A` by setting `mvZero := ⊥`,
`center := center`, `mvNeg x := Dx ⊓ (x ⊔ ¬x)`, and `mvAdd x y := (x ⊔ ¬¬y) ⊓ (¬¬x ⊔ y)`. -/
@[instance_reducible]
def toC3MVAlgebra (A : Type u) [C3DPAlgebra A] : C3MVAlgebra A where
  mvAdd := c3mvAdd
  mvNeg := b3smInv
  mvZero := ⊥
  center := center
  mvAdd_assoc := c3mvAdd_assoc
  mvAdd_comm := c3mvAdd_comm
  mvAdd_zero := c3mvAdd_bot
  mvNeg_neg := b3smInv_b3smInv
  mvAdd_neg_zero := c3mvAdd_b3smInv_bot
  lukasiewicz x y := by
    rw [c3mvAdd_b3smInv_c3mvAdd_b3smInv, c3mvAdd_b3smInv_c3mvAdd_b3smInv, sup_comm]
  mvAdd_three_eq_two := c3mvAdd_three_eq_two
  mvNeg_center := b3smInv_center

end C3DPAlgebra

namespace C3MVAlgebra

open MVAlgebra

section
variable {A : Type u} [C3MVAlgebra A]

/-- Paper formula for lattice meet in an MV-algebra: `x ∧ y = ~(~x ⊕ ~(~x ⊕ y))`. -/
def c3dpInf (x y : A) : A := mvNeg (mvAdd (mvNeg x) (mvNeg (mvAdd (mvNeg x) y)))

theorem mvInf_eq_c3dpInf (x y : A) : mvInf x y = c3dpInf x y := by
  dsimp [c3dpInf]
  rw [mvInf_def, mvSup_comm, mvSup_def, mvNeg_neg, mvAdd_comm y (mvNeg x), mvAdd_comm _ (mvNeg x)]

theorem mvInf_assoc (x y z : A) : mvInf (mvInf x y) z = mvInf x (mvInf y z) :=
  mvLe_antisymm
    (le_mvInf (mvLe_trans (mvInf_le_left _ _) (mvInf_le_left _ _))
      (le_mvInf (mvLe_trans (mvInf_le_left _ _) (mvInf_le_right _ _)) (mvInf_le_right _ _)))
    (le_mvInf
      (le_mvInf (mvInf_le_left _ _) (mvLe_trans (mvInf_le_right _ _) (mvInf_le_left _ _)))
      (mvLe_trans (mvInf_le_right _ _) (mvInf_le_right _ _)))

@[simp, grind =] theorem mvInf_mvOne (x : A) : mvInf x mvOne = x :=
  mvLe_antisymm (mvInf_le_left _ _) (le_mvInf (mvLe_refl _) (mvLe_one _))

@[simp, grind =] theorem mvSup_mvZero (x : A) : mvSup x mvZero = x :=
  mvLe_antisymm (mvSup_le (mvLe_refl _) (zero_mvLe _)) (mvLe_mvSup_left _ _)

theorem mvAdd_mvInf_left (x y z : A) : mvAdd x (mvInf y z) = mvInf (mvAdd x y) (mvAdd x z) := by
  simpa [mvMul_def, mvInf_def] using congrArg mvNeg (mvMul_mvSup (mvNeg x) (mvNeg y) (mvNeg z))

theorem mvLe_mvAdd_left (x y : A) : mvLe x (mvAdd x y) := by
  simpa using mvAdd_mono (mvLe_refl x) (zero_mvLe y)

theorem mvLe_mvAdd_right (x y : A) : mvLe y (mvAdd x y) := by
  rw [mvAdd_comm]; exact mvLe_mvAdd_left y x

theorem mvAdd_eq_mvSup_of_idempotent {u : A} (hu : mvAdd u u = u) (x : A) :
    mvAdd x u = mvSup x u := by
  refine mvLe_antisymm ?_ (mvSup_le (mvLe_mvAdd_left x u) (mvLe_mvAdd_right x u))
  have h1 : mvLe (mvAdd x u) (mvAdd (mvSup x u) u) :=
    mvAdd_mono (mvLe_mvSup_left x u) (mvLe_refl u)
  have h2 : mvAdd (mvSup x u) u = mvSup x u := by rw [mvSup_def, mvAdd_assoc, hu]
  rwa [h2] at h1

@[simp, grind =] theorem mvAdd_double_idempotent (a : A) :
    mvAdd (mvAdd a a) (mvAdd a a) = mvAdd a a := by
  rw [← mvAdd_assoc, mvAdd_two_add_self, mvAdd_two_add_self]

@[simp, grind =] theorem mvSup_mvNeg_mvAdd_self (a : A) : mvSup (mvNeg a) (mvAdd a a) = mvOne := by
  rw [mvSup_def, mvNeg_neg, mvAdd_three_eq_two, mvNeg_mvAdd_self]

@[simp, grind =] theorem mvInf_mvNeg_mvAdd_self (a : A) :
    mvInf a (mvNeg (mvAdd a a)) = mvZero := by
  rw [mvInf_def, mvNeg_neg, mvSup_mvNeg_mvAdd_self, mvNeg_one]

@[simp, grind =] theorem mvSup_mvNeg_double_mvAdd_self (a : A) :
    mvSup (mvNeg (mvAdd a a)) (mvAdd a a) = mvOne := by
  rw [mvSup_def, mvNeg_neg, mvAdd_double_idempotent, mvNeg_mvAdd_self]

@[simp, grind =] theorem mvInf_double_mvNeg_double (a : A) :
    mvInf (mvAdd a a) (mvNeg (mvAdd a a)) = mvZero := by
  rw [mvInf_def, mvNeg_neg, mvSup_mvNeg_double_mvAdd_self, mvNeg_one]

@[simp, grind =] theorem mvAdd_mvNeg_double_idempotent (a : A) :
    mvAdd (mvNeg (mvAdd a a)) (mvNeg (mvAdd a a)) = mvNeg (mvAdd a a) := by
  let v := mvNeg (mvAdd a a)
  have h1 : mvAdd v (mvInf v (mvNeg v)) = v := by
    dsimp [v]; rw [mvNeg_neg, mvInf_comm, mvInf_double_mvNeg_double, mvAdd_zero]
  have h2 : mvAdd v (mvInf v (mvNeg v)) = mvInf (mvAdd v v) mvOne := by
    rw [mvAdd_mvInf_left, mvAdd_mvNeg_self]
  exact (h1.symm.trans (h2.trans (mvInf_mvOne (mvAdd v v)))).symm

theorem mvInf_double_eq_zero_of_mvInf_eq_zero {a b : A} (hab : mvInf a b = mvZero) :
    mvInf (mvAdd a a) b = mvZero := by
  have h1 : mvInf (mvAdd a a) (mvAdd a b) = a := by rw [← mvAdd_mvInf_left, hab, mvAdd_zero]
  have hb : mvInf (mvAdd a b) b = b :=
    mvLe_antisymm (mvInf_le_right _ _) (le_mvInf (mvLe_mvAdd_right a b) (mvLe_refl b))
  calc mvInf (mvAdd a a) b = mvInf (mvAdd a a) (mvInf (mvAdd a b) b) := by rw [hb]
    _ = mvInf (mvInf (mvAdd a a) (mvAdd a b)) b := (mvInf_assoc _ _ _).symm
    _ = mvInf a b := by rw [h1]
    _ = mvZero := hab

theorem mvLe_of_mvInf_eq_zero_of_mvSup_eq_one {u v w : A}
    (hinf : mvInf u v = mvZero) (hsup : mvSup w v = mvOne) : mvLe u w := by
  have hu : u = mvInf u w := by
    calc u = mvInf u mvOne := (mvInf_mvOne u).symm
      _ = mvInf u (mvSup w v) := by rw [hsup]
      _ = mvSup (mvInf u w) (mvInf u v) := mvInf_mvSup_left u w v
      _ = mvInf u w := by rw [hinf, mvSup_mvZero]
  rw [hu]; exact mvInf_le_right u w

theorem mvAdd_mvInf_self (a b : A) :
    mvAdd (mvInf a b) (mvInf a b) = mvInf (mvAdd a a) (mvAdd b b) := by
  refine mvLe_antisymm
    (le_mvInf (mvAdd_mono (mvInf_le_left a b) (mvInf_le_left a b))
      (mvAdd_mono (mvInf_le_right a b) (mvInf_le_right a b))) ?_
  let w := mvNeg (mvAdd (mvInf a b) (mvInf a b))
  have h0 : mvInf a (mvInf b w) = mvZero := by
    rw [← mvInf_assoc]; exact mvInf_mvNeg_mvAdd_self (mvInf a b)
  have h1 : mvInf b (mvInf (mvAdd a a) w) = mvZero := by
    have h := mvInf_double_eq_zero_of_mvInf_eq_zero h0
    rwa [← mvInf_assoc, mvInf_comm (mvAdd a a) b, mvInf_assoc] at h
  have h2 : mvInf (mvInf (mvAdd a a) (mvAdd b b)) w = mvZero := by
    have h := mvInf_double_eq_zero_of_mvInf_eq_zero h1
    rwa [← mvInf_assoc, mvInf_comm (mvAdd b b) (mvAdd a a)] at h
  exact mvLe_of_mvInf_eq_zero_of_mvSup_eq_one h2
    (mvSup_comm w _ ▸ mvSup_mvNeg_double_mvAdd_self (mvInf a b))

theorem mvInf_mvNeg_eq_mvInf_mvAdd_self (a : A) :
    mvInf a (mvNeg a) = mvInf (mvNeg a) (mvAdd a a) := by
  have h : mvSup (mvNeg a) a = mvSup a (mvNeg (mvAdd a a)) := by
    rw [mvSup_comm a (mvNeg (mvAdd a a)), mvSup_def, mvSup_def, mvNeg_neg, mvNeg_neg,
      mvAdd_two_add_self]
  simpa [mvInf_def] using congrArg mvNeg h

theorem mvSup_mvNeg_eq_mvSup_mvNeg_double (a : A) :
    mvSup a (mvNeg a) = mvSup a (mvNeg (mvAdd a a)) := by
  rw [mvSup_comm a (mvNeg a), mvSup_comm a (mvNeg (mvAdd a a)), mvSup_def, mvSup_def,
    mvNeg_neg, mvNeg_neg, mvAdd_two_add_self]
end

/-- The centred three-valued Łukasiewicz algebra structure on a `C3MVAlgebra` with `inv := mvNeg`
and `nabla x := x ⊕ x`. -/
@[instance_reducible]
def toC3LAlgebra (A : Type u) [C3MVAlgebra A] : C3LAlgebra A where
  le := mvLe
  sup := mvSup
  inf := c3dpInf
  top := mvNeg mvZero
  bot := mvZero
  le_refl := mvLe_refl
  le_trans _ _ _ := mvLe_trans
  le_antisymm _ _ := mvLe_antisymm
  le_sup_left := mvLe_mvSup_left
  le_sup_right := mvLe_mvSup_right
  sup_le _ _ _ := mvSup_le
  inf_le_left a b := by rw [← mvInf_eq_c3dpInf]; exact mvInf_le_left a b
  inf_le_right a b := by rw [← mvInf_eq_c3dpInf]; exact mvInf_le_right a b
  le_inf a b c h₁ h₂ := by rw [← mvInf_eq_c3dpInf]; exact le_mvInf h₁ h₂
  le_sup_inf x y z := by
    change mvLe (c3dpInf (mvSup x y) (mvSup x z)) (mvSup x (c3dpInf y z))
    rw [← mvInf_eq_c3dpInf, ← mvInf_eq_c3dpInf, ← mvSup_mvInf_left]; exact mvLe_refl _
  le_top := mvLe_one
  bot_le := zero_mvLe
  inv := mvNeg
  inv_antitone _ _ h := mvNeg_mvLe_mvNeg_iff.mpr h
  inv_inv := mvNeg_neg
  nabla x := mvAdd x x
  center := center
  inv_sup_nabla := mvSup_mvNeg_mvAdd_self
  inf_inv_eq_inv_inf_nabla x := by
    change c3dpInf x (mvNeg x) = c3dpInf (mvNeg x) (mvAdd x x)
    rw [← mvInf_eq_c3dpInf, ← mvInf_eq_c3dpInf]; exact mvInf_mvNeg_eq_mvInf_mvAdd_self x
  nabla_inf x y := by
    change mvAdd (c3dpInf x y) (c3dpInf x y) = c3dpInf (mvAdd x x) (mvAdd y y)
    rw [← mvInf_eq_c3dpInf, ← mvInf_eq_c3dpInf]; exact mvAdd_mvInf_self x y
  inv_center := mvNeg_center

/-- Construct a `C3DPAlgebra` structure on a centred three-valued MV-algebra `A` by setting
`center := center`, `bot := 0`, `top := ~0`, `pcompl x := ~(x ⊕ x)`, `dpcompl x := ~x ⊕ ~x`,
`sup x y := ~(~x ⊕ y) ⊕ y`, and `inf x y := ~(~x ⊕ ~(~x ⊕ y))`. -/
@[instance_reducible]
def toC3DPAlgebra (A : Type u) [C3MVAlgebra A] : C3DPAlgebra A :=
  @C3LAlgebra.toC3DPAlgebra A (toC3LAlgebra A)

end C3MVAlgebra

/-- Round-trip identity `C3DP → C3MV → C3DP`. -/
@[simp] theorem toC3MVAlgebra_toC3DPAlgebra (A : Type u) [inst : C3DPAlgebra A] :
    @C3MVAlgebra.toC3DPAlgebra A (@C3DPAlgebra.toC3MVAlgebra A inst) = inst := by
  have hsup : ∀ a b : A,
      C3DPAlgebra.c3mvAdd (C3DPAlgebra.b3smInv (C3DPAlgebra.c3mvAdd (C3DPAlgebra.b3smInv a) b)) b =
        a ⊔ b := C3DPAlgebra.c3mvAdd_b3smInv_c3mvAdd_b3smInv
  have hinf : ∀ a b : A,
      C3DPAlgebra.b3smInv (C3DPAlgebra.c3mvAdd (C3DPAlgebra.b3smInv a)
        (C3DPAlgebra.b3smInv (C3DPAlgebra.c3mvAdd (C3DPAlgebra.b3smInv a) b))) = a ⊓ b :=
    C3DPAlgebra.b3smInv_c3mvAdd_b3smInv_b3smInv_c3mvAdd
  have hle : ∀ a b : A,
      (C3DPAlgebra.c3mvAdd (C3DPAlgebra.b3smInv a) b = C3DPAlgebra.b3smInv ⊥) ↔ a ≤ b := by
    intro a b
    let instMV : C3MVAlgebra A := @C3DPAlgebra.toC3MVAlgebra A inst
    have h1 : @MVAlgebra.mvLe A instMV.toMVAlgebra a b ↔
        @MVAlgebra.mvSup A instMV.toMVAlgebra a b = b :=
      ⟨@MVAlgebra.mvSup_eq_right_of_mvLe A instMV.toMVAlgebra a b,
        fun h ↦ h ▸ @MVAlgebra.mvLe_mvSup_left A instMV.toMVAlgebra a b⟩
    exact h1.trans ((congrArg (· = b) (hsup a b)).to_iff.trans sup_eq_right)
  refine C3DPAlgebra.ext (funext₂ fun a b ↦ propext (hle a b))
    (funext₂ fun a b ↦ propext ((and_congr (hle a b) (not_congr (hle b a))).trans
      (@lt_iff_le_not_ge A inst.toPreorder a b).symm))
    (funext₂ hsup) (funext₂ hinf) C3DPAlgebra.b3smInv_bot rfl ?_ ?_ rfl
  · funext x
    change C3DPAlgebra.b3smInv (C3DPAlgebra.c3mvAdd x x) = DoubleStoneAlgebra.pcompl x
    rw [C3DPAlgebra.c3mvAdd_self, C3DPAlgebra.b3smInv_pneg_pneg]
  · funext x
    change C3DPAlgebra.c3mvAdd (C3DPAlgebra.b3smInv x) (C3DPAlgebra.b3smInv x) =
      DoubleStoneAlgebra.dpcompl x
    rw [C3DPAlgebra.c3mvAdd_self, C3DPAlgebra.pneg_pneg_b3smInv]

/-- Round-trip identity `C3MV → C3DP → C3MV`. -/
@[simp] theorem toC3DPAlgebra_toC3MVAlgebra (A : Type u) [inst : C3MVAlgebra A] :
    @C3DPAlgebra.toC3MVAlgebra A (@C3MVAlgebra.toC3DPAlgebra A inst) = inst := by
  refine C3MVAlgebra.ext ?_ ?_ rfl rfl
  · funext x y
    let instDP : C3DPAlgebra A := C3MVAlgebra.toC3DPAlgebra A
    have hp (z : A) : @DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra
        (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra z) = MVAlgebra.mvAdd z z := by
      change MVAlgebra.mvNeg (MVAlgebra.mvAdd (MVAlgebra.mvNeg (MVAlgebra.mvAdd z z))
        (MVAlgebra.mvNeg (MVAlgebra.mvAdd z z))) = MVAlgebra.mvAdd z z
      rw [C3MVAlgebra.mvAdd_mvNeg_double_idempotent, MVAlgebra.mvNeg_neg]
    change C3MVAlgebra.c3dpInf
      (MVAlgebra.mvSup x (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra
        (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra y)))
      (MVAlgebra.mvSup (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra
        (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra x)) y) = MVAlgebra.mvAdd x y
    rw [← C3MVAlgebra.mvInf_eq_c3dpInf, hp x, hp y,
      ← C3MVAlgebra.mvAdd_eq_mvSup_of_idempotent (C3MVAlgebra.mvAdd_double_idempotent y) x,
      MVAlgebra.mvSup_comm (MVAlgebra.mvAdd x x) y,
      ← C3MVAlgebra.mvAdd_eq_mvSup_of_idempotent (C3MVAlgebra.mvAdd_double_idempotent x) y]
    refine MVAlgebra.mvLe_antisymm ?_ ?_
    · have h1 : MVAlgebra.mvInf (MVAlgebra.mvAdd x (MVAlgebra.mvAdd y y))
          (MVAlgebra.mvAdd y (MVAlgebra.mvAdd x x)) =
          MVAlgebra.mvAdd (MVAlgebra.mvAdd x y) (MVAlgebra.mvInf y x) := by
        rw [C3MVAlgebra.mvAdd_mvInf_left, MVAlgebra.mvAdd_assoc,
          MVAlgebra.mvAdd_assoc x y x, MVAlgebra.mvAdd_comm y x, ← MVAlgebra.mvAdd_assoc x x y,
          MVAlgebra.mvAdd_comm (MVAlgebra.mvAdd x x) y]
      have h2 : MVAlgebra.mvAdd (MVAlgebra.mvAdd x y) (MVAlgebra.mvInf y x) =
          MVAlgebra.mvSup (MVAlgebra.mvSup x y)
            (MVAlgebra.mvInf (MVAlgebra.mvAdd x x) (MVAlgebra.mvAdd y y)) := by
        have h := @C3DPAlgebra.c3mvAdd_eq_sup_sup_inf A instDP x y
        change C3MVAlgebra.c3dpInf
          (MVAlgebra.mvSup x (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra
            (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra y)))
          (MVAlgebra.mvSup (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra
            (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra x)) y) =
          MVAlgebra.mvSup (MVAlgebra.mvSup x y)
            (C3MVAlgebra.c3dpInf
              (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra
                (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra x))
              (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra
                (@DoubleStoneAlgebra.pcompl A instDP.toDoubleStoneAlgebra y))) at h
        rw [← C3MVAlgebra.mvInf_eq_c3dpInf, ← C3MVAlgebra.mvInf_eq_c3dpInf, hp x, hp y,
          ← C3MVAlgebra.mvAdd_eq_mvSup_of_idempotent (C3MVAlgebra.mvAdd_double_idempotent y) x,
          MVAlgebra.mvSup_comm (MVAlgebra.mvAdd x x) y,
          ← C3MVAlgebra.mvAdd_eq_mvSup_of_idempotent (C3MVAlgebra.mvAdd_double_idempotent x) y,
          h1] at h
        exact h
      rw [h1, h2, ← C3MVAlgebra.mvAdd_mvInf_self]
      exact MVAlgebra.mvSup_le
        (MVAlgebra.mvSup_le (C3MVAlgebra.mvLe_mvAdd_left x y) (C3MVAlgebra.mvLe_mvAdd_right x y))
        (MVAlgebra.mvAdd_mono (MVAlgebra.mvInf_le_left x y) (MVAlgebra.mvInf_le_right x y))
    · refine MVAlgebra.le_mvInf
        (MVAlgebra.mvAdd_mono (MVAlgebra.mvLe_refl x) (C3MVAlgebra.mvLe_mvAdd_left y y)) ?_
      rw [MVAlgebra.mvAdd_comm x y]
      exact MVAlgebra.mvAdd_mono (MVAlgebra.mvLe_refl y) (C3MVAlgebra.mvLe_mvAdd_left x x)
  · exact funext (@ThreeValuedLukasiewiczAlgebra.nabla_inv_inf_sup_inv_nabla A
      (C3MVAlgebra.toC3LAlgebra A).toThreeValuedLukasiewiczAlgebra)

/-- Bundled term equivalence between c3dp-algebra structures and centred three-valued MV-algebra
structures on a carrier type `A`. -/
def c3dpTermEquivC3MV (A : Type u) : C3DPAlgebra A ≃ C3MVAlgebra A where
  toFun inst := @C3DPAlgebra.toC3MVAlgebra A inst
  invFun inst := @C3MVAlgebra.toC3DPAlgebra A inst
  left_inv inst := @toC3MVAlgebra_toC3DPAlgebra A inst
  right_inv inst := @toC3DPAlgebra_toC3MVAlgebra A inst

end Papers.arxiv_2402_12514
